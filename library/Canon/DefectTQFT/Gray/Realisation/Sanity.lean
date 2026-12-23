/-
Tests of the Gray category of a defect theory.
-/
import Canon.DefectTQFT.Gray.Presentation.Sanity
import Canon.DefectTQFT.Gray.Realisation
import Canon.DefectTQFT.Gray.ThreeMorphisms.Sanity
import Canon.Lemmas.FurtherTheory.ChartedSphere.TwoLines
import Canon.Lemmas.FurtherTheory.DefectColours.GrayCategory
import Canon.Lemmas.FurtherTheory.DefectColours.TwoLines

/-!
Every defect theory has a linear Gray category of this kind, and any two are isomorphic by a functor
that keeps the names of all cells. Its 3-morphisms are the compatible families of vectors on all
representing spheres, and its compositions are the evaluations of three-dimensional diagrams. For
the constant theory 3-morphisms are scalars, which are multiplied. For the theory that colours the
lines they are matrices: the vertical composition is their product, and the other two compositions
and the tensorator arrange the colours. No Gray category belongs to both theories.
-/

noncomputable section

open CategoryTheory Bicategory FurtherTheory FurtherTheory.SphereValues

namespace DefectTQFT.GrayRealisationSanity

universe v u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {k : Type v} [Field k] {Z : DefectObj D ⥤ ModuleCat.{v} k} [Z.Braided]
  {T T' : GrayCategory.{v, u, u, u}} [∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g)]
  [∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)] [∀ a b (f g : T'.Hom a b), Preadditive (f ⟶ g)]
  [∀ a b (f g : T'.Hom a b), Linear k (f ⟶ g)] {a b : A.data.D3}

/-- Every theory has a linear Gray category of its diagrams of lines, and one of its diagrams of
lines and folds. -/
theorem exists_lines_folds (A : AdjacencyReading D) (Z : DefectObj D ⥤ ModuleCat.{v} k)
    [Z.Braided] :
    (∃ (T : GrayCategory.{v, u, u, u}) (_ : ∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g))
      (_ : ∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)),
      T.IsLinear k ∧ Nonempty (GrayRealisation (LineLabel.glyph (A := A)) Z T)) ∧
    ∃ (T : GrayCategory.{v, u, u, u}) (_ : ∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g))
      (_ : ∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)),
      T.IsLinear k ∧ Nonempty (GrayRealisation (FoldedLabel.glyph (A := A)) Z T) :=
  ⟨exists_realisation LineLabel.isLineOrFold_glyph Z,
    exists_realisation FoldedLabel.isLineOrFold_glyph Z⟩

/-- The Gray category is determined by the theory: two of them are isomorphic, by a strict linear
functor that keeps the names of all cells. -/
theorem exists_isomorphism_keepsNames (hglyph : glyph.IsLineOrFold) (R : GrayRealisation glyph Z T)
    (S : GrayRealisation glyph Z T') :
    ∃ F : T.StrictFunctor T', GrayComparison.IsBijective F ∧ F.IsLinear k ∧ KeepsNames R S F :=
  exists_isomorphism hglyph R S

section Lines

variable {f g : SurfaceWord A.data a b} (R : GrayRealisation (LineLabel.glyph (A := A)) Z T)

/-- The 3-morphisms are the limit over all representing spheres. -/
theorem exists_equiv_threeMorphisms (X X' : StepSequence LineLabel f g) :
    ∃ e : threeMorphisms LineLabel.glyph Z X X' ≃ₗ[k] (R.hom₂ X ⟶ R.hom₂ X'),
      ∀ φ r, e φ = R.hom₃ r (φ.1 r) := by
  obtain ⟨r₀⟩ := R.nonempty_sphere X X'
  refine ⟨(LinearEquiv.ofBijective
    ((LinearMap.proj r₀).comp (threeMorphisms LineLabel.glyph Z X X').subtype)
    (GrayThreeMorphismsSanity.bijective_component Z r₀)).trans (R.hom₃ r₀), fun φ r => ?_⟩
  refine (R.hom₃_map (r₀.isTransition_transition r) _).symm.trans ?_
  exact congrArg (R.hom₃ r) (φ.2 _ _ _ (r₀.isTransition_transition r))

/-- The 3-morphism of a compatible family of vectors. -/
def ofFamily {X X' : StepSequence LineLabel f g} (φ : threeMorphisms LineLabel.glyph Z X X') :
    R.hom₂ X ⟶ R.hom₂ X' :=
  (exists_equiv_threeMorphisms R X X').choose φ

theorem ofFamily_eq {X X' : StepSequence LineLabel f g} (φ : threeMorphisms LineLabel.glyph Z X X')
    (r : SphereDiagram LineLabel.glyph X X') : ofFamily R φ = R.hom₃ r (φ.1 r) :=
  (exists_equiv_threeMorphisms R X X').choose_spec φ r

open GrayPresentationSanity

/-- The identity is the evaluation of the diagram over `X`, which has no vertex. -/
theorem id_eq_eval (X : StepSequence LineLabel f g) :
    ∃ Γ : Diagram3d Z X X, Γ.order = 0 ∧ ofFamily R Γ.eval = 𝟙 (R.hom₂ X) := by
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  obtain ⟨Γ, h, -, e⟩ := idBall_eq_eval P Z X
  refine ⟨Γ, h, (ofFamily_eq R _ (P.sphereDiagram X X)).trans ?_⟩
  exact (congrArg (R.hom₃ (P.sphereDiagram X X)) e).trans
    ((toOperations LineLabel.isLineOrFold_glyph R P).map_id₃ X)

/-- The vertical composite is the evaluation of a diagram with two vertices, one above the other. -/
theorem comp_eq_eval {X Y W : StepSequence LineLabel f g} (Φ : threeMorphisms LineLabel.glyph Z X Y)
    (Ψ : threeMorphisms LineLabel.glyph Z Y W) : ∃ Γ : Diagram3d Z X W, Γ.order = 2 ∧
      ofFamily R Γ.eval = ofFamily R Φ ≫ ofFamily R Ψ := by
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  obtain ⟨Γ, h, -, e⟩ := vcomp_eq_eval P Z Φ Ψ
  refine ⟨Γ, h, ?_⟩
  rw [ofFamily_eq R _ (P.sphereDiagram X W), ofFamily_eq R Φ (P.sphereDiagram X Y),
    ofFamily_eq R Ψ (P.sphereDiagram Y W), e]
  exact (toOperations LineLabel.isLineOrFold_glyph R P).map_comp₃ _ _

variable {c : A.data.D3} {h : SurfaceWord A.data a b} {v w : SurfaceWord A.data b c}

/-- The horizontal composite is the evaluation of a diagram with two vertices, one beside the
other. -/
theorem hcomp_eq_eval {X X' : StepSequence LineLabel f g} {Y Y' : StepSequence LineLabel g h}
    (Φ : threeMorphisms LineLabel.glyph Z X X') (Ψ : threeMorphisms LineLabel.glyph Z Y Y') :
    ∃ Γ : Diagram3d Z (X.comp Y) (X'.comp Y'), Γ.order = 2 ∧
      HEq (ofFamily R Γ.eval) (ofFamily R Φ ▷ R.hom₂ Y ≫ R.hom₂ X' ◁ ofFamily R Ψ) := by
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  obtain ⟨Γ, h, -, e⟩ := GrayPresentationSanity.hcomp_eq_eval P Z Φ Ψ
  refine ⟨Γ, h, ?_⟩
  rw [ofFamily_eq R _ (P.sphereDiagram _ _), ofFamily_eq R Φ (P.sphereDiagram _ _),
    ofFamily_eq R Ψ (P.sphereDiagram _ _), e]
  exact (toOperations LineLabel.isLineOrFold_glyph R P).map_hcomp₃ _ _

/-- The Gray product is the evaluation of a diagram with two vertices, one in front of the other. -/
theorem box_eq_eval {X X' : StepSequence LineLabel f g} {Y Y' : StepSequence LineLabel v w}
    (Φ : threeMorphisms LineLabel.glyph Z X X') (Ψ : threeMorphisms LineLabel.glyph Z Y Y') :
    ∃ Γ : Diagram3d Z (X.box Y) (X'.box Y'), Γ.order = 2 ∧
      HEq (ofFamily R Γ.eval) (T.grayProduct₂ (ofFamily R Φ) (ofFamily R Ψ)) := by
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  obtain ⟨Γ, h, -, e⟩ := GrayPresentationSanity.box_eq_eval P Z Φ Ψ
  refine ⟨Γ, h, ?_⟩
  rw [ofFamily_eq R _ (P.sphereDiagram _ _), ofFamily_eq R Φ (P.sphereDiagram _ _),
    ofFamily_eq R Ψ (P.sphereDiagram _ _), e]
  exact (toOperations LineLabel.isLineOrFold_glyph R P).map_box₃ _ _

/-- The tensorator is the evaluation of a diagram without vertices, the crossing. -/
theorem tensorator_eq_eval (X : StepSequence LineLabel f g) (Y : StepSequence LineLabel v w) :
    ∃ Γ : Diagram3d Z ((X.box (.nil (f := v))).comp (StepSequence.box (.nil (f := g)) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := w)))),
      Γ.order = 0 ∧ HEq (ofFamily R Γ.eval) (T.tensorator (R.hom₂ X) (R.hom₂ Y)).hom := by
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  obtain ⟨Γ, h, -, e⟩ := crossing_eq_eval P Z X Y
  refine ⟨Γ, h, ?_⟩
  rw [ofFamily_eq R _ (P.sphereDiagram _ _), e]
  exact (toOperations LineLabel.isLineOrFold_glyph R P).map_tensorator X Y

end Lines

section Constant

variable (R : GrayRealisation glyph (ConstantTheory.theory D k) T) {f g : SurfaceWord A.data a b}

include R in
/-- For the constant theory every space of 3-morphisms is a line. -/
theorem constant_finrank {p q : T.Obj} {x y : T.Hom p q} (s t : x ⟶ y) :
    Module.finrank k (s ⟶ t) = 1 := by
  obtain ⟨p, rfl⟩ := R.obj.surjective p
  obtain ⟨q, rfl⟩ := R.obj.surjective q
  obtain ⟨x, rfl⟩ := R.hom.surjective x
  obtain ⟨y, rfl⟩ := R.hom.surjective y
  obtain ⟨X, rfl⟩ := R.hom₂.surjective s
  obtain ⟨Y, rfl⟩ := R.hom₂.surjective t
  obtain ⟨r⟩ := R.nonempty_sphere X Y
  exact (R.hom₃ r).finrank_eq.symm.trans (Module.finrank_self k)

/-- For the constant theory 3-morphisms are scalars, which are multiplied. -/
theorem constant_comp {X Y W : StepSequence G f g} (r : SphereDiagram glyph X Y)
    (s : SphereDiagram glyph Y W) (t : SphereDiagram glyph X W) (x y : k) :
    R.hom₃ r x ≫ R.hom₃ s y = R.hom₃ t (x * y : k) := by
  obtain ⟨z, ⟨⟨B, hB⟩, h⟩, e⟩ := R.comp_eq r s t x y
  rw [← e, ← h B hB]
  rfl

end Constant

section Colours

open DefectColours ChartedSphere

variable {Γ : Type} [Inhabited Γ] [Finite Γ] {K : Type} [Field K] {T : GrayCategory.{0, u, u, u}}
  [∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : T.Hom a b), Linear K (f ⟶ g)]
  {a b c : D.Label 3} {f g h : SurfaceWord A.data a b}
  (R : GrayRealisation (LineLabel.glyph (A := A)) (colours D Γ K) T)
  (P : Presentation (LineLabel.glyph (A := A)))

/-- For the theory that colours the lines, the 3-morphisms between sequences of `p` and `q` lines
form a space of dimension `n ^ (p + q)`, where `n` is the number of colours. -/
theorem colour_finrank (X X' : StepSequence LineLabel f g) :
    Module.finrank K (R.hom₂ X ⟶ R.hom₂ X') = Nat.card Γ ^ (X.gens.length + X'.gens.length) :=
  finrank_hom R X X'

/-- The 3-morphisms of the theory of colourings are matrices, which vertical composition
multiplies. -/
theorem colour_comp (X Y W : StepSequence LineLabel f g) (s t t' w : ℕ → Γ) :
    open Classical in lineMorphism R P X Y s t ≫ lineMorphism R P Y W t' w =
      if ∀ j < Y.gens.length, t j = t' j then lineMorphism R P X W s w else 0 := by
  classical
  exact lineMorphism_comp R P X Y W s t t' w

/-- Horizontal composition puts the colours of the first factor first, below and above. -/
theorem colour_hcomp (X X' : StepSequence LineLabel f g) (Y Y' : StepSequence LineLabel g h)
    (s s' t t' : ℕ → Γ) :
    HEq (lineMorphism R P X X' s s' ▷ R.hom₂ Y ≫ R.hom₂ X' ◁ lineMorphism R P Y Y' t t')
      (lineMorphism R P (X.comp Y) (X'.comp Y') (joined X.gens.length s t)
        (joined X'.gens.length s' t')) :=
  lineMorphism_hcomp R P X X' Y Y' s s' t t'

/-- The Gray product puts the colours of the front factor first, below and above. -/
theorem colour_box {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X X' : StepSequence LineLabel f f') (Y Y' : StepSequence LineLabel g g') (s s' t t' : ℕ → Γ) :
    HEq (T.grayProduct₂ (lineMorphism R P X X' s s') (lineMorphism R P Y Y' t t'))
      (lineMorphism R P (X.box Y) (X'.box Y') (joined X.gens.length s t)
        (joined X'.gens.length s' t')) :=
  lineMorphism_box R P X X' Y Y' s s' t t'

/-- A Gray category of a theory that is not constant. Its 2-morphism `S` is a strip of surface
between two lines, and the endomorphisms of `S` are the matrices of size four, which do not commute.
This Gray category does not belong to the constant theory. -/
theorem exists_colour_example :
    ∃ (A : AdjacencyReading strips) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (l : LineLabel (.id a) g) (l' : LineLabel g (.id a)) (T : GrayCategory.{0, 0, 0, 0})
      (_ : ∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g))
      (_ : ∀ a b (f g : T.Hom a b), Linear ℚ (f ⟶ g))
      (R : GrayRealisation (LineLabel.glyph (A := A)) (colours strips Bool ℚ) T),
      Module.finrank ℚ (R.hom₂ (strip l l') ⟶ R.hom₂ (strip l l')) = 16 ∧
      (∃ φ ψ : R.hom₂ (strip l l') ⟶ R.hom₂ (strip l l'), φ ≫ ψ ≠ ψ ≫ φ) ∧
      IsEmpty (GrayRealisation (LineLabel.glyph (A := A)) (ConstantTheory.theory strips ℚ) T) := by
  classical
  obtain ⟨A, a, g, l, l', -⟩ := exists_strip
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  obtain ⟨T, p, i, -, ⟨R⟩⟩ :=
    exists_realisation (LineLabel.isLineOrFold_glyph (A := A)) (colours strips Bool ℚ)
  have hd : Module.finrank ℚ (R.hom₂ (strip l l') ⟶ R.hom₂ (strip l l')) = 16 :=
    (finrank_hom R _ _).trans (by rw [Nat.card_eq_fintype_card]; rfl)
  let E := fun s t : Bool =>
    lineMorphism R P (strip l l') (strip l l') (fun _ => s) (fun _ => t)
  have h : ∀ s t w, E s t ≫ E t w = E s w := fun s t w =>
    (lineMorphism_comp R P _ _ _ _ _ _ _).trans (if_pos fun _ _ => rfl)
  refine ⟨A, a, g, l, l', T, p, i, R, hd, ⟨E true false, E false true, fun e => ?_⟩,
    ⟨fun S => absurd ((constant_finrank S _ _).symm.trans hd) (by decide)⟩⟩
  exact lineVector_ne P (fun _ => true) (fun _ => false) (j := 0)
    (show 0 < (strip l l').gens.length from two_pos) (show true ≠ false by decide)
    ((R.hom₃ (sphere P LineLabel.isLineOrFold_glyph (strip l l') (strip l l'))).injective
      ((h true false true).symm.trans (e.trans (h false true false))))

end Colours

end DefectTQFT.GrayRealisationSanity

end
