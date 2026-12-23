/-
Tests of the Gray category of a defect theory.
-/
import Canon.DefectTQFT.Gray.Category
import Canon.Lemmas.DefectTQFT.Examples.ConstantTheory
import Canon.Lemmas.DefectTQFT.Gray.LimitOperations
import Canon.Lemmas.DefectTQFT.Gray.OneWayLines
import Canon.Lemmas.DefectTQFT.Gray.SingleLine
import Canon.Lemmas.FurtherTheory.DefectColours.Products
import Canon.Lemmas.FurtherTheory.DefectColours.TwoLines
import Canon.Lemmas.FurtherTheory.GrayReadingRealise
import Canon.Lemmas.Supplements.DefectGray.LimitRealisation
import Mathlib.Tactic.NormNum

/-!
The cells of the Gray category of a theory are labels, words of surfaces and sequences of lines; if
only downward lines are allowed, these are the sequences of vertices of the generating set. A
3-morphism is a vector of the theory on any one sphere between its source and target. The operations
obey the laws of a Gray category, whatever orientations the lines may have.

For the constant theory every 3-morphism is a scalar, the identities and tensorators are one and the
compositions multiply. In the theory of colourings of the lines by the elements of a finite set a
3-morphism is a matrix indexed by the colours of the lines below and above: the identity is the
identity matrix, vertical composition is the product of matrices, the two products put the colours
of the first factor first, and the tensorator exchanges the colours of the two factors.
-/

noncomputable section

open CategoryTheory MonoidalCategory FurtherTheory SphereValues DefectColours

namespace DefectTQFT.GrayCategorySanity

universe v u

variable {D : DefectData.{u} 3} {k : Type v} [Field k] (O : Set ℤˣ)
  (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] {a b c : D.reading.data.D3}
  {f g h : SurfaceWord D.reading.data a b} {p q : SurfaceWord D.reading.data b c}

/-- The lines with an orientation in `O`. -/
abbrev Line {c d : D.reading.data.D3} (src tgt : SurfaceWord D.reading.data c d) : Type u :=
  {l : LineLabel src tgt // l.sign ∈ O}

section Cells

/-- The objects are the bulk labels, the identity of an object has no surface, and a composite of
1-morphisms lists the surfaces of the first one first. -/
theorem cells (v : (tPrime O Z).Hom₁ a b) (w : (tPrime O Z).Hom₁ b c) :
    (tPrime O Z).Obj = D.Label 3 ∧ ((tPrime O Z).id₁ a).letters = [] ∧
      ((tPrime O Z).comp₁ v w).letters = v.letters ++ w.letters :=
  ⟨rfl, rfl, rfl⟩

/-- The identity 2-morphism has no line, the composite of two lines lists the first one first. -/
theorem comp₂_gens (s : Step (Line O) f g) (t : Step (Line O) g h) :
    StepSequence.gens (G := Line O) ((tPrime O Z).id₂ f) = [] ∧
      StepSequence.gens (G := Line O)
        ((tPrime O Z).comp₂ (StepSequence.single s) (StepSequence.single t)) =
        [⟨(s.start, s.finish), s.src, s.tgt, s.gen⟩, ⟨(t.start, t.finish), t.src, t.tgt, t.gen⟩] :=
  ⟨rfl, rfl⟩

/-- The Gray product of two lines has the line of the first factor first. -/
theorem box₂_gens (s : Step (Line O) f g) (t : Step (Line O) p q) :
    StepSequence.gens (G := Line O)
        ((tPrime O Z).box₂ (StepSequence.single s) (StepSequence.single t)) =
      [⟨(s.start, s.finish), s.src, s.tgt, s.gen⟩, ⟨(t.start, t.finish), t.src, t.tgt, t.gen⟩] :=
  rfl

variable {G H : ∀ {c d : D.reading.data.D3}, SurfaceWord D.reading.data c d →
    SurfaceWord D.reading.data c d → Type u}

/-- The same sequence with other generators. -/
def mapGen (F : ∀ {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d},
    G src tgt → H src tgt) : ∀ {g : SurfaceWord D.reading.data a b},
      StepSequence G f g → StepSequence H f g
  | _, .nil => .nil
  | _, .cons p s => .cons (mapGen F p)
      ⟨s.start, s.finish, s.left, s.src, s.tgt, s.right, F s.gen, s.src_eq, s.tgt_eq⟩

/-- If only downward lines are allowed, the 2-morphisms are the sequences of vertices of the
generating set (3.4) of the source, with the same labels in the same order. -/
theorem exists_equiv_vertices :
    ∃ e : (tPrime {-1} Z).Hom₂ f g ≃ StepSequence LineVertex f g, ∀ X,
      (StepSequence.gens (G := LineVertex) (e X)).map (fun t => t.2.2.2.label) =
        (StepSequence.gens (G := Line {-1}) X).map fun t => t.2.2.2.1.label := by
  let F : ∀ {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d},
      Line {-1} src tgt → LineVertex src tgt := fun l =>
    ⟨l.1.label, l.1.fold_eq.trans (if_neg (by rw [show l.1.sign = -1 from l.2]; decide))⟩
  let F' : ∀ {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d},
      LineVertex src tgt → Line {-1} src tgt := fun v =>
    ⟨⟨v.label, -1, v.fold_eq.trans (if_neg (by decide)).symm⟩, rfl⟩
  have hF : ∀ {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d}
      (l : Line {-1} src tgt), F' (F l) = l := by
    rintro c d src tgt ⟨⟨x, ε, h⟩, hε⟩
    obtain rfl : ε = -1 := hε
    rfl
  have h₁ : ∀ {g : SurfaceWord D.reading.data a b} (X : StepSequence (Line {-1}) f g),
      mapGen F' (mapGen F X) = X := by
    intro g X
    induction X with
    | nil => rfl
    | cons p s ih => rw [mapGen, mapGen, ih, hF]
  have h₂ : ∀ {g : SurfaceWord D.reading.data a b} (X : StepSequence LineVertex f g),
      mapGen F (mapGen F' X) = X := by
    intro g X
    induction X with
    | nil => rfl
    | cons p s ih => exact congrArg (StepSequence.cons · _) ih
  refine ⟨⟨mapGen F, mapGen F', h₁, h₂⟩, fun X => ?_⟩
  change ((mapGen F X).gens.map _ = X.gens.map _)
  induction X with
  | nil => rfl
  | cons p s ih =>
    rw [mapGen, StepSequence.gens, StepSequence.gens, List.map_append, List.map_append, ih]
    rfl

/-- The orientations matter: in one phase with one surface `s` and one kind of line, on which it
begins, a downward line is needed to come from the empty word `e` to the surface, and an upward one
to come back. -/
theorem hom₂_orientation (O : Set ℤˣ) (Z : DefectObj OneWayLines.edge ⥤ ModuleCat.{0} ℚ) [Z.Braided]
    {e s : SurfaceWord OneWayLines.edge.reading.data () ()} (he : e.letters = [])
    (hs : s.letters = [((), 1)]) :
    (Nonempty ((tPrime O Z).Hom₂ e s) ↔ -1 ∈ O) ∧ (Nonempty ((tPrime O Z).Hom₂ s e) ↔ 1 ∈ O) :=
  ⟨OneWayLines.nonempty_down_iff _ he hs O, OneWayLines.nonempty_up_iff _ he hs O⟩

/-- There is only one reading of the defect data. -/
theorem eq_reading (A : AdjacencyReading D) : A = D.reading :=
  (exists_forall_adjacencyReading_eq D).choose_spec A

/-- So the source, target and folding maps in the structure are those of any reading. -/
theorem eq_of_reading (A : AdjacencyReading D) :
    HEq (tPrime O Z) (diagramOperations (A := A) (LineLabel.isLineOrFold_glyphOn O) Z) := by
  rw [eq_reading A]
  rfl

end Cells

section Vectors

/-- There is a sphere between any two parallel 2-morphisms. -/
theorem nonempty_sphereDiagram {a b : (tPrime O Z).Obj} {f g : (tPrime O Z).Hom₁ a b}
    (X X' : (tPrime O Z).Hom₂ f g) : Nonempty (SphereDiagram (LineLabel.glyphOn O) X X') :=
  (nonempty_presentation (LineLabel.isLineOrFold_glyphOn O)).map fun P =>
    sphere P (LineLabel.isLineOrFold_glyphOn O) X X'

/-- A 3-morphism is determined by its vector on any one sphere between its source and target, and
every vector there is one of a 3-morphism. -/
theorem exists_equiv_hom₃ {a b : (tPrime O Z).Obj} {f g : (tPrime O Z).Hom₁ a b}
    {X X' : (tPrime O Z).Hom₂ f g} (r : SphereDiagram (LineLabel.glyphOn O) X X') :
    ∃ e : (tPrime O Z).Hom₃ X X' ≃ₗ[k] Z.obj r.obj, ∀ φ, e φ = φ.1 r := by
  refine ⟨LinearEquiv.ofBijective ((LinearMap.proj r).comp (threeMorphisms _ Z X X').subtype)
    ⟨fun φ ψ h => Subtype.ext (funext fun r' => ?_), fun v => ⟨threeMorphisms.extend r v, ?_⟩⟩,
    fun _ => rfl⟩
  · rw [← φ.2 r r' _ (r.isTransition_transition r'), ← ψ.2 r r' _ (r.isTransition_transition r')]
    exact congrArg (Z.map (r.transition r')) h
  · change Z.map (r.transition r) v = v
    rw [← r.isTransition_id.eq_transition, Z.map_id]
    rfl

/-- The operations obey all laws of a linear Gray category. -/
theorem isCoherent : (tPrime O Z).IsCoherent :=
  (isLinearGrayCategory_diagramOperations Z (LineLabel.isLineOrFold_glyphOn O)).elim
    FurtherTheory.GrayRealisation.isCoherent

/-- Identities are neutral, vertical composition is associative and exchanges with the horizontal
one. -/
theorem comp₃_laws {X X' X₁ X₂ : (tPrime O Z).Hom₂ f g} {Y Y' Y₁ : (tPrime O Z).Hom₂ g h}
    (φ : (tPrime O Z).Hom₃ X X') (φ' : (tPrime O Z).Hom₃ X' X₁) (φ₁ : (tPrime O Z).Hom₃ X₁ X₂)
    (ψ : (tPrime O Z).Hom₃ Y Y') (ψ' : (tPrime O Z).Hom₃ Y' Y₁) :
    (tPrime O Z).comp₃ ((tPrime O Z).id₃ X) φ = φ ∧
      (tPrime O Z).comp₃ φ ((tPrime O Z).id₃ X') = φ ∧
      (tPrime O Z).comp₃ ((tPrime O Z).comp₃ φ φ') φ₁ =
        (tPrime O Z).comp₃ φ ((tPrime O Z).comp₃ φ' φ₁) ∧
      (tPrime O Z).hcomp₃ ((tPrime O Z).comp₃ φ φ') ((tPrime O Z).comp₃ ψ ψ') =
        (tPrime O Z).comp₃ ((tPrime O Z).hcomp₃ φ ψ) ((tPrime O Z).hcomp₃ φ' ψ') :=
  have H := isCoherent O Z
  ⟨H.id_comp₃ φ, H.comp₃_id φ, H.comp₃_assoc φ φ' φ₁, H.interchange φ φ' ψ ψ'⟩

/-- The tensorator is invertible, natural, and the identity if one of the two 2-morphisms is. -/
theorem tensorator_laws {X X' : (tPrime O Z).Hom₂ f g} {Y Y' : (tPrime O Z).Hom₂ p q}
    (φ : (tPrime O Z).Hom₃ X X') (ψ : (tPrime O Z).Hom₃ Y Y') :
    (∃ t, (tPrime O Z).comp₃ ((tPrime O Z).tensorator X Y) t = (tPrime O Z).id₃ _ ∧
        (tPrime O Z).comp₃ t ((tPrime O Z).tensorator X Y) = (tPrime O Z).id₃ _) ∧
      (tPrime O Z).comp₃ ((tPrime O Z).hcomp₃
          ((tPrime O Z).box₃ φ ((tPrime O Z).id₃ ((tPrime O Z).id₂ p)))
          ((tPrime O Z).box₃ ((tPrime O Z).id₃ ((tPrime O Z).id₂ g)) ψ))
          ((tPrime O Z).tensorator X' Y') =
        (tPrime O Z).comp₃ ((tPrime O Z).tensorator X Y) ((tPrime O Z).hcomp₃
          ((tPrime O Z).box₃ ((tPrime O Z).id₃ ((tPrime O Z).id₂ f)) ψ)
          ((tPrime O Z).box₃ φ ((tPrime O Z).id₃ ((tPrime O Z).id₂ q)))) ∧
      HEq ((tPrime O Z).tensorator ((tPrime O Z).id₂ f) Y)
        ((tPrime O Z).id₃ ((tPrime O Z).box₂ ((tPrime O Z).id₂ f) Y)) ∧
      HEq ((tPrime O Z).tensorator X ((tPrime O Z).id₂ p))
        ((tPrime O Z).id₃ ((tPrime O Z).box₂ X ((tPrime O Z).id₂ p))) :=
  have H := isCoherent O Z
  ⟨H.tensorator_invertible X Y, H.tensorator_natural φ ψ, H.tensorator_id_left f Y,
    H.tensorator_id_right X p⟩

end Vectors

section Constant

variable {X X' X₁ : (tPrime O (ConstantTheory.theory D k)).Hom₂ f g}

/-- The value on a sphere of a 3-morphism of the constant theory, a scalar. -/
def scalar (φ : (tPrime O (ConstantTheory.theory D k)).Hom₃ X X')
    (r : SphereDiagram (LineLabel.glyphOn O) X X') : k :=
  φ.1 r

/-- In the constant theory the identities and the tensorators are the scalar one. -/
theorem constant_id₃ {Y : (tPrime O (ConstantTheory.theory D k)).Hom₂ p q} :
    (∀ r, scalar O ((tPrime O (ConstantTheory.theory D k)).id₃ X) r = 1) ∧
      ∀ r, scalar O ((tPrime O (ConstantTheory.theory D k)).tensorator X Y) r = 1 := by
  have hO : (LineLabel.glyphOn (A := D.reading) O).IsLineOrFold := LineLabel.isLineOrFold_glyphOn O
  refine ⟨fun r => ?_, fun r => ?_⟩
  · obtain ⟨V, hV⟩ := BallExistence.product hO r.chart
    exact ((existsUnique_identity hO _ X).choose_spec.1 r V hV).trans (ConstantTheory.map_ε V.toHom)
  · obtain ⟨V, hV⟩ := BallExistence.crossing hO r.chart
    exact ((existsUnique_crossing hO _ X Y).choose_spec.1 r V hV).trans
      (ConstantTheory.map_ε V.toHom)

/-- In the constant theory vertical composition multiplies scalars. -/
theorem constant_comp₃ (φ : (tPrime O (ConstantTheory.theory D k)).Hom₃ X X')
    (ψ : (tPrime O (ConstantTheory.theory D k)).Hom₃ X' X₁) (r s t) :
    scalar O ((tPrime O (ConstantTheory.theory D k)).comp₃ φ ψ) t =
      scalar O φ r * scalar O ψ s := by
  have hO : (LineLabel.glyphOn (A := D.reading) O).IsLineOrFold := LineLabel.isLineOrFold_glyphOn O
  obtain ⟨V, hV⟩ := BallExistence.vcomp hO r.chart s.chart t.chart
  exact ((existsUnique_vcomp hO _ X X' X₁).choose_spec.1 φ ψ r s t V hV).trans
    (ConstantTheory.map_μ V.toHom _ _)

/-- In the constant theory horizontal composition multiplies scalars. -/
theorem constant_hcomp₃ {Y Y' : (tPrime O (ConstantTheory.theory D k)).Hom₂ g h}
    (φ : (tPrime O (ConstantTheory.theory D k)).Hom₃ X X')
    (ψ : (tPrime O (ConstantTheory.theory D k)).Hom₃ Y Y') (r s t) :
    scalar O ((tPrime O (ConstantTheory.theory D k)).hcomp₃ φ ψ) t =
      scalar O φ r * scalar O ψ s := by
  have hO : (LineLabel.glyphOn (A := D.reading) O).IsLineOrFold := LineLabel.isLineOrFold_glyphOn O
  obtain ⟨V, hV⟩ := BallExistence.hcomp hO r.chart s.chart t.chart
  exact ((existsUnique_hcomp hO _ X X' Y Y').choose_spec.1 φ ψ r s t V hV).trans
    (ConstantTheory.map_μ V.toHom _ _)

/-- In the constant theory the Gray product of 3-morphisms multiplies scalars. -/
theorem constant_box₃ {Y Y' : (tPrime O (ConstantTheory.theory D k)).Hom₂ p q}
    (φ : (tPrime O (ConstantTheory.theory D k)).Hom₃ X X')
    (ψ : (tPrime O (ConstantTheory.theory D k)).Hom₃ Y Y') (r s t) :
    scalar O ((tPrime O (ConstantTheory.theory D k)).box₃ φ ψ) t =
      scalar O φ r * scalar O ψ s := by
  have hO : (LineLabel.glyphOn (A := D.reading) O).IsLineOrFold := LineLabel.isLineOrFold_glyphOn O
  obtain ⟨V, hV⟩ := BallExistence.box hO r.chart s.chart t.chart
  exact ((existsUnique_box hO _ X X' Y Y').choose_spec.1 φ ψ r s t V hV).trans
    (ConstantTheory.map_μ V.toHom _ _)

end Constant

section Colours

variable {D : DefectData.{u} 3} (O : Set ℤˣ) {Γ : Type} [Inhabited Γ] [Finite Γ] {K : Type}
  [Field K] (P : Presentation (LineLabel.glyphOn (A := D.reading) O)) {a b c : D.reading.data.D3}
  {f g h : SurfaceWord D.reading.data a b} {p q : SurfaceWord D.reading.data b c}

/-- The 3-morphism of the theory of colourings with the colours `s` at the lines below and `t` at
those above. -/
def unit (X X' : StepSequence (Line O) f g) (s t : ℕ → Γ) :
    (tPrime O (colours D Γ K)).Hom₃ X X' :=
  (limitEquiv (LineLabel.isLineOrFold_glyphOn O) P (colours D Γ K) X X').symm
    (lineVector P X X' s t)

/-- Different colours below give different 3-morphisms. -/
theorem unit_ne (X X' : StepSequence (Line O) f g) {s s' : ℕ → Γ} (t t' : ℕ → Γ) {j : ℕ}
    (hj : j < X.gens.length) (h : s j ≠ s' j) :
    unit (K := K) O P X X' s t ≠ unit O P X X' s' t' :=
  (limitEquiv _ P (colours D Γ K) X X').symm.injective.ne (lineVector_ne P t t' hj h)

/-- In the theory of colourings the identity is the identity matrix: its entry at the colours `s`
below and `t` above is one if they agree at every line, and zero otherwise. -/
theorem colour_id₃ (X : StepSequence (Line O) f g) (s t : ℕ → Γ) :
    open Classical in
    coeff (N := P.sphere X X) (((tPrime O (colours D Γ K)).id₃ X).1
        (sphere P (LineLabel.isLineOrFold_glyphOn O) X X)) (lineState P X X s t) =
      if ∀ j < X.gens.length, s j = t j then 1 else 0 := by
  classical
  exact (congrArg (coeff · (lineState P X X s t))
    (limitEquiv_id₃ (LineLabel.isLineOrFold_glyphOn O) P (colours D Γ K) X)).trans
    (vec_idBall P X s t)

/-- Vertical composition multiplies matrices, the lower factor first: colours at the middle that
agree cancel, and others give zero. -/
theorem colour_comp₃ (X Y W : StepSequence (Line O) f g) (s t t' w : ℕ → Γ) :
    open Classical in
    (tPrime O (colours D Γ K)).comp₃ (unit O P X Y s t) (unit O P Y W t' w) =
      if ∀ j < Y.gens.length, t j = t' j then unit O P X W s w
      else (0 : threeMorphisms (LineLabel.glyphOn O) (colours D Γ K) X W) := by
  classical
  refine (limitEquiv (LineLabel.isLineOrFold_glyphOn O) P (colours D Γ K) X W).injective
    ((limitEquiv_comp₃ _ P _ _ _).trans ?_)
  rw [unit, unit, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  refine (bilin_vcomp P X Y W s t t' w).trans ?_
  let e := limitEquiv (LineLabel.isLineOrFold_glyphOn O) P (colours D Γ K) X W
  by_cases h : ∀ j < Y.gens.length, t j = t' j
  · exact (if_pos h).trans ((e.apply_symm_apply _).symm.trans (congrArg e (if_pos h).symm))
  · exact (if_neg h).trans ((map_zero e).symm.trans (congrArg e (if_neg h).symm))

/-- Horizontal composition puts the colours of the first factor first, below and above. -/
theorem colour_hcomp₃ (X X' : StepSequence (Line O) f g) (Y Y' : StepSequence (Line O) g h)
    (s s' t t' : ℕ → Γ) :
    (tPrime O (colours D Γ K)).hcomp₃ (unit O P X X' s s') (unit O P Y Y' t t') =
      unit O P (X.comp Y) (X'.comp Y') (joined X.gens.length s t)
        (joined X'.gens.length s' t') := by
  refine (limitEquiv (LineLabel.isLineOrFold_glyphOn O) P (colours D Γ K) _ _).injective
    ((limitEquiv_hcomp₃ _ P _ _ _).trans ?_)
  rw [unit, unit, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact (bilin_hcomp P X X' Y Y' s s' t t').trans (LinearEquiv.apply_symm_apply _ _).symm

/-- The Gray product puts the colours of the front factor first, below and above. -/
theorem colour_box₃ (X X' : StepSequence (Line O) f g) (Y Y' : StepSequence (Line O) p q)
    (s s' t t' : ℕ → Γ) :
    (tPrime O (colours D Γ K)).box₃ (unit O P X X' s s') (unit O P Y Y' t t') =
      unit O P (X.box Y) (X'.box Y') (joined X.gens.length s t)
        (joined X'.gens.length s' t') := by
  refine (limitEquiv (LineLabel.isLineOrFold_glyphOn O) P (colours D Γ K) _ _).injective
    ((limitEquiv_box₃ _ P _ _ _).trans ?_)
  rw [unit, unit, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact (bilin_box P X X' Y Y' s s' t t').trans (LinearEquiv.apply_symm_apply _ _).symm

/-- The tensorator takes the colours of the first factor, then the second, to those of the second,
then the first. -/
theorem colour_tensorator (X : StepSequence (Line O) f g) (Y : StepSequence (Line O) p q)
    (s t t' s' : ℕ → Γ) :
    open Classical in
    coeff (N := P.sphere ((X.box .nil).comp (StepSequence.box .nil Y))
          ((StepSequence.box .nil Y).comp (X.box .nil)))
        (((tPrime O (colours D Γ K)).tensorator X Y).1
          (sphere P (LineLabel.isLineOrFold_glyphOn O) _ _))
        (lineState P _ _ (joined X.gens.length s t) (joined Y.gens.length t' s')) =
      if (∀ j < X.gens.length, s j = s' j) ∧ ∀ j < Y.gens.length, t j = t' j then 1 else 0 := by
  classical
  exact (congrArg (coeff · (lineState P _ _ _ _))
    (limitEquiv_tensorator (LineLabel.isLineOrFold_glyphOn O) P (colours D Γ K) X Y)).trans
    (vec_crossing P X Y s t t' s')

end Colours

section Examples

variable {O}

/-- A real example: for a surface that begins on a line of one kind and ends on one of another, the
two lines, side by side, give different 2-morphisms in the two orders, so that interchange of
2-morphisms is not strict and the tensorator goes between different cells. -/
theorem exists_line_operations (hO : -1 ∈ O) :
    let T := tPrime O (ConstantTheory.theory ChartedSphere.strips k)
    ∃ (a : T.Obj) (g : T.Hom₁ a a) (X : T.Hom₂ (T.id₁ a) g) (Y : T.Hom₂ g (T.id₁ a)),
      T.comp₂ (T.box₂ X (T.id₂ g)) (T.box₂ (T.id₂ g) Y) ≠
        T.comp₂ (T.box₂ (T.id₂ (T.id₁ a)) Y) (T.box₂ X (T.id₂ (T.id₁ a))) := by
  obtain ⟨A, a, g, l, l', hl, hl', hs, hs', -⟩ := ChartedSphere.exists_strip
  obtain rfl := eq_reading A
  let s : Step (Line O) (.id a) g := ChartedSphere.alone ⟨l, hs ▸ hO⟩
  let s' : Step (Line O) g (.id a) := ChartedSphere.alone ⟨l', hs' ▸ hO⟩
  refine ⟨a, g, .single s, .single s', fun h => ?_⟩
  have h' := congrArg (fun U : StepSequence (Line O) _ _ =>
    (StepSequence.gens (G := Line O) U).map fun t => (t.2.2.2.1.label : Bool)) h
  change ([l.label, l'.label] : List Bool) = [l'.label, l.label] at h'
  rw [hl, hl'] at h'
  exact absurd (List.cons.inj h').1 (by decide)

/-- A real example in a theory that is not constant: for a 2-morphism `S` of two lines from the
empty word to itself, none of the three compositions is symmetric, and the tensorator of `S` with
`S` has a vanishing entry where the identity of two copies of `S` has one. -/
theorem exists_colour_operations (hO : -1 ∈ O) :
    ∃ (a : (DefectData.reading ChartedSphere.strips).data.D3)
      (S : StepSequence (Line O) (SurfaceWord.id a) (SurfaceWord.id a))
      (P : Presentation (LineLabel.glyphOn (A := DefectData.reading ChartedSphere.strips) O)),
      let T := tPrime O (colours ChartedSphere.strips Bool ℚ)
      let E := fun u v : Bool => unit (K := ℚ) O P S S (fun _ => u) fun _ => v
      let u := joined S.gens.length (fun _ => true) fun _ => false
      T.comp₃ (E true false) (E false true) ≠ T.comp₃ (E false true) (E true false) ∧
        T.hcomp₃ (E true true) (E false false) ≠ T.hcomp₃ (E false false) (E true true) ∧
        T.box₃ (E true true) (E false false) ≠ T.box₃ (E false false) (E true true) ∧
        coeff (N := P.sphere ((S.box .nil).comp (StepSequence.box .nil S))
            ((StepSequence.box .nil S).comp (S.box .nil)))
          ((T.tensorator S S).1 (sphere P (LineLabel.isLineOrFold_glyphOn O) _ _))
          (lineState P _ _ u u) = 0 ∧
        coeff (N := P.sphere (S.comp S) (S.comp S))
          ((T.id₃ (S.comp S)).1 (sphere P (LineLabel.isLineOrFold_glyphOn O) _ _))
          (lineState P _ _ u u) = 1 := by
  classical
  obtain ⟨A, a, g, l, l', -, -, hs, hs', -⟩ := ChartedSphere.exists_strip
  obtain rfl := eq_reading A
  obtain ⟨P⟩ := nonempty_presentation
    (LineLabel.isLineOrFold_glyphOn (A := DefectData.reading ChartedSphere.strips) O)
  let S : StepSequence (Line O) (SurfaceWord.id a) (SurfaceWord.id a) :=
    (StepSequence.single (ChartedSphere.alone ⟨l, hs ▸ hO⟩)).cons
      (ChartedSphere.alone ⟨l', hs' ▸ hO⟩)
  let A := DefectData.reading ChartedSphere.strips
  have hS : S.gens.length = 2 := rfl
  have h₂ : 0 < S.gens.length + S.gens.length := by omega
  refine ⟨a, S, P, ?_, ?_, ?_, ?_, ?_⟩
  · refine ne_of_eq_of_ne ((colour_comp₃ O P ..).trans (if_pos fun _ _ => rfl)) ?_
    refine ne_of_ne_of_eq ?_ ((colour_comp₃ O P ..).trans (if_pos fun _ _ => rfl)).symm
    exact unit_ne O P S S _ _ (j := 0) (by omega) (by simp)
  · rw [colour_hcomp₃, colour_hcomp₃]
    exact unit_ne O P _ _ _ _ (j := 0)
      (h₂.trans_eq (StepSequence.length_gens_comp (A := A) S S).symm)
      (by simp [joined, hS])
  · rw [colour_box₃, colour_box₃]
    exact unit_ne O P _ _ _ _ (j := 0) (h₂.trans_eq (length_box (A := A) S S).symm)
      (by simp [joined, hS])
  · refine (colour_tensorator O P ..).trans (if_neg ?_)
    rintro ⟨h₁, -⟩
    simpa using h₁ 0 (by omega)
  · exact (colour_id₃ O P ..).trans (if_pos fun _ _ => rfl)

/-- A real example of a line alone in a bulk, in a theory that sees it: for the defect data of one
phase and one line without surfaces, a single such line, with either orientation, is a 2-morphism of
the identity, and its 3-endomorphisms do not commute. -/
theorem exists_bulk_line_operations (ε : ℤˣ) :
    let T := tPrime {ε} (colours SingleLine.line Bool ℚ)
    ∃ (a : T.Obj) (X : T.Hom₂ (T.id₁ a) (T.id₁ a)),
      (StepSequence.gens (G := Line {ε}) (f := T.id₁ a) (g := T.id₁ a) X).length = 1 ∧
        ∃ φ ψ : T.Hom₃ X X, T.comp₃ φ ψ ≠ T.comp₃ ψ φ := by
  classical
  obtain ⟨P⟩ := nonempty_presentation
    (LineLabel.isLineOrFold_glyphOn (A := DefectData.reading SingleLine.line) {ε})
  obtain ⟨S, -, a, l, hf, -⟩ := (DefectData.reading SingleLine.line).line_sphere ()
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => (x.1 : Empty).elim
  let w := SurfaceWord.id (D := (DefectData.reading SingleLine.line).data) a
  let x : Line {ε} w w :=
    ⟨⟨(), ε, (hf.trans (if_pos rfl)).trans (ite_self (c := ε = 1) _).symm⟩, rfl⟩
  let X : StepSequence (Line {ε}) w w := .single (ChartedSphere.alone x)
  refine ⟨a, X, rfl, unit {ε} P X X (fun _ => true) fun _ => false,
    unit {ε} P X X (fun _ => false) fun _ => true, ?_⟩
  refine ne_of_eq_of_ne ((colour_comp₃ {ε} P ..).trans (if_pos fun _ _ => rfl)) ?_
  refine ne_of_ne_of_eq ?_ ((colour_comp₃ {ε} P ..).trans (if_pos fun _ _ => rfl)).symm
  exact unit_ne {ε} P X X _ _ (j := 0) Nat.one_pos (by simp)

end Examples

section Tensorator

variable {A : AdjacencyReading D} {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
  {g g' : SurfaceWord A.data b c} (X X' : StepSequence LineLabel f f')
  (Y Y' : StepSequence LineLabel g g')

/-- The tensorator goes from the composite in which the lines of `X` come before those of `Y` to the
one in which they come after them. -/
theorem tensorator_order (s : Step LineLabel f f') (t : Step LineLabel g g') :
    StepSequence.gens (G := LineLabel)
        (((StepSequence.single s).box (.nil (f := g))).comp
          (StepSequence.box (.nil (f := f')) (StepSequence.single t))) =
      [⟨(s.start, s.finish), s.src, s.tgt, s.gen⟩, ⟨(t.start, t.finish), t.src, t.tgt, t.gen⟩] ∧
    StepSequence.gens (G := LineLabel)
        ((StepSequence.box (.nil (f := f)) (StepSequence.single t)).comp
          ((StepSequence.single s).box (.nil (f := g')))) =
      [⟨(t.start, t.finish), t.src, t.tgt, t.gen⟩, ⟨(s.start, s.finish), s.src, s.tgt, s.gen⟩] :=
  ⟨rfl, rfl⟩

variable (P : Presentation (LineLabel.glyph (A := A)))

/-- Its member on the sphere of a presentation is the tensorator of the presentation. -/
theorem tensorator_component :
    (tensorator Z X Y).1 (P.sphereDiagram _ _) = (P.operations Z).tensorator X Y :=
  limitEquiv_tensorator LineLabel.isLineOrFold_glyph P Z X Y

/-- The tensorator with an identity is the identity 3-morphism, and every tensorator has an
inverse for the vertical composition. -/
theorem tensorator_identity :
    HEq ((tensorator Z (.nil (f := f)) Y).1 (P.sphereDiagram _ _))
        ((P.operations Z).id₃ (StepSequence.box (.nil (f := f)) Y)) ∧
      ∃ t, (P.operations Z).comp₃ ((tensorator Z X Y).1 (P.sphereDiagram _ _)) t =
          (P.operations Z).id₃ _ ∧
        (P.operations Z).comp₃ t ((tensorator Z X Y).1 (P.sphereDiagram _ _)) =
          (P.operations Z).id₃ _ := by
  have h := (P.isCoherent LineLabel.isLineOrFold_glyph).operations (Z := Z)
  obtain ⟨t, h₁, h₂⟩ := h.tensorator_invertible X Y
  refine ⟨(heq_of_eq (tensorator_component Z _ Y P)).trans (h.tensorator_id_left f Y), t, ?_, ?_⟩
  · exact (congrArg (fun u => (P.operations Z).comp₃ u t) (tensorator_component Z X Y P)).trans h₁
  · exact (congrArg (fun u => (P.operations Z).comp₃ t u) (tensorator_component Z X Y P)).trans h₂

variable {X X' Y Y'}

/-- The tensorator is natural: 3-morphisms of the two factors can be applied before the lines cross
or after. -/
theorem tensorator_natural (φ : (P.operations Z).Hom₃ X X') (ψ : (P.operations Z).Hom₃ Y Y') :
    let O := P.operations Z
    O.comp₃ (O.hcomp₃ (O.box₃ φ (O.id₃ (O.id₂ g))) (O.box₃ (O.id₃ (O.id₂ f')) ψ))
        ((tensorator Z X' Y').1 (P.sphereDiagram _ _)) =
      O.comp₃ ((tensorator Z X Y).1 (P.sphereDiagram _ _))
        (O.hcomp₃ (O.box₃ (O.id₃ (O.id₂ f)) ψ) (O.box₃ φ (O.id₃ (O.id₂ g')))) := by
  intro O
  have h := ((P.isCoherent LineLabel.isLineOrFold_glyph).operations (Z := Z)).tensorator_natural φ ψ
  exact (congrArg (fun u => O.comp₃ _ u) (tensorator_component Z X' Y' P)).trans (h.trans
    (congrArg (fun u => O.comp₃ u _) (tensorator_component Z X Y P)).symm)

variable (X Y)

/-- In the constant theory the tensorator is one on every sphere. -/
theorem constant_tensorator (r) :
    (tensorator (ConstantTheory.theory D k) X Y).1 r = (1 : k) := by
  obtain ⟨V, hV⟩ := BallExistence.crossing LineLabel.isLineOrFold_glyph r.chart
  exact ((existsUnique_crossing LineLabel.isLineOrFold_glyph _ X Y).choose_spec.1 r V hV).trans
    (ConstantTheory.map_ε V.toHom)

variable {Γ : Type} [Inhabited Γ] [Finite Γ] {K : Type} [Field K]

/-- In the theory of colourings the tensorator exchanges the colours of two groups of lines: the
colours `s` of the lines of `X` and `t` of those of `Y`, in this order at the bottom, arrive in the
other order on top. -/
theorem colours_tensorator (s t t' s' : ℕ → Γ)
    [Decidable ((∀ j < X.gens.length, s j = s' j) ∧ ∀ j < Y.gens.length, t j = t' j)] :
    coeff ((tensorator (colours D Γ K) X Y).1 (P.sphereDiagram _ _)) (lineState P _ _
        (joined X.gens.length s t) (joined Y.gens.length t' s')) =
      if (∀ j < X.gens.length, s j = s' j) ∧ ∀ j < Y.gens.length, t j = t' j then 1 else 0 :=
  (congrArg (fun v => coeff v _) (tensorator_component _ X Y P)).trans
    (vec_crossing P X Y s t t' s')

end Tensorator

end DefectTQFT.GrayCategorySanity

/-!
By default all lines may have either orientation. The structure for a smaller set `O` of
orientations is a full part of it: between diagrams whose lines have orientations in `O` it has the
same 3-morphisms, with the same identities, compositions and tensorators, because all of these
depend only on the drawings of the diagrams.
-/

namespace Supplements.GrayCategorySanity

open DefectTQFT DefectTQFT.GrayCategorySanity

universe v u

variable {D : DefectTQFT.DefectData.{u} 3} {k : Type v} [Field k]

section Redraw

variable {A : AdjacencyReading D} {a b c : A.data.D3} {f f' g h : SurfaceWord A.data a b}
  {p q : SurfaceWord A.data b c}
  {G H : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {γ : Glyph A G} {η : Glyph A H} (hγ : γ.IsLineOrFold) (hη : η.IsLineOrFold)
  (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]

/-- The picture of a cube with a hole depends only on the drawings of its two diagrams. -/
theorem cellMark_eq {X X' : StepSequence G f g} {W W' : StepSequence H f g}
    (e : X.drawing γ = W.drawing η) (e' : X'.drawing γ = W'.drawing η) :
    cellMark γ X X' = cellMark η W W' := by
  funext q
  simp only [cellMark, sphereMark, e, e']

/-- A sphere between two diagrams is one between all diagrams with the same drawings. -/
def redraw {X X' : StepSequence G f g} {W W' : StepSequence H f g}
    (e : X.drawing γ = W.drawing η) (e' : X'.drawing γ = W'.drawing η)
    (r : SphereDiagram γ X X') : SphereDiagram η W W' where
  obj := r.obj
  chart := ⟨r.chart.toHomeomorph, by
    rw [show sphereMark η W W' = sphereMark γ X X' from
      funext fun q => by simp only [sphereMark, e, e']]
    exact r.chart.exists_iso⟩
  isLineOrFold := hη

/-- The cylinders between two spheres remain the same. -/
theorem isTransition_redraw {X X' : StepSequence G f g} {W W' : StepSequence H f g}
    (e : X.drawing γ = W.drawing η) (e' : X'.drawing γ = W'.drawing η)
    {r r' : SphereDiagram γ X X'} {t : r.obj ⟶ r'.obj} (ht : r.IsTransition r' t) :
    (redraw hη e e' r).IsTransition (redraw hη e e' r') t := by
  unfold SphereDiagram.IsTransition
  rw [← cellMark_eq e e']
  exact ht

/-- The 3-morphisms between two diagrams depend only on the drawings. -/
def redrawEquiv {X X' : StepSequence G f g} {W W' : StepSequence H f g}
    (e : X.drawing γ = W.drawing η) (e' : X'.drawing γ = W'.drawing η) :
    threeMorphisms η Z W W' ≃ₗ[k] threeMorphisms γ Z X X' where
  toFun φ := ⟨fun r => φ.1 (redraw hη e e' r),
    fun _ _ _ ht => φ.2 _ _ _ (isTransition_redraw hη e e' ht)⟩
  invFun ψ := ⟨fun r => ψ.1 (redraw hγ e.symm e'.symm r),
    fun _ _ _ ht => ψ.2 _ _ _ (isTransition_redraw hγ e.symm e'.symm ht)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identities remain the same. -/
theorem redraw_id₃ {X : StepSequence G f g} {W : StepSequence H f g}
    (e : X.drawing γ = W.drawing η) :
    redrawEquiv hγ hη Z e e ((diagramOperations hη Z).id₃ W) = (diagramOperations hγ Z).id₃ X := by
  refine (existsUnique_identity hγ Z X).choose_spec.2 _ fun r V hV => ?_
  refine (existsUnique_identity hη Z W).choose_spec.1 (redraw hη e e r) V ?_
  rw [show productMark η W = productMark γ X from funext fun q => by simp only [productMark, e]]
  exact hV

/-- The vertical composites remain the same. -/
theorem redraw_comp₃ {X Y U : StepSequence G f g} {X' Y' U' : StepSequence H f g}
    (e : X.drawing γ = X'.drawing η) (e₁ : Y.drawing γ = Y'.drawing η)
    (e₂ : U.drawing γ = U'.drawing η) (φ : threeMorphisms η Z X' Y')
    (ψ : threeMorphisms η Z Y' U') :
    redrawEquiv hγ hη Z e e₂ ((diagramOperations hη Z).comp₃ φ ψ) =
      (diagramOperations hγ Z).comp₃ (redrawEquiv hγ hη Z e e₁ φ)
        (redrawEquiv hγ hη Z e₁ e₂ ψ) := by
  obtain ⟨P⟩ := nonempty_presentation hγ
  refine Subtype.ext (funext fun t => ?_)
  let r := sphere P hγ X Y
  let s := sphere P hγ Y U
  obtain ⟨V, hV⟩ := BallExistence.vcomp hγ r.chart s.chart t.chart
  refine Eq.trans ?_ ((existsUnique_vcomp hγ Z X Y U).choose_spec.1 _ _ r s t V hV).symm
  refine (existsUnique_vcomp hη Z X' Y' U').choose_spec.1 φ ψ (redraw hη e e₁ r)
    (redraw hη e₁ e₂ s) (redraw hη e e₂ t) V ?_
  rw [show vcompMark η X' Y' U' = vcompMark γ X Y U from funext fun q => by
    simp only [vcompMark, cellMark_eq e e₁, cellMark_eq e₁ e₂]]
  exact hV

/-- The horizontal composites remain the same. -/
theorem redraw_hcomp₃ {X X' : StepSequence G f g} {Y Y' : StepSequence G g h}
    {U U' : StepSequence H f g} {W W' : StepSequence H g h} (e : X.drawing γ = U.drawing η)
    (e' : X'.drawing γ = U'.drawing η) (e₁ : Y.drawing γ = W.drawing η)
    (e₁' : Y'.drawing γ = W'.drawing η) (e₂ : (X.comp Y).drawing γ = (U.comp W).drawing η)
    (e₂' : (X'.comp Y').drawing γ = (U'.comp W').drawing η)
    (φ : threeMorphisms η Z U U') (ψ : threeMorphisms η Z W W') :
    redrawEquiv hγ hη Z e₂ e₂' ((diagramOperations hη Z).hcomp₃ φ ψ) =
      (diagramOperations hγ Z).hcomp₃ (redrawEquiv hγ hη Z e e' φ)
        (redrawEquiv hγ hη Z e₁ e₁' ψ) := by
  obtain ⟨P⟩ := nonempty_presentation hγ
  refine Subtype.ext (funext fun t => ?_)
  let r := sphere P hγ X X'
  let s := sphere P hγ Y Y'
  obtain ⟨V, hV⟩ := BallExistence.hcomp hγ r.chart s.chart t.chart
  refine Eq.trans ?_ ((existsUnique_hcomp hγ Z X X' Y Y').choose_spec.1 _ _ r s t V hV).symm
  refine (existsUnique_hcomp hη Z U U' W W').choose_spec.1 φ ψ (redraw hη e e' r)
    (redraw hη e₁ e₁' s) (redraw hη e₂ e₂' t) V ?_
  rw [show hcompMark (cellPicture η U U') (cellPicture η W W') =
      hcompMark (cellPicture γ X X') (cellPicture γ Y Y') from funext fun q => by
    simp only [hcompMark, cellPicture, cellMark_eq e e', cellMark_eq e₁ e₁']]
  exact hV

/-- The Gray products remain the same. -/
theorem redraw_box₃ {X X' : StepSequence G f f'} {Y Y' : StepSequence G p q}
    {U U' : StepSequence H f f'} {W W' : StepSequence H p q} (e : X.drawing γ = U.drawing η)
    (e' : X'.drawing γ = U'.drawing η) (e₁ : Y.drawing γ = W.drawing η)
    (e₁' : Y'.drawing γ = W'.drawing η) (e₂ : (X.box Y).drawing γ = (U.box W).drawing η)
    (e₂' : (X'.box Y').drawing γ = (U'.box W').drawing η)
    (φ : threeMorphisms η Z U U') (ψ : threeMorphisms η Z W W') :
    redrawEquiv hγ hη Z e₂ e₂' ((diagramOperations hη Z).box₃ φ ψ) =
      (diagramOperations hγ Z).box₃ (redrawEquiv hγ hη Z e e' φ)
        (redrawEquiv hγ hη Z e₁ e₁' ψ) := by
  obtain ⟨P⟩ := nonempty_presentation hγ
  refine Subtype.ext (funext fun t => ?_)
  let r := sphere P hγ X X'
  let s := sphere P hγ Y Y'
  obtain ⟨V, hV⟩ := BallExistence.box hγ r.chart s.chart t.chart
  refine Eq.trans ?_ ((existsUnique_box hγ Z X X' Y Y').choose_spec.1 _ _ r s t V hV).symm
  refine (existsUnique_box hη Z U U' W W').choose_spec.1 φ ψ (redraw hη e e' r)
    (redraw hη e₁ e₁' s) (redraw hη e₂ e₂' t) V ?_
  rw [show boxMark η U U' W W' = boxMark γ X X' Y Y' from funext fun q => by
    simp only [boxMark, cellMark_eq e e', cellMark_eq e₁ e₁']]
  exact hV

/-- The tensorators remain the same. -/
theorem redraw_tensorator {X : StepSequence G f f'} {Y : StepSequence G p q}
    {U : StepSequence H f f'} {W : StepSequence H p q} (e : X.drawing γ = U.drawing η)
    (e₁ : Y.drawing γ = W.drawing η)
    (e₂ : ((X.box .nil).comp (StepSequence.box .nil Y)).drawing γ =
      ((U.box .nil).comp (StepSequence.box .nil W)).drawing η)
    (e₂' : ((StepSequence.box .nil Y).comp (X.box .nil)).drawing γ =
      ((StepSequence.box .nil W).comp (U.box .nil)).drawing η) :
    redrawEquiv hγ hη Z e₂ e₂' ((diagramOperations hη Z).tensorator U W) =
      (diagramOperations hγ Z).tensorator X Y := by
  refine (existsUnique_crossing hγ Z X Y).choose_spec.2 _ fun r V hV => ?_
  refine (existsUnique_crossing hη Z U W).choose_spec.1 (redraw hη e₂ e₂' r) V ?_
  rw [show crossingMark η U W = crossingMark γ X Y from funext fun q => by
    simp only [crossingMark, e, e₁]]
  exact hV

end Redraw

section Orientations

variable {a b c : D.reading.data.D3} {f f' g h : SurfaceWord D.reading.data a b}
  {p q : SurfaceWord D.reading.data b c}
  {G H : ∀ {c d : D.reading.data.D3}, SurfaceWord D.reading.data c d →
    SurfaceWord D.reading.data c d → Type u}

section MapGen

variable (F : ∀ {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d},
  G src tgt → H src tgt)

/-- Generator by generator. -/
theorem gens_mapGen (X : StepSequence G f g) :
    (mapGen F X).gens = X.gens.map fun t => ⟨t.1, t.2.1, t.2.2.1, F t.2.2.2⟩ := by
  induction X with
  | nil => rfl
  | cons p s ih =>
    rw [mapGen, StepSequence.gens, StepSequence.gens, List.map_append, ih]
    rfl

/-- Other generators in a composite. -/
theorem mapGen_comp (X : StepSequence G f g) {h : SurfaceWord D.reading.data a b}
    (Y : StepSequence G g h) : mapGen F (X.comp Y) = (mapGen F X).comp (mapGen F Y) := by
  induction Y with
  | nil => rfl
  | cons p s ih => exact congrArg (StepSequence.cons · _) ih

/-- Other generators in a Gray product. -/
theorem mapGen_box (X : StepSequence G f f') (Y : StepSequence G p q) :
    mapGen F (X.box Y) = (mapGen F X).box (mapGen F Y) := by
  have h₁ : ∀ {g : SurfaceWord D.reading.data a b} (X : StepSequence G f g),
      mapGen F (X.whiskerRight p) = (mapGen F X).whiskerRight p := by
    intro g X
    induction X with
    | nil => rfl
    | cons q s ih => exact congrArg (StepSequence.cons · _) ih
  have h₂ : ∀ {q : SurfaceWord D.reading.data b c} (X : StepSequence G p q),
      mapGen F (X.whiskerLeft f') = (mapGen F X).whiskerLeft f' := by
    intro q X
    induction X with
    | nil => rfl
    | cons q s ih => exact congrArg (StepSequence.cons · _) ih
  rw [StepSequence.box, mapGen_comp, h₁, h₂]
  rfl

/-- Other generators in a composite of Gray products. -/
theorem mapGen_comp_box {f₁ : SurfaceWord D.reading.data a b} {q₁ : SurfaceWord D.reading.data b c}
    (X : StepSequence G f f') (Y : StepSequence G p q) (X' : StepSequence G f' f₁)
    (Y' : StepSequence G q q₁) : mapGen F ((X.box Y).comp (X'.box Y')) =
      ((mapGen F X).box (mapGen F Y)).comp ((mapGen F X').box (mapGen F Y')) := by
  rw [mapGen_comp, mapGen_box, mapGen_box]

/-- Generators that are drawn alike may replace each other in a drawing. -/
theorem drawing_mapGen {γ : Glyph D.reading G} {η : Glyph D.reading H}
    (hF : ∀ {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d} (x : G src tgt),
      η (F x) = γ x) (X : StepSequence G f g) : (mapGen F X).drawing η = X.drawing γ := by
  have h : ∀ {g : SurfaceWord D.reading.data a b} (X : StepSequence G f g) (τ x : ℝ),
      (mapGen F X).drawingAt η τ x = X.drawingAt γ τ x := by
    intro g X τ x
    induction X with
    | nil => rfl
    | cons p s ih =>
      have hl : (mapGen F p).gens.length = p.gens.length := by rw [gens_mapGen, List.length_map]
      simp only [mapGen, StepSequence.drawingAt, Step.drawing, ih, hl, hF]
  funext x y
  have hl : (mapGen F X).gens.length = X.gens.length := by rw [gens_mapGen, List.length_map]
  simp only [StepSequence.drawing, hl, h]

/-- Different diagrams stay different if the generators do. -/
theorem mapGen_injective
    (hF : ∀ {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d},
      Function.Injective (F : G src tgt → H src tgt)) :
    Function.Injective (mapGen F : StepSequence G f g → StepSequence H f g) := by
  intro X
  induction X with
  | nil =>
    intro Y h
    cases Y with
    | nil => rfl
    | cons p s => cases h
  | cons p s ih =>
    intro Y h
    cases Y with
    | nil => cases h
    | cons p' s' =>
      obtain ⟨rfl, h₁, h₂⟩ := StepSequence.cons.inj h
      obtain rfl := ih (eq_of_heq h₁)
      refine congrArg (StepSequence.cons p) ?_
      obtain ⟨_, _, _, _, _, _, x, _, _⟩ := s
      obtain ⟨_, _, _, _, _, _, y, _, _⟩ := s'
      obtain ⟨rfl, rfl, h₃, h₄, h₅, h₆, h₇⟩ := Step.mk.inj (eq_of_heq h₂)
      cases h₃; cases h₄; cases h₅; cases h₆
      cases hF (eq_of_heq h₇)
      rfl

/-- A diagram can be written with the first generators if all its generators can. -/
theorem exists_mapGen_eq_iff (W : StepSequence H f g) :
    (∃ X, mapGen F X = W) ↔ ∀ t ∈ W.gens, t.2.2.2 ∈ Set.range (F : G t.2.1 t.2.2.1 → _) := by
  constructor
  · rintro ⟨X, rfl⟩ t ht
    rw [gens_mapGen, List.mem_map] at ht
    obtain ⟨t, -, rfl⟩ := ht
    exact ⟨t.2.2.2, rfl⟩
  · intro h
    induction W with
    | nil => exact ⟨.nil, rfl⟩
    | cons p s ih =>
      obtain ⟨X, rfl⟩ := ih fun t ht => h t (List.mem_append_left _ ht)
      obtain ⟨x, hx⟩ := h _ (List.mem_append_right _ (List.mem_singleton_self _))
      refine ⟨X.cons ⟨s.start, s.finish, s.left, s.src, s.tgt, s.right, x, s.src_eq, s.tgt_eq⟩, ?_⟩
      exact congrArg (fun y => StepSequence.cons (mapGen F X)
        ⟨s.start, s.finish, s.left, s.src, s.tgt, s.right, y, s.src_eq, s.tgt_eq⟩) hx

section Operations

variable {γ : Glyph D.reading G} {η : Glyph D.reading H} (hγ : γ.IsLineOrFold)
  (hη : η.IsLineOrFold)
  (hF : ∀ {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d} (x : G src tgt),
    η (F x) = γ x) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]

/-- The 3-morphisms between two diagrams are those between the diagrams with other generators that
are drawn alike. -/
def mapEquiv {X X' : StepSequence G f g} {W W' : StepSequence H f g} (e : mapGen F X = W)
    (e' : mapGen F X' = W') : threeMorphisms η Z W W' ≃ₗ[k] threeMorphisms γ Z X X' :=
  redrawEquiv hγ hη Z (e ▸ (drawing_mapGen F hF X).symm) (e' ▸ (drawing_mapGen F hF X').symm)

/-- The tensorators are the same too. -/
theorem mapEquiv_tensorator (X : StepSequence G f f') (Y : StepSequence G p q) :
    mapEquiv F hγ hη hF Z (mapGen_comp_box F X .nil .nil Y) (mapGen_comp_box F .nil Y X .nil)
        ((diagramOperations hη Z).tensorator (mapGen F X) (mapGen F Y)) =
      (diagramOperations hγ Z).tensorator X Y :=
  redraw_tensorator _ _ _ (drawing_mapGen F hF X).symm (drawing_mapGen F hF Y).symm ..

/-- So are the identities and the three compositions. -/
theorem mapEquiv_operations {X X' X₁ : StepSequence G f g} {Y Y' : StepSequence G g h}
    {V V' : StepSequence G p q} (φ : threeMorphisms η Z (mapGen F X) (mapGen F X'))
    (φ' : threeMorphisms η Z (mapGen F X') (mapGen F X₁))
    (ψ : threeMorphisms η Z (mapGen F Y) (mapGen F Y'))
    (χ : threeMorphisms η Z (mapGen F V) (mapGen F V')) :
    let T := diagramOperations hη Z
    let T' := diagramOperations hγ Z
    mapEquiv F hγ hη hF Z rfl rfl (T.id₃ (mapGen F X)) = T'.id₃ X ∧
      mapEquiv F hγ hη hF Z rfl rfl (T.comp₃ φ φ') =
        T'.comp₃ (mapEquiv F hγ hη hF Z rfl rfl φ) (mapEquiv F hγ hη hF Z rfl rfl φ') ∧
      mapEquiv F hγ hη hF Z (mapGen_comp F X Y) (mapGen_comp F X' Y') (T.hcomp₃ φ ψ) =
        T'.hcomp₃ (mapEquiv F hγ hη hF Z rfl rfl φ) (mapEquiv F hγ hη hF Z rfl rfl ψ) ∧
      mapEquiv F hγ hη hF Z (mapGen_box F X V) (mapGen_box F X' V') (T.box₃ φ χ) =
        T'.box₃ (mapEquiv F hγ hη hF Z rfl rfl φ) (mapEquiv F hγ hη hF Z rfl rfl χ) :=
  ⟨redraw_id₃ .., redraw_comp₃ .., redraw_hcomp₃ .., redraw_box₃ ..⟩

end Operations

end MapGen

variable (O : Set ℤˣ) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]

/-- A diagram whose lines have orientations in `O` is a 2-morphism of `T'_Z`. -/
def widen (X : StepSequence (Line O) f g) : StepSequence (Line Set.univ) f g :=
  mapGen (H := Line Set.univ) (fun l => ⟨l.1, trivial⟩) X

/-- No two of these diagrams become equal. -/
theorem widen_injective : Function.Injective
    (widen O : StepSequence (Line O) f g → StepSequence (Line Set.univ) f g) :=
  mapGen_injective _ fun h => Subtype.ext (Subtype.mk.inj h)

/-- These are the diagrams of `T'_Z` in which all lines have an orientation in `O`. -/
theorem exists_widen_eq_iff (W : StepSequence (Line Set.univ) f g) : (∃ X, widen O X = W) ↔
    ∀ t ∈ StepSequence.gens (G := Line Set.univ) W, t.2.2.2.1.sign ∈ O :=
  (exists_mapGen_eq_iff (G := Line O) (H := Line Set.univ) _ W).trans <| forall₂_congr fun t _ =>
    ⟨fun ⟨l, hl⟩ => hl ▸ l.2, fun h => ⟨⟨t.2.2.2.1, h⟩, rfl⟩⟩

/-- The 3-morphisms of `T'_Z` between diagrams whose lines have orientations in `O` are those of the
structure for `O`. -/
def restrict {X X' : StepSequence (Line O) f g} {W W' : StepSequence (Line Set.univ) f g}
    (e : widen O X = W) (e' : widen O X' = W') :
    threeMorphisms (LineLabel.glyphOn Set.univ) Z W W' ≃ₗ[k]
      threeMorphisms (LineLabel.glyphOn O) Z X X' :=
  mapEquiv (G := Line O) (H := Line Set.univ) (fun l => ⟨l.1, trivial⟩)
    (LineLabel.isLineOrFold_glyphOn O) (LineLabel.isLineOrFold_glyphOn Set.univ) (fun _ => rfl) Z
    e e'

/-- The identities, the three compositions and the tensorators of the structure for `O` are those of
`T'_Z`. -/
theorem restrict_operations {X X' X₁ : StepSequence (Line O) f g} {Y Y' : StepSequence (Line O) g h}
    {V V' : StepSequence (Line O) p q} (φ : (tPrime (Z := Z)).Hom₃ (widen O X) (widen O X'))
    (φ' : (tPrime (Z := Z)).Hom₃ (widen O X') (widen O X₁))
    (ψ : (tPrime (Z := Z)).Hom₃ (widen O Y) (widen O Y'))
    (χ : (tPrime (Z := Z)).Hom₃ (widen O V) (widen O V')) :
    (restrict O Z rfl rfl ((tPrime (Z := Z)).id₃ (widen O X)) = (tPrime O Z).id₃ X ∧
      restrict O Z rfl rfl ((tPrime (Z := Z)).comp₃ φ φ') =
        (tPrime O Z).comp₃ (restrict O Z rfl rfl φ) (restrict O Z rfl rfl φ') ∧
      restrict O Z (mapGen_comp _ X Y) (mapGen_comp _ X' Y') ((tPrime (Z := Z)).hcomp₃ φ ψ) =
        (tPrime O Z).hcomp₃ (restrict O Z rfl rfl φ) (restrict O Z rfl rfl ψ) ∧
      restrict O Z (mapGen_box _ X V) (mapGen_box _ X' V') ((tPrime (Z := Z)).box₃ φ χ) =
        (tPrime O Z).box₃ (restrict O Z rfl rfl φ) (restrict O Z rfl rfl χ)) ∧
      restrict O Z (mapGen_comp_box _ X .nil .nil V) (mapGen_comp_box _ .nil V X .nil)
          ((tPrime (Z := Z)).tensorator (widen O X) (widen O V)) = (tPrime O Z).tensorator X V :=
  have H : ∀ O, (LineLabel.glyphOn (A := D.reading) O).IsLineOrFold :=
    fun O => LineLabel.isLineOrFold_glyphOn O
  ⟨mapEquiv_operations (G := Line O) (H := Line Set.univ) _ (H _) (H _) (fun _ => rfl) Z φ φ' ψ χ,
    mapEquiv_tensorator (G := Line O) (H := Line Set.univ) _ (H _) (H _) (fun _ => rfl) Z X V⟩

/-- The sequence of oriented lines of a 2-morphism of `T'_Z`. -/
def lines (X : StepSequence (Line Set.univ) f g) : StepSequence LineLabel f g :=
  mapGen (G := Line Set.univ) (H := LineLabel) Subtype.val X

/-- The 2-morphisms of `T'_Z` are all sequences of lines, each with either orientation. -/
theorem lines_bijective :
    Function.Bijective (lines : (tPrime (Z := Z)).Hom₂ f g → StepSequence LineLabel f g) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨mapGen (G := LineLabel) (H := Line Set.univ) fun l => ⟨l, trivial⟩, ?_, ?_⟩
  · intro X
    change StepSequence (Line Set.univ) f g at X
    induction X with
    | nil => rfl
    | cons p s ih => exact congrArg (StepSequence.cons · _) ih
  · intro X
    induction X with
    | nil => rfl
    | cons p s ih => exact congrArg (StepSequence.cons · _) ih

/-- For example, in one phase with one surface `s` and one kind of line, on which it begins, there
are 2-morphisms from the empty word `e` to the surface, with a line that points down, and back, with
one that points up. -/
theorem nonempty_hom₂ (Z : DefectObj OneWayLines.edge ⥤ ModuleCat.{0} ℚ) [Z.Braided]
    {e s : SurfaceWord OneWayLines.edge.reading.data () ()} (he : e.letters = [])
    (hs : s.letters = [((), 1)]) :
    Nonempty ((tPrime (Z := Z)).Hom₂ e s) ∧ Nonempty ((tPrime (Z := Z)).Hom₂ s e) :=
  ⟨(hom₂_orientation _ Z he hs).1.2 trivial, (hom₂_orientation _ Z he hs).2.2 trivial⟩

/-- The tensorator of two sequences of lines is that of `T'_Z`. -/
theorem tensorator_lines (X : StepSequence (Line Set.univ) f f')
    (Y : StepSequence (Line Set.univ) p q) :
    mapEquiv (G := Line Set.univ) (H := LineLabel) Subtype.val
        (LineLabel.isLineOrFold_glyphOn Set.univ) LineLabel.isLineOrFold_glyph (fun _ => rfl) Z
        (mapGen_comp_box _ X .nil .nil Y) (mapGen_comp_box _ .nil Y X .nil)
        (tensorator Z (lines X) (lines Y)) = (tPrime (Z := Z)).tensorator X Y :=
  mapEquiv_tensorator ..

end Orientations

end Supplements.GrayCategorySanity

end
