/-
Tests of the operations of a defect theory.
-/
import Canon.DefectTQFT.Gray.Evaluation
import Canon.DefectTQFT.Gray.ThreeMorphisms
import Canon.Lemmas.DefectTQFT.Examples.ConstantTheory
import Canon.Lemmas.DefectTQFT.Gray.BordismsCoherent
import Canon.Lemmas.DefectTQFT.Gray.NoSurfaces
import Canon.Lemmas.DefectTQFT.Gray.PresentationBordisms
import Canon.Lemmas.DefectTQFT.Gray.PresentationCoherent
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.DefectTQFT.Gray.Realise.IndependenceValues
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.DefectTQFT.Gray.SingleLine
import Canon.Lemmas.DefectTQFT.Gray.SphereTransition
import Canon.Lemmas.FurtherTheory.DefectColours.Products
import Canon.Lemmas.FurtherTheory.DefectColours.TwoLines
import Mathlib.Tactic.NormNum

/-!
The cells and the values of the compositions of the operations of a theory. The space of
3-morphisms is the limit over all representing spheres and every operation commutes with the
transition to another choice of spheres and balls; with a symmetric monoidal theory the operations
are those of a linear Gray category, and so they are if only lines that point down are allowed. For
the constant theory every 3-morphism is a scalar, the identities and tensorators are one and the
compositions multiply. For three walls around a line the two orders of two lines side by side are
different 2-morphisms.

In the theory of colourings of the lines by the elements of a finite set a 3-morphism is a matrix
indexed by the colours of the lines below and above: the identity is the identity matrix, vertical
composition is the product of matrices, the two products put the colours of the first factor
first, and the tensorator exchanges the colours of the two factors. A line alone in a bulk is seen
by this theory.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorProduct

namespace DefectTQFT.GrayEvaluationSanity

universe v u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
    (P : Presentation (LineLabel.glyph (A := A))) {k : Type v}
  [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Monoidal] {a b c : A.data.D3}
  {f g h : SurfaceWord A.data a b} {p q : SurfaceWord A.data b c}

/-- The objects are the bulk labels and the identity 1-morphism has no surface. -/
theorem cells : (P.operations Z).Obj = D.Label 3 ∧
    ((P.operations Z).id₁ a).letters = [] :=
  ⟨rfl, rfl⟩

/-- The composite of 1-morphisms lists the surfaces of the first one first. -/
theorem comp₁_letters (v : SurfaceWord A.data a b) (w : SurfaceWord A.data b c) :
    ((P.operations Z).comp₁ v w).letters = v.letters ++ w.letters :=
  rfl

/-- The identity 2-morphism has no line. -/
theorem id₂_gens : StepSequence.gens (G := LineLabel) ((P.operations Z).id₂ f) = [] :=
  rfl

/-- The horizontal composite of two single lines lists the first one first. -/
theorem comp₂_gens (s : Step LineLabel f g) (t : Step LineLabel g h) :
    StepSequence.gens (G := LineLabel)
        ((P.operations Z).comp₂ (StepSequence.single s) (StepSequence.single t)) =
      [⟨(s.start, s.finish), s.src, s.tgt, s.gen⟩, ⟨(t.start, t.finish), t.src, t.tgt, t.gen⟩] :=
  rfl

/-- The Gray product of two single lines has the line of the first factor first. -/
theorem box₂_gens (s : Step LineLabel f g) (t : Step LineLabel p q) :
    StepSequence.gens (G := LineLabel)
        ((P.operations Z).box₂ (StepSequence.single s) (StepSequence.single t)) =
      [⟨(s.start, s.finish), s.src, s.tgt, s.gen⟩, ⟨(t.start, t.finish), t.src, t.tgt, t.gen⟩] :=
  rfl

variable {X X' W : StepSequence LineLabel f g} {Y Y' : StepSequence LineLabel g h}

/-- A 3-morphism is a vector of the theory on the sphere of its source and target. -/
theorem hom₃ : (P.operations Z).Hom₃ X X' = Z.obj (P.sphere X X') :=
  rfl

/-- The identity is the image of the unit scalar in the product ball. -/
theorem id₃_eq : (P.operations Z).id₃ X = Z.map (P.idBall X).toHom (ε Z (1 : k)) :=
  rfl

/-- The vertical composite takes the lower 3-morphism in the first hole. -/
theorem comp₃_eq (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere X' W)) :
    (P.operations Z).comp₃ φ ψ =
      Z.map (P.vcomp X X' W).toHom (μ Z (P.sphere X X') (P.sphere X' W) (φ ⊗ₜ[k] ψ)) :=
  rfl

/-- The horizontal composite takes the first factor in the first hole. -/
theorem hcomp₃_eq (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')) :
    (P.operations Z).hcomp₃ φ ψ =
      Z.map (P.hcomp X X' Y Y').toHom (μ Z (P.sphere X X') (P.sphere Y Y') (φ ⊗ₜ[k] ψ)) :=
  rfl

/-- The Gray product takes the first factor in the first hole. -/
theorem box₃_eq {S S' : StepSequence LineLabel p q} (φ : Z.obj (P.sphere X X'))
    (ψ : Z.obj (P.sphere S S')) :
    (P.operations Z).box₃ φ ψ =
      Z.map (P.box X X' S S').toHom (μ Z (P.sphere X X') (P.sphere S S') (φ ⊗ₜ[k] ψ)) :=
  rfl

/-- The tensorator is the value on the crossing cube, a vector of the sphere between the two
orders. -/
theorem tensorator_eq {S : StepSequence LineLabel p q} :
    (P.operations Z).tensorator X S = Z.map (P.crossing X S).toHom (ε Z (1 : k)) :=
  rfl

/-- In the constant theory the identity 3-morphism is the scalar one. -/
theorem constant_id₃ :
    (P.operations (ConstantTheory.theory D k)).id₃ X = (1 : k) :=
  ConstantTheory.map_ε (P.idBall X).toHom

/-- In the constant theory vertical composition multiplies scalars. -/
theorem constant_comp₃ (x y : k) :
    (P.operations (ConstantTheory.theory D k)).comp₃ (X := X) (Y := X') (W := W) x y = x * y :=
  ConstantTheory.map_μ (P.vcomp X X' W).toHom x y

/-- In the constant theory horizontal composition multiplies scalars. -/
theorem constant_hcomp₃ (x y : k) :
    (P.operations (ConstantTheory.theory D k)).hcomp₃ (X := X) (X' := X') (Y := Y) (Y' := Y')
        x y = x * y :=
  ConstantTheory.map_μ (P.hcomp X X' Y Y').toHom x y

/-- In the constant theory the Gray product of 3-morphisms multiplies scalars. -/
theorem constant_box₃ {S S' : StepSequence LineLabel p q} (x y : k) :
    (P.operations (ConstantTheory.theory D k)).box₃ (X := X) (X' := X') (Y := S) (Y' := S')
        x y = x * y :=
  ConstantTheory.map_μ (P.box X X' S S').toHom x y

/-- In the constant theory the tensorator is the scalar one. -/
theorem constant_tensorator {S : StepSequence LineLabel p q} :
    (P.operations (ConstantTheory.theory D k)).tensorator X S = (1 : k) :=
  ConstantTheory.map_ε (P.crossing X S).toHom

section Choices

open TensorValue

variable (P' : Presentation (LineLabel.glyph (A := A)))

/-- The choice is harmless: any other spheres and balls give linearly isomorphic spaces of
3-morphisms, under which the identities, the three compositions and the tensorators agree. -/
theorem choice_independent :
    ∃ e : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y : StepSequence LineLabel f g),
        Z.obj (P.sphere X Y) ≃ₗ[k] Z.obj (P'.sphere X Y),
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : StepSequence LineLabel f g),
        e X X ((P.operations Z).id₃ X) = (P'.operations Z).id₃ X) ∧
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y W : StepSequence LineLabel f g)
        (φ : Z.obj (P.sphere X Y)) (ψ : Z.obj (P.sphere Y W)),
        e X W ((P.operations Z).comp₃ φ ψ) =
          (P'.operations Z).comp₃ (e X Y φ) (e Y W ψ)) ∧
      (∀ {a b : A.data.D3} {f g h : SurfaceWord A.data a b} (X X' : StepSequence LineLabel f g)
        (Y Y' : StepSequence LineLabel g h) (φ : Z.obj (P.sphere X X'))
        (ψ : Z.obj (P.sphere Y Y')),
        e (X.comp Y) (X'.comp Y') ((P.operations Z).hcomp₃ φ ψ) =
          (P'.operations Z).hcomp₃ (e X X' φ) (e Y Y' ψ)) ∧
      (∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
        (X X' : StepSequence LineLabel f f') (Y Y' : StepSequence LineLabel g g')
        (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')),
        e (X.box Y) (X'.box Y') ((P.operations Z).box₃ φ ψ) =
          (P'.operations Z).box₃ (e X X' φ) (e Y Y' ψ)) ∧
      ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
        (X : StepSequence LineLabel f f') (Y : StepSequence LineLabel g g'),
        e _ _ ((P.operations Z).tensorator X Y) = (P'.operations Z).tensorator X Y :=
  P.exists_hom₃Equiv P' LineLabel.isLineOrFold_glyph Z

variable (X X' W)

/-- The transition between the chosen spheres of two presentations. -/
abbrev transfer {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    (U U' : StepSequence LineLabel f g) : P.sphere U U' ⟶ P'.sphere U U' :=
  (P.sphereDiagram U U').transition (P'.sphereDiagram U U')

/-- It is the transfer of the chosen charts. -/
theorem isTransfer_transfer {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    (U U' : StepSequence LineLabel f g) : P.IsTransfer P' U U' (transfer P P' U U') :=
  ((P.sphereDiagram U U').isTransition_transition
    (P'.sphereDiagram U U')).isSphereTransfer

/-- The vertical composite is defined on the limit: the transition to the spheres of another
presentation carries it to the composite there. -/
theorem comp₃_transition (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere X' W)) :
    Z.map (transfer P P' X W) ((P.operations Z).comp₃ φ ψ) =
      (P'.operations Z).comp₃ (Z.map (transfer P P' X X') φ) (Z.map (transfer P P' X' W) ψ) := by
  have hm := P.vcomp_comp_transfer P' LineLabel.isLineOrFold_glyph.isLineOrTurn X X' W
    (isTransfer_transfer P P' X W) (isTransfer_transfer P P' X X') (isTransfer_transfer P P' X' W)
  show Z.map _ (bilin Z (P.vcomp X X' W).toHom φ ψ) = bilin Z (P'.vcomp X X' W).toHom _ _
  exact (bilin_comp Z _ _ φ ψ).symm.trans
    ((congrArg (fun m => bilin Z m φ ψ) hm).trans (bilin_tensorHom Z _ _ _ φ ψ))

variable (Y Y')

/-- So is the horizontal composite. -/
theorem hcomp₃_transition (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')) :
    Z.map (transfer P P' (X.comp Y) (X'.comp Y')) ((P.operations Z).hcomp₃ φ ψ) =
      (P'.operations Z).hcomp₃ (Z.map (transfer P P' X X') φ) (Z.map (transfer P P' Y Y') ψ) := by
  have hm := P.hcomp_comp_transfer P' LineLabel.isLineOrFold_glyph.isLineOrTurn X X' Y Y'
    (isTransfer_transfer P P' (X.comp Y) (X'.comp Y')) (isTransfer_transfer P P' X X')
    (isTransfer_transfer P P' Y Y')
  show Z.map _ (bilin Z (P.hcomp X X' Y Y').toHom φ ψ) = bilin Z (P'.hcomp X X' Y Y').toHom _ _
  exact (bilin_comp Z _ _ φ ψ).symm.trans
    ((congrArg (fun m => bilin Z m φ ψ) hm).trans (bilin_tensorHom Z _ _ _ φ ψ))

/-- So is the Gray product. -/
theorem box₃_transition {S S' : StepSequence LineLabel p q} (φ : Z.obj (P.sphere X X'))
    (ψ : Z.obj (P.sphere S S')) :
    Z.map (transfer P P' (X.box S) (X'.box S')) ((P.operations Z).box₃ φ ψ) =
      (P'.operations Z).box₃ (Z.map (transfer P P' X X') φ) (Z.map (transfer P P' S S') ψ) := by
  have hm := P.box_comp_transfer P' LineLabel.isLineOrFold_glyph.isLineOrTurn X X' S S'
    (isTransfer_transfer P P' (X.box S) (X'.box S')) (isTransfer_transfer P P' X X')
    (isTransfer_transfer P P' S S')
  show Z.map _ (bilin Z (P.box X X' S S').toHom φ ψ) = bilin Z (P'.box X X' S S').toHom _ _
  exact (bilin_comp Z _ _ φ ψ).symm.trans
    ((congrArg (fun m => bilin Z m φ ψ) hm).trans (bilin_tensorHom Z _ _ _ φ ψ))

/-- So are the identity and the tensorator. -/
theorem id₃_tensorator_transition {S : StepSequence LineLabel p q} :
    Z.map (transfer P P' X X) ((P.operations Z).id₃ X) = (P'.operations Z).id₃ X ∧
      Z.map (transfer P P' _ _) ((P.operations Z).tensorator X S) =
        (P'.operations Z).tensorator X S := by
  have hi := P.idBall_comp_transfer P' LineLabel.isLineOrFold_glyph.isLineOrTurn X
    (isTransfer_transfer P P' X X)
  have hc := P.crossing_comp_transfer P' LineLabel.isLineOrFold_glyph.isLineOrTurn X S
    (isTransfer_transfer P P' _ _)
  exact ⟨(vec_comp Z _ _).symm.trans (congrArg (vec Z) hi),
    (vec_comp Z _ _).symm.trans (congrArg (vec Z) hc)⟩

end Choices

section Axioms

variable (Z₀ : DefectObj D ⥤ ModuleCat.{v} k) [Z₀.Braided] (X X' W)

/-- A 3-morphism is an element of the limit over all representing diagrams and spheres: reading
the compatible families at the chosen sphere is a linear bijection. -/
theorem hom₃_limit :
    ∃ e : threeMorphisms LineLabel.glyph Z₀ X X' ≃ₗ[k] Z₀.obj (P.sphere X X'),
      ∀ φ, e φ = φ.1 (P.sphereDiagram X X') := by
  refine ⟨LinearEquiv.ofBijective ((LinearMap.proj (P.sphereDiagram X X')).comp
    (threeMorphisms LineLabel.glyph Z₀ X X').subtype) ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro φ ψ h
    refine Subtype.ext (funext fun r => ?_)
    rw [← φ.2 _ r _ ((P.sphereDiagram X X').isTransition_transition r),
      ← ψ.2 _ r _ ((P.sphereDiagram X X').isTransition_transition r)]
    exact congrArg (Z₀.map ((P.sphereDiagram X X').transition r)) h
  · intro v
    refine ⟨threeMorphisms.extend (P.sphereDiagram X X') v, ?_⟩
    show Z₀.map ((P.sphereDiagram X X').transition (P.sphereDiagram X X')) v = v
    rw [← (P.sphereDiagram X X').isTransition_id.eq_transition, CategoryTheory.Functor.map_id]
    rfl

/-- The operations of every symmetric monoidal theory are those of a linear Gray category. -/
theorem isLinearGrayCategory : (P.operations Z₀).IsLinearGrayCategory :=
  Presentation.isLinearGrayCategory_operations (P.isCoherent LineLabel.isLineOrFold_glyph) Z₀

/-- In every theory the identity 3-morphism is neutral and vertical composition associative. -/
theorem comp₃_laws {V : StepSequence LineLabel f g} (φ : Z₀.obj (P.sphere X X'))
    (ψ : Z₀.obj (P.sphere X' W)) (χ : Z₀.obj (P.sphere W V)) :
    (P.operations Z₀).comp₃ ((P.operations Z₀).id₃ X) φ = φ ∧
      (P.operations Z₀).comp₃ φ ((P.operations Z₀).id₃ X') = φ ∧
      (P.operations Z₀).comp₃ ((P.operations Z₀).comp₃ φ ψ) χ =
        (P.operations Z₀).comp₃ φ ((P.operations Z₀).comp₃ ψ χ) := by
  have h := (P.isCoherent LineLabel.isLineOrFold_glyph).operations (Z := Z₀)
  exact ⟨h.id_comp₃ φ, h.comp₃_id φ, h.comp₃_assoc φ ψ χ⟩

/-- The tensorator is invertible. -/
theorem tensorator_isInvertible {S : StepSequence LineLabel p q} :
    ∃ t, (P.operations Z₀).comp₃ ((P.operations Z₀).tensorator X S) t = (P.operations Z₀).id₃ _ ∧
      (P.operations Z₀).comp₃ t ((P.operations Z₀).tensorator X S) = (P.operations Z₀).id₃ _ :=
  ((P.isCoherent LineLabel.isLineOrFold_glyph).operations (Z := Z₀)).tensorator_invertible X S

end Axioms

section Printed

variable (A)

/-- The vertices of the printed generating set from `src` to `tgt`: the lines that point down. -/
abbrev PrintedLine : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d →
    Type u :=
  fun src tgt => {l : LineLabel src tgt // l.sign = -1}

/-- They are drawn as lines. -/
def printedGlyph : Glyph A (PrintedLine A) :=
  fun _ _ _ _ l => LineLabel.glyph l.1

/-- The narrower version: if the 2-morphisms are the sequences over the printed generating set
alone, without upward lines, then presentations exist, and for each of them every symmetric monoidal
theory gives a linear Gray category again. -/
theorem printed_isLinearGrayCategory :
    Nonempty (Presentation (printedGlyph A)) ∧
      ∀ (P : Presentation (printedGlyph A)) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided],
        (P.cellOperations Z).IsLinearGrayCategory := by
  have h : (printedGlyph A).IsLineOrFold := fun l => LineLabel.isLineOrFold_glyph l.1
  exact ⟨nonempty_presentation h,
    fun P Z _ => Presentation.isLinearGrayCategory_operations (P.isCoherent h) Z⟩

end Printed

/-- A real example: for a surface that begins on a line of one kind and ends on one of another there
are operations, in which the two lines, side by side, give different 2-morphisms in the two orders,
so that interchange of 2-morphisms is not strict and the tensorator goes between different cells. -/
theorem exists_line_operations :
    ∃ (A : AdjacencyReading FurtherTheory.ChartedSphere.strips) (a : A.data.D3)
      (g : SurfaceWord A.data a a) (X : StepSequence LineLabel (SurfaceWord.id (D := A.data) a) g)
      (Y : StepSequence LineLabel g (SurfaceWord.id (D := A.data) a))
      (P : Presentation (LineLabel.glyph (A := A))),
      let O := P.operations (ConstantTheory.theory FurtherTheory.ChartedSphere.strips k)
      O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ g) Y) ≠
        O.comp₂ (O.box₂ (O.id₂ (SurfaceWord.id (D := A.data) a)) Y)
          (O.box₂ X (O.id₂ (SurfaceWord.id (D := A.data) a))) := by
  obtain ⟨A, a, g, l, l', hl, hl', -⟩ := FurtherTheory.ChartedSphere.exists_strip
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  let w := SurfaceWord.id (D := A.data) a
  let s : Step LineLabel w g := ⟨a, a, w, w, g, w, l, rfl, (SurfaceWord.comp_id g).symm⟩
  let s' : Step LineLabel g w := ⟨a, a, w, g, w, w, l', (SurfaceWord.comp_id g).symm, rfl⟩
  refine ⟨A, a, g, .single s, .single s', P, fun h => ?_⟩
  have h' := congrArg (fun U : StepSequence LineLabel _ _ =>
    (StepSequence.gens (G := LineLabel) U).map fun t => (t.2.2.2.label : Bool)) h
  change ([l.label, l'.label] : List Bool) = [l'.label, l.label] at h'
  rw [hl, hl'] at h'
  exact absurd (List.cons.inj h').1 (by decide)

section Colours

open FurtherTheory.DefectColours

variable {Γ : Type} [Inhabited Γ] [Finite Γ] {K : Type} [Field K]

/-- In the theory of colourings the identity is the identity matrix: its entry at the colours `s`
below and `t` above is one if they agree at every line, and zero otherwise. -/
theorem colour_id₃ (X : StepSequence LineLabel f g) (s t : ℕ → Γ) :
    open Classical in
    coeff (N := P.sphere X X) ((P.operations (colours D Γ K)).id₃ X) (lineState P X X s t) =
      if ∀ j < X.gens.length, s j = t j then 1 else 0 := by
  classical
  exact vec_idBall P X s t

/-- Vertical composition multiplies matrices, the lower factor first: colours at the middle that
agree cancel, and others give zero. -/
theorem colour_comp₃ (X Y W : StepSequence LineLabel f g) (s t t' w : ℕ → Γ) :
    open Classical in
    (P.operations (colours D Γ K)).comp₃ (X := X) (Y := Y) (W := W)
        (lineVector (k := K) P X Y s t) (lineVector (k := K) P Y W t' w) =
      (if ∀ j < Y.gens.length, t j = t' j then lineVector (k := K) P X W s w else 0 :
        (colours D Γ K).obj (P.sphere X W)) := by
  classical
  exact bilin_vcomp P X Y W s t t' w

/-- Horizontal composition puts the colours of the first factor first, below and above. -/
theorem colour_hcomp₃ (X X' : StepSequence LineLabel f g) (Y Y' : StepSequence LineLabel g h)
    (s s' t t' : ℕ → Γ) :
    (P.operations (colours D Γ K)).hcomp₃ (X := X) (X' := X') (Y := Y) (Y' := Y')
        (lineVector (k := K) P X X' s s') (lineVector (k := K) P Y Y' t t') =
      lineVector (k := K) P (X.comp Y) (X'.comp Y') (joined X.gens.length s t)
        (joined X'.gens.length s' t') :=
  bilin_hcomp P X X' Y Y' s s' t t'

/-- The Gray product puts the colours of the front factor first, below and above. -/
theorem colour_box₃ (X X' : StepSequence LineLabel f g) (U U' : StepSequence LineLabel p q)
    (s s' t t' : ℕ → Γ) :
    (P.operations (colours D Γ K)).box₃ (X := X) (X' := X') (Y := U) (Y' := U')
        (lineVector (k := K) P X X' s s') (lineVector (k := K) P U U' t t') =
      lineVector (k := K) P (X.box U) (X'.box U') (joined X.gens.length s t)
        (joined X'.gens.length s' t') :=
  bilin_box P X X' U U' s s' t t'

/-- The tensorator takes the colours of the first factor, then the second, to those of the second,
then the first. -/
theorem colour_tensorator (X : StepSequence LineLabel f g) (U : StepSequence LineLabel p q)
    (s t t' s' : ℕ → Γ) :
    open Classical in
    coeff (N := P.sphere ((X.box .nil).comp (StepSequence.box .nil U))
          ((StepSequence.box .nil U).comp (X.box .nil)))
        ((P.operations (colours D Γ K)).tensorator X U)
        (lineState P _ _ (joined X.gens.length s t) (joined U.gens.length t' s')) =
      if (∀ j < X.gens.length, s j = s' j) ∧ ∀ j < U.gens.length, t j = t' j then 1 else 0 := by
  classical
  exact vec_crossing P X U s t t' s'

end Colours

/-- A real example in a theory that is not constant: for a 2-morphism `S` of two lines from the
empty word to itself, none of the three compositions is symmetric, and the tensorator of `S` with
`S` has a vanishing entry where the identity of two copies of `S` has one. -/
theorem exists_colour_operations :
    ∃ (A : AdjacencyReading FurtherTheory.ChartedSphere.strips) (a : A.data.D3)
      (S : StepSequence LineLabel (SurfaceWord.id (D := A.data) a) (SurfaceWord.id (D := A.data) a))
      (P : Presentation (LineLabel.glyph (A := A))),
      let Z := FurtherTheory.DefectColours.colours FurtherTheory.ChartedSphere.strips Bool ℚ
      let O := P.operations Z
      let n := S.gens.length
      let E := fun u v : Bool =>
        FurtherTheory.DefectColours.lineVector (k := ℚ) P S S (fun _ => u) (fun _ => v)
      let u := FurtherTheory.DefectColours.joined n (fun _ => true) (fun _ => false)
      n = 2 ∧
        O.comp₃ (X := S) (Y := S) (W := S) (E true false) (E false true) ≠
          O.comp₃ (X := S) (Y := S) (W := S) (E false true) (E true false) ∧
        O.hcomp₃ (X := S) (X' := S) (Y := S) (Y' := S) (E true true) (E false false) ≠
          O.hcomp₃ (X := S) (X' := S) (Y := S) (Y' := S) (E false false) (E true true) ∧
        O.box₃ (X := S) (X' := S) (Y := S) (Y' := S) (E true true) (E false false) ≠
          O.box₃ (X := S) (X' := S) (Y := S) (Y' := S) (E false false) (E true true) ∧
        FurtherTheory.DefectColours.coeff (N := P.sphere ((S.box .nil).comp
              (StepSequence.box .nil S)) ((StepSequence.box .nil S).comp (S.box .nil)))
            (O.tensorator S S) (FurtherTheory.DefectColours.lineState P _ _ u u) = 0 ∧
        FurtherTheory.DefectColours.coeff (N := P.sphere (S.comp S) (S.comp S))
            (O.id₃ (S.comp S)) (FurtherTheory.DefectColours.lineState P _ _ u u) = 1 := by
  classical
  obtain ⟨A, a, S, hS, -, -, ⟨P⟩⟩ := FurtherTheory.DefectColours.exists_two_lines
  refine ⟨A, a, S, P, hS, ?_, ?_, ?_, ?_, ?_⟩
  · rw [colour_comp₃, colour_comp₃, if_pos fun _ _ => rfl, if_pos fun _ _ => rfl]
    exact FurtherTheory.DefectColours.lineVector_ne P _ _ (j := 0) (by omega) (by simp)
  · rw [colour_hcomp₃, colour_hcomp₃]
    exact FurtherTheory.DefectColours.lineVector_ne P _ _ (j := 0)
      ((show 0 < S.gens.length + S.gens.length by omega).trans_eq
        (StepSequence.length_gens_comp (A := A) S S).symm)
      (by simp [FurtherTheory.DefectColours.joined, hS])
  · rw [colour_box₃, colour_box₃]
    exact FurtherTheory.DefectColours.lineVector_ne P _ _ (j := 0)
      ((show 0 < S.gens.length + S.gens.length by omega).trans_eq
        (FurtherTheory.DefectColours.length_box (A := A) S S).symm)
      (by simp [FurtherTheory.DefectColours.joined, hS])
  · rw [colour_tensorator, if_neg]
    rintro ⟨h₁, -⟩
    simpa using h₁ 0 (by omega)
  · rw [colour_id₃, if_pos fun _ _ => rfl]

open FurtherTheory.DefectColours in
/-- A real example of a line alone in a bulk, in a theory that sees it: for the defect data of one
phase and one line without surfaces, a single such line, with either orientation, is a 2-morphism of
the identity, and its 3-endomorphisms do not commute. -/
theorem exists_bulk_line_operations (ε : ℤˣ) :
    ∃ (A : AdjacencyReading SingleLine.line) (a : A.data.D3)
      (X : StepSequence LineLabel (SurfaceWord.id (D := A.data) a) (SurfaceWord.id (D := A.data) a))
      (P : Presentation (LineLabel.glyph (A := A))),
      let O := P.operations (colours SingleLine.line Bool ℚ)
      X.gens.map (fun t => t.2.2.2.sign) = [ε] ∧
        ∃ φ ψ : O.Hom₃ (a := a) (b := a) X X, O.comp₃ φ ψ ≠ O.comp₃ ψ φ := by
  classical
  obtain ⟨A⟩ := exists_adjacencyReading SingleLine.line
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  obtain ⟨S, -, a, l, hf, -⟩ := A.line_sphere ()
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => (x.1 : Empty).elim
  let w := SurfaceWord.id (D := A.data) a
  let s : Step LineLabel w w :=
    .ofBulk ⟨(), ε, (hf.trans (if_pos rfl)).trans (ite_self (c := ε = 1) _).symm⟩
  refine ⟨A, a, .single s, P, rfl, lineVector P _ _ (fun _ => true) fun _ => false,
    lineVector P _ _ (fun _ => false) fun _ => true, ?_⟩
  refine ne_of_eq_of_ne ((bilin_vcomp P _ _ _ _ _ _ _).trans (if_pos fun _ _ => rfl)) ?_
  refine ne_of_ne_of_eq ?_ ((bilin_vcomp P _ _ _ _ _ _ _).trans (if_pos fun _ _ => rfl)).symm
  exact lineVector_ne P _ _ (j := 0) Nat.one_pos (by simp)

end DefectTQFT.GrayEvaluationSanity

end
