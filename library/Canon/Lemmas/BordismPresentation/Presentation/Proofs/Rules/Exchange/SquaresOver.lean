/-
Squares over two pairs of components, moved and turned.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.BornPoints
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Square
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Opposite

/-!
# Squares over pairs of components

A square over two pairs of points has equal values forwards and backwards, and each handle of one
side passes a handle of the other read backwards.  Whether there is one depends only on the two
unordered pairs of components, does not depend on their order and is kept by diffeomorphisms of
the bottom surface.

## Main definitions

* `BordismPresentation.Surgery.Side.IsMixed`: the equations of indices one and two.
* `BordismPresentation.Surgery.HasSquareOver S p q`: the squares.

## Main results

* `HasSquareOver.congr`, `HasSquareOver.symm`, `HasSquareOver.of_diffeomorph`: the invariance.
-/

open scoped Manifold ContDiff
open Set CategoryTheory BordismB
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {K K' L M : ClosedOrientedManifold 2}

namespace Side

variable {X : K ⟶ M} {a b : C(Circle, M.carrier)}

/-- The handles of the second side read backwards pass those of the first. -/
def IsMixed (S : StandardPieces D Z) (A : Side X a b) {Y : K ⟶ M} (B : Side Y b a) : Prop :=
  A.snd ≫ (Hom.reverse B.snd : M ⟶ B.middle) = (Hom.reverse A.fst : A.middle ⟶ K) ≫ B.fst ∧
    S.el (.one A.belt₂ A.isBelt_snd) ≫ S.el (Piece.one B.belt₂ B.isBelt_snd).reverse =
      S.el (Piece.one A.belt₁ A.isBelt_fst).reverse ≫ S.el (.one B.belt₁ B.isBelt_fst)

variable (f : K'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier)
  (hf : K'.orientation.Preserves K.orientation f)

/-- A first handle moved along a diffeomorphism of the bottom surface. -/
theorem comm_moveBottom (x : K ⟶ L) :
    ((Hom.ofDiffeo f hf : K' ⟶ K) ≫ x) ≫
        (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L) : L ⟶ L) =
      (Hom.ofDiffeo f hf : K' ⟶ K) ≫ x := by
  rw [Hom.ofDiffeo_refl]
  exact Category.comp_id _

/-- The side moved along a diffeomorphism of the bottom surface. -/
@[reducible] def moveBottom (A : Side X a b) : Side ((Hom.ofDiffeo f hf : K' ⟶ K) ≫ X) a b where
  middle := A.middle
  fst := (Hom.ofDiffeo f hf : K' ⟶ K) ≫ A.fst
  snd := A.snd
  belt₁ := A.belt₁
  belt₂ := A.belt₂
  isBelt_fst := A.isBelt_fst.of_comm (comm_moveBottom f hf A.fst)
  isBelt_snd := A.isBelt_snd
  comp_eq := (Category.assoc _ _ _).trans
    (congrArg (fun z => (Hom.ofDiffeo f hf : K' ⟶ K) ≫ z) A.comp_eq)
  sameCircle := A.sameCircle
  carried := A.carried

/-- The moved first piece is a translate. -/
theorem isTranslate_moveBottom (A : Side X a b) :
    (Piece.one (A.moveBottom f hf).belt₁ (A.moveBottom f hf).isBelt_fst).IsTranslate f hf
      (Diffeomorph.refl (𝓡 2) A.middle.carrier ∞) (preserves_refl A.middle)
      (.one A.belt₁ A.isBelt_fst) :=
  ⟨comm_moveBottom f hf A.fst, rfl, .none, .some (SameCircle.refl _)⟩

variable (S : StandardPieces D Z)

/-- The value of the moved first piece. -/
theorem el_moveBottom (A : Side X a b) :
    S.el (.one (A.moveBottom f hf).belt₁ (A.moveBottom f hf).isBelt_fst) =
      S.mapOf _ (diffeoClasses.ofDiffeo f hf) ≫ S.el (.one A.belt₁ A.isBelt_fst) := by
  have e := S.natural_el _ _ _ _ (A.isTranslate_moveBottom f hf)
  rwa [S.mapOf_ofDiffeo_eq_id (Hom.ofDiffeo_refl _), Category.comp_id] at e

/-- The value of a moved side. -/
theorem value_moveBottom (A : Side X a b) :
    (A.moveBottom f hf).value S = S.mapOf _ (diffeoClasses.ofDiffeo f hf) ≫ A.value S :=
  by
  rw [value, value, el_moveBottom f hf S A, Category.assoc]

/-- The value of the moved first piece read backwards. -/
theorem el_reverse_moveBottom (A : Side X a b) :
    S.el (Piece.one (A.moveBottom f hf).belt₁ (A.moveBottom f hf).isBelt_fst).reverse ≫
        S.mapOf _ (diffeoClasses.ofDiffeo f hf) =
      S.el (Piece.one A.belt₁ A.isBelt_fst).reverse := by
  have e := S.natural_el _ _ _ _ (A.isTranslate_moveBottom f hf).reverse
  rw [S.mapOf_ofDiffeo_eq_id (Hom.ofDiffeo_refl _), Category.id_comp] at e
  exact e

variable {f hf S}

/-- Moved sides pass each other. -/
theorem IsMixed.moveBottom {A : Side X a b} {B : Side X b a} (h : IsMixed S A B) :
    IsMixed S (A.moveBottom f hf) (B.moveBottom f hf) := by
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · show _ = (Hom.reverse ((Hom.ofDiffeo f hf : K' ⟶ K) ≫ A.fst) : A.middle ⟶ K') ≫
      (Hom.ofDiffeo f hf : K' ⟶ K) ≫ B.fst
    rw [Hom.reverse_comp_eq, Hom.reverse_ofDiffeo, Category.assoc]
    exact congrArg (fun z => (Hom.reverse A.fst : A.middle ⟶ K) ≫ z)
      ((ClosedOrientedManifold.isoOfDiffeo f hf).inv_hom_id_assoc B.fst).symm
  · rw [el_moveBottom f hf S B, ← Category.assoc, el_reverse_moveBottom f hf S A]

end Side

/-- A square over two pairs of points: sides with the circles exchanged and with one value
forwards and backwards, which pass each other, the first handles standing on the components of
the two pairs. -/
def HasSquareOver (S : StandardPieces D Z) (p q : Bool → K.carrier) : Prop :=
  ∃ (M : ClosedOrientedManifold 2) (X : K ⟶ M) (a b : C(Circle, M.carrier)) (A : Side X a b)
    (B : Side X b a), Apart (some a) (some b) ∧ A.value S = B.value S ∧
      A.value S.op = B.value S.op ∧ Side.IsMixed S A B ∧ Side.IsMixed S B A ∧
      StandsOn A.fst A.belt₁ p ∧ StandsOn B.fst B.belt₁ q

namespace HasSquareOver

/-- Diffeomorphisms carry components to components. -/
theorem mem_component_iff (f : K'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) (z y : K'.carrier) :
    f z ∈ connectedComponent (f y) ↔ z ∈ connectedComponent y := by
  refine ⟨fun h => ?_, fun h =>
    f.toHomeomorph.continuous.image_connectedComponent_subset y ⟨z, h, rfl⟩⟩
  have h' := f.symm.toHomeomorph.continuous.image_connectedComponent_subset (f y) ⟨f z, h, rfl⟩
  change f.symm (f z) ∈ connectedComponent (f.symm (f y)) at h'
  rwa [f.symm_apply_apply, f.symm_apply_apply] at h'

variable {S : StandardPieces D Z} {p q : Bool → K.carrier}

/-- Only the components of each pair matter. -/
theorem congr (h : HasSquareOver S p q) {p' q' : Bool → K.carrier}
    (hp : ∀ z, (∃ i, z ∈ connectedComponent (p i)) ↔ ∃ i, z ∈ connectedComponent (p' i))
    (hq : ∀ z, (∃ i, z ∈ connectedComponent (q i)) ↔ ∃ i, z ∈ connectedComponent (q' i)) :
    HasSquareOver S p' q' := by
  obtain ⟨M, X, a, b, A, B, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨M, X, a, b, A, B, h₁, h₂, h₃, h₄, h₅, fun z => (h₆ z).trans (hp z),
    fun z => (h₇ z).trans (hq z)⟩

/-- The order of the pairs does not matter. -/
theorem symm (h : HasSquareOver S p q) : HasSquareOver S q p := by
  obtain ⟨M, X, a, b, A, B, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨M, X, b, a, B, A, h₁.symm, h₂.symm, h₃.symm, h₅, h₄, h₇, h₆⟩

/-- **Diffeomorphisms of the bottom surface keep squares.** -/
theorem of_diffeomorph (f : K'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier)
    (hf : K'.orientation.Preserves K.orientation f) {p' q' : Bool → K'.carrier}
    (h : HasSquareOver S (fun i => f (p' i)) fun i => f (q' i)) : HasSquareOver S p' q' := by
  obtain ⟨M, X, a, b, A, B, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  refine ⟨M, _, a, b, A.moveBottom f hf, B.moveBottom f hf, h₁, ?_, ?_, h₄.moveBottom,
    h₅.moveBottom, ?_, ?_⟩
  · rw [Side.value_moveBottom f hf S A, Side.value_moveBottom f hf S B, h₂]
  · rw [Side.value_moveBottom f hf S.op A, Side.value_moveBottom f hf S.op B, h₃]
  all_goals intro z
  · exact (linked_iff_of_comm (Side.comm_moveBottom f hf A.fst) z (A.belt₁ 1)).symm.trans
      ((h₆ (f z)).trans (exists_congr fun i => mem_component_iff f z (p' i)))
  · exact (linked_iff_of_comm (Side.comm_moveBottom f hf B.fst) z (B.belt₁ 1)).symm.trans
      ((h₇ (f z)).trans (exists_congr fun i => mem_component_iff f z (q' i)))

end HasSquareOver

end BordismPresentation.Surgery
