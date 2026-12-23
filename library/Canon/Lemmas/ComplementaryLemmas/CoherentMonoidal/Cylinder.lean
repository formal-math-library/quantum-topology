import Canon.AlgebraicTopology.Quasicategory.Operad.Commutativity
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Prisms
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Homotopies and maps out of cylinders

A map `K ⊗ Δ[1] ⟶ X` is a homotopy between its ends.  If its components are invertible and `X` is a
quasicategory, it has an inverse: both composites are constant up to a prism.

## Main definitions and results

* `ComplementaryLemmas.CoherentMonoidal.toHomotopy`: a map out of a cylinder as a homotopy.
* `ComplementaryLemmas.CoherentMonoidal.exists_inverse`: the inverse of a homotopy with invertible
  components.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat

namespace ComplementaryLemmas.CoherentMonoidal

variable {X K : SSet.{u}} {f g : K ⟶ X}

/-- A map out of a cylinder as a homotopy. -/
noncomputable def toHomotopy (h : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The component of the homotopy at a vertex. -/
theorem toHomotopy_component (h : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g)
    (x : K _⦋0⦌) : (toHomotopy h h₀ h₁).component x = MapEdge.component h h₀ h₁ x := by
  refine Edge.ext (SSet.yonedaEquiv.symm.injective ?_)
  refine (Homotopy.yonedaEquiv_symm_h_zero (toHomotopy h h₀ h₁) x).trans ?_
  exact (SSet.yonedaEquiv.symm_apply_apply _).symm

/-- The two ways to say that a homotopy into a quasicategory has invertible components. -/
theorem componentwiseInvertible_iff [Quasicategory X] (H : SSet.Homotopy f g) :
    H.ComponentwiseInvertible ↔ IsInvertibleTransformation H.h := by
  refine Iff.trans ?_ (MapEdge.isInvertibleTransformation_iff H.h H.h₀ H.h₁).symm
  refine forall_congr' fun x => ?_
  have e : H.component x = MapEdge.component H.h H.h₀ H.h₁ x := toHomotopy_component _ _ _ x
  rw [e]
  refine ⟨fun ⟨I⟩ => ?_, fun h => SSet.nonempty_invStruct_of_isIso_homMk _ h⟩
  exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    (SSet.isInvertibleEdge_of_left_right _ I.homInvId I.invHomId)

/-- **Inverses of homotopies**: a homotopy into a quasicategory with invertible components has an
inverse up to homotopies of families. -/
theorem exists_inverse [Quasicategory X] (H : SSet.Homotopy f g) (hH : H.ComponentwiseInvertible) :
    ∃ J : SSet.Homotopy g f, J.ComponentwiseInvertible ∧
      IsCompositeTransformation H.h J.h (fst K Δ[1] ≫ f) ∧
      IsCompositeTransformation J.h H.h (fst K Δ[1] ≫ g) := by
  have hH' := (componentwiseInvertible_iff H).1 hH
  obtain ⟨j, j₀, j₁, hj, hj'⟩ := MapEdge.exists_cls_comp_eq_id H.h H.h₀ H.h₁ hH'
  have := MapEdge.isIso_cls H.h H.h₀ H.h₁ hH'
  refine ⟨toHomotopy j j₀ j₁, (componentwiseInvertible_iff _).2 hj',
    (MapEdge.cls_comp_cls_iff H.h j _ H.h₀ H.h₁ j₀ j₁ (by simp) (by simp)).1 ?_,
    (MapEdge.cls_comp_cls_iff j H.h _ j₀ j₁ H.h₀ H.h₁ (by simp) (by simp)).1 ?_⟩
  · rw [MapEdge.cls_fst, ← cancel_mono (MapEdge.cls H.h H.h₀ H.h₁), Category.assoc, hj]
    simp
  · rw [MapEdge.cls_fst, hj]

end ComplementaryLemmas.CoherentMonoidal
