import Canon.Bridge.Proofs.Skein.Ribbon.ShownPicture

/-!
# Coupons shown in a region

The picture in an embedded space shows a coupon only when all of it lies in the space. So moves in
a region ask that no other coupon reaches the region. This is kept by moves.

## Main definitions

* `RibbonSkein.OtherBridge.CouponsShown`: the coupons that meet a region lie in the space.

## Main results

* `RibbonSkein.OtherBridge.IsMovedIn.couponsShown`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph)
open Canon.Skein (RibbonPicture)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every coupon of the graph that reaches the image of the region lies in the embedded space. -/
def CouponsShown (φ : (EuclideanSpace ℝ (Fin 3)) → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (C : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' C →
    ∀ p' ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p' ∈ range φ

variable {φ : (EuclideanSpace ℝ (Fin 3)) → M} {C D : Set (EuclideanSpace ℝ (Fin 3))} {T T' :
    ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- Coupons shown in a region are shown in every part of it. -/
theorem CouponsShown.mono (h : CouponsShown φ T D) (hC : C ⊆ D) : CouponsShown φ T C :=
  fun c p hp hm => h c p hp (image_mono hC hm)

/-- Moves keep the coupons shown: a coupon outside the space has not been moved. -/
theorem IsMovedIn.couponsShown (h : IsMovedIn φ C T T') (hT : CouponsShown φ T D) :
    CouponsShown φ T' D := by
  intro c p hp hm p' hp'
  by_contra hne
  obtain ⟨⟨k, hk⟩, -⟩ := h.2.subst (motive := fun R =>
      ((fun r : Icc (0 : ℝ × ℝ) 1 => T'.1.coupon c r), T'.1.label c) ∈
        ((RibbonPicture.ofGraph T'.1).restrict (φ '' C)ᶜ).coupons →
      ((fun r : Icc (0 : ℝ × ℝ) 1 => T'.1.coupon c r), T'.1.label c) ∈ R.coupons) id
    ⟨⟨c, rfl⟩, ⟨p', hp'⟩, fun h' => hne (image_subset_range φ C h')⟩
  have e : ∀ r : Icc (0 : ℝ × ℝ) 1, T.1.coupon k r = T'.1.coupon c r :=
    congrFun (congrArg Prod.fst hk)
  exact hne (e ⟨p', hp'⟩ ▸ hT k p hp (e ⟨p, hp⟩ ▸ hm) p' hp')

/-- A point of a coupon in a region where coupons are shown lies on a coupon of the picture. -/
theorem CouponsShown.exists_coupon (h : CouponsShown φ T C) (hφ : Function.Injective φ) {q :
    (EuclideanSpace ℝ (Fin 3))}
    (hq : q ∈ couponSet φ T) (hC : q ∈ C) :
    ∃ c ∈ ((spacePicture φ T).restrict C).coupons, q ∈ range c.1 := by
  obtain ⟨k, p, hp, hk⟩ := mem_iUnion.1 hq
  choose f hf using fun r : Icc (0 : ℝ × ℝ) 1 => h k p hp (hk ▸ mem_image_of_mem φ hC) r r.2
  have hfq : f ⟨p, hp⟩ = q := hφ ((hf _).trans hk)
  refine ⟨(f, T.1.label k), ⟨⟨k, Prod.ext (funext fun r => (hf r).symm) rfl⟩, ⟨p, hp⟩, ?_⟩,
    ⟨p, hp⟩, hfq⟩
  show f ⟨p, hp⟩ ∈ C
  rw [hfq]
  exact hC

end RibbonSkein.OtherBridge
