/-
Surface groups of a band side keep injective where the closed part does.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.NotCyclic
import Canon.Lemmas.GroupTheory.TreeAction.SurfaceIndecomposable

/-!
# Surface groups in the group of a band side

In the free product of a group with a free group each closed surface group is conjugate into the
first factor, so a homomorphism that is injective there is injective on all of them.  This is what
`CyclicSurgery.Split.not_isCyclic_filling` asks of a band side.

## Main results

* `CyclicSurgery.injective_comp_of_injective_inl`
-/

open Function
open Canon (SurfaceWord.orientableWord)

namespace CyclicSurgery

/-- **Surface groups in `B * F`.** A homomorphism of `B * F` that is injective on `B` is injective
on each closed surface group of positive genus in it. -/
theorem injective_comp_of_injective_inl {B U G : Type} [Group B] [Group G]
    (f : Monoid.Coprod B (FreeGroup U) →* G) (hf : Injective (f.comp Monoid.Coprod.inl)) {n : ℕ}
    (hn : 1 ≤ n)
    (φ : PresentedGroup {SurfaceWord.orientableWord n} →* Monoid.Coprod B (FreeGroup U))
    (hφ : Injective φ) : Injective (f.comp φ) := by
  obtain ⟨π, hπ, hker⟩ := exists_presenting_hom
    (MulEquiv.refl (PresentedGroup {SurfaceWord.orientableWord n}))
  obtain ⟨x, hx⟩ := TreeAction.exists_conj_mem_range_inl_orientableWord (by omega : n ≠ 0) π hπ
    hker φ hφ
  refine (injective_iff_map_eq_one _).2 fun c hc => hφ ?_
  obtain ⟨b, hb⟩ := hx c
  have hb1 : b = 1 := hf (by
    rw [MonoidHom.comp_apply, hb, map_mul, map_mul, show f (φ c) = 1 from hc, mul_one, ← map_mul,
      inv_mul_cancel, map_one, map_one])
  rw [hb1, map_one] at hb
  rw [map_one]
  exact (conj_eq_one_iff (a := x⁻¹) (b := φ c)).1 (by rw [inv_inv]; exact hb.symm)

end CyclicSurgery
