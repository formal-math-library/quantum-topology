import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical
import Canon.Lemmas.ClassicalLanglands.CurveField.Approximation

/-!
# Simple poles span first cohomology

A curve has infinitely many places, and a form that vanishes at all of them is zero. By Serre
duality the classes of the adeles with a simple pole at one place and zero elsewhere therefore
span the first cohomology of the structure family. These classes are the tangent vectors of the
Abel–Jacobi map, so this says that its image generates the Jacobian infinitesimally, equivalently
that pullback of invariant forms along it is injective.

## Main results

* `CurveField.infinite_place`: a curve has infinitely many places.
* `CurveField.eq_zero_of_placeResidue_simplePole`: a regular form killing all simple poles is zero.
* `CurveField.span_simplePole_eq_top`: simple poles span first cohomology.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- A curve has infinitely many places. -/
theorem infinite_place : Infinite (Place k K) := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  have hne : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c h =>
    ht (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap c)
  have htr : ∀ c : k, Transcendental k (t - algebraMap k K c)⁻¹ := fun c h => by
    refine ht ?_
    simpa using (IsAlgebraic.inv_iff.1 h).add (isAlgebraic_algebraMap c)
  choose p hp using fun c : k => exists_notMem_ring (htr c)
  have hpos : ∀ c : k, 0 < ord (p c) (t - algebraMap k K c) := fun c => by
    have h := hp c
    rw [mem_ring_iff _ (inv_ne_zero (hne c)), ord_inv] at h
    omega
  refine Infinite.of_injective p fun c c' h => ?_
  by_contra hcc
  have hd : (t - algebraMap k K c') + -(t - algebraMap k K c) = algebraMap k K (c - c') := by
    rw [map_sub]
    ring
  have hd0 : algebraMap k K (c - c') ≠ 0 := by
    rw [ne_eq, map_eq_zero, sub_eq_zero]
    exact hcc
  have hneg : ord (p c) (-(t - algebraMap k K c)) = ord (p c) (t - algebraMap k K c) := by
    have h1 := ord_mul (p c) (neg_ne_zero.2 (one_ne_zero (α := K))) (hne c)
    have h2 := ord_algebraMap (p c) (-1 : k)
    rw [map_neg, map_one] at h2
    rw [neg_one_mul, h2, zero_add] at h1
    exact h1
  have h1 := hpos c
  have h2 : 0 < ord (p c) (t - algebraMap k K c') := h ▸ hpos c'
  have h3 := le_ord_add (p c) (f := t - algebraMap k K c') (g := -(t - algebraMap k K c))
    (hd ▸ hd0)
  rw [hd, ord_algebraMap, hneg] at h3
  omega

variable [CharZero k]

/-- A regular form whose product with a simple pole has no residue vanishes there. -/
theorem formOrder_ne_zero_of_placeResidue {x : Place k K} {π : K} (hπ0 : π ≠ 0)
    (hπ : ord x π = 1) {η : Ω[K⁄k]} (hη : η ≠ 0) (hreg : η ∈ regularForms x)
    (hres : placeResidue x (π⁻¹ • η) = 0) : formOrder x η ≠ 0 := by
  intro h0
  obtain ⟨f, hf⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one x hπ) η
  rw [← hf] at hreg
  have hfx : f ∈ x.ring := (smul_D_mem_regularForms_iff x hπ f).1 hreg
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_ord_pos x hfx
  -- the residue of `π⁻¹ η` is the value of `f` at `x`
  have hfc : π⁻¹ * (f - algebraMap k K c) ∈ x.ring := by
    rcases eq_or_ne (f - algebraMap k K c) 0 with h | h
    · rw [h, mul_zero]
      exact zero_mem _
    · rw [mem_ring_iff x (mul_ne_zero (inv_ne_zero hπ0) h), ord_mul x (inv_ne_zero hπ0) h,
        ord_inv, hπ]
      have := hc.resolve_left (sub_ne_zero.1 h)
      omega
  have hsplit : π⁻¹ • η = (π⁻¹ * (f - algebraMap k K c)) • D k K π + c • (π⁻¹ • D k K π) := by
    rw [← hf, smul_smul, ← algebraMap_smul K c, smul_smul, ← add_smul]
    congr 1
    ring
  rw [hsplit, map_add, placeResidue_eq_zero ((smul_D_mem_regularForms_iff x hπ _).2 hfc),
    map_smul, placeResidue_inv_smul_D x hπ, zero_add, smul_eq_mul, mul_one] at hres
  subst hres
  rw [map_zero, sub_zero] at hfc
  have h1 : π⁻¹ • η ∈ regularForms x := by
    rw [← hf, smul_smul]
    exact (smul_D_mem_regularForms_iff x hπ _).2 hfc
  rw [smul_mem_regularForms_iff x hη, h0, mem_ordGE] at h1
  have := h1.resolve_left (inv_ne_zero hπ0)
  rw [ord_inv, hπ] at this
  omega

/-- A regular form killing every simple pole is zero. -/
theorem eq_zero_of_placeResidue_simplePole {η : Ω[K⁄k]} (hreg : ∀ x : Place k K, η ∈ regularForms x)
    (hres : ∀ (x : Place k K) (π : K), ord x π = 1 → placeResidue x (π⁻¹ • η) = 0) : η = 0 := by
  by_contra hη
  have := infinite_place (k := k) (K := K)
  refine Set.infinite_univ ((finite_setOf_formOrder_ne_zero η).subset fun x _ => ?_)
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  exact formOrder_ne_zero_of_placeResidue hπ0 hπ hη (hreg x) (hres x π hπ)

open scoped Classical in
/-- **Simple poles span first cohomology.** -/
theorem span_simplePole_eq_top :
    Submodule.span k {z : H1 (regular : Place k K → Submodule k K) | ∃ (x : Place k K) (π : K),
      ord x π = 1 ∧ z = Submodule.Quotient.mk
        ⟨Pi.single x π⁻¹, single_mem_adeles_regular x π⁻¹⟩} = ⊤ := by
  by_contra hne
  obtain ⟨μ, hμ, hμz⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  obtain ⟨⟨φ, hφ⟩, he⟩ := (bijective_dualityPairing (isLatticeFamily_regular (k := k) (K := K))).2 μ
  refine hμ ?_
  suffices φ = 0 by
    subst this
    rw [← he]
    exact map_zero _
  refine LinearMap.ext_ring ?_
  rw [LinearMap.zero_apply]
  refine eq_zero_of_placeResidue_simplePole
    (fun x => hφ x 1 (mem_regular.2 (one_mem x.ring))) fun x π hπ => ?_
  have h : μ (Submodule.Quotient.mk ⟨Pi.single x π⁻¹, single_mem_adeles_regular x π⁻¹⟩) = 0 :=
    (Submodule.mem_bot k).1 (hμz ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, π, hπ, rfl⟩))
  rw [← he] at h
  change formPairing (isLatticeFamily_regular (k := k) (K := K)) φ
    ⟨Pi.single x π⁻¹, single_mem_adeles_regular x π⁻¹⟩ = 0 at h
  rw [formPairing_apply, finsum_eq_single _ x fun y hy => by
    simp [Pi.single_eq_of_ne hy]] at h
  simp only [Pi.single_eq_same] at h
  rwa [← map_smul, smul_eq_mul, mul_one]

end CurveField
