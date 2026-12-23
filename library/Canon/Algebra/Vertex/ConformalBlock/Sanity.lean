/-
Tests of the affine Lie algebra on Laurent series and of spaces of conformal blocks.
-/
import Canon.Algebra.Vertex.ConformalBlock
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Derivation.Lie

/-!
# Tests of the affine Lie algebra and of conformal blocks

The bracket of two loops, the Laurent expansion (existence for meromorphic functions and
uniqueness), and on the Riemann sphere: a function holomorphic off `0` and `∞` has mirrored
expansions at the two points, so that the blocks of two opposite charges are one-dimensional,
while a single Fock module has a block exactly when its charge is zero.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open Filter HahnSeries Set

attribute [local instance 1100] HahnSeries.instAlgebra

namespace LaurentSeries

theorem IsExpansionAtZero.congr {c : LaurentSeries ℂ} {F G : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) (hFG : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = G s) :
    c.IsExpansionAtZero G := by
  filter_upwards [h, hFG] with s h₁ h₂
  rwa [← h₂]

theorem IsExpansionAtZero.sub {c d : LaurentSeries ℂ} {F G : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) (h' : d.IsExpansionAtZero G) :
    (c - d).IsExpansionAtZero (fun s => F s - G s) := by
  filter_upwards [h, h'] with s h₁ h₂
  simpa only [HahnSeries.coeff_sub, sub_mul] using h₁.sub h₂

theorem eulerDerivation_coeff (f : LaurentSeries ℂ) (n : ℤ) :
    ((eulerDerivation ℂ) f).coeff n = (n : ℂ) * f.coeff n := rfl

theorem residuePairing_apply (f h : LaurentSeries ℂ) :
    residuePairing ℂ f h = (h * eulerDerivation ℂ f).coeff 0 := by
  rw [mul_comm]; rfl

/-- The cocycle pairs loops by the residue `Res (h df)`. -/
theorem residuePairing_apply_derivative (f h : LaurentSeries ℂ) :
    residuePairing ℂ f h = (h * LaurentSeries.derivative ℂ f).coeff (-1) := by
  have : eulerDerivation ℂ f = single 1 (1 : ℂ) * LaurentSeries.derivative ℂ f := by
    ext n
    rw [eulerDerivation_coeff]
    have h2 := coeff_single_mul_add (r := (1 : ℂ)) (x := LaurentSeries.derivative ℂ f)
      (a := n - 1) (b := 1)
    rw [sub_add_cancel] at h2
    rw [h2, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
    simp
  rw [residuePairing_apply, this, mul_left_comm]
  have h2 := coeff_single_mul_add (r := (1 : ℂ)) (x := h * LaurentSeries.derivative ℂ f)
    (a := -1) (b := 1)
  rw [neg_add_cancel] at h2
  rw [h2, one_mul]

theorem isExpansionAtZero_zero : (0 : LaurentSeries ℂ).IsExpansionAtZero (fun _ => 0) :=
  Eventually.of_forall fun s => by simp [hasSum_zero]

/-- A monomial is its own expansion. -/
theorem isExpansionAtZero_single (n : ℤ) (a : ℂ) :
    IsExpansionAtZero (single n a) (fun s => a * s ^ n) :=
  Eventually.of_forall fun s => by
    have := hasSum_single (f := fun m : ℤ => (single n a : LaurentSeries ℂ).coeff m * s ^ m) n
      fun m hm => by rw [HahnSeries.coeff_single_of_ne hm, zero_mul]
    simpa only [HahnSeries.coeff_single_same] using this

/-- The value at `0` does not enter: the expansion of a pole is found whatever the value there. -/
theorem isExpansionAtZero_pole :
    IsExpansionAtZero (single (-1 : ℤ) (1 : ℂ))
      (fun s => if s = 0 then 5 else s⁻¹) := by
  refine (isExpansionAtZero_single (-1) 1).congr ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [show s ≠ 0 from hs]

/-- An expansion is unique. -/
theorem IsExpansionAtZero.unique {c d : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) (h' : d.IsExpansionAtZero F) : c = d := by
  rw [← sub_eq_zero]
  set e := c - d with he
  have h0 : e.IsExpansionAtZero (fun _ => 0) :=
    (h.sub h').congr (Eventually.of_forall fun s => sub_self _)
  by_contra hne
  set N := e.order
  have hlead : e.coeff N ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hne
  set p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun m : ℕ => e.coeff (N + m) with hp
  have hpc : ∀ m, p.coeff m = e.coeff (N + m) := fun m => by
    simp [hp, FormalMultilinearSeries.coeff_ofScalars]
  set G : ℂ → ℂ := fun s => if s = 0 then e.coeff N else 0 with hG
  have hfp : HasFPowerSeriesAt G p 0 := by
    rw [hasFPowerSeriesAt_iff]
    rw [IsExpansionAtZero, eventually_nhdsWithin_iff] at h0
    filter_upwards [h0] with s hs
    rw [zero_add]
    by_cases hs0 : s = 0
    · subst hs0
      have := hasSum_single (f := fun m : ℕ => (0 : ℂ) ^ m • p.coeff m) 0
        fun m hm => by rw [zero_pow hm, zero_smul]
      simpa only [hG, if_true, pow_zero, one_smul, hpc, Nat.cast_zero, add_zero] using this
    · simp only [hG, if_neg hs0]
      have h1 := hs hs0
      have hinj : Function.Injective fun m : ℕ => N + (m : ℤ) := fun a b hab => by simpa using hab
      have h2 : HasSum (fun m : ℕ => e.coeff (N + m) * s ^ (N + (m : ℤ))) 0 := by
        refine (hinj.hasSum_iff (f := fun n : ℤ => e.coeff n * s ^ n) fun n hn => ?_).mpr h1
        rw [HahnSeries.coeff_eq_zero_of_lt_order, zero_mul]
        by_contra hlt
        exact hn ⟨(n - N).toNat, by simp only; omega⟩
      have h3 := h2.mul_left (s ^ (-N))
      rw [mul_zero] at h3
      refine h3.congr_fun fun m => ?_
      rw [hpc, smul_eq_mul, mul_left_comm, ← zpow_add₀ hs0, neg_add_cancel_left, zpow_natCast,
        mul_comm]
  have hcont := hfp.continuousAt.continuousWithinAt (s := {0}ᶜ)
  have hlim : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [hG, show s ≠ 0 from hs]
  have := tendsto_nhds_unique (show Tendsto G (𝓝[≠] 0) (𝓝 (G 0)) from hcont) hlim
  exact hlead (by simpa [hG] using this)

/-- A function with an expansion is, near `0`, a power of `s` times an analytic function. -/
theorem IsExpansionAtZero.exists_analyticAt {c : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) {N : ℤ} (hN : ∀ n < N, c.coeff n = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = c.coeff N ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = s ^ N * G s := by
  classical
  set p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun m : ℕ => c.coeff (N + m) with hp
  have hpc : ∀ m, p.coeff m = c.coeff (N + m) := fun m => by
    simp [hp, FormalMultilinearSeries.coeff_ofScalars]
  set G : ℂ → ℂ := fun s => if s = 0 then c.coeff N else s ^ (-N) * F s with hG
  refine ⟨G, ?_, by simp [hG], ?_⟩
  · refine ⟨p, ?_⟩
    rw [hasFPowerSeriesAt_iff]
    rw [IsExpansionAtZero, eventually_nhdsWithin_iff] at h
    filter_upwards [h] with s hs
    rw [zero_add]
    by_cases hs0 : s = 0
    · subst hs0
      have := hasSum_single (f := fun m : ℕ => (0 : ℂ) ^ m • p.coeff m) 0
        fun m hm => by rw [zero_pow hm, zero_smul]
      simpa only [hG, if_true, pow_zero, one_smul, hpc, Nat.cast_zero, add_zero] using this
    · simp only [hG, if_neg hs0]
      have hinj : Function.Injective fun m : ℕ => N + (m : ℤ) := fun a b hab => by simpa using hab
      have h2 : HasSum (fun m : ℕ => c.coeff (N + m) * s ^ (N + (m : ℤ))) (F s) := by
        refine (hinj.hasSum_iff (f := fun n : ℤ => c.coeff n * s ^ n) fun n hn => ?_).mpr (hs hs0)
        rw [hN n ?_, zero_mul]
        by_contra hlt
        exact hn ⟨(n - N).toNat, by simp only; omega⟩
      refine (h2.mul_left (s ^ (-N))).congr_fun fun m => ?_
      rw [hpc, smul_eq_mul, mul_left_comm, ← zpow_add₀ hs0, neg_add_cancel_left, zpow_natCast,
        mul_comm]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    simp only [hG, if_neg hs0]
    rw [← mul_assoc, ← zpow_add₀ hs0, add_neg_cancel, zpow_zero, one_mul]

/-- A power of `s` times an analytic function has an expansion with no lower terms. -/
theorem exists_isExpansionAtZero {F G : ℂ → ℂ} {N : ℤ} (hG : AnalyticAt ℂ G 0)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = s ^ N * G s) :
    ∃ c : LaurentSeries ℂ, c.IsExpansionAtZero F ∧ ∀ n < N, c.coeff n = 0 := by
  obtain ⟨p, hp⟩ := hG
  rw [hasFPowerSeriesAt_iff] at hp
  let c : LaurentSeries ℂ :=
    HahnSeries.ofSuppBddBelow (fun n => if N ≤ n then p.coeff (n - N).toNat else 0)
      ⟨N, fun n hn => by
        by_contra hlt
        exact hn (if_neg hlt)⟩
  have hc : ∀ n, c.coeff n = if N ≤ n then p.coeff (n - N).toNat else 0 := fun n => rfl
  refine ⟨c, ?_, fun n hn => by rw [hc, if_neg (not_le.2 hn)]⟩
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds hp, self_mem_nhdsWithin] with s h₁ h₂ hs
  have hs0 : s ≠ 0 := hs
  have h2 := HasSum.mul_left (s ^ N) (by simpa only [zero_add] using
    (h₂ : HasSum (fun n => s ^ n • p.coeff n) (G (0 + s))))
  have hinj : Function.Injective fun m : ℕ => N + (m : ℤ) := fun a b hab => by simpa using hab
  rw [h₁]
  refine (hinj.hasSum_iff (f := fun n : ℤ => c.coeff n * s ^ n) fun n hn => ?_).mp ?_
  · rw [hc, if_neg, zero_mul]
    exact fun hle => hn ⟨(n - N).toNat, by simp only; omega⟩
  · refine h2.congr_fun fun m => ?_
    simp only [Function.comp_apply, hc, le_add_iff_nonneg_right, Nat.cast_nonneg, if_true,
      add_sub_cancel_left, Int.toNat_natCast, zpow_add₀ hs0, zpow_natCast, smul_eq_mul]
    ring

/-- A function has a Laurent expansion exactly when it is meromorphic at `0`. -/
theorem exists_isExpansionAtZero_iff_meromorphicAt {F : ℂ → ℂ} :
    (∃ c : LaurentSeries ℂ, c.IsExpansionAtZero F) ↔ MeromorphicAt F 0 := by
  rw [MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨G, hG, -, hFG⟩ := hc.exists_analyticAt (N := c.order)
      fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
    exact ⟨c.order, G, hG, by simpa using hFG⟩
  · rintro ⟨N, G, hG, hFG⟩
    exact (exists_isExpansionAtZero (N := N) hG (by simpa using hFG)).imp fun c hc => hc.1

/-- The residue pairing of monomials: `Res (t^n d(t^m))` is `m` for `m + n = 0` and `0` otherwise. -/
theorem residuePairing_single (m n : ℤ) :
    (residuePairing ℂ) (single m (1 : ℂ)) (single n (1 : ℂ)) = if m + n = 0 then (m : ℂ) else 0 := by
  rw [residuePairing_apply_derivative, derivative_apply, hasseDeriv_single]
  rw [Ring.choose_one_right, HahnSeries.single_mul_single, HahnSeries.coeff_single]
  by_cases h : m + n = 0
  · rw [if_pos (by omega), if_pos h]; simp
  · rw [if_neg (by omega), if_neg h]

end LaurentSeries

namespace LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- The bracket of two loops: the loop of the bracket and the residue term times `K`. -/
theorem lie_loop (f h : LaurentSeries ℂ) (x y : g) :
    ⁅loop hκ hκs (f ⊗ₜ x), loop hκ hκs (h ⊗ₜ y)⁆ =
      loop hκ hκs ((f * h) ⊗ₜ ⁅x, y⁆) +
        (κ x y * LaurentSeries.residuePairing ℂ f h) • center hκ hκs := by
  apply (ofProd (kacMoodyCocycle ℂ g κ hκ hκs)).symm.injective
  rw [bracket_ofTwoCocycle, Equiv.symm_apply_apply, of_symm_add, of_symm_smul]
  simp only [loop, center, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, trivial_lie_zero, add_zero, sub_zero, zero_add]
    rw [← map_smul, smul_eq_mul, mul_one]
    rfl

/-- The element `K` is central. -/
theorem lie_center (z : AffineLaurent κ hκ hκs) : ⁅center hκ hκs, z⁆ = 0 := by
  apply (ofProd (kacMoodyCocycle ℂ g κ hκ hκs)).symm.injective
  rw [bracket_ofTwoCocycle, Equiv.symm_apply_apply, of_symm_zero]
  simp only [center, Equiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · exact zero_lie (L := LaurentSeries ℂ ⊗[ℂ] g) _
  · simp [trivial_lie_zero]

/-- In the modes `x t^m`: `[x t^m, y t^n] = [x, y] t^(m + n) + m κ(x, y) δ_{m+n,0} K`. -/
theorem lie_loop_mode (m n : ℤ) (x y : g) :
    ⁅loop hκ hκs (single m (1 : ℂ) ⊗ₜ x), loop hκ hκs (single n (1 : ℂ) ⊗ₜ y)⁆ =
      loop hκ hκs (single (m + n) (1 : ℂ) ⊗ₜ ⁅x, y⁆) +
        (κ x y * if m + n = 0 then (m : ℂ) else 0) • center hκ hκs := by
  rw [lie_loop, LaurentSeries.residuePairing_single, HahnSeries.single_mul_single, one_mul]

/-- Every element is a loop plus a multiple of `K`. -/
theorem exists_eq_loop_add_smul_center (z : AffineLaurent κ hκ hκs) :
    ∃ (u : LaurentSeries ℂ ⊗[ℂ] g) (a : ℂ), z = loop hκ hκs u + a • center hκ hκs := by
  obtain ⟨⟨u, a⟩, rfl⟩ := (ofProd (kacMoodyCocycle ℂ g κ hκ hκs)).surjective z
  refine ⟨u, TrivialLieModule.equiv ℂ _ ℂ a, ?_⟩
  apply (ofProd (kacMoodyCocycle ℂ g κ hκ hκs)).symm.injective
  rw [Equiv.symm_apply_apply, of_symm_add, of_symm_smul]
  simp only [loop, center, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_add, Prod.smul_snd, zero_add]
  rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

end LieAlgebra.AffineLaurent

namespace CFT.ConformalBlockTest

open LieAlgebra LaurentSeries

/-! ### Modules of the affine algebra of the line -/

attribute [local instance] LieRing.ofAssociativeRing

/-- The product as the invariant form of the one-dimensional Lie algebra `ℂ`. -/
abbrev lineForm : LinearMap.BilinForm ℂ ℂ := LinearMap.mul ℂ ℂ

theorem lineForm_lieInvariant : lineForm.lieInvariant ℂ := fun x y z => by
  simp [LieRing.of_associative_ring_bracket, mul_comm]

theorem lineForm_isSymm : lineForm.IsSymm := LinearMap.BilinForm.isSymm_def.2 fun x y => mul_comm x y

/-- Operators with the commutation relation of level `ℓ` make a module of that level. -/
def lineModule {M : Type*} [AddCommGroup M] [Module ℂ M] (ℓ : ℂ)
    (A : LaurentSeries ℂ →ₗ[ℂ] Module.End ℂ M)
    (hA : ∀ f h, A f * A h - A h * A f = (ℓ * (residuePairing ℂ) f h) • 1) :
    AffineLaurent.LevelModule lineForm_lieInvariant lineForm_isSymm ℓ M :=
  ⟨{
      toFun := fun z =>
        A (TensorProduct.rid ℂ (LaurentSeries ℂ) ((ofProd _).symm z).1) +
          (ℓ * TrivialLieModule.equiv ℂ _ ℂ ((ofProd _).symm z).2) • 1
      map_add' := fun z w => by
        simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, mul_add, add_smul]; abel
      map_smul' := fun r z => by
        simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply,
          smul_add, smul_smul]
        ring_nf
      map_lie' := by
        intro z w
        simp only [bracket_ofTwoCocycle, Equiv.symm_apply_apply, trivial_lie_zero, add_zero,
          sub_zero, LieRing.of_associative_ring_bracket]
        set u : LaurentSeries ℂ ⊗[ℂ] ℂ := ((ofProd _).symm z).1
        set v : LaurentSeries ℂ ⊗[ℂ] ℂ := ((ofProd _).symm w).1
        set a := TrivialLieModule.equiv ℂ _ ℂ ((ofProd _).symm z).2
        set b := TrivialLieModule.equiv ℂ _ ℂ ((ofProd _).symm w).2
        have hc : TrivialLieModule.equiv ℂ (LaurentSeries ℂ ⊗[ℂ] ℂ) ℂ
            ((kacMoodyCocycle ℂ ℂ lineForm lineForm_lieInvariant lineForm_isSymm).1.1 u v) =
            (residuePairing ℂ) (TensorProduct.rid ℂ (LaurentSeries ℂ) u)
              (TensorProduct.rid ℂ (LaurentSeries ℂ) v) := by
          change (residuePairing ℂ).tmul lineForm u v = _
          induction u with
          | zero => simp
          | add p q hp hq => simp [hp, hq]
          | tmul f x =>
            induction v with
            | zero => simp
            | add p q hp hq => simp [hp, hq]; ring
            | tmul h y =>
              rw [LinearMap.BilinForm.tensorDistrib_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul,
                map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, LinearMap.mul_apply']
              ring
        have hb : TensorProduct.rid ℂ (LaurentSeries ℂ) ⁅u, v⁆ = 0 := by
          induction u with
          | zero => exact by rw [show ⁅(0 : LaurentSeries ℂ ⊗[ℂ] ℂ), v⁆ = 0 from
              zero_lie (L := LaurentSeries ℂ ⊗[ℂ] ℂ) v, map_zero]
          | add p q hp hq =>
            rw [show ⁅p + q, v⁆ = ⁅p, v⁆ + ⁅q, v⁆ from
              add_lie (L := LaurentSeries ℂ ⊗[ℂ] ℂ) p q v, map_add, hp, hq, add_zero]
          | tmul f x =>
            induction v with
            | zero => rw [show ⁅f ⊗ₜ[ℂ] x, (0 : LaurentSeries ℂ ⊗[ℂ] ℂ)⁆ = 0 from
                lie_zero (L := LaurentSeries ℂ ⊗[ℂ] ℂ) (M := LaurentSeries ℂ ⊗[ℂ] ℂ) _, map_zero]
            | add p q hp hq =>
              rw [show ⁅f ⊗ₜ[ℂ] x, p + q⁆ = ⁅f ⊗ₜ[ℂ] x, p⁆ + ⁅f ⊗ₜ[ℂ] x, q⁆ from
                lie_add (L := LaurentSeries ℂ ⊗[ℂ] ℂ) _ p q, map_add, hp, hq, add_zero]
            | tmul h y =>
              simp [LieAlgebra.ExtendScalars.bracket_tmul, LieRing.of_associative_ring_bracket,
                mul_comm]
        rw [hb, map_zero, zero_add]
        have key := hA (TensorProduct.rid ℂ (LaurentSeries ℂ) u) (TensorProduct.rid ℂ (LaurentSeries ℂ) v)
        erw [hc]
        rw [← key]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
          smul_smul]
        rw [mul_comm (ℓ * b)]
        abel },
    by simp [AffineLaurent.center]⟩

theorem lineModule_loop {M : Type*} [AddCommGroup M] [Module ℂ M] (ℓ : ℂ)
    (A : LaurentSeries ℂ →ₗ[ℂ] Module.End ℂ M)
    (hA : ∀ f h, A f * A h - A h * A f = (ℓ * (residuePairing ℂ) f h) • 1) (f : LaurentSeries ℂ) (x : ℂ) :
    (lineModule ℓ A hA).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) = x • A f := by
  show A (TensorProduct.rid ℂ (LaurentSeries ℂ) (f ⊗ₜ x)) + _ = _
  simp [AffineLaurent.loop]

/-- A charge `μ`: the one-dimensional module of level `0` on which `f` acts by `μ` times its
constant term. -/
def charge (μ : ℂ) : AffineLaurent.LevelModule lineForm_lieInvariant lineForm_isSymm 0 ℂ :=
  lineModule 0
    { toFun := fun f => (μ * f.coeff 0) • 1
      map_add' := fun f h => by rw [HahnSeries.coeff_add, mul_add, add_smul]
      map_smul' := fun r f => by
        rw [HahnSeries.coeff_smul, smul_eq_mul, RingHom.id_apply, smul_smul, mul_left_comm] }
    fun f h => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, zero_mul, zero_smul, smul_mul_smul_comm, mul_one]
      rw [mul_comm (μ * f.coeff 0), sub_self]

/-- The residue pairing of two series without terms below `-N`, as a finite sum. -/
theorem residuePairing_eq_sum {f h : LaurentSeries ℂ} {N : ℕ} (hf : ∀ n < -(N : ℤ), f.coeff n = 0)
    (hh : ∀ n < -(N : ℤ), h.coeff n = 0) :
    (residuePairing ℂ) f h = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (n : ℂ) * f.coeff n * h.coeff (-n) := by
  rw [residuePairing_apply]
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.2) ?_ ?_ ?_ ?_
  · intro ij hij hne
    have h0 : ij.1 + ij.2 = 0 := ((Finset.mem_vaddAntidiagonal _ _).1 hij).2.2
    rw [Finset.mem_Icc]
    constructor
    · by_contra hlt
      exact hne (by rw [eulerDerivation_coeff, hf _ (by omega), mul_zero, mul_zero])
    · by_contra hlt
      exact hne (by rw [hh _ (by omega), zero_mul])
  · intro a ha _ b hb _ hab
    have ha0 : a.1 + a.2 = 0 := ((Finset.mem_vaddAntidiagonal _ _).1 ha).2.2
    have hb0 : b.1 + b.2 = 0 := ((Finset.mem_vaddAntidiagonal _ _).1 hb).2.2
    exact Prod.ext (by omega) hab
  · intro n _ hne
    refine ⟨(-n, n), (Finset.mem_vaddAntidiagonal _ _).2 ⟨?_, ?_, by simp⟩, ?_, rfl⟩
    · exact fun h0 => hne (by simp only [h0, mul_zero])
    · intro h0; rw [eulerDerivation_coeff] at h0; exact hne (by rw [h0, zero_mul])
    · rw [eulerDerivation_coeff, mul_comm]
      exact hne
  · intro ij hij _
    have h0 : ij.1 + ij.2 = 0 := ((Finset.mem_vaddAntidiagonal _ _).1 hij).2.2
    rw [eulerDerivation_coeff, show ij.1 = -ij.2 by omega]
    ring

/-- The same sum, split into positive and negative modes. -/
theorem sum_Icc_symm (F : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, F n =
      F 0 + ∑ k ∈ Finset.range N, (F ((k : ℤ) + 1) + F (-((k : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [h, Finset.sum_insert (by simp only [Finset.mem_Icc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ]
    ring

/-- The negative modes `f_{-1}, f_{-2}, …` of a series. -/
def creationPart : LaurentSeries ℂ →ₗ[ℂ] ℕ →₀ ℂ where
  toFun f := Finsupp.ofSupportFinite (fun k => f.coeff (-((k : ℤ) + 1)))
    ((Set.finite_Iio (-f.order).toNat).subset fun k hk => by
      rw [Set.mem_Iio]
      by_contra hlt
      exact hk (HahnSeries.coeff_eq_zero_of_lt_order (by omega)))
  map_add' f h := by ext k; simp [Finsupp.ofSupportFinite_coe]
  map_smul' r f := by ext k; simp [Finsupp.ofSupportFinite_coe]

theorem creationPart_apply (f : LaurentSeries ℂ) (k : ℕ) :
    creationPart f k = f.coeff (-((k : ℤ) + 1)) := rfl

/-- The linear polynomial of the creation operators of a series. -/
def creation : LaurentSeries ℂ →ₗ[ℂ] MvPolynomial ℕ ℂ :=
  Finsupp.linearCombination ℂ MvPolynomial.X ∘ₗ creationPart

/-- The annihilation operators of a series at level `ℓ`. -/
def annihilation (ℓ : ℂ) (f : LaurentSeries ℂ) :
    Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => MvPolynomial.C (ℓ * ((k : ℂ) + 1) * f.coeff ((k : ℤ) + 1))

/-- The operator of a series on the Fock space of charge `μ` and level `ℓ`. -/
def fockOperator (μ ℓ : ℂ) : LaurentSeries ℂ →ₗ[ℂ] Module.End ℂ (MvPolynomial ℕ ℂ) where
  toFun f := (μ * f.coeff 0) • 1 + LinearMap.mulLeft ℂ (creation f) +
    (annihilation ℓ f).toLinearMap
  map_add' f h := by
    have : annihilation ℓ (f + h) = annihilation ℓ f + annihilation ℓ h :=
      MvPolynomial.derivation_ext fun k => by
        simp [annihilation, mul_add, MvPolynomial.mkDerivation_X]
    refine LinearMap.ext fun p => ?_
    simp only [this, map_add, HahnSeries.coeff_add, mul_add, add_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.add_apply,
      add_mul]
    abel
  map_smul' r f := by
    have : annihilation ℓ (r • f) = r • annihilation ℓ f :=
      MvPolynomial.derivation_ext fun k => by
        simp [annihilation, MvPolynomial.mkDerivation_X, MvPolynomial.smul_eq_C_mul,
          mul_left_comm]
    refine LinearMap.ext fun p => ?_
    simp only [this, map_smul, HahnSeries.coeff_smul, smul_eq_mul, RingHom.id_apply, smul_add,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
      Derivation.smul_apply, smul_smul, smul_mul_assoc, mul_left_comm μ]

theorem fockOperator_apply (μ ℓ : ℂ) (f : LaurentSeries ℂ) (p : MvPolynomial ℕ ℂ) :
    fockOperator μ ℓ f p = (μ * f.coeff 0) • p + creation f * p + annihilation ℓ f p := rfl

theorem annihilation_creation (ℓ : ℂ) (f h : LaurentSeries ℂ) {N : ℕ}
    (hh : ∀ n < -(N : ℤ), h.coeff n = 0) :
    annihilation ℓ f (creation h) = MvPolynomial.C (∑ k ∈ Finset.range N,
      ℓ * ((k : ℂ) + 1) * f.coeff ((k : ℤ) + 1) * h.coeff (-((k : ℤ) + 1))) := by
  show annihilation ℓ f (Finsupp.linearCombination ℂ MvPolynomial.X (creationPart h)) = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (s := Finset.range N) ?_
    (fun k a => a • (MvPolynomial.X k : MvPolynomial ℕ ℂ)) (fun k _ => zero_smul ℂ _), map_sum,
    map_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.map_smul, annihilation, MvPolynomial.mkDerivation_X, creationPart_apply,
      MvPolynomial.smul_eq_C_mul, ← map_mul, mul_comm]
  · intro k hk
    rw [Finset.mem_range]
    by_contra hlt
    exact (Finsupp.mem_support_iff.1 hk) (by rw [creationPart_apply]; exact hh _ (by omega))

theorem fockOperator_comm (μ ℓ : ℂ) (f h : LaurentSeries ℂ) :
    fockOperator μ ℓ f * fockOperator μ ℓ h - fockOperator μ ℓ h * fockOperator μ ℓ f =
      (ℓ * (residuePairing ℂ) f h) • 1 := by
  set N := (-f.order).toNat + (-h.order).toNat
  have hf : ∀ n < -(N : ℤ), f.coeff n = 0 := fun n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hh : ∀ n < -(N : ℤ), h.coeff n = 0 := fun n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hDD : ∀ p, annihilation ℓ f (annihilation ℓ h p) = annihilation ℓ h (annihilation ℓ f p) := by
    intro p
    have : ⁅annihilation ℓ f, annihilation ℓ h⁆ = 0 := MvPolynomial.derivation_ext fun k => by
      simp [Derivation.commutator_apply, annihilation, MvPolynomial.mkDerivation_X]
    have := DFunLike.congr_fun this p
    rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, fockOperator_apply, map_add, map_smul,
    Derivation.leibniz, smul_eq_mul, hDD, annihilation_creation ℓ f h hh,
    annihilation_creation ℓ h f hf, LinearMap.smul_apply, Module.End.one_apply]
  rw [residuePairing_eq_sum hf hh, sum_Icc_symm, Finset.sum_add_distrib, mul_add, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  simp only [MvPolynomial.smul_eq_C_mul, map_add, map_sum, map_mul, Int.cast_zero, zero_mul,
    mul_zero, zero_add, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg, neg_neg]
  simp only [Finset.mul_sum, map_add, map_one, map_neg]
  ring_nf
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The Fock module of charge `μ` and level `ℓ`. -/
def fock (μ ℓ : ℂ) :
    AffineLaurent.LevelModule lineForm_lieInvariant lineForm_isSymm ℓ (MvPolynomial ℕ ℂ) :=
  lineModule ℓ (fockOperator μ ℓ) (fockOperator_comm μ ℓ)

theorem fock_loop (μ ℓ : ℂ) (f : LaurentSeries ℂ) (x : ℂ) :
    (fock μ ℓ).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) = x • fockOperator μ ℓ f :=
  lineModule_loop ℓ _ _ f x

end CFT.ConformalBlockTest

namespace LaurentSeries

theorem IsExpansionAtZero.add {c d : LaurentSeries ℂ} {F G : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) (h' : d.IsExpansionAtZero G) :
    (c + d).IsExpansionAtZero (fun s => F s + G s) := by
  filter_upwards [h, h'] with s h₁ h₂
  simpa only [HahnSeries.coeff_add, add_mul] using h₁.add h₂

/-- A finite sum of monomials is its own expansion. -/
theorem isExpansionAtZero_sum {κ : Type*} (S : Finset κ) (e : κ → ℤ) (a : κ → ℂ) :
    IsExpansionAtZero (∑ j ∈ S, single (e j) (a j)) (fun s => ∑ j ∈ S, a j * s ^ e j) := by
  induction S using Finset.cons_induction with
  | empty => simpa using isExpansionAtZero_zero
  | cons j S hj ih =>
    simp only [Finset.sum_cons]
    exact (isExpansionAtZero_single _ _).add ih

/-- On `ℂ \ {0}`, the non-negative coefficients at `0` are the opposite coefficients at `∞`. -/
theorem coeff_eq_coeff_neg_of_nonneg {F : ℂ → ℂ} {a b : LaurentSeries ℂ}
    (hF : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ F z) (ha : a.IsExpansionAtZero F)
    (hb : b.IsExpansionAtZero fun s => F s⁻¹) {n : ℤ} (hn : 0 ≤ n) :
    a.coeff n = b.coeff (-n) := by
  classical
  set S := Finset.Ico (min a.order 0) 0 with hS
  set T := Finset.Ico (min b.order 0) 0 with hT
  have hcoeff : ∀ (U : Finset ℤ) (w : ℤ → ℂ) (k : ℤ),
      (∑ j ∈ U, (single j (w j) : LaurentSeries ℂ)).coeff k = if k ∈ U then w k else 0 := fun U w k => by
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    convert Finset.sum_ite_eq U k w
  have hlow : ∀ (c : LaurentSeries ℂ) (k : ℤ), k < 0 →
      (c - ∑ j ∈ Finset.Ico (min c.order 0) 0, single j (c.coeff j)).coeff k = 0 := fun c k hk => by
    rw [HahnSeries.coeff_sub, hcoeff]
    by_cases hm : k ∈ Finset.Ico (min c.order 0) 0
    · rw [if_pos hm, sub_self]
    · rw [if_neg hm, sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by simp only [Finset.mem_Ico] at hm; omega)
  have hzero : ∀ c : LaurentSeries ℂ,
      (c - ∑ j ∈ Finset.Ico (min c.order 0) 0, single j (c.coeff j)).coeff 0 = c.coeff 0 :=
    fun c => by rw [HahnSeries.coeff_sub, hcoeff, if_neg (by simp), sub_zero]
  obtain ⟨A, hA, hA0, hAF⟩ :=
    (ha.sub (isExpansionAtZero_sum S id a.coeff)).exists_analyticAt (N := 0) (hlow a)
  obtain ⟨B, hB, hB0, hBF⟩ :=
    (hb.sub (isExpansionAtZero_sum T id b.coeff)).exists_analyticAt (N := 0) (hlow b)
  set P : ℂ → ℂ := fun z => ∑ j ∈ S, a.coeff j * z ^ j with hP
  set Q : ℂ → ℂ := fun z => ∑ j ∈ T, b.coeff j * z ^ (-j) with hQ
  set P' : ℂ → ℂ := fun s => ∑ j ∈ S, a.coeff j * s ^ (-j) with hP'
  have hneg : ∀ (U : Finset ℤ) (w : ℤ → ℂ) (z : ℂ), (∀ j ∈ U, j < 0) ∨ z ≠ 0 →
      DifferentiableAt ℂ (fun z => ∑ j ∈ U, w j * z ^ (-j)) z := fun U w z hU =>
    DifferentiableAt.fun_sum fun j hj => (differentiableAt_zpow.2 <| by
      rcases hU with hU | hU
      · exact Or.inr (by have := hU j hj; omega)
      · exact Or.inl hU).const_mul _
  have hS0 : ∀ j ∈ S, j < 0 := fun j hj => (Finset.mem_Ico.1 hj).2
  have hT0 : ∀ j ∈ T, j < 0 := fun j hj => (Finset.mem_Ico.1 hj).2
  set H : ℂ → ℂ := Function.update (fun z => F z - P z - Q z) 0 (A 0 - Q 0) with hH
  have hHne : ∀ z : ℂ, z ≠ 0 → H z = F z - P z - Q z := fun z hz =>
    Function.update_of_ne hz _ _
  have hdiff : Differentiable ℂ H := by
    intro z
    by_cases hz : z = 0
    · subst hz
      refine DifferentiableAt.congr_of_eventuallyEq (hA.differentiableAt.sub
        (hneg T b.coeff 0 (Or.inl hT0))) ?_
      rw [eventually_nhdsWithin_iff] at hAF
      filter_upwards [hAF] with s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [hH, hQ]
      · have h1 := hs hs0
        simp only [id, zpow_zero, one_mul] at h1
        simp only [hHne s hs0, hP, hQ, Pi.sub_apply, h1]
    · have hdP : DifferentiableAt ℂ P z :=
        DifferentiableAt.fun_sum fun j _ => (differentiableAt_zpow.2 (Or.inl hz)).const_mul _
      refine DifferentiableAt.congr_of_eventuallyEq
        (((hF z hz).sub hdP).sub (hneg T b.coeff z (Or.inr hz))) ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with s hs
      simp [hHne s hs, hQ, sub_eq_add_neg]
  have hP'0 : P' 0 = 0 := Finset.sum_eq_zero fun j hj => by
    rw [zero_zpow _ (by have := hS0 j hj; omega), mul_zero]
  have hlim : Tendsto H (cocompact ℂ) (𝓝 (b.coeff 0)) := by
    rw [← Metric.cobounded_eq_cocompact]
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] 0) :=
      tendsto_inv₀_cobounded'
    have hBP : Tendsto (fun s => B s - P' s) (𝓝[≠] 0) (𝓝 (b.coeff 0)) := by
      have := (hB.continuousAt.sub (hneg S a.coeff 0 (Or.inl hS0)).continuousAt).tendsto
      have hv : B 0 - P' 0 = b.coeff 0 := by rw [hP'0, sub_zero]; exact hB0.trans (hzero b)
      simp only [Pi.sub_apply] at this
      rw [← hv]
      exact this.mono_left nhdsWithin_le_nhds
    refine (hBP.comp hinv).congr' ?_
    filter_upwards [hinv.eventually hBF, hinv.eventually self_mem_nhdsWithin] with z h1 h2
    have hz : z ≠ 0 := fun h0 => h2 (by simp [h0])
    simp only [id, zpow_zero, one_mul, inv_inv] at h1
    simp only [Function.comp_apply, hHne z hz, ← h1, hP, hP', hQ, inv_zpow', neg_neg]
    ring
  have key : ∀ z : ℂ, z ≠ 0 → F z = P z + (Q z + b.coeff 0 * z ^ (0 : ℤ)) := fun z hz => by
    have := hdiff.apply_eq_of_tendsto_cocompact z hlim
    rw [hHne z hz] at this
    rw [zpow_zero, mul_one]
    linear_combination this
  have he := ((isExpansionAtZero_sum S id a.coeff).add ((isExpansionAtZero_sum T (fun j => -j)
    b.coeff).add (isExpansionAtZero_single 0 (b.coeff 0)))).congr (G := F) <| by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [hP, hQ] using (key s hs).symm
  rw [ha.unique he, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_sum, HahnSeries.coeff_single]
  rw [Finset.sum_eq_zero fun j hj => by
    rw [HahnSeries.coeff_single_of_ne]; exact fun h => by have := hS0 j hj; simp at h; omega, zero_add]
  by_cases hn0 : n = 0
  · subst hn0
    rw [if_pos rfl, Finset.sum_eq_zero fun j hj => by
      rw [HahnSeries.coeff_single_of_ne]; exact fun h => by have := hT0 j hj; omega]
    simp
  · rw [if_neg hn0, add_zero, Finset.sum_eq_single (-n)]
    · rw [neg_neg, HahnSeries.coeff_single_same]
    · exact fun j _ hj => HahnSeries.coeff_single_of_ne (by omega)
    · intro hm
      rw [neg_neg, HahnSeries.coeff_single_same]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by simp only [hT, Finset.mem_Ico] at hm; omega)

/-- A function holomorphic on `ℂ \ {0}` has mirrored Laurent expansions at `0` and at `∞`. -/
theorem coeff_eq_coeff_neg {F : ℂ → ℂ} {a b : LaurentSeries ℂ}
    (hF : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ F z) (ha : a.IsExpansionAtZero F)
    (hb : b.IsExpansionAtZero fun s => F s⁻¹) (n : ℤ) : a.coeff n = b.coeff (-n) := by
  by_cases hn : 0 ≤ n
  · exact coeff_eq_coeff_neg_of_nonneg hF ha hb hn
  · have h := coeff_eq_coeff_neg_of_nonneg (F := fun s => F s⁻¹) (n := -n)
      (fun z hz => (hF _ (inv_ne_zero hz)).comp z (differentiableAt_inv hz)) hb
      (by simpa only [inv_inv] using ha) (by omega)
    rw [h, neg_neg]

end LaurentSeries

namespace CFT

open LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [CompactSpace X] [ConnectedSpace X] [Nonempty ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {P : InsertionData X ι} {ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)}

/-- A form is a block exactly when it kills every `(f ⊗ x) · v`. -/
theorem mem_conformalBlocks {φ : Module.Dual ℂ (⨂[ℂ] i, H i)} :
    φ ∈ conformalBlocks P ρ ↔ ∀ (x : g) (f : X → ℂ) (c : ι → LaurentSeries ℂ) (v : ⨂[ℂ] i, H i),
      (∀ p ∉ Set.range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) →
      (∀ i, (c i).IsExpansionAtZero (f ∘ (P.coord i).symm)) →
      φ (∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
        ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (c i ⊗ₜ x)))) v) = 0 := by
  rw [conformalBlocks, Submodule.mem_dualAnnihilator]
  constructor
  · exact fun h x f c v hf hc => h _ (Submodule.subset_span ⟨x, f, c, v, hf, hc, rfl⟩)
  · intro h w hw
    refine (Submodule.span_le (p := φ.ker)).2 ?_ hw
    rintro _ ⟨x, f, c, v, hf, hc, rfl⟩
    exact h x f c v hf hc

/-- The space of blocks is the dual of the coinvariants. -/
theorem nonempty_conformalBlocks_equiv_dual_coinvariants :
    Nonempty (conformalBlocks P ρ ≃ₗ[ℂ]
      Module.Dual ℂ ((⨂[ℂ] i, H i) ⧸ conformalRelations P ρ)) :=
  ⟨(Submodule.dualQuotEquivDualAnnihilator _).symm⟩

/-- The constant functions show that a block is invariant under `g`. -/
theorem conformalBlocks_invariant {φ : Module.Dual ℂ (⨂[ℂ] i, H i)} (hφ : φ ∈ conformalBlocks P ρ)
    (x : g) (v : ⨂[ℂ] i, H i) :
    φ (∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
      ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (single 0 1 ⊗ₜ x)))) v) = 0 :=
  mem_conformalBlocks.1 hφ x (fun _ => 1) (fun _ => single 0 1) v
    (fun _ _ => mdifferentiableAt_const)
    fun _ => (LaurentSeries.isExpansionAtZero_single 0 1).congr
      (Eventually.of_forall fun s => by simp)

omit [Fintype ι] [DecidableEq ι] [CompactSpace X] [ConnectedSpace X] [Nonempty ι] in
/-- In a module of level `ℓ` the bracket of two loops acts with the residue term times `ℓ`. -/
theorem toLieHom_lie_loop (i : ι) (f h : LaurentSeries ℂ) (x y : g) :
    (ρ i).toLieHom ⁅AffineLaurent.loop hκ hκs (f ⊗ₜ x), AffineLaurent.loop hκ hκs (h ⊗ₜ y)⁆ =
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs ((f * h) ⊗ₜ ⁅x, y⁆)) +
        (κ x y * LaurentSeries.residuePairing ℂ f h * ℓ) • 1 := by
  rw [AffineLaurent.lie_loop, map_add, map_smul, (ρ i).map_center, smul_smul]

attribute [local instance] LieRing.ofAssociativeRing in
/-- The level of a nonzero module is determined by the action. -/
theorem level_unique {ℓ' : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] [Nontrivial M]
    (π : AffineLaurent.LevelModule hκ hκs ℓ M) (π' : AffineLaurent.LevelModule hκ hκs ℓ' M)
    (h : π.toLieHom = π'.toLieHom) : ℓ = ℓ' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have h1 := congrArg (fun T : Module.End ℂ M => T v)
    (π.map_center.symm.trans (h ▸ π'.map_center))
  exact smul_left_injective ℂ hv h1

/-- For trivial modules of level zero, over any Lie algebra, every form is a block. -/
theorem conformalBlocks_eq_top_of_trivial (ρ₀ : ∀ i, AffineLaurent.LevelModule hκ hκs 0 (H i))
    (h : ∀ i z, (ρ₀ i).toLieHom z = 0) : conformalBlocks P ρ₀ = ⊤ :=
  eq_top_iff.2 fun φ _ => mem_conformalBlocks.2 fun x f c v _ _ => by
    rw [Finset.sum_eq_zero fun i _ => ?_, map_zero]
    rw [h, ← zero_smul ℂ (0 : Module.End ℂ (H i)), PiTensorProduct.map_update_smul, zero_smul,
      LinearMap.zero_apply]

end CFT

namespace CFT.ConformalBlockTest

open LieAlgebra LaurentSeries Canon.Models.RiemannSphereOnePoint OnePoint

/-! ### Blocks on the Riemann sphere -/

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
attribute [local instance] LieRing.ofAssociativeRing

theorem differentiableAt_coe {f : OnePoint ℂ → ℂ} {z : ℂ}
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (z : OnePoint ℂ)) :
    DifferentiableAt ℂ (fun s : ℂ => f s) z := by
  have h' := ((mdifferentiableAt_iff _ _).1 h).2
  have hc : chartAt ℂ (z : OnePoint ℂ) = chartZero := rfl
  simp only [mfld_simps, hc, chartAt_self_eq, Function.id_comp, differentiableWithinAt_univ] at h'
  simpa only [chartZero_coe, Function.comp_def, chartZero_symm_apply] using h'

theorem differentiableAt_infty {f : OnePoint ℂ → ℂ}
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (∞ : OnePoint ℂ)) :
    DifferentiableAt ℂ (f ∘ chartInfty.symm) 0 := by
  have h' := ((mdifferentiableAt_iff _ _).1 h).2
  have hc : chartAt ℂ (∞ : OnePoint ℂ) = chartInfty := rfl
  simp only [mfld_simps, hc, chartAt_self_eq, Function.id_comp, differentiableWithinAt_univ, chartInfty_apply, sphereInv_infty,
    chartZero_coe] at h'
  exact h'

theorem comp_chartInfty_symm {f : OnePoint ℂ → ℂ} {s : ℂ} (hs : s ≠ 0) :
    (f ∘ chartInfty.symm) s = f ((s⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [Function.comp_apply, chartInfty_symm_apply, sphereInv_coe_of_ne hs]

/-- The origin of the sphere with the coordinate `z`. -/
def origin : InsertionData (OnePoint ℂ) Unit :=
  ⟨(⟨fun _ => ((0 : ℂ) : OnePoint ℂ), fun _ _ _ => rfl⟩, fun _ => chartZero), fun _ =>
    ⟨IsManifold.subset_maximalAtlas chartZero_mem_atlas,
      show ((0 : ℂ) : OnePoint ℂ) ∈ chartZero.source by simp [chartZero_source],
      chartZero_coe 0⟩⟩

/-- The points `0` and `∞` with the coordinates `z` and `1 / z`. -/
def poles : InsertionData (OnePoint ℂ) (Fin 2) :=
  ⟨(⟨![((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)],
      fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩, ![chartZero, chartInfty]), fun i => by
    fin_cases i
    · exact ⟨IsManifold.subset_maximalAtlas chartZero_mem_atlas,
        show ((0 : ℂ) : OnePoint ℂ) ∈ chartZero.source by simp [chartZero_source], chartZero_coe 0⟩
    · exact ⟨IsManifold.subset_maximalAtlas chartInfty_mem_atlas,
        show (∞ : OnePoint ℂ) ∈ chartInfty.source by simp [chartInfty_source],
        show chartInfty (∞ : OnePoint ℂ) = 0 by simp [chartInfty_apply]⟩⟩

theorem range_point_poles :
    Set.range poles.point = {((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} := by
  show Set.range ![((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)] = _
  simp [Set.pair_comm]

/-- The marked points are distinct. -/
theorem not_exists_repeated_point :
    ¬ ∃ P : InsertionData (OnePoint ℂ) (Fin 2), P.point 0 = P.point 1 := by
  rintro ⟨P, h⟩
  exact absurd (P.point_injective h) (by decide)

theorem differentiableAt_of_holomorphic_off {f : OnePoint ℂ → ℂ}
    (hf : ∀ p ∉ ({((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} : Set (OnePoint ℂ)),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun s : ℂ => f s) z :=
  differentiableAt_coe (hf _ (by simp [hz]))

/-- A function holomorphic off the origin of the sphere has no positive coefficient there. -/
theorem coeff_eq_zero_of_origin {f : OnePoint ℂ → ℂ} {c : LaurentSeries ℂ}
    (hf : ∀ p ∉ Set.range origin.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p)
    (hc : c.IsExpansionAtZero (f ∘ chartZero.symm)) {n : ℤ} (hn : 0 < n) : c.coeff n = 0 := by
  have hmem : ∀ p : OnePoint ℂ, p ≠ ((0 : ℂ) : OnePoint ℂ) → p ∉ Set.range origin.point := by
    rintro p hp ⟨_, rfl⟩; exact hp rfl
  have hd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ (fun s : ℂ => f s) z := fun z hz =>
    differentiableAt_coe (hf _ (hmem _ (by simp [hz])))
  have hI : Differentiable ℂ (f ∘ chartInfty.symm) := fun s => by
    by_cases hs : s = 0
    · subst hs; exact differentiableAt_infty (hf _ (hmem _ (by simp)))
    · refine DifferentiableAt.congr_of_eventuallyEq
        ((hd _ (inv_ne_zero hs)).comp s (differentiableAt_inv hs)) ?_
      filter_upwards [isOpen_ne.mem_nhds hs] with t ht using comp_chartInfty_symm ht
  obtain ⟨b, hb, hb0⟩ := exists_isExpansionAtZero (N := 0) (hI.analyticAt 0)
    (F := f ∘ chartInfty.symm) (Eventually.of_forall fun s => by simp)
  rw [coeff_eq_coeff_neg hd (b := b) hc (hb.congr ?_) n, hb0 _ (by omega)]
  filter_upwards [self_mem_nhdsWithin] with s hs using comp_chartInfty_symm hs

theorem mdifferentiableAt_const_off {P : InsertionData (OnePoint ℂ) Unit} (a : ℂ) :
    ∀ p ∉ Set.range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun _ : OnePoint ℂ => a) p :=
  fun _ _ => mdifferentiableAt_const

theorem isExpansionAtZero_const (a : ℂ) : IsExpansionAtZero (single 0 a) (fun _ : ℂ => a) :=
  (isExpansionAtZero_single 0 a).congr (Eventually.of_forall fun s => by simp)

/-- The pole `z^(-(k+1))` on the sphere, zero at `∞`. -/
def pole (k : ℕ) (p : OnePoint ℂ) : ℂ := p.elim 0 fun z => (z⁻¹) ^ (k + 1)

theorem mdifferentiableAt_pole (k : ℕ) :
    ∀ p ∉ Set.range origin.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pole k) p := by
  intro p hp
  rw [mdifferentiableAt_iff]
  induction p using OnePoint.rec with
  | infty =>
    refine ⟨?_, ?_⟩
    · rw [OnePoint.continuousAt_infty', Filter.coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact]
      have h := ((continuous_pow (k + 1)).tendsto (0 : ℂ)).comp tendsto_inv₀_cobounded
      simpa [pole, Function.comp_def, zero_pow] using h
    · have hc : chartAt ℂ (∞ : OnePoint ℂ) = chartInfty := rfl
      simp only [mfld_simps, hc, chartAt_self_eq, Function.id_comp, differentiableWithinAt_univ, chartInfty_apply, sphereInv_infty,
        chartZero_coe]
      refine (differentiableAt_pow (k + 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      by_cases hs : s = 0
      · subst hs; simp [pole, chartInfty_symm_apply]
      · simp [pole, chartInfty_symm_apply, sphereInv_coe_of_ne hs]
  | coe z =>
    have hz : z ≠ 0 := by rintro rfl; exact hp ⟨(), rfl⟩
    have hd : DifferentiableAt ℂ (fun s : ℂ => (s⁻¹) ^ (k + 1)) z := (differentiableAt_inv hz).pow _
    refine ⟨OnePoint.continuousAt_coe.2 hd.continuousAt, ?_⟩
    have hc : chartAt ℂ (z : OnePoint ℂ) = chartZero := rfl
    simp only [mfld_simps, hc, chartAt_self_eq, Function.id_comp, differentiableWithinAt_univ, chartZero_coe]
    exact hd

theorem isExpansionAtZero_pole_comp (k : ℕ) :
    IsExpansionAtZero (single (-((k : ℤ) + 1)) 1) (pole k ∘ chartZero.symm) :=
  (isExpansionAtZero_single _ _).congr (Eventually.of_forall fun s => by
    change 1 * s ^ (-((k : ℤ) + 1)) = s⁻¹ ^ (k + 1)
    rw [one_mul, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by simp, zpow_neg, zpow_natCast, inv_pow])

/-- The constant-term form on one Fock space. -/
def vacuumForm : Module.Dual ℂ (⨂[ℂ] _ : Unit, MvPolynomial ℕ ℂ) :=
  PiTensorProduct.lift ((MultilinearMap.ofSubsingleton ℂ (MvPolynomial ℕ ℂ) ℂ ())
    ((MvPolynomial.aeval fun _ : ℕ => (0 : ℂ)).toLinearMap))

theorem vacuumForm_tprod (v : Unit → MvPolynomial ℕ ℂ) :
    vacuumForm (PiTensorProduct.tprod ℂ v) = MvPolynomial.constantCoeff (v ()) := by
  simp [vacuumForm]

theorem fockOperator_one (μ ℓ : ℂ) (p : MvPolynomial ℕ ℂ) :
    fockOperator μ ℓ (single 0 1) p = μ • p := by
  have h1 : creation (single 0 1) = 0 := by
    have : creationPart (single 0 1) = 0 := Finsupp.ext fun k => by
      rw [creationPart_apply, HahnSeries.coeff_single_of_ne (by omega)]; rfl
    rw [creation, LinearMap.comp_apply, this, map_zero]
  have h2 : annihilation ℓ (single 0 1) = 0 := MvPolynomial.derivation_ext fun k => by
    rw [annihilation, MvPolynomial.mkDerivation_X,
      HahnSeries.coeff_single_of_ne (by omega)]
    simp
  rw [fockOperator_apply, h1, h2, HahnSeries.coeff_single_same]
  simp

theorem fockOperator_pole (μ ℓ : ℂ) (k : ℕ) (p : MvPolynomial ℕ ℂ) :
    fockOperator μ ℓ (single (-((k : ℤ) + 1)) 1) p = MvPolynomial.X k * p := by
  have h1 : creation (single (-((k : ℤ) + 1)) 1) = MvPolynomial.X k := by
    have : creationPart (single (-((k : ℤ) + 1)) 1) = Finsupp.single k 1 := Finsupp.ext fun j => by
      rw [creationPart_apply, HahnSeries.coeff_single, Finsupp.single_apply]
      split_ifs <;> first | rfl | omega
    rw [creation, LinearMap.comp_apply, this, Finsupp.linearCombination_single, one_smul]
  have h2 : annihilation ℓ (single (-((k : ℤ) + 1)) 1) = 0 := MvPolynomial.derivation_ext fun j => by
    rw [annihilation, MvPolynomial.mkDerivation_X,
      HahnSeries.coeff_single_of_ne (by omega)]
    simp
  rw [fockOperator_apply, h1, h2, HahnSeries.coeff_single_of_ne (by omega)]
  simp

/-- A Fock module of charge zero and any level at the origin has the constant-term block. -/
theorem vacuumForm_mem (ℓ : ℂ) :
    vacuumForm ∈ conformalBlocks origin (fun _ : Unit => fock 0 ℓ) := by
  rw [mem_conformalBlocks]
  intro x f c v hf hc
  rw [Fintype.sum_unique]
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, PiTensorProduct.map_tprod, vacuumForm_tprod, Function.update_self,
      fock_loop, LinearMap.smul_apply, fockOperator_apply, zero_mul, zero_smul, zero_add]
    have h2 : annihilation ℓ (c default) = 0 := MvPolynomial.derivation_ext fun k => by
      rw [annihilation, MvPolynomial.mkDerivation_X,
        coeff_eq_zero_of_origin hf (hc default) (by omega)]
      simp
    have h1 : MvPolynomial.constantCoeff (creation (c default)) = 0 := by
      simp [creation, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
        MvPolynomial.smul_eq_C_mul]
    simp [h1, h2, MvPolynomial.smul_eq_C_mul]
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]

/-- It spans the space of blocks, which is thus one-dimensional. -/
theorem conformalBlocks_origin_zero (ℓ : ℂ) :
    conformalBlocks origin (fun _ : Unit => fock 0 ℓ) = ℂ ∙ vacuumForm := by
  refine le_antisymm (fun φ hφ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 (vacuumForm_mem ℓ))
  rw [Submodule.mem_span_singleton]
  rw [mem_conformalBlocks] at hφ
  refine ⟨φ (PiTensorProduct.tprod ℂ fun _ => 1), ?_⟩
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, vacuumForm_tprod,
    smul_eq_mul]
  have hv : v = fun _ => v () := funext fun _ => rfl
  rw [hv]
  induction v () using MvPolynomial.induction_on with
  | C a =>
    have : (fun _ : Unit => (MvPolynomial.C a : MvPolynomial ℕ ℂ)) =
        Function.update (fun _ : Unit => (1 : MvPolynomial ℕ ℂ)) () (a • 1) :=
      funext fun _ => by simp [MvPolynomial.smul_eq_C_mul]
    rw [this, MultilinearMap.map_update_smul, Function.update_eq_self, map_smul,
      Function.update_self]
    simp [mul_comm, MvPolynomial.smul_eq_C_mul]
  | add p q hp hq =>
    have hu : ∀ r : MvPolynomial ℕ ℂ, (fun _ : Unit => r) =
        Function.update (fun _ : Unit => (1 : MvPolynomial ℕ ℂ)) () r := fun r =>
      funext fun _ => by simp
    simp only at hp hq ⊢
    rw [hu (p + q), MultilinearMap.map_update_add, map_add φ, ← hu p, ← hu q, ← hp, ← hq,
      map_add, mul_add]
  | mul_X p k _ =>
    have h := hφ 1 (pole k) (fun _ => single (-((k : ℤ) + 1)) 1)
      (PiTensorProduct.tprod ℂ fun _ => p) (mdifferentiableAt_pole k)
      (fun _ => isExpansionAtZero_pole_comp k)
    rw [Fintype.sum_unique, PiTensorProduct.map_tprod] at h
    simp only [Function.update_self, fock_loop, one_smul] at h
    simp only [fockOperator_pole, mul_comm (MvPolynomial.X k)] at h
    simp [h]

/-- The value at the first variable is not a block. -/
theorem exists_not_mem (ℓ : ℂ) :
    ∃ φ, φ ∉ conformalBlocks origin (fun _ : Unit => fock 0 ℓ) := by
  refine ⟨PiTensorProduct.lift ((MultilinearMap.ofSubsingleton ℂ (MvPolynomial ℕ ℂ) ℂ ())
    ((MvPolynomial.aeval fun _ : ℕ => (1 : ℂ)).toLinearMap)), fun h => ?_⟩
  rw [mem_conformalBlocks] at h
  have h := h 1 (pole 0) (fun _ => single (-(((0 : ℕ) : ℤ) + 1)) 1)
    (PiTensorProduct.tprod ℂ fun _ => 1) (mdifferentiableAt_pole 0)
    (fun _ => isExpansionAtZero_pole_comp 0)
  rw [Fintype.sum_unique, PiTensorProduct.map_tprod] at h
  simp only [Function.update_self, fock_loop, one_smul, PiTensorProduct.lift.tprod,
    MultilinearMap.ofSubsingleton_apply_apply, AlgHom.toLinearMap_apply] at h
  simp only [fockOperator_pole] at h
  simp at h

/-- A Fock module of charge other than zero alone on the sphere has no blocks. -/
theorem conformalBlocks_origin_ne_zero {μ : ℂ} (hμ : μ ≠ 0) (ℓ : ℂ) :
    conformalBlocks origin (fun _ : Unit => fock μ ℓ) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ => PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  rw [mem_conformalBlocks] at hφ
  have h := hφ 1 (fun _ => 1) (fun _ => single 0 1) (PiTensorProduct.tprod ℂ v)
    (mdifferentiableAt_const_off 1) (fun _ => isExpansionAtZero_const 1)
  rw [Fintype.sum_unique, PiTensorProduct.map_tprod] at h
  simp only [fock_loop, one_smul] at h
  have h' : (fun i : Unit => Function.update (fun _ : Unit => LinearMap.id) default
      (fockOperator μ ℓ (single 0 1)) i (v i)) = Function.update v () (μ • v ()) :=
    funext fun i => by
      obtain rfl : i = default := rfl
      simp only [Function.update_self, fockOperator_one]
  rw [h', MultilinearMap.map_update_smul, Function.update_eq_self, map_smul, smul_eq_mul] at h
  simpa using (mul_eq_zero.1 h).resolve_left hμ

/-- A residue charge at the origin has no blocks: `z⁻¹` is allowed as `f`. -/
theorem conformalBlocks_residue_eq_bot (hκ : LinearMap.BilinForm.lieInvariant ℂ (LinearMap.mul ℂ ℂ))
    (hκs : LinearMap.BilinForm.IsSymm (LinearMap.mul ℂ ℂ)) (P : InsertionData (OnePoint ℂ) Unit)
    (hp : P.point () = ((0 : ℂ) : OnePoint ℂ)) (hc : P.coord () = chartZero)
    (ρ : Unit → AffineLaurent.LevelModule hκ hκs 0 ℂ)
    (hρ : ∀ (f : LaurentSeries ℂ) (x : ℂ), (ρ ()).toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)) =
      (x * f.coeff (-1)) • 1) :
    conformalBlocks P ρ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ => PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  have h := mem_conformalBlocks.1 hφ 1 (pole 0) (fun _ => single (-(((0 : ℕ) : ℤ) + 1)) 1)
    (PiTensorProduct.tprod ℂ v)
    (fun p hp' => mdifferentiableAt_pole 0 p fun ⟨_, h'⟩ => hp' ⟨(), hp.trans h'⟩)
    (fun _ => by rw [hc]; exact isExpansionAtZero_pole_comp 0)
  rw [Fintype.sum_unique, PiTensorProduct.map_tprod] at h
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
  refine Eq.trans ?_ h
  congr 1
  refine congrArg _ (funext fun _ => ?_)
  simp [hρ]

theorem sum_map_charge (μ ν : ℂ) (c : Fin 2 → LaurentSeries ℂ) (x : ℂ)
    (v : ⨂[ℂ] _ : Fin 2, ℂ) :
    ∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
      (((fun i => charge (![μ, ν] i)) i).toLieHom (AffineLaurent.loop _ _ (c i ⊗ₜ x)))) v =
      (x * (μ * (c 0).coeff 0 + ν * (c 1).coeff 0)) • v := by
  rw [Fin.sum_univ_two]
  simp only [charge, lineModule_loop, LinearMap.coe_mk, AddHom.coe_mk, smul_smul,
    PiTensorProduct.map_update_smul, LinearMap.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Module.End.one_eq_id, Function.update_eq_self]
  erw [PiTensorProduct.map_id]
  simp [← add_smul, mul_add]

/-- Charges `μ` and `-μ` at `0` and `∞`: every form is a block. -/
theorem conformalBlocks_poles (μ : ℂ) :
    conformalBlocks poles (fun i => charge (![μ, -μ] i)) = ⊤ := by
  refine eq_top_iff.2 fun φ _ => mem_conformalBlocks.2 fun x f c v hf hc => ?_
  have hd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ (fun s : ℂ => f s) z := fun z hz =>
    differentiableAt_of_holomorphic_off (fun p hp => hf p (range_point_poles.symm ▸ hp)) hz
  have hb : (c 1).IsExpansionAtZero fun s => f ((s⁻¹ : ℂ) : OnePoint ℂ) := (hc 1).congr (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact comp_chartInfty_symm hs)
  rw [sum_map_charge, coeff_eq_coeff_neg hd (a := c 0) (hc 0) hb 0]
  simp

/-- Opposite charges at `0` and `∞`, for any modules acting by their charges. -/
theorem conformalBlocks_eq_top_of_opposite (μ : ℂ) (hκ : LinearMap.BilinForm.lieInvariant ℂ (LinearMap.mul ℂ ℂ))
    (hκs : LinearMap.BilinForm.IsSymm (LinearMap.mul ℂ ℂ))
    (P : InsertionData (OnePoint ℂ) (Fin 2))
    (hp : P.point = ![((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)])
    (hc : P.coord = ![chartZero, chartInfty])
    (ρ : Fin 2 → AffineLaurent.LevelModule hκ hκs 0 ℂ)
    (hρ : ∀ i (f : LaurentSeries ℂ) (x : ℂ), (ρ i).toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)) =
      (![μ, -μ] i * x * f.coeff 0) • 1) :
    conformalBlocks P ρ = ⊤ := by
  refine eq_top_iff.2 fun φ _ => mem_conformalBlocks.2 fun x f c v hf hexp => ?_
  have h := mem_conformalBlocks.1 ((conformalBlocks_poles μ).symm ▸ Submodule.mem_top
    : φ ∈ conformalBlocks poles fun i => charge (![μ, -μ] i)) x f c v
    (fun p hp' => hf p (by rw [hp]; exact hp'))
    (fun i => by have := hexp i; rwa [hc] at this)
  refine Eq.trans (congrArg φ (Finset.sum_congr rfl fun i _ => ?_)) h
  rw [hρ, charge, lineModule_loop]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
  ring_nf

/-- Two charges with sum other than zero have no blocks. -/
theorem conformalBlocks_poles_ne_zero {μ ν : ℂ} (h : μ + ν ≠ 0) :
    conformalBlocks poles (fun i => charge (![μ, ν] i)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ => LinearMap.ext fun v => ?_
  have h0 := mem_conformalBlocks.1 hφ 1 (fun _ => 1) (fun _ => single 0 1) v
    (fun _ _ => mdifferentiableAt_const) (fun _ => isExpansionAtZero_const 1)
  rw [sum_map_charge, map_smul, smul_eq_mul] at h0
  simpa using (mul_eq_zero.1 h0).resolve_left (by simpa using h)

end CFT.ConformalBlockTest

end
