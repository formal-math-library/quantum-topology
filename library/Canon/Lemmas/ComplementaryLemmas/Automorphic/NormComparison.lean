import Canon.Lemmas.ComplementaryLemmas.Automorphic.BlockSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Comparison of two norms of a commutative group

Let `σ` and `τ` be continuous homomorphisms from `ℝˣ` or `ℂˣ` to `GL_m(ℂ)` and `GL_n(ℂ)`. If `τ` is
semisimple with compact kernel and image closed among all matrices, then the norm
`tr(σ(x)ᴴ σ(x))^{1/2}` is at most a multiple of a power of the norm `tr(τ(x)ᴴ τ(x))^{1/2}`. So two
norms of this kind give the same functions of moderate growth.

The closed image gives `τ(2)` and `τ(1/2)` eigenvalues of absolute value greater than `1`, because
both elements have unbounded powers. So the norm of `τ` grows exponentially along these powers,
while the norm of `σ` grows at most exponentially.

## Main results

* `ComplementaryLemmas.traceNorm`: the norm `tr(Aᴴ A)^{1/2}` of a matrix.
* `ComplementaryLemmas.iSup_eigenspace_eq_top`: in a semisimple representation of a commutative group each
  element is diagonalisable.
* `ComplementaryLemmas.exists_traceNorm_le_mul_pow`: the comparison, for a commutative group covered by
  compact translates of the powers of finitely many elements.
* `ComplementaryLemmas.exists_traceNorm_le_mul_pow_units`: the comparison for `ℝˣ` and `ℂˣ`.
-/

open Function Set Topology
open scoped Matrix

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ}

/-- The norm `tr(Aᴴ A)^{1/2}` of a matrix. -/
def traceNorm (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := √(Matrix.trace (Aᴴ * A)).re

section

open scoped Matrix.Norms.Frobenius

/-- The norm `tr(Aᴴ A)^{1/2}` is the Frobenius norm. -/
theorem traceNorm_eq_norm (A : Matrix (Fin n) (Fin n) ℂ) : traceNorm A = ‖A‖ := by
  rw [traceNorm, re_trace_conjTranspose_mul_self, Matrix.frobenius_norm_def, Finset.sum_comm,
    Real.sqrt_eq_rpow]
  norm_cast

/-- The norm `tr(Aᴴ A)^{1/2}` is submultiplicative. -/
theorem traceNorm_mul_le (A B : Matrix (Fin n) (Fin n) ℂ) :
    traceNorm (A * B) ≤ traceNorm A * traceNorm B := by
  rw [traceNorm_eq_norm, traceNorm_eq_norm, traceNorm_eq_norm]
  exact norm_mul_le A B

end

/-- The norm `tr(Aᴴ A)^{1/2}` is not negative. -/
theorem traceNorm_nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ traceNorm A := Real.sqrt_nonneg _

/-- The norm `tr(Aᴴ A)^{1/2}` is continuous. -/
theorem continuous_traceNorm : Continuous (traceNorm (n := n)) := by
  unfold traceNorm
  fun_prop

/-- The norm of `Av` is at most `tr(Aᴴ A)^{1/2}` times the sum of the absolute values of the
coordinates of `v`. -/
theorem norm_mulVec_le (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ‖A *ᵥ v‖ ≤ traceNorm A * ∑ j, ‖v j‖ := by
  have h0 : 0 ≤ traceNorm A * ∑ j, ‖v j‖ := mul_nonneg (traceNorm_nonneg A) (by positivity)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_entry_le_sqrt_trace A i j) (norm_nonneg _)

section Eigen

variable {G V : Type*} [CommGroup G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ G V}

/-- In a semisimple representation of a commutative group each element is diagonalisable. -/
theorem iSup_eigenspace_eq_top (hρ : ρ.IsSemisimpleRepresentation) (a : G) :
    ⨆ μ, Module.End.eigenspace (ρ a) μ = ⊤ := by
  let S : Submodule ℂ V := ⨆ μ, Module.End.eigenspace (ρ a) μ
  have hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S := fun g v hv => by
    refine Submodule.iSup_induction _ (motive := fun v => ρ g v ∈ S) hv (fun μ w hw => ?_)
      (by rw [map_zero]; exact zero_mem _) fun x y hx hy => ?_
    · refine Submodule.mem_iSup_of_mem μ (Module.End.mapsTo_genEigenspace_of_comm ?_ μ 1 hw)
      rw [commute_iff_eq, ← map_mul, mul_comm, map_mul]
    · rw [map_add]
      exact add_mem hx hy
  let W : Subrepresentation ρ := ⟨S, fun g v hv => hS g v hv⟩
  obtain ⟨U, hU⟩ := hρ.exists_isCompl W
  have hU0 : U.toSubmodule = ⊥ := by
    by_contra h
    have : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.2 h
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
      ((ρ a).restrict fun v hv => U.apply_mem_toSubmodule a hv)
    obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
    have h1 : (u : V) ∈ W.toSubmodule := Submodule.mem_iSup_of_mem μ
      (Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hu.apply_eq_smul))
    have h2 : (u : V) ∈ W ⊓ U := ⟨h1, u.2⟩
    rw [hU.inf_eq_bot] at h2
    exact hu.2 (Subtype.ext h2)
  have h3 := congrArg Subrepresentation.toSubmodule hU.sup_eq_top
  rwa [Subrepresentation.toSubmodule_sup, hU0, sup_bot_eq] at h3

end Eigen

variable {G : Type*} [CommGroup G] [TopologicalSpace G] {m : ℕ} {σ : G →* GL (Fin m) ℂ}
  {τ : G →* GL (Fin n) ℂ} {a : G} {U : Set G}

/-- Let `τ` be semisimple with compact kernel and image closed among all matrices. If the powers of
`a` leave every compact set, then `τ(a)` has an eigenvalue of absolute value greater than `1`. -/
theorem exists_eigenvector_of_unbounded [IsTopologicalGroup G] [SigmaCompactSpace G]
    (hτ : Continuous τ) (hk : IsCompact (τ.ker : Set G))
    (hc : IsClosed (range fun g => (τ g : Matrix (Fin n) (Fin n) ℂ)))
    (hs : (matrixRep τ).IsSemisimpleRepresentation)
    (ha : ∀ K : Set G, IsCompact K → ∃ k : ℕ, a ^ k ∉ K) :
    ∃ (μ : ℂ) (v : Fin n → ℂ), 1 < ‖μ‖ ∧ Module.End.HasEigenvector (matrixRep τ a) μ v := by
  by_contra! h
  have h1 : ∀ v, ∃ C : ℝ, ∀ k : ℕ, ‖matrixRep τ (a ^ k) v‖ ≤ C := fun v => by
    refine Submodule.iSup_induction (Module.End.eigenspace (matrixRep τ a))
      (motive := fun v => ∃ C : ℝ, ∀ k : ℕ, ‖matrixRep τ (a ^ k) v‖ ≤ C)
      ((iSup_eigenspace_eq_top hs a).ge Submodule.mem_top) (fun μ v hv => ⟨‖v‖, fun k => ?_⟩)
      ⟨0, fun k => by rw [map_zero, norm_zero]⟩ ?_
    · rcases eq_or_ne v 0 with rfl | hv0
      · rw [map_zero]
      · have h2 : Module.End.HasEigenvector (matrixRep τ a) μ v := ⟨hv, hv0⟩
        have h3 : ‖μ‖ ≤ 1 := not_lt.1 fun h3 => h μ v h3 h2
        rw [map_pow, h2.pow_apply, norm_smul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg v) (pow_le_one₀ (norm_nonneg μ) h3)
    · rintro x y ⟨C, hC⟩ ⟨C', hC'⟩
      exact ⟨C + C', fun k => by
        rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hC k) (hC' k))⟩
  choose C hC using fun j : Fin n => h1 (Pi.single j 1)
  have hK : IsCompact (univ.pi fun _ => univ.pi fun j => Metric.closedBall (0 : ℂ) (C j) :
      Set (Matrix (Fin n) (Fin n) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨k, hk'⟩ := ha _ (isCompact_preimage_of_isClosed_range τ hτ hk hc hK)
  refine hk' fun i _ j _ => ?_
  rw [mem_closedBall_zero_iff]
  have h4 := (norm_le_pi_norm _ i).trans (hC j k)
  rwa [matrixRep_apply, Matrix.mulVec_single_one] at h4

/-- Under the same conditions `tr(τ(g)ᴴ τ(g))^{1/2}` grows at least exponentially along the powers
of `a`, uniformly on a compact set. -/
theorem exists_mul_pow_le_traceNorm [IsTopologicalGroup G] [SigmaCompactSpace G]
    (hτ : Continuous τ) (hk : IsCompact (τ.ker : Set G))
    (hc : IsClosed (range fun g => (τ g : Matrix (Fin n) (Fin n) ℂ)))
    (hs : (matrixRep τ).IsSemisimpleRepresentation)
    (ha : ∀ K : Set G, IsCompact K → ∃ k : ℕ, a ^ k ∉ K) (hU : IsCompact U) :
    ∃ c r : ℝ, 0 < c ∧ 1 < r ∧ ∀ (k : ℕ), ∀ u ∈ U, c * r ^ k ≤ traceNorm (τ (a ^ k * u)).1 := by
  obtain ⟨μ, v, hμ, hv⟩ := exists_eigenvector_of_unbounded hτ hk hc hs ha
  have h1 : 0 < ∑ j, ‖v j‖ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv.2
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨j, Finset.mem_univ j, norm_pos_iff.2 hj⟩
  have h2 : Continuous fun u => ‖matrixRep τ u v‖ :=
    ((Units.continuous_val.comp hτ).matrix_mulVec continuous_const).norm
  obtain ⟨c, hc0, hc⟩ := hU.exists_forall_le' h2.continuousOn (a := 0) fun u _ => by
    refine norm_pos_iff.2 fun h => hv.2 ?_
    rw [← Representation.inv_self_apply (matrixRep τ) u v, h, map_zero]
  refine ⟨c / ∑ j, ‖v j‖, ‖μ‖, div_pos hc0 h1, hμ, fun k u hu => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ h1]
  refine le_trans ?_ (norm_mulVec_le _ v)
  have h3 : matrixRep τ (a ^ k * u) v = μ ^ k • matrixRep τ u v := by
    rw [mul_comm, map_mul, Module.End.mul_apply, map_pow, hv.pow_apply, map_smul]
  rw [← matrixRep_apply, h3, norm_smul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (hc u hu) (by positivity)

/-- The norm `tr(σ(g)ᴴ σ(g))^{1/2}` grows at most exponentially along the powers of `a`, uniformly
on a compact set. -/
theorem exists_traceNorm_le_pow (hσ : Continuous σ) (hU : IsCompact U) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (k : ℕ), ∀ u ∈ U, traceNorm (σ (a ^ k * u)).1 ≤ B ^ k * B := by
  obtain ⟨C, hC⟩ := hU.exists_bound_of_continuousOn
    (continuous_traceNorm.comp (Units.continuous_val.comp hσ)).continuousOn
  let B := max (max 1 C) (traceNorm (σ a).1)
  have hB : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨B, hB, fun k u hu => ?_⟩
  induction k with
  | zero =>
    rw [pow_zero, one_mul, pow_zero, one_mul]
    exact (le_abs_self _).trans ((hC u hu).trans ((le_max_right _ _).trans (le_max_left _ _)))
  | succ k ih =>
    rw [pow_succ', mul_assoc, map_mul, Units.val_mul, pow_succ', mul_assoc]
    exact (traceNorm_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) ih (traceNorm_nonneg _) (zero_le_one.trans hB))

/-- Let `σ` and `τ` be continuous homomorphisms from a commutative `σ`-compact group to `GL_m(ℂ)`
and `GL_n(ℂ)`, where `τ` is semisimple with compact kernel and image closed among all matrices. If
the group is covered by compact translates of the powers of finitely many elements, each with
unbounded powers, then the norm of `σ` is at most a multiple of a power of the norm of `τ`. -/
theorem exists_traceNorm_le_mul_pow [IsTopologicalGroup G] [SigmaCompactSpace G]
    (hσ : Continuous σ) (hτ : Continuous τ) (hk : IsCompact (τ.ker : Set G))
    (hc : IsClosed (range fun g => (τ g : Matrix (Fin n) (Fin n) ℂ)))
    (hs : (matrixRep τ).IsSemisimpleRepresentation) (F : Finset G)
    (ha : ∀ a ∈ F, ∀ K : Set G, IsCompact K → ∃ k : ℕ, a ^ k ∉ K) (hU : IsCompact U)
    (hF : ∀ x, ∃ a ∈ F, ∃ k : ℕ, ∃ u ∈ U, a ^ k * u = x) :
    ∃ (C : ℝ) (N : ℕ), ∀ x, traceNorm (σ x).1 ≤ C * traceNorm (τ x).1 ^ N := by
  have h1 : ∀ a ∈ F, ∀ᶠ N : ℕ in Filter.atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), ∀ u ∈ U,
      traceNorm (σ (a ^ k * u)).1 ≤ C * traceNorm (τ (a ^ k * u)).1 ^ N := fun a haF => by
    obtain ⟨B, hB, hσB⟩ := exists_traceNorm_le_pow (a := a) hσ hU
    obtain ⟨c, r, hc0, hr, hτr⟩ := exists_mul_pow_le_traceNorm hτ hk hc hs (ha a haF) hU
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop B] with N hN
    refine ⟨B / c ^ N, by positivity, fun k u hu => (hσB k u hu).trans ?_⟩
    have h2 : (c * r ^ k) ^ N ≤ traceNorm (τ (a ^ k * u)).1 ^ N :=
      pow_le_pow_left₀ (by positivity) (hτr k u hu) N
    have h3 : B ^ k ≤ (r ^ k) ^ N := by
      rw [pow_right_comm]
      exact pow_le_pow_left₀ (zero_le_one.trans hB) hN k
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc B ^ k * B * c ^ N ≤ (r ^ k) ^ N * B * c ^ N := by gcongr
      _ = B * (c * r ^ k) ^ N := by ring
      _ ≤ B * traceNorm (τ (a ^ k * u)).1 ^ N := by gcongr
  obtain ⟨N, hN⟩ := ((Filter.eventually_all_finset F).2 h1).exists
  choose! C hC0 hC using hN
  refine ⟨∑ a ∈ F, C a, N, fun x => ?_⟩
  obtain ⟨a, haF, k, u, hu, rfl⟩ := hF x
  refine (hC a haF k u hu).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (traceNorm_nonneg _) N))
  exact Finset.single_le_sum (fun b hb => hC0 b hb) haF

section Units

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The units `u` with `‖u‖ ≤ 2` and `‖u⁻¹‖ ≤ 2` form a compact set. -/
theorem isCompact_units_annulus : IsCompact {u : 𝕜ˣ | ‖(u : 𝕜)‖ ≤ 2 ∧ ‖((u⁻¹ : 𝕜ˣ) : 𝕜)‖ ≤ 2} := by
  have h := (Units.isClosedEmbedding_embedProduct (α := 𝕜)).isCompact_preimage
    ((isCompact_closedBall (0 : 𝕜) 2).prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2
      (isCompact_closedBall (0 : 𝕜) 2)))
  convert h using 1
  ext u
  rw [mem_preimage, mem_prod, mem_preimage, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
  rfl

/-- The powers of the unit `2` and those of its inverse leave every compact set. -/
theorem exists_pow_notMem {a : 𝕜ˣ} (ha : ‖(a : 𝕜)‖ = 2 ∨ ‖((a⁻¹ : 𝕜ˣ) : 𝕜)‖ = 2) {K : Set 𝕜ˣ}
    (hK : IsCompact K) : ∃ k : ℕ, a ^ k ∉ K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn Units.continuous_val.continuousOn
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn
    (f := fun u : 𝕜ˣ => ((u⁻¹ : 𝕜ˣ) : 𝕜)) Units.continuous_coe_inv.continuousOn
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max C C') (one_lt_two (α := ℝ))
  refine ⟨k, fun h => ?_⟩
  rcases ha with ha | ha
  · have h1 := hC _ h
    rw [Units.val_pow_eq_pow_val, norm_pow, ha] at h1
    exact (hk.trans_le h1).not_ge (le_max_left _ _)
  · have h1 := hC' _ h
    rw [← inv_pow, Units.val_pow_eq_pow_val, norm_pow, ha] at h1
    exact (hk.trans_le h1).not_ge (le_max_right _ _)

/-- Every unit is a power of `2` or of its inverse times an element of a fixed compact set. -/
theorem exists_pow_mul_eq {a : 𝕜ˣ} (ha : ‖(a : 𝕜)‖ = 2) (x : 𝕜ˣ) :
    ∃ b ∈ ({a, a⁻¹} : Finset 𝕜ˣ), ∃ k : ℕ,
      ∃ u ∈ {u : 𝕜ˣ | ‖(u : 𝕜)‖ ≤ 2 ∧ ‖((u⁻¹ : 𝕜ˣ) : 𝕜)‖ ≤ 2}, b ^ k * u = x := by
  have key : ∀ x : 𝕜ˣ, 1 ≤ ‖(x : 𝕜)‖ → ∃ k : ℕ,
      ∃ u ∈ {u : 𝕜ˣ | ‖(u : 𝕜)‖ ≤ 2 ∧ ‖((u⁻¹ : 𝕜ˣ) : 𝕜)‖ ≤ 2}, a ^ k * u = x := fun x hx => by
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hx one_lt_two
    have h0 : ‖((a ^ k : 𝕜ˣ) : 𝕜)‖ = 2 ^ k := by rw [Units.val_pow_eq_pow_val, norm_pow, ha]
    refine ⟨k, (a ^ k)⁻¹ * x, ⟨?_, ?_⟩, mul_inv_cancel_left _ _⟩
    · rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, h0, inv_mul_le_iff₀
        (by positivity), ← pow_succ]
      exact hk'.le
    · rw [mul_inv, inv_inv, Units.val_mul, norm_mul, h0, Units.val_inv_eq_inv_val, norm_inv,
        mul_inv_le_iff₀ (by positivity)]
      linarith
  rcases le_total 1 ‖(x : 𝕜)‖ with hx | hx
  · obtain ⟨k, u, hu, h⟩ := key x hx
    exact ⟨a, by simp, k, u, hu, h⟩
  · obtain ⟨k, u, hu, h⟩ := key x⁻¹ (by
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.2 x.ne_zero)).2 hx)
    refine ⟨a⁻¹, by simp, k, u⁻¹, ⟨hu.2, by rw [inv_inv]; exact hu.1⟩, ?_⟩
    rw [inv_pow, ← mul_inv, h, inv_inv]

/-- The non-zero real or complex numbers are a `σ`-compact group. -/
theorem sigmaCompactSpace_units : SigmaCompactSpace 𝕜ˣ :=
  (Units.isClosedEmbedding_embedProduct (α := 𝕜)).sigmaCompactSpace

/-- Two norms on the non-zero real or complex numbers are comparable: the norm of `σ` is at most a
multiple of a power of the norm of `τ`. -/
theorem exists_traceNorm_le_mul_pow_units {σ : 𝕜ˣ →* GL (Fin m) ℂ} {τ : 𝕜ˣ →* GL (Fin n) ℂ}
    (hσ : Continuous σ) (hτ : Continuous τ) (hk : IsCompact (τ.ker : Set 𝕜ˣ))
    (hc : IsClosed (range fun g => (τ g : Matrix (Fin n) (Fin n) ℂ)))
    (hs : (matrixRep τ).IsSemisimpleRepresentation) :
    ∃ (C : ℝ) (N : ℕ), ∀ x, traceNorm (σ x).1 ≤ C * traceNorm (τ x).1 ^ N := by
  have : SigmaCompactSpace 𝕜ˣ := sigmaCompactSpace_units
  let a : 𝕜ˣ := Units.mk0 2 two_ne_zero
  have ha : ‖(a : 𝕜)‖ = 2 := RCLike.norm_ofNat 2
  refine exists_traceNorm_le_mul_pow hσ hτ hk hc hs {a, a⁻¹} (fun b hb K hK => ?_)
    isCompact_units_annulus (exists_pow_mul_eq ha)
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact exists_pow_notMem (.inl ha) hK
  · rw [Finset.mem_singleton.1 hb]
    exact exists_pow_notMem (.inr (by rwa [inv_inv])) hK

end Units

end ComplementaryLemmas
