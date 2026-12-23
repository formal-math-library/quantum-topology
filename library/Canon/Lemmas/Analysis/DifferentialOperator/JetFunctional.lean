/-
Linear functionals of finite jets are combinations of partial derivatives.
-/
import Canon.Lemmas.Analysis.DifferentialOperator.Monomial
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Functionals of finite jets

A linear functional on smooth maps `(ι → ℝ) → V` which kills every centred monomial of degree
`m + 1` times a smooth map is a combination `u ↦ ∑ α, a α (∂ᵅ u c)` of the partial derivatives of
degree at most `m` at the centre.  If such a functional is given at every point of an open set and
depends smoothly on the point when applied to fixed monomials, its coefficients are smooth.  This
is the local form of a differential operator given by iterated commutators: such an operator
evaluated at a point is a functional of this kind.

## Main results

* `DifferentialOperator.IsJetFunctional.apply_eq`: the formula.
* `DifferentialOperator.exists_smooth_coefficients`: smooth coefficients of a family.
* `DifferentialOperator.IsJetFunctional.apply_linear_pow`: the part of top degree.
-/

open Set Filter EllipticTorus
open scoped ContDiff Topology Nat

noncomputable section

namespace DifferentialOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [IsScalarTower ℝ 𝕜 V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace 𝕜 W]
  [IsScalarTower ℝ 𝕜 W]

/-- The multi-indices of degree at most `m`. -/
def multiIndices (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Finset.range (m + 1)).filter fun α => ∑ i, α i ≤ m

/-- The multi-indices of degree at most `m` are those. -/
@[simp]
theorem mem_multiIndices {m : ℕ} {α : ι → ℕ} : α ∈ multiIndices ι m ↔ ∑ i, α i ≤ m := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  exact fun h i => Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)

variable (𝕜) in
/-- A functional on smooth maps which is linear and kills the monomials of degree `m + 1` centred
at `c` times smooth maps. -/
structure IsJetFunctional (m : ℕ) (c : ι → ℝ) (Λ : ((ι → ℝ) → V) → W) : Prop where
  map_add : ∀ f g : (ι → ℝ) → V, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    Λ (fun x => f x + g x) = Λ f + Λ g
  map_smul : ∀ (a : 𝕜) (f : (ι → ℝ) → V), ContDiff ℝ ∞ f → Λ (fun x => a • f x) = a • Λ f
  vanish : ∀ γ : ι → ℕ, ∑ i, γ i = m + 1 → ∀ g : (ι → ℝ) → V, ContDiff ℝ ∞ g →
    Λ (fun x => coordMonomial γ (x - c) • g x) = 0

namespace IsJetFunctional

variable {m : ℕ} {c : ι → ℝ} {Λ : ((ι → ℝ) → V) → W}

omit [DecidableEq ι] [IsScalarTower ℝ 𝕜 V] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] in
/-- A jet functional kills the zero map. -/
theorem map_zero (h : IsJetFunctional 𝕜 m c Λ) : Λ (fun _ => 0) = 0 := by
  simpa using h.map_smul 0 (fun _ => 0) contDiff_const

omit [DecidableEq ι] [IsScalarTower ℝ 𝕜 V] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] in
/-- A jet functional is additive over finite sums. -/
theorem map_sum (h : IsJetFunctional 𝕜 m c Λ) {κ : Type*} (s : Finset κ)
    {f : κ → (ι → ℝ) → V} (hf : ∀ k ∈ s, ContDiff ℝ ∞ (f k)) :
    Λ (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, Λ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.map_zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [h.map_add _ _ (hf k (Finset.mem_insert_self k s))
      (ContDiff.sum fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

omit [DecidableEq ι] [IsScalarTower ℝ 𝕜 V] [NormedSpace 𝕜 V] in
/-- A centred monomial times a constant is smooth. -/
theorem contDiff_monomial_smul_const (α : ι → ℕ) (c : ι → ℝ) (v : V) :
    ContDiff ℝ ∞ fun x => coordMonomial α (x - c) • v :=
  (contDiff_coordMonomial_sub α c).smul contDiff_const

/-- The coefficient of `∂ᵅ` of a jet functional. -/
def coefficient (h : IsJetFunctional 𝕜 m c Λ) (α : ι → ℕ) : V →ₗ[𝕜] W where
  toFun v := (indexFactorial α : 𝕜)⁻¹ • Λ fun x => coordMonomial α (x - c) • v
  map_add' v w := by
    simp only [smul_add]
    rw [h.map_add _ _ (contDiff_monomial_smul_const α c v) (contDiff_monomial_smul_const α c w),
      smul_add]
  map_smul' a v := by
    simp only [RingHom.id_apply]
    rw [show (fun x => coordMonomial α (x - c) • a • v) =
        fun x => a • coordMonomial α (x - c) • v from funext fun x => smul_comm _ _ _,
      h.map_smul _ _ (contDiff_monomial_smul_const α c v), smul_comm]

omit [DecidableEq ι] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] in
/-- A coefficient at a natural multiple of a vector. -/
theorem coefficient_factorial_smul (h : IsJetFunctional 𝕜 m c Λ) (α : ι → ℕ) (v : V) :
    h.coefficient α ((indexFactorial α : ℝ) • v) = Λ fun x => coordMonomial α (x - c) • v := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), LinearMap.map_smul]
  show ((indexFactorial α : ℝ) : 𝕜) • (indexFactorial α : 𝕜)⁻¹ •
    (Λ fun x => coordMonomial α (x - c) • v) = _
  rw [RCLike.ofReal_natCast, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (indexFactorial_ne_zero α)), one_smul]

/-- Derivatives at the centre of a monomial with constant coefficient. -/
theorem multiPartial_monomial_center (α γ : ι → ℕ) (v : V) (c : ι → ℝ) :
    multiPartial α (fun x => coordMonomial γ (x - c) • v) c =
      if α = γ then (indexFactorial γ : ℝ) • v else 0 := by
  rcases le_or_gt (∑ i, γ i) (∑ i, α i) with h | h
  · exact multiPartial_coordMonomial_smul α γ c v h c
  · rw [multiPartial_coordMonomial_smul_self c h contDiff_const,
      if_neg fun e : α = γ => by subst e; exact lt_irrefl _ h]

omit [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] in
/-- A jet functional is the combination of the partial derivatives at the centre with its
coefficients. -/
theorem apply_eq [CompleteSpace V] (h : IsJetFunctional 𝕜 m c Λ) {u : (ι → ℝ) → V}
    (hu : ContDiff ℝ ∞ u) :
    Λ u = ∑ α ∈ multiIndices ι m, h.coefficient α (multiPartial α u c) := by
  suffices key : ∀ (n : ℕ) (γ : ι → ℕ), ∑ i, γ i + n = m + 1 → ∀ g : (ι → ℝ) → V,
      ContDiff ℝ ∞ g → Λ (fun x => coordMonomial γ (x - c) • g x) = ∑ α ∈ multiIndices ι m,
        h.coefficient α (multiPartial α (fun x => coordMonomial γ (x - c) • g x) c) by
    simpa using key (m + 1) 0 (by simp) u hu
  intro n
  induction n with
  | zero =>
    intro γ hγ g hg
    rw [h.vanish γ hγ g hg, eq_comm]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [mem_multiIndices] at hα
    rw [multiPartial_coordMonomial_smul_self c (by omega) hg, LinearMap.map_zero]
  | succ n ih =>
    intro γ hγ g hg
    obtain ⟨k, hk, hgk⟩ := exists_coord_decomposition hg c
    have h0 : ContDiff ℝ ∞ fun x => coordMonomial γ (x - c) • g c :=
      (contDiff_coordMonomial_sub γ c).smul contDiff_const
    have hi : ∀ i, ContDiff ℝ ∞ fun x => coordMonomial (γ + Pi.single i 1) (x - c) • k i x :=
      fun i => (contDiff_coordMonomial_sub _ c).smul (hk i)
    have heq : (fun x => coordMonomial γ (x - c) • g x) = fun x => coordMonomial γ (x - c) • g c +
        ∑ i, coordMonomial (γ + Pi.single i 1) (x - c) • k i x := funext fun x => by
      simp [coordMonomial_add, coordMonomial_single, hgk x, smul_add, Finset.smul_sum, smul_smul]
    have hconst : Λ (fun x => coordMonomial γ (x - c) • g c) = ∑ α ∈ multiIndices ι m,
        h.coefficient α (multiPartial α (fun x => coordMonomial γ (x - c) • g c) c) := by
      simp only [multiPartial_monomial_center, apply_ite (h.coefficient _), LinearMap.map_zero]
      rw [Finset.sum_eq_single γ (fun α _ e => by simp [e])
        (fun e => absurd (mem_multiIndices.2 (by omega)) e)]
      rw [if_pos rfl, coefficient_factorial_smul]
    rw [heq, h.map_add _ _ h0 (ContDiff.sum fun i _ => hi i),
      h.map_sum _ (fun i _ => hi i), hconst]
    refine (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ =>
      ih (γ + Pi.single i 1) (by rw [sum_add_single]; omega) (k i) (hk i))).trans ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [multiPartial_fun_add isOpen_univ α h0.contDiffOn
      (ContDiff.sum fun i _ => hi i).contDiffOn (mem_univ c)]
    simp only [_root_.map_add]
    rw [multiPartial_fun_sum isOpen_univ α _ (fun i _ => (hi i).contDiffOn) (mem_univ c)]
    simp only [_root_.map_sum]

omit [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] in
/-- The coefficients of the formula are unique. -/
theorem coefficient_eq (h : IsJetFunctional 𝕜 m c Λ) {a : (ι → ℕ) → V →ₗ[𝕜] W}
    (ha : ∀ u : (ι → ℝ) → V, ContDiff ℝ ∞ u →
      Λ u = ∑ α ∈ multiIndices ι m, a α (multiPartial α u c))
    {α : ι → ℕ} (hα : α ∈ multiIndices ι m) : h.coefficient α = a α := by
  ext v
  have e := ha _ (contDiff_monomial_smul_const α c v)
  simp only [multiPartial_monomial_center, apply_ite (a _), LinearMap.map_zero] at e
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (fun e => absurd hα e), if_pos rfl,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), LinearMap.map_smul, RCLike.ofReal_natCast] at e
  show (indexFactorial α : 𝕜)⁻¹ • (Λ fun x => coordMonomial α (x - c) • v) = _
  rw [e, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (indexFactorial_ne_zero α)), one_smul]

omit [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] in
/-- On the power of degree `m` of a centred linear form only the coefficients of degree `m`
count: this is the symbol. -/
theorem apply_linear_pow [CompleteSpace V] (h : IsJetFunctional 𝕜 m c Λ)
    (ℓ : (ι → ℝ) →L[ℝ] ℝ) (v : V) :
    Λ (fun x => ℓ (x - c) ^ m • v) = ∑ α ∈ multiIndices ι m, if ∑ i, α i = m then
      (((m ! : ℝ) * ∏ i, ℓ (coordVector i) ^ α i : ℝ) : 𝕜) • h.coefficient α v else 0 := by
  have hsm : ContDiff ℝ ∞ fun x => ℓ (x - c) ^ m • v :=
    ((ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).pow m).smul contDiff_const
  rw [h.apply_eq hsm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [mem_multiIndices] at hα
  rw [multiPartial, partialList_linear_pow_smul, length_indexList, degree, sub_self,
    ContinuousLinearMap.map_zero]
  split_ifs with e
  · rw [e, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), LinearMap.map_smul]
    simp [prod_map_indexList]
  · rw [zero_pow (by omega), mul_zero, zero_smul, LinearMap.map_zero]

end IsJetFunctional

variable [FiniteDimensional 𝕜 V]

omit [DecidableEq ι] in
/-- A family of linear maps depends smoothly on the parameter when its values do. -/
theorem contDiffOn_linearMap_apply {U : Set (ι → ℝ)} {T : (ι → ℝ) → V →ₗ[𝕜] W}
    (hT : ∀ v, ContDiffOn ℝ ∞ (fun x => T x v) U) {f : (ι → ℝ) → V} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => T x (f x)) U := by
  let b := Module.finBasis 𝕜 V
  have e : (fun x => T x (f x)) = fun x => ∑ j, b.coord j (f x) • T x (b j) := funext fun x => by
    conv_lhs => rw [← b.sum_repr (f x), _root_.map_sum]
    exact Finset.sum_congr rfl fun j _ => LinearMap.map_smul (T x) _ _
  rw [e]
  exact ContDiffOn.sum fun j _ =>
    ((((b.coord j).toContinuousLinearMap).restrictScalars ℝ).contDiff.comp_contDiffOn hf).smul
      (hT (b j))

omit [DecidableEq ι] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] in
/-- A family of continuous linear maps on a finite-dimensional space is smooth when its values
are. -/
theorem contDiffOn_clm_of_apply {U : Set (ι → ℝ)} {T : (ι → ℝ) → V →L[𝕜] W}
    (hT : ∀ v, ContDiffOn ℝ ∞ (fun x => T x v) U) : ContDiffOn ℝ ∞ T U := by
  let b := Module.finBasis 𝕜 V
  have e : T = fun x => ∑ j,
      ContinuousLinearMap.smulRightL 𝕜 V W (b.coord j).toContinuousLinearMap (T x (b j)) := by
    funext x
    ext v
    conv_lhs => rw [← b.sum_repr v, _root_.map_sum]
    rw [sum_apply]
    exact Finset.sum_congr rfl fun j _ => (T x).map_smul _ _
  rw [e]
  exact ContDiffOn.sum fun j _ =>
    (((ContinuousLinearMap.smulRightL 𝕜 V W (b.coord j).toContinuousLinearMap).restrictScalars
      ℝ).contDiff.comp_contDiffOn (hT (b j)))

/-- A family of jet functionals on an open set which depends smoothly on the point when applied to
fixed monomials has smooth coefficients, and it acts on smooth maps as the differential operator
with these coefficients. -/
theorem exists_smooth_coefficients {m : ℕ} {U : Set (ι → ℝ)} {Λ : (ι → ℝ) → ((ι → ℝ) → V) → W}
    (hΛ : ∀ x ∈ U, IsJetFunctional 𝕜 m x (Λ x))
    (hsm : ∀ γ ∈ multiIndices ι m, ∀ v : V,
      ContDiffOn ℝ ∞ (fun x => Λ x fun y => coordMonomial γ y • v) U) :
    ∃ a : (ι → ℕ) → (ι → ℝ) → V →L[𝕜] W, (∀ α ∈ multiIndices ι m, ContDiffOn ℝ ∞ (a α) U) ∧
      ∀ x ∈ U, ∀ u : (ι → ℝ) → V, ContDiff ℝ ∞ u →
        Λ x u = ∑ α ∈ multiIndices ι m, a α x (multiPartial α u x) := by
  classical
  have : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let A : (ι → ℕ) → (ι → ℝ) → V →ₗ[𝕜] W := fun α x =>
    if hx : x ∈ U then (hΛ x hx).coefficient α else 0
  have hA : ∀ x ∈ U, ∀ u : (ι → ℝ) → V, ContDiff ℝ ∞ u →
      Λ x u = ∑ α ∈ multiIndices ι m, A α x (multiPartial α u x) := fun x hx u hu => by
    rw [(hΛ x hx).apply_eq hu]
    simp [A, hx]
  have hAsm : ∀ (d : ℕ) (γ : ι → ℕ), ∑ i, γ i = d → γ ∈ multiIndices ι m →
      ∀ v, ContDiffOn ℝ ∞ (fun x => A γ x v) U := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro γ hd hγ v
      have hγv : ContDiff ℝ ∞ fun y : ι → ℝ => coordMonomial γ y • v := by
        simpa using IsJetFunctional.contDiff_monomial_smul_const γ 0 v
      have key : ∀ x ∈ U, (indexFactorial γ : 𝕜) • A γ x v =
          Λ x (fun y => coordMonomial γ y • v) -
            ∑ α ∈ (multiIndices ι m).filter (fun α => ∑ i, α i < d),
              A α x (multiPartial α (fun y => coordMonomial γ y • v) x) := fun x hx => by
        rw [hA x hx _ hγv, ← Finset.sum_filter_add_sum_filter_not (multiIndices ι m)
          (fun α => ∑ i, α i < d), add_sub_cancel_left,
          Finset.sum_eq_single γ]
        · have := multiPartial_coordMonomial_smul γ γ 0 v le_rfl x
          simp only [sub_zero, if_true] at this
          rw [this, RCLike.real_smul_eq_coe_smul (K := 𝕜), LinearMap.map_smul,
            RCLike.ofReal_natCast]
        · intro α hα hne
          simp only [Finset.mem_filter, not_lt] at hα
          have := multiPartial_coordMonomial_smul α γ 0 v (by omega) x
          simp only [sub_zero, if_neg hne] at this
          rw [this, LinearMap.map_zero]
        · intro h
          exact absurd (Finset.mem_filter.2 ⟨hγ, by omega⟩) h
      have hs : ContDiffOn ℝ ∞ (fun x => (indexFactorial γ : 𝕜) • A γ x v) U := by
        refine ContDiffOn.congr ?_ key
        refine (hsm γ hγ v).sub (ContDiffOn.sum fun α hα => ?_)
        rw [Finset.mem_filter] at hα
        exact contDiffOn_linearMap_apply (ih _ hα.2 α rfl hα.1)
          ((contDiff_multiPartial α hγv).contDiffOn)
      refine (hs.const_smul (indexFactorial γ : 𝕜)⁻¹).congr fun x _ => ?_
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (indexFactorial_ne_zero γ)), one_smul]
  exact ⟨fun α x => (A α x).toContinuousLinearMap,
    fun α hα => contDiffOn_clm_of_apply fun v => hAsm _ α rfl hα v,
    fun x hx u hu => hA x hx u hu⟩

end DifferentialOperator
