/-
Slope zero from the curves of the pillowcase.
-/
import Canon.DehnSurgery.PropertyP.Proofs.Pillowcase
import Canon.Lemmas.SU2Rep.SU2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Slope zero through the pillowcase

The line of the slope `0` in the pillowcase is that of the reducible representations, so curves
near it may meet representations with non-commutative image only if these come close to a
commutative one.  A limit of the linearised failure to commute with the meridian is then a
non-zero twisted additive function on the group, and so an eigencharacter on the abelianised
commutator subgroup with an eigenvalue `χ ≠ 1` on the unit circle.  When there is none, as for a
knot whose Alexander polynomial has no root there, the graph property gives representations with
non-commutative image of every surgery of slope at most `2` in absolute value, `0` included.

## Main results

* `GaugeAnalysis.hasNoUnitEigencharacter_of_commutator_eq`: the case of a perfect commutator
  subgroup.
* `GaugeAnalysis.eq_zero_of_map_mul`: twisted additive functions vanish without eigencharacters.
* `GaugeAnalysis.exists_pos_forall_le_norm_sub_one`: noncommutative representations stay away from
  those that send the longitude to `1`.
* `GaugeAnalysis.exists_noncommutative_map_eq_one`: the slope `0` for an abstract group.
* `GaugeAnalysis.exists_su2_nonabelian_of_abs_le_two_of_forall_curve`: all slopes.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement
open Metric Gauge Filter
open Matrix (specialUnitaryGroup)

noncomputable section

namespace GaugeAnalysis

/-- The commutator subgroup of `G` has no non-zero additive function to `ℂ` that conjugation by
`μ` multiplies by a number other than `1` on the unit circle. -/
abbrev HasNoUnitEigencharacter {G : Type*} [Group G] (μ : G) : Prop :=
  ∀ (χ : ℂ) (φ : G → ℂ), ‖χ‖ = 1 → χ ≠ 1 →
    (∀ x ∈ commutator G, ∀ y ∈ commutator G, φ (x * y) = φ x + φ y) →
    (∀ x ∈ commutator G, φ (μ * x * μ⁻¹) = χ * φ x) → ∀ x ∈ commutator G, φ x = 0

/-- A perfect commutator subgroup has no eigencharacters. -/
theorem hasNoUnitEigencharacter_of_commutator_eq {G : Type*} [Group G] (μ : G)
    (h : ⁅commutator G, commutator G⁆ = commutator G) : HasNoUnitEigencharacter μ := by
  intro χ φ _ _ hadd _ x hx
  let f : commutator G →* Multiplicative ℂ :=
    { toFun := fun y => Multiplicative.ofAdd (φ y)
      map_one' := by
        have := hadd 1 (one_mem _) 1 (one_mem _)
        rw [one_mul] at this
        rw [OneMemClass.coe_one, left_eq_add.1 this]
        rfl
      map_mul' := fun a b => by
        rw [Subgroup.coe_mul, hadd _ a.2 _ b.2]
        rfl }
  suffices hle : commutator G ≤ f.ker.map (commutator G).subtype by
    obtain ⟨y, hy, rfl⟩ := hle hx
    exact Multiplicative.ofAdd.injective hy
  refine h.ge.trans (Subgroup.commutator_le.2 fun a ha b hb =>
    ⟨⁅(⟨a, ha⟩ : commutator G), ⟨b, hb⟩⁆, ?_, map_commutatorElement _ _ _⟩)
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)

/-- A function that is additive up to a unitary character and kills a normal generator vanishes,
if there are no eigencharacters. -/
theorem eq_zero_of_map_mul {G : Type*} [Group G] {μ : G}
    (hμ : Subgroup.normalClosure {μ} = ⊤) (hΔ : HasNoUnitEigencharacter μ) (χ : G →* ℂ)
    (hχ : ∀ x, ‖χ x‖ = 1) (φ : G → ℂ) (hφ : ∀ x y, φ (x * y) = φ x + χ x * φ y)
    (hφμ : φ μ = 0) (x : G) : φ x = 0 := by
  have hφ1 : φ 1 = 0 := by simpa using hφ 1 1
  have hφinv : ∀ x, φ x⁻¹ = -(χ x⁻¹ * φ x) := fun x => by
    have h := hφ x⁻¹ x
    rw [inv_mul_cancel, hφ1] at h
    linear_combination -h
  have hcomm : ∀ x ∈ commutator G, χ x = 1 := fun x hx => by
    have hle : commutator G ≤ χ.toHomUnits.ker := Abelianization.commutator_subset_ker _
    simpa using congrArg Units.val (MonoidHom.mem_ker.1 (hle hx))
  have hzero : ∀ x ∈ commutator G, φ x = 0 := by
    by_cases h1 : χ μ = 1
    · -- then `χ = 1` and `φ` is additive
      intro x _
      have hχ1 : ∀ x, χ x = 1 := fun x => by
        have hle : Subgroup.normalClosure {μ} ≤ χ.toHomUnits.ker :=
          Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (Units.ext h1))
        simpa using congrArg Units.val (MonoidHom.mem_ker.1 (hle (hμ ▸ Subgroup.mem_top x)))
      let f : G →* Multiplicative ℂ :=
        { toFun := fun y => Multiplicative.ofAdd (φ y)
          map_one' := by rw [hφ1]; rfl
          map_mul' := fun a b => by rw [hφ, hχ1, one_mul]; rfl }
      have hle : Subgroup.normalClosure {μ} ≤ f.ker :=
        Subgroup.normalClosure_le_normal
          (Set.singleton_subset_iff.2 (congrArg Multiplicative.ofAdd hφμ))
      exact Multiplicative.ofAdd.injective
        (MonoidHom.mem_ker.1 (hle (hμ ▸ Subgroup.mem_top x)))
    · refine hΔ (χ μ) φ (hχ μ) h1 (fun x hx y _ => by rw [hφ, hcomm x hx, one_mul]) fun x _ => ?_
      rw [hφ, hφ, map_mul, hφinv, hφμ]
      ring
  let Z : Subgroup G :=
    { carrier := {x | φ x = 0}
      one_mem' := hφ1
      mul_mem' := fun {a b} ha hb => by
        show φ (a * b) = 0
        rw [hφ, ha, hb, mul_zero, add_zero]
      inv_mem' := fun {a} ha => by
        show φ a⁻¹ = 0
        rw [hφinv, ha, mul_zero, neg_zero] }
  have : Z.Normal := ⟨fun n hn g => by
    rw [show g * n * g⁻¹ = ⁅g, n⁆ * n by rw [commutatorElement_def]; group]
    exact Z.mul_mem (hzero _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      (Subgroup.mem_top _))) hn⟩
  have hle : Subgroup.normalClosure {μ} ≤ Z :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hφμ)
  exact hle (hμ ▸ Subgroup.mem_top x)

/-- The matrix of an element of `SU(2)` has norm one. -/
theorem norm_coe_su2 (a : specialUnitaryGroup (Fin 2) ℂ) :
    ‖(a : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Matrix.mem_specialUnitaryGroup_iff.1 a.2).1

/-- The inclusion of `SU(2)` in `U(2)`. -/
def su2ToUnitary :
    specialUnitaryGroup (Fin 2) ℂ →* unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
  Submonoid.inclusion fun _ h => (Matrix.mem_specialUnitaryGroup_iff.1 h).1

/-- The diagonal torus is continuous in its parameter. -/
theorem continuous_coe_torusSU2 :
    Continuous fun z : Circle => (torusSU2 z : Matrix (Fin 2) (Fin 2) ℂ) :=
  Continuous.matrix_diagonal (continuous_pi fun i => by
    fin_cases i
    · exact continuous_subtype_val
    · exact continuous_subtype_val.comp continuous_inv)

/-- The values `1` and `-1` of the diagonal torus are scalar. -/
theorem coe_torusSU2_eq_smul_one {z : Circle} (h : (z : ℂ) = ((z⁻¹ : Circle) : ℂ)) :
    (torusSU2 z : Matrix (Fin 2) (Fin 2) ℂ) = (z : ℂ) • 1 := by
  rw [coe_torusSU2, Matrix.smul_one_eq_diagonal]
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact h.symm

/-- Near the central elements of the torus a representation has commutative image. -/
theorem eventually_forall_commute {G : Type*} [Group G] [Group.FG G] {μ : G}
    (hμ : Subgroup.normalClosure {μ} = ⊤) {z : Circle} (hz : (z : ℂ) = ((z⁻¹ : Circle) : ℂ)) :
    ∀ᶠ w in 𝓝 z, ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ, σ μ = torusSU2 w →
      ∀ a b, Commute (σ a) (σ b) := by
  obtain ⟨δ, hδ, h⟩ := LowDimensionalTopology.exists_pos_forall_mem_zpowers_of_norm_sub_lt (G := G) hμ
    (c := (z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) fun a => (Commute.one_left a).smul_left _
  filter_upwards [continuous_coe_torusSU2.continuousAt (Metric.ball_mem_nhds _ hδ)] with w hw σ hσ
    a b
  rw [Set.mem_preimage, mem_ball_iff_norm, coe_torusSU2_eq_smul_one hz] at hw
  have hz' := h (su2ToUnitary.comp σ) (by simpa [su2ToUnitary, hσ] using hw)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hz' a)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hz' b)
  have hc : Commute (su2ToUnitary (σ a)) (su2ToUnitary (σ b)) := by
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← hm, ← hn]
    exact Commute.zpow_zpow_self _ _ _
  exact Submonoid.inclusion_injective _ (by simpa [su2ToUnitary] using hc.eq)

/-- The failure of `σ x` to commute with `σ μ`. -/
def bend {G : Type*} [Group G] (μ : G) (σ : G →* specialUnitaryGroup (Fin 2) ℂ) (x : G) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (σ x : Matrix (Fin 2) (Fin 2) ℂ) * σ μ - σ μ * σ x

/-- The failure to commute obeys a product rule. -/
theorem bend_mul {G : Type*} [Group G] (μ : G) (σ : G →* specialUnitaryGroup (Fin 2) ℂ)
    (x y : G) : bend μ σ (x * y) = σ x * bend μ σ y + bend μ σ x * σ y := by
  simp only [bend, map_mul, Submonoid.coe_mul]
  noncomm_ring

/-- The failure to commute is bounded by its total on a set of generators. -/
theorem exists_norm_bend_le {G : Type*} [Group G] (μ : G) {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    ∃ C, ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ,
      ‖bend μ σ x‖ ≤ C * ∑ s ∈ S, ‖bend μ σ s‖ := by
  induction (hS ▸ Subgroup.mem_top x : x ∈ Subgroup.closure (S : Set G)) using
    Subgroup.closure_induction with
  | mem s hs =>
    refine ⟨1, fun σ => ?_⟩
    rw [one_mul]
    exact Finset.single_le_sum (f := fun s => ‖bend μ σ s‖) (fun t _ => norm_nonneg _) hs
  | one => exact ⟨0, fun σ => by simp [bend]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨C, hC⟩ := ha
    obtain ⟨D, hD⟩ := hb
    refine ⟨D + C, fun σ => ?_⟩
    rw [bend_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans ?_))
    · rw [norm_coe_su2, one_mul]
      exact hD σ
    · rw [norm_coe_su2, mul_one]
      exact hC σ
  | inv a _ ha =>
    obtain ⟨C, hC⟩ := ha
    refine ⟨C, fun σ => ?_⟩
    have h := bend_mul μ σ a⁻¹ a
    have h1 : bend μ σ (a⁻¹ * a) = 0 := by simp [bend]
    rw [h1] at h
    have h2 : bend μ σ a⁻¹ = -((σ a⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * bend μ σ a *
        (σ a⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) := by
      have h3 : (σ a : Matrix (Fin 2) (Fin 2) ℂ) * (σ a⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        rw [← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [eq_neg_iff_add_eq_zero]
      calc _ = ((σ a⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * bend μ σ a +
            bend μ σ a⁻¹ * (σ a : Matrix (Fin 2) (Fin 2) ℂ)) *
            (σ a⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [add_mul, mul_assoc (bend μ σ a⁻¹), h3, mul_one, add_comm]
        _ = 0 := by rw [← h, zero_mul]
    rw [h2, norm_neg]
    refine le_trans ?_ (hC σ)
    refine (norm_mul_le _ _).trans ?_
    rw [norm_coe_su2, mul_one]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_coe_su2, one_mul]

/-- **The gap.**  Without eigencharacters, if no representation with non-commutative image sends
`lam` to `1`, then those whose value at `μ` lies in the torus keep a distance from them. -/
theorem exists_pos_forall_le_norm_sub_one {G : Type*} [Group G] [Group.FG G] {μ lam : G}
    (hμ : Subgroup.normalClosure {μ} = ⊤) (hΔ : HasNoUnitEigencharacter μ)
    (hno : ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ, σ lam = 1 → ∀ a b, Commute (σ a) (σ b)) :
    ∃ ε > 0, ∀ (σ : G →* specialUnitaryGroup (Fin 2) ℂ) (z : Circle), σ μ = torusSU2 z →
      (¬ ∀ a b, Commute (σ a) (σ b)) → ε ≤ ‖(σ lam : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
  by_contra hcon
  push Not at hcon
  choose σ z hσμ hnc hlt using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hnc' : ∀ n, ¬ ∀ a b, Commute (σ n a) (σ n b) := fun n h =>
    let ⟨a, b, hab⟩ := hnc n
    hab (h a b)
  have : CompactSpace (specialUnitaryGroup (Fin 2) ℂ) := SU2Rep.compactSpace_su2
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop := exists_ultrafilter_le _
  -- the limits of the representations and of the torus parameters
  have hlim : ∀ x, ∃ a, Tendsto (fun n => σ n x) U (𝓝 a) := fun x =>
    ⟨_, (U.map fun n => σ n x).le_nhds_lim⟩
  choose A hA using hlim
  obtain ⟨z₀, hz₀⟩ : ∃ a, Tendsto z U (𝓝 a) := ⟨_, (U.map z).le_nhds_lim⟩
  have hA' : ∀ x, Tendsto (fun n => (σ n x : Matrix (Fin 2) (Fin 2) ℂ)) U (𝓝 (A x).1) := fun x =>
    (continuous_subtype_val.tendsto _).comp (hA x)
  have hA1 : A 1 = 1 := tendsto_nhds_unique (hA 1) (by simp)
  have hAmul : ∀ x y, A (x * y) = A x * A y := fun x y => Subtype.ext <|
    tendsto_nhds_unique (hA' (x * y)) (by simpa using (hA' x).mul (hA' y))
  let a : G →* specialUnitaryGroup (Fin 2) ℂ := ⟨⟨A, hA1⟩, hAmul⟩
  have haμ : A μ = torusSU2 z₀ := Subtype.ext <| tendsto_nhds_unique (hA' μ)
    (((continuous_coe_torusSU2.tendsto z₀).comp hz₀).congr fun n => by simp [hσμ])
  -- the parameters do not tend to a central element
  have hz : (z₀ : ℂ) ≠ ((z₀⁻¹ : Circle) : ℂ) := fun h => by
    obtain ⟨n, hn⟩ := (hz₀.eventually (eventually_forall_commute (G := G) hμ h)).exists
    exact hnc' n (hn (σ n) (hσμ n))
  have halam : a lam = 1 := Subtype.ext <| tendsto_nhds_unique (hA' lam) <| by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => (hlt n).le) ?_)
    exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hcomm : ∀ x y, Commute (A x) (A y) := hno a halam
  -- so the limit is diagonal
  have hdiag : ∀ x, (A x : Matrix (Fin 2) (Fin 2) ℂ).IsDiag := fun x i j hij => by
    have h := congrArg Subtype.val (hcomm x μ).eq
    rw [Submonoid.coe_mul, Submonoid.coe_mul, haμ, coe_torusSU2] at h
    have h' := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h'
    refine (mul_eq_zero.1 (show (A x : Matrix (Fin 2) (Fin 2) ℂ) i j *
      ((z₀ : ℂ) - ((z₀⁻¹ : Circle) : ℂ)) = 0 from ?_)).resolve_right (sub_ne_zero.2 hz)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h' ⊢
      linear_combination -h'
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h' ⊢
      linear_combination h'
    · exact absurd rfl hij
  -- the limit of the linearised failure to commute
  obtain ⟨S, hS⟩ := Group.fg_def.1 ‹Group.FG G›
  let w : ℕ → ℝ := fun n => ∑ s ∈ S, ‖bend μ (σ n) s‖
  have hw0 : ∀ n, 0 ≤ w n := fun n => Finset.sum_nonneg fun s _ => norm_nonneg _
  have hw : ∀ n, 0 < w n := fun n => (hw0 n).lt_of_ne fun h => hnc' n <| by
    have hc : ∀ y, Commute (σ n y) (σ n μ) := fun y => by
      obtain ⟨C, hC⟩ := exists_norm_bend_le μ hS y
      have h0 : bend μ (σ n) y = 0 := norm_le_zero_iff.1 <| (hC (σ n)).trans
        (by rw [show (∑ s ∈ S, ‖bend μ (σ n) s‖) = 0 from h.symm, mul_zero])
      exact Subtype.ext (sub_eq_zero.1 h0)
    have hle : Subgroup.normalClosure {μ} ≤ (Subgroup.zpowers (σ n μ)).comap (σ n) := by
      refine (Subgroup.closure_le _).2 fun s hs => ?_
      obtain ⟨t, rfl, hts⟩ := Group.mem_conjugatesOfSet_iff.1 hs
      obtain ⟨y, rfl⟩ := isConj_iff.1 hts
      simp [(hc y).eq]
    intro p q
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hle (hμ ▸ Subgroup.mem_top p))
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (hle (hμ ▸ Subgroup.mem_top q))
    rw [← hk, ← hl]
    exact Commute.zpow_zpow_self _ _ _
  let e : ℕ → G → Matrix (Fin 2) (Fin 2) ℂ := fun n x => ((w n)⁻¹ : ℂ) • bend μ (σ n) x
  have hnorm : ∀ n x, ‖e n x‖ = ‖bend μ (σ n) x‖ / w n := fun n x => by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw0 n), div_eq_inv_mul]
  have hlimd : ∀ x, ∃ d, Tendsto (fun n => e n x) U (𝓝 d) := fun x => by
    obtain ⟨C, hC⟩ := exists_norm_bend_le μ hS x
    have hmem : ∀ n, e n x ∈ Metric.closedBall (0 : Matrix (Fin 2) (Fin 2) ℂ) C := fun n => by
      rw [mem_closedBall_zero_iff, hnorm, div_le_iff₀ (hw n)]
      exact hC (σ n)
    have : ProperSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.proper ℂ _
    obtain ⟨d, -, hd⟩ := (isCompact_closedBall _ C).ultrafilter_le_nhds (U.map fun n => e n x)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hmem)))
    exact ⟨d, hd⟩
  choose d hd using hlimd
  have hdmul : ∀ x y, d (x * y) =
      (A x : Matrix (Fin 2) (Fin 2) ℂ) * d y + d x * (A y : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun x y => tendsto_nhds_unique (hd (x * y))
      ((((hA' x).mul (hd y)).add ((hd x).mul (hA' y))).congr fun n => by
        simp [e, bend_mul, smul_add])
  have hdμ : d μ = 0 := tendsto_nhds_unique (hd μ)
    (tendsto_const_nhds.congr fun n => by simp [e, bend])
  have hd0 : ∀ x, d x = 0 := fun x => by
    ext i j
    have hent : ∀ (x : G) (l : Fin 2), ‖(A x : Matrix (Fin 2) (Fin 2) ℂ) l l‖ = 1 := fun x l => by
      have h := congrFun (congrFun
        (Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (A x).2).1) l) l
      rw [Matrix.mul_apply, Finset.sum_eq_single l (fun b _ hb => by
        rw [hdiag x (Ne.symm hb), zero_mul]) (by simp), Matrix.one_apply_eq,
        Matrix.star_apply] at h
      have h2 := congrArg (fun t : ℂ => ‖t‖) h
      simp only [norm_mul, norm_star, norm_one] at h2
      nlinarith [norm_nonneg ((A x : Matrix (Fin 2) (Fin 2) ℂ) l l)]
    have hne : ∀ x l, (A x : Matrix (Fin 2) (Fin 2) ℂ) l l ≠ 0 := fun x l h => by
      simpa [h] using hent x l
    have hentry : ∀ x y l, (A (x * y) : Matrix (Fin 2) (Fin 2) ℂ) l l =
        (A x : Matrix (Fin 2) (Fin 2) ℂ) l l * (A y : Matrix (Fin 2) (Fin 2) ℂ) l l :=
      fun x y l => by
        rw [hAmul, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single l
          (fun b _ hb => by rw [hdiag x (Ne.symm hb), zero_mul]) (by simp)]
    let χ : G →* ℂ :=
      { toFun := fun x =>
          (A x : Matrix (Fin 2) (Fin 2) ℂ) i i / (A x : Matrix (Fin 2) (Fin 2) ℂ) j j
        map_one' := by simp [hA1]
        map_mul' := fun x y => by rw [hentry, hentry, div_mul_div_comm] }
    let φ : G → ℂ := fun x => d x i j / (A x : Matrix (Fin 2) (Fin 2) ℂ) j j
    have hφ : ∀ x y, φ (x * y) = φ x + χ x * φ y := fun x y => by
      simp only [φ, χ, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hdmul, hentry, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single i (fun b _ hb => by rw [hdiag x (Ne.symm hb), zero_mul]) (by simp),
        Finset.sum_eq_single j (fun b _ hb => by rw [hdiag y hb, mul_zero]) (by simp)]
      field_simp [hne x j, hne y j]
      ring
    have := eq_zero_of_map_mul hμ hΔ χ (fun x => by simp [χ, hent]) φ hφ (by simp [φ, hdμ]) x
    exact (div_eq_zero_iff.1 this).resolve_right (hne x j)
  -- but its total on the generators is one
  have hone : Tendsto (fun n => ∑ s ∈ S, ‖e n s‖) U (𝓝 0) := by
    simpa [hd0] using tendsto_finsetSum S fun s _ => (hd s).norm
  refine one_ne_zero (α := ℝ) (tendsto_nhds_unique tendsto_const_nhds (hone.congr fun n => ?_))
  simp only [hnorm, ← Finset.sum_div]
  exact div_self (hw n).ne'

/-- Far out on the real line the curves `π + 2 arctan` come close to `0` modulo `2π`. -/
theorem exists_forall_norm_torusSU2_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ x : ℝ, M ≤ |x| →
      ‖(torusSU2 (Circle.exp (Real.pi + 2 * Real.arctan x)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
        ε := by
  have key : ∀ (l : Filter ℝ) (c : ℝ), Tendsto Real.arctan l (𝓝 c) →
      Circle.exp (Real.pi + 2 * c) = 1 →
      ∀ᶠ x in l, ‖(torusSU2 (Circle.exp (Real.pi + 2 * Real.arctan x)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < ε := by
    intro l c hl hc
    have h := (((continuous_coe_torusSU2.comp Circle.exp.continuous).tendsto _).comp
      ((hl.const_mul 2).const_add Real.pi))
    rw [Function.comp_apply, hc, map_one] at h
    exact (tendsto_iff_norm_sub_tendsto_zero.1 h).eventually (eventually_lt_nhds hε)
  obtain ⟨M₁, h₁⟩ := eventually_atTop.1 (key atTop (Real.pi / 2)
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
    (Circle.exp_eq_one.2 ⟨1, by push_cast; ring⟩))
  obtain ⟨M₂, h₂⟩ := eventually_atBot.1 (key atBot (-(Real.pi / 2))
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
    (Circle.exp_eq_one.2 ⟨0, by push_cast; ring⟩))
  refine ⟨max M₁ (-M₂), fun x hx => ?_⟩
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    exact h₁ x ((le_max_left _ _).trans hx)
  · rw [abs_of_nonpos h0] at hx
    exact h₂ x (by linarith [le_max_right M₁ (-M₂)])

/-- Where representations with non-commutative image are possible the parameter of the torus has
imaginary part bounded away from zero. -/
theorem exists_pos_forall_le_abs_im {G : Type*} [Group G] [Group.FG G] {μ : G}
    (hμ : Subgroup.normalClosure {μ} = ⊤) :
    ∃ s > 0, ∀ (σ : G →* specialUnitaryGroup (Fin 2) ℂ) (z : Circle), σ μ = torusSU2 z →
      (¬ ∀ a b, Commute (σ a) (σ b)) → s ≤ |(z : ℂ).im| := by
  let W : Set Circle := {w | ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ, σ μ = torusSU2 w →
    ∀ a b, Commute (σ a) (σ b)}
  have hpos : ∀ w ∈ (interior W)ᶜ, 0 < |(w : ℂ).im| := fun w hw => abs_pos.2 fun h => hw <| by
    refine mem_interior_iff_mem_nhds.2 (eventually_forall_commute (G := G) hμ ?_)
    rw [Circle.coe_inv_eq_conj]
    exact (Complex.conj_eq_iff_im.2 h).symm
  obtain ⟨s, hs, hle⟩ := isOpen_interior.isClosed_compl.isCompact.exists_forall_le'
    (a := (0 : ℝ)) (by fun_prop) hpos
  exact ⟨s, hs, fun σ z hσ hnc => hle z fun hmem => hnc (interior_subset hmem σ hσ)⟩

/-- **The slope `0`.**  If every smooth odd periodic curve of the pillowcase meets the
representations and the commutator subgroup has no eigencharacters, some representation with
non-commutative image sends `lam` to `1`. -/
theorem exists_noncommutative_map_eq_one {G : Type*} [Group G] [Group.FG G] {μ lam : G}
    (hμ : Subgroup.normalClosure {μ} = ⊤) (hlam : lam ∈ commutator G)
    (hΔ : HasNoUnitEigencharacter μ)
    (H : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Odd g → Function.Periodic g (2 * Real.pi) →
      ∃ (ρ : G →* specialUnitaryGroup (Fin 2) ℂ) (u : specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
        u * ρ μ * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ lam * u⁻¹ = torusSU2 (Circle.exp (Real.pi + g α))) :
    ∃ ρ : G →* specialUnitaryGroup (Fin 2) ℂ,
      (∃ a b, ρ a * ρ b ≠ ρ b * ρ a) ∧ ρ lam = 1 := by
  by_contra hcon
  obtain ⟨ε, hε, hgap⟩ := exists_pos_forall_le_norm_sub_one hμ hΔ (lam := lam)
    fun σ hσ a b => by_contra fun hab => hcon ⟨σ, ⟨a, b, hab⟩, hσ⟩
  obtain ⟨s, hs, himag⟩ := exists_pos_forall_le_abs_im (G := G) hμ
  obtain ⟨M, hM⟩ := exists_forall_norm_torusSU2_lt hε
  obtain ⟨ρ, u, α, hρμ, hρlam⟩ := H (fun t => 2 * Real.arctan (|M| / s * Real.sin t))
    (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul Real.contDiff_sin)))
    (fun t => by simp [Real.arctan_neg]) (fun t => by simp)
  set g := fun t => 2 * Real.arctan (|M| / s * Real.sin t) with hg
  let σ : G →* specialUnitaryGroup (Fin 2) ℂ := (MulAut.conj u).toMonoidHom.comp ρ
  have hσμ : σ μ = torusSU2 (Circle.exp α) := by simpa [σ] using hρμ
  have hσlam : σ lam = torusSU2 (Circle.exp (Real.pi + g α)) := by simpa [σ] using hρlam
  by_cases hcomm : ∀ a b, Commute (σ a) (σ b)
  · -- the curve does not meet the commutative representations
    have h1 : σ lam = 1 := by
      suffices hker : commutator G ≤ σ.ker from hker hlam
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact hcomm a b
    have hentry : ((Circle.exp (Real.pi + g α) : Circle) : ℂ) = 1 := by
      have h := congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ =>
        (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) (hσlam.symm.trans h1)
      simpa only [coe_torusSU2, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        OneMemClass.coe_one, Matrix.one_apply_eq] using h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Circle.ext hentry : Circle.exp (Real.pi + g α) = 1)
    have hg1 : -Real.pi < g α := by
      have := Real.neg_pi_div_two_lt_arctan (|M| / s * Real.sin α)
      simp only [hg]
      linarith
    have hg2 : g α < Real.pi := by
      have := Real.arctan_lt_pi_div_two (|M| / s * Real.sin α)
      simp only [hg]
      linarith
    have hn1 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have hn2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have : (0 : ℤ) < n := by exact_mod_cast hn1
    have : n < 1 := by exact_mod_cast hn2
    omega
  · refine (hgap σ _ hσμ hcomm).not_gt ?_
    rw [hσlam]
    refine hM _ ((le_abs_self M).trans ?_)
    have him := himag σ _ hσμ hcomm
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
    rw [abs_mul, abs_div, abs_abs, abs_of_pos hs, div_mul_eq_mul_div, le_div_iff₀ hs]
    exact mul_le_mul_of_nonneg_left him (abs_nonneg M)

/-- **All small slopes from the curves of the pillowcase.**  If every smooth odd periodic graph in
the pillowcase meets the representations of the knot group and the Alexander module of the knot
has no eigencharacter on the unit circle, then every surgery of slope at most `2` in absolute
value, slope `0` included, has a representation in `SU(2)` with non-commutative image. -/
theorem exists_su2_nonabelian_of_abs_le_two_of_forall_curve
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {p q : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : DehnSurgery.IsKnotFilling T p q M)
    (hq : 0 < q) (hr : |(p : ℚ) / q| ≤ 2) (hΔ : HasNoUnitEigencharacter (T.meridianClass 0))
    (H : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Odd g → Function.Periodic g (2 * Real.pi) →
      ∃ (ρ : FundamentalGroup K.complement (T.basePoint 0) →*
          Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
        u * ρ (T.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ (T.parallelClass 0) * u⁻¹ = torusSU2 (Circle.exp (Real.pi + g α)))
    (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  rcases ne_or_eq p 0 with hp | rfl
  · exact LowDimensionalTopology.exists_su2_nonabelian_of_forall_curve hM hp hq hr H x
  have := K.pathConnectedSpace_complement_knot
  have : Group.FG (FundamentalGroup K.complement (T.basePoint 0)) :=
    K.fg_fundamentalGroup_complement _
  have hlam : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)) := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    exact (T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1)
      (T.coe_torusLoop_zero_one 0)).1 hM.1
  obtain ⟨σ, hnc, h1⟩ := exists_noncommutative_map_eq_one
    (LowDimensionalTopology.normalClosure_meridianClass T) hlam hΔ H
  refine (LowDimensionalTopology.exists_nonabelian_hom_filling_iff hM (T.torusLoop 0 1 0)
    (T.torusLoop 0 0 1) (T.coe_torusLoop_one_zero 0) (T.coe_torusLoop_zero_one 0) _ x).2
    ⟨σ, ?_, hnc⟩
  show σ (T.meridianClass 0) ^ (0 : ℤ) * σ (T.parallelClass 0) ^ q = 1
  rw [h1, zpow_zero, one_zpow, one_mul]

end GaugeAnalysis
