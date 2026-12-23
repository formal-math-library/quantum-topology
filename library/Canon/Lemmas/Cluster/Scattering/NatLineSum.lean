/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.Walls
import Canon.Lemmas.Cluster.Scattering.ClusterFamily
import Canon.Lemmas.Cluster.Scattering.LineSum

/-!
# Positivity for cluster diagrams with multipliers

The rescaled family of a cluster diagram has rational coefficients, and on `M°` all exponents in
it of the binomials `1 + X ^ (i + 1)` are good. So the powers that occur in bends have natural
coefficients, and so do the sums over broken lines of exponents in `M°`.

## Main definitions

* `Cluster.multiplierLattice`: the exponents in `M°`, as a subgroup.

## Main statements

* `Cluster.IsConsistentFamily.exists_map_eq`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.exists_nat_coeff_rescale_pow`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.exists_nat_lineSum`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.exists_nat_finalCoeff`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.exists_nat_multiplierTheta`: at every end point the
  coefficients of theta functions are natural numbers.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open Positivity (binomialPower coeff_binomialPower_mul eulerExponent)

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*}

/-- The exponents in `M°` of fixed data with multipliers, as a subgroup. -/
def multiplierLattice (d : ι → ℕ+) : AddSubgroup (ι → ℤ) where
  carrier := {m | IsMultiplierExponent d m}
  zero_mem' i := by simp
  add_mem' {a b} ha hb i := by
    rw [Pi.add_apply, mul_add]
    exact dvd_add (ha i) (hb i)
  neg_mem' {a} ha i := by
    rw [Pi.neg_apply, mul_neg, dvd_neg]
    exact ha i

/-- The exponent `c / D` is good on `M°`. -/
theorem isGoodExponent_rescaleExponent (d : ι → ℕ+) (n : ex →₀ ℕ) :
    IsGoodExponent (multiplierLattice d) n (rescaleExponent d n) := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun m hm =>
    ⟨dualNormalPairing d n m, ?_⟩⟩
  rw [rescaleExponent, div_mul_eq_mul_div,
    div_eq_iff (Nat.cast_ne_zero.2 (multiplierLcm_ne_zero d))]
  exact_mod_cast (lcm_mul_dualNormalPairing d n hm).symm.trans (mul_comm _ _)

variable [Field k] [CharZero k] [DecidableEq ι]

/-- A consistent family at the parameter one with rational coefficients at generic points comes
from a consistent family over `ℚ`. -/
theorem IsConsistentFamily.exists_map_eq {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}
    (hF : IsConsistentFamily B (1 : kˣ) F)
    (h : ∀ (n : ex →₀ ℕ) (y : ι → ℝ), Finset.univ.gcd n = 1 → IsGenericOn (wallNormal n) y →
      ∀ j, PowerSeries.coeff j (F n y) ∈ (algebraMap ℚ k).range) :
    ∃ G : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries ℚ, IsConsistentFamily B (1 : ℚˣ) G ∧
      ∀ (n : ex →₀ ℕ) (y : ι → ℝ), Finset.univ.gcd n = 1 → IsGenericOn (wallNormal n) y →
        PowerSeries.map (algebraMap ℚ k) (G n y) = F n y := by
  classical
  set φ := algebraMap ℚ k
  have hφ : Function.Injective φ := φ.injective
  set G : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries ℚ := fun n y =>
    PowerSeries.mk fun j => Function.invFun φ (PowerSeries.coeff j (F n y))
  have hG : ∀ (n : ex →₀ ℕ) (y : ι → ℝ), Finset.univ.gcd n = 1 → IsGenericOn (wallNormal n) y →
      PowerSeries.map φ (G n y) = F n y := fun n y hn hy => by
    ext j
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact Function.invFun_eq (h n y hn hy j)
  have hG1 : ∀ n y, PowerSeries.constantCoeff (G n y) = 1 := fun n y => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hF.1]
    exact hφ ((Function.invFun_eq (f := φ) ⟨1, map_one φ⟩).trans (map_one φ).symm)
  refine ⟨G, ⟨hG1, fun γ γ' hγ hγ' h0 h1 ν ts ts' N N' hts hts' m => hφ ?_⟩, hG⟩
  have key : ∀ (γ : ℝ → ι → ℝ) (ts : List ℝ) (N : ℝ → ex →₀ ℕ), IsGenericPath γ →
      IsCrossingTimes γ ν.degree ts N →
      φ (MvPowerSeries.coeff ν (eventProduct B 1 (ts.map (crossingEvent G γ N)) m)) =
        MvPowerSeries.coeff ν (eventProduct B 1 (ts.map (crossingEvent F γ N)) m) := by
    intro γ ts N hγ hts
    rw [map_coeff_eventProduct φ (1 : ℚˣ) (fun e he => ?_), map_one (Units.map φ.toMonoidHom),
      List.map_map]
    · refine congrArg (fun l => MvPowerSeries.coeff ν (eventProduct B (1 : kˣ) l m))
        (List.map_congr_left fun t ht => ?_)
      obtain ⟨⟨ht0, ht1⟩, hprim, -, hzero⟩ := hts.2.1 t ht
      simp only [Function.comp_apply, crossingEvent, Prod.mk.injEq, true_and, and_true]
      exact hG _ _ hprim ((hγ.2.2.2.2 t ⟨ht0.le, ht1.le⟩ _
        (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hprim)) hzero).1)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      exact ⟨ne_zero_of_gcd_eq_one (hts.2.1 t ht).2.1, hG1 _ _⟩
  rw [key γ ts N hγ hts, key γ' ts' N' hγ' hts', hF.2 γ γ' hγ hγ' h0 h1 ν ts ts' N N' hts hts' m]

omit [DecidableEq ι] in
/-- The far series is that of a power of a binomial with good exponent. -/
theorem exists_coeff_farSeries_eq (d : ι → ℕ+) (n : ex →₀ ℕ) :
    ∃ r : ℚ, IsGoodExponent (multiplierLattice d) n r ∧ ∀ j,
      PowerSeries.coeff j (farSeries k d n) =
        algebraMap ℚ k (PowerSeries.coeff j (binomialPower 0 r)) := by
  classical
  by_cases hunit : ∃ i : ex, n = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := hunit
    refine ⟨_, isGoodExponent_rescaleExponent d _, fun j => ?_⟩
    have h := coeff_binomialPower_mul 0 (rescaleExponent d (Finsupp.single i 1 : ex →₀ ℕ)) j
    rw [zero_add, mul_one] at h
    rw [farSeries_single, ratPower, add_sub_cancel_left, ← PowerSeries.coe_substAlgHom
      (PowerSeries.HasSubst.X' (R := k)), h]
    rw [PowerSeries.coe_substAlgHom, PowerSeries.X_subst, PowerSeries.binomialSeries_coeff,
      Algebra.smul_def, mul_one]
  · push Not at hunit
    refine ⟨0, isGoodExponent_zero _ _, fun j => ?_⟩
    rw [farSeries_of_ne d hunit, Positivity.binomialPower_zero, PowerSeries.coeff_one,
      PowerSeries.coeff_one, apply_ite (algebraMap ℚ k), map_one, map_zero]

namespace ScatteringDiagram

variable {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+}

/-- The powers of the rescaled wall functions by the heights of exponents in `M°` have natural
coefficients at generic points. -/
theorem IsClusterDiagram.exists_nat_coeff_rescale_pow (h : 𝔇.IsClusterDiagram d)
    (hB : ∀ i j : ex, B i j = -B j i) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal n) y) {m : ι → ℤ} (hm : IsMultiplierExponent d m) {N j : ℕ}
    (hj : j * n.degree ≤ N) :
    ∃ a : ℕ, PowerSeries.coeff j
      ((𝔇.rescale d).wallProductAt N y ^ (wallHeight n m).natAbs) = a := by
  classical
  set F := (𝔇.rescale d).wallFunctionAt with hFdef
  have hF := h.isConsistentFamily_rescale hB
  have hdir : ∀ n : ex →₀ ℕ,
      intPairing (wallNormal n) (fun i => (wallExponent B n i : ℝ)) = 0 := fun n => by
    rw [intPairing_intCast, dotProduct_comm, wallExponent_dotProduct_wallNormal hB, Int.cast_zero]
  have hrat : ∀ (n : ex →₀ ℕ) (y : ι → ℝ), Finset.univ.gcd n = 1 →
      IsGenericOn (wallNormal n) y → ∀ j, PowerSeries.coeff j (F n y) ∈ (algebraMap ℚ k).range := by
    intro n y hn hy j
    refine IsConsistentFamily.coeff_mem_range (algebraMap ℚ k) (algebraMap ℚ k).injective 1
      (F' := F) (by rw [map_one]; exact hF) (fun n => fun i => (wallExponent B n i : ℝ)) hdir
      (fun n y hn _ j _ => ?_) hn hy j
    obtain ⟨T₀, hT₀⟩ := h.exists_coeff_rescale_eq_farSeries hB hn y j
    obtain ⟨r, -, hr⟩ := exists_coeff_farSeries_eq (k := k) d n
    exact ⟨T₀, fun T hT hgen => ⟨_, ((hT₀ T hT hgen).trans (hr j)).symm⟩⟩
  obtain ⟨G, hG, hGF⟩ := hF.exists_map_eq hrat
  have hgood : ∀ i, IsGoodExponent (multiplierLattice d) n (eulerExponent (G n y) i) := by
    refine hG.isGoodExponent_eulerExponent hB (fun v => ?_) (fun n y hn _ i => ?_) hn hy
    · show IsMultiplierExponent d _
      simpa using h.1.add_wallExponent (m := 0) (multiplierLattice d).zero_mem v
    obtain ⟨r, hr, hrc⟩ := exists_coeff_farSeries_eq (k := k) d n
    choose T₀ hT₀ using fun l => h.exists_coeff_rescale_eq_farSeries hB hn y l
    refine ⟨(Finset.range (i + 2)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ T₀,
      fun T hT hgen => isGoodExponent_of_coeff_eq hr fun l hl => (algebraMap ℚ k).injective ?_⟩
    rw [← PowerSeries.coeff_map, hGF n _ hn hgen, ← hrc]
    exact hT₀ l T (le_trans (Finset.le_sup' T₀ (Finset.mem_range.2 (by omega))) hT) hgen
  obtain ⟨a, ha⟩ := exists_nat_coeff_pow (hG.1 n y) (j := j) (fun i _ => hgood i) (m := m) hm
  refine ⟨a, ?_⟩
  have hcut : PowerSeries.coeff j ((𝔇.rescale d).wallProductAt N y ^ (wallHeight n m).natAbs) =
      PowerSeries.coeff j (F n y ^ (wallHeight n m).natAbs) := by
    have hdvd : PowerSeries.X ^ (j + 1) ∣ (𝔇.rescale d).wallProductAt N y - F n y :=
      PowerSeries.X_pow_dvd_iff.2 fun i hi => by
        rw [map_sub, hFdef, (𝔇.rescale d).coeff_wallFunctionAt hn hy
          ((Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 hi)).trans hj), sub_self]
    have h0 := PowerSeries.X_pow_dvd_iff.1
      (hdvd.trans (sub_dvd_pow_sub_pow _ _ (wallHeight n m).natAbs)) j (Nat.lt_succ_self j)
    rwa [map_sub, sub_eq_zero] at h0
  rw [hcut, show F n y = _ from (hGF n y hn hy).symm, ← map_pow, PowerSeries.coeff_map, ha,
    map_natCast]

/-- The sums over broken lines of an exponent in `M°` of a cluster diagram are natural numbers. -/
theorem IsClusterDiagram.exists_nat_lineSum (h : 𝔇.IsClusterDiagram d)
    (hB : ∀ i j : ex, B i j = -B j i) {m₀ : ι → ℤ} (hm : IsMultiplierExponent d m₀) :
    ∀ (ν : ex →₀ ℕ) (y : ι → ℝ), IsArrivalPoint y (m₀ + wallExponent B ν) →
      ∃ a : ℕ, (𝔇.rescale d).lineSum 1 m₀ y ν = a := by
  classical
  intro ν
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
    subst hN
    intro y hy
    suffices hmem : (𝔇.rescale d).lineSum 1 m₀ y ν ∈
        AddMonoidHom.mrange (Nat.castAddMonoidHom k) by
      obtain ⟨a, ha⟩ := hmem
      exact ⟨a, ha.symm⟩
    rw [lineSum]
    refine add_mem ?_ (AddSubmonoid.sum_mem _ fun p _ => ?_)
    · split_ifs
      · exact ⟨1, Nat.cast_one⟩
      · exact zero_mem _
    obtain ⟨⟨n, j⟩, hp⟩ := p
    dsimp only
    split_ifs with hc
    swap; · exact zero_mem _
    obtain ⟨hh, -⟩ := hc
    obtain ⟨hj, hn, hle⟩ := mem_bendDegrees.1 hp
    set r := m₀ + wallExponent B ν with hr
    set x := bendPoint y r n with hx
    have hx0 : intPairing (wallNormal n) x = 0 := by
      rw [hx, bendPoint, intPairing_add_right, intPairing_smul_right, intPairing_intCast,
        dotProduct_comm]
      change intPairing (wallNormal n) y + _ * ((wallHeight n r : ℤ) : ℝ) = 0
      rw [div_mul_cancel₀ _ (Int.cast_ne_zero.2 hh)]
      ring
    obtain ⟨a, ha, hna⟩ := hy
    have hgen : IsGenericOn (wallNormal n) x :=
      ha.add_smul hna (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hx0
    have hheight : wallHeight n (m₀ + wallExponent B (ν - j • n)) = wallHeight n r := by
      rw [hr]
      conv_rhs => rw [← tsub_add_cancel_of_le hle, wallExponent_add, ← add_assoc,
        wallHeight_add_nsmul hB]
    have hy' : IsArrivalPoint x (m₀ + wallExponent B (ν - j • n)) := by
      refine IsArrivalPoint.add_smul (e := r) ⟨a, ha, hna⟩ hx0 ?_
      rw [dotProduct_comm]
      exact (hheight ▸ hh : wallHeight n (m₀ + wallExponent B (ν - j • n)) ≠ 0)
    obtain ⟨b, hb⟩ := ih _ (degree_sub_lt_of_mem_bendDegrees hp) _ rfl x hy'
    obtain ⟨c, hc'⟩ := h.exists_nat_coeff_rescale_pow hB hn hgen
      (h.1.add_wallExponent hm (ν - j • n)) (le_refl (j * n.degree))
    rw [hb, bendCoeff_eq_wallProductAt, one_zpow, Units.val_one, one_mul, wallFactor_one_eq_pow,
      hc']
    exact ⟨b * c, Nat.cast_mul b c⟩

/-- Off the singular locus the bends of exponents in `M°` multiply by natural numbers. -/
theorem IsClusterDiagram.exists_nat_bendCoeff_rescale (h : 𝔇.IsClusterDiagram d)
    (hB : ∀ i j : ex, B i j = -B j i) {x : ι → ℝ} (hx : x ∉ 𝔇.singularLocus) {n : ex →₀ ℕ}
    (hn : ∀ W ∈ (𝔇.rescale d).walls, x ∈ W.support → W.normal = n) {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) {j : ℕ} (hj : 0 < j) :
    ∃ a : ℕ, (𝔇.rescale d).bendCoeff 1 x n m j = a := by
  classical
  set 𝔇' := 𝔇.rescale d
  set N := j * n.degree
  rw [bendCoeff_eq_wallProductAt, one_zpow, Units.val_one, one_mul, wallFactor_one_eq_pow]
  rcases (𝔇'.wallsAt N x).eq_empty_or_nonempty with hempty | ⟨W₀, hW₀⟩
  · refine ⟨0, ?_⟩
    rw [wallProductAt, hempty, Finset.prod_empty, one_pow, PowerSeries.coeff_one, if_neg hj.ne',
      Nat.cast_zero]
  obtain ⟨hW₀w, hW₀x, -⟩ := mem_wallsAt.1 hW₀
  obtain rfl := hn W₀ hW₀w hW₀x
  have hfr : ∀ W ∈ 𝔇'.walls, x ∉ intrinsicFrontier ℝ W.support := by
    have hx' : x ∉ 𝔇'.singularLocus := (𝔇.singularLocus_rescale d).symm ▸ hx
    simp only [singularLocus, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hx'
    exact hx'.1
  have hnhds : ∀ W : Wall B k, ∃ U ∈ nhds x, W ∈ 𝔇'.walls → ∀ z ∈ U,
      if x ∈ W.support then intPairing (wallNormal W.normal) z = 0 → z ∈ W.support
      else z ∉ W.support := by
    intro W
    by_cases hW : W ∈ 𝔇'.walls
    · by_cases hxW : x ∈ W.support
      · obtain ⟨U, hU, hUs⟩ := W.exists_nhds_of_notMem_intrinsicFrontier hxW (hfr W hW)
        exact ⟨U, hU, fun _ z hz => by rw [if_pos hxW]; exact hUs z hz⟩
      · exact ⟨W.supportᶜ, W.isClosed_support'.isOpen_compl.mem_nhds hxW,
          fun _ z hz => by rw [if_neg hxW]; exact hz⟩
    · exact ⟨Set.univ, Filter.univ_mem, fun h => absurd h hW⟩
  choose U hU hUs using hnhds
  obtain ⟨y, hy, hgen⟩ := exists_isGenericOn_nhds (wallNormal W₀.normal)
    (W₀.intPairing_eq_zero hW₀x) ((Filter.biInter_finset_mem
      (𝔇'.finite_nontrivialAt N).toFinset).2 fun W _ => hU W)
  have hsame : 𝔇'.wallsAt N x = 𝔇'.wallsAt N y := by
    ext W
    simp only [mem_wallsAt]
    refine and_congr_right fun hW => and_congr_left fun hWN => ?_
    have key := hUs W hW y (Set.mem_iInter₂.1 hy W ((Set.Finite.mem_toFinset _).2 ⟨hW, hWN⟩))
    by_cases hxW : x ∈ W.support
    · rw [if_pos hxW] at key
      exact iff_of_true hxW (key (by rw [hn W hW hxW]; exact hgen.1))
    · rw [if_neg hxW] at key
      exact iff_of_false hxW key
  rw [wallProductAt, hsame]
  exact h.exists_nat_coeff_rescale_pow hB W₀.normal_primitive hgen hm le_rfl

/-- Along a chain of bends off the singular locus from a natural multiple of `z ^ m` the
coefficients are natural and the exponents differ from `m₀` by exponents of degrees. -/
theorem IsClusterDiagram.exists_nat_getLast (h : 𝔇.IsClusterDiagram d)
    (hB : ∀ i j : ex, B i j = -B j i) {m₀ : ι → ℤ} (hm₀ : IsMultiplierExponent d m₀)
    (X : ℝ → ι → ℝ) : ∀ (l : List (ℝ × k × (ι → ℤ))) (a : ℝ × k × (ι → ℤ)),
      (∀ b ∈ l, X b.1 ∉ 𝔇.singularLocus) → (∃ c : ℕ, a.2.1 = c) →
      (∃ ν : ex →₀ ℕ, a.2.2 = m₀ + wallExponent B ν) →
      List.IsChain (fun a b : ℝ × k × (ι → ℤ) => b.2.2 ≠ a.2.2 ∧
          𝔇.IsMultiplierBend d (X b.1) a.2.1 a.2.2 b.2.1 b.2.2) (a :: l) →
        (∃ c : ℕ, ((a :: l).getLast (List.cons_ne_nil a l)).2.1 = c) ∧
          ∃ ν : ex →₀ ℕ,
            ((a :: l).getLast (List.cons_ne_nil a l)).2.2 = m₀ + wallExponent B ν := by
  intro l
  induction l with
  | nil => intro a _ hc hν _; exact ⟨hc, hν⟩
  | cons b l ih =>
    intro a hX hc hν hchain
    obtain ⟨⟨c, hc⟩, ν, hν⟩ := hc, hν
    obtain ⟨⟨-, hbend⟩, hrest⟩ := List.isChain_cons_cons.1 hchain
    rw [isMultiplierBend_iff (hν ▸ h.1.add_wallExponent hm₀ ν)] at hbend
    obtain ⟨n, hn, j, hj, he, hcb, -⟩ := hbend
    obtain ⟨e, he'⟩ := h.exists_nat_bendCoeff_rescale hB (hX b List.mem_cons_self) hn
      (hν ▸ h.1.add_wallExponent hm₀ ν) hj
    rw [List.getLast_cons (List.cons_ne_nil b l)]
    refine ih b (fun x hx => hX x (List.mem_cons_of_mem b hx)) ⟨c * e, ?_⟩ ⟨ν + j • n, ?_⟩ hrest
    · rw [hcb, hc, he', Nat.cast_mul]
    · rw [he, hν, add_assoc, ← wallExponent_nsmul, ← wallExponent_add]

/-- The final monomial of a broken line of a cluster diagram has a natural coefficient and an
exponent `m₀ + p*(ν)`. -/
theorem IsClusterDiagram.exists_nat_finalCoeff (h : 𝔇.IsClusterDiagram d)
    (hB : ∀ i j : ex, B i j = -B j i) {Q : ι → ℝ} {m₀ : ι → ℤ}
    (hm₀ : IsMultiplierExponent d m₀) (γ : MultiplierBrokenLine 𝔇 d m₀ Q) :
    (∃ c : ℕ, γ.finalCoeff = c) ∧
      ∃ ν : ex →₀ ℕ, γ.finalExponent = m₀ + wallExponent B ν := by
  have hlast := h.exists_nat_getLast hB hm₀
    (brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q) γ.bends (0, 1, m₀)
    (fun b hb => γ.avoids_singularLocus b.1 (γ.times_neg b hb).le) ⟨1, Nat.cast_one.symm⟩
    ⟨0, by rw [wallExponent_zero, add_zero]⟩ γ.bend_rule
  rw [MultiplierBrokenLine.finalCoeff, MultiplierBrokenLine.finalExponent]
  rcases List.eq_nil_or_concat' γ.bends with hnil | ⟨l, b, hl⟩
  · simp only [hnil, List.getLast?_nil, Option.map_none, Option.getD_none]
    exact ⟨⟨1, Nat.cast_one.symm⟩, 0, by rw [wallExponent_zero, add_zero]⟩
  · have hne : γ.bends ≠ [] := by simp [hl]
    rw [List.getLast_cons hne] at hlast
    simp only [hl, List.getLast_append_singleton] at hlast
    simpa [hl] using hlast

/-- At every end point the coefficients of the theta functions of a cluster diagram are natural
numbers, and they are supported on the exponents `m₀ + p*(ν)`. -/
theorem IsClusterDiagram.exists_nat_multiplierTheta (h : 𝔇.IsClusterDiagram d)
    (hB : ∀ i j : ex, B i j = -B j i) (Q : ι → ℝ) {m₀ : ι → ℤ}
    (hm₀ : IsMultiplierExponent d m₀) (a : ι → ℤ) :
    (∃ c : ℕ, 𝔇.multiplierTheta d Q m₀ a = c) ∧
      (𝔇.multiplierTheta d Q m₀ a ≠ 0 → ∃ ν : ex →₀ ℕ, a = m₀ + wallExponent B ν) := by
  rw [multiplierTheta]
  by_cases h0 : m₀ = 0
  · rw [if_pos h0]
    refine ⟨?_, fun hne => ⟨0, ?_⟩⟩
    · split_ifs
      · exact ⟨1, Nat.cast_one.symm⟩
      · exact ⟨0, Nat.cast_zero.symm⟩
    · have ha : a = 0 := by_contra fun ha => hne (if_neg ha)
      rw [ha, h0, wallExponent_zero, add_zero]
  rw [if_neg h0]
  have key := fun γ : MultiplierBrokenLine 𝔇 d m₀ Q => h.exists_nat_finalCoeff hB hm₀ γ
  refine ⟨finsum_induction (fun x : k => ∃ c : ℕ, x = c) ⟨0, Nat.cast_zero.symm⟩
    (fun x y ⟨c, hc⟩ ⟨e, he⟩ => ⟨c + e, by rw [hc, he, Nat.cast_add]⟩) fun γ => ?_, fun hne => ?_⟩
  · split_ifs
    · exact (key γ).1
    · exact ⟨0, Nat.cast_zero.symm⟩
  · obtain ⟨γ, hγ⟩ := not_forall.1 fun hz => hne (finsum_eq_zero_of_forall_eq_zero hz)
    have ha : γ.finalExponent = a := by_contra fun hne' => hγ (if_neg hne')
    exact ha ▸ (key γ).2

end ScatteringDiagram

end Cluster
