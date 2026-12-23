/-
A map to the circle that is `1` on a cut system has a cut potential.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.SURG.CollarStep
import Canon.Lemmas.FloerAnalysis.SURG.LabelClassParity
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Cut potentials

Let the cores of disjoint bands have connected complement and dual classes of maps to the circle,
and let the group of classes have rank at most twice their number.  The maps of the collars are
independent, and as many as the rank of the classes with degree zero on the cores.  So a power of
a map `f` that is `1` on the cores is, up to a logarithm, a product of collar maps, and `f` has an
argument off the cores with integral sides: a cut potential, which every curve transverse to the
cores crosses.

## Main results

* `FloerAnalysis.Surgery.eq_zero_of_isNull_prod_collarMap`: the collar maps are independent.
* `FloerAnalysis.Surgery.exists_isCutPotential`: the potential with its two sides.
* `FloerAnalysis.Surgery.crossesCut_of_transverse`: transverse curves cross it.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Bruschlinsky HeegaardFloer Module

noncomputable section

namespace FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {G : Fin g → ℝ × ℝ → S} {a : Fin g → C(Circle, S)}

/-- The potential `Φ` goes to `R i` turns on the negative and to `R i + m i` turns on the positive
side of the core of the band `G i`. -/
def HasBandSides (G : Fin g → ℝ × ℝ → S) (Φ : S → ℝ) (R m : Fin g → ℤ) : Prop :=
  ∀ i s, Tendsto (Φ ∘ G i) (𝓝[{p | p.2 < 0}] (s, 0)) (𝓝 (R i * (2 * π))) ∧
    Tendsto (Φ ∘ G i) (𝓝[{p | 0 < p.2}] (s, 0)) (𝓝 ((R i + m i : ℤ) * (2 * π)))

/-- Near a point of the core the band avoids all cores but at the height zero. -/
theorem band_notMem_cores (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    (hcore : ∀ i s, G i (s, 0) = a i (Circle.exp s)) {i : Fin g} {p : ℝ × ℝ} (hp : |p.2| < 1)
    (h0 : p.2 ≠ 0) : G i p ∉ ⋃ j, range (a j) := by
  rintro hmem
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 hmem
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [← hcore] at hu
  obtain rfl := hd j i (s, 0) p (by simp) hp hu
  exact h0 ((hG j).injective (s, 0) p (by simp) hp hu).1.symm

/-- A sum of steps in band coordinates. -/
theorem sum_collarStep_apply (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) (n : Fin g → ℤ)
    {i : Fin g} {p : ℝ × ℝ} (hp : |p.2| < 1) :
    ∑ j, (n j : ℝ) * collarStep (G j) (G i p) =
      n i * if 0 < p.2 then max 0 (1 - 2 * p.2) else 0 := by
  rw [Finset.sum_eq_single i, collarStep_apply (hG i) hp]
  · intro j _ hji
    rw [collarStep_eq_zero fun q h1 h2 hq =>
      hji (hd j i q p (abs_lt.2 ⟨by linarith, by linarith⟩) hp hq), mul_zero]
  · simp

variable [T2Space S]

/-- A sum of steps is continuous off the cores. -/
theorem continuousOn_sum_collarStep (hG : ∀ i, IsBand (G i))
    (hcore : ∀ i s, G i (s, 0) = a i (Circle.exp s)) (n : Fin g → ℤ) :
    ContinuousOn (fun x => ∑ j, (n j : ℝ) * collarStep (G j) x) (⋃ i, range (a i))ᶜ :=
  continuousOn_finsetSum _ fun j _ => continuousOn_const.mul fun x hx =>
    (continuousAt_collarStep (hG j) fun s hs =>
      hx (mem_iUnion.2 ⟨j, Circle.exp s, by rw [← hcore, hs]⟩)).continuousWithinAt

/-- The product of powers of collar maps is the exponential of the sum of steps. -/
theorem prod_collarMap_apply (hG : ∀ i, IsBand (G i)) (n : Fin g → ℤ) (x : S) :
    (∏ j, collarMap (hG j) ^ n j) x =
      Circle.exp (2 * π * ∑ j, (n j : ℝ) * collarStep (G j) x) := by
  induction (Finset.univ : Finset (Fin g)) using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ContinuousMap.mul_apply, ih,
      mul_add (2 * π), Circle.exp_add, ContinuousMap.zpow_apply]
    congr 1
    rw [collarMap, ContinuousMap.coe_mk, ← Circle.exp_zsmul, zsmul_eq_mul]
    ring_nf

omit [ChartedSpace ℂ S] [T2Space S] in
/-- Off the cores a logarithm and a sum of steps with the same exponential differ by a constant
on a connected complement, and the sides of every band determine it. -/
theorem exists_const_of_exp_eq (hconn : IsPreconnected (⋃ i, range (a i))ᶜ) {A B : S → ℝ}
    (hA : ContinuousOn A (⋃ i, range (a i))ᶜ) (hB : ContinuousOn B (⋃ i, range (a i))ᶜ)
    (h : ∀ x ∈ (⋃ i, range (a i))ᶜ, Circle.exp (A x) = Circle.exp (B x)) :
    ∃ K, ∀ x ∈ (⋃ i, range (a i))ᶜ, A x - B x = K := by
  rcases (⋃ i, range (a i))ᶜ.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp [he]⟩
  refine ⟨A x₀ - B x₀, fun x hx => ?_⟩
  have he : (⋃ i, range (a i))ᶜ.EqOn (Circle.exp ∘ fun z => A z - B z)
      (Circle.exp ∘ fun _ => A x₀ - B x₀) := fun z hz => by
    simp only [Function.comp_apply, Circle.exp_sub, h z hz, h x₀ hx₀, div_self']
  exact Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (g₂ := fun _ => A x₀ - B x₀) hconn (hA.sub hB)
    continuousOn_const he hx₀ rfl hx

/-- **The collar maps are independent.** -/
theorem eq_zero_of_isNull_prod_collarMap (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    (hcore : ∀ i s, G i (s, 0) = a i (Circle.exp s))
    (hconn : IsPreconnected (⋃ i, range (a i))ᶜ) {n : Fin g → ℤ}
    (h : IsNull (∏ j, collarMap (hG j) ^ n j)) : n = 0 := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨K, hK⟩ := exists_const_of_exp_eq hconn L.continuous.continuousOn
    (continuousOn_const.mul (continuousOn_sum_collarStep hG hcore n))
    fun x _ => (hL x).symm.trans (prod_collarMap_apply hG n x)
  funext i
  have hside : ∀ {p : ℝ × ℝ}, |p.2| < 1 → p.2 ≠ 0 →
      L (G i p) = K + 2 * π * (n i * if 0 < p.2 then max 0 (1 - 2 * p.2) else 0) := fun hp h0 => by
    have h := hK _ (band_notMem_cores hG hd hcore (i := i) hp h0)
    simp only [Pi.mul_apply] at h
    rw [← sum_collarStep_apply hG hd n hp]
    linarith
  have hc : Continuous fun t => L (G i (0, t)) :=
    L.continuous.comp ((hG i).contMDiff.continuous.comp (by fun_prop))
  have h1 : Tendsto (fun t => L (G i (0, t))) (𝓝[>] 0) (𝓝 (K + 2 * π * n i)) := by
    have hf : Tendsto (fun t : ℝ => K + 2 * π * (n i * (1 - 2 * t))) (𝓝[>] 0)
        (𝓝 (K + 2 * π * n i)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa using ((by fun_prop : Continuous fun t : ℝ =>
        K + 2 * π * (n i * (1 - 2 * t))).tendsto 0)
    refine hf.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    rw [hside (p := (0, t)) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht.1.ne',
      if_pos ht.1, max_eq_right (by linarith [ht.2])]
  have h2 : Tendsto (fun t => L (G i (0, t))) (𝓝[<] 0) (𝓝 K) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
    rw [hside (p := (0, t)) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht.2.ne,
      if_neg (not_lt.2 ht.2.le)]
    simp
  have e1 := tendsto_nhds_unique h1 ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have e2 := tendsto_nhds_unique h2 ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have : (2 * π) * (n i : ℝ) = 0 := by linarith
  simpa using (mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne'

/-- A power of a map that is `1` on the cores is a product of collar maps up to a logarithm. -/
theorem exists_pow_div_prod_collarMap_isNull (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    (hcore : ∀ i s, G i (s, 0) = a i (Circle.exp s))
    (hconn : IsPreconnected (⋃ i, range (a i))ᶜ) {v : Fin g → H1 S}
    (hv : ∀ i i', degree (a i) (v i') = if i = i' then 1 else 0) [Module.Finite ℤ (H1 S)]
    (hrk : finrank ℤ (H1 S) ≤ 2 * g) {f : C(S, Circle)} (hf : ∀ i z, f (a i z) = 1) :
    ∃ (m : ℤ) (n : Fin g → ℤ), m ≠ 0 ∧ IsNull (f ^ m / ∏ j, collarMap (hG j) ^ n j) := by
  let D : H1 S →ₗ[ℤ] Fin g → ℤ := LinearMap.pi fun i => degree (a i)
  have hone : ∀ {u : C(S, Circle)}, (∀ i z, u (a i z) = 1) → D (cls u) = 0 := fun {u} hu =>
    funext fun i => (degree_cls _ _).trans (isNull_iff_degree_eq_zero.1
      (by rw [show u.comp (a i) = 1 from ContinuousMap.ext fun z => hu i z]; exact isNull_one))
  let C : (Fin g → ℤ) →ₗ[ℤ] H1 S := Fintype.linearCombination ℤ fun j => cls (collarMap (hG j))
  have hC : ∀ n, C n = cls (∏ j, collarMap (hG j) ^ n j) := fun n => by
    rw [Fintype.linearCombination_apply]
    induction (Finset.univ : Finset (Fin g)) using Finset.induction with
    | empty => simp [cls_one]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, cls_mul, cls_zsmul, ih]
  have hCD : ∀ n, D (C n) = 0 := fun n => by
    rw [hC]
    refine hone fun i z => ?_
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [prod_collarMap_apply, ← hcore, sum_collarStep_apply hG hd n (by simp), if_neg (by simp)]
    simp
  have hsurj : Surjective D := fun x => ⟨∑ j, x j • v j, funext fun i => by
    simp [D, map_sum, hv]⟩
  have hCinj : Injective C := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro n hn
    rw [hC, cls_eq_zero_iff] at hn
    exact eq_zero_of_isNull_prod_collarMap hG hd hcore hconn hn
  have hker : finrank ℤ (LinearMap.ker D) ≤ g := by
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker D)
    rw [(D.quotKerEquivOfSurjective hsurj).finrank_eq, finrank_fin_fun] at h
    omega
  let C' : (Fin g → ℤ) →ₗ[ℤ] LinearMap.ker D := C.codRestrict _ fun n => LinearMap.mem_ker.2 (hCD n)
  have hq : finrank ℤ (LinearMap.ker D ⧸ LinearMap.range C') = 0 := by
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.range C')
    rw [LinearMap.finrank_range_of_inj (fun x y hxy => hCinj (congrArg Subtype.val hxy)),
      finrank_fin_fun] at h
    omega
  obtain ⟨m, hm, hmem⟩ := finrank_eq_zero_iff.1 hq
    (Submodule.Quotient.mk ⟨cls f, LinearMap.mem_ker.2 (hone hf)⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hmem
  obtain ⟨n, hn⟩ := hmem
  refine ⟨m, n, hm, cls_eq_cls_iff.1 ?_⟩
  rw [cls_zsmul, ← hC]
  exact (congrArg Subtype.val hn).symm

/-- **A map that is `1` on a cut system has a cut potential with integral sides.** -/
theorem exists_isCutPotential (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    (hcore : ∀ i s, G i (s, 0) = a i (Circle.exp s))
    (hconn : IsPreconnected (⋃ i, range (a i))ᶜ) {v : Fin g → H1 S}
    (hv : ∀ i i', degree (a i) (v i') = if i = i' then 1 else 0) [Module.Finite ℤ (H1 S)]
    (hrk : finrank ℤ (H1 S) ≤ 2 * g) {f : C(S, Circle)} (hf : ∀ i z, f (a i z) = 1) :
    ∃ (Φ : S → ℝ) (R m : Fin g → ℤ),
      IsCutPotential f (fun i => ⇑(a i)) Φ ∧ HasBandSides G Φ R m := by
  obtain ⟨k, n, hk, L, hL⟩ :=
    exists_pow_div_prod_collarMap_isNull hG hd hcore hconn hv hrk hf
  set U : Set S := (⋃ i, range (a i))ᶜ with hU
  let Ψ : S → ℝ := fun x => (L x + 2 * π * ∑ j, (n j : ℝ) * collarStep (G j) x) / k
  have hΨc : ContinuousOn Ψ U := (L.continuous.continuousOn.add
    (continuousOn_const.mul (continuousOn_sum_collarStep hG hcore n))).div_const _
  have hpow : ∀ x, (f x / Circle.exp (Ψ x)) ^ k = 1 := fun x => by
    have h := hL x
    simp only [ContinuousMap.div_apply, ContinuousMap.zpow_apply, prod_collarMap_apply,
      div_eq_iff_eq_mul] at h
    rw [← Circle.exp_add] at h
    rw [div_zpow, h, ← Circle.exp_zsmul, zsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hk), div_self']
  -- the root of unity is constant
  obtain ⟨Z, hZ⟩ : ∃ Z, ∀ x ∈ U, f x = Circle.exp (Ψ x + Z) := by
    rcases U.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · exact ⟨0, by simp [he]⟩
    obtain ⟨Z, hZ⟩ := Circle.exp_surjective (f x₀ / Circle.exp (Ψ x₀))
    refine ⟨Z, fun x hx => ?_⟩
    have hT : {z : Circle | z ^ k = 1}.Finite := by
      refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
      refine (Polynomial.finite_setOfPred_isRoot (p := (Polynomial.X : Polynomial ℂ) ^ k.natAbs - 1)
        (Polynomial.X_pow_sub_C_ne_zero (Int.natAbs_pos.2 hk) 1)).subset ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz' : z ^ k.natAbs = 1 := pow_natAbs_eq_one.2 hz
      have : (z : ℂ) ^ k.natAbs = 1 := by exact_mod_cast congrArg Subtype.val hz'
      simp [this]
    have := hconn.constant_of_mapsTo (T := {z : Circle | z ^ k = 1})
      (f := fun x => f x / Circle.exp (Ψ x)) hT.isDiscrete
      (f.continuous.continuousOn.div' (Circle.exp.continuous.comp_continuousOn hΨc))
      (fun x _ => hpow x) hx hx₀
    rw [Circle.exp_add, hZ, ← this, mul_div_cancel]
  -- the limits at the cores
  have hlim : ∀ i s, Tendsto (fun p => Ψ (G i p) + Z) (𝓝[{p | p.2 < 0}] (s, 0))
        (𝓝 (L (a i (Circle.exp s)) / k + Z)) ∧
      Tendsto (fun p => Ψ (G i p) + Z) (𝓝[{p | 0 < p.2}] (s, 0))
        (𝓝 ((L (a i (Circle.exp s)) + 2 * π * n i) / k + Z)) := by
    intro i s
    have hc : Continuous fun p : ℝ × ℝ => L (G i p) :=
      L.continuous.comp (hG i).contMDiff.continuous
    have hnear : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), |p.2| < 1 / 2 :=
      (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simp))
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun p : ℝ × ℝ => L (G i p) / k + Z) (𝓝[{p | p.2 < 0}] (s, 0))
          (𝓝 (L (a i (Circle.exp s)) / k + Z)) := by
        rw [← hcore]
        exact ((hc.div_const _).add continuous_const).continuousWithinAt.tendsto
      refine h1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with p hp hp0
      simp only [Ψ]
      rw [sum_collarStep_apply hG hd n (by linarith), if_neg (not_lt.2 (le_of_lt hp0))]
      simp
    · have h1 : Tendsto (fun p : ℝ × ℝ => (L (G i p) + 2 * π * (n i * (1 - 2 * p.2))) / k + Z)
          (𝓝[{p | 0 < p.2}] (s, 0)) (𝓝 ((L (a i (Circle.exp s)) + 2 * π * n i) / k + Z)) := by
        have := (((hc.add (by fun_prop : Continuous fun p : ℝ × ℝ =>
          2 * π * ((n i : ℝ) * (1 - 2 * p.2)))).div_const (k : ℝ)).add
            (continuous_const (y := Z))).continuousWithinAt (s := {p : ℝ × ℝ | 0 < p.2})
            (x := (s, 0))
        simpa [ContinuousWithinAt, hcore, Pi.add_def] using this
      refine h1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with p hp (hp0 : 0 < p.2)
      simp only [Ψ]
      rw [sum_collarStep_apply hG hd n (by linarith), if_pos hp0,
        max_eq_right (by linarith [(abs_lt.1 hp).2])]
  -- the limits are whole numbers of turns
  have hint : ∀ i, ∃ r r' : ℤ, ∀ s, L (a i (Circle.exp s)) / k + Z = r * (2 * π) ∧
      (L (a i (Circle.exp s)) + 2 * π * n i) / k + Z = r' * (2 * π) := by
    intro i
    have hside : ∀ (W : Set (ℝ × ℝ)) (F : ℝ → ℝ), Continuous F → (∀ p ∈ W, p.2 ≠ 0) →
        (∀ s, (𝓝[W] ((s, 0) : ℝ × ℝ)).NeBot) →
        (∀ s, Tendsto (fun p => Ψ (G i p) + Z) (𝓝[W] (s, 0)) (𝓝 (F s))) →
        ∃ r : ℤ, ∀ s, F s = r * (2 * π) := by
      intro W F hF hW hne hFl
      have hexp : ∀ s, Circle.exp (F s) = 1 := by
        intro s
        have := hne s
        refine tendsto_nhds_unique ((Circle.exp.continuous.tendsto _).comp (hFl s)) ?_
        have h1 : Tendsto (fun p : ℝ × ℝ => f (G i p)) (𝓝[W] (s, 0)) (𝓝 1) := by
          have := (f.continuous.comp (hG i).contMDiff.continuous).tendsto ((s, 0) : ℝ × ℝ)
          rw [comp_apply, hcore, hf] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (show |((s, 0) : ℝ × ℝ).2| < 1 by simp)))] with p hp hp1
        exact hZ _ (band_notMem_cores hG hd hcore hp1 (hW p hp))
      obtain ⟨r, hr⟩ := Circle.exp_eq_one.1 (hexp 0)
      refine ⟨r, fun s => ?_⟩
      have := sub_eq_sub_of_exp_eq isPreconnected_univ hF.continuousOn
        (continuousOn_const (c := (0 : ℝ))) (fun u _ => by rw [hexp, Circle.exp_zero])
        (mem_univ 0) (mem_univ s)
      linarith
    have hneg : ∀ s : ℝ, (𝓝[{p : ℝ × ℝ | p.2 < 0}] ((s, 0) : ℝ × ℝ)).NeBot := fun s => by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [show {p : ℝ × ℝ | p.2 < 0} = univ ×ˢ Iio 0 by ext; simp, closure_prod_eq, closure_univ,
        closure_Iio]
      exact ⟨mem_univ _, self_mem_Iic⟩
    have hpos : ∀ s : ℝ, (𝓝[{p : ℝ × ℝ | 0 < p.2}] ((s, 0) : ℝ × ℝ)).NeBot := fun s => by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [show {p : ℝ × ℝ | 0 < p.2} = univ ×ˢ Ioi 0 by ext; simp, closure_prod_eq, closure_univ,
        closure_Ioi]
      exact ⟨mem_univ _, self_mem_Ici⟩
    have hLa : Continuous fun s => L (a i (Circle.exp s)) :=
      L.continuous.comp ((a i).continuous.comp Circle.exp.continuous)
    obtain ⟨r, hr⟩ := hside _ (fun s => L (a i (Circle.exp s)) / k + Z) (by fun_prop)
      (fun p hp => ne_of_lt hp) hneg fun s => (hlim i s).1
    obtain ⟨r', hr'⟩ := hside _ (fun s => (L (a i (Circle.exp s)) + 2 * π * n i) / k + Z)
      (by fun_prop) (fun p hp => ne_of_gt hp) hpos fun s => (hlim i s).2
    exact ⟨r, r', fun s => ⟨hr s, hr' s⟩⟩
  choose R R' hR using hint
  refine ⟨fun x => Ψ x + Z, R, R' - R, ⟨hΨc.add continuousOn_const, fun x hx => (hZ x hx).symm⟩,
    fun i s => ⟨?_, ?_⟩⟩
  · rw [← (hR i s).1]
    exact (hlim i s).1
  · rw [show R i + (R' - R) i = R' i by simp, ← (hR i s).2]
    exact (hlim i s).2

omit [T2Space S] in
/-- **A curve transverse to the cores crosses the cut.** -/
theorem crossesCut_of_transverse [RiemannSurface S] (hG : ∀ i, IsBand (G i))
    (hcore : ∀ i s, G i (s, 0) = a i (Circle.exp s)) {Φ : S → ℝ} {R m : Fin g → ℤ}
    (hΦ : HasBandSides G Φ R m) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => c (Circle.exp φ))
    (htr : ∀ i θ s, a i (Circle.exp s) = c (Circle.exp θ) →
      ((starRingEnd ℂ) (velocity (a i) (Circle.exp s)) * velocity c (Circle.exp θ)).im ≠ 0) :
    CrossesCut (fun i => ⇑(a i)) Φ R m c := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real _
  rintro i θ ⟨u, hu⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  replace hu : a i (Circle.exp s) = c (Circle.exp θ) := hu
  have hp : |((s, 0) : ℝ × ℝ).2| < 1 := by simp
  have hloc := (hG i).isLocalDiffeomorphAt (s, 0) hp
  have hpt : c (Circle.exp θ) = G i (s, 0) := by rw [hcore, hu]
  have hsrc : c (Circle.exp θ) ∈ hloc.localInverse.source :=
    hpt ▸ hloc.localInverse_mem_source
  set q : ℝ → ℝ × ℝ := fun φ => hloc.localInverse (c (Circle.exp φ)) with hq
  have hq1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 q θ :=
    ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).of_le (by simp)).comp θ (hc θ)
  have hqd : HasDerivAt q (deriv q θ) θ :=
    ((contMDiffAt_iff_contDiffAt.1 hq1).differentiableAt (by simp)).hasDerivAt
  have hq0 : q θ = (s, 0) := by
    rw [hq]
    simp only
    rw [hpt]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have he : ∀ᶠ φ in 𝓝 θ, c (Circle.exp φ) = G i (q φ) := by
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with φ hφ
    exact (hloc.localInverse_right_inv hφ).symm
  have hd : (deriv q θ).2 ≠ 0 := by
    intro h0
    have hvc := (hG i).velocity_eq hc hqd he
    rw [hq0] at hvc
    have hva : velocity (a i) (Circle.exp s) = bandDeriv (G i) (s, 0) (1, 0) := by
      refine (hG i).velocity_eq (q := fun φ => (φ, 0)) ?_ ((hasDerivAt_id s).prodMk
        (hasDerivAt_const s 0)) (Eventually.of_forall fun φ => (hcore i φ).symm)
      rw [show (fun φ : ℝ => a i (Circle.exp φ)) = fun φ => G i (φ, 0) from
        funext fun φ => (hcore i φ).symm]
      exact ((hG i).contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff).of_le (by simp)
    refine htr i θ s hu ?_
    rw [hva, hvc, show deriv q θ = (deriv q θ).1 • ((1 : ℝ), (0 : ℝ)) from
      Prod.ext (by simp) (by simpa using h0), map_smul, Complex.real_smul, mul_left_comm,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hd2 : HasDerivAt (fun φ => (q φ).2) (deriv q θ).2 θ :=
    (hasFDerivAt_snd (p := q θ)).comp_hasDerivAt θ hqd
  have hqc : Tendsto q (𝓝 θ) (𝓝 (s, 0)) := hq0 ▸ hqd.continuousAt.tendsto
  -- the sides of the two half lines
  have hsign : (∀ᶠ φ in 𝓝[<] θ, (q φ).2 < 0) ∧ (∀ᶠ φ in 𝓝[>] θ, 0 < (q φ).2) ∨
      (∀ᶠ φ in 𝓝[<] θ, 0 < (q φ).2) ∧ (∀ᶠ φ in 𝓝[>] θ, (q φ).2 < 0) := by
    have hslope := hasDerivAt_iff_tendsto_slope.1 hd2
    have hz : (q θ).2 = 0 := by rw [hq0]
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have hev := hslope.eventually (eventually_lt_nhds hneg)
      refine Or.inr ⟨?_, ?_⟩
      · filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx),
          self_mem_nhdsWithin] with φ hφ (hlt : φ < θ)
        rw [slope_def_field, hz, sub_zero, div_neg_iff] at hφ
        exact hφ.elim (fun h => h.1) fun h => absurd h.2 (by linarith)
      · filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx),
          self_mem_nhdsWithin] with φ hφ (hlt : θ < φ)
        rw [slope_def_field, hz, sub_zero, div_neg_iff] at hφ
        exact hφ.elim (fun h => absurd h.2 (by linarith)) fun h => h.1
    · have hev := hslope.eventually (eventually_gt_nhds hpos)
      refine Or.inl ⟨?_, ?_⟩
      · filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx),
          self_mem_nhdsWithin] with φ hφ (hlt : φ < θ)
        rw [slope_def_field, hz, sub_zero, div_pos_iff] at hφ
        exact hφ.elim (fun h => absurd h.2 (by linarith)) fun h => h.1
      · filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx),
          self_mem_nhdsWithin] with φ hφ (hlt : θ < φ)
        rw [slope_def_field, hz, sub_zero, div_pos_iff] at hφ
        exact hφ.elim (fun h => h.1) fun h => absurd h.2 (by linarith)
  have key : ∀ {l : Filter ℝ} {W : Set (ℝ × ℝ)} {r : ℝ}, l ≤ 𝓝 θ → (∀ᶠ φ in l, q φ ∈ W) →
      Tendsto (Φ ∘ G i) (𝓝[W] (s, 0)) (𝓝 r) →
      Tendsto (fun t => Φ (c (Circle.exp t))) l (𝓝 r) := fun hl hW hlim =>
    (hlim.comp (tendsto_nhdsWithin_iff.2 ⟨hqc.mono_left hl, hW⟩)).congr'
      ((he.filter_mono hl).mono fun φ hφ => by simp [hφ])
  obtain ⟨hneg, hpos⟩ := hΦ i s
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨key nhdsWithin_le_nhds h1 hneg, key nhdsWithin_le_nhds h2 hpos⟩
  · exact Or.inr ⟨key nhdsWithin_le_nhds h1 hpos, key nhdsWithin_le_nhds h2 hneg⟩

end FloerAnalysis.Surgery
