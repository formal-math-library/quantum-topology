/-
A chart about the part of an embedded arc outside a closed set.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.SpaceCoord
import Canon.Lemmas.TopologicalFour.Immersion.ArcChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Charts about arcs which leave a closed set and come back

An embedded arc leaves a closed set `S` transversally at the time `0`, is outside it for a while and
comes back transversally at the time `1`.  Then there is a chart `ℝ³ → M` in which `S` is
`1 ≤ |z|` and the part of the arc outside `S` is the segment `|z| ≤ 1` of the axis.

## Main definitions and results

* `Checks.Tunnels.Leaves`: an arc leaves a set transversally.
* `Checks.Tunnels.exists_outerChart`: the chart.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

section Level

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Near a zero at which a smooth function increases in the last variable, its values are at most
zero below the graph of a smooth function. -/
theorem exists_graph {f : P × ℝ → ℝ} {U : Set (P × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (h₀ : (0 : P × ℝ) ∈ U) (hz : f 0 = 0) (hd : 0 < fderiv ℝ f 0 (0, 1)) :
    ∃ (g : P → ℝ) (ρ μ : ℝ), 0 < ρ ∧ 0 < μ ∧ g 0 = 0 ∧ ContDiffOn ℝ ∞ g (ball 0 ρ) ∧
      ∀ p ∈ ball (0 : P) ρ, ∀ t, |t| < μ → (f (p, t) ≤ 0 ↔ t ≤ g p) := by
  have hfd : ∀ z ∈ U, HasFDerivAt f (fderiv ℝ f z) z := fun z hz =>
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  set G : P × ℝ → P × ℝ := fun z => (z.1, f z)
  have hG : ContDiffOn ℝ ∞ G U := contDiff_fst.contDiffOn.prodMk hf
  set D := (ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ f 0)
  have hGd : HasFDerivAt G D 0 := hasFDerivAt_fst.prodMk (hfd 0 h₀)
  have hDs : ∀ v s, fderiv ℝ f 0 (v, s) = fderiv ℝ f 0 (v, 0) + s * fderiv ℝ f 0 (0, 1) :=
    fun v s => by rw [← smul_eq_mul, ← map_smul, ← map_add]; simp
  have hD : Bijective D := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨v, s⟩ h
      obtain rfl : v = 0 := congrArg Prod.fst h
      have h2 : fderiv ℝ f 0 ((0 : P), s) = 0 := congrArg Prod.snd h
      rw [hDs, Prod.mk_zero_zero, map_zero, zero_add] at h2
      rw [(mul_eq_zero.1 h2).resolve_right hd.ne', Prod.mk_zero_zero]
    · rintro ⟨v, r⟩
      refine ⟨(v, (r - fderiv ℝ f 0 (v, 0)) / fderiv ℝ f 0 (0, 1)), Prod.ext rfl ?_⟩
      change fderiv ℝ f 0 _ = r
      rw [hDs, div_mul_cancel₀ _ hd.ne']
      ring
  obtain ⟨Φ, hΦ0, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (I := 𝓘(ℝ, P × ℝ)) (J := 𝓘(ℝ, P × ℝ)) (n := ∞) (f := G) (x := 0) (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hU.mem_nhds h₀) fun z hz => (hG.contDiffAt (hU.mem_nhds hz)).contMDiffAt)
    (by rw [mfderiv_eq_fderiv, hGd.fderiv]; exact hD)
  have hG0 : G 0 = 0 := Prod.ext rfl hz
  -- where the function increases
  have hV : IsOpen (U ∩ (fun z => fderiv ℝ f z (0, 1)) ⁻¹' Ioi 0) :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
      continuousOn_const).isOpen_inter_preimage hU isOpen_Ioi
  obtain ⟨μ, hμ, hμV⟩ := Metric.isOpen_iff.1 hV 0 ⟨h₀, hd⟩
  have hbox : ∀ p ∈ ball (0 : P) μ, ∀ t : ℝ, |t| < μ → (p, t) ∈ U ∧ 0 < fderiv ℝ f (p, t) (0, 1) :=
    fun p hp t ht => hμV (by
      rw [mem_ball_zero_iff] at hp ⊢
      exact max_lt hp ht)
  -- the graph
  set i : P → P × ℝ := fun p => (p, 0)
  have hi : ContDiff ℝ ∞ i := contDiff_id.prodMk contDiff_const
  have h0t : i 0 ∈ Φ.target := by
    have := Φ.map_source hΦ0
    rwa [show Φ.toPartialEquiv 0 = 0 from (hΦ hΦ0).symm.trans hG0] at this
  have hg : ContDiffOn ℝ ∞ (fun p => (Φ.symm (i p)).2) (i ⁻¹' Φ.target) :=
    contDiff_snd.comp_contDiffOn (Φ.symm.contMDiffOn.contDiffOn.comp hi.contDiffOn fun p hp => hp)
  have hopen : IsOpen (i ⁻¹' Φ.target) := Φ.open_target.preimage hi.continuous
  have hg0 : (Φ.symm (i 0)).2 = 0 := by
    have h := Φ.toPartialEquiv.left_inv hΦ0
    rw [show Φ.toPartialEquiv 0 = 0 from (hΦ hΦ0).symm.trans hG0] at h
    exact congrArg Prod.snd h
  have hval : ∀ p, i p ∈ Φ.target → f (p, (Φ.symm (i p)).2) = 0 := fun p hp => by
    have h1 : G (Φ.symm (i p)) = i p :=
      (hΦ (Φ.toPartialEquiv.map_target hp)).trans (Φ.toPartialEquiv.right_inv hp)
    have h2 : (Φ.symm (i p)).1 = p := congrArg Prod.fst h1
    rw [← show f (Φ.symm (i p)) = 0 from congrArg Prod.snd h1]
    exact congrArg f (Prod.ext h2.symm rfl)
  have hnear : ∀ᶠ p in 𝓝 (0 : P), i p ∈ Φ.target ∧ |(Φ.symm (i p)).2| < μ :=
    Eventually.and (hopen.mem_nhds h0t)
      (((hg.continuousOn.continuousAt (hopen.mem_nhds h0t)).abs).eventually
        (Iio_mem_nhds (show |(Φ.symm (i 0)).2| < μ by rwa [hg0, abs_zero])))
  obtain ⟨ρ, hρ, hρe⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  refine ⟨fun p => (Φ.symm (i p)).2, min ρ μ, μ, lt_min hρ hμ, hμ, hg0,
    hg.mono fun p hp => (hρe p (ball_subset_ball (min_le_left _ _) hp)).1, fun p hp t ht => ?_⟩
  obtain ⟨hpt, hpμ⟩ := hρe p (ball_subset_ball (min_le_left _ _) hp)
  have hmono : StrictMonoOn (fun s : ℝ => f (p, s)) (Ioo (-μ) μ) := by
    have hder : ∀ s ∈ Ioo (-μ) μ, HasDerivAt (fun s : ℝ => f (p, s)) (fderiv ℝ f (p, s) (0, 1)) s :=
      fun s hs => (hfd _ (hbox p (ball_subset_ball (min_le_right _ _) hp) s
        (abs_lt.2 hs)).1).comp_hasDerivAt s ((hasDerivAt_const s p).prodMk (hasDerivAt_id s))
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ioo] at hs
    rw [(hder s hs).deriv]
    exact (hbox p (ball_subset_ball (min_le_right _ _) hp) s (abs_lt.2 hs)).2
  rw [← hmono.le_iff_le (abs_lt.1 ht) (abs_lt.1 hpμ), ← hval p hpt]

end Level

/-- There are increasing smooth functions with values just outside `[-1, 1]`, which they take at
the ends `-1` and `1`. -/
theorem exists_profile {ν : ℝ} (hν : 0 < ν) : ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ (∀ z, 0 < deriv l z) ∧
    (∀ z, |l z| < 1 + ν) ∧ l 1 = 1 ∧ l (-1) = -1 := by
  have hlt : Real.pi / 2 / (1 + ν) < Real.pi / 2 := div_lt_self (by positivity) (by linarith)
  obtain ⟨B, hB, hB0⟩ := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).eventually
    (Ioi_mem_nhds hlt) |>.and (eventually_gt_atTop 0)).exists
  have ha : 0 < Real.arctan B := Real.arctan_pos.2 hB0
  have hder : ∀ z, HasDerivAt (fun z => Real.arctan (B * z) / Real.arctan B)
      (1 / (1 + (B * z) ^ 2) * B / Real.arctan B) z := fun z => by
    simpa using (((hasDerivAt_id z).const_mul B).arctan).div_const (Real.arctan B)
  refine ⟨fun z => Real.arctan (B * z) / Real.arctan B,
    (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _, fun z => ?_,
    fun z => ?_, by simp [ha.ne'], by simp [ha.ne', Real.arctan_neg]⟩
  · rw [(hder z).deriv]
    positivity
  · rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    rw [div_lt_iff₀ (by linarith)] at hB
    refine (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).trans ?_
    linarith

/-- The region between the graphs of two smooth functions is parametrised by the region between
two planes. -/
theorem exists_slabParam {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] {lo hi : P → ℝ} {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hlo : ContDiffOn ℝ ∞ lo (ball 0 ρ)) (hhi : ContDiffOn ℝ ∞ hi (ball 0 ρ))
    (hlt : ∀ p ∈ ball (0 : P) ρ, lo p < hi p ∧ hi p ≤ lo p + 2) :
    ∃ A : P × ℝ → P × ℝ, ContDiff ℝ ∞ A ∧ Injective A ∧ (∀ z, Bijective (fderiv ℝ A z)) ∧
      (∀ z, (A z).1 ∈ ball (0 : P) ρ ∧ (A z).2 ∈ Ioo (lo (A z).1 - κ) (hi (A z).1 + κ) ∧
        ((A z).2 ≤ lo (A z).1 ↔ z.2 ≤ -1) ∧ (hi (A z).1 ≤ (A z).2 ↔ 1 ≤ z.2)) ∧
      A '' ({0} ×ˢ Icc (-1) 1) = {0} ×ˢ Icc (lo 0) (hi 0) := by
  obtain ⟨l, hl, hl', hlκ, hl1, hl2⟩ := exists_profile hκ
  have hmono : StrictMono l := strictMono_of_deriv_pos hl'
  set σ := OpenPartialHomeomorph.univBall (0 : P) ρ
  have hσ : ContDiff ℝ ∞ σ := OpenPartialHomeomorph.contDiff_univBall
  have hσm : ∀ p, σ p ∈ ball (0 : P) ρ := fun p => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : P) hρ]
    exact σ.map_source (by simp [σ])
  have hσl : ∀ p, σ.symm (σ p) = p := fun p => σ.left_inv (by simp [σ])
  have hσ0 : σ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 ρ
  have hσd : ∀ p, Injective (fderiv ℝ σ p) := fun p => by
    have h1 : HasFDerivAt σ.symm (fderiv ℝ σ.symm (σ p)) (σ p) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
        (isOpen_ball.mem_nhds (hσm p))).differentiableAt (by simp) |>.hasFDerivAt
    have h2 := h1.comp p (hσ.differentiable (by simp) p).hasFDerivAt
    have h3 : σ.symm ∘ σ = id := funext hσl
    rw [h3] at h2
    exact LeftInverse.injective (g := fderiv ℝ σ.symm (σ p)) fun v =>
      congr($(h2.unique (hasFDerivAt_id p)) v)
  set h : P × ℝ → ℝ := fun z =>
    (lo (σ z.1) + hi (σ z.1)) / 2 + (hi (σ z.1) - lo (σ z.1)) / 2 * l z.2
  have hloσ : ContDiff ℝ ∞ fun z : P × ℝ => lo (σ z.1) :=
    hlo.comp_contDiff (hσ.comp contDiff_fst) fun z => hσm z.1
  have hhiσ : ContDiff ℝ ∞ fun z : P × ℝ => hi (σ z.1) :=
    hhi.comp_contDiff (hσ.comp contDiff_fst) fun z => hσm z.1
  have hh : ContDiff ℝ ∞ h :=
    ((hloσ.add hhiσ).div_const 2).add (((hhiσ.sub hloσ).div_const 2).mul (hl.comp contDiff_snd))
  set A : P × ℝ → P × ℝ := fun z => (σ z.1, h z)
  have hA : ContDiff ℝ ∞ A := (hσ.comp contDiff_fst).prodMk hh
  have hAd : ∀ z, Injective (fderiv ℝ A z) := by
    rintro ⟨p, r⟩
    have h1 : HasFDerivAt A (((fderiv ℝ σ p).comp (ContinuousLinearMap.fst ℝ P ℝ)).prod
        (fderiv ℝ h (p, r))) (p, r) :=
      ((hσ.differentiable (by simp) p).hasFDerivAt.comp (p, r) hasFDerivAt_fst).prodMk
        (hh.differentiable (by simp) (p, r)).hasFDerivAt
    have h2 : fderiv ℝ h (p, r) (0, 1) = (hi (σ p) - lo (σ p)) / 2 * deriv l r :=
      ((hh.differentiable (by simp) (p, r)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_const r p).prodMk (hasDerivAt_id r))).unique
        (((hl.differentiable (by simp) r).hasDerivAt.const_mul
          ((hi (σ p) - lo (σ p)) / 2)).const_add ((lo (σ p) + hi (σ p)) / 2))
    rw [h1.fderiv, injective_iff_map_eq_zero]
    rintro ⟨v, s⟩ hvs
    have hv : fderiv ℝ σ p v = 0 := congrArg Prod.fst hvs
    obtain rfl : v = 0 := hσd p (hv.trans (map_zero _).symm)
    have hs : fderiv ℝ h (p, r) ((0 : P), s) = 0 := congrArg Prod.snd hvs
    rw [show ((0 : P), s) = s • ((0 : P), (1 : ℝ)) by simp, map_smul, h2, smul_eq_mul] at hs
    have hpos : 0 < (hi (σ p) - lo (σ p)) / 2 * deriv l r :=
      mul_pos (half_pos (sub_pos.2 (hlt _ (hσm p)).1)) (hl' r)
    rw [(mul_eq_zero.1 hs).resolve_right hpos.ne', Prod.mk_zero_zero]
  refine ⟨A, hA, fun z z' hzz => ?_, fun z => ⟨hAd z,
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ A z).toLinearMap)).1 (hAd z)⟩,
    fun z => ⟨hσm z.1, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨p, s⟩ := z
    obtain ⟨p', s'⟩ := z'
    obtain rfl : p = p' := by
      rw [← hσl p, ← hσl p', show σ p = σ p' from congrArg Prod.fst hzz]
    have h1 : h (p, s) = h (p, s') := congrArg Prod.snd hzz
    have hd := (hlt _ (hσm p)).1
    have h2 : (hi (σ p) - lo (σ p)) / 2 * l s = (hi (σ p) - lo (σ p)) / 2 * l s' :=
      add_left_cancel h1
    rw [hmono.injective (mul_left_cancel₀ (half_pos (sub_pos.2 hd)).ne' h2)]
  · obtain ⟨h1, h2⟩ := hlt _ (hσm z.1)
    obtain ⟨h3, h4⟩ := abs_lt.1 (hlκ z.2)
    change h z ∈ Ioo (lo (σ z.1) - κ) (hi (σ z.1) + κ)
    constructor <;> simp only [h] <;> nlinarith
  · have hd := (hlt _ (hσm z.1)).1
    change h z ≤ lo (σ z.1) ↔ _
    rw [← hmono.le_iff_le (a := z.2), hl2]
    simp only [h]
    constructor <;> intro h <;> nlinarith
  · have hd := (hlt _ (hσm z.1)).1
    change hi (σ z.1) ≤ h z ↔ _
    rw [← hmono.le_iff_le (b := z.2), hl1]
    simp only [h]
    constructor <;> intro h <;> nlinarith
  · have hd := sub_pos.2 (hlt 0 (mem_ball_self hρ)).1
    have hA0 : ∀ r, A (0, r) = (0, (lo 0 + hi 0) / 2 + (hi 0 - lo 0) / 2 * l r) := fun r => by
      simp [A, h, hσ0]
    ext ⟨p, t⟩
    constructor
    · rintro ⟨⟨q, r⟩, ⟨hq, hr⟩, he⟩
      obtain rfl : q = 0 := hq
      rw [hA0] at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have h1 : -1 ≤ l r := hl2 ▸ hmono.monotone hr.1
      have h2 : l r ≤ 1 := hl1 ▸ hmono.monotone hr.2
      exact ⟨rfl, by constructor <;> nlinarith⟩
    · rintro ⟨hp, ht⟩
      obtain rfl : p = 0 := hp
      obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        hl.continuous.continuousOn
        (show (2 * t - lo 0 - hi 0) / (hi 0 - lo 0) ∈ Icc (l (-1)) (l 1) by
          rw [hl1, hl2, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
          constructor <;> linarith [ht.1, ht.2])
      refine ⟨(0, r), ⟨rfl, hr⟩, ?_⟩
      rw [hA0, he]
      congr 1
      field_simp
      ring

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The curve `γ` leaves the set `S` transversally at the time `0`: near `γ 0` the set is where a
smooth function is at most `0`, and this function has a positive derivative along `γ`. -/
def Leaves (S : Set M) (γ : ℝ → M) : Prop :=
  ∃ (U : Set M) (F : M → ℝ), IsOpen U ∧ γ 0 ∈ U ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ F U ∧
    F (γ 0) = 0 ∧ 0 < deriv (F ∘ γ) 0 ∧ ∀ x ∈ U, x ∈ S ↔ F x ≤ 0

/-- In coordinates about the curve, the set is below the graph of a smooth function. -/
theorem Leaves.exists_graph {S : Set M} {γ : ℝ → M} (h : Leaves S γ) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {q : P × ℝ → M} {W : Set (P × ℝ)}
    (hW : IsOpen W) (hW0 : (0 : P × ℝ) ∈ W) (hq : ContMDiffOn 𝓘(ℝ, P × ℝ) (𝓡 3) ∞ q W)
    (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), q (0, t) = γ t) :
    ∃ (g : P → ℝ) (ρ μ : ℝ), 0 < ρ ∧ 0 < μ ∧ g 0 = 0 ∧ ContDiffOn ℝ ∞ g (ball 0 ρ) ∧
      ∀ p ∈ ball (0 : P) ρ, ∀ t, |t| < μ → (q (p, t) ∈ S ↔ t ≤ g p) := by
  obtain ⟨U, F, hU, h0, hF, hz, hd, hS⟩ := h
  have hq0 : q 0 = γ 0 := hγ.self_of_nhds
  have hO : IsOpen (W ∩ q ⁻¹' U) := hq.continuousOn.isOpen_inter_preimage hW hU
  have hO0 : (0 : P × ℝ) ∈ W ∩ q ⁻¹' U := ⟨hW0, show q 0 ∈ U from hq0 ▸ h0⟩
  have hf : ContDiffOn ℝ ∞ (F ∘ q) (W ∩ q ⁻¹' U) :=
    (hF.comp (hq.mono inter_subset_left) fun z hz => hz.2).contDiffOn
  have hfd : fderiv ℝ (F ∘ q) 0 (0, 1) = deriv (F ∘ γ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (F ∘ q) (0, t)) (fderiv ℝ (F ∘ q) 0 (0, 1)) 0 :=
      ((hf.contDiffAt (hO.mem_nhds hO0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) ((hasDerivAt_const 0 (0 : P)).prodMk (hasDerivAt_id 0))
    rw [← h1.deriv]
    exact EventuallyEq.deriv_eq (hγ.mono fun t ht => congrArg F ht)
  obtain ⟨g, ρ, μ, hρ, hμ, hg0, hg, hgS⟩ := Tunnels.exists_graph hO hf hO0
    ((congrArg F hq0).trans hz) (hfd ▸ hd)
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO 0 hO0
  refine ⟨g, min ρ δ, min μ δ, lt_min hρ hδ, lt_min hμ hδ, hg0,
    hg.mono (ball_subset_ball (min_le_left _ _)), fun p hp t ht => ?_⟩
  have hm : (p, t) ∈ W ∩ q ⁻¹' U := hδO (by
    rw [mem_ball_zero_iff] at hp ⊢
    exact max_lt (hp.trans_le (min_le_right _ _)) (ht.trans_le (min_le_right _ _)))
  rw [hS _ hm.2]
  exact hgS p (ball_subset_ball (min_le_left _ _) hp) t (ht.trans_le (min_le_left _ _))

/-- **A chart about the outer part of an arc.**  An embedded arc leaves the closed set `S`
transversally at the time `0`, is outside it for a while and comes back transversally at the time
`1`.  In a chart of the manifold, inside any given neighbourhood of the arc, the set is `1 ≤ |z|`
and the part of the arc outside it is the segment `|z| ≤ 1` of the axis. -/
theorem exists_outerChart [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M] {S : Set M}
    (hS : IsClosed S) {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hd : ∀ t ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) ≠ 0) (hinj : InjOn γ (Icc a b))
    (ha : a < 0) (hb : 1 < b) {O : Set M} (hO : IsOpen O) (hγO : MapsTo γ (Icc a b) O)
    (hout : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ S) (h₀ : Leaves S γ) (h₁ : Leaves S fun t => γ (1 - t)) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Injective φ ∧
      range φ ⊆ O ∧ φ ⁻¹' S = {q | 1 ≤ |q 2|} ∧
      φ '' {q | q 0 = 0 ∧ q 1 = 0 ∧ |q 2| ≤ 1} = γ '' Icc 0 1 := by
  obtain ⟨q, W, hW, -, hW01, hq, hqi, -, hql, hqγ, hqO⟩ := TopologicalFour.exists_arcChart (P := ℂ)
    hγ hd hinj (fun t _ => BoundarylessManifold.isInteriorPoint) ha hb
    (by simp [Complex.finrank_real_complex]) hO hγO
  have hW0 : ((0 : ℂ), (0 : ℝ)) ∈ W := hW01 ⟨rfl, left_mem_Icc.2 zero_le_one⟩
  have hW1 : ((0 : ℂ), (1 : ℝ)) ∈ W := hW01 ⟨rfl, right_mem_Icc.2 zero_le_one⟩
  obtain ⟨g₀, ρ₀, μ₀, hρ₀, hμ₀, hg₀0, hg₀, hS₀⟩ := h₀.exists_graph hW hW0 hq
    (((continuous_const.prodMk continuous_id).continuousAt.eventually (hW.mem_nhds hW0)).mono
      fun t ht => (hqγ t ht).2)
  -- the other end
  set R : ℂ × ℝ → ℂ × ℝ := fun z => (z.1, 1 - z.2)
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have hR0 : R 0 ∈ W := by simpa [R] using hW1
  obtain ⟨g₁, ρ₁, μ₁, hρ₁, hμ₁, hg₁0, hg₁, hS₁⟩ := h₁.exists_graph (q := q ∘ R)
    (hW.preimage hR.continuous) hR0 (hq.comp hR.contMDiff.contMDiffOn fun z hz => hz)
    (((hR.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
      (hW.mem_nhds hR0)).mono fun t ht => (hqγ _ ht).2)
  -- a box about the arc in which the set is known
  obtain ⟨η, hη, hη₀, hη₁, hη2⟩ : ∃ η > 0, η ≤ μ₀ ∧ η ≤ μ₁ ∧ η ≤ 1 / 2 :=
    ⟨min (min μ₀ μ₁) (1 / 2), by positivity, by simp, by simp, by simp⟩
  set N : Set (ℂ × ℝ) := W ∩ q ⁻¹' Sᶜ ∪ W ∩ {z | |z.2| < η ∨ |1 - z.2| < η}
  have hN : IsOpen N := (hq.continuousOn.isOpen_inter_preimage hW hS.isOpen_compl).union
    (hW.inter ((isOpen_lt continuous_snd.abs continuous_const).union
      (isOpen_lt (continuous_const.sub continuous_snd).abs continuous_const)))
  have hKN : ({0} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ⊆ N := by
    rintro ⟨p, t⟩ hz
    have hzW := hW01 hz
    obtain ⟨hp, ht⟩ := hz
    obtain rfl : p = 0 := hp
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inr ⟨hzW, Or.inl (by simpa using hη)⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inr ⟨hzW, Or.inr (by simpa using hη)⟩
    · exact Or.inl ⟨hzW, show q (0, t) ∉ S from (hqγ t hzW).2 ▸ hout t ⟨h0, h1⟩⟩
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_singleton.prod isCompact_Icc).exists_thickening_subset_open
    hN hKN
  have hbox : ∀ (p : ℂ) (t : ℝ), ‖p‖ < δ → -δ < t → t < 1 + δ → (p, t) ∈ N := fun p t hp h0 h1 => by
    refine hδN (mem_thickening_iff.2 ⟨(0, max 0 (min 1 t)), ⟨rfl, ⟨le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩⟩, ?_⟩)
    rw [Prod.dist_eq, dist_zero_right, Real.dist_eq]
    refine max_lt hp ?_
    rcases le_total t 0 with h | h
    · rw [min_eq_right (h.trans zero_le_one), max_eq_left h, abs_lt]
      constructor <;> linarith
    rcases le_total t 1 with h' | h'
    · rwa [min_eq_right h', max_eq_right h, sub_self, abs_zero]
    · rw [min_eq_left h', max_eq_right zero_le_one, abs_lt]
      constructor <;> linarith
  obtain ⟨κ, hκ, hκδ, hκη⟩ : ∃ κ > 0, κ ≤ δ ∧ κ ≤ η := ⟨min δ η, lt_min hδ hη, by simp, by simp⟩
  have hsmall : ∀ᶠ p in 𝓝 (0 : ℂ), |g₀ p| < κ / 2 ∧ |g₁ p| < κ / 2 := by
    have h : ∀ {g : ℂ → ℝ} {ρ : ℝ}, 0 < ρ → g 0 = 0 → ContDiffOn ℝ ∞ g (ball 0 ρ) →
        ∀ᶠ p in 𝓝 (0 : ℂ), |g p| < κ / 2 := fun {g ρ} hρ h0 hg =>
      (hg.continuousOn.continuousAt (ball_mem_nhds 0 hρ)).abs.eventually
        (Iio_mem_nhds (show |g 0| < κ / 2 by rw [h0, abs_zero]; exact half_pos hκ))
    exact (h hρ₀ hg₀0 hg₀).and (h hρ₁ hg₁0 hg₁)
  obtain ⟨ρ₂, hρ₂, hsmall⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  obtain ⟨ρ, hρ, h1, h2, h3, h4⟩ : ∃ ρ > 0, ρ ≤ ρ₀ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ δ :=
    ⟨min (min ρ₀ ρ₁) (min ρ₂ δ), by positivity, by simp, by simp, by simp, by simp⟩
  have hg : ∀ p ∈ ball (0 : ℂ) ρ, |g₀ p| < κ / 2 ∧ |g₁ p| < κ / 2 := fun p hp =>
    hsmall p (ball_subset_ball h3 hp)
  have hside : ∀ p ∈ ball (0 : ℂ) ρ, ∀ t ∈ Ioo (-κ) (1 + κ),
      (p, t) ∈ W ∧ (q (p, t) ∈ S ↔ t ≤ g₀ p ∨ 1 - g₁ p ≤ t) := fun p hp t ht => by
    obtain ⟨hg0, hg1⟩ := hg p hp
    rw [abs_lt] at hg0 hg1
    have hm := hbox p t ((mem_ball_zero_iff.1 hp).trans_le h4) (by linarith [ht.1])
      (by linarith [ht.2])
    by_cases ht0 : |t| < η
    · refine ⟨hm.elim And.left And.left, ?_⟩
      rw [hS₀ p (ball_subset_ball h1 hp) t (ht0.trans_le hη₀), or_iff_left]
      linarith [(abs_lt.1 ht0).2]
    by_cases ht1 : |1 - t| < η
    · refine ⟨hm.elim And.left And.left, ?_⟩
      have h := hS₁ p (ball_subset_ball h2 hp) (1 - t) (ht1.trans_le hη₁)
      rw [comp_apply, show R (p, 1 - t) = (p, t) by simp [R]] at h
      rw [h, or_iff_right (by linarith [(abs_lt.1 ht1).2])]
      constructor <;> intro <;> linarith
    · obtain ⟨hW', hS'⟩ := hm.resolve_right fun h => h.2.elim ht0 ht1
      refine ⟨hW', iff_of_false hS' ?_⟩
      rw [not_lt, le_abs] at ht0 ht1
      rintro (h | h)
      · exact ht0.elim (fun h' => by linarith) fun h' => by linarith [ht.1]
      · exact ht1.elim (fun h' => by linarith) fun h' => by linarith [ht.2]
  -- the chart
  obtain ⟨A, hA, hAi, hAd, hAS, hA0⟩ := exists_slabParam (lo := g₀) (hi := fun p => 1 - g₁ p) hρ
    (half_pos hκ) (hg₀.mono (ball_subset_ball h1))
    (contDiffOn_const.sub (hg₁.mono (ball_subset_ball h2))) fun p hp => by
      obtain ⟨hg0, hg1⟩ := hg p hp
      rw [abs_lt] at hg0 hg1
      constructor <;> linarith
  have hAW : ∀ z, A z ∈ W ∧ (q (A z) ∈ S ↔ z.2 ≤ -1 ∨ 1 ≤ z.2) := fun z => by
    obtain ⟨hp, ht, hlo, hhi⟩ := hAS z
    obtain ⟨hg0, hg1⟩ := hg _ hp
    rw [abs_lt] at hg0 hg1
    rw [← hlo, ← hhi]
    exact hside (A z).1 hp (A z).2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set e := FarFloer.Contact.spaceCoord
  have he : ∀ x, e x = (⟨x 0, x 1⟩, x 2) := fun x => rfl
  refine ⟨fun x => q (A (e x)), fun x => ?_, fun x y hxy => e.injective (hAi
    (hqi (hAW _).1 (hAW _).1 hxy)), ?_, ?_, ?_⟩
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ A (e x) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hA.contMDiff z)
        (by rw [mfderiv_eq_fderiv]; exact hAd _)
    exact (e.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (h1.comp _ _ (hql _ (hAW _).1))
  · rintro _ ⟨x, rfl⟩
    exact hqO (mem_image_of_mem q (hAW _).1)
  · ext x
    change q (A (e x)) ∈ S ↔ 1 ≤ |x 2|
    rw [(hAW _).2, he, le_abs, or_comm, le_neg]
  · have h5 : e '' {x | x 0 = 0 ∧ x 1 = 0 ∧ |x 2| ≤ 1} = {0} ×ˢ Icc (-1) 1 := by
      refine subset_antisymm ?_ fun z hz => ⟨e.symm z, ⟨congrArg Complex.re hz.1,
        congrArg Complex.im hz.1, abs_le.2 hz.2⟩, e.apply_symm_apply z⟩
      rintro _ ⟨x, ⟨h0, h1, h2⟩, rfl⟩
      exact ⟨Complex.ext h0 h1, abs_le.1 h2⟩
    rw [← image_image (fun z => q (A z)) e, h5, ← image_image q A, hA0, hg₀0, hg₁0, sub_zero,
      singleton_prod, image_image]
    exact image_congr fun t ht => (hqγ t (hW01 ⟨rfl, ht⟩)).2

end Chart

end Checks.Tunnels

end
