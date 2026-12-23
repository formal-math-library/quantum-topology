/-
Degrees of maps to the circle along disjoint circles that do not separate a surface.
-/
import Canon.Bridge.Proofs.Heegaard.Pointed
import Canon.Lemmas.FloerAnalysis.CLS.ConnectedSubfamily
import Canon.Lemmas.Surface.TwistTransvection.Crossing
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Bands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Dual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# Dual maps and pushes of a system of circles

Disjoint smooth circles of an oriented closed surface whose union does not separate have dual
maps: to each belongs a map to the circle with degree one along it and with degree zero along the
others, the dual map of a band about a curve that crosses it once and misses the others.  Each of
them is homotopic to a parallel that misses all of them.

## Main results

* `FloerAnalysis.Diag.exists_circleMap_degree_eq_one`, `FloerAnalysis.Diag.exists_pushedOff`.
* `FloerAnalysis.Diag.exists_finset_circles_isPreconnected_compl`: if the complement of the circles
  has at most `k` components, all but at most `k - 1` of them together do not separate.
-/

open Set Filter Function Topology Canon
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Diag

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ} {f : Fin n → Circle → X}

/-- A smoothly embedded circle has a band in an open set about it, whose core it is. -/
private theorem exists_band_of_circle (o : ManifoldOrientation (𝓡 2) X) {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c) {U : Set X} (hU : IsOpen U)
    (hcU : range c ⊆ U) :
    ∃ a : SimpleClosedCurve (𝓡 2) X, a.range = range c ∧
      ∃ (e : ℝ × ℝ → X) (he : IsAnnularBand (𝓡 2) e), he.parallel 0 = a ∧ range e ⊆ U := by
  obtain ⟨e₀, he₀, hr⟩ := Canon.Floer.Heegaard.Nice.exists_orientedBand o hc
  have ha : (he₀.1.parallel 0).range = range c := hr
  obtain ⟨e, he, h0, heU⟩ := exists_annularBand_subset o hU (γ := he₀.1.parallel 0) (ha ▸ hcU)
  exact ⟨_, ha, e, he, h0, heU⟩

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- A curve has on each side, near a simple zero of the height above the core of a band, points
at which the imaginary part of the dual map of the band has either sign. -/
private theorem exists_im_dualMap_sign {e : ℝ × ℝ → X} (he : IsAnnularBand (𝓡 2) e)
    {a : SimpleClosedCurve (𝓡 2) X} {t₀ : ℝ} (hmem : a t₀ ∈ range e)
    (h0 : bandHeight e (a t₀) = 0) (hd : deriv (fun t => bandHeight e (a t)) t₀ ≠ 0)
    {W : Set ℝ} (hW : W ∈ 𝓝 t₀) :
    (∃ t ∈ W, 0 < (IsAnnularBand.dualMap e (a t) : ℂ).im) ∧
      ∃ t ∈ W, (IsAnnularBand.dualMap e (a t) : ℂ).im < 0 := by
  set h : ℝ → ℝ := fun t => bandHeight e (a t)
  have hder : HasDerivAt h (deriv h t₀) t₀ :=
    ((he.contDiffAt_height_comp a hmem).differentiableAt (by simp)).hasDerivAt
  have hval : ∀ t, a t ∈ range e → IsAnnularBand.dualMap e (a t) = Band.phase (h t) := by
    intro t ⟨q, hq⟩
    show IsAnnularBand.dualMap e (a t) = Band.phase (bandHeight e (a t))
    rw [← hq, he.dualMap_apply, he.bandHeight_apply]
  have hsign : ∀ s : ℝ, |s| < 1 / 2 → (0 < s → (Band.phase s : ℂ).im < 0) ∧
      (s < 0 → 0 < (Band.phase s : ℂ).im) := by
    intro s hs
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    have him : (Band.phase s : ℂ).im = Real.sin (2 * π * Band.step s) := by
      rw [Band.phase, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hmono := fun x y hx hy => @smoothTransition_strictMonoOn x hx y hy
    have hI : s + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨fun hpos => ?_, fun hneg => ?_⟩ <;> rw [him, Band.step]
    · have a1 := hmono (1 / 2) _ ⟨by norm_num, by norm_num⟩ hI (by linarith)
      have a2 := hmono _ 1 hI ⟨zero_le_one, le_rfl⟩ (by linarith)
      rw [smoothTransition_half] at a1
      rw [Real.smoothTransition.one_of_one_le le_rfl] at a2
      rw [show 2 * π * Real.smoothTransition (s + 1 / 2) =
        (2 * π * Real.smoothTransition (s + 1 / 2) - 2 * π) + 2 * π by ring, Real.sin_add_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    · have a1 := hmono _ (1 / 2) hI ⟨by norm_num, by norm_num⟩ (by linarith)
      have a2 := hmono 0 _ ⟨le_rfl, zero_le_one⟩ hI (by linarith)
      rw [smoothTransition_half] at a1
      rw [Real.smoothTransition.zero_of_nonpos le_rfl] at a2
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hnear : ∀ᶠ t in 𝓝 t₀, t ∈ W ∧ a t ∈ range e ∧ |h t| < 1 / 2 := by
    have hh : Tendsto h (𝓝 t₀) (𝓝 0) := by
      have := hder.continuousAt
      rwa [ContinuousAt, show h t₀ = 0 from h0] at this
    refine (eventually_mem_set.2 hW).and ((a.contMDiff_toFun.continuous.continuousAt.eventually
      (he.isOpen_range.mem_nhds hmem)).and ?_)
    exact (hh.eventually (eventually_abs_sub_lt 0 (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun t ht => by simpa using ht
  obtain ⟨k, hk⟩ := Canon.Floer.Heegaard.Nice.exists_sgn_mul_pos hd
  have hshift : HasDerivAt (fun u => h (t₀ + u)) (deriv h t₀) 0 :=
    HasDerivAt.comp_const_add t₀ 0 (by rwa [add_zero])
  have hev := Canon.Floer.Heegaard.Nice.eventually_mul_pos_of_hasDerivAt hshift
    (by rw [add_zero]; exact h0) hk
  have htend : Tendsto (fun u : ℝ => t₀ + u) (𝓝 0) (𝓝 t₀) := by
    simpa using (continuous_const.add continuous_id).tendsto (x := (0 : ℝ)) (f := fun u : ℝ => t₀ + u)
  have hboth : ∀ᶠ u in 𝓝[≠] (0 : ℝ), 0 < Canon.Floer.Heegaard.Nice.sgn k * u * h (t₀ + u) ∧
      (t₀ + u) ∈ W ∧ a (t₀ + u) ∈ range e ∧ |h (t₀ + u)| < 1 / 2 :=
    hev.and ((htend.eventually hnear).filter_mono nhdsWithin_le_nhds)
  have hr : ∀ᶠ u in 𝓝[>] (0 : ℝ), _ := hboth.filter_mono (nhdsWithin_mono _ fun u hu => ne_of_gt hu)
  have hl : ∀ᶠ u in 𝓝[<] (0 : ℝ), _ := hboth.filter_mono (nhdsWithin_mono _ fun u hu => ne_of_lt hu)
  obtain ⟨u, ⟨hu, huW, hur, huh⟩, hu0 : 0 < u⟩ := (hr.and self_mem_nhdsWithin).exists
  obtain ⟨v, ⟨hv, hvW, hvr, hvh⟩, hv0 : v < 0⟩ := (hl.and self_mem_nhdsWithin).exists
  cases k <;> simp only [Canon.Floer.Heegaard.Nice.sgn_true,
    Canon.Floer.Heegaard.Nice.sgn_false] at hu hv
  · have e1 : h (t₀ + u) < 0 := by nlinarith
    have e2 : 0 < h (t₀ + v) := by nlinarith
    exact ⟨⟨_, huW, by rw [hval _ hur]; exact (hsign _ huh).2 e1⟩,
      ⟨_, hvW, by rw [hval _ hvr]; exact (hsign _ hvh).1 e2⟩⟩
  · have e1 : 0 < h (t₀ + u) := by nlinarith
    have e2 : h (t₀ + v) < 0 := by nlinarith
    exact ⟨⟨_, hvW, by rw [hval _ hvr]; exact (hsign _ hvh).2 e2⟩,
      ⟨_, huW, by rw [hval _ hur]; exact (hsign _ huh).1 e1⟩⟩

/-- A self-map of the circle that takes the value at `z₀` nowhere else has degree `-1`, `0` or
`1`: a lift takes no further value over it within one period. -/
theorem natAbs_degree_le_one {φ : C(Circle, Circle)} {z₀ : Circle}
    (huniq : ∀ z, φ z = φ z₀ → z = z₀) : (Circle.degree φ).natAbs ≤ 1 := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z₀
  obtain ⟨F, hF⟩ := Circle.exists_lift φ
  have hend := Circle.lift_add_two_pi F.continuous hF a
  have hπ := Real.pi_pos
  by_contra hd
  obtain ⟨t, ht, m, hm⟩ : ∃ t ∈ Ioo a (a + 2 * π), ∃ m : ℤ, F t = F a + m * (2 * π) := by
    rcases le_or_gt (Circle.degree φ) 0 with h | h
    · have h2 : (Circle.degree φ : ℝ) ≤ -2 := by exact_mod_cast (by omega : Circle.degree φ ≤ -2)
      obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo' (by linarith) F.continuous.continuousOn
        (show F a + (-1 : ℤ) * (2 * π) ∈ Ioo (F (a + 2 * π)) (F a) from
          ⟨by rw [hend]; push_cast; nlinarith, by push_cast; linarith⟩)
      exact ⟨t, ht, -1, hte⟩
    · have h2 : (2 : ℝ) ≤ Circle.degree φ := by exact_mod_cast (by omega : 2 ≤ Circle.degree φ)
      obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo (by linarith) F.continuous.continuousOn
        (show F a + (1 : ℤ) * (2 * π) ∈ Ioo (F a) (F (a + 2 * π)) from
          ⟨by push_cast; linarith, by rw [hend]; push_cast; nlinarith⟩)
      exact ⟨t, ht, 1, hte⟩
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (huniq (Circle.exp t) (by
    rw [← hF t, ← hF a, Circle.exp_eq_exp]
    exact ⟨m, hm⟩))
  have hj0 : (0 : ℝ) < j := by nlinarith [ht.1]
  have hj1 : (j : ℝ) < 1 := by nlinarith [ht.2]
  have h0 : (0 : ℤ) < j := by exact_mod_cast hj0
  have h1 : j < 1 := by exact_mod_cast hj1
  omega

/-- Disjoint circles with connected complement have dual maps to the circle. -/
theorem exists_circleMap_degree_eq_one (o : ManifoldOrientation (𝓡 2) X)
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hconn : IsPreconnected (⋃ i, range (f i))ᶜ) (i : Fin n) :
    ∃ u : C(X, Circle), (∀ j, j ≠ i → ∀ z, u (f j z) = 1) ∧
      Circle.degree (u.comp ⟨f i, (hf i).isEmbedding.continuous⟩) = 1 := by
  set U : Set X := (⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (f j))ᶜ
  have hU : IsOpen U := ((toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (hf j).isEmbedding.continuous).isClosed).isOpen_compl
  have hiU : range (f i) ⊆ U := fun x hx h => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hd (fun e : i = j => hj (by simp [e]))) hx hxj
  obtain ⟨a, har, -⟩ := exists_band_of_circle o (hf i) hU hiU
  have hcompl : U \ a.range = (⋃ j, range (f j))ᶜ := by
    ext x
    simp only [U, har, Set.mem_sdiff, mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩ ⟨j, hj⟩
      exact (eq_or_ne j i).elim (fun e => h2 (e ▸ hj)) fun e => h1 ⟨j, e, hj⟩
    · intro h
      exact ⟨fun ⟨j, _, hj⟩ => h ⟨j, hj⟩, fun hi => h ⟨i, hi⟩⟩
  obtain ⟨d, hdU, had, hcard⟩ := exists_dual o hU (har ▸ hiU) (hcompl ▸ hconn)
  obtain ⟨e, he, hpar, heU⟩ := exists_annularBand_subset o hU hdU
  let u : C(X, Circle) := ⟨IsAnnularBand.dualMap e,
    continuous_induced_rng.2 he.contMDiff_dualMap.continuous⟩
  have hone : ∀ j, j ≠ i → ∀ z, u (f j z) = 1 := by
    intro j hj z
    show IsAnnularBand.dualMap e (f j z) = 1
    exact extend_apply' _ _ _ fun h => heU h (mem_iUnion₂.2 ⟨j, hj, mem_range_self z⟩)
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hcard
  have hpm : p ∈ a.range ∩ d.range := hp.symm.subset rfl
  obtain ⟨z₀, hz₀⟩ := har ▸ hpm.1
  obtain ⟨t₀, ht₀⟩ := hpm.1
  have hcore : ∀ x, IsAnnularBand.dualMap e x = -1 ↔ x ∈ d.range := by
    intro x
    have h1 : (-1 : Circle) = Circle.exp π := (Circle.exp_eq_neg_one_iff.2 ⟨0, by simp⟩).symm
    rw [h1, he.dualMap_eq_exp_pi_iff, ← hpar]
    rfl
  have hdp : bandHeight e p = 0 ∧ p ∈ range e := by
    rw [← hpar] at hpm
    exact ((he.mem_range_parallel_iff).1 hpm.2).symm
  have hder : deriv (fun t => bandHeight e (a t)) t₀ ≠ 0 := by
    have htr : (he.parallel 0).IsTransverse a := hpar ▸ had.symm
    exact (he.isTransverse_parallel_iff a 0).1 htr t₀ (ht₀ ▸ hdp.2) (ht₀ ▸ hdp.1)
  have hlocal : ∀ V ∈ 𝓝 z₀, {t | a t ∈ f i '' V} ∈ 𝓝 t₀ := by
    intro V hV
    have ht : Tendsto a.toFun (𝓝 t₀) (𝓝[range (f i)] p) :=
      tendsto_nhdsWithin_iff.2 ⟨ht₀ ▸ a.contMDiff_toFun.continuous.continuousAt,
        Eventually.of_forall fun t => har ▸ mem_range_self t⟩
    refine ht ?_
    rw [← hz₀, ← (hf i).isEmbedding.map_nhds_eq]
    exact image_mem_map hV
  set φ := u.comp ⟨f i, (hf i).isEmbedding.continuous⟩
  have h0 : φ z₀ = -1 := (hcore _).2 (show f i z₀ ∈ d.range by rw [hz₀]; exact hpm.2)
  have huniq : ∀ z, φ z = φ z₀ → z = z₀ := fun z hz => by
    have hz' : f i z ∈ a.range ∩ d.range :=
      ⟨har ▸ mem_range_self z, (hcore _).1 (hz.trans h0)⟩
    rw [hp, mem_singleton_iff, ← hz₀] at hz'
    exact (hf i).isEmbedding.injective hz'
  have hodd : Odd (Circle.degree φ) := by
    refine Circle.odd_degree_of_unique_crossing h0 (fun z hz => huniq z (hz.trans h0.symm))
      (fun V hV => ?_) fun V hV => ?_
    · obtain ⟨⟨t, ⟨z, hzV, hzt⟩, him⟩, -⟩ := exists_im_dualMap_sign he (ht₀ ▸ hdp.2) (ht₀ ▸ hdp.1)
        hder (hlocal V hV)
      exact ⟨z, hzV, by
        rw [← hzt] at him
        exact him⟩
    · obtain ⟨-, t, ⟨z, hzV, hzt⟩, him⟩ := exists_im_dualMap_sign he (ht₀ ▸ hdp.2) (ht₀ ▸ hdp.1)
        hder (hlocal V hV)
      exact ⟨z, hzV, by
        rw [← hzt] at him
        exact him⟩
  have habs : (Circle.degree φ).natAbs = 1 := by
    have := natAbs_degree_le_one huniq
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases Int.natAbs_eq_natAbs_iff.1 (habs.trans Int.natAbs_one.symm) with h | h
  · exact ⟨u, hone, h⟩
  · refine ⟨u⁻¹, fun j hj z => by rw [ContinuousMap.inv_apply, hone j hj z, inv_one], ?_⟩
    have h2 := Bruschlinsky.degree_cls ⟨f i, (hf i).isEmbedding.continuous⟩ u⁻¹
    rw [Bruschlinsky.cls_inv, map_neg, Bruschlinsky.degree_cls, h, neg_neg] at h2
    exact h2.symm

/-- A closed curve in one of the circles is homotopic to a closed curve off all of them. -/
theorem exists_pushedOff (o : ManifoldOrientation (𝓡 2) X)
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))) (i : Fin n)
    (c : C(Circle, X)) (hc : range c ⊆ range (f i)) :
    ∃ c' : C(Circle, X), c.Homotopic c' ∧ ∀ z, c' z ∉ ⋃ j, range (f j) := by
  set U : Set X := (⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (f j))ᶜ
  have hU : IsOpen U := ((toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (hf j).isEmbedding.continuous).isClosed).isOpen_compl
  have hiU : range (f i) ⊆ U := fun x hx h => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hd (fun e : i = j => hj (by simp [e]))) hx hxj
  obtain ⟨a, har, e, he, hpar, heU⟩ := exists_band_of_circle o (hf i) hU hiU
  have hper : ∀ s, Function.Periodic (fun t => e (t, s)) 1 := fun s t => he.periodic t s
  let E : AddCircle (1 : ℝ) × ℝ → X := fun q => (hper q.2).lift q.1
  have hE : Continuous E := by
    have hq : IsOpenQuotientMap (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) (id : ℝ → ℝ)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
    exact hq.isQuotientMap.continuous_iff.2 he.contMDiff.continuous
  have hE0 : Injective fun x => E (x, 0) := by
    intro x y h
    induction x using QuotientAddGroup.induction_on with | _ s => ?_
    induction y using QuotientAddGroup.induction_on with | _ t => ?_
    obtain ⟨m, hm⟩ := (he.injective_mod (s, 0) (t, 0) h).2
    have hm0 : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩
    change (s : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ))
    simp only at hm
    rw [hm, AddCircle.coe_add, hm0, add_zero]
  have hemb : IsEmbedding fun x => E (x, 0) :=
    ((hE.comp (Continuous.prodMk_left (0 : ℝ))).isClosedEmbedding hE0).isEmbedding
  have hin : ∀ z, ∃ x, E (x, 0) = c z := fun z => by
    have h : c z ∈ (he.parallel 0).range := by
      rw [hpar, har]
      exact hc (mem_range_self z)
    obtain ⟨t, ht⟩ := h
    exact ⟨(t : AddCircle (1 : ℝ)), ht⟩
  choose h hh using hin
  have hhc : Continuous h := by
    rw [hemb.continuous_iff, show (fun x => E (x, 0)) ∘ h = c from funext hh]
    exact c.continuous
  let c' : C(Circle, X) := ⟨fun z => E (h z, 1 / 2), hE.comp (hhc.prodMk continuous_const)⟩
  refine ⟨c', ⟨{
    toFun := fun p => E (h p.2, (p.1 : ℝ) / 2)
    continuous_toFun := hE.comp ((hhc.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).div_const _))
    map_zero_left := fun z => by simp [hh]
    map_one_left := fun z => by simp [c'] }⟩, fun z hmem => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
  revert hj
  show E (h z, 1 / 2) ∈ range (f j) → False
  induction h z using QuotientAddGroup.induction_on with | _ t => ?_
  intro hj
  change e (t, 1 / 2) ∈ range (f j) at hj
  rcases eq_or_ne j i with rfl | hne
  · rw [← har, ← hpar, he.mem_range_parallel_iff, he.bandHeight_apply] at hj
    norm_num at hj
  · exact heU (mem_range_self _) (mem_iUnion₂.2 ⟨j, hne, hj⟩)

/-- On a connected surface, if `W` meets every component of the complement of disjoint smooth
circles, then all but fewer than `|W|` of them together have a connected complement. -/
theorem exists_finset_circles_isPreconnected_compl (o : ManifoldOrientation (𝓡 2) X)
    [ConnectedSpace X] (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))) (W : Finset X)
    (hcomp : ∀ x ∉ ⋃ i, range (f i), ∃ w ∈ W, w ∈ connectedComponentIn (⋃ i, range (f i))ᶜ x) :
    ∃ J : Finset (Fin n), IsPreconnected (⋃ i ∈ J, range (f i))ᶜ ∧ n + 1 ≤ J.card + W.card := by
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have hint : ∀ i, Dense (range (f i))ᶜ := fun i => by
    obtain ⟨e, ⟨he, -⟩, hcore⟩ := Canon.Floer.Heegaard.Nice.exists_orientedBand o (hf i)
    intro x
    by_cases hx : x ∈ range (f i)
    · obtain ⟨t, rfl⟩ := hcore.symm ▸ hx
      have ht : Tendsto (fun s : ℝ => e (t, s)) (𝓝[≠] 0) (𝓝 (e (t, 0))) :=
        ((he.contMDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ => (t, s))).tendsto
          0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with s hs hmem
      obtain ⟨t', ht'⟩ := hcore.symm ▸ hmem
      exact hs (he.injective_mod _ _ ht').1.symm
    · exact subset_closure hx
  rcases lt_or_ge (n + 1) W.card with hlt | hle
  · refine ⟨∅, ?_, by simp; omega⟩
    simpa using isPreconnected_univ
  obtain ⟨J, hJc, hJ⟩ := exists_subfamily_isPreconnected_compl (m := n + 1 - W.card)
    (fun i => (isCompact_range (hf i).isEmbedding.continuous).isClosed) hint hd hcomp (by
      rw [Fintype.card_fin]
      omega)
  exact ⟨J, hJ, by omega⟩

end FloerAnalysis.Diag
