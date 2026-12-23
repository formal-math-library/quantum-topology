import Canon.Bridge.Proofs.Cluster.ThetaScattering.Potential

/-!
# A diagram with the wall functions of a series is consistent

Let the products of the wall functions of a diagram at generic points be the wall functions of a
series. At a point off the singular locus the middle factor then lives on the normal of the walls
there: a lowest other term would survive at a nearby generic point of its own hyperplane, which
lies on no wall. So along every admissible path the potential jumps exactly at the walls, by their
crossings, and the product of these depends only on the end points.

## Main statements

* `Cluster.IsScalarCompatible.middleFactor_and_wallProductAt_of_notMem`;
* `Cluster.IsScalarCompatible.isQuantumConsistent_of_wallFunctions`.
-/

noncomputable section

namespace Cluster

open Matrix Finset Filter Topology
open Canon.QuantumSeed (qUnit middleFactor isFactorizationAt_factors)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {Λ : Matrix ι ι ℤ} {d : ℤ} {g : (ex →₀ ℕ) → RatFunc ℚ} {k : Type*} [CommRing k]
  {φ : k →+* RatFunc ℚ} {𝔇 : ScatteringDiagram B k}

omit [DecidableEq ι] in
/-- Near a point the degrees up to `N` keep their non-zero signs. -/
theorem eventually_forall_mul_pos (N : ℕ) (y : ι → ℝ) :
    ∀ᶠ z in 𝓝 y, ∀ ν : ex →₀ ℕ, ν.degree ≤ N → intPairing (wallNormal ν) y ≠ 0 →
      0 < intPairing (wallNormal ν) y * intPairing (wallNormal ν) z := by
  refine ((finite_setOf_degree_le (ex := ex) N).eventually_all.2 fun ν _ => ?_).mono
    fun z hz ν hν => hz ν hν
  by_cases h0 : intPairing (wallNormal ν) y = 0
  · exact Eventually.of_forall fun _ hne => absurd h0 hne
  · have hc : ContinuousAt (fun z => intPairing (wallNormal ν) y * intPairing (wallNormal ν) z) y :=
      (continuous_const.mul (continuous_intPairing _)).continuousAt
    filter_upwards [hc.eventually (eventually_gt_nhds (mul_self_pos.2 h0))] with z hz _
    exact hz

omit [DecidableEq ι] in
/-- Near a point a diagram has, to each order, no other walls than those through it. -/
theorem ScatteringDiagram.eventually_wallsAt_subset (𝔇 : ScatteringDiagram B k) (N : ℕ)
    (y : ι → ℝ) : ∀ᶠ z in 𝓝 y, 𝔇.wallsAt N z ⊆ 𝔇.wallsAt N y := by
  classical
  have hW : ∀ W ∈ (𝔇.finite_nontrivialAt N).toFinset, ∀ᶠ z in 𝓝 y,
      z ∈ W.support → y ∈ W.support := by
    intro W _
    by_cases hy : y ∈ W.support
    · exact Eventually.of_forall fun _ _ => hy
    · filter_upwards [W.isClosed_support'.isOpen_compl.mem_nhds hy] with z hz h
      exact absurd h hz
  filter_upwards [(Finset.eventually_all _).2 hW] with z hz W hWz
  obtain ⟨h1, h2, h3⟩ := ScatteringDiagram.mem_wallsAt.1 hWz
  exact ScatteringDiagram.mem_wallsAt.2
    ⟨h1, hz W ((Set.Finite.mem_toFinset _).2 ⟨h1, h3⟩) h2, h3⟩

namespace IsScalarCompatible

/-- A nearby point keeps the middle factor of the middle factor. -/
theorem middleFactor_samplePoint_eq (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {N : ℕ}
    {y z : ι → ℝ}
    (hp : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → intPairing (wallNormal ν) y ≠ 0 →
      0 < intPairing (wallNormal ν) y * intPairing (wallNormal ν) z)
    {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) :
    middleFactor B Λ (samplePoint ex N z) g ν =
      middleFactor B Λ (samplePoint ex N z) (middleFactor B Λ (samplePoint ex N y) g) ν := by
  have hx := isSampleTo_samplePoint (ex := ex) N y
  have hx' := isSampleTo_samplePoint (ex := ex) N z
  exact (h.factors_refine hg
    (fun μ hμ h' => (hx'.neg_iff hμ).2 (neg_of_mul_pos_right
      (hp μ hμ ((hx.neg_iff hμ).1 h').ne) ((hx.neg_iff hμ).1 h').le))
    (fun μ hμ h' => (hx'.pos_iff hμ).2 ((mul_pos_iff_of_pos_left ((hx.pos_iff hμ).1 h')).1
      (hp μ hμ ((hx.pos_iff hμ).1 h').ne'))) hν).2

/-- Where the walls to the order `N` have normals in a saturated set of degrees, so lives the
middle factor of `g` up to the degree `N`. -/
theorem middleFactor_supported_of_wallsAt (h : IsScalarCompatible B Λ d) (hg : g 0 = 1)
    (hwall : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ N j : ℕ, j * n.degree ≤ N →
        φ (PowerSeries.coeff j (𝔇.wallProductAt N y)) =
          PowerSeries.coeff j (scatterSeries B Λ d g n y))
    {N : ℕ} {y : ι → ℝ} (Q : AddSubmonoid (ex →₀ ℕ))
    (hQ : ∀ W ∈ 𝔇.wallsAt N y, W.normal ∈ Q) :
    ∀ ν : ex →₀ ℕ, ν.degree ≤ N → middleFactor B Λ (samplePoint ex N y) g ν ≠ 0 → ν ∈ Q := by
  classical
  set x := samplePoint ex N y with hxdef
  have hx := isSampleTo_samplePoint (ex := ex) N y
  have hf := isFactorizationAt_factors B Λ x hg
  intro ν
  induction hD : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ D ih =>
    intro hDN hne
    by_contra hνQ
    have hν : ν.degree ≤ N := hD.trans_le hDN
    have hν0 : ν ≠ 0 := fun e => hνQ (e ▸ Q.zero_mem)
    have hy0 : intPairing (wallNormal ν) y = 0 := (hx.zero_iff hν).1
      ((h.seriesPairing_eq_zero_iff ν x).1 (hf.middle_eq ν hν0 hne))
    obtain ⟨c, p, hc, hp, rfl, -⟩ := exists_eq_nsmul_primitive hν0
    have hpy : intPairing (wallNormal p) y = 0 := by
      rw [wallNormal_nsmul, intPairing_zsmul_left, mul_eq_zero, Int.cast_eq_zero] at hy0
      exact hy0.resolve_left (by omega)
    obtain ⟨z, ⟨hzs, hzw⟩, hzgen⟩ := exists_isGenericOn_nhds (wallNormal p) hpy
      ((eventually_forall_mul_pos (ex := ex) N y).and (𝔇.eventually_wallsAt_subset N y))
    have hempty : 𝔇.wallsAt N z = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun W hW => hνQ ?_
      rw [← hzgen.normal_eq hp W.normal_primitive
        (W.intPairing_eq_zero (ScatteringDiagram.mem_wallsAt.1 hW).2.1)]
      exact nsmul_mem (hQ W (hzw hW)) c
    have hcN : ∀ j ≤ c, j * p.degree ≤ N := fun j hj => by
      refine le_trans ?_ hν
      rw [map_nsmul, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hj
    have hzero := coeff_eq_zero_of_coeff_waveSeries h.1.ne'
      (constantCoeff_rayPart p
        (isFactorizationAt_factors B Λ (samplePoint ex N z) hg).middle_zero) (J := c)
      fun j hj0 hj => by
        rw [← h.coeff_scatterSeries hg p (isSampleTo_samplePoint N z) (hcN j hj),
          ← hwall p hp z hzgen N j (hcN j hj), ScatteringDiagram.wallProductAt, hempty,
          Finset.prod_empty, PowerSeries.coeff_one, if_neg hj0, map_zero]
    have hz0 := hzero c hc.ne' le_rfl
    rw [coeff_rayPart, h.middleFactor_samplePoint_eq hg hzs hν] at hz0
    refine hne ?_
    rw [← h.middleFactor_apply_eq_of_supported Q hνQ
      (g := middleFactor B Λ x g) (x := samplePoint ex N z)
      (fun l hl hl' => ih l.degree (hD ▸ hl) l rfl ((hD ▸ hl).le.trans hDN) hl')
      (((isSampleTo_samplePoint N z).zero_iff hν).2 (by
        rw [wallNormal_nsmul, intPairing_zsmul_left, hzgen.1, mul_zero]))]
    exact hz0

/-- At a point of a wall off the singular locus the middle factor lives on the normal, and the
product of the wall functions is the wall function of `g`. -/
theorem middleFactor_and_wallProductAt_of_notMem (h : IsScalarCompatible B Λ d) (hg : g 0 = 1)
    (hwall : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ N j : ℕ, j * n.degree ≤ N →
        φ (PowerSeries.coeff j (𝔇.wallProductAt N y)) =
          PowerSeries.coeff j (scatterSeries B Λ d g n y))
    {N : ℕ} {y : ι → ℝ} (hy : y ∉ 𝔇.singularLocus) {W₀ : Wall B k} (hW₀ : W₀ ∈ 𝔇.wallsAt N y) :
    (∀ ν : ex →₀ ℕ, ν.degree ≤ N → middleFactor B Λ (samplePoint ex N y) g ν ≠ 0 →
      ∃ c : ℕ, ν = c • W₀.normal) ∧
      ∀ j : ℕ, j * W₀.normal.degree ≤ N →
        φ (PowerSeries.coeff j (𝔇.wallProductAt N y)) =
          PowerSeries.coeff j (scatterSeries B Λ d g W₀.normal y) := by
  classical
  obtain ⟨hW, hWy, -⟩ := ScatteringDiagram.mem_wallsAt.1 hW₀
  set n := W₀.normal with hn
  have hnormal : ∀ W ∈ 𝔇.wallsAt N y, W.normal = n := fun W hW' =>
    ScatteringDiagram.normal_eq_of_notMem hy hW (ScatteringDiagram.mem_wallsAt.1 hW').1 hWy
      (ScatteringDiagram.mem_wallsAt.1 hW').2.1
  have hsupp : ∀ ν : ex →₀ ℕ, ν.degree ≤ N →
      middleFactor B Λ (samplePoint ex N y) g ν ≠ 0 → ∃ c : ℕ, ν = c • n := fun ν hν hne => by
    obtain ⟨c, hc⟩ := AddSubmonoid.mem_multiples_iff _ _ |>.1
      (h.middleFactor_supported_of_wallsAt hg hwall (AddSubmonoid.multiples n)
        (fun W hW' => hnormal W hW' ▸ AddSubmonoid.mem_multiples _) ν hν hne)
    exact ⟨c, hc.symm⟩
  refine ⟨hsupp, fun j hj => ?_⟩
  have hfr : ∀ W ∈ 𝔇.wallsAt N y, ∀ᶠ z in 𝓝 y,
      intPairing (wallNormal n) z = 0 → z ∈ W.support := by
    intro W hW'
    obtain ⟨h1, h2, -⟩ := ScatteringDiagram.mem_wallsAt.1 hW'
    have hnf : y ∉ intrinsicFrontier ℝ W.support := fun hf =>
      hy (Or.inl (Set.mem_iUnion₂.2 ⟨W, h1, hf⟩))
    obtain ⟨U, hU, hUs⟩ := W.exists_nhds_of_notMem_intrinsicFrontier h2 hnf
    filter_upwards [hU] with z hz hz0
    exact hUs z hz (hnormal W hW' ▸ hz0)
  obtain ⟨z, ⟨⟨hzs, hzw⟩, hzf⟩, hzgen⟩ :=
    exists_isGenericOn_nhds (wallNormal n) (W₀.intPairing_eq_zero hWy)
      (((eventually_forall_mul_pos (ex := ex) N y).and (𝔇.eventually_wallsAt_subset N y)).and
        ((Finset.eventually_all _).2 hfr))
  have hset : 𝔇.wallsAt N z = 𝔇.wallsAt N y := hzw.antisymm fun W hW' => by
    obtain ⟨h1, -, h3⟩ := ScatteringDiagram.mem_wallsAt.1 hW'
    exact ScatteringDiagram.mem_wallsAt.2 ⟨h1, hzf W hW' hzgen.1, h3⟩
  rw [ScatteringDiagram.wallProductAt, ← hset, ← ScatteringDiagram.wallProductAt,
    hwall n W₀.normal_primitive z hzgen N j hj,
    h.coeff_scatterSeries hg n (isSampleTo_samplePoint N z) hj,
    h.coeff_scatterSeries hg n (isSampleTo_samplePoint N y) hj]
  refine coeff_waveSeries_congr _
    (constantCoeff_rayPart n (isFactorizationAt_factors B Λ _ hg).middle_zero)
    (constantCoeff_rayPart n (isFactorizationAt_factors B Λ _ hg).middle_zero) fun i hi => ?_
  have hin : (i • n).degree ≤ N := by
    rw [map_nsmul, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hi).trans hj
  rw [coeff_rayPart, coeff_rayPart, h.middleFactor_samplePoint_eq hg hzs hin,
    (h.factors_of_supported_zero (isFactorizationAt_factors B Λ _ hg).middle_zero (N := N)
      (fun ν hν hne => ?_) hin).2]
  obtain ⟨c, rfl⟩ := hsupp ν hν hne
  rw [(isSampleTo_samplePoint N z).zero_iff hν, wallNormal_nsmul, intPairing_zsmul_left,
    hzgen.1, mul_zero]

/-- A diagram with the wall functions of `g` is consistent. -/
theorem isQuantumConsistent_of_wallFunctions (h : IsScalarCompatible B Λ d) (hg : g 0 = 1)
    (hφ : Function.Injective φ) {q : kˣ} (hq : Units.map φ.toMonoidHom q = qUnit ^ d)
    (hwall : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ N j : ℕ, j * n.degree ≤ N →
        φ (PowerSeries.coeff j (𝔇.wallProductAt N y)) =
          PowerSeries.coeff j (scatterSeries B Λ d g n y)) :
    𝔇.IsQuantumConsistent q := by
  classical
  intro γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
  set N := ν.degree
  have key : ∀ (γ : ℝ → ι → ℝ) (l : List (ℝ × Wall B k)), 𝔇.IsAdmissiblePath γ →
      𝔇.IsCrossingList γ N l →
      ∃ E : (ι → ℤ) → MvPowerSeries ex (RatFunc ℚ),
        AgreeTo N (potential B Λ g N (γ 1)) (crossingComp B E (potential B Λ g N (γ 0))) ∧
          φ (MvPowerSeries.coeff ν (pathOrderedProduct q γ l m)) =
            MvPowerSeries.coeff ν (E m) := by
    intro γ l ⟨hsmooth, _, hsing, hend0, hend1, htrans⟩ hl
    have hdiff : Differentiable ℝ γ := hsmooth.differentiable (by simp)
    set ts := (l.map Prod.fst).dedup with htsdef
    have hmem : ∀ t, t ∈ ts ↔ ∃ W, (t, W) ∈ l := fun t => by
      simp [htsdef]
    have hts : ts.Pairwise (· < ·) :=
      List.Pairwise.imp₂ (fun a b hle hne => lt_of_le_of_ne hle hne)
        ((List.pairwise_map.2 hl.2.1).sublist (List.dedup_sublist _)) (List.nodup_dedup _)
    have hexn : ∀ t, ∃ n : ex →₀ ℕ, t ∈ ts → ∃ W, (t, W) ∈ l ∧ W.normal = n := fun t => by
      by_cases ht : t ∈ ts
      · obtain ⟨W, hW⟩ := (hmem t).1 ht
        exact ⟨W.normal, fun _ => ⟨W, hW, rfl⟩⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose n hn using hexn
    have hat : ∀ t ∈ ts, (0 < t ∧ t < 1) ∧
        ∃ W₀ ∈ 𝔇.wallsAt N (γ t), W₀.normal = n t := fun t ht => by
      obtain ⟨W, hW, hWn⟩ := hn t ht
      obtain ⟨ht0, ht1, h1, h2, h3⟩ := (hl.2.2 (t, W)).1 hW
      exact ⟨⟨ht0, ht1⟩, W, ScatteringDiagram.mem_wallsAt.2 ⟨h1, h3, h2⟩, hWn⟩
    have hn0 : ∀ t ∈ ts, n t ≠ 0 := fun t ht => by
      obtain ⟨-, W, -, hWn⟩ := hat t ht
      exact hWn ▸ W.normal_ne_zero'
    have hl2 : ∀ x ∈ l, x.1 ∈ ts ∧ x.2.normal = n x.1 := fun x hx => by
      obtain ⟨hx0, hx1, h1, -, h3⟩ := (hl.2.2 x).1 hx
      have ht : x.1 ∈ ts := (hmem _).2 ⟨x.2, hx⟩
      obtain ⟨-, W₀, hW₀, hWn⟩ := hat _ ht
      obtain ⟨h1', h2', -⟩ := ScatteringDiagram.mem_wallsAt.1 hW₀
      exact ⟨ht, hWn ▸ ScatteringDiagram.normal_eq_of_notMem (hsing x.1 ⟨hx0.le, hx1.le⟩)
        h1' h1 h2' h3⟩
    refine ⟨eventProduct B (qUnit ^ d) (ts.map (crossingEvent (scatterSeries B Λ d g) γ n)),
      ?_, ?_⟩
    · refine agreeTo_eventProduct (qUnit ^ d) N (fun t => potential B Λ g N (γ t))
        (crossingEvent (scatterSeries B Λ d g) γ n) hts zero_le_one (fun t ht => (hat t ht).1)
        (fun u v hu huv hv hno => ?_) fun t ht => ?_
      · refine isPreconnected_Icc.induction₂'
          (fun a b : ℝ => AgreeTo N (potential B Λ g N (γ a)) (potential B Λ g N (γ b)))
          (fun s hs => ?_) (fun a b c _ _ _ => AgreeTo.trans) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
        have hnone : ∀ W ∈ 𝔇.wallsAt N (γ s), W.normal ∈ (⊥ : AddSubmonoid (ex →₀ ℕ)) := by
          intro W hW
          obtain ⟨h1, h2, h3⟩ := ScatteringDiagram.mem_wallsAt.1 hW
          rcases (hu.trans hs.1).lt_or_eq with hs0 | hs0
          · rcases (hs.2.trans hv).lt_or_eq with hs1 | hs1
            · exact absurd ((hmem s).2 ⟨W, (hl.2.2 (s, W)).2 ⟨hs0, hs1, h1, h3, h2⟩⟩) (hno s hs)
            · exact absurd (hs1 ▸ Set.mem_biUnion h1 h2) hend1
          · exact absurd (hs0.symm ▸ Set.mem_biUnion h1 h2) hend0
        have hb := h.middleFactor_supported_of_wallsAt hg hwall ⊥ hnone
        filter_upwards [(hdiff.continuous.tendsto s).eventually
          (eventually_forall_mul_pos (ex := ex) N (γ s)) |>.filter_mono nhdsWithin_le_nhds]
          with w hw
        have := h.agreeTo_potential_of_nonneg hg hw fun μ hμ hμ0 hne =>
          absurd (AddSubmonoid.mem_bot.1 (hb μ hμ hne)) hμ0
        exact ⟨this.symm, this⟩
      · obtain ⟨⟨ht0, ht1⟩, W₀, hW₀, hWn⟩ := hat t ht
        obtain ⟨h1, h2, -⟩ := ScatteringDiagram.mem_wallsAt.1 hW₀
        have hIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
        exact h.exists_agreeTo_potential_jump hg hdiff (hn0 t ht)
          (hWn ▸ W₀.intPairing_eq_zero h2) (hWn ▸ htrans t hIcc W₀ h1 h2)
          (hWn ▸ (h.middleFactor_and_wallProductAt_of_notMem hg hwall (hsing t hIcc) hW₀).1)
    · rw [pathOrderedProduct_eq_eventProduct h.skew q γ hts hn0 hl.2.1 hl2,
        map_coeff_eventProduct φ q (isEventSeq_blockEvents γ hn0 l), hq]
      have hev : IsEventSeq ((blockEvents γ n ts l).map
          fun e => (e.1, PowerSeries.map φ e.2.1, e.2.2)) := by
        intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        obtain ⟨h1, h2⟩ := isEventSeq_blockEvents γ hn0 l e' he'
        refine ⟨h1, ?_⟩
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, h2, map_one]
      have hev' : IsEventSeq (ts.map (crossingEvent (scatterSeries B Λ d g) γ n)) := by
        intro e he
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        exact ⟨hn0 t ht, constantCoeff_scatterSeries hg _ _⟩
      have hcut : ∀ L, IsEventSeq L → MvPowerSeries.coeff ν (eventProduct B (qUnit ^ d) L m) =
          MvPowerSeries.coeff ν (eventProduct B (qUnit ^ d)
            (L.map fun e => (e.1, truncBelow (N + 1) e.1 e.2.1, e.2.2)) m) := fun L hL =>
        coeff_eventProduct_congr (qUnit ^ d) hL (truncBelow (N + 1))
          (fun e he => (constantCoeff_truncBelow (Nat.succ_pos _) _ _).trans (hL e he).2)
          (fun e _ j hj => by rw [coeff_truncBelow, if_pos (Nat.lt_succ_iff.2 hj)]) m le_rfl
      rw [hcut _ hev, hcut _ hev', blockEvents, List.map_map, List.map_map, List.map_map]
      refine congrArg (fun L => MvPowerSeries.coeff ν (eventProduct B (qUnit ^ d) L m))
        (List.map_congr_left fun t ht => ?_)
      obtain ⟨⟨ht0, ht1⟩, W₀, hW₀, hWn⟩ := hat t ht
      have hc := (h.middleFactor_and_wallProductAt_of_notMem hg hwall
        (hsing t ⟨ht0.le, ht1.le⟩) hW₀).2
      simp only [Function.comp_apply, crossingEvent, Prod.mk.injEq, true_and, and_true]
      ext j
      rw [coeff_truncBelow, coeff_truncBelow]
      split_ifs with hj
      · rw [PowerSeries.coeff_map, hl.prod_filter_eq ht0 ht1, ← hWn,
          hc j (hWn ▸ Nat.lt_succ_iff.1 hj)]
      · rfl
  obtain ⟨E, hE, hEν⟩ := key γ l hγ hl
  obtain ⟨E', hE', hE'ν⟩ := key γ' l' hγ' hl'
  rw [← h1, ← h0] at hE'
  refine hφ ?_
  rw [hEν, hE'ν]
  exact h.agreeTo_of_crossingComp_potential hg (γ 0) (hE.symm.trans hE') m ν le_rfl

end IsScalarCompatible

end Cluster
