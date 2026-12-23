/-
Dual discs tubed into plumbed discs at all chosen double points.
-/
import Canon.Lemmas.DiscEmbedding.Good.DualSystem
import Canon.Lemmas.DiscEmbedding.Good.TurnedDisc
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Assembly
import Canon.Lemmas.DiscEmbedding.Plumbing.Transport

/-!
# Tubing all dual discs

Let each of some pairs of plumbed discs `D` have a dual disc of a torus punctured on the second
sheet, the dual discs disjoint from one another and from `D`.  After an isotopy which slides the
punctures to the pairs, a small disc about the first point of each pair is replaced by a tube
with the dual disc at its end.  The double points of these pairs go; all new ones are double
points of single dual discs.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_tubeAll`: the new discs.
-/

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [T2Space M]
  {ι : Type*} {κ : Type*} {W : Set M} {S : DualSystem J W κ}

namespace PlumbedDiscs

/-- **Tubing.**  The new discs are the old ones away from the first points of the pairs in `P`,
everything new lies in `U` (which contains the open discs up to a
finite set `X` missing the dual fibres and the double points of `P`), and at the pair `pq` the double points of its dual disc are carried in
by `f pq`, with the sign changed by `b pq`, and by `Φ` on the core. -/
theorem exists_tubeAll [Finite ι] (D : PlumbedDiscs J M ι)
    (P : Finset ((ι × ℂ) × (ι × ℂ))) (hP : P ⊆ D.pairs) (k : P → κ)
    (δ : ∀ pq, DualDisc S (k pq)) (hW : Disjoint W D.support) {U : Set M} (hU : IsOpen U)
    (hWU : W ⊆ U) {X : Set M} (hX : X.Finite)
    (hDU : ∀ i, ∀ y ∈ ball (0 : ℂ) 1, D.toFun i (y, 0) ∈ U ∪ X)
    (hlevel : ∀ pq, (δ pq).level < 0)
    (hfib : ∀ pq : P, ∀ w : ℂ, w.re ≤ 0 →
      ∃ x ∈ ball (0 : ℂ) 1, D.toFun pq.1.2.1 (x, 0) = S.torus (k pq) (0, w))
    (hfibX : ∀ pq : P, ∀ w : ℂ, w.re ≤ 0 → S.torus (k pq) (0, w) ∉ X)
    (hpairsX : ∀ pq ∈ P, D.toFun pq.1.1 (pq.1.2, 0) ∉ X)
    (hdisj : ∀ pq pq' : P, pq ≠ pq' → Disjoint (δ pq).block (δ pq').block) :
    ∃ (D' : PlumbedDiscs J M ι) (Φ : M ≃ₘ⟮J, J⟯ M) (f : P → ℂ → ℂ) (b : P → Bool),
      D'.radius ≤ D.radius ∧
      (∃ C, IsCompact C ∧ C ⊆ U ∩ J.interior M ∧ ∀ x ∉ C, Φ x = x) ∧
      (∀ i x v, (∀ pq ∈ P, pq.1.1 = i → D.radius ≤ ‖x - pq.1.2‖) →
        D'.toFun i (x, v) = D.toFun i (x, v)) ∧
      (∀ i, ∀ x ∈ closedBall (0 : ℂ) 1,
        D'.toFun i (x, 0) = D.toFun i (x, 0) ∨ D'.toFun i (x, 0) ∈ U) ∧
      (∀ z, z ∈ D'.pairs ↔ (z ∈ D.pairs ∧ z ∉ P) ∨ ∃ pq : P, ∃ w ∈ (δ pq).disc.pairs,
        z = ((pq.1.1.1, f pq w.1.2), (pq.1.1.1, f pq w.2.2))) ∧
      (∀ z ∈ D.pairs, z ∉ P → D'.sign z = D.sign z) ∧
      (∀ pq : P, ∀ w ∈ (δ pq).disc.pairs,
        D'.sign ((pq.1.1.1, f pq w.1.2), (pq.1.1.1, f pq w.2.2)) =
          (b pq == (δ pq).disc.sign w)) ∧
      ∀ pq : P, Continuous (f pq) ∧ ∀ x : ℂ, ‖x‖ ≤ 1 → ‖f pq x - pq.1.1.2‖ < D.radius ∧
        D'.toFun pq.1.1.1 (f pq x, 0) = Φ ((δ pq).disc.toFun () (x, 0)) := by
  classical
  have hr := D.radius_pos
  -- the tori at their levels
  set R : (ι × ℂ) × (ι × ℂ) → ℂ × ℂ → M := fun pq p => if h : pq ∈ P
    then S.torus (k ⟨pq, h⟩) (p.1, ((δ ⟨pq, h⟩).level : ℂ) + p.2) else D.toFun pq.1.1 p with hRdef
  have hRP : ∀ pq : P, R pq.1 = fun p => S.torus (k pq) (p.1, ((δ pq).level : ℂ) + p.2) :=
    fun pq => by funext p; simp [hRdef]
  have hRt : ∀ pq ∈ P, IsTube J gaussLattice (R pq) := fun pq h => by
    rw [hRP ⟨pq, h⟩]
    exact (S.isTube _).translate_snd _
  have hlev : ∀ pq : P, ∀ᶠ w : ℂ in 𝓝 0, (((δ pq).level : ℂ) + w).re ≤ 0 := fun pq => by
    filter_upwards [(Complex.continuous_re.tendsto' 0 0 zero_re).eventually_lt_const
      (neg_pos.2 (hlevel pq))] with w hw
    simp only [add_re, ofReal_re]
    linarith
  have hmemW : ∀ pq : P, ∀ z w, (((δ pq).level : ℂ) + w).re ≤ 0 →
      R pq.1 (z, w) ∈ D.support → z ∈ gaussLattice := fun pq z w hw hz => by
    by_contra hl
    rw [hRP] at hz
    exact hW.notMem_of_mem_left ((S.mem_iff _ z _ hw).2 hl) hz
  -- the parallels are lower than every point of `X` on the segments over the pairs
  obtain ⟨η, hη, hseg⟩ : ∃ η > (0 : ℝ), ∀ pq ∈ P, ∀ t ∈ Ioo (0 : ℝ) η, t < D.radius →
      D.toFun pq.1.1 (pq.1.2, (t : ℂ)) ∉ X := by
    set bad := ⋃ pq ∈ (P : Set ((ι × ℂ) × (ι × ℂ))),
      {t ∈ Ioo (0 : ℝ) D.radius | D.toFun pq.1.1 (pq.1.2, (t : ℂ)) ∈ X}
    have hbad : bad.Finite := P.finite_toSet.biUnion fun pq hpq =>
      Set.Finite.of_finite_image (f := fun t : ℝ => D.toFun pq.1.1 (pq.1.2, (t : ℂ)))
        (hX.subset fun _ ⟨t, ht, he⟩ => he ▸ ht.2) fun t ht t' ht' he => by
        have hb : ∀ s ∈ Ioo (0 : ℝ) D.radius,
            (pq.1.2, (s : ℂ)) ∈ ball pq.1.2 D.radius ×ˢ ball (0 : ℂ) D.radius := fun s hs =>
          ⟨mem_ball_self hr, by simpa [abs_of_pos hs.1] using hs.2⟩
        simpa using (Prod.ext_iff.1 (injOn_box (hP hpq) (hb t ht.1) (hb t' ht'.1) he)).2
    have h0 : (0 : ℝ) ∉ bad := by simp [bad]
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 (hbad.isClosed.isOpen_compl.mem_nhds h0)
    exact ⟨η, hη, fun pq hpq t ht hr' hx => hsub (show t ∈ ball (0 : ℝ) η by
      simpa [abs_of_pos ht.1] using ht.2) (mem_biUnion hpq ⟨⟨ht.1, hr'⟩, hx⟩)⟩
  obtain ⟨h, Φ, σ, hh, hhη, hhr, hC, hΦd, -, hpar⟩ := exists_slideAll (D := D) (R := R) hP hRt
    (fun pq hpq => (hlev ⟨pq, hpq⟩).mono fun w hw => by
      obtain ⟨x, hx, he⟩ := hfib ⟨pq, hpq⟩ _ hw
      rw [hRP ⟨pq, hpq⟩]
      exact ⟨x, ball_subset_closedBall hx, he⟩)
    (fun pq hpq => (hlev ⟨pq, hpq⟩).mono fun w hw z => hmemW ⟨pq, hpq⟩ z w hw)
    (fun pq hpq => by
      obtain ⟨x, hx, he⟩ := hfib ⟨pq, hpq⟩ ((δ ⟨pq, hpq⟩).level) (hlevel ⟨pq, hpq⟩).le
      rw [hRP ⟨pq, hpq⟩]
      rintro ⟨y, hy, hye⟩
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, ← he] at hye
      rw [mem_sphere_zero_iff_norm] at hy
      rw [mem_ball_zero_iff] at hx
      rcases D.eq_imp _ _ y (mem_closedBall_zero_iff.2 hy.le) x
          (mem_closedBall_zero_iff.2 hx.le) 0 0 (by simpa) (by simpa) hye with
        ⟨-, h', -⟩ | ⟨z, hz, ⟨-, -, h', -⟩ | ⟨-, -, h', -⟩⟩
      · exact hx.ne (h' ▸ hy)
      · linarith [(D.norm_pairs z hz).1, norm_le_norm_add_norm_sub' y z.1.2]
      · linarith [(D.norm_pairs z hz).2, norm_le_norm_add_norm_sub' y z.2.2])
    (fun pq hpq pq' hpq' hne he => by
      rw [hRP ⟨pq, hpq⟩, hRP ⟨pq', hpq'⟩] at he
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at he
      exact (hdisj ⟨pq, hpq⟩ ⟨pq', hpq'⟩ fun h' => hne (congrArg Subtype.val h')).ne_of_mem
        (Or.inr ⟨0, mem_closedBall_self (δ _).holeRadius_mem.1.le, rfl⟩)
        (Or.inr ⟨0, mem_closedBall_self (δ _).holeRadius_mem.1.le, rfl⟩) he)
    hU hDU hX (fun pq hpq => by
      rw [hRP ⟨pq, hpq⟩]
      simpa using hfibX ⟨pq, hpq⟩ _ (hlevel ⟨pq, hpq⟩).le) hη
  obtain ⟨C, hC₁, hCU, hCid⟩ := id hC
  have hCint : C ⊆ J.interior M := hCU.trans inter_subset_right
  have hΦU : ∀ x ∈ U, Φ x ∈ U := fun x hx => by
    by_cases h' : Φ x ∈ C
    · exact (hCU h').1
    · rwa [← Φ.injective (hCid _ h')] at hx
  have hΦsupp : ∀ x, Φ x ∈ D.support → x ∈ D.support := fun x hx => by
    simp only [support, mem_iUnion] at hx ⊢
    exact hx.imp fun i hi => (hΦd i x).1 hi
  -- the tori and discs after the slide
  set sa : P → Bool := fun pq => (σ pq.1).1
  set sb : P → Bool := fun pq => (σ pq.1).2
  set T : P → ℂ × ℂ → M := fun pq p => Φ (R pq.1 (sheetFlip (sa pq) p.1, sheetFlip (sb pq) p.2))
  have hTt : ∀ pq, IsTube J gaussLattice (T pq) := fun pq =>
    ((hRt _ pq.2).comp_sheetFlip _ _).diffeomorph_comp Φ hCint hCid
  choose δ₁ hrad₁ hfun₁ hpairs₁ hsign₁ using fun pq : P =>
    (δ pq).disc.exists_transport Φ (fun x => apply_mem_interior Φ.injective hCint hCid) (sa pq)
      (sb pq)
  have hsupp₁ : ∀ pq, (δ₁ pq).support ⊆ Φ '' (δ pq).disc.support := fun pq x hx => by
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    refine ⟨_, mem_iUnion.2 ⟨i, sheetFlip (sa pq) y, ?_, rfl⟩, ?_⟩
    · simpa [norm_sheetFlip] using hy
    · show Φ _ = (δ₁ pq).toFun i (y, 0)
      rw [hfun₁, sheetFlip_zero]
  have hdisjD : ∀ pq, Disjoint (δ₁ pq).support D.support := fun pq => by
    rw [disjoint_left]
    intro x hx hxD
    obtain ⟨y, hy, rfl⟩ := hsupp₁ pq hx
    exact hW.notMem_of_mem_left ((δ pq).support_subset hy) (hΦsupp y hxD)
  have hhole : ∀ pq (z : ℂ), ‖z‖ ≤ (δ pq).holeRadius →
      T pq (z, 0) ∈ Φ '' (δ pq).hole ∧ (z ≠ 0 → T pq (z, 0) ∈ Φ '' W) := fun pq z hz => by
    have hz' : ‖sheetFlip (sa pq) z‖ ≤ (δ pq).holeRadius := by rwa [norm_sheetFlip]
    simp only [T, sheetFlip_zero, hRP, add_zero]
    refine ⟨mem_image_of_mem _ ⟨_, mem_closedBall_zero_iff.2 hz', rfl⟩, fun h0 =>
      mem_image_of_mem _ ((δ pq).mem_of_ne_zero hz' fun h' => h0 ?_)⟩
    simpa [sheetFlip_sheetFlip, sheetFlip_zero] using congrArg (sheetFlip (sa pq)) h'
  have hpar' : ∀ pq : P, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
      T pq p = D.toFun pq.1.1.1 (pq.1.1.2 + p.1, h + p.2) := fun pq => hpar pq.1 pq.2
  -- the tubes are thin
  have hnorm : ∀ t ∈ Icc (0 : ℝ) h, ‖(t : ℂ)‖ < D.radius := fun t ht => by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hhr
  have hbox : ∀ᶠ a in 𝓝 (0 : ℂ), ∀ pq : P, ∀ t ∈ Icc (0 : ℝ) h,
      D.toFun pq.1.1.1 (pq.1.1.2 + a, (t : ℂ)) ∈ U ∧
        ∀ pq' : P, D.toFun pq.1.1.1 (pq.1.1.2 + a, (t : ℂ)) ∉ (δ₁ pq').support := by
    refine eventually_all.2 fun pq => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hpq := hP pq.2
    have haxis : D.toFun pq.1.1.1 (pq.1.1.2 + 0, (t : ℂ)) =
        D.toFun pq.1.2.1 (pq.1.2.2 + sheetFlip (D.sign pq.1) t, 0) := by
      have := D.plumbed pq.1 hpq 0 t (by simpa) (hnorm t ht)
      rwa [sheetFlip_zero] at this
    have hn : ‖pq.1.2.2 + sheetFlip (D.sign pq.1) t‖ < 1 := (norm_add_le _ _).trans_lt (by
      rw [norm_sheetFlip]
      linarith [(D.norm_pairs _ hpq).2, hnorm t ht])
    have hK : IsClosed (⋃ pq' : P, (δ₁ pq').support) := (isCompact_iUnion fun pq' =>
      isCompact_iUnion fun _ => (isCompact_closedBall _ _).image_of_continuousOn
        (((δ₁ pq').contMDiffOn _).continuousOn.comp (by fun_prop) fun x hx =>
          ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self (δ₁ pq').radius_pos⟩)).isClosed
    have hgc : ContinuousAt (fun p : ℂ × ℝ => D.toFun pq.1.1.1 (pq.1.1.2 + p.1, (p.2 : ℂ)))
        (0, t) := by
      refine ContinuousAt.comp (g := D.toFun pq.1.1.1) ?_ (by fun_prop)
      refine (D.contMDiffOn _).continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ?_)
      exact ⟨mem_ball_zero_iff.2 (by simp only [add_zero]; linarith [(D.norm_pairs _ hpq).1]),
        mem_ball_zero_iff.2 (hnorm t ht)⟩
    have htX : D.toFun pq.1.1.1 (pq.1.1.2 + 0, (t : ℂ)) ∉ X := by
      rw [add_zero]
      rcases ht.1.eq_or_lt with rfl | htp
      · simpa using hpairsX _ pq.2
      · exact hseg _ pq.2 t ⟨htp, ht.2.trans_lt hhη⟩ (ht.2.trans_lt hhr)
    have htU : D.toFun pq.1.1.1 (pq.1.1.2 + 0, (t : ℂ)) ∈ U := by
      rw [haxis] at htX ⊢
      exact (hDU _ _ (mem_ball_zero_iff.2 hn)).resolve_right htX
    filter_upwards [hgc.eventually ((hU.inter hK.isOpen_compl).eventually_mem (show _ ∈ _ from
      ⟨htU, fun hx => by
        obtain ⟨pq', hx⟩ := mem_iUnion.1 hx
        simp only at hx
        rw [haxis] at hx
        exact (hdisjD pq').notMem_of_mem_left hx
          (mem_iUnion.2 ⟨_, _, mem_closedBall_zero_iff.2 hn.le, rfl⟩)⟩))] with p hp
    exact ⟨hp.1, fun pq' h' => hp.2 (mem_iUnion.2 ⟨pq', h'⟩)⟩
  have htube : ∀ᶠ a in 𝓝 (0 : ℂ), ∀ pq pq' : P, ∀ z : ℂ, ∀ t ∈ Icc 0 h,
      T pq (z, 0) = D.toFun pq'.1.1.1 (pq'.1.1.2 + a, (t : ℂ)) →
        pq.1 = pq'.1 ∧ t = h ∧ ∃ l ∈ gaussLattice, z - l = a :=
    eventually_all.2 fun pq => eventually_all.2 fun pq' =>
      eventually_torus_mem_tube hh hhr (hTt pq) (fun z hz => (sheetFlip_mem_gaussLattice_iff _ z).1
        (hmemW pq _ _ (by simpa [sheetFlip_zero] using (hlevel pq).le) (hΦsupp _ hz)))
        (hP pq.2) (hP pq'.2) (hpar' pq)
  -- one radius for all tubes
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 (hbox.and htube)
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hpar')
  obtain ⟨r₀, hr₀, hr₀c, hr₀h⟩ := Plumbing.exists_radius_le (fun pq : P => (δ pq).holeRadius)
    (fun pq => (δ pq).holeRadius_mem.1)
    (lt_min (lt_min hε₁ hε₂) (lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 4)))
  set r := r₀ / 2 with hrdef
  simp only [le_min_iff] at hr₀c
  have hr0 : 0 < r := half_pos hr₀
  have hrD : 2 * r < D.radius := by linarith [hr₀c.2.1]
  have hsmall : ∀ a : ℂ, ‖a‖ ≤ r → dist a 0 < ε₁ := fun a ha => by
    rw [dist_zero_right]
    linarith [hr₀c.1.1]
  have hmiss : ∀ (pq pq' : P) (a : ℂ) (t : ℝ), t ∈ Icc 0 h → ‖a‖ ≤ r →
      ∀ z : ℂ, ‖z‖ < (δ pq').holeRadius →
      T pq' (z, 0) = D.toFun pq.1.1.1 (pq.1.1.2 + a, (t : ℂ)) → pq' = pq ∧ t = h ∧ z = a := by
    intro pq pq' a t ht ha z hz he
    obtain ⟨e1, e2, l, hl, e3⟩ := (h1 (hsmall a ha)).2 pq' pq z t ht he
    refine ⟨Subtype.ext e1, e2, ?_⟩
    have hl0 : l = 0 := eq_zero_of_mem_gaussLattice hl (by
      rw [show l = z - a by rw [← e3]; ring]
      exact (norm_sub_le _ _).trans_lt (by linarith [(δ pq').holeRadius_mem.2, hr₀c.2.2]))
    rwa [hl0, sub_zero] at e3
  -- the turned discs
  have hgerm₁ : ∀ pq : P, ∃ r' < (1 : ℝ), ∀ x v : ℂ, r' < ‖x‖ → ‖x‖ < 2 → ‖v‖ < (δ₁ pq).radius →
      (δ₁ pq).toFun () (x, v) = T pq ((δ pq).holeRadius / x, v) := fun pq => by
    obtain ⟨r', hr', hg⟩ := (δ pq).germ
    refine ⟨r', hr', fun x v h1 h2 h3 => ?_⟩
    rw [hfun₁, hg _ _ (by rwa [norm_sheetFlip]) (by rwa [norm_sheetFlip])
      (by rw [norm_sheetFlip]; rwa [hrad₁] at h3)]
    simp only [T, hRP]
    cases sa pq <;> simp [sheetFlip]
  choose r' hr' hgerm using hgerm₁
  have hturn : ∀ pq : P, _ := fun pq => exists_turnedDisc D (hP pq.2) hh hhr (hTt pq) (ε := ε₂)
    (fun p h₁ h₂ => h2 (by rw [dist_zero_right, Prod.norm_def]; exact max_lt h₁ h₂) pq) (δ₁ pq)
    (δ pq).holeRadius_mem (hr' pq) (hgerm pq)
    (fun z hz hx => by
      obtain ⟨y, hy, he⟩ := hsupp₁ pq hx
      simp only [T, sheetFlip_zero, hRP, add_zero] at he
      exact (δ pq).torus_mem _ (by rwa [norm_sheetFlip]) (Φ.injective he ▸ hy))
    hr0 (by linarith [hr₀h pq]) (by linarith [hr₀c.1.2]) hrD
    fun a t ht ha => ⟨((h1 (hsmall a ha)).1 pq t ht).2 pq,
      fun z hz he => (hmiss pq pq a t ht ha z hz he).2⟩
  choose δ₂ l hl hl1 houter hinner hpairs₂ hsign₂ hcore using hturn
  -- what each pair adds
  set N : P → Set M := fun pq => Φ '' (δ pq).disc.support ∪
    (fun z => T pq (z, 0)) '' (ball 0 (δ pq).holeRadius \ {0}) ∪
    (fun p : ℂ × ℝ => D.toFun pq.1.1.1 (pq.1.1.2 + p.1, (p.2 : ℂ))) ''
      ((closedBall 0 r \ {0}) ×ˢ Ioc 0 h)
  have hcoreN : ∀ pq y, ‖y‖ < Real.exp 1 / 4 → (δ₂ pq).toFun () (y, 0) ∈ N pq := fun pq y hy => by
    rcases hcore pq y hy with h' | ⟨z, hz0, hz, he⟩ | ⟨a, t, ht, ha0, ha, he⟩
    · exact Or.inl (Or.inl (hsupp₁ pq h'))
    · exact Or.inl (Or.inr ⟨z, ⟨mem_ball_zero_iff.2 hz, hz0⟩, he.symm⟩)
    · exact Or.inr ⟨(a, t), ⟨⟨mem_closedBall_zero_iff.2 ha, ha0⟩, ht⟩, he.symm⟩
  have hblock : ∀ pq, Φ '' (δ pq).disc.support ∪
      (fun z => T pq (z, 0)) '' (ball 0 (δ pq).holeRadius \ {0}) ⊆ Φ '' (δ pq).block := fun pq =>
    union_subset (image_mono subset_union_left) (by
      rintro _ ⟨z, hz, rfl⟩
      exact image_mono subset_union_right (hhole pq z (mem_ball_zero_iff.1 hz.1).le).1)
  have hNU : ∀ pq, N pq ⊆ U := by
    rintro pq x ((⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨⟨a, t⟩, ⟨⟨ha, -⟩, ht⟩, rfl⟩)
    · exact hΦU _ (hWU ((δ pq).support_subset hy))
    · obtain ⟨y, hy, he⟩ := (hhole pq z (mem_ball_zero_iff.1 hz.1).le).2 hz.2
      show T pq (z, 0) ∈ U
      rw [← he]
      exact hΦU y (hWU hy)
    · exact ((h1 (hsmall a (mem_closedBall_zero_iff.1 ha))).1 pq t (Ioc_subset_Icc_self ht)).1
  have hND : ∀ pq, Disjoint (N pq) D.support := fun pq => by
    rw [disjoint_left]
    rintro x ((⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨⟨a, t⟩, ⟨⟨ha, ha0⟩, ht⟩, rfl⟩) hxD
    · exact hW.notMem_of_mem_left ((δ pq).support_subset hy) (hΦsupp y hxD)
    · obtain ⟨y, hy, he⟩ := (hhole pq z (mem_ball_zero_iff.1 hz.1).le).2 hz.2
      exact hW.notMem_of_mem_left hy (hΦsupp y (he ▸ hxD))
    · exact box_notMem_support (hP pq.2) ((mem_closedBall_zero_iff.1 ha).trans_lt (by linarith))
        (hnorm t (Ioc_subset_Icc_self ht)) ha0 (by simpa using ht.1.ne') hxD
  have hNN : ∀ pq pq', pq ≠ pq' → Disjoint (N pq) (N pq') := by
    intro pq pq' hne
    have htb : ∀ pq pq' : P, pq' ≠ pq → Disjoint (Φ '' (δ pq').disc.support ∪
        (fun z => T pq' (z, 0)) '' (ball 0 (δ pq').holeRadius \ {0}))
        ((fun p : ℂ × ℝ => D.toFun pq.1.1.1 (pq.1.1.2 + p.1, (p.2 : ℂ))) ''
          ((closedBall 0 r \ {0}) ×ˢ Ioc 0 h)) := fun pq pq' hne => by
      rw [disjoint_right]
      rintro _ ⟨⟨a, t⟩, ⟨⟨ha, -⟩, ht⟩, rfl⟩ (⟨y, hy, he⟩ | ⟨z, hz, he⟩)
      · refine ((h1 (hsmall a (mem_closedBall_zero_iff.1 ha))).1 pq t
          (Ioc_subset_Icc_self ht)).2 pq' ?_
        simp only at he
        rw [← he]
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨i, sheetFlip (sa pq') x, by simpa [norm_sheetFlip] using hx, by
          simp [hfun₁, sheetFlip_zero, sheetFlip_sheetFlip]⟩
      · exact hne (hmiss pq pq' a t (Ioc_subset_Icc_self ht) (mem_closedBall_zero_iff.1 ha) z
          (mem_ball_zero_iff.1 hz.1) he).1
    refine Disjoint.union_left (Disjoint.union_right ?_ (htb pq' pq hne))
      (Disjoint.union_right (htb pq pq' hne.symm).symm ?_)
    · exact ((disjoint_image_iff Φ.injective).2 (hdisj pq pq' hne)).mono (hblock pq) (hblock pq')
    · rw [disjoint_left]
      rintro _ ⟨⟨a, t⟩, ⟨⟨ha, -⟩, ht⟩, rfl⟩ ⟨⟨a', t'⟩, ⟨⟨ha', -⟩, ht'⟩, he⟩
      exact box_ne_box (hP pq'.2) (hP pq.2) (fun h' => hne (Subtype.ext h').symm)
        ((mem_closedBall_zero_iff.1 ha').trans_lt (by linarith))
        (hnorm t' (Ioc_subset_Icc_self ht')) ((mem_closedBall_zero_iff.1 ha).trans_lt (by linarith))
        (hnorm t (Ioc_subset_Icc_self ht)) he
  -- the swaps, one after another
  have hfar : ∀ pq pq' : P, pq ≠ pq' → pq.1.1.1 = pq'.1.1.1 →
      2 * D.radius < ‖pq.1.1.2 - pq'.1.1.2‖ := fun pq pq' hne hi =>
    (D.separated _ (hP pq.2) _ (hP pq'.2)).1 hi fun h' => hne (Subtype.ext h')
  suffices key : ∀ s : Finset P, ∃ D' : PlumbedDiscs J M ι, D'.radius ≤ D.radius ∧
      (∀ i x v, (∀ pq ∈ s, pq.1.1.1 = i → r ≤ ‖x - pq.1.1.2‖) →
        D'.toFun i (x, v) = D.toFun i (x, v)) ∧
      (∀ pq ∈ s, ∀ x v : ℂ, ‖x - pq.1.1.2‖ < r →
        D'.toFun pq.1.1.1 (x, v) = (δ₂ pq).toFun () (r⁻¹ • (x - pq.1.1.2), r⁻¹ • v)) ∧
      (∀ z, z ∈ D'.pairs ↔ (z ∈ D.pairs ∧ ∀ pq ∈ s, pq.1 ≠ z) ∨
        ∃ pq ∈ s, ∃ w ∈ (δ₂ pq).pairs,
          z = ((pq.1.1.1, pq.1.1.2 + r • w.1.2), (pq.1.1.1, pq.1.1.2 + r • w.2.2))) ∧
      (∀ z ∈ D.pairs, (∀ pq ∈ s, pq.1 ≠ z) → D'.sign z = D.sign z) ∧
      ∀ pq ∈ s, ∀ w ∈ (δ₂ pq).pairs,
        D'.sign ((pq.1.1.1, pq.1.1.2 + r • w.1.2), (pq.1.1.1, pq.1.1.2 + r • w.2.2)) =
          (δ₂ pq).sign w by
    obtain ⟨D', hrad, hout, hin, hpairs, hs₁, hs₂⟩ := key Finset.univ
    set f : P → ℂ → ℂ := fun pq x =>
      pq.1.1.2 + r • l pq • (starRingEnd ℂ) (sheetFlip (sa pq) x)
    have hmem : ∀ pq : P, ∀ w ∈ (δ pq).disc.pairs,
        (((), l pq • (starRingEnd ℂ) (sheetFlip (sa pq) w.1.2)),
          ((), l pq • (starRingEnd ℂ) (sheetFlip (sa pq) w.2.2))) ∈ (δ₂ pq).pairs :=
      fun pq w hw => (hpairs₂ pq _).2 ⟨_, (hpairs₁ pq _).2 ⟨w, hw, rfl⟩, rfl⟩
    have hall : ∀ z, (∀ pq ∈ (Finset.univ : Finset P), pq.1 ≠ z) ↔ z ∉ P := fun z =>
      ⟨fun h hz => h ⟨z, hz⟩ (Finset.mem_univ _) rfl, fun h pq _ he => h (he ▸ pq.2)⟩
    refine ⟨D', Φ, f, fun pq => sa pq == sb pq, hrad, hC, fun i x v hx => ?_, fun i x hx => ?_,
      fun z => ?_, fun z hz hzP => hs₁ z hz ((hall z).2 hzP), fun pq w hw => ?_, fun pq => ?_⟩
    · exact hout i x v fun pq _ hi => le_trans (by linarith) (hx pq.1 pq.2 hi)
    · by_cases hc : ∀ pq ∈ (Finset.univ : Finset P), pq.1.1.1 = i → r ≤ ‖x - pq.1.1.2‖
      · exact Or.inl (hout i x 0 hc)
      push Not at hc
      obtain ⟨pq, hs, rfl, hxp⟩ := hc
      rw [hin pq hs x 0 hxp, smul_zero]
      rcases lt_or_ge ‖r⁻¹ • (x - pq.1.1.2)‖ (Real.exp 1 / 4) with h' | h'
      · exact Or.inr (hNU pq (hcoreN pq _ h'))
      · left
        rw [houter pq _ 0 h', smul_zero, smul_inv_smul₀ hr0.ne', add_sub_cancel]
    · rw [hpairs, hall]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨pq, -, w, hw, rfl⟩
        obtain ⟨w₁, hw₁, rfl⟩ := (hpairs₂ pq w).1 hw
        obtain ⟨w₀, hw₀, rfl⟩ := (hpairs₁ pq w₁).1 hw₁
        exact ⟨pq, w₀, hw₀, rfl⟩
      · rintro ⟨pq, w, hw, rfl⟩
        exact ⟨pq, Finset.mem_univ _, _, hmem pq w hw, rfl⟩
    · rw [hs₂ pq (Finset.mem_univ _) _ (hmem pq w hw),
        hsign₂ pq _ ((hpairs₁ pq _).2 ⟨w, hw, rfl⟩)]
      exact hsign₁ pq w hw
    · have hc : Continuous (f pq) := by
        simp only [f]
        exact continuous_const.add ((((Complex.continuous_conj.comp
          (Plumbing.continuous_flip _)).const_smul (l pq))).const_smul r)
      refine ⟨hc, fun x hx => ?_⟩
      have hlt : ‖f pq x - pq.1.1.2‖ < r := by
        rw [add_sub_cancel_left, norm_smul, norm_smul, Complex.norm_conj, norm_sheetFlip,
          Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (hl pq).le]
        calc r * (l pq * ‖x‖) ≤ r * l pq := by
              gcongr
              exact mul_le_of_le_one_right (hl pq).le hx
          _ < r := mul_lt_of_lt_one_right hr0 (hl1 pq)
      refine ⟨hlt.trans (by linarith), ?_⟩
      rw [hin pq (Finset.mem_univ _) _ 0 hlt, smul_zero, add_sub_cancel_left,
        inv_smul_smul₀ hr0.ne', hinner pq _ (by rwa [norm_sheetFlip]), hfun₁, sheetFlip_sheetFlip,
        sheetFlip_zero]
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨D, le_rfl, fun _ _ _ _ => rfl, by simp, fun z => by simp, fun _ _ _ => rfl,
      by simp⟩
  | @insert q s hq ih =>
    obtain ⟨D₀, hrad₀, hout₀, hin₀, hpairs₀, hs₀, hsn₀⟩ := ih
    have hqD := hP q.2
    set p := q.1.1.2
    have hpn := (D.norm_pairs _ hqD).1
    have hkeep : ∀ y v : ℂ, ‖y‖ ≤ 2 →
        D₀.toFun q.1.1.1 (p + r • y, r • v) = D.toFun q.1.1.1 (p + r • y, r • v) :=
      fun y v hy => hout₀ _ _ _ fun pq hpq hi => by
        have h3 := hfar pq q (ne_of_mem_of_not_mem hpq hq) hi
        have h4 := norm_sub_le_norm_sub_add_norm_sub pq.1.1.2 (p + r • y) p
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le,
          norm_sub_rev pq.1.1.2 (p + r • y)] at h4
        nlinarith
    have hnear : ∀ pq ∈ s, pq.1.1.1 = q.1.1.1 → ∀ a : ℂ, ‖a‖ ≤ 1 →
        r < ‖pq.1.1.2 + r • a - p‖ := fun pq hpq hi a ha => by
      have h3 := hfar pq q (ne_of_mem_of_not_mem hpq hq) hi
      have h4 := norm_sub_le_norm_sub_add_norm_sub pq.1.1.2 (pq.1.1.2 + r • a) p
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr0.le] at h4
      nlinarith
    have hsupp₀ : D₀.support ⊆ D.support ∪ ⋃ pq ∈ s, N pq := by
      intro x hx
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
      by_cases hc : ∀ pq ∈ s, pq.1.1.1 = i → r ≤ ‖y - pq.1.1.2‖
      · exact Or.inl (mem_iUnion.2 ⟨i, y, hy, (hout₀ i y 0 hc).symm⟩)
      push Not at hc
      obtain ⟨pq, hs, rfl, hyp⟩ := hc
      simp only [hin₀ pq hs y 0 hyp, smul_zero]
      rcases lt_or_ge ‖r⁻¹ • (y - pq.1.1.2)‖ (Real.exp 1 / 4) with h' | h'
      · exact Or.inr (mem_biUnion hs (hcoreN pq _ h'))
      · rw [houter pq _ 0 h', smul_zero, smul_inv_smul₀ hr0.ne', add_sub_cancel]
        exact Or.inl (mem_iUnion.2 ⟨_, y, hy, rfl⟩)
    refine Exists.elim (exists_discSwap D₀ (δ₂ q) q.1.1.1 p hr0 (by linarith)
      (a := Real.exp 1 / 4) (by positivity) (by linarith [Real.exp_one_lt_d9])
      ⟨1, one_pos, fun y v hy hy' _ => by rw [houter q y v hy, hkeep y v (by linarith)]⟩
      (fun z hz => ?hsep) (fun x hx hxD => ?hm)) fun D' ⟨hrad, hoth, hout, hin, hpairs, hsg, hsg',
        _⟩ => ?main
    case hsep =>
      rcases (hpairs₀ z).1 hz with ⟨hzD, -⟩ | ⟨pq, hpq, w, hw, rfl⟩
      · obtain ⟨h3, -, h5⟩ := D.separated q.1 hqD z hzD
        by_cases hqz : q.1 = z
        · subst hqz
          refine ⟨fun _ => Or.inl rfl, fun hi => Or.inr ?_⟩
          have := h5 hi.symm
          rw [norm_sub_rev]
          linarith
        refine ⟨fun hi => Or.inr ?_, fun hi => Or.inr ?_⟩
        · have := h3 hi.symm hqz
          rw [norm_sub_rev]
          linarith
        · have := h5 hi.symm
          rw [norm_sub_rev]
          linarith
      · obtain ⟨h3, h4⟩ := (δ₂ pq).norm_pairs w hw
        exact ⟨fun hi => Or.inr (hnear pq hpq hi _ (by linarith [(δ₂ pq).radius_pos])),
          fun hi => Or.inr (hnear pq hpq hi _ (by linarith [(δ₂ pq).radius_pos]))⟩
    case hm =>
      rcases hsupp₀ hxD with h' | h'
      · exact (hND q).notMem_of_mem_left (hcoreN q x hx) h'
      · obtain ⟨pq, hpq, h'⟩ := mem_iUnion₂.1 h'
        exact (hNN pq q (ne_of_mem_of_not_mem hpq hq)).notMem_of_mem_left h' (hcoreN q x hx)
    case main =>
    -- on the first point of `q` only the pair `q` sits
    have hfirst : ∀ z ∈ D.pairs, q.1 ≠ z → z.1 ≠ q.1.1 ∧ z.2 ≠ q.1.1 := fun z hz hne => by
      obtain ⟨h3, -, h5⟩ := D.separated q.1 hqD z hz
      refine ⟨fun he => ?_, fun he => ?_⟩
      · have := h3 (by rw [he]) hne
        rw [he, sub_self, norm_zero] at this
        linarith
      · have := h5 (by rw [he])
        rw [he, sub_self, norm_zero] at this
        linarith
    refine ⟨D', hrad.trans hrad₀, fun i x v hx => ?_, fun pq hpq x v hxp => ?_, fun z => ?_,
      fun z hz hzs => ?_, fun pq hpq w hw => ?_⟩
    · rw [Finset.forall_mem_insert] at hx
      rcases eq_or_ne i q.1.1.1 with rfl | hi
      · rw [hout x v (hx.1 rfl), hout₀ _ x v hx.2]
      · rw [hoth i hi, hout₀ i x v hx.2]
    · rcases Finset.mem_insert.1 hpq with rfl | hpq
      · exact hin x v hxp
      · rcases eq_or_ne pq.1.1.1 q.1.1.1 with hi | hi
        · have h3 := hfar pq q (ne_of_mem_of_not_mem hpq hq) hi
          have h4 := norm_sub_le_norm_sub_add_norm_sub pq.1.1.2 x p
          rw [norm_sub_rev pq.1.1.2 x] at h4
          rw [hi, hout x v (by linarith), ← hi, hin₀ pq hpq x v hxp]
        · rw [hoth _ hi, hin₀ pq hpq x v hxp]
    · rw [hpairs, hpairs₀]
      simp only [Finset.forall_mem_insert, Finset.exists_mem_insert]
      constructor
      · rintro (⟨⟨hzD, hzs⟩ | hnew, h1', -⟩ | hw)
        · exact Or.inl ⟨hzD, fun he => h1' (he ▸ rfl), hzs⟩
        · exact Or.inr (Or.inr hnew)
        · exact Or.inr (Or.inl hw)
      · rintro (⟨hzD, hzq, hzs⟩ | hw | ⟨pq, hpq, w, hw, rfl⟩)
        · exact Or.inl ⟨Or.inl ⟨hzD, hzs⟩, hfirst z hzD hzq⟩
        · exact Or.inr hw
        · refine Or.inl ⟨Or.inr ⟨pq, hpq, w, hw, rfl⟩, fun he => ?_, fun he => ?_⟩ <;>
            obtain ⟨hi, he⟩ := Prod.ext_iff.1 he <;> dsimp only at hi he
          · have := hnear pq hpq hi w.1.2 (by linarith [((δ₂ pq).norm_pairs w hw).1,
              (δ₂ pq).radius_pos])
            rw [he, sub_self, norm_zero] at this
            linarith
          · have := hnear pq hpq hi w.2.2 (by linarith [((δ₂ pq).norm_pairs w hw).2,
              (δ₂ pq).radius_pos])
            rw [he, sub_self, norm_zero] at this
            linarith
    · rw [Finset.forall_mem_insert] at hzs
      rw [hsg z ((hpairs₀ z).2 (Or.inl ⟨hz, hzs.2⟩)) (hfirst z hz hzs.1).1 (hfirst z hz hzs.1).2,
        hs₀ z hz hzs.2]
    · rcases Finset.mem_insert.1 hpq with rfl | hpq
      · exact hsg' w hw
      · rw [hsg _ ((hpairs₀ _).2 (Or.inr ⟨pq, hpq, w, hw, rfl⟩)) ?_ ?_, hsn₀ pq hpq w hw] <;>
          intro he <;> obtain ⟨hi, he⟩ := Prod.ext_iff.1 he <;> dsimp only at hi he
        · have := hnear pq hpq hi w.1.2 (by linarith [((δ₂ pq).norm_pairs w hw).1,
            (δ₂ pq).radius_pos])
          rw [he, sub_self, norm_zero] at this
          linarith
        · have := hnear pq hpq hi w.2.2 (by linarith [((δ₂ pq).norm_pairs w hw).2,
            (δ₂ pq).radius_pos])
          rw [he, sub_self, norm_zero] at this
          linarith

end PlumbedDiscs

end DiscEmbedding
