/-
The times at which a disc passes the centre of the coordinate of a free pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeDomain
import Canon.Lemmas.FloerAnalysis.LINK.FreeNeckModel
import Canon.Lemmas.FloerAnalysis.LINK.FreeQuadrant
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.RegularPoint
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.CrossingPoints
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PointEnergy
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# The crossings of a disc at a place for a free pair

A disc of index at most one meets the divisor of the centre at tuples with one point there, near
which that point moves holomorphically, and at as many times as the multiplicity.  If one of these
zeros were multiple, some nearby point of the same region would be met once more than its
multiplicity allows, so all are simple.

## Main results

* `FloerAnalysis.Link.exists_eq_near_of_deriv_eq_zero`: two nearby preimages of one value.
* `FloerAnalysis.Link.FreeSetup.exists_disc_crossings`: the crossings.
* `FloerAnalysis.Link.FreeSetup.exists_crossing_times`: the crossings on the quadrant.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- Near a zero of the derivative a holomorphic function takes some value twice. -/
theorem exists_eq_near_of_deriv_eq_zero {g : ℂ → ℂ} {p : ℂ} (hg : AnalyticAt ℂ g p)
    (hd : deriv g p = 0) {Q : Set ℂ} (hQ : Q ∈ 𝓝 p) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ g a = g b := by
  obtain ⟨U, hUsub, hUo, hpU⟩ := _root_.mem_nhds_iff.1
    (inter_mem hQ hg.eventually_analyticAt)
  by_contra hne
  push Not at hne
  refine StableMappingClass.Moduli.deriv_ne_zero_of_injOn hUo
    (fun z hz => (hUsub hz).2.differentiableAt.differentiableWithinAt) (fun a ha b hb hab => ?_)
    hpU hd
  by_contra h
  exact hne a (hUsub ha).1 b (hUsub hb).1 h hab

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}

/-- A point of the coordinate is met in the open disc at finitely many times, no more than the
multiplicity of the class at the centre. -/
theorem FreeSetup.finite_and_ncard_le (S : FreeSetup P A J j₀) {x y : P.D.Generator}
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1} {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (S.coord.point 0) φ n)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 y.1 φ)
    {q : P.D.Surface} (hq : q ∈ (S.coord.coord 0).source) :
    {w ∈ ball (0 : ℂ) 1 | q ∈ points (diskExtension u w)}.Finite ∧
      ({w ∈ ball (0 : ℂ) 1 | q ∈ points (diskExtension u w)}.ncard : ℤ) ≤ n := by
  obtain ⟨-, ⟨-, -, hV, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hoff := source_subset_offCurves S.disjoint hq
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hoff
  have hqn : IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) q φ n := by
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have hsame : f q = f (S.coord.point 0) :=
      hf.eq_of_mem_connectedComponentIn (fun i => (P.D.isClosed_circles i).1)
        (fun i => (P.D.isClosed_circles i).2)
        (source_subset_offCurves S.disjoint (S.coord.point_mem 0))
        ((isPreconnected_source S.target).subset_connectedComponentIn (S.coord.point_mem 0)
          (source_subset_offCurves S.disjoint) hq)
    rw [(hf _ (source_subset_offCurves S.disjoint (S.coord.point_mem 0)) _).1 hn, ← hsame]
    exact (hf q hoff _).2 rfl
  obtain ⟨hfin, hle⟩ := Bubble.finite_and_ncard_preimage_le hV hqa hqb
    (fun t ⟨j, hj⟩ => S.mem_nearDiagonal _ ⟨q, mem_points_mk.2 ⟨j, hj⟩, hq⟩) hqn hu.2.1 hu.2.2.1
    (.of_mem_moduliSpace (fun s hs => S.good.1.2.1 s hs) hu)
  rw [Bubble.ncard_setOf_mem_points_stripForm] at hle
  refine ⟨(hfin.image fun z => stripMap (Complex.equivRealProdCLM.symm z)).subset ?_, hle⟩
  rintro w ⟨hwb, hwq⟩
  have hw := mem_ball_zero_iff.1 hwb
  have hFw : stripMap (Complex.equivRealProdCLM.symm
      (Complex.equivRealProdCLM (stripInv w))) = w := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact HeegaardFloer.stripMap_stripInv hw
  refine ⟨_, ⟨⟨⟨HeegaardFloer.re_stripInv_pos hw, HeegaardFloer.re_stripInv_lt_one hw⟩,
    mem_univ _⟩, ?_⟩, hFw⟩
  rw [StripDisc.stripForm_eq, hFw]
  exact hwq

open Classical in
/-- **The crossings of a disc.**  The centre is met at as many times as the multiplicity, all in
the open disc, and near each time exactly one point is in the disc of radius three, its coordinate
a holomorphic function with a simple zero there. -/
theorem FreeSetup.exists_disc_crossings (S : FreeSetup P A J j₀) {x y : P.D.Generator}
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ) (hμ1 : μ ≤ 1)
    (hn : IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (S.coord.point 0) φ n)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 y.1 φ) (hne : ∃ z z', u z ≠ u z') :
    ∃ F : Finset ℂ, (F.card : ℤ) = n ∧
      (∀ w ∈ closedBall (0 : ℂ) 1,
        S.coord.point 0 ∈ points (diskExtension u w) ↔ w ∈ F) ∧
      (∀ w ∈ F, w ∈ ball (0 : ℂ) 1) ∧
      ∀ w ∈ F, ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ g w = 0 ∧ deriv g w ≠ 0 ∧
        ∀ᶠ z in 𝓝 w, ∃ a, (points (diskExtension u z)).filter (· ∈ coordDisc S.coord 3) = {a} ∧
          S.coord.coord 0 a = g z := by
  set c₀ := S.coord.point 0
  set e := S.coord.coord 0
  have hs₀ : c₀ ∈ e.source := S.coord.point_mem 0
  have he₀ : e c₀ = 0 := S.coord.coord_point 0
  obtain ⟨hcross, hcount⟩ := S.mem_crossings x y φ μ n hμ hμ1 hn u hu hne
  replace hcount : ({w ∈ ball (0 : ℂ) 1 | c₀ ∈ points (diskExtension u w)}.ncard : ℤ) = n := by
    rw [← hcount, Bubble.ncard_setOf_mem_points_stripForm]
  obtain ⟨hfin, -⟩ := S.finite_and_ncard_le hn hu hs₀
  have hball : ∀ w ∈ closedBall (0 : ℂ) 1,
      c₀ ∈ points (diskExtension u w) → w ∈ ball (0 : ℂ) 1 := by
    refine fun w hw hp => FloerAnalysis.mem_ball_of_mem_points (a := range ∘ P.D.lower)
      (b := range ∘ P.D.upper) hu.2.1 ?_ hw hp
    have h := notMem_of_mem_offCurves (source_subset_offCurves S.disjoint hs₀)
    simpa only [mem_iUnion, mem_union, not_exists, not_or] using fun i => ⟨h.1 i, h.2 i⟩
  have hhol : Bubble.IsHolomorphicIn A.nearDiagonal u :=
    .of_mem_moduliSpace (fun s hs => S.good.1.2.1 s hs) hu
  have hD3 := Stab.isClosed_closedDisc_of_target S.coord S.target (show (3 : ℝ) < 4 by norm_num)
  -- near a crossing one point moves in the disc
  have hloc : ∀ w ∈ {w ∈ ball (0 : ℂ) 1 | c₀ ∈ points (diskExtension u w)},
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ g w = 0 ∧
      ∀ᶠ z in 𝓝 w, ∃ a,
        (points (diskExtension u z)).filter (· ∈ coordDisc S.coord 3) = {a} ∧ e a = g z := by
    rintro w ⟨hwb, hwp⟩
    have hw1 := mem_ball_zero_iff.1 hwb
    have hξ : diskExtension u w ∈ S.crossings := by
      have hform : stripForm u (Complex.equivRealProdCLM (stripInv w)) = diskExtension u w := by
        rw [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply,
          HeegaardFloer.stripMap_stripInv hw1]
      rw [← hform] at hwp ⊢
      exact hcross _ ⟨⟨(re_stripInv_pos hw1).le, (re_stripInv_lt_one hw1).le⟩, mem_univ _⟩ hwp
    obtain ⟨-, hnd, honly⟩ := S.points_crossing _ hξ
    obtain ⟨W, Q, hwW, hQ⟩ := exists_isLocalLift isOpen_ball hhol.contMDiffOn hwb hnd
    obtain ⟨hmk, hinj, hmd, -⟩ := hQ.2 w hwW
    obtain ⟨i, hi⟩ := mem_points_mk.1
      (show c₀ ∈ points (SymmetricProductSpace.mk (Q w)) by rw [hmk]; exact hwp)
    have hin : ∀ᶠ z in 𝓝 w, z ∈ W ∧ z ∈ ball (0 : ℂ) 1 ∧ Q z i ∈ coordDisc S.coord 3 ∧
        ∀ j, j ≠ i → Q z j ∉ coordDisc S.coord 3 := by
      refine (hQ.1.eventually_mem hwW).and ((isOpen_ball.eventually_mem hwb).and
        (((hmd i).continuousAt.eventually ((isOpen_coordDisc S.coord 3).mem_nhds ?_)).and
          (eventually_all.2 fun j => ?_)))
      · show Q w i ∈ coordDisc S.coord 3
        rw [hi]
        exact ⟨hs₀, by simp [e, he₀]⟩
      · by_cases hj : j = i
        · exact Eventually.of_forall fun _ h => absurd hj h
        have hout : Q w j ∉ e.source := fun hs =>
          hj (hinj ((honly _ (hmk ▸ mem_points_mk.2 ⟨j, rfl⟩) hs).trans hi.symm))
        filter_upwards [(hmd j).continuousAt.eventually
          (hD3.isOpen_compl.mem_nhds fun h => hout h.1)] with z hz _ h'
        exact hz ⟨h'.1, ball_subset_closedBall h'.2⟩
    refine ⟨fun z => e (Q z i), ?_, (congrArg e hi).trans he₀, ?_⟩
    · rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [hin] with z ⟨hzW, hzb, hzi, _⟩
      refine hQ.differentiableAt_chart hzW (hhol.equation z hzb ?_) i (S.coord.coord_mem 0) hzi.1
      exact S.mem_nearDiagonal _ ⟨Q z i, (hQ.2 z hzW).1 ▸ mem_points_mk.2 ⟨i, rfl⟩, hzi.1⟩
    · filter_upwards [hin] with z ⟨hzW, _, hzi, hzj⟩
      refine ⟨Q z i, ?_, rfl⟩
      rw [← (hQ.2 z hzW).1, points_mk, ← Fin.univ_val_map, Multiset.filter_map,
        ← Finset.filter_val]
      rw [show Finset.univ.filter ((· ∈ coordDisc S.coord 3) ∘ Q z) = {i} from
        Finset.ext fun j => by
          simp only [Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          exact ⟨fun h => by_contra fun hne => hzj j hne h, fun h => h ▸ hzi⟩]
      rfl
  choose! g hga hg0 hgev using hloc
  refine ⟨hfin.toFinset, ?_, fun w hw => ?_, fun w hw => (hfin.mem_toFinset.1 hw).1,
    fun w hw => ?_⟩
  · rw [← ncard_eq_toFinset_card _ hfin]
    exact hcount
  · rw [hfin.mem_toFinset]
    exact ⟨fun h => ⟨hball w hw h, h⟩, fun h => h.2⟩
  rw [hfin.mem_toFinset] at hw
  refine ⟨g w, hga w hw, hg0 w hw, fun hd => ?_, hgev w hw⟩
  -- a multiple zero gives a point met too often
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  set R : ℂ → Set ℂ := fun v => U v ∩ {z | z ∈ ball (0 : ℂ) 1 ∧
    ∃ a, (points (diskExtension u z)).filter (· ∈ coordDisc S.coord 3) = {a} ∧ e a = g v z}
  have hR : ∀ v ∈ {w ∈ ball (0 : ℂ) 1 | c₀ ∈ points (diskExtension u w)}, R v ∈ 𝓝 v := fun v hv =>
    inter_mem ((hU v).2.mem_nhds (hU v).1) ((isOpen_ball.eventually_mem hv.1).and (hgev v hv))
  have hopen : ∀ v ∈ {w ∈ ball (0 : ℂ) 1 | c₀ ∈ points (diskExtension u w)},
      g v '' R v ∈ 𝓝 (0 : ℂ) := by
    intro v hv
    rw [← hg0 v hv]
    refine ((hga v hv).eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ?_)
      (image_mem_map (hR v hv))
    refine hfin.not_infinite (infinite_of_mem_nhds v ?_)
    filter_upwards [hc, hgev v hv, isOpen_ball.eventually_mem hv.1] with z hz ⟨a, ha, hea⟩ hzb
    refine ⟨hzb, ?_⟩
    have hmem := Multiset.mem_filter.1 (ha ▸ Multiset.mem_singleton_self a :
      a ∈ (points (diskExtension u z)).filter (· ∈ coordDisc S.coord 3))
    rw [hz, hg0 v hv, ← he₀] at hea
    exact e.injOn hmem.2.1 hs₀ hea ▸ hmem.1
  have hQ : R w ∩ {z | g w z ∈
      ⋂ v ∈ {w ∈ ball (0 : ℂ) 1 | c₀ ∈ points (diskExtension u w)}, g v '' R v} ∈ 𝓝 w :=
    inter_mem (hR w hw) ((hga w hw).continuousAt.preimage_mem_nhds
      ((hg0 w hw).symm ▸ (biInter_mem hfin).2 hopen))
  obtain ⟨a, ⟨haR, ha⟩, b, ⟨hbR, -⟩, hab, hgab⟩ :=
    exists_eq_near_of_deriv_eq_zero (hga w hw) hd hQ
  obtain ⟨pa, hpa, hepa⟩ := haR.2.2
  have hmem : ∀ {v z}, z ∈ R v → g v z = g w a → pa ∈ points (diskExtension u z) := by
    rintro v z ⟨-, -, a', ha', hea'⟩ hgv
    have h1 := Multiset.mem_filter.1 (ha' ▸ Multiset.mem_singleton_self a' :
      a' ∈ (points (diskExtension u z)).filter (· ∈ coordDisc S.coord 3))
    have h2 := Multiset.mem_filter.1 (hpa ▸ Multiset.mem_singleton_self pa :
      pa ∈ (points (diskExtension u a)).filter (· ∈ coordDisc S.coord 3))
    exact e.injOn h1.2.1 h2.2.1 (hea'.trans (hgv.trans hepa.symm)) ▸ h1.1
  have hpas : pa ∈ e.source := (Multiset.mem_filter.1 (hpa ▸ Multiset.mem_singleton_self pa :
    pa ∈ (points (diskExtension u a)).filter (· ∈ coordDisc S.coord 3))).2.1
  have hpre : ∀ v ∈ {w ∈ ball (0 : ℂ) 1 | c₀ ∈ points (diskExtension u w)},
      ∃ z ∈ R v, g v z = g w a := fun v hv =>
    mem_iInter₂.1 ha v hv
  choose! pre hpreR hpreg using hpre
  set c' : ℂ → ℂ := fun v => if v = w then b else pre v
  have hc' : ∀ v ∈ hfin.toFinset,
      c' v ∈ R v ∧ pa ∈ points (diskExtension u (c' v)) := fun v hv => by
    rw [hfin.mem_toFinset] at hv
    by_cases h : v = w
    · subst h
      simp only [c', if_pos]
      exact ⟨hbR, hmem hbR hgab.symm⟩
    · simp only [c', if_neg h]
      exact ⟨hpreR v hv, hmem (hpreR v hv) (hpreg v hv)⟩
  have hdis : ∀ {v v' z}, v ∈ hfin.toFinset → v' ∈ hfin.toFinset → z ∈ R v → z ∈ R v' → v = v' :=
    fun {v v' z} hv hv' h h' => by_contra fun hne =>
      disjoint_left.1 (hUd (hfin.mem_toFinset.1 hv) (hfin.mem_toFinset.1 hv') hne) h.1 h'.1
  have hnot : a ∉ hfin.toFinset.image c' := by
    intro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
    obtain rfl := hdis hv (hfin.mem_toFinset.2 hw) (hc' v hv).1 haR
    exact hab (by simp [c'])
  obtain ⟨hfq, hle⟩ := S.finite_and_ncard_le hn hu hpas
  have hsub : (↑(insert a (hfin.toFinset.image c')) : Set ℂ) ⊆
      {w ∈ ball (0 : ℂ) 1 | pa ∈ points (diskExtension u w)} := by
    intro z hz
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
    · exact ⟨haR.2.1, hmem haR rfl⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨(hc' v hv).1.2.1, (hc' v hv).2⟩
  have hcard := Set.ncard_le_ncard hsub hfq
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn
    fun v hv v' hv' h => hdis hv hv' (hc' v hv).1
      ((congrArg (· ∈ R v') h).mpr (hc' v' hv').1),
    ← ncard_eq_toFinset_card _ hfin] at hcard
  omega

open Classical in
/-- **The crossings on the quadrant.**  They are as many as the multiplicity, in the open quadrant,
and near each the point in the disc of radius three has a coordinate with a simple zero. -/
theorem FreeSetup.exists_crossing_times (S : FreeSetup P A J j₀) {x y : P.D.Generator}
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ) (hμ1 : μ ≤ 1)
    (hn : IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (S.coord.point 0) φ n)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 y.1 φ) (hne : ∃ z z', u z ≠ u z') :
    ∃ (c : ℕ) (p : Fin c → ℂ) (g : Fin c → ℂ → ℂ), (c : ℤ) = n ∧ Function.Injective p ∧
      (∀ i, p i ∈ quadrant) ∧
      (∀ z ∈ closedQuadrant,
        S.coord.point 0 ∈ points (diskExtension u (quadrantDisc z)) ↔ ∃ i, p i = z) ∧
      ∀ i, AnalyticAt ℂ (g i) (p i) ∧ g i (p i) = 0 ∧ deriv (g i) (p i) ≠ 0 ∧
        ∀ᶠ z in 𝓝 (p i), ∃ a,
          (points (diskExtension u (quadrantDisc z))).filter (· ∈ coordDisc S.coord 3) = {a} ∧
            S.coord.coord 0 a = g i z := by
  obtain ⟨F, hFc, hiff, hFb, hg⟩ := S.exists_disc_crossings hμ hμ1 hn hu hne
  choose! g hga hg0 hgd hgev using hg
  choose pre hpre hpreq using fun i : F => bijOn_quadrantDisc.surjOn (hFb _ i.2)
  set em := F.equivFin
  refine ⟨F.card, fun i => pre (em.symm i), fun i z => g (em.symm i) (quadrantDisc z), hFc,
    fun i j h => em.symm.injective (Subtype.ext ?_), fun i => hpre _, fun z hz => ?_, fun i => ?_⟩
  · have := congrArg quadrantDisc h
    simpa only [hpreq] using this
  · rw [hiff _ (mapsTo_quadrantDisc hz)]
    refine ⟨fun hF => ⟨em ⟨_, hF⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [Equiv.symm_apply_apply]
      exact bijOn_quadrantDisc.injOn (hpre _) ((quadrantDisc_mem_ball_iff hz).1 (hFb _ hF))
        (hpreq _)
    · rintro ⟨i, rfl⟩
      rw [hpreq]
      exact (em.symm i).2
  · dsimp only
    obtain ⟨hqa, hqd⟩ := analyticAt_quadrantDisc (hpre (em.symm i))
    refine ⟨(hga _ (em.symm i).2).comp_of_eq hqa (hpreq _),
      by rw [hpreq]; exact hg0 _ (em.symm i).2, ?_, ?_⟩
    · show deriv (g (em.symm i) ∘ quadrantDisc) _ ≠ 0
      rw [deriv_comp _ (by rw [hpreq]; exact (hga _ (em.symm i).2).differentiableAt)
        hqa.differentiableAt, hpreq]
      exact mul_ne_zero (hgd _ (em.symm i).2) hqd
    · exact (hqa.continuousAt.tendsto.mono_right (by rw [hpreq])).eventually
        (hgev _ (em.symm i).2)

end FloerAnalysis.Link

end
