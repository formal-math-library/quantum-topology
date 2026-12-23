/-
Plumbed discs moved inside an open set to meet given surfaces in finitely many simple points.
-/
import Canon.Lemmas.DiscEmbedding.Good.ImmersedGeneric
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Basic
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.DiscEmbedding.Proofs.Good.TracePosition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Finitely many simple meetings with given surfaces

Let the open discs of a positive plumbed family meet the images of finitely many closed discs and
arcs only inside an open set `U` and away from a neighbourhood of their rims.  A small push over
compact parts of the traces in `U`, followed by the plumbing normal form, moves the family inside
a compact subset of `U` so that the open discs miss the arcs and meet the surfaces in finitely
many points, none of them a double point.

## Main results

* `DiscEmbedding.PlumbedDiscs.coincidences_subset`: the double points are the pairs.
* `DiscEmbedding.PlumbedDiscs.exists_finiteMeeting`: the moved discs.
-/

open Set Filter Function Metric Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

section

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- The double points of plumbed discs are their pairs. -/
theorem coincidences_subset (D : PlumbedDiscs J M ι) {z : (ι × ℂ) × (ι × ℂ)}
    (hz : z ∈ Plumbing.coincidences D.toFun) : z ∈ D.pairs ∨ (z.2, z.1) ∈ D.pairs := by
  have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
  obtain ⟨⟨i, x⟩, j, y⟩ := z
  obtain ⟨hne, hx, hy, he⟩ :
      (i, x) ≠ (j, y) ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ D.toFun i (x, 0) = D.toFun j (y, 0) := hz
  rcases D.eq_cases (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hy) h0 h0 he with
    ⟨rfl, rfl, -⟩ | ⟨pq, hpq, ⟨rfl, rfl, h3, h4⟩ | ⟨rfl, rfl, h3, h4⟩⟩
  · exact absurd rfl hne
  all_goals simp only [sheetFlip_zero, add_zero] at h3 h4; subst h3 h4
  exacts [Or.inl hpq, Or.inr hpq]

/-- A preimage of a double point has one partner. -/
theorem partner_unique (D : PlumbedDiscs J M ι) {a b c : ι × ℂ}
    (hb : (a, b) ∈ D.pairs ∨ (b, a) ∈ D.pairs) (hc : (a, c) ∈ D.pairs ∨ (c, a) ∈ D.pairs) :
    b = c := by
  by_contra hne
  have hr := D.radius_pos
  rcases hb with h1 | h1 <;> rcases hc with h2 | h2
  · have := (D.separated _ h1 _ h2).1 rfl fun h' => hne (congrArg Prod.snd h')
    simp at this; linarith
  · have := (D.separated _ h1 _ h2).2.2 rfl
    simp at this; linarith
  · have := (D.separated _ h2 _ h1).2.2 rfl
    simp at this; linarith
  · have := (D.separated _ h1 _ h2).2.1 rfl fun h' => hne (congrArg Prod.fst h')
    simp at this; linarith

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] {ι : Type*} [Finite ι]
  {o : Manifold.Orientation (𝓡∂ 4) M}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}

/-- **Finitely many simple meetings.**  Let the closed set `X` be covered by closed discs
`S k '' closedBall 0 1` and arcs `γ t '' Icc 0 1`, the arcs lying in it.  If the open discs of a
positive plumbed family meet `X` only inside `U` and away from the rims, then a move inside a
compact subset of `U` makes them miss the arcs and meet `X` in finitely many points, none a double
point; the traces in `U` stay. -/
theorem exists_finiteMeeting (D : PlumbedDiscs (𝓡∂ 4) M ι) (hor : D.PreservesOrientation ν o)
    {U : Set M} (hU : IsOpen U) {σ τ : Type*} [Finite σ] [Finite τ] {S : σ → ℂ → M}
    (hS : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 4) 1 (S k) (ball 0 2)) {γ : τ → ℝ → M}
    (hγ : ∀ t, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) 1 (γ t) (Ioo (-1) 2)) {X : Set M} (hXc : IsClosed X)
    (hX : X ⊆ (⋃ k, S k '' closedBall 0 1) ∪ (⋃ t, γ t '' Icc 0 1))
    (hγX : ∀ t, γ t '' Icc 0 1 ⊆ X)
    (hXU : ∀ i (x : ℂ), ‖x‖ < 1 → D.toFun i (x, 0) ∈ X → D.toFun i (x, 0) ∈ U)
    (hrimX : ∃ r < (1 : ℝ), ∀ i (x : ℂ), r < ‖x‖ → ‖x‖ < 1 → D.toFun i (x, 0) ∉ X) :
    ∃ (D' : PlumbedDiscs (𝓡∂ 4) M ι) (K : Set M), IsCompact K ∧ K ⊆ U ∧ D.IsMovedIn D' K ∧
      D'.PreservesOrientation ν o ∧
      (∀ i (x : ℂ), ‖x‖ ≤ 1 → (D'.toFun i (x, 0) ∈ U ↔ D.toFun i (x, 0) ∈ U)) ∧
      (∀ i, {x : ℂ | ‖x‖ < 1 ∧ D'.toFun i (x, 0) ∈ X}.Finite) ∧
      (∀ t i (x : ℂ), ‖x‖ < 1 → D'.toFun i (x, 0) ∉ γ t '' Icc 0 1) ∧
      ∀ z ∈ D'.pairs, D'.toFun z.1.1 (z.1.2, 0) ∉ X := by
  classical
  have := Fintype.ofFinite ι
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 4)
  obtain ⟨r, hr, hrX⟩ := hrimX
  set dom : Set (ℂ × ℂ) := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius
  have hdom : IsOpen dom := isOpen_ball.prod isOpen_ball
  have hcore : ∀ i, ContinuousOn (fun x => D.toFun i (x, 0)) (ball (0 : ℂ) 2) := fun i =>
    (D.contMDiffOn i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, mem_ball_self D.radius_pos⟩
  -- the compact parts to be pushed
  have hL : ∀ i, ∃ L : Set ℂ, IsCompact L ∧ L ⊆ ball 0 1 ∧ (∀ x ∈ L, D.toFun i (x, 0) ∈ U) ∧
      ∀ x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ X → x ∈ interior L := fun i => by
    set P := closedBall (0 : ℂ) r ∩ (fun x => D.toFun i (x, 0)) ⁻¹' X
    have hP : IsCompact P := (isCompact_closedBall _ _).of_isClosed_subset
      (((hcore i).mono (closedBall_subset_ball (hr.trans one_lt_two))).preimage_isClosed_of_isClosed
        isClosed_closedBall hXc) inter_subset_left
    obtain ⟨L, hLc, hPL, hLT⟩ := exists_compact_between hP
      (((hcore i).mono (ball_subset_ball one_le_two)).isOpen_inter_preimage isOpen_ball hU)
      fun x hx => ⟨closedBall_subset_ball hr hx.1,
        hXU i x (mem_ball_zero_iff.1 (closedBall_subset_ball hr hx.1)) hx.2⟩
    refine ⟨L, hLc, fun x hx => (hLT hx).1, fun x hx => (hLT hx).2, fun x hx hX => hPL ⟨?_, hX⟩⟩
    exact mem_closedBall_zero_iff.2 (not_lt.1 fun h => hrX i x h hx hX)
  choose L hLc hL1 hLU hLX using hL
  obtain ⟨ρ, hρ, hρL⟩ := exists_lt_subset_ball (isCompact_iUnion hLc).isClosed (iUnion_subset hL1)
  have hρ' : ∀ i, ∀ x ∈ L i, ‖x‖ < ρ := fun i x hx =>
    mem_ball_zero_iff.1 (hρL (mem_iUnion.2 ⟨i, hx⟩))
  choose χ hχsupp hχs hχr using fun i =>
    IsOpen.exists_contDiff_support_eq (n := ⊤) (isOpen_interior (s := L i))
  have hχL : ∀ i x, x ∉ L i → χ i x = 0 := fun i x hx => notMem_support.1 fun h =>
    hx (interior_subset (hχsupp i ▸ h))
  have hLne : ∀ i x, χ i x ≠ 0 → x ∈ L i := fun i x h => not_not.1 fun h' => h (hχL i x h')
  -- where the change happens
  obtain ⟨K, hKc, hKint, hKU⟩ := exists_compact_between
    (isCompact_iUnion fun i => (hLc i).image_of_continuousOn
      ((hcore i).mono ((hL1 i).trans (ball_subset_ball one_le_two)))) hU
    (iUnion_subset fun i => image_subset_iff.2 (hLU i))
  have hLK : ∀ i, ∀ x ∈ L i, D.toFun i (x, 0) ∈ interior K := fun i x hx =>
    hKint (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
  have hnorm : ∀ z ∈ D.pairs, ‖z.1.2‖ < 1 ∧ ‖z.2.2‖ < 1 := fun z hz =>
    ⟨by linarith [(D.norm_pairs z hz).1, D.radius_pos],
      by linarith [(D.norm_pairs z hz).2, D.radius_pos]⟩
  have hval : ∀ z ∈ D.pairs, D.toFun z.1.1 (z.1.2, 0) = D.toFun z.2.1 (z.2.2, 0) := fun z hz => by
    simpa [sheetFlip_zero] using
      D.plumbed z hz 0 0 (by simpa using D.radius_pos) (by simpa using D.radius_pos)
  obtain ⟨h', r', hH, hsame, hkeep, hAγ, hAS, hASd⟩ := exists_transverse_push (o := o) (ν := ν)
    (h := D.toFun) D.radius_pos (fun i z hz =>
      ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (mem_of_superset (hdom.mem_nhds hz) fun y hy =>
          (D.contMDiffOn i).contMDiffAt (hdom.mem_nhds hy))
        (D.bijective_mfderiv i z hz), D.mem_interior i z hz, hor i z hz⟩)
    (χ := χ) hχs (fun i x => (hχr i ⟨x, rfl⟩).1)
    (η := 1 - ρ) (sub_pos.2 hρ)
    (fun i x hx => hχL i x fun h => by linarith [hρ' i x h])
    (P := (fun z : (ι × ℂ) × (ι × ℂ) => D.toFun z.1.1 (z.1.2, 0)) '' (D.pairs : Set _))
    (D.pairs.finite_toSet.image _)
    (fun z hz _ _ => by
      rcases D.coincidences_subset hz with h | h
      · exact ⟨(hnorm z h).1, ⟨z, h, rfl⟩, fun u w he => D.eq_zero_of_mfderiv_eq h he⟩
      · exact ⟨(hnorm _ h).2, ⟨(z.2, z.1), h, hz.2.2.2.symm⟩,
          fun u w he => (D.eq_zero_of_mfderiv_eq h he.symm).symm⟩)
    (fun z hz z' hz' he _ _ _ => D.partner_unique (D.coincidences_subset hz)
      (he ▸ D.coincidences_subset hz'))
    (κ := ι) (a := id) (K := L) hLc (fun i => (hL1 i).trans ball_subset_closedBall)
    (O := fun _ => interior K) (fun _ => isOpen_interior) hLK
    (σ := σ) (τ := τ) (fun _ => isOpen_ball) hS (fun _ => isOpen_Ioo) hγ
  set R := min r' D.radius
  have hH' : Plumbing.IsTransverseFamily (𝓡∂ 4) h' R :=
    { hH with
      radius_pos := lt_min hH.radius_pos D.radius_pos
      contMDiffOn := fun i => (hH.contMDiffOn i).mono
        (prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _)))
      bijective_mfderiv := fun i p hp =>
        hH.bijective_mfderiv i p ⟨hp.1, ball_subset_ball (min_le_left _ _) hp.2⟩
      mem_interior := fun i p hp =>
        hH.mem_interior i p ⟨hp.1, ball_subset_ball (min_le_left _ _) hp.2⟩ }
  -- old pairs off the changed part are kept
  set P₀ := D.pairs.filter fun z => D.toFun z.1.1 (z.1.2, 0) ∉ interior K
  have hout : ∀ z ∈ P₀, z.1.2 ∉ L z.1.1 ∧ z.2.2 ∉ L z.2.1 := fun z hz => by
    obtain ⟨hzp, hzK⟩ := Finset.mem_filter.1 hz
    exact ⟨fun h => hzK (hLK _ _ h), fun h => hzK (hval z hzp ▸ hLK _ _ h)⟩
  obtain ⟨ε, hε, hεP⟩ : ∃ ε > (0 : ℝ), ∀ w : ℂ, ‖w‖ < ε → ∀ z ∈ P₀,
      z.1.2 + w ∉ L z.1.1 ∧ z.2.2 + w ∉ L z.2.1 := by
    have h : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ P₀, z.1.2 + w ∉ L z.1.1 ∧ z.2.2 + w ∉ L z.2.1 :=
      (eventually_all_finset P₀).2 fun z hz => .and
        ((continuous_const_add _).continuousAt.preimage_mem_nhds
          ((hLc z.1.1).isClosed.isOpen_compl.mem_nhds (by simpa using (hout z hz).1)))
        ((continuous_const_add _).continuousAt.preimage_mem_nhds
          ((hLc z.2.1).isClosed.isOpen_compl.mem_nhds (by simpa using (hout z hz).2)))
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.1 h
    exact ⟨ε, hε, fun w hw => hε' w (mem_ball_zero_iff.2 hw)⟩
  -- the new double points lie in the changed part, with small balls about their preimages
  have hcoin : ∀ z ∈ Plumbing.coincidences h', z ∉ P₀ → (z.2, z.1) ∉ P₀ →
      D.toFun z.1.1 (z.1.2, 0) ∈ interior K := fun z hz hn hn' => by
    by_cases h1 : χ z.1.1 z.1.2 = 0
    · rw [← hsame z.1.1 z.1.2 0 h1, hz.2.2.2]
      by_cases h2 : χ z.2.1 z.2.2 = 0
      · have hzD : z ∈ Plumbing.coincidences D.toFun := ⟨hz.1, hz.2.1, hz.2.2.1,
          by rw [← hsame z.1.1 z.1.2 0 h1, ← hsame z.2.1 z.2.2 0 h2]; exact hz.2.2.2⟩
        rw [hsame z.2.1 z.2.2 0 h2, ← hzD.2.2.2]
        rcases D.coincidences_subset hzD with h | h
        · exact not_not.1 fun h' => hn (Finset.mem_filter.2 ⟨h, h'⟩)
        · exact not_not.1 fun h' => hn'
            (Finset.mem_filter.2 ⟨h, by rwa [← hzD.2.2.2]⟩)
      · exact hkeep _ _ (hLne _ _ h2)
    · exact hLK _ _ (hLne _ _ h1)
  obtain ⟨ε₀, hε₀, hεK⟩ : ∃ ε₀ > (0 : ℝ), ∀ w : ℂ, ‖w‖ < ε₀ → ∀ z ∈ Plumbing.coincidences h',
      z ∉ P₀ → (z.2, z.1) ∉ P₀ → D.toFun z.1.1 (z.1.2 + w, 0) ∈ K := by
    have h : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ Plumbing.coincidences h', z ∉ P₀ → (z.2, z.1) ∉ P₀ →
        D.toFun z.1.1 (z.1.2 + w, 0) ∈ K := by
      refine hH'.finite_coincidences.eventually_all.2 fun z hz => ?_
      by_cases hn : z ∈ P₀ ∨ (z.2, z.1) ∈ P₀
      · exact Eventually.of_forall fun w h1 h2 => absurd hn (by simp [h1, h2])
      · simp only [not_or] at hn
        have hc : ContinuousAt (fun w => D.toFun z.1.1 (z.1.2 + w, 0)) 0 :=
          ((hcore _).continuousAt (isOpen_ball.mem_nhds
            (mem_ball_zero_iff.2 (hz.2.1.trans_lt one_lt_two)))).comp_of_eq
              (continuous_const_add _).continuousAt (by simp)
        filter_upwards [hc.preimage_mem_nhds (isOpen_interior.mem_nhds
          (by simpa using hcoin z hz hn.1 hn.2))] with w hw _ _ using interior_subset hw
    obtain ⟨ε₀, hε₀, hε'⟩ := Metric.eventually_nhds_iff_ball.1 h
    exact ⟨ε₀, hε₀, fun w hw => hε' w (mem_ball_zero_iff.2 hw)⟩
  obtain ⟨D', hD'R, hD'c, ⟨r₁, hr₁, hD'rim⟩, hD'off, -, hD'pairs, -⟩ :=
    Plumbing.exists_plumbedDiscs_rel hH' P₀ D.sign (fun z hz => by
      obtain ⟨hzp, -⟩ := Finset.mem_filter.1 hz
      obtain ⟨h1, h2⟩ := hout z hz
      refine ⟨⟨fun he => ?_, (hnorm z hzp).1.le, (hnorm z hzp).2.le, ?_⟩, fun hsw => ?_⟩
      · have := (D.separated z hzp z hzp).2.2 (congrArg Prod.fst he)
        rw [congrArg Prod.snd he, sub_self, norm_zero] at this
        linarith [D.radius_pos]
      · rw [hsame _ _ _ (hχL _ _ h1), hsame _ _ _ (hχL _ _ h2)]
        exact hval z hzp
      · have := (D.separated z hzp _ (Finset.mem_filter.1 hsw).1).2.2 rfl
        simp at this
        linarith [D.radius_pos])
    (r₁' := min ε D.radius) (lt_min hε D.radius_pos) (fun z hz a b ha hb => by
      obtain ⟨ha1, ha2⟩ := lt_min_iff.1 ha
      obtain ⟨hb1, hb2⟩ := lt_min_iff.1 hb
      have hflip : ‖sheetFlip (D.sign z) b‖ < ε := by
        unfold sheetFlip
        split_ifs <;> simpa using hb1
      rw [hsame _ _ _ (hχL _ _ (hεP a ha1 z hz).1), hsame _ _ _ (hχL _ _ (hεP _ hflip z hz).2)]
      exact D.plumbed z (Finset.mem_filter.1 hz).1 a b ha2 hb2) hε₀
  have hD'or : D'.PreservesOrientation ν o := fun i =>
    preservesAt_of_eq_near_rim D'.radius_pos (max_lt hr₁ hρ) (D'.contMDiffOn i)
      (D'.bijective_mfderiv i)
      (g' := D.toFun i) (fun x v hx => (hD'rim i x v ((le_max_left _ _).trans hx)).trans
        (hsame i x v (hχL i x fun h => by linarith [hρ' i x h, (le_max_right r₁ ρ).trans hx])))
      (hor i (1, 0) ⟨by simp, mem_ball_self D.radius_pos⟩)
  have hmove : D.IsMovedIn D' K := by
    refine ⟨hD'R.trans (min_le_right _ _), fun i x hx hxK => ?_, fun i x hx => ?_, ?_⟩
    · have hc : ContinuousAt (fun y => D.toFun i (y, 0)) x :=
        (hcore i).continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))
      refine eventuallyEq_of_mem ((hc.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds hxK)
        |> continuous_fst.continuousAt.preimage_mem_nhds (x := (x, (0 : ℂ))))) fun p hp => ?_
      rw [← Prod.mk.eta (p := p), hD'off i p.1 p.2 fun z hz hn hn' hzi => ?_,
        hsame i p.1 p.2 (hχL i p.1 fun h => hp (interior_subset (hLK i _ h)))]
      by_contra hd
      rw [not_le, dist_eq_norm] at hd
      have := hεK (p.1 - z.1.2) hd z hz hn hn'
      rw [add_sub_cancel, hzi] at this
      exact hp this
    · rw [hD'c]
      by_cases h : χ i x = 0
      · exact Or.inl (hsame i x 0 h)
      · exact Or.inr ⟨interior_subset (hLK i x (hLne i x h)),
          interior_subset (hkeep i x (hLne i x h))⟩
    · exact ⟨1 - max r₁ ρ, sub_pos.2 (max_lt hr₁ hρ), fun i x v hx =>
        (hD'rim i x v (by linarith [le_max_left r₁ ρ])).trans
          (hsame i x v (hχL i x fun h => by linarith [hρ' i x h, le_max_right r₁ ρ]))⟩
  -- meeting points are moved points
  have hmv : ∀ i (x : ℂ), ‖x‖ < 1 → h' i (x, 0) ∈ X → χ i x ≠ 0 := fun i x hx hX h0 => by
    rw [hsame i x 0 h0] at hX
    exact (hχsupp i ▸ hLX i x hx hX : x ∈ Function.support (χ i)) h0
  have hcurve : ∀ t i (x : ℂ), ‖x‖ < 1 → h' i (x, 0) ∉ γ t '' Icc 0 1 := by
    rintro t i x hx ⟨s, hs, he⟩
    exact hAγ t i x hx.le (hmv i x hx (hγX t ⟨s, hs, he⟩)) s
      (Icc_subset_Ioo (by norm_num) one_lt_two hs) he.symm
  refine ⟨D', K, hKc, hKU, hmove, hD'or, fun i x hx => ?_, fun i => ?_,
    fun t i x hx => hD'c i x ▸ hcurve t i x hx, fun z hz => ?_⟩
  · rcases hmove.core i x hx with he | ⟨h1, h2⟩
    · rw [he]
    · exact iff_of_true (hKU h2) (hKU h1)
  · -- isolated meetings
    simp only [hD'c]
    set T := closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) 1
    have hT : ∀ p ∈ T, ‖p.1‖ < 1 ∧ p.2 ∈ ball (0 : ℂ) 2 := fun p hp =>
      ⟨(mem_closedBall_zero_iff.1 hp.1).trans_lt hρ, closedBall_subset_ball one_lt_two hp.2⟩
    have hh'd : ∀ {x : ℂ}, ‖x‖ < 1 → MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h' i) (x, 0) :=
      fun {x} hx => ((hH'.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self hH'.radius_pos⟩)).mdifferentiableAt
          (by simp)
    have hh'c : ∀ {x : ℂ}, ‖x‖ < 1 →
        MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun y => h' i (y, 0)) x := fun {x} hx =>
      (hh'd hx).comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℂ)).differentiableAt.mdifferentiableAt
    have hfin : ∀ k, (T ∩ {p | h' i (p.1, 0) = S k p.2 ∧ h' i (p.1, 0) ∈ X}).Finite := fun k => by
      have hc : IsCompact (T ∩ {p | h' i (p.1, 0) = S k p.2 ∧ h' i (p.1, 0) ∈ X}) := by
        refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
          ?_ inter_subset_left
        have hc1 : ContinuousOn (fun p : ℂ × ℂ => (h' i (p.1, 0), S k p.2)) T := fun p hp =>
          (((hh'c (hT p hp).1).continuousAt.comp continuousAt_fst).prodMk
            (((hS k).continuousOn.continuousAt (isOpen_ball.mem_nhds (hT p hp).2)).comp
              continuousAt_snd)).continuousWithinAt
        exact hc1.preimage_isClosed_of_isClosed
          (t := diagonal M ∩ Prod.fst ⁻¹' X) (isClosed_closedBall.prod isClosed_closedBall)
          (isClosed_diagonal.inter (hXc.preimage continuous_fst))
      have h := finite_inter_of_eventually hc
        (P := {p | h' i (p.1, 0) = S k p.2 ∧ h' i (p.1, 0) ∈ X}) fun p ⟨hp, he, heX⟩ => by
          obtain ⟨hp1, hp2⟩ := hT p hp
          refine (eventually_eq_of_transverse (I := 𝓡∂ 4) (hh'c hp1)
            (((hS k).contMDiffAt (isOpen_ball.mem_nhds hp2)).mdifferentiableAt one_ne_zero) he
            fun u w huw => hAS k i p.1 hp1.le (hmv i p.1 hp1 heX) p.2 hp2 he u w ?_).mono
              fun q hq h' => hq h'.1
          refine Eq.trans ?_ huw
          rw [show (fun y => h' i (y, 0)) = h' i ∘ fun y : ℂ => (y, (0 : ℂ)) from rfl,
            mfderiv_comp p.1 (hh'd hp1)
              (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 (0 : ℂ)).differentiableAt.mdifferentiableAt,
            mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 (0 : ℂ)).fderiv]
          rfl
      rwa [inter_eq_left.2 inter_subset_right] at h
    refine ((finite_iUnion hfin).image Prod.fst).subset ?_
    rintro x ⟨hx, hxX⟩
    have hxL := hρ' i x (hLne i x (hmv i x hx hxX))
    rcases hX hxX with h | h
    · obtain ⟨k, s, hs, he⟩ := mem_iUnion.1 h
      exact ⟨(x, s), mem_iUnion.2 ⟨k, ⟨mem_closedBall_zero_iff.2 hxL.le, hs⟩, he.symm, hxX⟩, rfl⟩
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      exact absurd ht (hcurve t i x hx)
  · rw [hD'c]
    have hzc := hD'pairs z hz
    obtain ⟨hz1, hz2⟩ : ‖z.1.2‖ < 1 ∧ ‖z.2.2‖ < 1 :=
      ⟨by linarith [(D'.norm_pairs z hz).1, D'.radius_pos],
        by linarith [(D'.norm_pairs z hz).2, D'.radius_pos]⟩
    intro hzX
    rcases hX hzX with h | h
    · obtain ⟨k, s, hs, he⟩ := mem_iUnion.1 h
      exact hASd k z hzc (hmv _ _ hz1 hzX) (hmv _ _ hz2 (hzc.2.2.2 ▸ hzX)) s
        (closedBall_subset_ball one_lt_two hs) he.symm
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      exact hcurve t _ _ hz1 ht

end DiscEmbedding.PlumbedDiscs

end
