/-
Discs separated by dual discs, their double point loops tied to an open set.
-/
import Canon.Lemmas.DiscEmbedding.Good.DualSystemTori
import Canon.Lemmas.DiscEmbedding.Good.PositiveTori
import Canon.Lemmas.DiscEmbedding.Good.SeparatedTraces
import Canon.Lemmas.DiscEmbedding.Good.TubeAll
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleStage
import Canon.Lemmas.DiscEmbedding.Grope.StoreyChildren
import Canon.Lemmas.DiscEmbedding.Plumbing.Radius
import Canon.Lemmas.DiscEmbedding.Proofs.Good.DualStep
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Path

/-!
# Separated discs

Let `U` be open in `W`, with loops null-homotopic in `W`, and let plumbed discs have rims in
`X ∩ U`, open discs in `W`, connected traces in `U`, finitely many points of the open discs in `X`,
all in `U`, and dual tori in `U \ X`.  Then there are discs with the same rims in `W` whose double
points are double points of single discs with loops null-homotopic in `W`, and whose points in `X`
are joined to the rims by arcs of the discs which lie in `U`.  The old discs are first made
negligible in `U \ X`; then disjoint dual discs are tubed into all double points.

## Main results

* `DiscEmbedding.DualTori.exists_dualSystem_of_isNegligible`: dual systems off negligible discs.
* `DiscEmbedding.DualTori.exists_dualDiscs_of_isNegligible`: disjoint dual discs off them.
* `DiscEmbedding.DualTori.exists_separated`: the separated discs.
-/

open Set Metric Function Filter Topology Complex
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D : PlumbedDiscs J M ι} {X U W : Set M}

/-- Off negligible discs the low dual tori form dual systems, one torus for each entry. -/
theorem DualTori.exists_dualSystem_of_isNegligible [IsManifold J 1 M] {κ : Type*} [Finite κ]
    (T : DualTori J X D) (hneg : IsNegligible (J.interior M \ X) D.support) (g : κ → ι) :
    ∃ (S : DualSystem J ((J.interior M \ X) \ D.support) κ) (N : ℝ), N ≤ 0 ∧
      ∀ k z w, S.torus k (z, w) = T.torus (g k) (z, w + N) := by
  have hone : (1 : ℂ) ∈ gaussLattice := AddSubgroup.subset_closure (by simp)
  have hI : Complex.I ∈ gaussLattice := AddSubgroup.subset_closure (by simp)
  have hoff : ∀ s : ℝ, Complex.I / 2 + (s : ℂ) * 1 ∉ gaussLattice ∧
      1 / 2 + (s : ℂ) * Complex.I ∉ gaussLattice := fun s => by
    constructor <;> intro h <;> obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 h
    · have : (2 * n : ℤ) = 1 := by
        have h2 : (2 * n : ℝ) = 1 := by simp at hn; linarith
        exact_mod_cast h2
      omega
    · have : (2 * m : ℤ) = 1 := by
        have h2 : (2 * m : ℝ) = 1 := by simp at hm; linarith
        exact_mod_cast h2
      omega
  have hY : ∀ i p, T.torus i p ∈ J.interior M \ X := fun i p =>
    ⟨(T.isTube i).mem_interior p, T.notMem i p⟩
  exact T.exists_dualSystem g 0 fun i w hw =>
    ⟨((T.null_fst i).translate (T.isTube i) (hY i) hone _ w).of_isNegligible hneg fun s h =>
        (hoff s).1 (T.mem_support i _ w hw h),
      ((T.null_snd i).translate (T.isTube i) (hY i) hI _ w).of_isNegligible hneg fun s h =>
        (hoff s).2 (T.mem_support i _ w hw h)⟩

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [SecondCountableTopology M]
  [LocallyPathConnectedSpace M] [Finite ι]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

omit [LocallyPathConnectedSpace M] in
/-- **Dual discs off negligible discs.**  Positive dual tori of negligible discs give, one for each
entry, disjoint dual discs at levels below `0`, each with signed self count zero. -/
theorem DualTori.exists_dualDiscs_of_isNegligible {κ : Type*} [Finite κ]
    (hdim : Module.finrank ℝ EM = 4) (T : DualTori J X D) (hX : IsClosed X)
    (hpos : ∀ i p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (T.torus i) p)
    (hneg : IsNegligible (J.interior M \ X) D.support) (g : κ → ι) :
    ∃ (S : DualSystem J ((J.interior M \ X) \ D.support) κ) (N : ℝ) (δ : ∀ k, DualDisc S k),
      N ≤ 0 ∧ (∀ k z w, S.torus k (z, w) = T.torus (g k) (z, w + N)) ∧
      (∀ k, (δ k).level < 0) ∧ (∀ k, (δ k).disc.selfCount () = 0) ∧
      Pairwise (Function.onFun Disjoint fun k => (δ k).block) := by
  obtain ⟨S, N, hN, hS⟩ := T.exists_dualSystem_of_isNegligible hneg g
  have hlow : ∀ w : ℂ, w.re ≤ -1 → w.re ≤ (0 : ℝ) := fun w hw => by linarith
  set S' := S.restrict subset_rfl (-1) (by norm_num)
    (fun k z w hw hz => (S.mem_iff k z w (hlow w hw)).2 hz)
    (fun k w hw => S.null_fst k w (hlow w hw)) (fun k w hw => S.null_snd k w (hlow w hw))
  have hS' : ∀ k z w, S'.torus k (z, w) = T.torus (g k) (z, w + ((N - 1 : ℝ) : ℂ)) := by
    intro k z w
    show S.torus k (z, w + ((-1 : ℝ) : ℂ)) = _
    rw [hS]
    congr 2
    push_cast
    ring
  obtain ⟨e, he, hdisj⟩ := S'.exists_disjoint_dualDiscs (ν := ν) (o := o) hdim
    (((J.isOpen_interior (n := ∞) (by simp)).sdiff hX).sdiff D.isClosed_support)
    (fun y hy => hy.1.1) (fun k p => by
      rw [show S'.torus k = fun q => T.torus (g k) (q.1, q.2 + ((N - 1 : ℝ) : ℂ)) from
        funext fun q => hS' k q.1 q.2]
      exact preservesAt_comp_add _ ((T.isTube _).contMDiff.mdifferentiableAt (by simp))
        (hpos _ _))
  refine ⟨S, N, fun k => (e k).ofRestrict, hN, hS, fun k => ?_, fun k => (he k).2, fun k k' h => ?_⟩
  · show (e k).level + (-1) < 0
    linarith [(e k).level_nonpos]
  · simp only [Function.onFun, DualDisc.block_ofRestrict]
    exact hdisj h

/-- **Separated discs.**  The new discs cross only themselves, with loops null-homotopic in `W`,
and their points in `X` are joined to the rims inside their parts in `U`. -/
theorem DualTori.exists_separated (hdim : Module.finrank ℝ EM = 4)
    (hD : D.PreservesOrientation ν o) (hX : IsClosed X) (hU : IsOpen U) (hW : IsOpen W)
    (hUW : U ⊆ W) (hWJ : W ⊆ J.interior M)
    (hnull : ∀ (p : ↥U) (c : Path p p),
      (c.map (continuous_inclusion hUW)).Homotopic (Path.refl _))
    (hc : IsPathConnected (U \ X))
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∈ X ∩ U)
    (hball : ∀ i x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ W)
    (htrace : ∀ i, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ U})
    (hfin : ∀ i, {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ X}.Finite)
    (hmeet : ∀ i x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ X → D.toFun i (x, 0) ∈ U)
    (hpairs : ∀ pq ∈ D.pairs, D.toFun pq.1.1 (pq.1.2, 0) ∉ X)
    (DT : DualTori J (U \ X)ᶜ D) :
    ∃ D' : PlumbedDiscs J M ι,
      (∀ i x, ‖x‖ = 1 → D'.toFun i (x, 0) = D.toFun i (x, 0)) ∧
      (∀ i x, ‖x‖ < 1 → D'.toFun i (x, 0) ∈ W) ∧
      (∀ z ∈ D'.pairs, z.1.1 = z.2.1 ∧ ∃ l : Path z.1.2 z.2.2, (∀ t, ‖l t‖ ≤ 1) ∧
        ∀ (p : ↥W) (c : Path p p), (∀ t, (c t : M) = D'.toFun z.1.1 (l t, 0)) →
          c.Homotopic (Path.refl p)) ∧
      ∀ i x, ‖x‖ ≤ 1 → D'.toFun i (x, 0) ∈ X → ∃ a, ‖a‖ = 1 ∧ ∃ l : Path a x,
        ∀ t, ‖l t‖ ≤ 1 ∧ D'.toFun i (l t, 0) ∈ U := by
  classical
  cases nonempty_fintype ι
  have hUJ : U ⊆ J.interior M := hUW.trans hWJ
  obtain ⟨D₁, K, hK, hKW, hmove, hor₁, hneg, ⟨DT₁⟩⟩ := DT.exists_negligible_traces hdim hD hX hU hUJ
    hc (fun i x hx => (hrim i x hx).1) htrace hfin
  obtain ⟨DT₂, hpos⟩ := DT₁.exists_positive (ν := ν) (o := o)
  -- nothing of what matters changes by the moves
  have hrim₁ : ∀ i x, ‖x‖ = 1 → D₁.toFun i (x, 0) = D.toFun i (x, 0) := fun i x hx =>
    (hmove.core i x hx.le).resolve_right fun h => (hKW h.1).2 (hrim i x hx).1
  have hiff : ∀ i x, ‖x‖ ≤ 1 → (D₁.toFun i (x, 0) ∈ U ↔ D.toFun i (x, 0) ∈ U) := fun i x hx => by
    rcases hmove.core i x hx with h | ⟨h₁, h₂⟩
    · rw [h]
    · exact iff_of_true (hKW h₂).1 (hKW h₁).1
  have hX₁ : ∀ i x, ‖x‖ ≤ 1 → D₁.toFun i (x, 0) ∈ X →
      D₁.toFun i (x, 0) = D.toFun i (x, 0) := fun i x hx hm =>
    (hmove.core i x hx).resolve_right fun h => (hKW h.2).2 hm
  have hball₁ : ∀ i x, ‖x‖ < 1 → D₁.toFun i (x, 0) ∈ W := fun i x hx => by
    rcases hmove.core i x hx.le with h | ⟨-, h⟩
    · exact h ▸ hball i x hx
    · exact hUW (hKW h).1
  have hpairs₁ : ∀ pq ∈ D₁.pairs, D₁.toFun pq.1.1 (pq.1.2, 0) ∉ X := fun pq =>
    hmove.crossing_notMem (disjoint_left.2 fun y hy => (hKW hy).2) hpairs
  set P₀ : Set M := ⋃ i, (fun x => D.toFun i (x, 0)) '' {x | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ X}
    with hP₀
  have hP₀fin : P₀.Finite := finite_iUnion fun i => (hfin i).image _
  have hP₀X : P₀ ⊆ X := by
    rintro y hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    exact hx.2
  -- arcs in the traces from the rims to the points in `X`, off the double points
  have harc : ∀ i x, ‖x‖ < 1 → D₁.toFun i (x, 0) ∈ X → ∃ l : Path (1 : ℂ) x,
      ∀ t, ‖l t‖ ≤ 1 ∧ D₁.toFun i (l t, 0) ∈ U ∧ l t ∉ D₁.centres i := fun i x hx hxX => by
    set T := {z : ℂ | ‖z‖ < 1 ∧ D₁.toFun i (z, 0) ∈ U} \ D₁.centres i
    have hTo : IsOpen T := (D₁.isOpen_trace hU i).sdiff (D₁.finite_centres i).isClosed
    have hTc : IsPreconnected T := D₁.isPreconnected_trace_diff hU i (by
      convert htrace i using 1
      exact Set.ext fun z => and_congr_right fun hz => hiff i z hz.le) (D₁.finite_centres i)
    have hxT : x ∈ T := ⟨⟨hx, (hiff i x hx.le).2 (hmeet i x hx (hX₁ i x hx.le hxX ▸ hxX))⟩, by
      rintro ⟨pq, hpq, h | h⟩
      · exact hpairs₁ pq hpq (by rw [h]; exact hxX)
      · have hp := D₁.plumbed pq hpq 0 0 (by simpa using D₁.radius_pos)
          (by simpa using D₁.radius_pos)
        simp only [sheetFlip_zero, add_zero] at hp
        exact hpairs₁ pq hpq (by rw [hp, h]; exact hxX)⟩
    -- the arc begins on a radius
    obtain ⟨ε, hε, hnear⟩ : ∃ ε > (0 : ℝ), ∀ t : ℝ, t ∈ Icc (1 - ε) 1 →
        D₁.toFun i ((t : ℂ), 0) ∈ U ∧ (t : ℂ) ∉ D₁.centres i := by
      have hev : ∀ᶠ t : ℝ in 𝓝 1, D₁.toFun i ((t : ℂ), 0) ∈ U ∧ (t : ℂ) ∉ D₁.centres i := by
        have h2 : ((1 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D₁.radius :=
          ⟨by simp, mem_ball_self D₁.radius_pos⟩
        have hcont : ContinuousAt (fun t : ℝ => D₁.toFun i ((t : ℂ), 0)) 1 :=
          ContinuousAt.comp (g := D₁.toFun i) (by
            simpa using ((D₁.contMDiffOn i).continuousOn.continuousAt
              ((isOpen_ball.prod isOpen_ball).mem_nhds h2))) (by fun_prop)
        refine (hcont.eventually_mem (hU.mem_nhds ?_)).and
          ((Complex.continuous_ofReal.tendsto 1).eventually_mem
            ((D₁.finite_centres i).isClosed.isOpen_compl.mem_nhds ?_))
        · simpa [hrim₁ i 1 (by simp)] using (hrim i 1 (by simp)).2
        · rintro ⟨pq, hpq, h | h⟩ <;> have := D₁.norm_pairs pq hpq <;>
            rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by simp] at h <;>
            simp [h] at this <;> linarith [D₁.radius_pos]
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
      exact ⟨ε / 2, by positivity, fun t ht => h (by
        rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)⟩
    set t₀ : ℝ := max (1 - ε) (1 / 2)
    have ht₀ : t₀ ∈ Icc (1 - ε) 1 ∧ 0 ≤ t₀ ∧ t₀ < 1 := ⟨⟨le_max_left _ _,
      max_le (by linarith) (by norm_num)⟩, le_trans (by norm_num) (le_max_right _ _),
      max_lt (by linarith) (by norm_num)⟩
    have ht₀T : (t₀ : ℂ) ∈ T := ⟨⟨by
      rw [Complex.norm_real, Real.norm_of_nonneg ht₀.2.1]; exact ht₀.2.2, (hnear _ ht₀.1).1⟩,
      (hnear _ ht₀.1).2⟩
    have hpc : IsPathConnected T := hTo.isConnected_iff_isPathConnected.1 ⟨⟨x, hxT⟩, hTc⟩
    obtain ⟨l₂, hl₂⟩ := hpc.joinedIn _ ht₀T _ hxT
    refine ⟨(Path.segment (1 : ℂ) (t₀ : ℂ)).trans l₂, fun t => ?_⟩
    have hmem : ((Path.segment (1 : ℂ) (t₀ : ℂ)).trans l₂) t ∈
        segment ℝ (1 : ℂ) (t₀ : ℂ) ∪ T := by
      rw [Path.trans_apply]
      split_ifs
      · exact Or.inl (Path.range_segment (1 : ℂ) (t₀ : ℂ) ▸ mem_range_self _)
      · exact Or.inr (hl₂ _)
    rcases hmem with h | ⟨⟨h1, h2⟩, h3⟩
    · rw [segment_eq_image'] at h
      obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := h
      have hs' : ((Path.segment (1 : ℂ) (t₀ : ℂ)).trans l₂) t = ((1 - s * (1 - t₀) : ℝ) : ℂ) := by
        rw [← hs]; simp [Complex.real_smul]; ring
      obtain ⟨h4, h5⟩ := hnear (1 - s * (1 - t₀)) ⟨by nlinarith [ht₀.1.1],
        by nlinarith [ht₀.2.2]⟩
      rw [hs']
      refine ⟨?_, h4, h5⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [ht₀.2.1])]
      nlinarith [ht₀.2.2]
    · exact ⟨h1.le, h2, h3⟩
  choose arc harc using harc
  -- thin boxes miss the arcs
  let κ₀ : Type _ := Σ i, {x : ℂ | ‖x‖ < 1 ∧ D₁.toFun i (x, 0) ∈ X}
  have : ∀ i, Finite {x : ℂ | ‖x‖ < 1 ∧ D₁.toFun i (x, 0) ∈ X} := fun i =>
    ((hfin i).subset fun x (hx : ‖x‖ < 1 ∧ _) =>
      ⟨hx.1, hX₁ i x hx.1.le hx.2 ▸ hx.2⟩).to_subtype
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ D₁.radius ∧ ∀ (k : κ₀) (pq : D₁.pairs) (t : I),
      pq.1.1.1 = k.1 → r ≤ ‖arc k.1 k.2.1 k.2.2.1 k.2.2.2 t - pq.1.1.2‖ := by
    refine ((eventually_le_nhds D₁.radius_pos).filter_mono nhdsWithin_le_nhds).and
      (eventually_all.2 fun k => eventually_all.2 fun pq => ?_)
    by_cases hik : pq.1.1.1 = k.1
    · set l := arc k.1 k.2.1 k.2.2.1 k.2.2.2
      have hne : ∀ t, 0 < ‖l t - pq.1.1.2‖ := fun t => norm_pos_iff.2 (sub_ne_zero.2 fun h =>
        (harc k.1 k.2.1 k.2.2.1 k.2.2.2 t).2.2 ⟨pq.1, pq.2, Or.inl (Prod.ext hik h.symm)⟩)
      obtain ⟨t₁, -, ht₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        ((l.continuous.sub continuous_const).norm.continuousOn : ContinuousOn
          (fun t => ‖l t - pq.1.1.2‖) univ)
      filter_upwards [(eventually_le_nhds (hne t₁)).filter_mono nhdsWithin_le_nhds] with r hr t _
      exact hr.trans (ht₁ (mem_univ t))
    · exact .of_forall fun r t h => absurd h hik
  obtain ⟨r, ⟨hrD, hrarc⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨D₂, hfun, hr₂, hp₂, -, -⟩ := D₁.exists_radius hr hrD
  have hsupp : D₂.support = D₁.support := by
    simp only [PlumbedDiscs.support, PlumbedDiscs.disc, hfun]
  -- the disjoint dual discs at levels below zero
  have hY : J.interior M \ (U \ X)ᶜ = U \ X := by
    rw [Set.sdiff_compl]; exact inter_eq_right.2 (sdiff_subset.trans hUJ)
  have hneg' : IsNegligible (J.interior M \ (U \ X)ᶜ) D₁.support := by rw [hY]; exact hneg
  obtain ⟨S₁, N₁, δ, hN₁, hS₁, hlev, -, hdisj⟩ := DT₂.exists_dualDiscs_of_isNegligible hdim
    (hU.sdiff hX).isClosed_compl hpos hneg' (fun pq : {pq // pq ∈ D₂.pairs} => pq.1.2.1)
  -- tubing
  have hUarg : IsOpen (W \ X) := hW.sdiff hX
  have hDU : ∀ i, ∀ y ∈ ball (0 : ℂ) 1, D₂.toFun i (y, 0) ∈ (W \ X) ∪ P₀ := fun i y hy => by
    rw [mem_ball_zero_iff] at hy
    rw [hfun]
    by_cases hyX : D₁.toFun i (y, 0) ∈ X
    · have he := hX₁ i y hy.le hyX
      exact Or.inr (mem_iUnion.2 ⟨i, y, ⟨hy, he ▸ hyX⟩, he.symm⟩)
    · exact Or.inl ⟨hball₁ i y hy, hyX⟩
  obtain ⟨D', Φ, f, b, -, ⟨C, hCc, hCU, hCid⟩, hold, holdU, hpairs', -, -, hf⟩ :=
    D₂.exists_tubeAll (S := S₁) D₂.pairs subset_rfl id δ
      (disjoint_left.2 fun y hy h => hy.2 (hsupp ▸ h)) hUarg
      (fun y hy => by rw [hY] at hy; exact ⟨hUW hy.1.1, hy.1.2⟩) hP₀fin hDU
      hlev
      (fun k w hw => by
        have hre : (w + (N₁ : ℂ)).re ≤ 0 := by simp; linarith
        obtain ⟨x, hx, hxe⟩ := DT₂.mem_disc k.1.2.1 (w + (N₁ : ℂ)) hre
        rw [hfun, id, hS₁]
        refine ⟨x, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx) fun h => ?_),
          hxe⟩
        have hm := not_not.1 (DT₂.notMem k.1.2.1 (0, w + (N₁ : ℂ)))
        dsimp only at hxe
        rw [← hxe, hrim₁ _ x h] at hm
        exact hm.2 (hrim _ x h).1)
      (fun k w hw h => (not_not.1 (DT₂.notMem k.1.2.1 (0, w + (N₁ : ℂ)))).2
        (hP₀X (by rw [id, hS₁] at h; exact h)))
      (fun pq hpq h => hpairs₁ pq (hp₂ ▸ hpq) (hP₀X (hfun ▸ h)))
      (fun k k' hne => hdisj hne)
  rw [hfun] at hold holdU
  have hΦW : ∀ y, y ∈ W → Φ y ∈ W := fun y hy => by
    by_cases h' : Φ y ∈ C
    · exact (hCU h').1.1
    · rwa [← Φ.injective (hCid _ h')] at hy
  have hfar : ∀ i (x : ℂ), 1 ≤ ‖x‖ → ∀ pq ∈ D₂.pairs, pq.1.1 = i →
      D₂.radius ≤ ‖x - pq.1.2‖ := fun i x hx pq hpq _ => by
    linarith [(D₂.norm_pairs pq hpq).1, norm_le_norm_add_norm_sub' x pq.1.2]
  refine ⟨D', fun i x hx => by rw [hold i x 0 (hfar i x hx.ge), hrim₁ i x hx], fun i x hx => ?_,
    fun z hz => ?_, fun i x hx hxX => ?_⟩
  · rcases holdU i x (mem_closedBall_zero_iff.2 hx.le) with h | h
    · exact h ▸ hball₁ i x hx
    · exact h.1
  · rcases (hpairs' z).1 hz with ⟨h, h'⟩ | ⟨k, w, hw, rfl⟩
    · exact absurd h h'
    obtain ⟨hfc, hfx⟩ := hf k
    have hwn := (δ k).disc.norm_pairs w hw
    have hwr := (δ k).disc.radius_pos
    let s := Path.segment w.1.2 w.2.2
    have hs : ∀ t, ‖s t‖ ≤ 1 := fun t => mem_closedBall_zero_iff.1
      ((convex_closedBall (0 : ℂ) 1).segment_subset
        (mem_closedBall_zero_iff.2 (by linarith [hwn.1]))
        (mem_closedBall_zero_iff.2 (by linarith [hwn.2]))
        (Path.range_segment w.1.2 w.2.2 ▸ mem_range_self t))
    refine ⟨rfl, s.map hfc, fun t => ?_, ?_⟩
    · have h1 := (hfx (s t) (hs t)).1
      have h2 := (D₂.norm_pairs _ k.2).1
      show ‖f k (s t)‖ ≤ 1
      linarith [norm_le_norm_add_norm_sub' (f k (s t)) k.1.1.2]
    have hmem : ∀ t, (δ k).disc.toFun () (s t, 0) ∈ U := fun t => by
      have h := (δ k).support_subset
        (mem_iUnion.2 ⟨(), s t, mem_closedBall_zero_iff.2 (hs t), rfl⟩)
      exact ((Set.ext_iff.1 hY _).1 h.1).1
    have hcont : Continuous fun t => (δ k).disc.toFun () (s t, 0) :=
      ((δ k).disc.contMDiffOn ()).continuousOn.comp_continuous
        (f := fun t => (s t, (0 : ℂ))) (by fun_prop) fun t =>
          ⟨mem_ball_zero_iff.2 ((hs t).trans_lt one_lt_two), mem_ball_self hwr⟩
    have hp : (δ k).disc.toFun () (w.1.2, 0) = (δ k).disc.toFun () (w.2.2, 0) := by
      have := (δ k).disc.plumbed w hw 0 0 (by simpa) (by simpa)
      simpa [sheetFlip_zero] using this
    let p : ↥U := ⟨(δ k).disc.toFun () (w.1.2, 0), by simpa [s] using hmem 0⟩
    let c : Path p p :=
      { toFun := fun t => ⟨_, hmem t⟩
        continuous_toFun := hcont.subtype_mk _
        source' := Subtype.ext (by simp [p, s])
        target' := Subtype.ext (by simp [p, s, hp]) }
    let ΦW : C(↥W, ↥W) := ⟨fun y => ⟨Φ y, hΦW y y.2⟩,
      (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
    intro q c' hc'
    have hcq : ∀ t, c' t = ((c.map (continuous_inclusion hUW)).map ΦW.continuous) t := fun t =>
      Subtype.ext ((hc' t).trans (hfx (s t) (hs t)).2)
    have hq : q = ΦW (Set.inclusion hUW p) := by simpa using hcq 0
    subst hq
    rw [show c' = (c.map (continuous_inclusion hUW)).map ΦW.continuous from Path.ext (funext hcq)]
    exact (hnull p c).map ΦW
  · have hxe : D'.toFun i (x, 0) = D₁.toFun i (x, 0) :=
      (holdU i x (mem_closedBall_zero_iff.2 hx)).resolve_right fun h => h.2 hxX
    rcases hx.lt_or_eq with hx1 | hx1
    · rw [hxe] at hxX
      refine ⟨1, by simp, arc i x hx1 hxX, fun t => ?_⟩
      obtain ⟨h1, h2, -⟩ := harc i x hx1 hxX t
      refine ⟨h1, ?_⟩
      rw [hold i _ 0 fun pq hpq hi => by
        rw [hr₂]
        exact hrarc ⟨i, x, hx1, hxX⟩ ⟨pq, hp₂ ▸ hpq⟩ t hi]
      exact h2
    · refine ⟨x, hx1, Path.refl x, fun t => ⟨by simp [hx1], ?_⟩⟩
      simp only [Path.refl_apply]
      rw [hxe, hrim₁ i x hx1]
      exact (hrim i x hx1).2

end DiscEmbedding
