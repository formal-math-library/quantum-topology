/-
An average of the local identifications of the symmetric products in a family of complex
structures with the one at the base parameter.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.SmoothInFamily
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Averaging the local identifications

Each adapted chart identifies, near the tuples it covers, the symmetric product at the parameter
`t` with the one at the base parameter `t₀`.  With weights supported in a given neighbourhood `W`
of the tuples with a repeated point, and the identity as the remaining piece, the average of
these identifications in an embedding, followed by a retraction, is a map `G` that is smooth in
the family, is the identity at `t₀` and is the identity outside `W`.

## Main results

* `FloerAnalysis.SymFamily.IsComplexFamily.exists_weight`: a weight at a point, in the domain of
  one local identification.
* `FloerAnalysis.SymFamily.IsComplexFamily.exists_average`: the map `G`.
-/

open Set Function Filter SymmetricProductSpace
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.SymFamily.IsComplexFamily

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {κ : Type*} {T : Set ℝ} {U : κ → Set S} {φ : κ → ℝ → S → ℂ} {d : ℕ}
  {hA : IsComplexFamily T U φ} {p : ℝ × SymmetricProductSpace S d}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F F' : ℝ × SymmetricProductSpace S d → E}

theorem isSmoothAt_const {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] (c : Y) :
    hA.IsSmoothAt J (fun _ : ℝ × SymmetricProductSpace S d => c) p :=
  fun _ _ _ _ _ => contMDiffAt_const

theorem IsSmoothAt.add (h : hA.IsSmoothAt 𝓘(ℝ, E) F p) (h' : hA.IsSmoothAt 𝓘(ℝ, E) F' p) :
    hA.IsSmoothAt 𝓘(ℝ, E) (fun q => F q + F' q) p :=
  fun I V ψ a hp => (h I V ψ a hp).add (h' I V ψ a hp)

theorem IsSmoothAt.smul {f : ℝ × SymmetricProductSpace S d → ℝ}
    (h : hA.IsSmoothAt 𝓘(ℝ, ℝ) f p) (h' : hA.IsSmoothAt 𝓘(ℝ, E) F p) :
    hA.IsSmoothAt 𝓘(ℝ, E) (fun q => f q • F q) p :=
  fun I V ψ a hp => (h I V ψ a hp).smul (h' I V ψ a hp)

theorem IsSmoothAt.sum {ι : Type*} (s : Finset ι) {G : ι → ℝ × SymmetricProductSpace S d → E}
    (h : ∀ i ∈ s, hA.IsSmoothAt 𝓘(ℝ, E) (G i) p) :
    hA.IsSmoothAt 𝓘(ℝ, E) (fun q => ∑ i ∈ s, G i q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothAt_const (hA := hA) (J := 𝓘(ℝ, E)) (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A map that is smooth in the family is continuous. -/
theorem IsSmoothAt.continuousAt {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {G : ℝ × SymmetricProductSpace S d → Y}
    (h : hA.IsSmoothAt J G p) (hT : p.1 ∈ T) : ContinuousAt G p := by
  classical
  obtain ⟨I, V, ψ, ht, hF, a⟩ := hA.exists_adapted hT (points p.2).toFinset
  have hp : p ∈ a.chart.symSource d := ⟨ht, fun q hq => hF (Multiset.mem_toFinset.2 hq)⟩
  have hc : ContinuousAt (fun q : ℝ × SymmetricProductSpace S d => (q.1, a.chart.coord q.1 q.2))
      p := continuousAt_fst.prodMk
    (a.chart.continuousOn_coord.continuousAt ((a.chart.isOpen_symSource d).mem_nhds hp))
  refine (ContinuousAt.comp (g := fun y : ℝ × (Fin d → ℂ) => G (y.1, a.chart.point y.1 y.2))
    (f := fun q : ℝ × SymmetricProductSpace S d => (q.1, a.chart.coord q.1 q.2))
    (h I V ψ a hp).continuousAt hc).congr ?_
  filter_upwards [(a.chart.isOpen_symSource d).mem_nhds hp] with q hq
  rw [comp_apply, a.chart.point_coord hq]

/-- A weight near the base parameter: it is positive at the given point, supported in `W`, and
supported where the local identification by one adapted chart is defined. -/
theorem exists_weight {t₀ : ℝ} (ht₀ : t₀ ∈ T) {W : Set (SymmetricProductSpace S d)}
    (hW : IsOpen W) {x : SymmetricProductSpace S d} (hx : x ∈ W) :
    ∃ (J I : Set ℝ) (V : Set S) (ψ : ℝ → S → ℂ) (a : hA.IsAdapted I V ψ)
      (ρ : ℝ × SymmetricProductSpace S d → ℝ),
      IsOpen J ∧ t₀ ∈ J ∧ J ⊆ T ∧ t₀ ∈ I ∧ 0 < ρ (t₀, x) ∧ (∀ q, 0 ≤ ρ q) ∧
      (∀ q ∈ J ×ˢ univ, hA.IsSmoothAt 𝓘(ℝ, ℝ) ρ q) ∧ (∀ q, ρ q ≠ 0 → q.2 ∈ W) ∧
      ∀ q ∈ J ×ˢ univ, ρ =ᶠ[𝓝 q] 0 ∨
        q ∈ a.chart.symSource d ∧ (t₀, a.chart.coord q.1 q.2) ∈ a.chart.symTarget d := by
  classical
  obtain ⟨I, V, ψ, ht, hF, a⟩ := hA.exists_adapted ht₀ (points x).toFinset
  have hp : (t₀, x) ∈ a.chart.symSource d := ⟨ht, fun q hq => hF (Multiset.mem_toFinset.2 hq)⟩
  obtain ⟨e₀, he₀⟩ : ∃ e, e = a.chart.coord t₀ x := ⟨_, rfl⟩
  set N : Set (ℝ × (Fin d → ℂ)) :=
    (a.chart.symTarget d ∩ (fun y : ℝ × (Fin d → ℂ) => a.chart.point y.1 y.2) ⁻¹' W) ∩
      (fun y : ℝ × (Fin d → ℂ) => (t₀, y.2)) ⁻¹' a.chart.symTarget d with hNdef
  have hN : IsOpen N :=
    (a.chart.continuousOn_point.isOpen_inter_preimage (a.chart.isOpen_symTarget d) hW).inter
      ((a.chart.isOpen_symTarget d).preimage (continuous_const.prodMk continuous_snd))
  have hcm : (t₀, e₀) ∈ a.chart.symTarget d := by
    rw [he₀]
    exact a.chart.coord_mem hp
  have hpc : a.chart.point t₀ e₀ = x := by
    rw [he₀]
    have h := a.chart.point_coord hp
    dsimp only at h
    exact h
  have hmemN : (t₀, e₀) ∈ N := by
    refine ⟨⟨hcm, ?_⟩, hcm⟩
    rw [mem_preimage, hpc]
    exact hx
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds hmemN)
  let χ : ContDiffBump e₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  set K : Set (ℝ × SymmetricProductSpace S d) :=
    (fun y : ℝ × (Fin d → ℂ) => (y.1, a.chart.point y.1 y.2)) '' Metric.closedBall (t₀, e₀) δ
    with hK
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (continuousOn_fst.prodMk
      (a.chart.continuousOn_point.mono fun y hy => (hball hy).1.1))).isClosed
  have hKmem : ∀ q ∈ K, q ∈ a.chart.symSource d ∧
      (t₀, a.chart.coord q.1 q.2) ∈ a.chart.symTarget d ∧ q.2 ∈ W := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨a.chart.point_mem (hball hy).1.1, ?_, (hball hy).1.2⟩
    rw [a.chart.coord_point (hball hy).1.1]
    exact (hball hy).2
  let ρ : ℝ × SymmetricProductSpace S d → ℝ := fun q =>
    if q ∈ K then χ (a.chart.coord q.1 q.2) else 0
  have hsm : ∀ q ∈ Metric.ball t₀ δ ×ˢ (univ : Set (SymmetricProductSpace S d)), q ∈ K →
      ρ =ᶠ[𝓝 q] fun q' => χ (a.chart.coord q'.1 q'.2) := by
    intro q hq hqK
    filter_upwards [(a.chart.isOpen_symSource d).mem_nhds (hKmem q hqK).1,
      (Metric.isOpen_ball.prod isOpen_univ).mem_nhds hq] with q' hq' hqJ
    by_cases h : q' ∈ K
    · simp only [ρ, if_pos h]
    · simp only [ρ, if_neg h]
      by_contra h0
      have hq'e : a.chart.point q'.1 (a.chart.coord q'.1 q'.2) = q'.2 := a.chart.point_coord hq'
      refine h ⟨(q'.1, a.chart.coord q'.1 q'.2), ?_, congrArg (Prod.mk q'.1) hq'e⟩
      rw [← closedBall_prod_same]
      refine ⟨Metric.ball_subset_closedBall hqJ.1, ?_⟩
      have h1 : a.chart.coord q'.1 q'.2 ∈ Function.support χ := fun h' => h0 h'.symm
      rw [χ.support_eq] at h1
      exact Metric.ball_subset_closedBall h1
  refine ⟨Metric.ball t₀ δ ∩ T, I, V, ψ, a, ρ,
    Metric.isOpen_ball.inter (hA.chart (hA.cover (Classical.arbitrary S)).choose).isOpen_times,
    ⟨Metric.mem_ball_self hδ, ht₀⟩, inter_subset_right, ht, ?_, ?_, ?_, ?_, ?_⟩
  · have hxK : (t₀, x) ∈ K :=
      ⟨(t₀, e₀), Metric.mem_closedBall_self hδ.le, congrArg (Prod.mk t₀) hpc⟩
    simp only [ρ, if_pos hxK]
    rw [← he₀, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
    exact one_pos
  · intro q
    simp only [ρ]
    split
    · exact χ.nonneg
    · exact le_rfl
  · intro q hq
    by_cases hqK : q ∈ K
    · refine IsSmoothAt.congr ?_ (hsm q ⟨hq.1.1, hq.2⟩ hqK)
      exact IsSmoothAt.comp (g := χ) χ.contDiff.contMDiff.contMDiffAt
        (isSmoothAt_coord a (hKmem q hqK).1)
    · refine (isSmoothAt_const (0 : ℝ)).congr ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hqK] with q' hq'
      exact if_neg hq'
  · intro q hq
    simp only [ρ] at hq
    split at hq
    · next h => exact (hKmem q h).2.2
    · exact absurd rfl hq
  · intro q hq
    by_cases hqK : q ∈ K
    · exact Or.inr ⟨(hKmem q hqK).1, (hKmem q hqK).2.1⟩
    · left
      filter_upwards [hKc.isOpen_compl.mem_nhds hqK] with q' hq'
      exact if_neg hq'

omit [Nonempty S] in
/-- The tuples with a repeated point form a compact set in the symmetric product of a compact
surface, which is itself compact. -/
theorem compactSpace_and_isCompact_repeated [CompactSpace S] :
    CompactSpace (SymmetricProductSpace S d) ∧
      IsCompact {x : SymmetricProductSpace S d | ¬ (points x).Nodup} := by
  have hX : CompactSpace (SymmetricProductSpace S d) :=
    ⟨by
      rw [← mk_surjective.range_eq]
      exact isCompact_range SymmetricProductSpace.mk.continuous⟩
  refine ⟨hX, ?_⟩
  have h := (isOpen_setOf_nodup (S := S) (d := d)).isClosed_compl.isCompact
  exact h

/-- **The average.**  For a neighbourhood `W` of the tuples with a repeated point there are an
interval `J` of parameters around the base parameter and a map `G`, smooth in the family, that
is the identity at the base parameter and outside `W`. -/
theorem exists_average [CompactSpace S] {t₀ : ℝ} (hb : hA.IsBasedAt t₀) (ht₀ : t₀ ∈ T)
    {W : Set (SymmetricProductSpace S d)} (hW : IsOpen W)
    (hdiag : ∀ x, ¬ (points x).Nodup → x ∈ W) :
    ∃ (J : Set ℝ) (G : ℝ × SymmetricProductSpace S d → SymmetricProductSpace S d),
      IsOpen J ∧ t₀ ∈ J ∧ J ⊆ T ∧ (∀ x, G (t₀, x) = x) ∧
      (∀ t ∈ J, ∀ x ∉ W, G (t, x) = x) ∧
      ∀ q ∈ J ×ˢ univ, hA.IsSmoothAt 𝓘(ℝ, Fin d → ℂ) G q := by
  classical
  obtain ⟨hX, hD⟩ := compactSpace_and_isCompact_repeated (S := S) (d := d)
  -- the weights
  choose J₁ I V ψ a ρ hJ₁ htJ₁ hJ₁T htI hpos hnonneg hsm hsupp hdom using
    fun x : {x : SymmetricProductSpace S d // ¬ (points x).Nodup} =>
      exists_weight (hA := hA) ht₀ hW (hdiag x x.2)
  have hcont : ∀ i, ∀ q ∈ J₁ i ×ˢ (univ : Set (SymmetricProductSpace S d)),
      ContinuousAt (ρ i) q := fun i q hq => (hsm i q hq).continuousAt (hJ₁T i hq.1)
  have hcont₀ : ∀ i, Continuous fun x : SymmetricProductSpace S d => ρ i (t₀, x) := fun i =>
    continuous_iff_continuousAt.2 fun x =>
      (hcont i _ ⟨htJ₁ i, mem_univ _⟩).comp (Continuous.prodMk_right t₀).continuousAt
  obtain ⟨s, hs⟩ := hD.elim_finite_subcover (fun i => {x | 0 < ρ i (t₀, x)})
    (fun i => isOpen_lt continuous_const (hcont₀ i))
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hpos ⟨x, hx⟩⟩
  set σ : ℝ × SymmetricProductSpace S d → ℝ := fun q => ∑ i ∈ s, ρ i q with hσdef
  have hσ₀ : ∀ q, 0 ≤ σ q := fun q => Finset.sum_nonneg fun i _ => hnonneg i q
  set J₀ : Set ℝ := T ∩ ⋂ i ∈ s, J₁ i with hJ₀def
  have hJ₀ : IsOpen J₀ :=
    (hA.chart (hA.cover (Classical.arbitrary S)).choose).isOpen_times.inter
      (isOpen_biInter_finset fun i _ => hJ₁ i)
  have htJ₀ : t₀ ∈ J₀ := ⟨ht₀, mem_iInter₂.2 fun i _ => htJ₁ i⟩
  have hmemJ : ∀ {q : ℝ × SymmetricProductSpace S d}, q.1 ∈ J₀ → ∀ i ∈ s,
      q ∈ J₁ i ×ˢ (univ : Set (SymmetricProductSpace S d)) :=
    fun {q} hq i hi => ⟨mem_iInter₂.1 hq.2 i hi, mem_univ _⟩
  have hσsm : ∀ q, q.1 ∈ J₀ → hA.IsSmoothAt 𝓘(ℝ, ℝ) σ q := fun q hq =>
    IsSmoothAt.sum s fun i hi => hsm i q (hmemJ hq i hi)
  have hσc : ∀ q, q.1 ∈ J₀ → ContinuousAt σ q := fun q hq => (hσsm q hq).continuousAt hq.1
  obtain ⟨c, hc, hcσ⟩ : ∃ c, (0 : ℝ) < c ∧ ∀ x : SymmetricProductSpace S d,
      ¬ (points x).Nodup → c ≤ σ (t₀, x) := by
    obtain ⟨c, hc, h⟩ := hD.exists_forall_le' (a := (0 : ℝ))
      (f := fun x => σ (t₀, x)) (continuous_iff_continuousAt.2 fun x =>
        (hσc (t₀, x) htJ₀).comp (Continuous.prodMk_right t₀).continuousAt).continuousOn
      fun x hx => by
      obtain ⟨i, hi, hix⟩ := mem_iUnion₂.1 (hs hx)
      exact hix.trans_le (Finset.single_le_sum (fun j _ => hnonneg j _) hi)
    exact ⟨c, hc, h⟩
  set h : ℝ × SymmetricProductSpace S d → ℝ :=
    fun q => Real.smoothTransition ((c / 2 - σ q) / (c / 2)) with hhdef
  have hsum : ∀ q, 0 < h q + σ q := by
    intro q
    rcases (hσ₀ q).lt_or_eq with hlt | heq
    · exact add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _) hlt
    · simp only [hhdef, ← heq, sub_zero, add_zero]
      rw [div_self (half_pos hc).ne', Real.smoothTransition.one]
      exact one_pos
  -- the embedding and the retraction
  have hne : Nonempty (SymmetricProductSpace S d) :=
    ⟨SymmetricProductSpace.mk fun _ => Classical.arbitrary S⟩
  obtain ⟨M', _, _, _, ⟨Θ⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace
    (I := 𝓘(ℝ, Fin d → ℂ)) (n := Module.finrank ℝ (Fin d → ℂ)) rfl ∞
    (SymmetricProductSpace S d)
  have : CompactSpace M' := Θ.toHomeomorph.compactSpace
  have : T2Space M' := Θ.toHomeomorph.t2Space
  have : Nonempty M' := ⟨Θ hne.some⟩
  obtain ⟨N, j, Ur, r, hj, hUr, hr, hjU, hrj⟩ := Manifold.exists_smooth_retraction
    (n := Module.finrank ℝ (Fin d → ℂ)) (M := M')
  let emb : SymmetricProductSpace S d → EuclideanSpace ℝ (Fin N) := fun x => j (Θ x)
  have hemb : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ emb :=
    hj.comp Θ.contMDiff
  let ret : EuclideanSpace ℝ (Fin N) → SymmetricProductSpace S d := fun v => Θ.symm (r v)
  have hret : ∀ v ∈ Ur, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, Fin d → ℂ) ∞ ret v :=
    fun v hv => Θ.symm.contMDiff.contMDiffAt.comp v (hr.contMDiffAt (hUr.mem_nhds hv))
  have hretemb : ∀ x, ret (emb x) = x := fun x => by
    simp only [ret, emb, hrj, Diffeomorph.symm_apply_apply]
  let L : {x : SymmetricProductSpace S d // ¬ (points x).Nodup} →
      ℝ × SymmetricProductSpace S d → SymmetricProductSpace S d :=
    fun i q => (a i).chart.point t₀ ((a i).chart.coord q.1 q.2)
  set val : ℝ × SymmetricProductSpace S d → EuclideanSpace ℝ (Fin N) := fun q =>
    (h q + σ q)⁻¹ • (h q • emb q.2 + ∑ i ∈ s, ρ i q • emb (L i q)) with hval
  -- the parameters at which the tuples with a repeated point carry a positive weight
  set J₂ : Set ℝ := J₀ ∩ interior {t | ∀ x : SymmetricProductSpace S d,
    ¬ (points x).Nodup → c / 2 < σ (t, x)} with hJ₂def
  have htJ₂ : t₀ ∈ J₂ := by
    refine ⟨htJ₀, mem_interior_iff_mem_nhds.2 ?_⟩
    refine hD.eventually_forall_of_forall_eventually (P := fun t x => c / 2 < σ (t, x))
      fun x hx => ?_
    exact (hσc (t₀, x) htJ₀).eventually (lt_mem_nhds ((half_lt_self hc).trans_le (hcσ x hx)))
  have hvalsm : ∀ q, q.1 ∈ J₂ → hA.IsSmoothAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) val q := by
    intro q hq
    have hhsm : hA.IsSmoothAt 𝓘(ℝ, ℝ) h q :=
      IsSmoothAt.comp (g := fun u : ℝ => Real.smoothTransition ((c / 2 - u) / (c / 2)))
        ((Real.smoothTransition.contDiff.comp
          ((contDiff_const.sub contDiff_id).div_const _)).contMDiff.contMDiffAt) (hσsm q hq.1)
    have hfirst : hA.IsSmoothAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (fun q' => h q' • emb q'.2) q := by
      by_cases hn : (points q.2).Nodup
      · exact hhsm.smul (IsSmoothAt.comp (g := emb) hemb.contMDiffAt
          (isSmoothAt_snd hq.1.1 hn))
      · refine (isSmoothAt_const (0 : EuclideanSpace ℝ (Fin N))).congr ?_
        filter_upwards [(hσc q hq.1).eventually
          (lt_mem_nhds ((interior_subset hq.2 :) q.2 hn))] with q' hq'
        simp only [hhdef]
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hc).le), zero_smul]
    have hinv : hA.IsSmoothAt 𝓘(ℝ, ℝ) (fun q' => (h q' + σ q')⁻¹) q :=
      IsSmoothAt.comp (g := fun u : ℝ => u⁻¹)
        (contDiffAt_inv ℝ (hsum q).ne').contMDiffAt (hhsm.add (hσsm q hq.1))
    refine hinv.smul (hfirst.add (IsSmoothAt.sum s fun i hi => ?_))
    rcases hdom i q (hmemJ hq.1 i hi) with h0 | ⟨hs', ht'⟩
    · refine (isSmoothAt_const (0 : EuclideanSpace ℝ (Fin N))).congr ?_
      filter_upwards [h0] with q' hq'
      rw [hq', Pi.zero_apply, zero_smul]
    · exact (hsm i q (hmemJ hq.1 i hi)).smul (IsSmoothAt.comp (g := emb) hemb.contMDiffAt
        (isSmoothAt_localId hb (a i) (htI i) hs' ht'))
  have hval₀ : ∀ x, val (t₀, x) = emb x := by
    intro x
    have hterm : ∀ i ∈ s, ρ i (t₀, x) • emb (L i (t₀, x)) = ρ i (t₀, x) • emb x := by
      intro i _
      rcases eq_or_ne (ρ i (t₀, x)) 0 with h0 | h0
      · simp [h0]
      · rcases hdom i (t₀, x) ⟨htJ₁ i, mem_univ _⟩ with h1 | ⟨hs', -⟩
        · exact absurd h1.self_of_nhds h0
        · simp only [L, (a i).chart.point_coord hs']
    simp only [hval, Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← add_smul, smul_smul]
    rw [inv_mul_cancel₀ (hsum (t₀, x)).ne', one_smul]
  -- the parameters at which the average stays in the domain of the retraction
  set J₃ : Set ℝ := interior (J₂ ∩ {t | ∀ x, val (t, x) ∈ Ur}) with hJ₃def
  have htJ₃ : t₀ ∈ J₃ := by
    refine mem_interior_iff_mem_nhds.2 (inter_mem ((hJ₀.inter isOpen_interior).mem_nhds htJ₂) ?_)
    have := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t (x : SymmetricProductSpace S d) => val (t, x) ∈ Ur) (x₀ := t₀) fun x _ =>
        ((hvalsm (t₀, x) htJ₂).continuousAt ht₀).preimage_mem_nhds
          (hUr.mem_nhds (by rw [hval₀]; exact hjU _))
    filter_upwards [this] with t ht x using ht x (mem_univ x)
  refine ⟨J₃, fun q => ret (val q), isOpen_interior, htJ₃,
    fun t ht => (interior_subset ht).1.1.1, 
    fun x => show ret (val (t₀, x)) = x by rw [hval₀, hretemb], ?_, ?_⟩
  · intro t _ x hx
    have hρ : ∀ i ∈ s, ρ i (t, x) = 0 := fun i _ => by_contra fun h0 => hx (hsupp i _ h0)
    have hσ0 : σ (t, x) = 0 := Finset.sum_eq_zero hρ
    have hh1 : h (t, x) = 1 := by
      simp only [hhdef, hσ0, sub_zero]
      rw [div_self (half_pos hc).ne', Real.smoothTransition.one]
    have h1 : val (t, x) = emb x := by
      simp only [hval, hh1, hσ0, add_zero, inv_one, one_smul]
      rw [Finset.sum_eq_zero fun i hi => by rw [hρ i hi, zero_smul], add_zero]
    show ret (val (t, x)) = x
    rw [h1, hretemb]
  · intro q hq
    exact IsSmoothAt.comp (g := ret) (hret _ ((interior_subset hq.1).2 q.2))
      (hvalsm q (interior_subset hq.1).1)

end FloerAnalysis.SymFamily.IsComplexFamily
