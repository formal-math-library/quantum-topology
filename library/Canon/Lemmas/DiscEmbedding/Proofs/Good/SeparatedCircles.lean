/-
The circles of the corners of caps in a thin component, separated.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.FinSurfaces
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Loops
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Plan
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered
import Canon.Lemmas.DiscEmbedding.Good.UpperOpens
import Canon.Lemmas.DiscEmbedding.Grope.StoreySurfaces
import Canon.Lemmas.DiscEmbedding.Good.TraceGeneration
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CollarOrientation
import Canon.Lemmas.DiscEmbedding.Proofs.Good.ExactCollars
import Canon.Lemmas.DiscEmbedding.Proofs.Good.FiniteMeeting
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RoomDiscs
import Canon.Lemmas.DiscEmbedding.Proofs.Good.SeparatedRoom
import Canon.Lemmas.DiscEmbedding.Proofs.Good.TraceDiscsShift

/-!
# The circles of the corners of caps in a thin component

Let caps be negligible in a component `U` of a thin set about an upper part of their storey, less
the body, and let their double point loops die in `U` together with thin discs whose traces in `U`
are collars.  The circles of the corners of the caps are then in the normal closure of the rims of
these discs, so they bound discs with connected traces in `U`; made exact and separated, these give
a thin set about the upper part with null loops off the body, in one component of which the caps
have null double point loops.

## Main results

* `DiscEmbedding.IsStorey.exists_separatedNbhd`: the thin set.
-/

open Set Metric Function Module
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

/-- An annulus is connected. -/
theorem isPreconnected_collarTrace {ε : ℝ} (hε : ε < 1) :
    IsPreconnected {x : ℂ | 1 - ε < ‖x‖ ∧ ‖x‖ < 1} := by
  have hpolar : {x : ℂ | 1 - ε < ‖x‖ ∧ ‖x‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
        (Ioo (1 - ε) 1 ×ˢ univ) := by
    ext x
    constructor
    · intro hx
      exact ⟨(‖x‖, x.arg), ⟨hx, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I x⟩
    · rintro ⟨⟨r, a⟩, ⟨hr, -⟩, rfl⟩
      show 1 - ε < ‖_‖ ∧ ‖_‖ < 1
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr.1] : (0 : ℝ) ≤ r)]
      exact hr
  rw [hpolar]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C C' : PlumbedDiscs J M ι}

/-- Discs which agree in the boxes have the same circles round the double points. -/
theorem crossCircle_congr (P : C.CornerPlan) (P' : C'.CornerPlan) (hs : P'.scale = P.scale)
    {pq : (ι × ℂ) × (ι × ℂ)}
    (hbox : ∀ a b : ℂ, ‖a‖ < 8 * P.scale →
      C'.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) = C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)))
    {η : ℝ} (hη : 0 < η) (hηt : η ≤ P.scale) (j : ℤ) :
    P'.crossCircle η j pq = P.crossCircle η j pq := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  funext ⟨z, w⟩
  have him : |OpenPartialHomeomorph.univBall (0 : ℝ) η z.im| < P.scale := by
    have := univBall_mem_ball (0 : ℝ) hη z.im
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at this
    linarith
  simp only [crossCircle, PairTube.bandCircle, crossMap, crossTurn, hs, crossPlace]
  refine hbox _ _ ?_
  have h := (P.norm_crossPlace (z := (z.re : ℂ) +
    (OpenPartialHomeomorph.univBall (0 : ℝ) η z.im : ℂ) * Complex.I) (by simpa using him)).2.2
  simp only [crossPlace] at h
  exact h.trans_le (by linarith)

end PlumbedDiscs.CornerPlan

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation (𝓡∂ 4) M} {X S : Set M}
  {P : Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)} {κ : Type} {C : κ → ℂ × ℂ → M} {n : ℕ}

omit [SecondCountableTopology M] in
/-- **Trace discs on the circles of the corners.**  Trimmed discs `E` in the component `U` whose
double point loops die with thin discs with collar traces give discs on the gathered circles of
their corners with connected traces in `U`, meeting what lies under them in finitely many points,
and with dual tori off it. -/
theorem exists_traceMeeting {ι α : Type} [Finite ι] [Finite α] {ι' : α → Type} [∀ a, Finite (ι' a)]
    (F : ∀ a, PlumbedDiscs (𝓡∂ 4) M (ι' a)) {E : PlumbedDiscs (𝓡∂ 4) M ι} (Q : E.CornerPlan)
    (hEor' : E.PreservesOrientation ν o) {W U A : Set M} (hW : IsOpen W)
    (hWi : W ⊆ (𝓡∂ 4).interior M) (hU : IsOpen U) (hUc : IsPathConnected U) (hUW : U ⊆ W)
    (hAc : IsCompact A) (hAF : A ⊆ ⋃ a, (F a).support) (hAW : A ∩ W ⊆ U)
    (hEopen : ∀ i x, ‖x‖ < 1 → E.toFun i (x, 0) ∈ U \ A)
    (hErim : ∀ i x, ‖x‖ = 1 → E.toFun i (x, 0) ∈ A) (hQbox : Q.BoxesIn (U \ A))
    (hneg : IsNegligible U (A ∪ E.support)) {ι₀ : Type} [Finite ι₀]
    (D₀ : PlumbedDiscs (𝓡∂ 4) M ι₀) (hD₀ : D₀.support ⊆ W)
    (hor₀ : D₀.PreservesOrientation ν o) {ε η₀ : ℝ} (hε0 : 0 < ε) (hε : ε < 1) (hη₀ : 0 < η₀)
    (hηr : η₀ ≤ D₀.radius)
    (hpairs : ∀ pq ∈ D₀.pairs, ‖pq.1.2‖ + D₀.radius ≤ 1 - ε ∧ ‖pq.2.2‖ + D₀.radius ≤ 1 - ε)
    (hcollar : ∀ i x v, 1 - ε < ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ < η₀ → D₀.toFun i (x, v) ∈ U)
    (htrace : ∀ i v, ‖v‖ < η₀ →
      {x : ℂ | ‖x‖ < 1 ∧ D₀.toFun i (x, v) ∈ U} = {x | 1 - ε < ‖x‖ ∧ ‖x‖ < 1})
    (hnull : E.HasNullDoubleLoops
      (U ∪ ⋃ i, D₀.toFun i '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) η₀))) :
    ∃ D : PlumbedDiscs (𝓡∂ 4) M E.pairs, D.PreservesOrientation ν o ∧
      (∀ k s, D.toFun k (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0) =
        Q.loop k.1 ((cornerGather s : ℂ), 0)) ∧
      (∀ k x, ‖x‖ < 1 → D.toFun k (x, 0) ∈ W) ∧
      (∀ k, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun k (x, 0) ∈ U}) ∧
      (∀ k, {x : ℂ | ‖x‖ < 1 ∧ D.toFun k (x, 0) ∈ A ∪ E.support ∪ Q.fins}.Finite) ∧
      (∀ z ∈ D.pairs, D.toFun z.1.1 (z.1.2, 0) ∉ A ∪ E.support ∪ Q.fins) ∧
      Nonempty (DualTori (𝓡∂ 4) (U \ (A ∪ E.support ∪ Q.fins))ᶜ D) := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have ht := Q.scale_pos.1
  obtain ⟨η₁, ⟨hη₁0, hη₁⟩, hexactCollars⟩ := Q.exists_exactCollars_gathered (κ := E.pairs)
  obtain ⟨η, htube, hη, hηt⟩ := (Q.eventually_isTube.and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < min η₁ (Q.scale / 4) by positivity))).exists
  have hηη₁ : η ≤ η₁ := by linarith [min_le_left η₁ (Q.scale / 4)]
  replace hηt : 4 * η ≤ Q.scale := by linarith [min_le_right η₁ (Q.scale / 4)]
  have hUA : IsOpen (U \ A) := hU.sdiff hAc.isClosed
  have hfins : ∀ pq ∈ E.pairs, Q.fin pq ⊆ U \ A := fun pq hpq => hQbox.fin_subset hpq
  have hfinsU : Q.fins ⊆ U \ A := iUnion₂_subset hfins
  set Θ := ⋃ i, D₀.toFun i '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) η₀)
  have hline0 : ∀ pq ∈ E.pairs, IsNullIn (U ∪ Θ) (Q.gatheredCircle η pq) 0 1 0 := fun pq hpq =>
    Q.isNullIn_gatheredCircle_line hpq (fun x hx => Or.inl (hEopen _ x hx).1)
      (fun y hy => Or.inl (hfins pq hpq hy).1) hnull
  have hlineU : ∀ pq ∈ E.pairs, ∀ s : ℝ, Q.loop pq ((s : ℂ), 0) ∈ U := fun pq hpq s => by
    obtain ⟨α, -, hα, -, -⟩ := Q.exists_homotopic_doubleLoop hpq
      (fun x hx => (hEopen _ x hx).1) (fun y hy => (hfins pq hpq hy).1)
    exact hα s ▸ (α _).2
  set Cg : E.pairs → ℂ × ℂ → M := fun k => Q.gatheredCircle η k.1
  have hCg : ∀ k, IsTube (𝓡∂ 4) circlePeriods (Cg k) := fun k =>
    Q.isTube_gatheredCircle (htube _ k.2).1
  have hCgU : ∀ k (s : ℝ), Cg k ((s : ℂ), 0) ∈ U := fun k s => by
    rw [show Cg k ((s : ℂ), 0) = _ from Q.gatheredCircle_line η s]
    exact hlineU _ k.2 _
  have hdisj : Pairwise fun k l => ∀ s t : ℝ, Cg k ((s : ℂ), 0) ≠ Cg l ((t : ℂ), 0) :=
    fun k l hkl s t he => by
    simp only [Cg, Q.gatheredCircle_line] at he
    exact hkl (Subtype.ext (Q.eq_of_loop_line k.2 l.2 he).1)
  obtain ⟨y, hy⟩ := hUc.nonempty
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  have hold : ∀ i, ∃ γ : C(Circle, ↥U), ∀ s : ℝ, (γ (Circle.exp (2 * Real.pi * s)) : M) =
      D₀.toFun i (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0) := fun i => by
    have hm : ∀ z : Circle, D₀.toFun i ((z : ℂ), 0) ∈ U := fun z =>
      hcollar i _ 0 (by rw [Circle.norm_coe]; linarith) (Circle.norm_coe z).le (by simpa using hη₀)
    refine ⟨⟨fun z => ⟨_, hm z⟩, Continuous.subtype_mk
      ((D₀.contMDiffOn i).continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun z =>
        ⟨mem_ball_zero_iff.2 ((Circle.norm_coe z).trans_lt one_lt_two),
          mem_ball_self D₀.radius_pos⟩) _⟩,
      fun s => ?_⟩
    show D₀.toFun i ((Circle.exp (2 * Real.pi * s) : ℂ), 0) = _
    rw [Circle.coe_exp]
  choose old hold using hold
  have hnew : ∀ k : E.pairs, ∃ (γ : C(Circle, ↥U)) (a : FundamentalGroup ↥U ⟨y, hy⟩),
      (∀ s : ℝ, (γ (Circle.exp (2 * Real.pi * s)) : M) = Cg k ((s : ℂ), 0)) ∧
      FundamentalGroup.RepresentsLoop a γ ∧
        a ∈ Subgroup.normalClosure {b | ∃ i, FundamentalGroup.RepresentsLoop b (old i)} :=
      fun k => by
    obtain ⟨γ, hγ, hγn⟩ := hline0 _ k.2
    have hγU : ∀ z, (γ z : M) ∈ U := fun z => by
      obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
      rw [hγ]
      simpa using hCgU k t
    let γ' : C(Circle, ↥U) := ⟨fun z => ⟨γ z, hγU z⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop (⟨y, hy⟩ : ↥U) γ'
    refine ⟨γ', a, fun s => (hγ s).trans (by simp [Cg]), ha,
      D₀.mem_normalClosure_rims_of_null hU hUc hε
      hηr htrace hpairs old hold ?_⟩
    refine (ha.map _).eq_one_iff_nullhomotopic.2 ?_
    rw [show (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ Θ)).comp γ' = γ from
      ContinuousMap.ext fun z => rfl]
    exact hγn
  choose new cls hnewv hcls hmem using hnew
  obtain ⟨D₁, j, hD₁W, hD₁col, hD₁tr⟩ := exists_traceDiscs hU hW hWi hUW D₀ hD₀ hor₀
    (δ := min ε η₀) (lt_min hε0 hη₀)
    (fun i x hx hx1 => hcollar i x 0 (by linarith [min_le_left ε η₀]) hx1 (by simpa using hη₀))
    (fun i v hv => by
      rw [htrace i v (hv.trans_le (min_le_right _ _))]
      exact isPreconnected_collarTrace hε)
    hCg (fun k => Q.preservesAt_gatheredCircle hEor' k.2 hη (by linarith)) hCgU hdisj old hold new
    hnewv hcls hmem
  -- exact collars
  obtain ⟨E', Q', Φ, KΦ, ⟨hpE, -, hrE⟩, ⟨-, -, -, hscale⟩, hcore, hbox', -, ⟨hsupp, hfinsQ⟩, hloopQ,
    ⟨-, hKΦU, hΦ⟩, hexact, horient, hnear⟩ := hexactCollars D₁ id injective_id j η ⟨hη, hηη₁⟩
      (fun k => (htube _ k.2).1) U hU hCgU hD₁col
  obtain ⟨hE'or, hD₂or⟩ := horient hEor'
  set D₂ := D₁.map Φ
  have hΦU : ∀ p, Φ p ∈ U ↔ p ∈ U := fun p => by
    by_cases hp : p ∈ U
    · refine iff_of_true ?_ hp
      by_contra hno
      have := Φ.injective (hΦ _ fun hK => hno (hKΦU hK))
      exact hno (by rwa [show Φ p = p from this])
    · rw [hΦ p fun hK => hp (hKΦU hK)]
  have hΦW : ∀ p ∈ W, Φ p ∈ W := fun p hp => by
    by_cases hpU : p ∈ U
    · exact hUW ((hΦU p).2 hpU)
    · rwa [hΦ p fun hK => hpU (hKΦU hK)]
  have hD₂W : ∀ i (x : ℂ), ‖x‖ ≤ 1 → D₂.toFun i (x, 0) ∈ W := fun i x hx =>
    hΦW _ (hD₁W (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx, rfl⟩))
  -- finitely many meetings with the caps and the filled corners
  obtain ⟨ns, ms, Sd, γd, hSd, hγd, hcover, hγsub, hcross⟩ := Q'.exists_discs_arcs F
  set X₂ := A ∪ E.support ∪ Q.fins with hX₂
  have hXWU : ∀ p ∈ X₂, p ∈ W → p ∈ U := fun p hp hpW => hp.elim (fun hp => hp.elim
    (fun hp => hAW ⟨hp, hpW⟩) fun hp => by
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
      exacts [(hEopen i x hlt).1, hAW ⟨hErim i x heq, hpW⟩]) fun hp => (hfinsU hp).1
  obtain ⟨r, hr, hroff⟩ := hnear (U \ A) A hQbox hAc.isClosed
    (disjoint_left.2 fun p hp => hp.2) fun i x hx => (hEopen i x hx).2
  obtain ⟨D₃, K₃, -, hK₃U, hmove, hD₃or, hD₃U, hfinite, hmiss, hpairsX⟩ :=
    D₂.exists_finiteMeeting (hD₂or hdim) hU hSd hγd (X := X₂)
      ((hAc.isClosed.union E.isClosed_support).union
        (E.pairs.finite_toSet.isCompact_biUnion fun _ hpq => Q.isCompact_fin hpq).isClosed)
      (fun p hp => hcover (hp.elim (fun hp => hp.elim (fun hp => Or.inl (Or.inl (hAF hp)))
        fun hp => Or.inl (Or.inr (hsupp.symm ▸ hp))) fun hp => Or.inr (hfinsQ.symm ▸ hp)))
      (fun t p hp => Or.inl (Or.inr (hsupp ▸ hγsub t hp)))
      (fun i x hx hm => hXWU _ hm (hD₂W i x hx.le))
      ⟨r, hr, fun k x hx hx1 hm => hroff k x hx hx1
        (hm.elim (fun hm => hm.imp_right Or.inl) fun hm => Or.inr (Or.inr hm))⟩
  -- dual tori
  have hD₃col : ∀ k, D₃.HasCollar k (Q'.gatheredCircle η k.1) := fun k =>
    hmove.hasCollar (hexact k).2
  have hXU : IsNegligible U (E'.support ∪ Q'.fins ∪ A) := by
    rw [hsupp, hfinsQ, union_right_comm, union_comm E.support]
    refine hneg.union ?_
    rw [← Set.sdiff_sdiff]
    exact Q.isNegligible_fins hUA hfinsU
  obtain ⟨DT⟩ := Q'.nonempty_dualTori hU (hUW.trans hWi)
    (fun pq hpq a ha => hcore _ _ ▸ (hEopen _ _ ((norm_add_le _ _).trans_lt (by
      linarith [(E.norm_pairs pq (hpE ▸ hpq)).1, Q.scale_pos.2.1]))).1)
    D₃ (fun k => ⟨k.1, hpE.symm ▸ k.2⟩)
    (fun k l hkl => Subtype.ext (congrArg (fun z : E'.pairs => z.1) hkl)) hAc.isClosed
    (fun k a _ ha => hcore _ _ ▸ (hEopen _ _ ((norm_add_le _ _).trans_lt (by
      linarith [(E.norm_pairs k.1 k.2).1, Q.scale_pos.2.1]))).2) hXU hη (by rwa [hscale])
    (fun _ => 0)
    (fun k => by
      rw [Q.crossCircle_congr Q' hscale (hbox' _ k.2) hη (by linarith) 0]
      exact (htube _ k.2).2 0)
    (fun k => by rw [turnCircle_zero]; exact hD₃col k)
    fun i k x hx s he => by
      obtain ⟨t, ht⟩ := mem_iUnion.1 (hcross k.1 (hpE.symm ▸ k.2) s)
      exact hmiss t i x hx (he ▸ ht)
  refine ⟨D₃, hD₃or, fun k s => ?_, fun k x hx => ?_, fun k => ?_, hfinite, hpairsX, ⟨?_⟩⟩
  · obtain ⟨δ, hδ, hc⟩ := hD₃col k
    have := hc s 0 0 (by simpa using hδ) (by simpa using hδ)
    rw [sub_zero, Complex.ofReal_one, one_mul] at this
    rw [this, show ((⟨s, (0 : ℂ).re⟩, ⟨(0 : ℝ), (0 : ℂ).im⟩) : ℂ × ℂ) = ((s : ℂ), 0) from rfl,
      Q'.gatheredCircle_line, hloopQ _ k.2]
  · rcases hmove.core k x hx.le with e | ⟨-, m⟩
    exacts [e.symm ▸ hD₂W k x hx.le, hUW (hK₃U m)]
  · refine (congrArg IsPreconnected (Set.ext fun x => and_congr_right fun hx => ?_)).mpr
      (hD₁tr k)
    exact (hD₃U k x hx.le).trans (hΦU _)
  · rwa [show X₂ = E'.support ∪ Q'.fins ∪ A by
      rw [hX₂, hsupp, hfinsQ, union_comm A, union_right_comm]]

/-- **The circles of the corners separated.**  A thin open set about an upper part with null loops
off the body, in a component of which the caps have null double point loops. -/
theorem IsStorey.exists_separatedNbhd (h : IsStorey (𝓡∂ 4) X C n P S) (hn : 6 ≤ n)
    (hC : ∀ k, IsTube (𝓡∂ 4) circlePeriods (C k)) (hX : IsClosed X)
    (hor : ∀ d ∈ P, d.2.PreservesOrientation ν o)
    (hWc : IsPathConnected (((𝓡∂ 4).interior M \ X) \ storeyBody P S))
    {T : ℕ → Set M} (hT : T (n - 2) ⊆ storeyBody P S)
    (hcut : IsUpperCut (𝓡∂ 4) X P S n fun j => T j ∪ ⋃ d ∈ P, d.2.support)
    {U₁ U : Set M} (hU₁ : IsOpen U₁) (hU₁i : U₁ ⊆ (𝓡∂ 4).interior M)
    (hU₁W : U₁ \ storeyBody P S ⊆ ((𝓡∂ 4).interior M \ X) \ storeyBody P S)
    (hKU₁ : T (n - 2) ∪ (⋃ d ∈ P, d.2.support) ⊆ U₁)
    (hloops : ∀ γ : C(Circle, ↥(((𝓡∂ 4).interior M \ X) \ storeyBody P S)),
      (∀ z, (γ z : M) ∈ U₁) → γ.Nullhomotopic)
    (hU : IsOpen U) (hUc : IsPathConnected U) (hUU₁ : U ⊆ U₁ \ storeyBody P S)
    (hrest : IsOpen ((U₁ \ storeyBody P S) \ U))
    (hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ U)
    (hneg : IsNegligible U (⋃ d ∈ P, d.2.support))
    (hnegW : IsNegligible (((𝓡∂ 4).interior M \ X) \ storeyBody P S) (⋃ d ∈ P, d.2.support))
    {ι₀ : Type} [Finite ι₀] (D₀ : PlumbedDiscs (𝓡∂ 4) M ι₀)
    (hD₀ : D₀.support ⊆ ((𝓡∂ 4).interior M \ X) \ storeyBody P S)
    (hor₀ : D₀.PreservesOrientation ν o) {ε η₀ : ℝ} (hε0 : 0 < ε) (hε : ε < 1) (hη₀ : 0 < η₀)
    (hηr : η₀ ≤ D₀.radius)
    (hpairs : ∀ pq ∈ D₀.pairs, ‖pq.1.2‖ + D₀.radius ≤ 1 - ε ∧ ‖pq.2.2‖ + D₀.radius ≤ 1 - ε)
    (hcollar : ∀ i x v, 1 - ε < ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ < η₀ → D₀.toFun i (x, v) ∈ U)
    (htrace : ∀ i v, ‖v‖ < η₀ →
      {x : ℂ | ‖x‖ < 1 ∧ D₀.toFun i (x, v) ∈ U} = {x | 1 - ε < ‖x‖ ∧ ‖x‖ < 1})
    (hnull : ∀ d ∈ P, d.2.HasNullDoubleLoops
      (U ∪ ⋃ i, D₀.toFun i '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) η₀))) :
    ∃ (N V : Set M) (k₀ : M), IsOpen N ∧ T (n - 2) ∪ (⋃ d ∈ P, d.2.support) ⊆ N ∧
      N ⊆ (𝓡∂ 4).interior M ∧ IsOpen V ∧ k₀ ∈ V ∧
      V ⊆ ((𝓡∂ 4).interior M \ X) \ storeyBody P S ∧ N \ storeyBody P S ⊆ V ∧
      (∀ d ∈ P, (∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ pathComponentIn V k₀) ∧
        d.2.HasNullDoubleLoops (pathComponentIn V k₀)) ∧
      ∀ (x : ↥(((𝓡∂ 4).interior M \ X) \ storeyBody P S)) (c : Path x x),
        (∀ t, (c t : M) ∈ V) → c.Homotopic (Path.refl x) := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  obtain ⟨hGc, hPfin, hspec, -⟩ := h.storeyBody_spec hC
  set G := storeyBody P S with hGdef
  set W := ((𝓡∂ 4).interior M \ X) \ G
  set caps := ⋃ d ∈ P, d.2.support
  have hW : IsOpen W :=
    (((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)).sdiff hX).sdiff hGc
  have hWi : W ⊆ (𝓡∂ 4).interior M := sdiff_subset.trans sdiff_subset
  have hWG : Disjoint W G := disjoint_left.2 fun p hp => hp.2
  have hUW : U ⊆ W := hUU₁.trans hU₁W
  have hrimW : ∀ d ∈ P, ∀ i x, ‖x‖ = 1 → d.2.toFun i (x, 0) ∉ W := fun d hd i x hx hm =>
    hm.2 (h.rim_mem_storeyBody hC hd hx)
  obtain ⟨N₀, g, c, E, A, hc0, hc1, hEf, -, hEp, -, -, hEor, hEnull, hAc, hAs, hAE, hEself, hErim,
    hEopen, hUAc, -, hEneg, -, -⟩ := h.exists_trimmedCaps hdim hPfin hW hWi hWc hU hUW hUc hrimW
      hball hneg hnegW
  have := hPfin.to_subtype
  have : ∀ a, Finite (g a).1.1 := fun a => h.finite_cap _ (g a).2
  have hself : ∀ pq ∈ E.pairs, pq.1.1 = pq.2.1 := hEself fun d hd => (hspec d hd).1.1
  have hUA : IsOpen (U \ A) := hU.sdiff hAc.isClosed
  obtain ⟨Q, hQbox⟩ := PlumbedDiscs.exists_cornerPlan hself hUA fun pq hpq => hEopen _ _
    (by linarith [(E.norm_pairs pq hpq).1, E.radius_pos])
  have ht := Q.scale_pos.1
  have hEor' : E.PreservesOrientation ν o := hEor ν o hor
  -- discs with connected traces on the gathered circles
  have hfins : ∀ pq ∈ E.pairs, Q.fin pq ⊆ U \ A := fun pq hpq =>
    PlumbedDiscs.CornerPlan.BoxesIn.fin_subset hQbox hpq
  have hfinsU : Q.fins ⊆ U \ A := iUnion₂_subset hfins
  have hlineU : ∀ pq ∈ E.pairs, ∀ s : ℝ, Q.loop pq ((s : ℂ), 0) ∈ U := fun pq hpq s => by
    obtain ⟨α, -, hα, -, -⟩ := Q.exists_homotopic_doubleLoop hpq
      (fun x hx => (hEopen _ x hx).1) (fun y hy => (hfins pq hpq hy).1)
    exact hα s ▸ (α _).2
  have hcapsE : caps = ⋃ a, (g a).1.2.support := by
    ext p
    simp only [caps, mem_iUnion]
    exact ⟨fun ⟨d, hd, hp⟩ => ⟨g.symm ⟨d, hd⟩, by rwa [g.apply_symm_apply]⟩,
      fun ⟨a, hp⟩ => ⟨_, (g a).2, hp⟩⟩
  have hXWU : ∀ p ∈ caps, p ∈ W → p ∈ U := fun p hp hpW => by
    obtain ⟨d, hd, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
    exacts [hball d hd i x hlt, absurd hpW (hrimW d hd i x heq)]
  obtain ⟨D₃, hD₃or, hrimK, hballW, htrace₃, hfinite, hpairsX, ⟨DT⟩⟩ :=
    exists_traceMeeting (fun a => (g a).1.2) Q hEor' hW hWi hU hUc hUW hAc
      (fun p hp => hcapsE ▸ hAE.subset (Or.inl hp))
      (fun p hp => hXWU p (hAE.subset (Or.inl hp.1)) hp.2) hEopen hErim hQbox
      (hAE.symm ▸ hneg) D₀ hD₀ hor₀ hε0 hε hη₀ hηr hpairs hcollar htrace ((hEnull _).2 hnull)
  set K := T (n - 2) ∪ caps ∪ Q.fins
  obtain ⟨hKc, hKS, -, -, -⟩ := hcut.spec hPfin (j := n - 2) (by omega) (by omega)
  have hKG : K \ G ⊆ caps ∪ Q.fins := fun p hp => hp.1.elim
    (fun h' => h'.elim (fun h'' => absurd (hT h'') hp.2) Or.inl) Or.inr
  have hKX : ∀ p ∉ G, (p ∈ K ↔ p ∈ A ∪ E.support ∪ Q.fins) := fun p hp => by
    rw [hAE]
    exact ⟨fun hm => hKG ⟨hm, hp⟩, fun hm => hm.imp_left Or.inr⟩
  have hKGU : K \ G ⊆ U := fun p hp => (hKG hp).elim (fun hm => hXWU p hm
    (hU₁W ⟨hKU₁ (Or.inr hm), hp.2⟩)) fun hm => (hfinsU hm).1
  have hrimmem : ∀ k x, ‖x‖ = 1 → D₃.toFun k (x, 0) ∈ K \ G := fun k x hx => by
    have hx' : x = Complex.exp ((2 * Real.pi * (x.arg / (2 * Real.pi)) : ℝ) * Complex.I) := by
      rw [show 2 * Real.pi * (x.arg / (2 * Real.pi)) = x.arg by field_simp]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I x, hx, Complex.ofReal_one, one_mul]
    rw [hx', hrimK]
    refine ⟨(Q.loop_line_mem k.2 _).elim (fun hm => Or.inl (Or.inr (hAE.subset (Or.inr hm))))
      Or.inr, ?_⟩
    exact (hUU₁ (hlineU _ k.2 _)).2
  have : ∀ d : P, Finite d.1.1 := fun d => h.finite_cap _ d.2
  have hpieces : ∃ (m : ℕ) (Z : Fin m → Set M), (∀ k, IsPreconnected (Z k)) ∧ K \ G = ⋃ k, Z k := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Σ d : P, d.1.1) ⊕ E.pairs)
    refine ⟨m, fun k => Sum.elim (fun di : Σ d : P, d.1.1 =>
      (fun x : ℂ => di.1.1.2.toFun di.2 (x, 0)) '' ball 0 1) (fun pq : E.pairs => Q.fin pq.1)
        (e.symm k), fun k => ?_, ?_⟩
    · show IsPreconnected (Sum.elim _ _ (e.symm k))
      rcases e.symm k with di | pq
      · exact isPreconnected_ball.image _ ((di.1.1.2.contMDiffOn _).continuousOn.comp (by fun_prop)
          fun x hx => ⟨ball_subset_ball one_le_two hx, mem_ball_self di.1.1.2.radius_pos⟩)
      · refine (isPreconnected_Icc.prod isPreconnected_Icc).image _ ?_
        refine (E.contMDiffOn pq.1.1.1).continuousOn.comp ?_ fun u hu => Q.box_subset_domain pq.2
          ((Q.smul_cornerPlace_bounds hu.1 hu.2).1.trans_lt (by linarith))
        have := contDiff_cornerFoot.continuous
        unfold PlumbedDiscs.CornerPlan.cornerPlace
        fun_prop
    · ext p
      simp only [mem_iUnion]
      constructor
      · intro hp
        rcases hKG hp with hm | hm
        · obtain ⟨d, hd, hm⟩ := mem_iUnion₂.1 hm
          obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hm
          rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
          · exact ⟨e (Sum.inl ⟨⟨d, hd⟩, i⟩), by
              simp only [Equiv.symm_apply_apply, Sum.elim_inl]
              exact ⟨x, mem_ball_zero_iff.2 hlt, rfl⟩⟩
          · exact absurd (h.rim_mem_storeyBody hC hd heq) hp.2
        · obtain ⟨pq, hpq, hm⟩ := mem_iUnion₂.1 hm
          exact ⟨e (Sum.inr ⟨pq, hpq⟩), by simpa using hm⟩
      · rintro ⟨k, hk⟩
        rcases hek : e.symm k with di | pq <;> rw [hek] at hk
        · obtain ⟨x, hx, rfl⟩ := hk
          exact ⟨Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, di.1.2, mem_iUnion.2
              ⟨di.2, x, ball_subset_closedBall hx, rfl⟩⟩)),
            (hUU₁ (hball _ di.1.2 di.2 x (mem_ball_zero_iff.1 hx))).2⟩
        · exact ⟨Or.inr (mem_iUnion₂.2 ⟨pq.1, pq.2, hk⟩),
            (hUU₁ (hfins _ pq.2 hk).1).2⟩
  have hset : U \ K = U \ (A ∪ E.support ∪ Q.fins) := Set.ext fun p =>
    and_congr_right fun hp => not_congr (hKX p (hUU₁ hp).2)
  have hKs : IsSurfaceCovered (𝓡∂ 4) K := (h.isSurfaceCovered.mono hKS).union
    ((IsSurfaceCovered.iUnion fun pq : E.pairs => Q.isSurfaceCovered_fin pq.2).mono fun p hp => by
      obtain ⟨pq, hpq, hp⟩ := mem_iUnion₂.1 hp
      exact mem_iUnion.2 ⟨⟨pq, hpq⟩, hp⟩)
  obtain ⟨N, V, k₀, D₄, hN, hKN, hNi, hV, hVW, hNV, hk₀, hKk, hD₄k, hrim₄, hVloops⟩ :=
    (hset.symm ▸ DT : DualTori (𝓡∂ 4) (U \ K)ᶜ D₃).exists_separatedRoom hdim hD₃or hGc
      (h.isSurfaceCovered.mono sdiff_subset) hW hWc hWi hWG hU₁ hU₁i hU₁W hloops hU hUc hUU₁ hrest
      (hKc.union (E.pairs.finite_toSet.isCompact_biUnion fun _ hpq => Q.isCompact_fin hpq)) hKs
      (union_subset hKU₁ fun p hp => (hUU₁ (hfinsU hp).1).1) hKGU hpieces hrimmem hballW htrace₃
      (fun k => (hfinite k).subset fun x hx => ⟨hx.1, (hKX _ (hballW k x hx.1).2).1 hx.2⟩)
      fun z hz hm => hpairsX z hz ((hKX _ (hballW z.1.1 z.1.2
        (by linarith [(D₃.norm_pairs z hz).1, D₃.radius_pos])).2).1 hm)
  have hcomp : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ pathComponentIn V k₀ :=
    fun d hd i x hx => hKk ⟨Or.inl (Or.inr (mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2
      ⟨i, x, mem_closedBall_zero_iff.2 hx.le, rfl⟩⟩)), (hUU₁ (hball d hd i x hx)).2⟩
  refine ⟨N, V, k₀, hN, fun p hp => hKN (Or.inl hp), hNi, hV, hk₀, hVW, hNV,
    fun d hd => ⟨hcomp d hd, ?_⟩, hVloops⟩
  refine (hEnull _).1 (fun pq hpq hs x γ hγ => ?_) d hd
  refine Q.homotopic_refl_doubleLoop hpq (fun x hx => hKk ⟨Or.inl (Or.inr (hAE.subset
    (Or.inr (mem_iUnion.2 ⟨_, x, mem_closedBall_zero_iff.2 hx.le, rfl⟩)))),
      (hUU₁ (hEopen _ x hx).1).2⟩)
    (fun y hy => hKk ⟨Or.inr (mem_iUnion₂.2 ⟨pq, hpq, hy⟩), (hUU₁ (hfins _ hpq hy).1).2⟩)
    (fun x γ hγ => ?_) γ hγ
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap γ
  obtain rfl : ℓ 1 = x := by simpa using hℓ 0
  rw [← show FundamentalGroup.circleLoop ℓ = γ from Path.ext (funext hℓ)]
  refine (FundamentalGroup.circleLoop_homotopic_refl_iff ℓ).2
    (Q.nullhomotopic_of_gatheredRim (pq := pq) D₄ ⟨pq, hpq⟩ (fun s => ?_)
      (fun y hy => hD₄k (mem_iUnion.2 ⟨_, hy⟩)) ℓ fun s => ?_)
  · rw [hrim₄ _ _ (Complex.norm_exp_ofReal_mul_I _), hrimK]
  · have hexp : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * Int.fract s) :=
      Circle.exp_eq_exp.2 ⟨⌊s⌋, by linear_combination (-2 * Real.pi) * Int.fract_add_floor s⟩
    rw [hexp]
    refine ((congrArg Subtype.val
      (hℓ ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩)).trans (hγ _)).trans ?_
    rw [← Q.loop_add (pq := pq) ((((Int.fract s : ℝ) : ℂ), 0)) (n := ((⌊s⌋ : ℤ) : ℂ))
      (mem_circlePeriods.2 ⟨⌊s⌋, rfl⟩)]
    congr 2
    show ((Int.fract s : ℝ) : ℂ) + _ = _
    exact_mod_cast Int.fract_add_floor s

end DiscEmbedding

end
