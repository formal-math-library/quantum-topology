/-
Rounds from discs in a room on the circles of the corners.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.FamilyPlans
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.FinPiece
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Gathered
import Canon.Lemmas.DiscEmbedding.Good.RimReparam
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Positive
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RoundOne
import Canon.Lemmas.DiscEmbedding.Tower.Round

/-!
# Rounds from a room

Let rows stand on the caps of a storey, and let negligible discs crossing only themselves bound the
circles of the corners, read in any time of degree one, in an open set whose loops die off the body,
with dual tori there.  Read in the times of the circles themselves the discs carry a storey with
null caps, so the storey, the rows and this upper storey are a round, and the upper storey is
negligible off the lower one and the filled corners.

## Main results

* `DiscEmbedding.IsStorey.exists_round_of_discs`: the round.
* `DiscEmbedding.IsStorey.exists_round_of_families`: the round on numbered families of caps with
  other thickenings, positive and negligible off the body.
-/

open Set Metric Module Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M] [IsManifold J ∞ M]
  [T2Space M] [SecondCountableTopology M] [LocallyPathConnectedSpace M]
  {o : Manifold.Orientation J M} (hdim : finrank ℝ EM = 4)
include hdim

/-- **A round from a room.**  Discs on the circles of the corners in an open set whose loops die
off the body, with dual tori there, complete the storey and its rows to a round. -/
theorem IsStorey.exists_round_of_discs {X : Set M} {κ : Type} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    (hX : IsClosed X) (plan : ∀ d : {d // d ∈ P}, d.1.2.CornerPlan)
    (hfinX : ∀ d, Disjoint (plan d).fins (X ∪ storeyBody P S))
    (hfins : Pairwise fun d d' : {d // d ∈ P} =>
      Disjoint (plan d).fins ((plan d').fins ∪ d'.1.2.support))
    {index : Type} (slot : index ≃ Σ d : {d // d ∈ P}, {pq // pq ∈ d.1.2.pairs})
    {η : ℝ} (hη : 0 < η)
    (htube : ∀ k, IsTube J circlePeriods ((plan (slot k).1).circle η (slot k).2.1))
    (hc : IsPathConnected (J.interior M \ (X ∪ S ∪ ⋃ d, (plan d).fins)))
    {V : Set M} (hV : IsOpen V) (hVW : V ⊆ (J.interior M \ X) \ storeyBody P S)
    (hVc : IsPathConnected (V \ (X ∪ S ∪ ⋃ d, (plan d).fins)))
    (hloops : ∀ γ : C(Circle, ↥V), ((ContinuousMap.inclusion hVW).comp γ).Nullhomotopic)
    (hneg : IsNegligible ((J.interior M \ X) \ storeyBody P S)
      ((⋃ d ∈ P, d.2.support) ∪ ⋃ d, (plan d).fins))
    {D : PlumbedDiscs J M index}
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} (hD : D.PreservesOrientation ν o)
    (hatt : D.AttachedTo (X ∪ S ∪ (⋃ d, (plan d).fins) ∪ Vᶜ))
    (hself : ∀ pq ∈ D.pairs, pq.1.1 = pq.2.1)
    (hnegD : IsNegligible (V \ (X ∪ S ∪ ⋃ d, (plan d).fins)) D.support)
    (DT : DualTori J (X ∪ S ∪ (⋃ d, (plan d).fins) ∪ Vᶜ) D)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hpos : ∀ s, 0 < deriv θ s)
    (hper : ∀ s, θ (s + 1) = θ s + 1)
    (hcol : ∀ k, D.HasCollar k fun p => (plan (slot k).1).circle η (slot k).2.1
      ((θ p.1.re : ℂ) + (p.1.im : ℂ) * Complex.I, p.2))
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ R : Round J X C n m, R.caps = P ∧ R.body = S ∧
      (⋃ d, (R.plan d).fins) = (⋃ d, (plan d).fins) ∧
      (∀ k, ∃ k', R.circle k = (plan (slot k').1).circle η (slot k').2.1) ∧
      IsNegligible (J.interior M \ (X ∪ S ∪ ⋃ d, (plan d).fins)) R.upperBody := by
  obtain ⟨_, _, _, _, _, _, hPfin, _⟩ := h.exists_components
  have := hPfin.to_subtype
  have : Finite index := Finite.of_equiv _ slot.symm
  set F := ⋃ d, (plan d).fins with hF
  set X₁ := X ∪ S ∪ F
  have hFc : IsClosed F := isClosed_iUnion_of_finite fun d =>
    (d.1.2.pairs.finite_toSet.isCompact_biUnion fun _ hpq => (plan d).isCompact_fin hpq).isClosed
  have hX₁ : IsClosed X₁ := (hX.union h.isCompact.isClosed).union hFc
  have hVJ : V ⊆ J.interior M := fun y hy => (hVW hy).1.1
  -- what is off the new base is what is off the body, the caps and the corners
  have hsub : ((J.interior M \ X) \ storeyBody P S) \ ((⋃ d ∈ P, d.2.support) ∪ F) ⊆
      J.interior M \ X₁ := by
    rintro y ⟨⟨⟨hy, hyX⟩, hyG⟩, hyT⟩
    refine ⟨hy, ?_⟩
    rintro ((hx | hx) | hx)
    · exact hyX hx
    · refine hyT (Or.inl ?_)
      obtain ⟨d, hd, i, x, hx', rfl⟩ := by
        simpa only [mem_iUnion, exists_prop] using not_not.1 fun hn => hyG ⟨hx, hn⟩
      exact mem_biUnion hd (mem_iUnion.2 ⟨i, x, ball_subset_closedBall hx', rfl⟩)
    · exact hyT (Or.inr hx)
  have hTS : (⋃ d ∈ P, d.2.support) ∪ F ⊆ X₁ := by
    obtain ⟨-, -, -, -, -, -, -, hcaps, -⟩ := h.exists_components
    exact union_subset (iUnion₂_subset fun d hd =>
      (hcaps d hd).2.trans (subset_union_right.trans subset_union_left)) subset_union_right
  have hnull : ∀ γ : C(Circle, ↥(V \ X₁)), ((ContinuousMap.inclusion
      (sdiff_subset_sdiff_left hVJ : V \ X₁ ⊆ J.interior M \ X₁)).comp γ).Nullhomotopic := fun γ =>
    (hneg ((ContinuousMap.inclusion (show V \ X₁ ⊆ ((J.interior M \ X) \ storeyBody P S) \
      ((⋃ d ∈ P, d.2.support) ∪ F) from fun y hy => ⟨hVW hy.1, fun hc => hy.2 (hTS hc)⟩)).comp γ)
      (hloops ((ContinuousMap.inclusion sdiff_subset).comp γ))).comp_right
        (ContinuousMap.inclusion hsub)
  -- the discs in the times of the circles
  obtain ⟨D', hrad, hpairs, -, hdiscs, hsupp, hatt', hor', hcol', hDT⟩ :=
    D.exists_rimReparam hθ hpos hper
  obtain ⟨DT'⟩ := hDT _ DT
  set Ck : index → ℂ × ℂ → M := fun k => (plan (slot k).1).circle η (slot k).2.1
  have hrim : ∀ k (s : ℝ), Ck k ((s : ℂ), 0) ∈ X₁ := fun k s => by
    simp only [Ck]
    rw [(plan _).circle_line]
    rcases (plan (slot k).1).range_loop_subset (slot k).2.2 ⟨s, rfl⟩ with hy | hy
    · exact hTS (Or.inr (mem_iUnion.2 ⟨_, mem_iUnion₂.2 ⟨_, (slot k).2.2, hy⟩⟩))
    · exact hTS (Or.inl (mem_biUnion (slot k).1.2 (mem_iUnion.2
        ⟨_, (plan (slot k).1).rowLoop_subset_disc (slot k).2.2 hy⟩)))
  obtain ⟨P', S', hS', hnull', hnegS⟩ := DT'.exists_isStorey_nullDoubleLoops hdim hX₁ hV hVJ
    hVc hnull (hor' _ _ hD) (hatt' _ hatt) (fun pq hpq => hself pq (hpairs ▸ hpq))
    (hsupp ▸ hnegD) (C := Ck) htube (fun k => hcol' k _ (hcol k)) hrim hm
  exact ⟨{
    caps := P
    body := S
    storey := h
    plan := plan
    index := index
    slot := slot
    disjoint_fins := hfinX
    pairwise_fins := hfins
    width := η
    width_pos := hη
    isTube_circle := htube
    upperCaps := P'
    upperBody := S'
    upper := hS'
    null := hnull'
    isPathConnected := hc }, rfl, rfl, rfl, fun k => ⟨k, rfl⟩, hnegS⟩

/-- **A round on numbered families.**  When the caps, thickened otherwise, have rows with corners in
an open set of the body's complement, and discs there bound their gathered circles as above, there
is a round over the body, positive and negligible off it. -/
theorem IsStorey.exists_round_of_families {X : Set M} {κ : Type} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    (hX : IsClosed X) {N : ℕ} (g : Fin N ≃ P) (D' : ∀ a, PlumbedDiscs J M (g a).1.1)
    (hcore : ∀ a i x, (D' a).toFun i (x, 0) = (g a).1.2.toFun i (x, 0))
    (hcol' : ∀ a i C₀, (g a).1.2.HasCollar i C₀ → (D' a).HasCollar i C₀)
    (hbal : ∀ a, (D' a).IsBalancedSelf)
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    (hor : ∀ a, (D' a).PreservesOrientation ν o) (Q : ∀ a, (D' a).CornerPlan)
    {V : Set M} (hV : IsOpen V) (hVW : V ⊆ (J.interior M \ X) \ storeyBody P S)
    (hfinV : ∀ a, (Q a).fins ⊆ V)
    (hfins : Pairwise fun a b => Disjoint (Q a).fins ((Q b).fins ∪ (D' b).support))
    {index : Type} (e : index ≃ Σ a, {w // w ∈ (D' a).pairs}) {η : ℝ} (hη : 0 < η)
    (hηt : ∀ a, η ≤ (Q a).scale)
    (htube : ∀ k, IsTube J circlePeriods ((Q (e k).1).circle η (e k).2.1))
    (hloops : ∀ γ : C(Circle, ↥V), ((ContinuousMap.inclusion hVW).comp γ).Nullhomotopic)
    (hc : IsPathConnected (((J.interior M \ X) \ storeyBody P S) \
      ((⋃ d ∈ P, d.2.support) ∪ ⋃ a, (Q a).fins)))
    (hVc : IsPathConnected (V \ ((⋃ d ∈ P, d.2.support) ∪ ⋃ a, (Q a).fins)))
    (hneg : IsNegligible ((J.interior M \ X) \ storeyBody P S)
      ((⋃ d ∈ P, d.2.support) ∪ ⋃ a, (Q a).fins))
    {D : PlumbedDiscs J M index} (hD : D.PreservesOrientation ν o)
    (hatt : D.AttachedTo (Vᶜ ∪ ((⋃ d ∈ P, d.2.support) ∪ ⋃ a, (Q a).fins)))
    (hself : ∀ pq ∈ D.pairs, pq.1.1 = pq.2.1)
    (hnegD : IsNegligible (V \ ((⋃ d ∈ P, d.2.support) ∪ ⋃ a, (Q a).fins)) D.support)
    (DT : DualTori J (Vᶜ ∪ ((⋃ d ∈ P, d.2.support) ∪ ⋃ a, (Q a).fins)) D)
    (hcol : ∀ k, D.HasCollar k ((Q (e k).1).gatheredCircle η (e k).2.1))
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ R : Round J X C n m, storeyBody R.caps R.body = storeyBody P S ∧
      (∀ k, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
        (R.circle k ∘ collarSwap) 0) ∧
      IsNegligible ((J.interior M \ X) \ storeyBody P S)
        (R.body ∪ (⋃ d, (R.plan d).fins) ∪ R.upperBody) := by
  obtain ⟨P', plan, slot, h', hbody, hsupp, hfinX, hfins', hF, hcirc⟩ := h.exists_familyPlans g D'
    hcore hcol' hbal Q (G := X ∪ storeyBody P S)
    (fun a => disjoint_left.2 fun y hy hy' => hy'.elim (hVW (hfinV a hy)).1.2
      (hVW (hfinV a hy)).2) hfins
  set W := (J.interior M \ X) \ storeyBody P S with hWdef
  set T := ⋃ d ∈ P, d.2.support with hTdef
  set F := ⋃ a, (Q a).fins with hFdef
  have hTS : T ⊆ S := by
    obtain ⟨-, -, -, -, -, -, -, hcaps, -⟩ := h.exists_components
    exact iUnion₂_subset fun d hd => (hcaps d hd).2
  have hST : S ⊆ storeyBody P S ∪ T := fun y hy => by
    by_cases hyG : y ∈ storeyBody P S
    · exact Or.inl hyG
    obtain ⟨d, hd, i, x, hx, rfl⟩ := by
      simpa only [mem_iUnion, exists_prop] using not_not.1 fun hn => hyG ⟨hy, hn⟩
    exact Or.inr (mem_biUnion hd (mem_iUnion.2 ⟨i, x, ball_subset_closedBall hx, rfl⟩))
  have hbase : J.interior M \ (X ∪ S ∪ F) = W \ (T ∪ F) := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      exact ⟨⟨⟨hy, fun h => hn (Or.inl (Or.inl h))⟩, fun h => hn (Or.inl (Or.inr h.1))⟩,
        fun h => hn (h.imp_left fun h => Or.inr (hTS h))⟩
    · rintro ⟨⟨⟨hy, hyX⟩, hyG⟩, hn⟩
      refine ⟨hy, ?_⟩
      rintro ((h | h) | h)
      exacts [hyX h, (hST h).elim hyG fun h => hn (Or.inl h), hn (Or.inr h)]
  have hVset : V \ (X ∪ S ∪ F) = V \ (T ∪ F) := by
    ext y
    refine and_congr_right fun hy => not_congr ⟨?_, fun h => h.imp_left fun h => Or.inr (hTS h)⟩
    rintro ((h | h) | h)
    exacts [absurd h (hVW hy).1.2, (hST h).elim (fun h => absurd h (hVW hy).2) Or.inl, Or.inr h]
  have hout : X ∪ S ∪ F ∪ Vᶜ = Vᶜ ∪ (T ∪ F) := by
    rw [union_comm _ Vᶜ, ← compl_inj_iff, compl_union, compl_union Vᶜ (T ∪ F), compl_compl]
    simpa only [Set.sdiff_eq] using hVset
  have hper : ∀ s, cornerGather (s + 1) = cornerGather s + 1 := fun s => by
    simpa using cornerGather_add_int s 1
  have hpos : ∀ s, 0 < deriv cornerGather s := fun s => by
    obtain ⟨d, hd, hds, -⟩ := hasDerivAt_cornerGather s
    rwa [hds.deriv]
  obtain ⟨R, hcaps, hRS, hRF, hRC, hRneg⟩ := h'.exists_round_of_discs hdim hX plan
    (hbody.symm ▸ hfinX) hfins' (e.trans slot) hη
    (fun k => by rw [Equiv.trans_apply, hcirc]; exact htube k)
    (by rw [hF, hbase]; exact hc) hV (by rw [hbody]; exact hVW) (by rw [hF, hVset]; exact hVc)
    (by rw! [hbody] at *; exact hloops) (by rw [hbody, hsupp, hF]; exact hneg) hD
    (by rw [hF, hout]; exact hatt) hself
    (by rw [hF, hVset]; exact hnegD) (by rw [hF, hout]; exact DT) contDiff_cornerGather hpos hper
    (fun k => by rw [Equiv.trans_apply, hcirc]; exact hcol k) hm
  refine ⟨R, by rw [hcaps, hRS, hbody], fun k => ?_, ?_⟩
  · obtain ⟨k', hk'⟩ := hRC k
    rw [hk', Equiv.trans_apply, hcirc]
    exact (Q _).preservesAt_circle (hor _) (e k').2.2 hη (hηt _)
  · rw [hRS, hRF, hF]
    rw [hF, hbase] at hRneg
    have hset : W \ (S ∪ F ∪ R.upperBody) = W \ (T ∪ F ∪ R.upperBody) := by
      ext y
      refine and_congr_right fun hy => not_congr (or_congr_left' fun _ => or_congr_left' fun _ =>
        ⟨fun h => (hST h).resolve_left hy.2, fun h => hTS h⟩)
    intro γ hγ
    exact ((hneg.union hRneg) ((ContinuousMap.inclusion hset.subset).comp γ)
      (by exact hγ)).comp_right (ContinuousMap.inclusion hset.superset)

end DiscEmbedding

end
