/-
Discs on the circles of all corners, crossing only themselves.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Exact
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Tori
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerDisc
import Canon.Lemmas.DiscEmbedding.Proofs.Good.SelfDiscs

/-!
# Discs on the circles of all corners

Let `X` be closed, negligible in the open set `W`, hold the discs and the filled corners and be
nothing else near the gathered circles and near the first sheets round the double points.  When
the small pushes of the circles die in `W \ X` and the middle surfaces keep meridian discs off
every compact negligible set which misses their circle, the circles bound discs one after another:
together they cross only themselves, have exact collars on the circles turned at most once and are
negligible in `W \ X`.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_gatheredDiscs`: the discs.
-/

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

open PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  [T2Space M] [SecondCountableTopology M] [LocallyPathConnectedSpace M] {ι : Type*} [Finite ι]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq pq' : (ι × ℂ) × (ι × ℂ)}

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [SecondCountableTopology M] [LocallyPathConnectedSpace M] [Finite ι] in
/-- The circle of a corner meets the first sheet near a double point at its own one only. -/
theorem eq_of_loop_line_eq_firstSheet (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs) {x : ℝ} {a : ℂ}
    (ha : ‖a‖ ≤ 3 * P.scale)
    (he : P.loop pq ((x : ℂ), 0) = C.toFun pq'.1.1 (pq'.1.2 + a, 0)) : pq = pq' := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  rw [show ((pq'.1.2 + a, (0 : ℂ)) : ℂ × ℂ) = (pq'.1.2, 0) + (a, 0) by simp] at he
  rcases row_or_box x with ⟨n, hx⟩ | ⟨n, hx⟩
  · rw [P.loop_line_row h (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩] at he
    exact (P.box_ne_row h h' (P.stripPos_mem hx) (by linarith) (by simpa using ht) he.symm).1
  · rw [P.loop_line_box h (n := n) ⟨hx.1, by linarith [hx.2]⟩] at he
    obtain ⟨h1, h2⟩ := P.norm_box_lt (τ := 4 * (x - n) - 2)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [Prod.mk_add_mk, zero_add] at he
    by_contra hne
    exact box_ne_box h h' hne (by linarith) (by linarith) (by linarith)
      (by simpa using C.radius_pos) he

/-- **Discs on the gathered circles of all corners**, crossing only themselves and negligible.
For thin circles their collars are exact on the circles turned at most once over the rows, which
are the gathered circles of discs with turned fibres. -/
theorem exists_gatheredDiscs (hdim : finrank ℝ EM = 4) (hC : C.PreservesOrientation ν o) :
    ∃ η₀ ∈ Ioc 0 P.scale, ∀ η ∈ Ioc 0 η₀, 4 * η ≤ P.scale →
    (∀ pq ∈ C.pairs, IsTube J circlePeriods (P.circle η pq) ∧
        ∀ j, IsTube J circlePeriods (P.crossCircle η j pq)) →
    ∀ {W X Y : Set M},
    IsOpen W → W ⊆ J.interior M → IsClosed X → C.support ∪ P.fins ⊆ X →
    X ⊆ C.support ∪ P.fins ∪ Y → IsClosed Y →
    (∀ pq ∈ C.pairs, ∀ a : ℂ, ‖a‖ ≤ 3 * P.scale → C.toFun pq.1.1 (pq.1.2 + a, 0) ∈ W) →
    (∀ pq ∈ C.pairs, ∀ a : ℂ, P.scale ≤ ‖a‖ → ‖a‖ ≤ 3 * P.scale →
      C.toFun pq.1.1 (pq.1.2 + a, 0) ∉ Y) →
    (∀ pq ∈ C.pairs, ∀ s : ℝ, P.gatheredCircle η pq ((s : ℂ), 0) ∈ W \ Y) →
    IsPathConnected (W \ X) → IsNegligible W X →
    (∀ pq ∈ C.pairs, ∃ᶠ r : ℝ in 𝓝[>] 0, IsNullIn (W \ X) (P.gatheredCircle η pq) 0 1 (r : ℂ)) →
    (∀ pq ∈ C.pairs, ∀ E : Set M, IsCompact E → E ⊆ W → IsNegligible (W \ X) E →
      (E ∩ X ⊆ ⋃ q ∈ C.pairs, range fun x : ℝ => P.loop q ((x : ℂ), 0)) →
      (∀ s : ℝ, P.gatheredCircle η pq ((s : ℂ), 0) ∉ E) → ∃ᶠ t : ℝ in 𝓝[>] 0,
        HasMeridianDiscs J (W \ (X ∪ E)) (P.gatheredCircle η pq) ⟨1 / 2, t⟩) →
    ∃ (D : PlumbedDiscs J M C.pairs) (j : C.pairs → ℤ),
      (∀ k, j k = 0 ∨ j k = 1 ∨ j k = -1) ∧ (∀ uv ∈ D.pairs, uv.1.1 = uv.2.1) ∧
      D.AttachedTo (Wᶜ ∪ X) ∧ D.PreservesOrientation ν o ∧
      (∀ k : C.pairs, D.HasCollar k (P.turnedCircle η (j k) k.1)) ∧
      IsNegligible (W \ X) D.support ∧ IsPathConnected ((W \ X) \ D.support) := by
  classical
  obtain ⟨η₀, hη₀, hturned⟩ := P.exists_turned_gathered ν o
  refine ⟨η₀, hη₀, fun η ⟨hη, hηη₀⟩ hηt htube => ?_⟩
  rename_i W X Y
  intro hW hWi hX hXS hXY hY hsheet hYsheet hline hc hneg hnull hmer
  set A : C.pairs → ℂ × ℂ → M := fun k => P.gatheredCircle η k.1
  have hWX : J.interior M \ (Wᶜ ∪ X) = W \ X := by
    ext y
    simp only [Set.mem_sdiff, mem_union, mem_compl_iff, not_or, not_not]
    exact ⟨fun h => h.2, fun h => ⟨hWi h.1, h⟩⟩
  have hlineX : ∀ (k : C.pairs) (s : ℝ), A k ((s : ℂ), 0) ∈ X := fun k s => hXS (by
    show P.gatheredCircle η k.1 _ ∈ _
    rw [gatheredCircle_line]
    exact P.loop_line_mem k.2 _)
  have hd : Pairwise fun k l : C.pairs => ∀ s t : ℝ, A k ((s : ℂ), 0) ≠ A l ((t : ℂ), 0) :=
    fun k l hkl s t he => hkl (Subtype.ext (by
      simp only [A, gatheredCircle_line] at he
      exact (P.eq_of_loop_line k.2 l.2 he).1))
  refine Exists.elim (exists_selfDiscs_of_step hdim
    (hW.isClosed_compl.union hX) (by rwa [hWX]) (κ := C.pairs) (C := A)
    (fun k s => Or.inr (hlineX k s)) hd (fun k i => P.turnedCircle η i.sign k.1)
    (fun k i s => P.turnedCircle_line η _ s) (ν := ν) (o := o) fun k E hEc hEn _ hEX => ?_) ?_
  swap
  · rintro D ⟨j, hself, hDX, hDor, hDc, hDn, hDp⟩
    refine ⟨D, fun k => (j k).sign, fun k => ?_, hself, hDX, hDor, hDc, by rwa [hWX] at hDn,
      by rwa [hWX] at hDp⟩
    rcases Int.sign_trichotomy (j k) with h | h | h <;> simp [h]
  rw [hWX] at hEn
  have hoff : ∀ y ∈ E, y ∈ X → ∀ s : ℝ, y ≠ A k ((s : ℂ), 0) := fun y hy hyX s he => by
    obtain ⟨l, hl, t, ht⟩ := mem_iUnion₂.1 (hEX ⟨hy, Or.inr hyX⟩)
    exact hd hl t s (ht.trans he)
  have hEW : E ⊆ W := fun y hy => by
    by_contra hyW
    obtain ⟨l, -, t, rfl⟩ := mem_iUnion₂.1 (hEX ⟨hy, Or.inl hyW⟩)
    exact hyW (hline l.1 l.2 t).1
  have hEl : E ∩ X ⊆ ⋃ q ∈ C.pairs, range fun x : ℝ => P.loop q ((x : ℂ), 0) := fun y hy => by
    obtain ⟨l, -, t, rfl⟩ := mem_iUnion₂.1 (hEX ⟨hy.1, Or.inr hy.2⟩)
    exact mem_iUnion₂.2 ⟨l.1, l.2, _, (P.gatheredCircle_line η t).symm⟩
  obtain ⟨D₁, i, hi, hor, hatt, hcol, hopen⟩ := P.exists_cornerDisc_diff hdim hC k.2 hη
    (by linarith [P.scale_pos.1]) (htube k.1 k.2).1 hW hWi hX hXS hXY hY (hline k.1 k.2)
    (hnull k.1 k.2) hEc.isClosed hEn (fun s hs => hoff _ hs (hlineX k s) s rfl)
    (hmer k.1 k.2 E hEc hEW hEn hEl fun s hs => hoff _ hs (hlineX k s) s rfl)
  have hatt' : D₁.AttachedTo (Wᶜ ∪ X ∪ E) := fun u x hx => by
    refine ⟨fun hm => ?_, fun h1 => ?_⟩
    · by_contra h1
      have := hopen x ((mem_closedBall_zero_iff.1 hx).lt_of_ne h1)
      rcases hm with (hm | hm) | hm
      exacts [hm this.1, this.2 (Or.inl hm), this.2 (Or.inr hm)]
    · rw [union_assoc]
      exact Or.inr ((hatt u x hx).2 h1)
  -- the collar made exact near the circle
  obtain ⟨D₂, Φ, K, -, -, -, -, -, hatt₂, hor₂, hcol₂⟩ := P.exists_exact hη
    (by linarith [P.scale_pos.1]) (fun q hq => (htube q hq).1) D₁ (fun _ => k)
    (fun _ _ _ => Subsingleton.elim _ _) (Y := Wᶜ ∪ Y ∪ E)
    (by
      rintro y ((hy | hy) | hy)
      exacts [Or.inr (Or.inl (Or.inl hy)), (hXY hy).imp_right fun h => Or.inl (Or.inr h),
        Or.inr (Or.inr hy)])
    ((hW.isClosed_compl.union hY).union hEc.isClosed)
    (fun _ s hm => by
      rcases hm with (hm | hm) | hm
      exacts [hm (hline k.1 k.2 s).1, (hline k.1 k.2 s).2 hm, hoff _ hm (hlineX k s) s rfl])
    hatt' hor (fun _ => i) (fun _ => hi) (fun _ => hcol) hW fun _ s => (hline k.1 k.2 s).1
  have hi' : i.sign = i := by rcases hi with rfl | rfl | rfl <;> rfl
  obtain ⟨C', P', ⟨hpairs, -, -⟩, ⟨-, -, -, hscale⟩, hcore, ⟨hsupp, hfins⟩, -, -, -, hcirc⟩ :=
    hturned fun _ => i
  refine ⟨D₂, i, hatt₂, by rw [hi']; exact hcol₂ (), hor₂, ?_⟩
  have hXe : C.support ∪ P.fins ∪ (X ∩ Y ∪ E) = X ∪ E := by
    refine subset_antisymm (union_subset (hXS.trans subset_union_left)
      (union_subset_union_left E inter_subset_left)) (union_subset (fun y hy => ?_)
        (subset_union_right.trans subset_union_right))
    exact (hXY hy).imp_right fun hyY => Or.inl ⟨hy, hyY⟩
  have hWE : (W \ (C.support ∪ P.fins ∪ (X ∩ Y ∪ E)))ᶜ = Wᶜ ∪ X ∪ E := by
    rw [hXe, Set.compl_sdiff, union_comm, union_assoc]
  rw [← hWE]
  rw [← hsupp, ← hfins] at hXe ⊢
  refine P'.nonempty_dualTori hW hWi (fun q hq a ha => by
      rw [hcore]; exact hsheet q (hpairs ▸ hq) a (hscale ▸ ha)) D₂
    (fun _ => ⟨k.1, hpairs.symm ▸ k.2⟩) (fun _ _ _ => Subsingleton.elim _ _)
    ((hX.inter hY).union hEc.isClosed) (fun _ a ha ha' => ?_) (by rw [hXe]; exact hneg.union hEn)
    hη (hscale.symm ▸ hηt) (fun _ => 0)
    (fun _ => by rw [(hcirc η ⟨hη, hηη₀⟩ k.1 k.2).1]; exact (htube k.1 k.2).2 0)
    (fun u => by
      rw [(hcirc η ⟨hη, hηη₀⟩ k.1 k.2).2, turnCircle_zero]
      exact hcol₂ u)
    fun u _ x hx s he => ?_
  · rw [hscale] at ha ha'
    rw [hcore]
    rintro (hm | hm)
    · exact hYsheet k.1 k.2 a ha ha' hm.2
    · have hsupp : C.toFun k.1.1.1 (k.1.1.2 + a, 0) ∈ X :=
        hXS (Or.inl (by simpa using mem_support_of_fst k.2 (a := a) (by
          linarith [P.scale_pos.1, P.scale_pos.2.1])))
      obtain ⟨l, hl, t, ht⟩ := mem_iUnion₂.1 (hEX ⟨hm, Or.inr hsupp⟩)
      simp only [A, gatheredCircle_line] at ht
      exact hl (Subtype.ext (P.eq_of_loop_line_eq_firstSheet l.2 k.2 ha' ht))
  · have hm : P'.crossMap k.1 ((s : ℂ), 0) ∈ X := by
      refine hXS (Or.inl ?_)
      rw [← hsupp]
      simp only [crossMap, mul_zero, map_zero]
      refine mem_support_of_fst (hpairs.symm ▸ k.2) ?_
      linarith [(P'.norm_crossPlace (z := (s : ℂ)) (by simpa using P'.scale_pos.1)).2.2,
        P'.scale_pos.1, P'.scale_pos.2.1]
    exact hx.ne ((hatt₂ u x (mem_closedBall_zero_iff.2 hx.le)).1 (Or.inl (Or.inr (he ▸ hm))))

end DiscEmbedding.PlumbedDiscs.CornerPlan
