import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Basic
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBody

/-!
# Other caps on the same body

Caps moved off the body of a storey make a storey with the same body again, as soon as they are
balanced and disjoint from one another and from the new base, which need agree with the old on the
body alone.

## Main definitions and results

* `DiscEmbedding.IsCapReplacement`: caps which may replace those of a storey over a new base.
* `DiscEmbedding.TubedDiscs.isCapReplacement_children`: they replace those of the two sub-storeys.
* `DiscEmbedding.IsStorey.rim_mem_storeyBody`: the rims of the caps lie in the body.
* `DiscEmbedding.IsStorey.toFun_ne_of_ne`: open caps of different families are disjoint.
* `DiscEmbedding.IsStorey.replaceCaps`: the storey with the new caps.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [CompleteSpace EM]
  [IsManifold J ∞ M] [LocallyPathConnectedSpace M]
  {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
  {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M}

/-- The rims of the caps lie in the body. -/
theorem IsStorey.rim_mem_storeyBody (h : IsStorey J X C n P S)
    (hC : ∀ k, IsTube J circlePeriods (C k)) {d : Σ ι : Type u, PlumbedDiscs J M ι} (hd : d ∈ P)
    {i : d.1} {x : ℂ} (hx : ‖x‖ = 1) : d.2.toFun i (x, 0) ∈ storeyBody P S := by
  obtain ⟨-, -, hcaps, -⟩ := h.storeyBody_spec hC
  obtain ⟨-, hatt, hsub⟩ := hcaps d hd
  have hx' := mem_closedBall_zero_iff.2 hx.le
  refine ⟨hsub (mem_iUnion.2 ⟨i, x, hx', rfl⟩), fun hopen => ?_⟩
  simp only [mem_iUnion] at hopen
  obtain ⟨e, he, j, y, hy, hye⟩ := hopen
  have hm := (hatt i x hx').2 hx
  beta_reduce at hye
  rw [← hye] at hm
  exact (mem_ball_zero_iff.1 hy).ne (((hcaps e he).2.1 j y (ball_subset_closedBall hy)).1 hm)

/-- Open caps of different families are disjoint. -/
theorem IsStorey.toFun_ne_of_ne (h : IsStorey J X C n P S) :
    (∀ k, IsTube J circlePeriods (C k)) → ∀ d ∈ P, ∀ e ∈ P, d ≠ e → ∀ i j x y, ‖x‖ < 1 → ‖y‖ < 1 →
      d.2.toFun i (x, 0) ≠ e.2.toFun j (y, 0) := by
  induction h with
  | caps D _ _ _ => exact fun _ d hd e he hne => absurd (Eq.trans hd (Eq.symm he)) hne
  | @stage X κ _ C n A B PA PB T _ _ _ _ hA hB ihA ihB =>
    intro _
    obtain ⟨-, -, hAcaps, -⟩ := hA.storeyBody_spec fun q => T.isTube_socket true q
    obtain ⟨-, -, hBcaps, -⟩ := hB.storeyBody_spec fun q => T.isTube_socket false q
    have key : ∀ d ∈ PA, ∀ e ∈ PB, ∀ i j x y, ‖x‖ < 1 → ‖y‖ < 1 →
        d.2.toFun i (x, 0) ≠ e.2.toFun j (y, 0) := fun d hd e he i j x y hx hy heq =>
      hy.ne (((hBcaps e he).2.1 j y (mem_closedBall_zero_iff.2 hy.le)).1 (heq ▸ Or.inl (Or.inr
        ((hAcaps d hd).2.2 (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx.le, rfl⟩)))))
    rintro d (hd | hd) e (he | he) hne i j x y hx hy
    · exact ihA (fun q => T.isTube_socket true q) d hd e he hne i j x y hx hy
    · exact key d hd e he i j x y hx hy
    · exact (key e he d hd j i y x hy hx).symm
    · exact ihB (fun q => T.isTube_socket false q) d hd e he hne i j x y hx hy

/-- The caps `D'` may replace the caps `P` of a storey `S` over `X` by caps over the base `X'`: they
are moved and balanced, their open discs lie in a set `U` off the body but outside the new base and
are disjoint for different families, and the two bases agree on the body. -/
structure IsCapReplacement (X : Set M) (P : Set (Σ ι : Type u, PlumbedDiscs J M ι)) (S U X' : Set M)
    (D' : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1) : Prop where
  /-- The set misses the body. -/
  disjoint : Disjoint U (storeyBody P S)
  /-- The caps are moved and balanced. -/
  moved : ∀ d ∈ P, (∃ K, d.2.IsMovedIn (D' d) K) ∧ (D' d).IsBalancedSelf
  /-- The open discs lie in the set, off the new base. -/
  mem : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → (D' d).toFun i (x, 0) ∈ U \ X'
  /-- Those of different families are disjoint. -/
  separated : ∀ d ∈ P, ∀ e ∈ P, d ≠ e → ∀ i j x y, ‖x‖ < 1 → ‖y‖ < 1 →
    (D' d).toFun i (x, 0) ≠ (D' e).toFun j (y, 0)
  /-- The bases agree on the body. -/
  base : ∀ p ∈ storeyBody P S, p ∈ X' ↔ p ∈ X

/-- Caps which may replace those of a storey may replace those of its two sub-storeys, and the
first stage is attached to the new base. -/
theorem TubedDiscs.isCapReplacement_children {ι : Type u} [Finite ι] (T : TubedDiscs J M ι)
    {A B U X' : Set M} {PA PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)}
    {D' : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1}
    (hX : T.StagesAttachedTo X) (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (hA : IsStorey J (X ∪ ⋃ k, T.stage k) (T.socket true) n PA A)
    (hB : IsStorey J ((X ∪ ⋃ k, T.stage k) ∪ A) (T.socket false) n PB B)
    (r : IsCapReplacement X (PA ∪ PB) ((⋃ k, T.stage k) ∪ A ∪ B) U X' D') :
    IsCapReplacement (X ∪ ⋃ k, T.stage k) PA A U (X' ∪ ⋃ k, T.stage k) D' ∧
      IsCapReplacement ((X ∪ ⋃ k, T.stage k) ∪ A) PB B U
        ((X' ∪ ⋃ k, T.stage k) ∪ (storeyBody PA A ∪ ⋃ d ∈ PA, (D' d).support)) D' ∧
      T.StagesAttachedTo X' ∧ ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X' := by
  obtain ⟨hU, hmoved, hball, hsep, hbase⟩ := r
  obtain ⟨-, -, hAcaps, -⟩ := hA.storeyBody_spec fun q => T.isTube_socket true q
  obtain ⟨-, -, hBcaps, -⟩ := hB.storeyBody_spec fun q => T.isTube_socket false q
  set GA := storeyBody PA A
  set GB := storeyBody PB B
  set L := ⋃ k, T.stage k
  have hbody : storeyBody (PA ∪ PB) (L ∪ A ∪ B) = L ∪ GA ∪ GB :=
    T.storeyBody_stage hB (fun d hd => (hAcaps d hd).2) fun d hd => (hBcaps d hd).2
  rw [hbody] at hU hbase
  -- the open caps of the first child miss what is above the second
  have hopen : ∀ d ∈ PA, ∀ i x, ‖x‖ < 1 →
      d.2.toFun i (x, 0) ∈ A ∧ d.2.toFun i (x, 0) ∉ (X ∪ L) ∪ GA := fun d hd i x hx =>
    have hx' := mem_closedBall_zero_iff.2 hx.le
    ⟨(hAcaps d hd).2.2 (mem_iUnion.2 ⟨i, x, hx', rfl⟩),
      fun h => hx.ne (((hAcaps d hd).2.1 i x hx').1 h)⟩
  have hGBA : GB ∩ A ⊆ L := fun y hy => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hy.1.1, Or.inr hy.2⟩)
    exact mem_iUnion.2 ⟨_, T.mem_stage_iff.2
      (Or.inr ⟨_, q.2, rfl, Or.inr (T.core_socket_subset false q hq).1⟩)⟩
  have hUL : ∀ {p}, p ∈ U → p ∉ L ∪ GA ∪ GB := fun hp => disjoint_left.1 hU hp
  have hrimA : ∀ d ∈ PA, ∀ i x, ‖x‖ = 1 → (D' d).toFun i (x, 0) ∈ GA := fun d hd i x hx => by
    obtain ⟨⟨K, hmove⟩, -⟩ := hmoved d (Or.inl hd)
    obtain ⟨δ, hδ, hr⟩ := hmove.rim
    rw [hr i x 0 (by linarith)]
    exact hA.rim_mem_storeyBody (fun q => T.isTube_socket true q) hd hx
  set A' := GA ∪ ⋃ d ∈ PA, (D' d).support
  have hAA : ∀ p ∈ GB, p ∈ A' ↔ p ∈ A := by
    intro p hp
    constructor
    · rintro (h | h)
      · exact h.1
      obtain ⟨d, hd, h⟩ := mem_iUnion₂.1 h
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 h
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h1 | h1
      · exact absurd (Or.inr hp) (hUL (hball d (Or.inl hd) i x h1).1)
      · exact (hrimA d hd i x h1).1
    · intro hpA
      refine Or.inl ⟨hpA, fun hopen' => ?_⟩
      simp only [mem_iUnion] at hopen'
      obtain ⟨d, hd, i, x, hx, rfl⟩ := hopen'
      exact (hopen d hd i x (mem_ball_zero_iff.1 hx)).2 (Or.inl (Or.inr (hGBA ⟨hp, hpA⟩)))
  have hbaseL : ∀ p ∈ L, p ∈ X' ↔ p ∈ X := fun p hp => hbase p (Or.inl (Or.inl hp))
  refine ⟨⟨disjoint_left.2 fun p hp h => hUL hp (Or.inl (Or.inr h)),
    fun d hd => hmoved d (Or.inl hd),
    fun d hd i x hx => ⟨(hball d (Or.inl hd) i x hx).1, fun h => h.elim
      (hball d (Or.inl hd) i x hx).2
      fun h => hUL (hball d (Or.inl hd) i x hx).1 (Or.inl (Or.inl h))⟩,
    fun d hd e he => hsep d (Or.inl hd) e (Or.inl he),
    fun p hp => or_congr_left (hbase p (Or.inl (Or.inr hp)))⟩, ?_, fun k x hx => ?_,
    fun pq hpq => ?_⟩
  · refine ⟨disjoint_left.2 fun p hp h => hUL hp (Or.inr h),
      fun d hd => hmoved d (Or.inr hd), fun d hd i x hx => ?_,
      fun d hd e he => hsep d (Or.inr hd) e (Or.inr he), fun p hp => or_congr (or_congr_left
        (hbase p (Or.inr hp))) (hAA p hp)⟩
    obtain ⟨hxU, hxX⟩ := hball d (Or.inr hd) i x hx
    refine ⟨hxU, ?_⟩
    rintro ((h | h) | h | h)
    · exact hxX h
    · exact hUL hxU (Or.inl (Or.inl h))
    · exact hUL hxU (Or.inl (Or.inr h))
    · obtain ⟨e, he, h⟩ := mem_iUnion₂.1 h
      obtain ⟨j, y, hy, hye⟩ := mem_iUnion.1 h
      rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h1 | h1
      · refine hsep d (Or.inr hd) e (Or.inl he) ?_ i j x y hx h1 hye.symm
        rintro rfl
        exact h1.ne (((hBcaps d hd).2.1 j y hy).1
          (Or.inl (Or.inr ((hAcaps d he).2.2 (mem_iUnion.2 ⟨j, y, hy, rfl⟩)))))
      · exact hUL hxU (Or.inl (Or.inr (hye ▸ hrimA e he j y h1)))
  · rw [hbaseL _ (mem_iUnion.2 ⟨k, T.mem_stage_iff.2 (Or.inl ⟨x, hx, rfl⟩)⟩)]
    exact hX k x hx
  · refine disjoint_left.2 fun p hp hpX => disjoint_left.1 (hoff pq hpq) hp ?_
    exact (hbaseL p (mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨_, hpq, rfl, hp⟩)⟩)).1 hpX

/-- **A storey with other caps.**  Any balanced caps, moved into a set `U` off the body and there
disjoint from one another, make a storey with the same body over any base which agrees with the old
on the body and misses the open caps. -/
theorem IsStorey.replaceCaps (h : IsStorey J X C n P S) :
    (∀ k, IsTube J circlePeriods (C k)) →
      ∀ {U X' : Set M} (D' : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1),
        IsCapReplacement X P S U X' D' →
        IsStorey J X' C n ((fun d => ⟨d.1, D' d⟩) '' P)
          (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) := by
  induction h with
  | @caps X κ _ C D hX hcol hD =>
    intro hC U X' D' r
    have h₀ := IsStorey.caps D hX hcol hD
    set d : Σ ι : Type u, PlumbedDiscs J M ι := ⟨κ, D⟩
    obtain ⟨⟨K, hmove⟩, hbal⟩ := r.moved d rfl
    obtain ⟨δ, hδ, hr⟩ := hmove.rim
    have hrim : ∀ i x, ‖x‖ = 1 → (D' d).toFun i (x, 0) = D.toFun i (x, 0) := fun i x hx =>
      hr i x 0 (by linarith)
    have hatt : (D' d).AttachedTo X' := fun i x hx => by
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h1 | h1
      · exact iff_of_false (r.mem d rfl i x h1).2 h1.ne
      · refine iff_of_true ?_ h1
        rw [hrim i x h1]
        exact (r.base _ (h₀.rim_mem_storeyBody hC (d := d) rfl h1)).2
          ((hX i x hx).2 h1)
    have hbody : storeyBody {d} D.support ⊆ (D' d).support := by
      rintro p ⟨hp, hno⟩
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h1 | h1
      · refine absurd ?_ hno
        simp only [mem_singleton_iff, iUnion_iUnion_eq_left, mem_iUnion]
        exact ⟨i, x, mem_ball_zero_iff.2 h1, rfl⟩
      · exact mem_iUnion.2 ⟨i, x, hx, hrim i x h1⟩
    simp only [image_singleton, mem_singleton_iff, iUnion_iUnion_eq_left, union_eq_right.2 hbody]
    exact IsStorey.caps (D' d) hatt (fun k => hmove.hasCollar (hcol k)) hbal
  | @stage X κ _ C n A B PA PB T hX hcol hoff hself hA hB ihA ihB =>
    intro hC U X' D' r
    obtain ⟨rA, rB, hX', hoff'⟩ := T.isCapReplacement_children hX hoff hA hB r
    obtain ⟨-, -, hAcaps, -⟩ := hA.storeyBody_spec fun q => T.isTube_socket true q
    obtain ⟨-, -, hBcaps, -⟩ := hB.storeyBody_spec fun q => T.isTube_socket false q
    rw [T.storeyBody_stage hB (fun d hd => (hAcaps d hd).2) fun d hd => (hBcaps d hd).2,
      image_union, biUnion_union]
    convert IsStorey.stage (X := X') (C := C) T hX' hcol hoff' hself
      (ihA (fun q => T.isTube_socket true q) D' rA)
      (ihB (fun q => T.isTube_socket false q) D' rB) using 1
    simp only [union_assoc]
    exact congrArg _ (congrArg _ (union_left_comm _ _ _))

end DiscEmbedding
