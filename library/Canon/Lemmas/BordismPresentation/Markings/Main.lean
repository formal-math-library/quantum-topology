/-
Induction on the number of curves inside a piece: the literal complex is simply connected.
-/
import Canon.Lemmas.BordismPresentation.Markings.StarComplex
import Canon.Lemmas.BordismPresentation.Markings.WalkCover

/-!
# The literal complex of a piece is simply connected

The markings of a piece are covered by the stars of pointed curves.  Every star is a product of
complexes of smaller pieces, so by induction on the number of curves inside the piece the complex
is connected, or has null closed paths, as soon as the nerve of this cover does.

## Main results

* `BordismPresentation.Markings.curveNerve`, `nerveCells`: the nerve, of pointed curves.
* `BordismPresentation.Markings.HasNerve`: what is asked of it.
* `BordismPresentation.Markings.isSimplyConnectedWith_relCells`
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph SimpleGraph.Walk

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M N N₀ : Marking X} {D : Set (Set S)} {U V W : Set S}
  {g n : ℕ}

/-- The marking `N` has inside `U` the curve and the point of the pair `q`. -/
def Carries (U : Set S) (N : Marking X) (q : Set S × S) : Prop :=
  q.1 ∈ N.curves ∧ q.1 ⊆ U ∧ q.2 ∈ q.1 ∧ q.2 ∈ N.points

/-- The pointed curves which occur inside `U` in markings agreeing with `M` outside it. -/
abbrev PointedCurve (U : Set S) (M : Marking X) : Type _ :=
  {q : Set S × S // ∃ N : Rel U M, Carries U N.1 q}

/-- Two pointed curves are adjacent when one marking has both. -/
def curveNerve (U : Set S) (M : Marking X) : SimpleGraph (PointedCurve U M) :=
  SimpleGraph.fromRel fun q r => ∃ N : Rel U M, Carries U N.1 q.1 ∧ Carries U N.1 r.1

/-- The cells of the nerve: closed paths of pointed curves of one marking. -/
def nerveCells (U : Set S) (M : Marking X) (q : PointedCurve U M) :
    Set ((curveNerve U M).Walk q q) :=
  {w | ∃ N : Rel U M, ∀ r ∈ w.support, Carries U N.1 r.1}

/-- Adjacent pointed curves have a common marking. -/
theorem exists_carries_of_adj {q r : PointedCurve U M} (h : (curveNerve U M).Adj q r) :
    ∃ N : Rel U M, Carries U N.1 q.1 ∧ Carries U N.1 r.1 := by
  obtain ⟨N, hN⟩ | ⟨N, hN⟩ := ((fromRel_adj _ _ _).1 h).2
  exacts [⟨N, hN⟩, ⟨N, hN.symm⟩]

/-- A curve inside the piece carries its point. -/
theorem exists_carries {N : Marking X} {c : Set S} (hc : c ∈ N.curves) (hcU : c ⊆ U) :
    ∃ p, Carries U N (c, p) := by
  obtain ⟨p, ⟨hp, hpc⟩, -⟩ := N.existsUnique_point c hc
  exact ⟨p, hc, hcU, hpc, hp⟩

/-- The cut along the curves outside and some of those inside. -/
theorem isCut_union (hU : N.IsAdapted U) {Q : Set (Set S)} (hQ : Q ⊆ N.curves) :
    IsCut N U (outer N U ∪ Q) :=
  ⟨hU, subset_union_left, union_subset (fun _ hc => hc.1) hQ⟩

/-- The star of a family of pointed curves is cut out by carrying them. -/
theorem inStar_iff {Q : Set (Set S × S)} (h₀ : ∀ q ∈ Q, Carries U N₀ q) :
    InStar N₀ U (outer N₀ U ∪ Prod.fst '' Q) N ↔
      Marking.AgreeOutside U N₀ N ∧ ∀ q ∈ Q, Carries U N q := by
  constructor
  · rintro ⟨hN, hD, hpt⟩
    refine ⟨hN, fun q hq => ?_⟩
    have hqD : q.1 ∈ outer N₀ U ∪ Prod.fst '' Q := .inr ⟨q, hq, rfl⟩
    obtain ⟨-, hqU, hqq, hqp⟩ := h₀ q hq
    exact ⟨hD hqD, hqU, hqq, ((Set.ext_iff.1 (hpt _ hqD) q.2).1 ⟨hqq, hqp⟩).2⟩
  · rintro ⟨hN, hQ⟩
    refine ⟨hN, ?_, ?_⟩
    · rintro c (hc | ⟨q, hq, rfl⟩)
      exacts [((Set.ext_iff.1 hN.2.2.1 c).1 hc).1, (hQ q hq).1]
    · rintro c (hc | ⟨q, hq, rfl⟩)
      · exact (compatible_of_agreeOutside hN).points_eq c hc
      · obtain ⟨a₁, -, a₂, a₃⟩ := h₀ q hq
        obtain ⟨b₁, -, b₂, b₃⟩ := hQ q hq
        ext y
        constructor
        · rintro ⟨hy, hyp⟩
          obtain rfl := (N₀.existsUnique_point _ a₁).unique ⟨hyp, hy⟩ ⟨a₃, a₂⟩
          exact ⟨b₂, b₃⟩
        · rintro ⟨hy, hyp⟩
          obtain rfl := (N.existsUnique_point _ b₁).unique ⟨hyp, hy⟩ ⟨b₃, b₂⟩
          exact ⟨a₂, a₃⟩

/-- A piece of a cut has fewer curves inside than the whole. -/
theorem ncard_inner_piece_lt (hP : IsPieceCount X) {c : Set S} (hc : c ∈ D)
    (hcU : c ⊆ U) (hN : InStar M U D N) (hW : W ∈ piecesIn I U D) :
    (inner N W).ncard < (inner M U).ncard := by
  rw [hP.ncard_eq M N U hN.1]
  have hsub : inner N W ⊆ inner N U := fun d hd => ⟨hd.1, hd.2.trans hW.2⟩
  refine Set.ncard_lt_ncard ((ssubset_iff_of_subset hsub).2
    ⟨c, ⟨hN.2.1 hc, hcU⟩, fun h => ?_⟩) (finite_inner N U)
  exact (IsCut.compatible hN hN hW).not_subset hc h.2

/-- The literal complexes of the pieces with fewer than `k` curves inside are simply
connected. -/
def SimpleBelow (X : ESurface I S) (k : ℕ) : Prop :=
  ∀ (U : Set S) (M : Marking X), M.IsAdapted U → (inner M U).ncard < k →
    (relGraph U M).IsSimplyConnectedWith (relCells U M)

/-- What the induction needs of the nerves, given the pieces with fewer curves inside: connected
from two curves on and simply connected from three on. -/
def HasNerve (X : ESurface I S) : Prop :=
  ∀ (U : Set S) (M : Marking X), M.IsAdapted U → SimpleBelow X (inner M U).ncard →
    (2 ≤ (inner M U).ncard → (curveNerve U M).Connected) ∧
      (3 ≤ (inner M U).ncard →
        ∀ q (w : (curveNerve U M).Walk q q), WalkHomotopic (nerveCells U M) w .nil)

section Stars

variable (hP : IsPieceCount X) (hS : IsOfType S g n 0) {k : ℕ} (hk : (inner M U).ncard = k)
  (hbelow : SimpleBelow X k) {a : Rel U M} {Q : Set (Set S × S)} (hQ : Q.Nonempty)
include hP hS hk hbelow hQ

/-- A star of pointed curves is connected. -/
theorem exists_walk_carries (ha : ∀ q ∈ Q, Carries U a.1 q) {b : Rel U M}
    (hb : ∀ q ∈ Q, Carries U b.1 q) :
    ∃ p : (relGraph U M).Walk a b, ∀ x ∈ p.support, ∀ q ∈ Q, Carries U x.1 q := by
  have haU := a.2.2.1
  have hC := isCut_union (N := a.1) haU (Q := Prod.fst '' Q) fun c hc => by
    obtain ⟨q, hq, rfl⟩ := hc
    exact (ha q hq).1
  obtain ⟨q₀, hq₀⟩ := hQ
  have hlt : ∀ N, InStar a.1 U (outer a.1 U ∪ Prod.fst '' Q) N →
      ∀ W ∈ piecesIn I U (outer a.1 U ∪ Prod.fst '' Q), (inner N W).ncard < k := fun N hN W hW =>
    hk ▸ hP.ncard_eq M a.1 U a.2 ▸
      ncard_inner_piece_lt hP (.inr ⟨q₀, hq₀, rfl⟩) (ha q₀ hq₀).2.1 hN hW
  obtain ⟨p, hp⟩ := hC.exists_walk_inStar hS
    (fun N hN W hW => (hbelow W N (IsCut.isAdapted_piece hN hW) (hlt N hN W hW)).1)
    (a := ⟨a.1, agreeOutside_refl haU⟩) (b := ⟨b.1, agreeOutside_trans (agreeOutside_symm a.2) b.2⟩)
    hC.inStar_self ((inStar_iff ha).2 ⟨agreeOutside_trans (agreeOutside_symm a.2) b.2, hb⟩)
  refine ⟨(inclWalk Subset.rfl p).copy (Subtype.ext rfl) (Subtype.ext rfl), fun x hx => ?_⟩
  have hx' : x.1 ∈ (inclWalk (N := a) Subset.rfl p).support.map Subtype.val :=
    List.mem_map_of_mem (by simpa using hx)
  rw [support_inclWalk] at hx'
  obtain ⟨w, hw, he⟩ := List.mem_map.1 hx'
  exact he ▸ ((inStar_iff ha).1 (hp w hw)).2

/-- A closed path inside a star of pointed curves is null. -/
theorem walkHomotopic_nil_of_carries (p : (relGraph U M).Walk a a)
    (hp : ∀ x ∈ p.support, ∀ q ∈ Q, Carries U x.1 q) :
    WalkHomotopic (relCells U M) p .nil := by
  have haU := a.2.2.1
  have ha := hp a p.start_mem_support
  have hC := isCut_union (N := a.1) haU (Q := Prod.fst '' Q) fun c hc => by
    obtain ⟨q, hq, rfl⟩ := hc
    exact (ha q hq).1
  obtain ⟨q₀, hq₀⟩ := hQ
  have hlt : ∀ N, InStar a.1 U (outer a.1 U ∪ Prod.fst '' Q) N →
      ∀ W ∈ piecesIn I U (outer a.1 U ∪ Prod.fst '' Q), (inner N W).ncard < k := fun N hN W hW =>
    hk ▸ hP.ncard_eq M a.1 U a.2 ▸
      ncard_inner_piece_lt hP (.inr ⟨q₀, hq₀, rfl⟩) (ha q₀ hq₀).2.1 hN hW
  have hall : StepsIn {U} p := fun d _ => ⟨U, rfl, d.adj.2⟩
  obtain ⟨y, hy, w, hw⟩ := exists_lift_walk (N := a) Subset.rfl haU p hall
    ⟨a.1, agreeOutside_refl haU⟩ (Subtype.ext rfl)
  obtain rfl : y = ⟨a.1, agreeOutside_refl haU⟩ :=
    Subtype.ext (congrArg (fun z : Rel U M => z.1) hy)
  have hws : ∀ x ∈ w.support, InStar a.1 U (outer a.1 U ∪ Prod.fst '' Q) x.1 := fun x hx => by
    refine (inStar_iff ha).2 ⟨x.2, ?_⟩
    have hx' : x.1 ∈ p.support.map Subtype.val := by
      rw [← hw]
      simp only [support_copy]
      rw [support_inclWalk]
      exact List.mem_map_of_mem hx
    obtain ⟨z, hz, he⟩ := List.mem_map.1 hx'
    exact he ▸ hp z hz
  rw [← hw]
  exact inclWalk_homotopic Subset.rfl (hC.walkHomotopic_nil_of_inStar hP hS
    (fun N hN W hW => (hbelow W N (IsCut.isAdapted_piece hN hW) (hlt N hN W hW)).2) w hws)

end Stars

/-- The stars of pointed curves cover the complex of a piece with at least two curves inside. -/
theorem walkCover_carries (hP : IsPieceCount X) (hS : IsOfType S g n 0)
    (hk : 2 ≤ (inner M U).ncard)
    (hbelow : SimpleBelow X (inner M U).ncard) :
    WalkCover (relCells U M) (nerveCells U M)
      fun q : PointedCurve U M => {N : Rel U M | Carries U N.1 q.1} where
  exists_mem u := by
    obtain ⟨c, hc⟩ : (inner u.1 U).Nonempty := Set.nonempty_of_ncard_ne_zero
      (by rw [← hP.ncard_eq M u.1 U u.2]; omega)
    obtain ⟨p, hp⟩ := exists_carries hc.1 hc.2
    exact ⟨⟨(c, p), u, hp⟩, hp⟩
  exists_edge u v h := by
    obtain ⟨V, hVU, hVm, hV⟩ := h.2
    obtain ⟨c, hc, hcV⟩ : ∃ c ∈ inner u.1 U, ¬ c ⊆ V := by
      by_contra hno
      push Not at hno
      have h1 := Set.ncard_le_ncard (s := inner u.1 U) (t := inner u.1 V)
        (fun c hc => ⟨hc.1, hno c hc⟩) (finite_inner _ _)
      have h2 := (hP.movePiece_iff _ _ hV.1).1 hVm
      have h3 := hP.ncard_eq M u.1 U u.2
      omega
    obtain ⟨p, hp⟩ := exists_carries hc.1 hc.2
    refine ⟨⟨(c, p), u, hp⟩, hp, ((Set.ext_iff.1 hV.2.2.1 c).1 ⟨hc.1, hcV⟩).1, hc.2, hp.2.2.1,
      ((Set.ext_iff.1 hV.2.2.2.1 p).1 ⟨hp.2.2.2, fun hpV => ?_⟩).1⟩
    exact disjoint_left.1 ((curve_subset_or_disjoint hV.1 hc.1).resolve_left hcV) hp.2.2.1 hpV
  nonempty q := q.2
  exists_index_walk := exists_index_walk_of_adj
    (A := fun q : PointedCurve U M => {N : Rel U M | Carries U N.1 q.1})
    fun q r u hne hq hr => (fromRel_adj _ _ _).2 ⟨hne, .inl ⟨u, hq, hr⟩⟩
  nonempty_inter q r h := exists_carries_of_adj h
  connected_piece q u v hu hv := by
    obtain ⟨p, hp⟩ := exists_walk_carries hP hS rfl hbelow (Q := {q.1}) ⟨_, rfl⟩ (a := u)
      (fun r hr => (show r = q.1 from hr) ▸ hu) (b := v) fun r hr => (show r = q.1 from hr) ▸ hv
    exact ⟨p, fun x hx => hp x hx q.1 rfl⟩
  connected_inter q r u v _ hu hv := by
    obtain ⟨p, hp⟩ := exists_walk_carries hP hS rfl hbelow (Q := {q.1, r.1}) ⟨_, .inl rfl⟩
      (a := u) (fun s hs => by rcases hs with rfl | rfl; exacts [hu.1, hu.2]) (b := v)
      fun s hs => by rcases hs with rfl | rfl; exacts [hv.1, hv.2]
    exact ⟨p, fun x hx => ⟨hp x hx q.1 (.inl rfl), hp x hx r.1 (.inr rfl)⟩⟩
  null_piece q u p hp := walkHomotopic_nil_of_carries hP hS rfl hbelow (Q := {q.1}) ⟨_, rfl⟩ p
    fun x hx r hr => (show r = q.1 from hr) ▸ hp x hx
  exists_common _ _ hw := hw

/-- **The literal complex of every piece is simply connected.** -/
theorem isSimplyConnectedWith_relCells (hP : IsPieceCount X) (hS : IsOfType S g n 0)
    (hN : HasNerve X) {U : Set S} {M : Marking X} (hU : M.IsAdapted U) :
    (relGraph U M).IsSimplyConnectedWith (relCells U M) := by
  suffices h : ∀ k, SimpleBelow X k from h ((inner M U).ncard + 1) U M hU (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => exact fun U M _ h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro U M hU hlt
    rcases (Nat.lt_succ_iff.1 hlt).lt_or_eq with hlt' | heq
    · exact ih U M hU hlt'
    subst heq
    have hnull₂ : (inner M U).ncard ≤ 2 → ∀ a (p : (relGraph U M).Walk a a),
        WalkHomotopic (relCells U M) p .nil := fun h2 a p =>
      walkHomotopic_nil_of_isRelationPiece (hP.relationPiece M U hU h2) p
    rcases le_or_gt (inner M U).ncard 1 with h1 | h1
    · exact ⟨connected_relGraph_of_isMovePiece hU ((hP.movePiece_iff M U hU).2 h1),
        hnull₂ (h1.trans (by norm_num))⟩
    have hcov := walkCover_carries hP hS h1 ih
    refine ⟨hcov.connected ((hN U M hU ih).1 h1), ?_⟩
    rcases le_or_gt (inner M U).ncard 2 with h2 | h2
    · exact hnull₂ h2
    · exact fun a p => hcov.walkHomotopic_nil ((hN U M hU ih).2 h2) p

end BordismPresentation.Markings
