/-
The complex of a star: the markings of a piece which contain given curves with given points.
-/
import Canon.Lemmas.BordismPresentation.Markings.Star

/-!
# The complex of a star

A step between two markings of a star whose support contains a curve of the cut keeps all curves
and points, so it is homotopic, by one cell, to changes of seams in pairs of pants.  Hence the
complex of a star is connected, and its closed paths are null, once this holds for the pieces of
the cut.

## Main results

* `BordismPresentation.Markings.exists_avoiding`
* `BordismPresentation.Markings.IsCut.exists_walk_inStar`
* `BordismPresentation.Markings.IsCut.walkHomotopic_nil_of_inStar`
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph SimpleGraph.Walk

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {D : Set (Set S)} {U V : Set S}
  {g n : ℕ}

/-- The inclusion keeps the places of steps. -/
theorem stepsIn_map_inclWalk {ℛ : Set (Set S)} {N : Rel U M} (hV : V ⊆ U) {a b : Rel V N.1}
    {p : (relGraph V N.1).Walk a b} (hp : StepsIn ℛ p) : StepsIn ℛ (inclWalk hV p) := by
  induction p with
  | nil => exact stepsIn_nil _
  | cons h p ih => exact stepsIn_cons.2 ⟨(stepsIn_cons.1 hp).1, ih (stepsIn_cons.1 hp).2⟩

/-- A step between markings of a star is homotopic to a walk with steps in the pieces. -/
theorem exists_avoiding (hP : IsPieceCount X) (hS : IsOfType S g n 0) (hC : IsCut M U D)
    {x y : Rel U M} (h : (relGraph U M).Adj x y) (hx : InStar M U D x.1)
    (hy : InStar M U D y.1) :
    ∃ q : (relGraph U M).Walk x y, StepsIn (piecesIn I U D) q ∧
      WalkHomotopic (relCells U M) (Walk.cons h .nil) q := by
  obtain ⟨V, hVU, hVm, hV⟩ := h.2
  by_cases hVD : ∀ c ∈ D, ¬ c ⊆ V
  · obtain ⟨W, hW, hVW⟩ := hC.exists_piece_of_isStepIn hx hVU hV.1 hVD
    exact ⟨.cons h .nil, stepsIn_cons.2 ⟨⟨W, hW, V, hVW, hVm, hV⟩, stepsIn_nil _⟩, .refl _⟩
  push Not at hVD
  obtain ⟨c₀, hc₀D, hc₀V⟩ := hVD
  have hxc₀ : c₀ ∈ inner x.1 V := ⟨hx.2.1 hc₀D, hc₀V⟩
  have hone : ∀ c ∈ inner x.1 V, c = c₀ := fun c hc =>
    (Set.ncard_le_one_iff (finite_inner x.1 V)).1 ((hP.movePiece_iff _ _ hV.1).1 hVm) hc hxc₀
  have hC' : IsCut x.1 V x.1.curves := ⟨hV.1, fun c hc => hc.1, Subset.rfl⟩
  have hyS : InStar x.1 V x.1.curves y.1 := by
    refine ⟨hV, fun c hc => ?_, fun c hc => ?_⟩
    · by_cases hcV : c ⊆ V
      · exact hone c ⟨hc, hcV⟩ ▸ hy.2.1 hc₀D
      · exact ((Set.ext_iff.1 hV.2.2.1 c).1 ⟨hc, hcV⟩).1
    · by_cases hcV : c ⊆ V
      · obtain rfl := hone c ⟨hc, hcV⟩
        exact (hx.2.2 c hc₀D).symm.trans (hy.2.2 c hc₀D)
      · have hd := (curve_subset_or_disjoint hV.1 hc).resolve_left hcV
        have key : ∀ P : Set S, c ∩ P = c ∩ (P \ V) := fun P => by
          rw [← inter_sdiff_assoc]
          exact (hd.mono_left inter_subset_left).sdiff_eq_left.symm
        rw [key x.1.points, key y.1.points, hV.2.2.2.1]
  -- in the pants of `x` inside `V` only seams may change
  have hbase : ∀ z, InStar x.1 V x.1.curves z → ∀ P ∈ piecesIn I V x.1.curves,
      (relGraph P z).Connected := by
    intro z hz P hP'
    have hcz : (inner x.1 V) = inner z V :=
      Set.eq_of_subset_of_ncard_le (fun c hc => ⟨hz.2.1 hc.1, hc.2⟩)
        (hP.ncard_eq _ _ _ hz.1).ge (finite_inner z V)
    have he : inner z P = ∅ := eq_empty_of_forall_notMem fun c hc => by
      obtain ⟨p, hp⟩ := curve_nonempty z hc.1
      have hcx : c ∈ x.1.curves := (hcz ▸ (⟨hc.1, hc.2.trans hP'.2⟩ : c ∈ inner z V) :
        c ∈ inner x.1 V).1
      exact disjoint_left.1 (IsCut.disjoint_piece hcx hP') hp (hc.2 hp)
    exact connected_relGraph_of_isMovePiece (IsCut.isAdapted_piece hz hP')
      ((hP.movePiece_iff _ _ (IsCut.isAdapted_piece hz hP')).2 (by simp [he]))
  obtain ⟨q₀, hq₀⟩ := exists_stepsIn_of_inStar hC' (finite_piecesIn hS hC') Subset.rfl hbase
    (a := ⟨x.1, agreeOutside_refl hV.1⟩) (b := ⟨y.1, hV⟩) hC'.inStar_self hyS
    fun W hW hW' => absurd hW hW'
  let q : (relGraph U M).Walk x y := (inclWalk hVU q₀).copy (Subtype.ext rfl) (Subtype.ext rfl)
  refine ⟨q, ?_, .of_append_reverse_nil (.of_mem (.inr ⟨V, hVU,
    isRelationPiece_of_isMovePiece hVm, ?_⟩))⟩
  · have h1 : StepsIn (piecesIn I U D) (inclWalk hVU q₀) := by
      refine (stepsIn_map_inclWalk hVU hq₀).mono fun P hP' => ?_
      exact hC.exists_piece_superset (isConnected_of_isCutComponent hP'.1) (hP'.2.trans hVU)
        ((subset_region hP'.1).trans (region_anti hx.2.1))
    exact fun d hd => h1 d (by simpa [q] using hd)
  · intro A hA B hB
    have key : ∀ A ∈ ((Walk.cons h .nil).append q.reverse).support.map Subtype.val,
        Marking.AgreeOutside V x.1 A := by
      intro A hA
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hA
      rw [mem_support_append_iff] at hz
      rcases hz with hz | hz
      · simp only [support_cons, support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        exacts [agreeOutside_refl hV.1, hV]
      · have hz' : z.1 ∈ (inclWalk hVU q₀).support.map Subtype.val :=
          List.mem_map_of_mem (by simpa [q] using hz)
        rw [support_inclWalk] at hz'
        obtain ⟨w, -, hw⟩ := List.mem_map.1 hz'
        exact hw ▸ w.2
    exact agreeOutside_trans (agreeOutside_symm (key A hA)) (key B hB)

namespace IsCut

/-- Two markings of a star are joined inside it. -/
theorem exists_walk_inStar (hS : IsOfType S g n 0) (hC : IsCut M U D)
    (hconn : ∀ N, InStar M U D N → ∀ W ∈ piecesIn I U D, (relGraph W N).Connected)
    {a b : Rel U M} (ha : InStar M U D a.1) (hb : InStar M U D b.1) :
    ∃ p : (relGraph U M).Walk a b, ∀ x ∈ p.support, InStar M U D x.1 := by
  obtain ⟨p, hp⟩ := exists_stepsIn_of_inStar hC (finite_piecesIn hS hC) Subset.rfl hconn ha hb
    fun W hW hW' => absurd hW hW'
  exact ⟨p, inStar_of_stepsIn Subset.rfl hp ha⟩

/-- A closed path inside a star is null. -/
theorem walkHomotopic_nil_of_inStar (hP : IsPieceCount X) (hS : IsOfType S g n 0)
    (hC : IsCut M U D)
    (hnull : ∀ N, InStar M U D N → ∀ W ∈ piecesIn I U D, ∀ (x : Rel W N)
      (q : (relGraph W N).Walk x x), WalkHomotopic (relCells W N) q .nil)
    {a : Rel U M} (p : (relGraph U M).Walk a a) (hp : ∀ x ∈ p.support, InStar M U D x.1) :
    WalkHomotopic (relCells U M) p .nil := by
  have key : ∀ {a b : Rel U M} (p : (relGraph U M).Walk a b),
      (∀ x ∈ p.support, InStar M U D x.1) → ∃ q : (relGraph U M).Walk a b,
        StepsIn (piecesIn I U D) q ∧ WalkHomotopic (relCells U M) p q := by
    intro a b p hp
    induction p with
    | nil => exact ⟨.nil, stepsIn_nil _, .refl _⟩
    | @cons a c b h p ih =>
      obtain ⟨q₁, hq₁, hh₁⟩ := exists_avoiding hP hS hC h (hp a (by simp)) (hp c (by simp))
      obtain ⟨q₂, hq₂, hh₂⟩ := ih fun x hx => hp x (List.mem_cons_of_mem _ hx)
      refine ⟨q₁.append q₂, stepsIn_append.2 ⟨hq₁, hq₂⟩, ?_⟩
      exact (hh₂.cons h).trans (hh₁.append_right q₂)
  obtain ⟨q, hq, hhom⟩ := key p hp
  exact hhom.trans (walkHomotopic_nil_of_stepsIn (finite_piecesIn hS hC) Subset.rfl hnull
    (hp a p.start_mem_support) q hq)

end IsCut

end BordismPresentation.Markings
