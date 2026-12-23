/-
Steps inside the pieces of a cut: sorting and joining.
-/
import Canon.Lemmas.BordismPresentation.Markings.RelBase
import Canon.Lemmas.BordismPresentation.Markings.Diagram

/-!
# The product structure of a star

Steps inside different pieces of a cut commute up to square cells.  So a path of such steps may be
sorted by pieces, a closed one is null as soon as the closed paths of every piece are, and two
markings of a star are joined by such steps as soon as the complexes of the pieces are connected.

## Main results

* `BordismPresentation.Markings.StepsIn`
* `BordismPresentation.Markings.exists_sorted`
* `BordismPresentation.Markings.walkHomotopic_nil_of_stepsIn`
* `BordismPresentation.Markings.exists_stepsIn_of_inStar`
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph SimpleGraph.Walk

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {D : Set (Set S)} {U V W : Set S}
  {ℛ ℛ' : Set (Set S)}

/-- Every step of the walk happens inside one of the sets of `ℛ`. -/
def StepsIn (ℛ : Set (Set S)) {a b : Rel U M} (p : (relGraph U M).Walk a b) : Prop :=
  ∀ d ∈ p.darts, ∃ W ∈ ℛ, IsStepIn W d.fst.1 d.snd.1

/-- The constant walk has no step. -/
theorem stepsIn_nil (a : Rel U M) : StepsIn ℛ (.nil : (relGraph U M).Walk a a) := by
  simp [StepsIn]

/-- The steps of a walk with one more edge. -/
theorem stepsIn_cons {a b c : Rel U M} {h : (relGraph U M).Adj a b}
    {p : (relGraph U M).Walk b c} :
    StepsIn ℛ (Walk.cons h p) ↔ (∃ W ∈ ℛ, IsStepIn W a.1 b.1) ∧ StepsIn ℛ p := by
  simp [StepsIn]

/-- The steps of a composite walk. -/
theorem stepsIn_append {a b c : Rel U M} {p : (relGraph U M).Walk a b}
    {q : (relGraph U M).Walk b c} : StepsIn ℛ (p.append q) ↔ StepsIn ℛ p ∧ StepsIn ℛ q := by
  simp [StepsIn, or_imp, forall_and]

/-- More sets allow more walks. -/
theorem StepsIn.mono (hsub : ∀ W ∈ ℛ, ∃ W' ∈ ℛ', W ⊆ W') {a b : Rel U M}
    {p : (relGraph U M).Walk a b} (h : StepsIn ℛ p) : StepsIn ℛ' p := fun d hd => by
  obtain ⟨W, hW, hstep⟩ := h d hd
  obtain ⟨W', hW', hWW'⟩ := hsub W hW
  exact ⟨W', hW', hstep.mono hWW'⟩

/-- The walk taken from a part has all its steps there. -/
theorem stepsIn_inclWalk {N : Rel U M} (hW : W ⊆ U) {x y : Rel W N.1}
    (p : (relGraph W N.1).Walk x y) : StepsIn {W} (inclWalk hW p) := by
  induction p with
  | nil => exact stepsIn_nil _
  | cons h p ih => exact stepsIn_cons.2 ⟨⟨W, rfl, h.2⟩, ih⟩

namespace IsCut

/-- A walk with steps in pieces stays in the star. -/
theorem inStar_of_stepsIn (hℛ : ℛ ⊆ piecesIn I U D) {a b : Rel U M}
    {p : (relGraph U M).Walk a b} (hp : StepsIn ℛ p) (ha : InStar M U D a.1) :
    ∀ x ∈ p.support, InStar M U D x.1 := by
  induction p with
  | nil => simpa using ha
  | cons h p ih =>
    obtain ⟨⟨W, hW, V, hVW, -, hV⟩, hp'⟩ := stepsIn_cons.1 hp
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [ha, ih hp' (inStar_of_agreeOutside ha (hℛ hW) hVW hV) x hx]

/-- Steps in other pieces change nothing inside a piece. -/
theorem insideEq_of_stepsIn (hℛ : ℛ ⊆ piecesIn I U D) (hW : W ∈ piecesIn I U D) (hWℛ : W ∉ ℛ)
    {a b : Rel U M} {p : (relGraph U M).Walk a b} (hp : StepsIn ℛ p)
    (ha : InStar M U D a.1) : InsideEq W a.1 b.1 := by
  induction p with
  | nil => exact .refl W _
  | cons h p ih =>
    obtain ⟨⟨W', hW', V, hVW, -, hV⟩, hp'⟩ := stepsIn_cons.1 hp
    have hy := inStar_of_agreeOutside ha (hℛ hW') hVW hV
    have hd : Disjoint W' W := (piece_eq_or_disjoint hW (hℛ hW')).resolve_left
      fun e => hWℛ (e ▸ hW')
    exact (insideEq_of_agreeOutside hV (isAdapted_piece ha hW) (isAdapted_piece hy hW)
      (hd.mono_left hVW)).trans (ih hp' hy)

/-- Steps in one piece change nothing outside it. -/
theorem agreeOutside_of_stepsIn (hW : W ∈ piecesIn I U D) {a b : Rel U M}
    {p : (relGraph U M).Walk a b} (hp : StepsIn {W} p) (ha : InStar M U D a.1) :
    Marking.AgreeOutside W a.1 b.1 := by
  induction p with
  | nil => exact agreeOutside_refl (isAdapted_piece ha hW)
  | cons h p ih =>
    obtain ⟨⟨W', rfl, V, hVW, -, hV⟩, hp'⟩ := stepsIn_cons.1 hp
    exact agreeOutside_trans (agreeOutside_mono (isAdapted_piece ha hW) hVW hV)
      (ih hp' (inStar_of_agreeOutside ha hW hVW hV))

end IsCut

/-- A walk with steps in one part comes from the complex of that part. -/
theorem exists_lift_walk {N : Rel U M} (hW : W ⊆ U) (hWN : N.1.IsAdapted W) {a b : Rel U M}
    (p : (relGraph U M).Walk a b) (hp : StepsIn {W} p) (x : Rel W N.1)
    (hx : relIncl hW N x = a) :
    ∃ (y : Rel W N.1) (hy : relIncl hW N y = b) (q : (relGraph W N.1).Walk x y),
      (inclWalk hW q).copy hx hy = p := by
  induction p generalizing x with
  | nil => exact ⟨x, hx, .nil, by subst hx; rfl⟩
  | @cons a c b h p ih =>
    obtain ⟨⟨W', rfl, hstep⟩, hp'⟩ := stepsIn_cons.1 hp
    subst hx
    have hc : Marking.AgreeOutside W' N.1 c.1 := agreeOutside_of_isStepIn x.2 hstep
    obtain ⟨y, hy, q, hq⟩ := ih hp' ⟨c.1, hc⟩ (Subtype.ext rfl)
    refine ⟨y, hy, .cons (show (relGraph W' N.1).Adj x ⟨c.1, hc⟩ from
      ⟨fun e => h.ne (Subtype.ext (congrArg (fun z : Rel W' N.1 => z.1) e)), hstep⟩) q, ?_⟩
    subst hy
    rw [← hq]
    rfl

/-- A closed walk with steps in one piece is null if those of the piece are. -/
theorem walkHomotopic_nil_of_stepsIn_singleton {a : Rel U M}
    (hW : W ⊆ U) (haW : a.1.IsAdapted W)
    (hnull : ∀ (x : Rel W a.1) (q : (relGraph W a.1).Walk x x),
      WalkHomotopic (relCells W a.1) q .nil)
    {p : (relGraph U M).Walk a a} (hp : StepsIn {W} p) :
    WalkHomotopic (relCells U M) p .nil := by
  obtain ⟨y, hy, q, hq⟩ := exists_lift_walk hW haW p hp ⟨a.1, agreeOutside_refl haW⟩
    (Subtype.ext rfl)
  obtain rfl : y = ⟨a.1, agreeOutside_refl haW⟩ :=
    Subtype.ext (congrArg (fun z : Rel U M => z.1) hy)
  rw [← hq]
  exact inclWalk_homotopic hW (hnull _ q)

/-- A change inside a part, read in a marking with the same data in that part and the other data
kept. -/
theorem agreeOutside_of_insideEq {a a₁ x₀ x₁ : Marking X} (hC : Compatible D W a a₁) (hVW : V ⊆ W)
    (h₁ : Marking.AgreeOutside V a₁ x₁) (ha : Marking.AgreeOutside W a x₀)
    (haa : InsideEq W a a₁) (hxx : InsideEq W x₀ x₁) : Marking.AgreeOutside V a x₀ := by
  have hcurve : ∀ {b y : Marking X}, InsideEq W b y → ∀ {c}, c ⊆ W →
      (c ∈ b.curves ↔ c ∈ y.curves) := fun {b y} hby {c} hcW =>
    ⟨fun h => ((Set.ext_iff.1 hby.1 c).1 ⟨h, hcW⟩).1, fun h =>
      ((Set.ext_iff.1 hby.1 c).2 ⟨h, hcW⟩).1⟩
  have hD : D ⊆ outer a₁ V := fun c hc => ⟨hC.right hc, fun hs => by
    obtain ⟨p, hp⟩ := curve_nonempty a₁ (hC.right hc)
    exact (mem_region.1 (subset_region hC.cut (hVW (hs hp)))).2 c hc hp⟩
  have hcut : IsCutComponent I ({c ∈ outer a₁ V | c ⊆ W} ∪ D) V := by
    refine isCutComponent_of_subset (fun c hc => hc.1) (union_subset (fun c hc => hc.1) hD)
      (isCutComponent_outer h₁.1) fun c hc hc' => disjoint_left.2 fun y hyc hy => ?_
    have hcW : ¬ c ⊆ W := fun hs => hc' (.inl ⟨hc, hs⟩)
    have hdis := (curve_subset_or_disjoint hC.adapted.2 hc.1).resolve_left hcW
    exact disjoint_left.1 hdis hyc (mem_of_mem_closure hC.right hC.cut (closure_mono hVW hy)
      (mem_region.2 ⟨disjoint_left.1 (a₁.disjoint_boundary c hc.1) hyc, fun d hd hyd =>
        disjoint_left.1 (a₁.pairwise_disjoint hc.1 (hC.right hd) fun e => hc' (.inr (e ▸ hd)))
          hyc hyd⟩))
  have haV : a.IsAdapted V := ⟨_, by
    rintro c (⟨hc, hcW⟩ | hc)
    exacts [(hcurve haa hcW).2 hc.1, hC.left hc], hcut⟩
  have hxV : x₀.IsAdapted V := ⟨_, by
    rintro c (⟨hc, hcW⟩ | hc)
    · exact (hcurve hxx hcW).2 ((Set.ext_iff.1 h₁.2.2.1 c).1 hc).1
    · exact ((Set.ext_iff.1 ha.2.2.1 c).1 ⟨hC.left hc, hC.not_subset hc⟩).1, hcut⟩
  refine ⟨haV, hxV, ?_, ?_, ?_⟩
  · ext c
    show (c ∈ a.curves ∧ ¬ c ⊆ V) ↔ (c ∈ x₀.curves ∧ ¬ c ⊆ V)
    refine and_congr_left fun hcV => ?_
    by_cases hcW : c ⊆ W
    · rw [hcurve haa hcW, hcurve hxx hcW]
      exact ⟨fun h => ((Set.ext_iff.1 h₁.2.2.1 c).1 ⟨h, hcV⟩).1,
        fun h => ((Set.ext_iff.1 h₁.2.2.1 c).2 ⟨h, hcV⟩).1⟩
    · exact ⟨fun h => ((Set.ext_iff.1 ha.2.2.1 c).1 ⟨h, hcW⟩).1,
        fun h => ((Set.ext_iff.1 ha.2.2.1 c).2 ⟨h, hcW⟩).1⟩
  · ext y
    show (y ∈ a.points ∧ y ∉ V) ↔ (y ∈ x₀.points ∧ y ∉ V)
    refine and_congr_left fun hyV => ?_
    by_cases hyW : y ∈ W
    · have hb : ∀ {b b' : Marking X}, InsideEq W b b' → (y ∈ b.points ↔ y ∈ b'.points) :=
        fun {b b'} hbb => ⟨fun h => ((Set.ext_iff.1 hbb.2.1 y).1 ⟨h, hyW⟩).1,
          fun h => ((Set.ext_iff.1 hbb.2.1 y).2 ⟨h, hyW⟩).1⟩
      rw [hb haa, hb hxx]
      exact ⟨fun h => ((Set.ext_iff.1 h₁.2.2.2.1 y).1 ⟨h, hyV⟩).1,
        fun h => ((Set.ext_iff.1 h₁.2.2.2.1 y).2 ⟨h, hyV⟩).1⟩
    · exact ⟨fun h => ((Set.ext_iff.1 ha.2.2.2.1 y).1 ⟨h, hyW⟩).1,
        fun h => ((Set.ext_iff.1 ha.2.2.2.1 y).2 ⟨h, hyW⟩).1⟩
  · ext A
    show (A ∈ a.seams ∧ ¬ (A ∈ a.seams ∧ (A ∩ V).Nonempty)) ↔
      (A ∈ x₀.seams ∧ ¬ (A ∈ x₀.seams ∧ (A ∩ V).Nonempty))
    suffices h : ¬ (A ∩ V).Nonempty → (A ∈ a.seams ↔ A ∈ x₀.seams) from
      ⟨fun hA => ⟨(h fun hn => hA.2 ⟨hA.1, hn⟩).1 hA.1, fun h' => hA.2 ⟨hA.1, h'.2⟩⟩,
        fun hA => ⟨(h fun hn => hA.2 ⟨hA.1, hn⟩).2 hA.1, fun h' => hA.2 ⟨hA.1, h'.2⟩⟩⟩
    intro hAV
    by_cases hAW : (A ∩ W).Nonempty
    · have hb : ∀ {b b' : Marking X}, InsideEq W b b' → (A ∈ b.seams ↔ A ∈ b'.seams) :=
        fun {b b'} hbb => ⟨fun h => ((Set.ext_iff.1 hbb.2.2 A).1 ⟨h, hAW⟩).1,
          fun h => ((Set.ext_iff.1 hbb.2.2 A).2 ⟨h, hAW⟩).1⟩
      rw [hb haa, hb hxx]
      exact ⟨fun h => ((Set.ext_iff.1 h₁.2.2.2.2 A).1 ⟨h, fun h' => hAV h'.2⟩).1,
        fun h => ((Set.ext_iff.1 h₁.2.2.2.2 A).2 ⟨h, fun h' => hAV h'.2⟩).1⟩
    · exact ⟨fun h => ((Set.ext_iff.1 ha.2.2.2.2 A).1 ⟨h, fun h' => hAW h'.2⟩).1,
        fun h => ((Set.ext_iff.1 ha.2.2.2.2 A).2 ⟨h, fun h' => hAW h'.2⟩).1⟩

/-- A step in another piece slides past a walk in one piece. -/
theorem exists_stepsIn_slide (hℛ : ℛ ⊆ piecesIn I U D) (hW : W ∈ piecesIn I U D) (hWℛ : W ∉ ℛ)
    {a a₁ b : Rel U M} (ha : InStar M U D a.1) (h : (relGraph U M).Adj a a₁)
    (hstep : ∃ W' ∈ ℛ, IsStepIn W' a.1 a₁.1) (p : (relGraph U M).Walk a₁ b)
    (hp : StepsIn {W} p) :
    ∃ (c : Rel U M) (q : (relGraph U M).Walk a c) (h' : (relGraph U M).Adj c b),
      StepsIn {W} q ∧ (∃ W' ∈ ℛ, IsStepIn W' c.1 b.1) ∧
        WalkHomotopic (relCells U M) (Walk.cons h p) (q.append (Walk.cons h' .nil)) := by
  induction p generalizing a with
  | nil => exact ⟨_, .nil, h, stepsIn_nil _, hstep, by rw [nil_append]; exact .refl _⟩
  | @cons a₁ x₁ b e p ih =>
    obtain ⟨W', hW', V, hVW', hVm, hV⟩ := hstep
    obtain ⟨⟨W₁, hW₁, V₁, hV₁W, hV₁m, hV₁⟩, hp'⟩ := stepsIn_cons.1 hp
    have hW₁e : W₁ = W := hW₁
    subst hW₁e
    have hd : Disjoint W₁ W' := (IsCut.piece_eq_or_disjoint (hℛ hW') hW).resolve_left
      fun e' => hWℛ (e'.symm ▸ hW')
    have ha₁ := IsCut.inStar_of_agreeOutside ha (hℛ hW') hVW' hV
    have hx₁ := IsCut.inStar_of_agreeOutside ha₁ hW hV₁W hV₁
    have hax := IsCut.compatible ha hx₁ hW
    set x₀ : Marking X := splice hax with hx₀
    have hagr : Marking.AgreeOutside W₁ a.1 x₀ := agreeOutside_splice hax
    have hins : InsideEq W₁ x₀ x₁.1 := splice_inside hax
    have hia : InsideEq W₁ a.1 a₁.1 := insideEq_of_agreeOutside hV (IsCut.isAdapted_piece ha hW)
      (IsCut.isAdapted_piece ha₁ hW) ((hd.mono_right hVW').symm)
    have h01 : Marking.AgreeOutside V₁ a.1 x₀ :=
      agreeOutside_of_insideEq (IsCut.compatible ha ha₁ hW) hV₁W hV₁ hagr hia hins
    have hxS : InStar M U D x₀ := IsCut.inStar_of_agreeOutside ha hW hV₁W h01
    have hV' : Marking.AgreeOutside V x₀ x₁.1 := by
      have h2 := agreeOutside_splice_splice (hd.mono_right hVW') hax
        (IsCut.compatible ha₁ hx₁ hW) hV
      rwa [splice_eq_of_agreeOutside (IsCut.compatible ha₁ hx₁ hW)
        (agreeOutside_mono (IsCut.isAdapted_piece ha₁ hW) hV₁W hV₁) rfl rfl rfl] at h2
    have hne₀ : a.1 ≠ x₀ := fun he => e.ne (Subtype.ext (eq_of_agreeOutside_of_insideEq
      (agreeOutside_mono (IsCut.isAdapted_piece ha₁ hW) hV₁W hV₁)
      (hia.symm.trans (he.symm ▸ hins))))
    have hne₁ : x₀ ≠ x₁.1 := fun he => h.ne (Subtype.ext (eq_of_agreeOutside_of_insideEq
      (agreeOutside_trans hagr (he.symm ▸ agreeOutside_symm
        (agreeOutside_mono (IsCut.isAdapted_piece ha₁ hW) hV₁W hV₁))) hia))
    let x₀' : Rel U M := ⟨x₀, hxS.1⟩
    have e₀ : (relGraph U M).Adj a x₀' :=
      ⟨fun he => hne₀ (congrArg (fun z : Rel U M => z.1) he),
        V₁, hV₁W.trans hW.2, hV₁m, h01⟩
    have e₁ : (relGraph U M).Adj x₀' x₁ :=
      ⟨fun he => hne₁ (congrArg (fun z : Rel U M => z.1) he),
        V, hVW'.trans (hℛ hW').2, hVm, hV'⟩
    obtain ⟨c, q, h', hq, hstep', hhom⟩ :=
      ih (a := x₀') hxS e₁ ⟨W', hW', V, hVW', hVm, hV'⟩ hp'
    refine ⟨c, .cons e₀ q, h', stepsIn_cons.2 ⟨⟨W₁, rfl, V₁, hV₁W, hV₁m, h01⟩, hq⟩, hstep', ?_⟩
    have hsq : WalkHomotopic (relCells U M) (Walk.cons h (Walk.cons e .nil))
        (Walk.cons e₀ (Walk.cons e₁ .nil)) := by
      refine .of_append_reverse_nil (.of_mem (.inl ⟨a.1, a₁.1, x₁.1, x₀, V, V₁,
        hVW'.trans (hℛ hW').2, hV₁W.trans hW.2, hVm, hV₁m, ((hd.mono_left hV₁W).mono_right
          hVW').symm, hV, hV', h01, hV₁, ?_⟩))
      simp [x₀']
    rw [cons_append]
    refine WalkHomotopic.trans ?_ (hhom.cons e₀)
    simpa [cons_append] using hsq.append_right p

/-- A walk with steps in `W` and in other pieces may be sorted: first those in `W`. -/
theorem exists_sorted (hℛ : ℛ ⊆ piecesIn I U D) (hW : W ∈ piecesIn I U D) (hWℛ : W ∉ ℛ)
    {a b : Rel U M} (p : (relGraph U M).Walk a b) (hp : StepsIn (insert W ℛ) p)
    (ha : InStar M U D a.1) :
    ∃ (c : Rel U M) (q : (relGraph U M).Walk a c) (r : (relGraph U M).Walk c b),
      StepsIn {W} q ∧ StepsIn ℛ r ∧ WalkHomotopic (relCells U M) p (q.append r) := by
  induction p with
  | nil => exact ⟨_, .nil, .nil, stepsIn_nil _, stepsIn_nil _, .refl _⟩
  | @cons a a₁ b h p ih =>
    obtain ⟨⟨W', hW', V, hVW, hVm, hV⟩, hp'⟩ := stepsIn_cons.1 hp
    have hW'p : W' ∈ piecesIn I U D := insert_subset hW hℛ hW'
    obtain ⟨c, q, r, hq, hr, hhom⟩ := ih hp' (IsCut.inStar_of_agreeOutside ha hW'p hVW hV)
    rcases hW' with hW' | hW'
    · subst hW'
      exact ⟨c, .cons h q, r, stepsIn_cons.2 ⟨⟨W', rfl, V, hVW, hVm, hV⟩, hq⟩, hr,
        by rw [cons_append]; exact hhom.cons h⟩
    · obtain ⟨c', q', h', hq', hstep, hslide⟩ :=
        exists_stepsIn_slide hℛ hW hWℛ ha h ⟨W', hW', V, hVW, hVm, hV⟩ q hq
      refine ⟨c', q', .cons h' r, hq', stepsIn_cons.2 ⟨hstep, hr⟩, ?_⟩
      refine (hhom.cons h).trans ?_
      simpa [← Walk.append_assoc, cons_append] using hslide.append_right r

/-- A closed walk with steps in finitely many pieces is null if those of each piece are. -/
theorem walkHomotopic_nil_of_stepsIn (hℛf : ℛ.Finite) (hℛ : ℛ ⊆ piecesIn I U D)
    (hnull : ∀ N, InStar M U D N → ∀ W ∈ piecesIn I U D, ∀ (x : Rel W N)
      (q : (relGraph W N).Walk x x), WalkHomotopic (relCells W N) q .nil)
    {a : Rel U M} (ha : InStar M U D a.1) (p : (relGraph U M).Walk a a) (hp : StepsIn ℛ p) :
    WalkHomotopic (relCells U M) p .nil := by
  induction ℛ, hℛf using Set.Finite.induction_on generalizing a with
  | empty =>
    cases p with
    | nil => exact .refl _
    | cons h q => exact absurd (stepsIn_cons.1 hp).1 (by simp)
  | @insert W ℛ hWℛ _ ih =>
    have hW := hℛ (mem_insert W ℛ)
    have hℛ' := (subset_insert W ℛ).trans hℛ
    obtain ⟨c, q, r, hq, hr, hhom⟩ := exists_sorted hℛ' hW hWℛ p hp ha
    have hc : InStar M U D c.1 :=
      IsCut.inStar_of_stepsIn (singleton_subset_iff.2 hW) hq ha c q.end_mem_support
    obtain rfl : c = a := Subtype.ext (eq_of_agreeOutside_of_insideEq
      (agreeOutside_symm (IsCut.agreeOutside_of_stepsIn hW hq ha))
      (IsCut.insideEq_of_stepsIn hℛ' hW hWℛ hr hc))
    refine hhom.trans ?_
    exact (walkHomotopic_nil_of_stepsIn_singleton hW.2 (IsCut.isAdapted_piece ha hW)
      (hnull _ ha W hW) hq).append (ih hℛ' hc r hr)

/-- A cut has finitely many pieces. -/
theorem finite_piecesIn {g n : ℕ} (hS : IsOfType S g n 0) (hC : IsCut M U D) :
    (piecesIn I U D).Finite := by
  classical
  refine ((finite_isPants M hS).image fun P =>
    if h : P.Nonempty then connectedComponentIn (region I D) h.some else ∅).subset fun W hW => ?_
  obtain ⟨P, hP, hPW⟩ :=
    exists_isPants_subset (M := M) ⟨D, hC.subset_curves, hW.1⟩
  have hne := (isConnected_of_isCutComponent hP).nonempty
  exact ⟨P, hP, (dif_pos hne).trans
    (eq_connectedComponentIn_of_mem hW.1 (hPW hne.some_mem)).symm⟩

/-- Two markings of a star are joined by steps in the pieces if these have connected complexes. -/
theorem exists_stepsIn_of_inStar (hC : IsCut M U D) (hℛf : ℛ.Finite)
    (hℛ : ℛ ⊆ piecesIn I U D)
    (hconn : ∀ N, InStar M U D N → ∀ W ∈ piecesIn I U D, (relGraph W N).Connected)
    {a b : Rel U M} (ha : InStar M U D a.1) (hb : InStar M U D b.1)
    (hrest : ∀ W ∈ piecesIn I U D, W ∉ ℛ → InsideEq W a.1 b.1) :
    ∃ p : (relGraph U M).Walk a b, StepsIn ℛ p := by
  induction ℛ, hℛf using Set.Finite.induction_on generalizing a with
  | empty =>
    obtain rfl : a = b := Subtype.ext (hC.eq_of_insideEq ha hb fun W hW => hrest W hW (by simp))
    exact ⟨.nil, stepsIn_nil _⟩
  | @insert W ℛ hWℛ _ ih =>
    have hW := hℛ (mem_insert W ℛ)
    have hℛ' := (subset_insert W ℛ).trans hℛ
    have hab := IsCut.compatible ha hb hW
    let z₀ : Rel W a.1 := ⟨splice hab, agreeOutside_splice hab⟩
    obtain ⟨q⟩ := (hconn _ ha W hW).preconnected
      ⟨a.1, agreeOutside_refl (IsCut.isAdapted_piece ha hW)⟩ z₀
    let q' : (relGraph U M).Walk a (relIncl hW.2 a z₀) :=
      (inclWalk hW.2 q).copy (Subtype.ext rfl) rfl
    have hzS : InStar M U D (relIncl hW.2 a z₀).1 :=
      IsCut.inStar_of_agreeOutside ha hW Subset.rfl (agreeOutside_splice hab)
    obtain ⟨r, hr⟩ := ih hℛ' hzS fun W' hW' hW'ℛ => by
      rcases eq_or_ne W' W with rfl | hne
      · exact splice_inside hab
      · refine (insideEq_of_agreeOutside (agreeOutside_splice hab)
          (IsCut.isAdapted_piece ha hW') (IsCut.isAdapted_piece hzS hW') ?_).symm.trans
          (hrest W' hW' fun h' => hW'ℛ (h'.resolve_left hne))
        exact ((IsCut.piece_eq_or_disjoint hW hW').resolve_left hne).symm
    refine ⟨q'.append r, stepsIn_append.2 ⟨?_, hr.mono fun Z hZ => ⟨Z, .inr hZ, Subset.rfl⟩⟩⟩
    intro d hd
    obtain ⟨Z, hZ, hs⟩ := stepsIn_inclWalk hW.2 q d (by simpa [q'] using hd)
    exact ⟨W, .inl rfl, (show Z = W from hZ) ▸ hs⟩

end BordismPresentation.Markings
