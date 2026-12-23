/-
Simple connectivity of a complex of standard markings from its walks inside small pieces.
-/
import Canon.Lemmas.BordismPresentation.Markings.Main
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.BordismPresentation.Markings.StarComplex
import Canon.Lemmas.AdditionalLemmas.Lego.Cells
import Canon.Lemmas.AdditionalLemmas.Lego.StandardSeams
import Canon.Surface.LegoTeichmuller.Proofs

/-!
# Reduction of relations to small pieces

Let a graph have the standard markings of a surface, or classes of them, as vertices, and let some
of its walks be marked as walks inside a piece.  Suppose that standard markings which agree outside
the place of a move are joined by a walk inside it, that walks inside a place of relations are
determined by their ends up to homotopy, and that walks inside disjoint places commute.  Then the
complex is simply connected, since the complex of all markings is.

## Main results

* `AdditionalLemmas.Lego.exists_walk_inter`: markings which agree outside two pieces are joined inside
  both.
* `AdditionalLemmas.Lego.IsLocalSystem.isSimplyConnectedWith`: the reduction.
-/

open scoped Manifold ContDiff
open Set Surface BordismPresentation BordismPresentation.Markings SimpleGraph

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M N : Marking X} {U V W W' : Set S} {g n : ℕ}

/-- The literal complex of an adapted piece is simply connected. -/
theorem isSimplyConnectedWith_relGraph (hS : IsOfType S g n 0) (hU : M.IsAdapted U) :
    (relGraph U M).IsSimplyConnectedWith (relCells U M) :=
  isSimplyConnectedWith_relCells (isPieceCount X) hS
    (hasNerve_of_hasCompletion hS (hasCompletion X hS)) hU

/-- **Two pieces.**  Markings which agree outside two pieces are joined by steps which happen
inside both. -/
theorem exists_walk_inter (hS : IsOfType S g n 0) (h : Marking.AgreeOutside W M N)
    (h' : Marking.AgreeOutside W' M N) :
    ∃ p : (relGraph W M).Walk ⟨M, agreeOutside_refl h.1⟩ ⟨N, h⟩,
      ∀ d ∈ p.darts, IsStepIn (W ∩ W') d.fst.1 d.snd.1 := by
  set D : Set (Set S) := {c ∈ M.curves | ¬ (c ⊆ W ∧ c ⊆ W')} with hD
  have hC : IsCut M W D := ⟨h.1, fun c hc => ⟨hc.1, fun hh => hc.2 hh.1⟩, sep_subset _ _⟩
  have hN : InStar M W D N := by
    refine ⟨h, fun c hc => ?_, fun c hc => ?_⟩
    · by_cases hcW : c ⊆ W
      · exact ((Set.ext_iff.1 h'.2.2.1 c).1 ⟨hc.1, fun hcW' => hc.2 ⟨hcW, hcW'⟩⟩).1
      · exact ((Set.ext_iff.1 h.2.2.1 c).1 ⟨hc.1, hcW⟩).1
    · by_cases hcW : c ⊆ W
      · exact (compatible_of_agreeOutside h').points_eq c ⟨hc.1, fun hcW' => hc.2 ⟨hcW, hcW'⟩⟩
      · exact (compatible_of_agreeOutside h).points_eq c ⟨hc.1, hcW⟩
  obtain ⟨p, hp⟩ := exists_stepsIn_of_inStar (ℛ := {Z ∈ piecesIn I W D | Z ⊆ W'}) hC
    ((finite_piecesIn hS hC).subset (sep_subset _ _)) (sep_subset _ _)
    (fun A hA Z hZ => (isSimplyConnectedWith_relGraph hS (IsCut.isAdapted_piece hA hZ)).1)
    (a := ⟨M, agreeOutside_refl h.1⟩) (b := ⟨N, h⟩) hC.inStar_self hN fun Z hZ hZ' =>
      insideEq_of_agreeOutside h' (IsCut.isAdapted_piece hC.inStar_self hZ)
        (IsCut.isAdapted_piece hN hZ)
        ((subset_or_disjoint_of_subset (D := outer M W') (D' := D) (fun c hc => ⟨hc.1, fun hh => hc.2 hh.2⟩)
          (isCutComponent_outer h'.1) hZ.1).resolve_left fun hs => hZ' ⟨hZ, hs⟩).symm
  refine ⟨p, fun d hd => ?_⟩
  obtain ⟨Z, hZ, hs⟩ := hp d hd
  exact hs.mono (subset_inter hZ.1.2 hZ.2)

/-- The standard companion, as a standard marking. -/
def std (M : Marking X) : StandardMarking X :=
  ⟨standardise M, isStandard_standardise M⟩

omit [FiniteDimensional ℝ E] in
/-- A standard marking is its own companion. -/
theorem std_val (M : StandardMarking X) : std M.1 = M :=
  Subtype.ext (standardise_of_isStandard M.2)

variable {C : Type*} {G : SimpleGraph C} {F : ∀ x, Set (G.Walk x x)}
  {cls : StandardMarking X → C}
  {L : ∀ (_ : Set S) (M N : StandardMarking X), Set (G.Walk (cls M) (cls N))}

omit [FiniteDimensional ℝ E] in
variable (F cls L) in
/-- The walks in `L W M N` are the walks from `M` to `N` *inside* `W`, for a complex whose vertices
are classes of standard markings: they behave as the walks of a complex which is given by moves and
relations inside small pieces. -/
structure IsLocalSystem : Prop where
  /-- The constant walk is inside every piece. -/
  nil_mem : ∀ (W : Set S) (M : StandardMarking X), .nil ∈ L W M M
  /-- Walks inside a piece compose. -/
  append_mem : ∀ {W : Set S} {M N P : StandardMarking X} {p : G.Walk (cls M) (cls N)}
    {q : G.Walk (cls N) (cls P)}, p ∈ L W M N → q ∈ L W N P → p.append q ∈ L W M P
  /-- A walk inside a piece is inside a larger one. -/
  mono : ∀ {V W : Set S} (M N : StandardMarking X), V ⊆ W → L V M N ⊆ L W M N
  /-- Markings which agree outside the place of a move are joined inside it. -/
  nonempty : ∀ {V : Set S} {M N : StandardMarking X}, Marking.IsMovePiece V →
    Marking.AgreeOutside V M.1 N.1 → (L V M N).Nonempty
  /-- Walks inside a place of relations are determined by their ends up to homotopy. -/
  homotopic : ∀ {W : Set S} {M N : StandardMarking X}, Marking.IsRelationPiece W →
    Marking.AgreeOutside W M.1 N.1 → ∀ p ∈ L W M N, ∀ q ∈ L W M N, WalkHomotopic F p q
  /-- Moves inside disjoint places commute. -/
  square : ∀ {U V : Set S} {M M₁ M₂ M₁₂ : StandardMarking X}, Marking.IsMovePiece U →
    Marking.IsMovePiece V → Disjoint U V → Marking.AgreeOutside U M.1 M₁.1 →
    Marking.AgreeOutside U M₂.1 M₁₂.1 → Marking.AgreeOutside V M.1 M₂.1 →
    Marking.AgreeOutside V M₁.1 M₁₂.1 → ∃ p ∈ L U M M₁, ∃ q ∈ L V M₁ M₁₂, ∃ q' ∈ L V M M₂,
      ∃ p' ∈ L U M₂ M₁₂, WalkHomotopic F (p.append q) (q'.append p')

namespace IsLocalSystem

variable (hL : IsLocalSystem F cls L)
include hL

omit [FiniteDimensional ℝ E] in
/-- A literal walk with steps in `W` has companions joined by a walk which is inside `W` and inside
every larger set. -/
theorem exists_mem_of_stepsIn {a b : Rel U M} (p : (relGraph U M).Walk a b)
    (hp : ∀ d ∈ p.darts, IsStepIn W d.fst.1 d.snd.1) :
    ∃ q : G.Walk (cls (std a.1)) (cls (std b.1)), ∀ W', W ⊆ W' → q ∈ L W' (std a.1) (std b.1) := by
  induction p with
  | nil => exact ⟨.nil, fun W' _ => hL.nil_mem W' _⟩
  | @cons a c b h p ih =>
    obtain ⟨q, hq⟩ := ih fun d hd => hp d (List.mem_cons_of_mem _ hd)
    obtain ⟨V, hVW, hV, hag⟩ := hp _ (List.mem_cons_self)
    obtain ⟨r, hr⟩ := hL.nonempty (M := std a.1) (N := std c.1) hV (agreeOutside_standardise hag)
    exact ⟨r.append q, fun W' hW' =>
      hL.append_mem (hL.mono _ _ (hVW.trans hW') hr) (hq W' hW')⟩

/-- Companions of markings which agree outside two pieces are joined by a walk inside both. -/
theorem exists_mem_inter (hS : IsOfType S g n 0) (h : Marking.AgreeOutside W M N)
    (h' : Marking.AgreeOutside W' M N) :
    ∃ q : G.Walk (cls (std M)) (cls (std N)), q ∈ L W (std M) (std N) ∧ q ∈ L W' (std M) (std N) := by
  obtain ⟨p, hp⟩ := exists_walk_inter hS h h'
  obtain ⟨q, hq⟩ := hL.exists_mem_of_stepsIn p hp
  exact ⟨q, hq W inter_subset_left, hq W' inter_subset_right⟩

/-- **Coherence.**  A walk inside one piece is homotopic to one inside another piece outside which
its ends agree, too. -/
theorem exists_homotopic (hS : IsOfType S g n 0) (hW : Marking.IsRelationPiece W)
    (h : Marking.AgreeOutside W M N) (h' : Marking.AgreeOutside W' M N)
    {p : G.Walk (cls (std M)) (cls (std N))} (hp : p ∈ L W (std M) (std N)) :
    ∃ q ∈ L W' (std M) (std N), WalkHomotopic F p q := by
  obtain ⟨q, hq, hq'⟩ := hL.exists_mem_inter hS h h'
  exact ⟨q, hq', hL.homotopic hW (agreeOutside_standardise h) p hp q hq⟩

end IsLocalSystem

/-- A complex is simply connected if a simply connected one maps to it with a section of the
vertices, such that each edge comes from a walk between values of the section. -/
theorem isSimplyConnectedWith_of_section {V₀ : Type*} {G₀ : SimpleGraph V₀}
    {F₀ : ∀ x, Set (G₀.Walk x x)} (hG : G₀.IsSimplyConnectedWith F₀) (f : V₀ → C)
    (e : ∀ a b, G₀.Adj a b → G.Walk (f a) (f b))
    (hrev : ∀ a b (h : G₀.Adj a b), WalkHomotopic F ((e a b h).append (e b a h.symm)) .nil)
    (hcell : ∀ a, ∀ c ∈ F₀ a, WalkHomotopic F (mapWalk f e c) .nil)
    (s : C → V₀) (hs : ∀ x, f (s x) = x)
    (hedge : ∀ x y (h : G.Adj x y), ∃ p : G₀.Walk (s x) (s y),
      WalkHomotopic F ((mapWalk f e p).copy (hs x) (hs y)) (.cons h .nil)) :
    G.IsSimplyConnectedWith F := by
  have hlift : ∀ {x y : C} (q : G.Walk x y), ∃ p : G₀.Walk (s x) (s y),
      WalkHomotopic F ((mapWalk f e p).copy (hs x) (hs y)) q := by
    intro x y q
    induction q with
    | nil => exact ⟨.nil, .of_eq (by simp [mapWalk])⟩
    | cons h q ih =>
      obtain ⟨p, hp⟩ := hedge _ _ h
      obtain ⟨p', hp'⟩ := ih
      refine ⟨p.append p', ?_⟩
      rw [mapWalk_append, ← Walk.append_copy_copy (hv := hs _)]
      simpa using hp.append hp'
  obtain ⟨a⟩ := hG.1.nonempty
  have : Nonempty C := ⟨f a⟩
  refine ⟨⟨fun x y => ?_⟩, fun x q => ?_⟩
  · obtain ⟨p⟩ := hG.1.preconnected (s x) (s y)
    exact ⟨(mapWalk f e p).copy (hs x) (hs y)⟩
  · obtain ⟨p, hp⟩ := hlift q
    refine hp.symm.trans ?_
    have h := WalkHomotopic.mapWalk f e hrev hcell (hG.2 _ p)
    generalize mapWalk f e p = r at h
    have key : ∀ {u v : C} (huv : u = v) (r : G.Walk u u), WalkHomotopic F r .nil →
        WalkHomotopic F (r.copy huv huv) .nil := by
      rintro u _ rfl r hr
      exact hr
    exact key (hs x) r h

namespace IsLocalSystem

variable (hL : IsLocalSystem F cls L)
include hL

omit [FiniteDimensional ℝ E] in
/-- The companions of the ends of a step are joined by a walk inside its place. -/
theorem exists_edgeWalk {a b : Rel U M} (h : (relGraph U M).Adj a b) :
    ∃ p : G.Walk (cls (std a.1)) (cls (std b.1)), ∃ V, Marking.IsMovePiece V ∧
      Marking.AgreeOutside V a.1 b.1 ∧ p ∈ L V (std a.1) (std b.1) := by
  obtain ⟨V, -, hV, hag⟩ := h.2
  obtain ⟨p, hp⟩ := hL.nonempty (M := std a.1) (N := std b.1) hV (agreeOutside_standardise hag)
  exact ⟨p, V, hV, hag, hp⟩

/-- A walk between the companions of the ends of a step. -/
def edgeWalk {a b : Rel U M} (h : (relGraph U M).Adj a b) :
    G.Walk (cls (std a.1)) (cls (std b.1)) :=
  (hL.exists_edgeWalk h).choose

variable (hS : IsOfType S g n 0)
include hS

/-- The chosen walk is homotopic to every walk inside a piece outside which the ends agree. -/
theorem edgeWalk_homotopic {a b : Rel U M} (h : (relGraph U M).Adj a b)
    (hW : Marking.IsRelationPiece W) (hag : Marking.AgreeOutside W a.1 b.1)
    {p : G.Walk (cls (std a.1)) (cls (std b.1))} (hp : p ∈ L W (std a.1) (std b.1)) :
    WalkHomotopic F (hL.edgeWalk h) p := by
  obtain ⟨V, hV, hag', hmem⟩ := (hL.exists_edgeWalk h).choose_spec
  obtain ⟨q, hq, hpq⟩ := hL.exists_homotopic hS (isRelationPiece_of_isMovePiece hV) hag' hag hmem
  exact hpq.trans (hL.homotopic hW (agreeOutside_standardise hag) q hq p hp)

/-- A step and the step back give a null walk. -/
theorem edgeWalk_append_symm {a b : Rel U M} (h : (relGraph U M).Adj a b) :
    WalkHomotopic F ((hL.edgeWalk h).append (hL.edgeWalk h.symm)) .nil := by
  obtain ⟨V, hV, hag, hp⟩ := (hL.exists_edgeWalk h).choose_spec
  have hV' := isRelationPiece_of_isMovePiece hV
  obtain ⟨q, hq⟩ := hL.nonempty (M := std b.1) (N := std a.1) hV
    (agreeOutside_standardise (agreeOutside_symm hag))
  refine (WalkHomotopic.append_left _
    (hL.edgeWalk_homotopic hS h.symm hV' (agreeOutside_symm hag) hq)).trans ?_
  exact hL.homotopic hV' (agreeOutside_refl (agreeOutside_standardise hag).1) _
    (hL.append_mem hp hq) _ (hL.nil_mem V _)

/-- Markings which agree outside a place of relations have companions joined inside it. -/
theorem exists_mem (h : Marking.AgreeOutside W M N) :
    ∃ q : G.Walk (cls (std M)) (cls (std N)), q ∈ L W (std M) (std N) := by
  obtain ⟨q, hq, -⟩ := hL.exists_mem_inter hS h h
  exact ⟨q, hq⟩

/-- A walk of markings which pairwise agree outside a place of relations gives a walk inside it. -/
theorem exists_mapWalk_homotopic (hW : Marking.IsRelationPiece W) {a b : Rel U M}
    (p : (relGraph U M).Walk a b)
    (hp : ∀ x ∈ p.support, ∀ y ∈ p.support, Marking.AgreeOutside W x.1 y.1) :
    ∃ q ∈ L W (std a.1) (std b.1), WalkHomotopic F
      (mapWalk (fun x : Rel U M => cls (std x.1)) (fun _ _ h => hL.edgeWalk h) p) q := by
  induction p with
  | nil => exact ⟨.nil, hL.nil_mem W _, .refl _⟩
  | @cons a c b h p ih =>
    obtain ⟨q, hq, hpq⟩ := ih fun x hx y hy => hp x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)
    have hac := hp a (List.mem_cons_self) c (List.mem_cons_of_mem _ p.start_mem_support)
    obtain ⟨r, hr⟩ := hL.exists_mem hS hac
    exact ⟨r.append q, hL.append_mem hr hq, (hL.edgeWalk_homotopic hS h hW hac hr).append hpq⟩

/-- Cells of literal markings give null walks. -/
theorem mapWalk_cell_homotopic {a : Rel U M} {c : (relGraph U M).Walk a a}
    (hc : c ∈ relCells U M a) : WalkHomotopic F
      (mapWalk (fun x : Rel U M => cls (std x.1)) (fun _ _ h => hL.edgeWalk h) c) .nil := by
  rcases hc with ⟨A, A₁, A₁₂, A₂, U₁, U₂, -, -, hU₁, hU₂, hd, h₁, h₁', h₂, h₂', hs⟩ |
    ⟨W, -, hW, hag⟩
  swap
  · obtain ⟨q, hq, hcq⟩ := hL.exists_mapWalk_homotopic hS hW c fun x hx y hy =>
      hag _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
    have haa := hag _ (List.mem_map_of_mem c.start_mem_support) _
      (List.mem_map_of_mem c.start_mem_support)
    exact hcq.trans (hL.homotopic hW (agreeOutside_standardise haa) q hq _ (hL.nil_mem W _))
  cases c with | nil => simp at hs | cons a₁ c => ?_
  cases c with | nil => simp at hs | cons a₂ c => ?_
  cases c with | nil => simp at hs | cons a₃ c => ?_
  cases c with | nil => simp at hs | cons a₄ c => ?_
  cases c with | nil => ?_ | cons a₅ c => cases c <;> simp at hs
  simp only [Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil,
    List.cons.injEq, and_true] at hs
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hs
  simp only [mapWalk, Walk.append_nil]
  have hR₁ := isRelationPiece_of_isMovePiece hU₁
  have hR₂ := isRelationPiece_of_isMovePiece hU₂
  obtain ⟨p, hp, q, hq, q', hq', p', hp', hsq⟩ := hL.square (M := std _) (M₁ := std _)
    (M₂ := std _) (M₁₂ := std _) hU₁ hU₂ hd
    (agreeOutside_standardise h₁) (agreeOutside_standardise h₁') (agreeOutside_standardise h₂)
    (agreeOutside_standardise h₂')
  obtain ⟨r, hr⟩ := hL.exists_mem hS (agreeOutside_symm h₁')
  obtain ⟨t, ht⟩ := hL.exists_mem hS (agreeOutside_symm h₂)
  have e₁ := hL.edgeWalk_homotopic hS a₁ hR₁ h₁ hp
  have e₂ := hL.edgeWalk_homotopic hS a₂ hR₂ h₂' hq
  have e₃ := hL.edgeWalk_homotopic hS a₃ hR₁ (agreeOutside_symm h₁') hr
  have e₄ := hL.edgeWalk_homotopic hS a₄ hR₂ (agreeOutside_symm h₂) ht
  refine (e₁.append (e₂.append (e₃.append e₄))).trans ?_
  rw [Walk.append_assoc]
  refine (hsq.append_right _).trans ?_
  rw [← Walk.append_assoc, Walk.append_assoc p']
  have c₁ := hL.homotopic hR₁ (agreeOutside_refl (agreeOutside_standardise h₁').1) _
    (hL.append_mem hp' hr) _ (hL.nil_mem U₁ _)
  refine (WalkHomotopic.append_left _ (c₁.append_right _)).trans ?_
  rw [Walk.nil_append]
  exact hL.homotopic hR₂ (agreeOutside_refl (agreeOutside_standardise h₂).1) _
    (hL.append_mem hq' ht) _ (hL.nil_mem U₂ _)

/-- The walk chosen for a step between standard markings is homotopic to those inside its place. -/
theorem edgeWalk_copy_homotopic {a b : Rel U M} (h : (relGraph U M).Adj a b)
    {A B : StandardMarking X} (hA : std a.1 = A) (hB : std b.1 = B)
    (hV : Marking.IsMovePiece V) (hag : Marking.AgreeOutside V a.1 b.1) {p : G.Walk (cls A) (cls B)}
    (hp : p ∈ L V A B) : WalkHomotopic F
      ((hL.edgeWalk h).copy (congrArg cls hA) (congrArg cls hB)) p := by
  subst hA hB
  exact hL.edgeWalk_homotopic hS h (isRelationPiece_of_isMovePiece hV) hag hp

/-- **The reduction to small pieces.**  A complex of classes of standard markings with a local
system of walks is simply connected, if markings of one class are joined by walks inside places of
moves which are constant, and every edge is homotopic to a walk inside a place of moves. -/
theorem isSimplyConnectedWith [Nonempty C] (hcls : Function.Surjective cls)
    (hiso : ∀ A B : StandardMarking X, cls A = cls B → Relation.ReflTransGen
      (fun A B : StandardMarking X => ∃ (e : cls A = cls B) (V : Set S), Marking.IsMovePiece V ∧
        Marking.AgreeOutside V A.1 B.1 ∧ Walk.nil.copy rfl e ∈ L V A B) A B)
    (hedge : ∀ (x y : C) (h : G.Adj x y), ∃ (A B : StandardMarking X) (hA : cls A = x)
      (hB : cls B = y) (V : Set S) (p : G.Walk (cls A) (cls B)), Marking.IsMovePiece V ∧
        Marking.AgreeOutside V A.1 B.1 ∧ p ∈ L V A B ∧
          WalkHomotopic F (p.copy hA hB) (.cons h .nil)) :
    G.IsSimplyConnectedWith F := by
  obtain ⟨A₀, -⟩ := hcls (Classical.arbitrary C)
  have hconn := isConnected_interior X hS
  have hsub : ∀ (N : Marking X) (V : Set S), N.IsAdapted V → V ⊆ I.interior S := by
    rintro N V hV x hx
    rw [← ModelWithCorners.compl_boundary]
    exact notMem_boundary_of_isAdapted hV hx
  let r : StandardMarking X → Rel (I.interior S) A₀.1 := fun A =>
    ⟨A.1, agreeOutside_interior hconn A₀.1 A.1⟩
  let f : Rel (I.interior S) A₀.1 → C := fun x => cls (std x.1)
  let e : ∀ a b, (relGraph (I.interior S) A₀.1).Adj a b → G.Walk (f a) (f b) :=
    fun _ _ h => hL.edgeWalk h
  have hf : ∀ A, f (r A) = cls A := fun A => congrArg cls (std_val A)
  -- walks of classes which come from literal ones
  have hlocal : ∀ (A B : StandardMarking X) (V : Set S), Marking.IsMovePiece V →
      Marking.AgreeOutside V A.1 B.1 → ∀ p ∈ L V A B,
      ∃ w : (relGraph (I.interior S) A₀.1).Walk (r A) (r B),
        WalkHomotopic F ((mapWalk f e w).copy (hf A) (hf B)) p := by
    intro A B V hV hag p hp
    rcases eq_or_ne A B with rfl | hne
    · refine ⟨.nil, ?_⟩
      refine (WalkHomotopic.of_eq (by simp [mapWalk])).trans
        (hL.homotopic (isRelationPiece_of_isMovePiece hV) hag _ (hL.nil_mem V A) p hp)
    · have h : (relGraph (I.interior S) A₀.1).Adj (r A) (r B) :=
        ⟨fun he => hne (Subtype.ext (congrArg (fun z : Rel (I.interior S) A₀.1 => z.1) he)), V,
          hsub _ _ hag.1, hV, hag⟩
      refine ⟨.cons h .nil, ?_⟩
      have := hL.edgeWalk_copy_homotopic hS h (std_val A) (std_val B) hV hag hp
      refine (WalkHomotopic.of_eq ?_).trans this
      simp only [mapWalk, Walk.append_nil]
      rfl
  have happ : ∀ {a b c : Rel (I.interior S) A₀.1} {u v w : C} (hu : f a = u) (hv : f b = v)
      (hw : f c = w) {p : (relGraph (I.interior S) A₀.1).Walk a b}
      {p' : (relGraph (I.interior S) A₀.1).Walk b c} {q : G.Walk u v} {q' : G.Walk v w},
      WalkHomotopic F ((mapWalk f e p).copy hu hv) q →
      WalkHomotopic F ((mapWalk f e p').copy hv hw) q' →
      WalkHomotopic F ((mapWalk f e (p.append p')).copy hu hw) (q.append q') := by
    intro a b c u v w hu hv hw p p' q q' h h'
    subst hu hv hw
    simpa only [mapWalk_append, Walk.copy_rfl_rfl] using h.append h'
  have hfib : ∀ A B : StandardMarking X, ∀ he : cls A = cls B,
      ∃ w : (relGraph (I.interior S) A₀.1).Walk (r A) (r B),
        WalkHomotopic F ((mapWalk f e w).copy ((hf A).trans he) (hf B)) .nil := by
    intro A B he
    have h := hiso A B he
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil, .of_eq (by simp [mapWalk])⟩
    | @head A A' hAA' _ ih =>
      obtain ⟨e', V, hV, hag, hp⟩ := hAA'
      obtain ⟨w, hw⟩ := hlocal A A' V hV hag _ hp
      obtain ⟨w', hw'⟩ := ih (e'.symm.trans he)
      refine ⟨w.append w', ?_⟩
      have hw₁ : WalkHomotopic F ((mapWalk f e w).copy ((hf A).trans he)
          ((hf A').trans (e'.symm.trans he))) .nil := by
        have key : ∀ {u v z : C} (hu : f (r A) = u) (hv : f (r A') = v) (huv : u = v) (hz : v = z),
            WalkHomotopic F ((mapWalk f e w).copy hu hv) (Walk.nil.copy rfl huv) →
            WalkHomotopic F ((mapWalk f e w).copy (hu.trans (huv.trans hz)) (hv.trans hz)) .nil := by
          rintro u v z hu hv rfl rfl h
          simpa using h
        exact key (hf A) (hf A') e' (e'.symm.trans he) hw
      simpa using happ _ _ _ hw₁ hw'
  choose s hs using hcls
  refine isSimplyConnectedWith_of_section (isSimplyConnectedWith_relGraph hS
    (isAdapted_interior hconn A₀.1)) f e (fun a b h => hL.edgeWalk_append_symm hS h)
    (fun a c hc => hL.mapWalk_cell_homotopic hS hc) (fun x => r (s x))
    (fun x => (hf (s x)).trans (hs x)) fun x y h => ?_
  obtain ⟨A, B, hA, hB, V, p, hV, hag, hp, hph⟩ := hedge x y h
  subst hA hB
  obtain ⟨w₁, hw₁⟩ := hfib (s (cls A)) A (hs (cls A))
  obtain ⟨w₂, hw₂⟩ := hlocal A B V hV hag p hp
  obtain ⟨w₃, hw₃⟩ := hfib B (s (cls B)) (hs (cls B)).symm
  have hw₃' : WalkHomotopic F ((mapWalk f e w₃).copy (hf B) ((hf (s (cls B))).trans (hs (cls B))))
      .nil := by
    have key : ∀ {u v : C} (hu : f (r B) = v) (hv : f (r (s (cls B))) = u) (huv : u = v),
        WalkHomotopic F ((mapWalk f e w₃).copy (hu.trans huv.symm) hv) .nil →
        WalkHomotopic F ((mapWalk f e w₃).copy hu (hv.trans huv)) .nil := by
      rintro u v hu hv rfl h
      exact h
    exact key (hf B) (hf (s (cls B))) (hs (cls B)) hw₃
  refine ⟨w₁.append (w₂.append w₃), ?_⟩
  have h₁ := happ _ _ _ hw₁ (happ _ _ _ (hw₂.trans hph) hw₃')
  simpa using h₁

end IsLocalSystem

end AdditionalLemmas.Lego
