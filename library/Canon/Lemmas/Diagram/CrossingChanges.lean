/-
Changing several crossings of a combinatorial link diagram at once.
-/
import Canon.Lemmas.Diagram.SkeinTriples
import Canon.Lemmas.Diagram.ResolveInduced

/-!
# Changing several crossings of a link diagram

The diagrams obtained from a diagram `D` by changing the crossings of a subset of a set `S` of
crossings form a cube.  This file defines the vertices of the cube and shows that the edges of the
cube in the direction of a crossing `c` are completed to skein triples and to Kauffman quadruples
by the cubes of the smoothings of `D` at `c`.

## Main definitions and results

* `Diagram.PD.crossingChanges D S`: the diagram `D` with the crossings in `S` changed.
* `Diagram.PD.skipPreimage D c b S`: the crossings of the smoothing `D.resolve c b` that come from
  crossings in `S`.
* `Diagram.PD.isSkeinTriple_crossingChanges`, `Diagram.PD.isKauffmanQuadruple_crossingChanges`:
  the skein triple and the Kauffman quadruple along an edge of the cube.
-/

namespace Diagram

namespace PD

/-- Two codes with the same numbers of crossings and loops, the same arcs and the same over
strands are equal. -/
theorem ext' {D₁ D₂ : PD} (hn : D₁.numCrossings = D₂.numCrossings)
    (he : ∀ d : D₁.Dart, D₂.edge (Fin.cast hn d.1, d.2) =
      (Fin.cast hn (D₁.edge d).1, (D₁.edge d).2))
    (hov : ∀ d : D₁.Dart, D₂.isOver (Fin.cast hn d.1, d.2) = D₁.isOver d)
    (hl : D₁.loops = D₂.loops) : D₁ = D₂ := by
  obtain ⟨n, e, p, q, ov, r, l⟩ := D₁
  obtain ⟨n', e', p', q', ov', r', l'⟩ := D₂
  simp only at hn hl
  subst hn hl
  have he' : e' = e := funext fun d => by simpa using he d
  have hov' : ov' = ov := funext fun d => by simpa using hov d
  subst he' hov'
  rfl

/-- Two oriented codes with the same numbers of crossings and loops, the same arcs, the same over
strands and the same directions are equal. -/
theorem sigma_ext {X Y : Σ D : PD, D.Orientation} (hn : X.1.numCrossings = Y.1.numCrossings)
    (he : ∀ d : X.1.Dart, Y.1.edge (Fin.cast hn d.1, d.2) =
      (Fin.cast hn (X.1.edge d).1, (X.1.edge d).2))
    (hov : ∀ d : X.1.Dart, Y.1.isOver (Fin.cast hn d.1, d.2) = X.1.isOver d)
    (hl : X.1.loops = Y.1.loops)
    (hout : ∀ d : X.1.Dart, Y.2.out (Fin.cast hn d.1, d.2) = X.2.out d)
    (hld : ∀ (i : ℕ) (h : i < X.1.loops) (h' : i < Y.1.loops),
      X.2.loopDir ⟨i, h⟩ = Y.2.loopDir ⟨i, h'⟩) : X = Y := by
  obtain ⟨⟨n, e, p, q, ov, r, l⟩, ⟨out, a, b, ld⟩⟩ := X
  obtain ⟨⟨n', e', p', q', ov', r', l'⟩, ⟨out', a', b', ld'⟩⟩ := Y
  simp only at hn hl
  subst hn hl
  have he' : e' = e := funext fun d => by simpa using he d
  have hov' : ov' = ov := funext fun d => by simpa using hov d
  have hout' : out' = out := funext fun d => by simpa using hout d
  have hld' : ld = ld' := funext fun i => hld i.1 i.2 i.2
  subst he' hov' hout' hld'
  rfl

/-- The diagram with the crossings of the set `S` changed. -/
abbrev crossingChanges (D : PD) (S : Finset D.Crossing) : PD :=
  { D with
    isOver := fun d => if d.1 ∈ S then !D.isOver d else D.isOver d
    isOver_rot := fun c i => by
      by_cases h : c ∈ S
      · simp [h, D.isOver_rot c i]
      · simp [h, D.isOver_rot c i] }

/-- An orientation of a diagram is also an orientation of the diagram with some crossings
changed, since the arcs and their directions are the same. -/
def Orientation.crossingChanges {D : PD} (o : D.Orientation) (S : Finset D.Crossing) :
    (D.crossingChanges S).Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- The crossings of a smoothing at the crossing `c` that come from crossings in the set `S`:
the `x`-th crossing of the smoothing is the crossing `skip c x` of the diagram. -/
def skipPreimage {n : ℕ} (c : Fin n) (S : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun x => skip c x ∈ S

theorem mem_skipPreimage {n : ℕ} {c : Fin n} {S : Finset (Fin n)} {x : Fin (n - 1)} :
    x ∈ skipPreimage c S ↔ skip c x ∈ S := by
  simp [skipPreimage]

theorem image_skip_skipPreimage {n : ℕ} {c : Fin n} {S : Finset (Fin n)} (hc : c ∉ S) :
    (skipPreimage c S).image (skip c) = S := by
  ext j
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_skipPreimage.1 hx
  · intro hj
    have hjc : j ≠ c := fun h => hc (h ▸ hj)
    exact ⟨unskip c j hjc, mem_skipPreimage.2 (by rw [skip_unskip]; exact hj), skip_unskip c j hjc⟩

theorem skipPreimage_image_skip {n : ℕ} (c : Fin n) (S' : Finset (Fin (n - 1))) :
    skipPreimage c (S'.image (skip c)) = S' := by
  ext x
  rw [mem_skipPreimage, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, h⟩
    exact skip_injective c h ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem skipPreimage_mono {n : ℕ} (c : Fin n) {S T : Finset (Fin n)} (h : T ⊆ S) :
    skipPreimage c T ⊆ skipPreimage c S :=
  fun _ hx => mem_skipPreimage.2 (h (mem_skipPreimage.1 hx))

/-- The crossings of a smoothing at `c` that come from a set `S` of crossings other than `c` are
as many as the crossings in `S`. -/
theorem card_skipPreimage {n : ℕ} {c : Fin n} {S : Finset (Fin n)} (hc : c ∉ S) :
    (skipPreimage c S).card = S.card := by
  rw [← Finset.card_image_of_injective _ (skip_injective c), image_skip_skipPreimage hc]

/-- A product over a set of crossings other than `c`, as a product over the crossings of a
smoothing at `c`. -/
theorem prod_skipPreimage {n : ℕ} {M : Type*} [CommMonoid M] {c : Fin n} {S : Finset (Fin n)}
    (hc : c ∉ S) (f : Fin n → M) : ∏ x ∈ skipPreimage c S, f (skip c x) = ∏ j ∈ S, f j := by
  rw [← Finset.prod_image (f := f) fun x _ y _ h => skip_injective c h,
    image_skip_skipPreimage hc]

/-- A sum over the subsets of a set of crossings other than `c`, as a sum over the subsets of the
corresponding set of crossings of a smoothing at `c`. -/
theorem sum_powerset_skipPreimage {n : ℕ} {M : Type*} [AddCommMonoid M] {c : Fin n}
    {S : Finset (Fin n)} (hc : c ∉ S) (g : Finset (Fin (n - 1)) → M) :
    ∑ T ∈ S.powerset, g (skipPreimage c T) = ∑ T' ∈ (skipPreimage c S).powerset, g T' := by
  refine Finset.sum_bij' (fun T _ => skipPreimage c T) (fun T' _ => T'.image (skip c))
    (fun T hT => ?_) (fun T' hT' => ?_) (fun T hT => ?_) (fun T' _ => ?_) fun _ _ => rfl
  · exact Finset.mem_powerset.2 (skipPreimage_mono c (Finset.mem_powerset.1 hT))
  · rw [Finset.mem_powerset, ← image_skip_skipPreimage hc]
    exact Finset.image_subset_image (Finset.mem_powerset.1 hT')
  · exact image_skip_skipPreimage fun h => hc (Finset.mem_powerset.1 hT h)
  · exact skipPreimage_image_skip c T'

variable (D : PD) (o : D.Orientation)

theorem isOver_crossingChanges (S : Finset D.Crossing) (d : D.Dart) :
    (D.crossingChanges S).isOver d = if d.1 ∈ S then !D.isOver d else D.isOver d := rfl

theorem oddOver_crossingChanges (S : Finset D.Crossing) (c : D.Crossing) :
    (D.crossingChanges S).oddOver c = if c ∈ S then !D.oddOver c else D.oddOver c := rfl

/-- Changing the crossings of `S` and one more crossing `c`. -/
theorem crossingChanges_insert (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S) :
    (⟨D.crossingChanges (insert c S), o.crossingChanges (insert c S)⟩ :
      Σ D : PD, D.Orientation) =
      ⟨(D.crossingChanges S).crossingChange c, (o.crossingChanges S).crossingChange c⟩ := by
  refine sigma_ext rfl (fun _ => rfl) (fun (d : D.Dart) => ?_) rfl (fun _ => rfl)
    fun _ _ _ => rfl
  show (if d.1 = c then !(if d.1 ∈ S then !D.isOver d else D.isOver d)
    else (if d.1 ∈ S then !D.isOver d else D.isOver d)) =
    if d.1 ∈ insert c S then !D.isOver d else D.isOver d
  by_cases h1 : d.1 = c
  · simp [h1, hc]
  · simp [h1, Finset.mem_insert]

/-- Changing a crossing outside `S` before the crossings of `S`. -/
theorem crossingChange_crossingChanges (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S) :
    (⟨(D.crossingChange c).crossingChanges S, (o.crossingChange c).crossingChanges S⟩ :
      Σ D : PD, D.Orientation) =
      ⟨D.crossingChanges (insert c S), o.crossingChanges (insert c S)⟩ := by
  refine sigma_ext rfl (fun _ => rfl) (fun (d : D.Dart) => ?_) rfl (fun _ => rfl)
    fun _ _ _ => rfl
  show (if d.1 ∈ insert c S then !D.isOver d else D.isOver d) =
    if d.1 ∈ S then !(if d.1 = c then !D.isOver d else D.isOver d)
    else (if d.1 = c then !D.isOver d else D.isOver d)
  by_cases h1 : d.1 = c
  · simp [h1, hc]
  · simp [h1, Finset.mem_insert]

/-! ### Signs and planarity -/

/-- Changing the crossings of `S` reverses the signs of the crossings in `S` and keeps the
others. -/
theorem sign_crossingChanges (S : Finset D.Crossing) (c : D.Crossing) :
    (D.crossingChanges S).sign (o.crossingChanges S) c =
      if c ∈ S then -D.sign o c else D.sign o c := by
  have key : ∀ p q : Bool, (if (p != !q) = true then (1 : ℤ) else -1)
      = -(if (p != q) = true then (1 : ℤ) else -1) := by decide
  unfold sign
  rw [oddOver_crossingChanges]
  by_cases h : c ∈ S
  · rw [if_pos h, if_pos h]
    exact key _ _
  · rw [if_neg h, if_neg h]
    rfl

/-- The smoothing that respects the orientation at a crossing outside `S` is not affected by the
change of the crossings of `S`. -/
theorem orientedState_crossingChanges (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S) :
    (D.crossingChanges S).orientedState (o.crossingChanges S) c = D.orientedState o c := by
  refine ((D.crossingChanges S).orientedState_apply (o.crossingChanges S) c).trans ?_
  rw [D.orientedState_apply o c, oddOver_crossingChanges, if_neg hc]
  rfl

/-- Changing the crossings of `S` lowers the writhe by twice the sum of their signs. -/
theorem writhe_crossingChanges (S : Finset D.Crossing) :
    (D.crossingChanges S).writhe (o.crossingChanges S) = D.writhe o - 2 * ∑ c ∈ S, D.sign o c := by
  have h1 : (D.crossingChanges S).writhe (o.crossingChanges S) =
      ∑ c : D.Crossing, (D.sign o c - 2 * if c ∈ S then D.sign o c else 0) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sign_crossingChanges]
    split_ifs <;> ring
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  rfl

/-- Changing crossings does not affect planarity. -/
theorem crossingChanges_isPlanar_iff (S : Finset D.Crossing) :
    (D.crossingChanges S).IsPlanar ↔ D.IsPlanar := by
  have hb : ∀ (c : D.Crossing) (k : ℕ), (D.crossingChanges S).ball c k = D.ball c k := by
    intro c k
    induction k with
    | zero => rfl
    | succ k ih =>
      show (D.crossingChanges S).ball c k ∪ ((D.crossingChanges S).ball c k).biUnion _ = _
      rw [ih]
      rfl
  have h : (D.crossingChanges S).numPieces = D.numPieces :=
    congrArg (fun f : D.Crossing → Finset D.Crossing => (Finset.univ.image f).card)
      (funext fun c => hb c D.numCrossings)
  unfold IsPlanar
  rw [h]
  rfl

/-! ### Smoothing a crossing that is not changed -/

/-- The smoothing of a state at a crossing that is not changed. -/
theorem smooth_crossingChanges (S : Finset D.Crossing) (s : D.State) (d : D.Dart)
    (hd : d.1 ∉ S) : (D.crossingChanges S).smooth s d = D.smooth s d := by
  show (if (D.crossingChanges S).isOver d = s d.1 then (d.1, d.2 + 1) else (d.1, d.2 - 1)) =
    D.smooth s d
  rw [isOver_crossingChanges, if_neg hd]
  rfl

/-- The arcs of the smoothing at a crossing that is not changed. -/
theorem resolveEdge_crossingChanges (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S)
    (b : Bool) : (D.crossingChanges S).resolveEdge c b = D.resolveEdge c b := by
  have hs : ∀ i : ZMod 4,
      (D.crossingChanges S).smooth (fun _ => b) (c, i) = D.smooth (fun _ => b) (c, i) :=
    fun i => D.smooth_crossingChanges S _ (c, i) hc
  rw [resolveEdge_eq_detach, resolveEdge_eq_detach, hs 0, hs 2]

/-- The circles closed up by the smoothing at a crossing that is not changed. -/
theorem resolveLoops_crossingChanges (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S)
    (b : Bool) : (D.crossingChanges S).resolveLoops c b = D.resolveLoops c b := by
  have hs : ∀ i : ZMod 4,
      (D.crossingChanges S).smooth (fun _ => b) (c, i) = D.smooth (fun _ => b) (c, i) :=
    fun i => D.smooth_crossingChanges S _ (c, i) hc
  show (if D.edge (c, 0) = (D.crossingChanges S).smooth (fun _ => b) (c, 0) then 1 else 0) +
    (if D.edge (c, 2) = (D.crossingChanges S).smooth (fun _ => b) (c, 2) then 1 else 0) +
    (if (D.edge (c, 0)).1 = c ∧
      (D.edge ((D.crossingChanges S).smooth (fun _ => b) (c, 0))).1 = c ∧
      D.edge (c, 0) ≠ (D.crossingChanges S).smooth (fun _ => b) (c, 0) then 1 else 0) = _
  rw [hs 0, hs 2]
  rfl

/-- The arcs of the smoothing of a diagram at a crossing that is not changed. -/
theorem edge_resolve_crossingChanges (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S)
    (b : Bool) (x : Fin (D.numCrossings - 1) × ZMod 4) :
    ((D.crossingChanges S).resolve c b).edge x = (D.resolve c b).edge x := by
  show ((unskip c ((D.crossingChanges S).resolveEdge c b (skip c x.1, x.2)).1 _,
    ((D.crossingChanges S).resolveEdge c b (skip c x.1, x.2)).2) :
      Fin (D.numCrossings - 1) × ZMod 4) =
    (unskip c (D.resolveEdge c b (skip c x.1, x.2)).1 _,
      (D.resolveEdge c b (skip c x.1, x.2)).2)
  have h1 := congrFun (D.resolveEdge_crossingChanges S hc b) (skip c x.1, x.2)
  refine Prod.ext ?_ ?_
  · apply skip_injective c
    rw [skip_unskip, skip_unskip, h1]
  · show ((D.crossingChanges S).resolveEdge c b (skip c x.1, x.2)).2 =
      (D.resolveEdge c b (skip c x.1, x.2)).2
    rw [h1]

/-- The darts on the circles closed up by the smoothing at a crossing that is not changed. -/
theorem resolveLoopDart_crossingChanges (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S)
    (b : Bool) (j : ℕ) :
    (D.crossingChanges S).resolveLoopDart c b j = D.resolveLoopDart c b j := by
  show (if j = 0 ∧ D.edge (c, 0) = (D.crossingChanges S).smooth (fun _ => b) (c, 0) then
    ((c, 0) : D.Dart) else (c, 2)) = D.resolveLoopDart c b j
  rw [D.smooth_crossingChanges S _ (c, 0) hc]
  rfl

/-- Smoothing a crossing `c` commutes with changing crossings other than `c`: an orientation of
the smoothing of `D` induced from `D` gives an induced orientation of the smoothing of the diagram
with the crossings of `S` changed, and the two oriented codes are equal. -/
theorem exists_isInduced_resolve_crossingChanges (S : Finset D.Crossing) {c : D.Crossing}
    (hc : c ∉ S) (b : Bool) (o' : (D.resolve c b).Orientation) (h : o.IsInduced c b o') :
    ∃ o'' : ((D.crossingChanges S).resolve c b).Orientation,
      (o.crossingChanges S).IsInduced c b o'' ∧
      (⟨(D.crossingChanges S).resolve c b, o''⟩ : Σ D : PD, D.Orientation) =
        ⟨(D.resolve c b).crossingChanges (skipPreimage c S),
          o'.crossingChanges (skipPreimage c S)⟩ := by
  have hedge := D.edge_resolve_crossingChanges S hc b
  have hloops : ((D.crossingChanges S).resolve c b).loops = (D.resolve c b).loops :=
    congrArg (D.loops + ·) (D.resolveLoops_crossingChanges S hc b)
  refine ⟨⟨o'.out, fun x => ?_, o'.out_opp, fun i => o'.loopDir (Fin.cast hloops i)⟩,
    ⟨h.1, fun i hi hi' => h.2.1 i hi (hloops ▸ hi'), fun j hj => (h.2.2 j (hloops ▸ hj)).trans
      (congrArg o.out (D.resolveLoopDart_crossingChanges S hc b j).symm)⟩, ?_⟩
  · rw [hedge x]
    exact o'.out_edge x
  · refine sigma_ext rfl (fun (x : Fin (D.numCrossings - 1) × ZMod 4) => ?_)
      (fun (x : Fin (D.numCrossings - 1) × ZMod 4) => ?_) hloops (fun _ => rfl) fun _ _ _ => rfl
    · exact (hedge x).symm
    · show (if x.1 ∈ skipPreimage c S then !D.isOver (skip c x.1, x.2)
        else D.isOver (skip c x.1, x.2)) =
        if skip c x.1 ∈ S then !D.isOver (skip c x.1, x.2) else D.isOver (skip c x.1, x.2)
      simp only [mem_skipPreimage]

/-- Smoothing a crossing `c` commutes with changing crossings other than `c`. -/
theorem resolve_crossingChanges (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S) (b : Bool) :
    (D.crossingChanges S).resolve c b = (D.resolve c b).crossingChanges (skipPreimage c S) := by
  refine ext' rfl (fun (x : Fin (D.numCrossings - 1) × ZMod 4) => ?_)
    (fun (x : Fin (D.numCrossings - 1) × ZMod 4) => ?_)
    (congrArg (D.loops + ·) (D.resolveLoops_crossingChanges S hc b))
  · exact (D.edge_resolve_crossingChanges S hc b x).symm
  · show (if x.1 ∈ skipPreimage c S then !D.isOver (skip c x.1, x.2)
      else D.isOver (skip c x.1, x.2)) =
      if skip c x.1 ∈ S then !D.isOver (skip c x.1, x.2) else D.isOver (skip c x.1, x.2)
    simp only [mem_skipPreimage]

/-- Changing the crossings of `S` and one more crossing `c`, for codes without orientation. -/
theorem crossingChanges_insert_eq (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S) :
    D.crossingChanges (insert c S) = (D.crossingChanges S).crossingChange c := by
  refine ext' rfl (fun _ => rfl) (fun (d : D.Dart) => ?_) rfl
  show (if d.1 = c then !(if d.1 ∈ S then !D.isOver d else D.isOver d)
    else (if d.1 ∈ S then !D.isOver d else D.isOver d)) =
    if d.1 ∈ insert c S then !D.isOver d else D.isOver d
  by_cases h1 : d.1 = c
  · simp [h1, hc]
  · simp [h1, Finset.mem_insert]

/-- Changing a crossing outside `S` before the crossings of `S`, for codes without
orientation. -/
theorem crossingChange_crossingChanges_eq (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S) :
    (D.crossingChange c).crossingChanges S = D.crossingChanges (insert c S) := by
  refine ext' rfl (fun _ => rfl) (fun (d : D.Dart) => ?_) rfl
  show (if d.1 ∈ insert c S then !D.isOver d else D.isOver d) =
    if d.1 ∈ S then !(if d.1 = c then !D.isOver d else D.isOver d)
    else (if d.1 = c then !D.isOver d else D.isOver d)
  by_cases h1 : d.1 = c
  · simp [h1, hc]
  · simp [h1, Finset.mem_insert]

/-- Changing a crossing `c` outside `S` and then the crossings of `S` and `c` again changes the
crossings of `S` only. -/
theorem crossingChange_crossingChanges_insert (S : Finset D.Crossing) {c : D.Crossing}
    (hc : c ∉ S) :
    (⟨(D.crossingChange c).crossingChanges (insert c S),
      (o.crossingChange c).crossingChanges (insert c S)⟩ : Σ D : PD, D.Orientation) =
      ⟨D.crossingChanges S, o.crossingChanges S⟩ := by
  refine sigma_ext rfl (fun _ => rfl) (fun (d : D.Dart) => ?_) rfl (fun _ => rfl)
    fun _ _ _ => rfl
  show (if d.1 ∈ S then !D.isOver d else D.isOver d) =
    if d.1 ∈ insert c S then !(if d.1 = c then !D.isOver d else D.isOver d)
    else (if d.1 = c then !D.isOver d else D.isOver d)
  by_cases h1 : d.1 = c
  · simp [h1, hc]
  · simp [h1, Finset.mem_insert]

/-! ### The edges of the cube of crossing changes -/

theorem isSkeinTriple_congr {P P' M M' Z : Σ D : PD, D.Orientation} (h : IsSkeinTriple P M Z)
    (hP : P = P') (hM : M = M') : IsSkeinTriple P' M' Z :=
  hP ▸ hM ▸ h

/-- **Skein triples along the cube, positive crossing.** Let `c` be a positive crossing of the
oriented diagram `D` and `S` a set of other crossings.  The diagram with the crossings of `S`
changed, the diagram with the crossings of `S` and `c` changed, and the smoothing of `D` at `c`
that respects the orientation, with the crossings coming from `S` changed, form a skein
triple. -/
theorem isSkeinTriple_crossingChanges (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S)
    (hs : D.sign o c = 1) (o' : (D.resolve c (D.orientedState o c)).Orientation)
    (h : o.IsInduced c (D.orientedState o c) o') :
    IsSkeinTriple ⟨D.crossingChanges S, o.crossingChanges S⟩
      ⟨D.crossingChanges (insert c S), o.crossingChanges (insert c S)⟩
      ⟨(D.resolve c (D.orientedState o c)).crossingChanges (skipPreimage c S),
        o'.crossingChanges (skipPreimage c S)⟩ := by
  obtain ⟨o'', h1, h2⟩ := D.exists_isInduced_resolve_crossingChanges o S hc _ o' h
  rw [← h2, D.crossingChanges_insert o S hc]
  exact isSkeinTriple_of_pos (D.crossingChanges S) (o.crossingChanges S) c _
    (by rw [sign_crossingChanges, if_neg hc]; exact hs) (D.orientedState_crossingChanges o S hc)
    o'' h1

/-- **Skein triples along the cube, negative crossing.** Let `c` be a negative crossing of the
oriented diagram `D` and `S` a set of other crossings.  The diagram with the crossings of `S` and
`c` changed, the diagram with the crossings of `S` changed, and the smoothing at `c` that respects
the orientation, with the crossings coming from `S` changed, form a skein triple. -/
theorem isSkeinTriple_crossingChanges_neg (S : Finset D.Crossing) {c : D.Crossing} (hc : c ∉ S)
    (hs : D.sign o c = -1)
    (o' : ((D.crossingChange c).resolve c
      ((D.crossingChange c).orientedState (o.crossingChange c) c)).Orientation)
    (h : (o.crossingChange c).IsInduced c
      ((D.crossingChange c).orientedState (o.crossingChange c) c) o') :
    IsSkeinTriple ⟨D.crossingChanges (insert c S), o.crossingChanges (insert c S)⟩
      ⟨D.crossingChanges S, o.crossingChanges S⟩
      ⟨((D.crossingChange c).resolve c
          ((D.crossingChange c).orientedState (o.crossingChange c) c)).crossingChanges
          (skipPreimage c S),
        o'.crossingChanges (skipPreimage c S)⟩ := by
  have h1 := (D.crossingChange c).isSkeinTriple_crossingChanges (o.crossingChange c) S hc
    (by rw [sign_crossingChange_self, hs]; rfl) o' h
  exact isSkeinTriple_congr h1 (D.crossingChange_crossingChanges o S hc)
    (D.crossingChange_crossingChanges_insert o S hc)

/-- **Kauffman quadruples along the cube.** Let `c` be a crossing of the diagram `D` and `S` a
set of other crossings.  The diagram with the crossings of `S` changed, the diagram with the
crossings of `S` and `c` changed, and the two smoothings of `D` at `c` with the crossings coming
from `S` changed form a Kauffman quadruple. -/
theorem isKauffmanQuadruple_crossingChanges (S : Finset D.Crossing) {c : D.Crossing}
    (hc : c ∉ S) :
    IsKauffmanQuadruple (D.crossingChanges S) (D.crossingChanges (insert c S))
      ((D.resolve c false).crossingChanges (skipPreimage c S))
      ((D.resolve c true).crossingChanges (skipPreimage c S)) :=
  ⟨c, D.crossingChanges_insert_eq S hc, (D.resolve_crossingChanges S hc false).symm,
    (D.resolve_crossingChanges S hc true).symm⟩

end PD

end Diagram
