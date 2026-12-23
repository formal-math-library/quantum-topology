/-
The local Reidemeister moves for drawn tangle diagrams.
-/
import Canon.Lemmas.BarNatan.DiskCob3.StateCube
import Canon.Lemmas.BarNatan.ModelMove
import Canon.Lemmas.BarNatan.Proofs.CircleState
import Canon.Lemmas.BarNatan.ReidemeisterOne
import Canon.Lemmas.BarNatan.ReidemeisterThreeDefs
import Canon.Lemmas.BarNatan.ReidemeisterTwo
import Canon.Lemmas.BarNatan.TriangleNumNegative

/-!
# The local Reidemeister moves for drawn tangle diagrams

The complexes of the two sides of a Reidemeister move in a small disc, over the category of embedded
cobordisms modulo the local relations, are homotopy equivalent.

In each of the moves some smoothing has a circle that runs through all crossings, and the smoothings
next to it are this smoothing without the circle.  The rest is algebra in the cube of smoothings,
see `BarNatan.CubeCircle`.  The smoothings and the saddles are compared by following their curves.

## Main results

* `BarNatan.nonempty_homotopyEquiv_complex_kink`, `BarNatan.nonempty_homotopyEquiv_complex_bigon`,
  `BarNatan.nonempty_homotopyEquiv_complex_triangle`: the three moves.
* `BarNatan.TangleDiagram.ModelMove.nonempty_homotopyEquiv_complex`: all moves, for oriented tangle
  diagrams.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- Renaming and exchanging the coordinates of a cube preserves the edges, up to their
directions. -/
theorem isCubeEdge_beq_or {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (o : ι → Bool) (f : ι ≃ κ) {s s' : κ → Bool} (h : IsCubeEdge s s') :
    IsCubeEdge (fun c => o c == s (f c)) (fun c => o c == s' (f c)) ∨
      IsCubeEdge (fun c => o c == s' (f c)) fun c => o c == s (f c) := by
  obtain ⟨i, rfl⟩ := isCubeEdge_or_iff.1 (Or.inl h)
  refine isCubeEdge_or_iff.2 ⟨f.symm i, funext fun c => ?_⟩
  by_cases hc : c = f.symm i
  · subst hc
    simp only [Function.update_self, Equiv.apply_symm_apply]
    cases o (f.symm i) <;> cases s i <;> rfl
  · rw [Function.update_of_ne hc, Function.update_of_ne fun h => hc (f.eq_symm_apply.2 h)]

namespace TangleDiagram.Drawing

open ArcPicture DiskCob3

variable {k : ℕ} {T : TangleDiagram k} (P : T.Drawing)

/-- A smoothing of a tangle diagram with one circle, in a cube whose coordinates are the crossings,
renamed by `f`. -/
theorem exists_cubeCircle [Nonempty T.Crossing] (hl : T.arcs.loops = 0) {κ : Type} [Fintype κ]
    [DecidableEq κ] (f : T.Crossing ≃ κ) {g : (κ → Bool) → T.State}
    (hg : ∀ s c, g s c = (T.oddOver c == s (f c))) {v : κ → Bool} {m : ℕ}
    (hv : T.arcs.IsCircleState m (g v)) :
    ∃ (S : DiskCob3 (circlePoints k)) (C : CubeCircle (fun s s' => (DiskCob3l.proj _).map
      (stateCob P.isCollared (g s) (g s'))) v ((DiskCob3l.proj _).obj S)),
        ∀ s hs, IsTrace (S := state P.isCollared (g s)) (C.iso s hs).hom := by
  obtain ⟨S, C, hC⟩ := ArcPicture.exists_cubeCircle P.isCollared P.isRecord hl hv
  obtain rfl : g = fun s c => T.oddOver c == s (f c) := funext fun s => funext fun c => hg s c
  exact ⟨S, C.comp _ fun s s' h => isCubeEdge_beq_or T.oddOver f h, fun s hs => hC _ _⟩

end TangleDiagram.Drawing

open TangleDiagram ArcPicture DiskCob3

/-- **The first Reidemeister move** for drawn tangle diagrams. -/
theorem nonempty_homotopyEquiv_complex_kink {b : Bool} (P : (kink b).Drawing) (P' : strand.Drawing)
    (lo : LinearOrder (kink b).Crossing) (so : LinearOrder (kink b).State)
    (lo' : LinearOrder strand.Crossing) (so' : LinearOrder strand.State) (n : ℤ) :
    Nonempty (HomotopyEquiv (P.complex lo so (n + b.toNat)).obj (P'.complex lo' so' n).obj) := by
  have hg (s : Fin 1 → Bool) (c : Fin 1) : (b == s 0) = (b == s c) := by
    rw [Subsingleton.elim c 0]
  obtain ⟨hM, hP⟩ := P.exists_complex_iso_state (κ := Fin 1) (Equiv.refl _) hg
  obtain ⟨hM', hP'⟩ := P'.exists_complex_iso_state (κ := Fin 0) (Equiv.refl _) fun _ _ => rfl
  have : Nonempty (kink b).Crossing := ⟨(0 : Fin 1)⟩
  obtain ⟨S, C, -⟩ := P.exists_cubeCircle rfl (κ := Fin 1) (Equiv.refl _) hg (v := ![b]) (m := 2)
    (by cases b <;> decide +kernel)
  obtain ⟨i, -⟩ := exists_isTrace P'.isCollared P.isCollared P'.isRecord P.isRecord rfl rfl (m := 2)
    (t := fun c => strand.oddOver c == c.elim0) (t' := fun _ => b == !b)
    (by cases b <;> decide +kernel)
  have h : IsCubeEdge ![b] ![!b] ∨ IsCubeEdge ![!b] ![b] := by cases b <;> decide
  obtain ⟨α⟩ := CubeCircle.nonempty_homotopyEquiv_one hM' (v₀ := Fin.elim0) lo' so' n hM C
    (i ≪≫ C.iso ![!b] h) lo so
  obtain ⟨β⟩ := hP lo so lo so (n + b.toNat)
  obtain ⟨β'⟩ := hP' lo' so' lo' so' n
  exact ⟨((HomotopyEquiv.ofIso β).trans α.symm).trans (HomotopyEquiv.ofIso β').symm⟩

/-- **The second Reidemeister move** for drawn tangle diagrams. -/
theorem nonempty_homotopyEquiv_complex_bigon (P : bigon.Drawing) (P' : parallel.Drawing)
    (lo : LinearOrder bigon.Crossing) (so : LinearOrder bigon.State)
    (lo' : LinearOrder parallel.Crossing) (so' : LinearOrder parallel.State) (n : ℤ) :
    Nonempty (HomotopyEquiv (P.complex lo so (n + 1)).obj (P'.complex lo' so' n).obj) := by
  obtain ⟨hM, hP⟩ := P.exists_complex_iso_state (κ := Fin 2) (Equiv.refl _) fun _ _ => rfl
  obtain ⟨hM', hP'⟩ := P'.exists_complex_iso_state (κ := Fin 0) (Equiv.refl _) fun _ _ => rfl
  have : Nonempty bigon.Crossing := ⟨(0 : Fin 2)⟩
  obtain ⟨S, C, -⟩ := P.exists_cubeCircle rfl (κ := Fin 2) (Equiv.refl _) (fun _ _ => rfl)
    (v := ![true, false]) (m := 3) (by decide +kernel)
  obtain ⟨i, -⟩ := exists_isTrace P'.isCollared P.isCollared P'.isRecord P.isRecord rfl rfl (m := 2)
    (t := fun c => parallel.oddOver c == c.elim0)
    (t' := fun c => bigon.oddOver c == (![false, true] : Fin 2 → Bool) c) (by decide +kernel)
  obtain ⟨α⟩ := C.nonempty_homotopyEquiv_two hM hM' (v₀ := Fin.elim0) i lo' so' n lo so
  obtain ⟨β⟩ := hP lo so lo so (n + 1)
  obtain ⟨β'⟩ := hP' lo' so' lo' so' n
  exact ⟨((HomotopyEquiv.ofIso β).trans α.symm).trans (HomotopyEquiv.ofIso β').symm⟩

/-- The number of crossings at which a smoothing of a triangle differs from the smoothing with a
circle. -/
def triDist (t : Fin 3 → Bool) : ℕ := cubeHeight fun c => t c != decide (c = 1)

/-- The smoothing `t` of the first triangle matches the smoothing `t'` of the second one.  The three
smoothings next to the one with a circle are the smoothing opposite to it in the other triangle, and
the remaining three are the same in both triangles. -/
def TriMatch (t t' : Fin 3 → Bool) : Prop :=
  triDist t = 2 ∧ t' = t ∨ triDist t = 1 ∧ triDist t' = 3 ∨ triDist t = 3 ∧ triDist t' = 1

instance (t t' : Fin 3 → Bool) : Decidable (TriMatch t t') := inferInstanceAs (Decidable (_ ∨ _))

/-- Matching smoothings of the two triangles have the same arcs. -/
theorem sameEnds_triArcs : ∀ t t', TriMatch t t' → triArcs.SameEnds triArcs' 4 t t' := by
  decide +kernel

/-- The saddles between matching smoothings of the two triangles agree. -/
theorem sameSaddle_triArcs : ∀ t t', TriMatch t t' → ∀ s, (IsCubeEdge t s ∨ IsCubeEdge s t) →
    ∀ s', TriMatch s s' → (IsCubeEdge t' s' ∨ IsCubeEdge s' t') →
    triArcs.SameSaddle triArcs' 2 t s t' s' := by
  decide +kernel

/-- The smoothing of a triangle at the vertex `s` of a cube whose coordinates are the crossings,
renumbered by `f`.  The numbers `r` and `b` tell which strands are over. -/
def triVertex (r : Fin 3) (b : Bool) (f : Fin 3 ≃ Fin 3) (s : Fin 3 → Bool) (c : Fin 3) : Bool :=
  (cubeSnoc ![true, false] b (c + r) == decide (c = 1)) == s (f c)

/-- The order of the crossings in which the circle is at the vertex `![true, false, b]`. -/
abbrev triTurn (r : Fin 3) : Fin 3 ≃ Fin 3 := Equiv.addRight r

/-- The order of the crossings in which the circle is at the vertex `![false, true, b]`. -/
abbrev triTurn' (r : Fin 3) : Fin 3 ≃ Fin 3 := (Equiv.addRight r).trans (Equiv.swap 0 1)

/-- The strands that are over in the triangles are described by a number `r` and a bit `b`. -/
theorem exists_triTurn : ∀ h : Equiv.Perm (Fin 3), ∃ (r : Fin 3) (b : Bool), ∀ c : Fin 3,
    (![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] : Fin 3 → Bool) c =
      (cubeSnoc ![true, false] b (c + r) == decide (c = 1)) := by decide

/-- In both triangles one smoothing has a circle that runs through the three crossings. -/
theorem isCircleState_triArcs : triArcs.IsCircleState 4 (fun c => decide (c = 1)) ∧
    triArcs'.IsCircleState 4 fun c => decide (c = 1) := by
  decide +kernel

/-- The vertices of the cubes at which the circle is. -/
theorem triVertex_circle : ∀ (r : Fin 3) (b : Bool),
    triVertex r b (triTurn r) (cubeSnoc ![true, false] b) = (fun c => decide (c = 1)) ∧
    triVertex r b (triTurn' r) (cubeSnoc ![false, true] b) = fun c => decide (c = 1) := by
  decide

/-- The vertices of the two cubes at which matching smoothings are. -/
theorem triMatch_triVertex : ∀ (r : Fin 3) (b : Bool),
    (∀ t, TriMatch (triVertex r b (triTurn r) (cubeSnoc t (!b)))
      (triVertex r b (triTurn' r) (cubeSnoc t (!b)))) ∧
    TriMatch (triVertex r b (triTurn r) (cubeSnoc ![false, true] b))
      (triVertex r b (triTurn' r) (cubeSnoc ![true, false] b)) ∧
    TriMatch (triVertex r b (triTurn r) (cubeSnoc ![!b, !b] b))
      (triVertex r b (triTurn' r) (cubeSnoc ![true, false] (!b))) ∧
    TriMatch (triVertex r b (triTurn r) (cubeSnoc ![false, true] (!b)))
      (triVertex r b (triTurn' r) (cubeSnoc ![!b, !b] b)) := by
  decide

/-- **The third Reidemeister move** for drawn tangle diagrams. -/
theorem nonempty_homotopyEquiv_complex_triangle (h : Equiv.Perm (Fin 3)) (P : (triangle h).Drawing)
    (P' : (triangle' h).Drawing) (lo : LinearOrder (triangle h).Crossing)
    (so : LinearOrder (triangle h).State) (lo' : LinearOrder (triangle' h).Crossing)
    (so' : LinearOrder (triangle' h).State) (n : ℤ) :
    Nonempty (HomotopyEquiv (P.complex lo so n).obj (P'.complex lo' so' n).obj) := by
  obtain ⟨r, b, ho⟩ := exists_triTurn h
  have ho₁ (s : Fin 3 → Bool) (c : Fin 3) :
      triVertex r b (triTurn r) s c = ((triangle h).oddOver c == s (triTurn r c)) :=
    congrArg (· == s (triTurn r c)) (ho c).symm
  have ho₂ (s : Fin 3 → Bool) (c : Fin 3) :
      triVertex r b (triTurn' r) s c = ((triangle' h).oddOver c == s (triTurn' r c)) :=
    congrArg (· == s (triTurn' r c)) (ho c).symm
  obtain ⟨hM, hP⟩ := P.exists_complex_iso_state (κ := Fin 3) (triTurn r) ho₁
  obtain ⟨hM', hP'⟩ := P'.exists_complex_iso_state (κ := Fin 3) (triTurn' r) ho₂
  have : Nonempty (triangle h).Crossing := ⟨(0 : Fin 3)⟩
  have : Nonempty (triangle' h).Crossing := ⟨(0 : Fin 3)⟩
  obtain ⟨S, C, hC⟩ := P.exists_cubeCircle rfl (κ := Fin 3) (triTurn r) ho₁
    (v := cubeSnoc ![true, false] b) ((triVertex_circle r b).1 ▸ isCircleState_triArcs.1)
  obtain ⟨S', C', hC'⟩ := P'.exists_cubeCircle rfl (κ := Fin 3) (triTurn' r) ho₂
    (v := cubeSnoc ![false, true] b) ((triVertex_circle r b).2 ▸ isCircleState_triArcs.2)
  obtain ⟨h1, h2, h3, h4⟩ := triMatch_triVertex r b
  have hE {t t' : Fin 3 → Bool} (ht : TriMatch t t') := exists_isTrace P.isCollared P'.isCollared
    P.isRecord P'.isRecord rfl rfl (sameEnds_triArcs t t' ht)
  have key {t t' s s' : Fin 3 → Bool} (ht : TriMatch t t') (hs : TriMatch s s')
      (h : IsCubeEdge t s ∨ IsCubeEdge s t) (h' : IsCubeEdge t' s' ∨ IsCubeEdge s' t') {f f'} :=
    stateCob_comp P.isCollared P'.isCollared P.isRecord P'.isRecord rfl rfl
      (sameEnds_triArcs t t' ht).1 (sameEnds_triArcs s s' hs).1
      (sameSaddle_triArcs t t' ht s h s' hs h') (f := f) (f' := f')
  obtain ⟨i, hi⟩ := hE h2
  choose β hβ using fun t => hE (h1 t)
  obtain ⟨α⟩ : Nonempty (HomotopyEquiv (cubeComplex _ hM lo so n)
      (cubeComplex _ hM' lo' so' n)) := by
    have he {x y : Fin 3 → Bool} (f : Fin 3 ≃ Fin 3) (h : IsCubeEdge x y) :
        IsCubeEdge (triVertex r b f x) (triVertex r b f y) ∨
          IsCubeEdge (triVertex r b f y) (triVertex r b f x) := isCubeEdge_beq_or _ f h
    cases b
    · exact CubeCircle.nonempty_homotopyEquiv_three hM hM' lo lo' so so' n C C' i β
        (fun t t' h => key (h1 t) (h1 t') (he _ ((isCubeEdge_cubeSnoc true).2 h))
          (he _ ((isCubeEdge_cubeSnoc true).2 h)) (hβ t) (hβ t'))
        (key h2 h3 (he _ (by decide)) (he _ (by decide)) hi
          ((hC _ _).comp ((hC _ _).inv.comp (hβ _))))
        (key h2 h4 (he _ (by decide)) (he _ (by decide)) hi
          ((hβ _).comp ((hC' _ _).comp (hC' _ _).inv)))
    · exact CubeCircle.nonempty_homotopyEquiv_three' hM hM' lo lo' so so' n C C' i β
        (fun t t' h => key (h1 t) (h1 t') (he _ ((isCubeEdge_cubeSnoc false).2 h))
          (he _ ((isCubeEdge_cubeSnoc false).2 h)) (hβ t) (hβ t'))
        (key h3 h2 (he _ (by decide)) (he _ (by decide))
          ((hC _ _).comp ((hC _ _).inv.comp (hβ _))) hi)
        (key h4 h2 (he _ (by decide)) (he _ (by decide))
          ((hβ _).comp ((hC' _ _).comp (hC' _ _).inv)) hi)
  obtain ⟨φ⟩ := hP lo so lo so n
  obtain ⟨φ'⟩ := hP' lo' so' lo' so' n
  exact ⟨((HomotopyEquiv.ofIso φ).trans α).trans (HomotopyEquiv.ofIso φ').symm⟩

/-- **The complexes of the two sides of a local Reidemeister move** are homotopy equivalent. -/
theorem TangleDiagram.ModelMove.nonempty_homotopyEquiv_complex {s : List Bool} :
    ∀ {L L' : OrientedTangleDiagram s}, ModelMove L.toTangleDiagram L'.toTangleDiagram →
      ∀ (P : L.Drawing) (P' : L'.Drawing) (lo : LinearOrder L.Crossing) (so : LinearOrder L.State)
        (lo' : LinearOrder L'.Crossing) (so' : LinearOrder L'.State),
        Nonempty (HomotopyEquiv (P.complex lo so L.numNegative).obj
          (P'.complex lo' so' L'.numNegative).obj) := by
  suffices key : ∀ {k : ℕ} {A B : TangleDiagram k}, ModelMove A B → ∀ {s : List Bool},
      s.length = k → ∀ {L L' : OrientedTangleDiagram s}, HEq L.toTangleDiagram A →
        HEq L'.toTangleDiagram B → ∀ (P : L.Drawing) (P' : L'.Drawing) (lo : LinearOrder L.Crossing)
          (so : LinearOrder L.State) (lo' : LinearOrder L'.Crossing) (so' : LinearOrder L'.State),
          Nonempty (HomotopyEquiv (P.complex lo so L.numNegative).obj
            (P'.complex lo' so' L'.numNegative).obj) from
    fun {_ _} h => key h rfl HEq.rfl HEq.rfl
  intro k A B hAB s hk L L' hL hL'
  cases hAB with
  | r1 b =>
    obtain ⟨a, c, rfl⟩ := List.length_eq_two.1 hk
    rw [L.numNegative_of_kink b (eq_of_heq hL),
      L'.numNegative_eq_zero (congrArg numCrossings (eq_of_heq hL')), eq_of_heq hL, eq_of_heq hL']
    intro P P' lo so lo' so'
    have h := nonempty_homotopyEquiv_complex_kink P P' lo so lo' so' 0
    rw [zero_add] at h
    cases b <;> exact h
  | r2 =>
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, s = [a, b, c, d] := by
      rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨x, s⟩⟩⟩⟩⟩ <;> simp at hk
      exact ⟨a, b, c, d, rfl⟩
    rw [L.numNegative_of_bigon (eq_of_heq hL),
      L'.numNegative_eq_zero (congrArg numCrossings (eq_of_heq hL')), eq_of_heq hL, eq_of_heq hL']
    exact fun P P' lo so lo' so' => nonempty_homotopyEquiv_complex_bigon P P' lo so lo' so' 0
  | r3 h =>
    obtain ⟨a, b, c, d, e, f, rfl⟩ : ∃ a b c d e f, s = [a, b, c, d, e, f] := by
      rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨x, s⟩⟩⟩⟩⟩⟩⟩ <;> simp at hk
      exact ⟨a, b, c, d, e, f, rfl⟩
    rw [L.numNegative_triangle_eq h L' (eq_of_heq hL) (eq_of_heq hL')]
    generalize (L'.numNegative : ℤ) = n
    rw [eq_of_heq hL, eq_of_heq hL']
    exact fun P P' lo so lo' so' =>
      nonempty_homotopyEquiv_complex_triangle h P P' lo so lo' so' n

end BarNatan
