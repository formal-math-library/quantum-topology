/-
Tangles from the empty word modulo delta moves, and the relations of crossings, cups, caps and
curls at positions.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordMoves
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# Tangles modulo delta moves

A word of slabs from the empty sign word, modulo delta steps, is a delta tangle.  A crossing, a
cup, a cap or a block of curls may be put on top of a delta tangle at a position.  The relations of
the ribbon category are equalities of these operations.

## Main definitions

* `FiniteTypeFoundations.DeltaTangle` and the operations `cross`, `cup`, `cap`, `curl`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Autonomous.WordCat

noncomputable section

namespace FiniteTypeFoundations

/-! ### Relations of words -/

/-- A crossing followed by the opposite crossing. -/
theorem ofWord_cross_cancel (p : Bool) (l : List Bool) (s t : Bool) (r : List Bool) {v w : List Bool}
    (h : IsPath (S := RibbonCat.sig) v [⟨l, .box (p, s, t), r⟩, ⟨l, .box (!p, t, s), r⟩] w)
    (h' : IsPath (S := RibbonCat.sig) v [] w) :
    ofWord _ h = ofWord [] h' := by
  refine ofWord_eq_of_map l r h h' (x := [⟨[], .box (p, s, t), []⟩, ⟨[], .box (!p, t, s), []⟩])
    (x' := []) (by simp [Slab.addLeft, Slab.addRight]) rfl ?_
  intro a b h h'
  obtain rfl : a = [s, t] := by simpa [Slab.src, Gen.dom] using h.1
  obtain rfl : b = [s, t] := h'.symm
  refine Eq.trans ?_ ((MonoidalQuotient.functor_map_eq (Rel.inv p s t)).trans ?_)
  · exact congrArg proj.map (homMk_congr (by simp [Word.gen, Word.comp]))
  · rfl

/-- The Yang–Baxter relation. -/
theorem ofWord_yangBaxter (l : List Bool) (s t u : Bool) (r : List Bool) {v w : List Bool}
    (h : IsPath v [⟨l, .box (true, s, t), u :: r⟩, ⟨l ++ [t], .box (true, s, u), r⟩,
      ⟨l, .box (true, t, u), s :: r⟩] w)
    (h' : IsPath v [⟨l ++ [s], .box (true, t, u), r⟩, ⟨l, .box (true, s, u), t :: r⟩,
      ⟨l ++ [u], .box (true, s, t), r⟩] w) :
    ofWord _ h = ofWord _ h' := by
  refine ofWord_eq_of_map l r h h'
    (x := [⟨[], .box (true, s, t), [u]⟩, ⟨[t], .box (true, s, u), []⟩,
      ⟨[], .box (true, t, u), [s]⟩])
    (x' := [⟨[s], .box (true, t, u), []⟩, ⟨[], .box (true, s, u), [t]⟩,
      ⟨[u], .box (true, s, t), []⟩])
    (by simp [Slab.addLeft, Slab.addRight]) (by simp [Slab.addLeft, Slab.addRight]) ?_
  intro a b h h'
  obtain rfl : a = [s, t, u] := by simpa [Slab.src, Gen.dom] using h.1
  obtain rfl : b = [u, t, s] := by simpa [Slab.tgt, IsPath, Gen.cod] using h.2.2.2.symm
  refine Eq.trans ?_ ((MonoidalQuotient.functor_map_eq (Rel.yangBaxter s t u)).trans ?_)
  · exact congrArg proj.map (homMk_congr (by
      simp [Word.gen, Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight,
        Slab.addLeft, Slab.addRight, Diag.pt]))
  · exact congrArg proj.map (homMk_congr (by
      simp [Word.gen, Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight,
        Slab.addLeft, Slab.addRight, Diag.pt]))

/-- A strand on the left of a cup passes to its right. -/
theorem ofWord_cupRight (l : List Bool) (s t : Bool) (r : List Bool) {v w : List Bool}
    (h : IsPath v [⟨l ++ [t], .cup s, r⟩, ⟨l, .box (true, t, s), (!s) :: r⟩,
      ⟨l ++ [s], .box (true, t, !s), r⟩] w)
    (h' : IsPath v [⟨l, .cup s, t :: r⟩] w) : ofWord _ h = ofWord _ h' := by
  refine ofWord_eq_of_map l r h h'
    (x := [⟨[t], .cup s, []⟩, ⟨[], .box (true, t, s), [!s]⟩, ⟨[s], .box (true, t, !s), []⟩])
    (x' := [⟨[], .cup s, [t]⟩])
    (by simp [Slab.addLeft, Slab.addRight]) (by simp [Slab.addLeft, Slab.addRight]) ?_
  intro a b h h'
  obtain rfl : a = [t] := by simpa [Slab.src, Gen.dom] using h.1
  obtain rfl : b = [s, !s, t] := by simpa [Slab.tgt, IsPath, Gen.cod] using h'.2.symm
  refine Eq.trans ?_ ((MonoidalQuotient.functor_map_eq (Rel.cupRight s t)).trans ?_)
  · exact congrArg proj.map (homMk_congr (by
      simp [Word.gen, Word.comp, Word.ofEq, Word.whiskerLeft,
        Word.whiskerRight, Slab.addLeft, Slab.addRight, Diag.pt]))
  · exact congrArg proj.map (homMk_congr (by
      simp [Word.gen, Word.comp, Word.ofEq, Word.whiskerRight, Slab.addRight, Diag.pt]))

/-- A strand on the right of a cup passes to its left. -/
theorem ofWord_cupLeft (l : List Bool) (s t : Bool) (r : List Bool) {v w : List Bool}
    (h : IsPath v [⟨l, .cup s, t :: r⟩, ⟨l ++ [s], .box (true, !s, t), r⟩,
      ⟨l, .box (true, s, t), (!s) :: r⟩] w)
    (h' : IsPath v [⟨l ++ [t], .cup s, r⟩] w) : ofWord _ h = ofWord _ h' := by
  refine ofWord_eq_of_map l r h h'
    (x := [⟨[], .cup s, [t]⟩, ⟨[s], .box (true, !s, t), []⟩, ⟨[], .box (true, s, t), [!s]⟩])
    (x' := [⟨[t], .cup s, []⟩])
    (by simp [Slab.addLeft, Slab.addRight]) (by simp [Slab.addLeft, Slab.addRight]) ?_
  intro a b h h'
  obtain rfl : a = [t] := by simpa [Slab.src, Gen.dom] using h.1
  obtain rfl : b = [t, s, !s] := by simpa [Slab.tgt, IsPath, Gen.cod] using h'.2.symm
  refine Eq.trans ?_ ((MonoidalQuotient.functor_map_eq (Rel.cupLeft s t)).trans ?_)
  · exact congrArg proj.map (homMk_congr (by
      simp [Word.gen, Word.comp, Word.ofEq, Word.whiskerLeft,
        Word.whiskerRight, Slab.addLeft, Slab.addRight, Diag.pt]))
  · exact congrArg proj.map (homMk_congr (by
      simp [Word.gen, Word.comp, Word.ofEq, Word.whiskerLeft, Slab.addLeft, Diag.pt]))

/-- A strand on the left of a cap passes to its right. -/
theorem ofWord_capRight (l : List Bool) (s t : Bool) (r : List Bool) {v w : List Bool}
    (h : IsPath v [⟨l, .box (true, t, !s), s :: r⟩, ⟨l ++ [!s], .box (true, t, s), r⟩,
      ⟨l, .cap s, t :: r⟩] w)
    (h' : IsPath v [⟨l ++ [t], .cap s, r⟩] w) : ofWord _ h = ofWord _ h' := by
  refine ofWord_eq_of_map l r h h'
    (x := [⟨[], .box (true, t, !s), [s]⟩, ⟨[!s], .box (true, t, s), []⟩, ⟨[], .cap s, [t]⟩])
    (x' := [⟨[t], .cap s, []⟩])
    (by simp [Slab.addLeft, Slab.addRight]) (by simp [Slab.addLeft, Slab.addRight]) ?_
  intro a b h h'
  obtain rfl : a = [t, !s, s] := by simpa [Slab.src, Gen.dom] using h'.1
  obtain rfl : b = [t] := by simpa [Slab.tgt, IsPath, Gen.cod] using h'.2.symm
  refine Eq.trans ?_ ((MonoidalQuotient.functor_map_eq (Rel.capRight s t)).trans ?_)
  · exact congrArg proj.map (homMk_congr (by
      simp [Word.gen, Word.comp, Word.ofEq, Word.whiskerLeft,
        Word.whiskerRight, Slab.addLeft, Slab.addRight, Diag.pt]))
  · exact congrArg proj.map (homMk_congr (by
      simp [Word.gen, Word.comp, Word.ofEq, Word.whiskerLeft, Slab.addLeft, Diag.pt]))

/-- A strand on the right of a cap passes to its left. -/
theorem ofWord_capLeft (l : List Bool) (s t : Bool) (r : List Bool) {v w : List Bool}
    (h : IsPath v [⟨l ++ [!s], .box (true, s, t), r⟩, ⟨l, .box (true, !s, t), s :: r⟩,
      ⟨l ++ [t], .cap s, r⟩] w)
    (h' : IsPath v [⟨l, .cap s, t :: r⟩] w) : ofWord _ h = ofWord _ h' := by
  refine ofWord_eq_of_map l r h h'
    (x := [⟨[!s], .box (true, s, t), []⟩, ⟨[], .box (true, !s, t), [s]⟩, ⟨[t], .cap s, []⟩])
    (x' := [⟨[], .cap s, [t]⟩])
    (by simp [Slab.addLeft, Slab.addRight]) (by simp [Slab.addLeft, Slab.addRight]) ?_
  intro a b h h'
  obtain rfl : a = [!s, s, t] := by simpa [Slab.src, Gen.dom] using h'.1
  obtain rfl : b = [t] := by simpa [Slab.tgt, IsPath, Gen.cod] using h'.2.symm
  refine Eq.trans ?_ ((MonoidalQuotient.functor_map_eq (Rel.capLeft s t)).trans ?_)
  · exact congrArg proj.map (homMk_congr (by
      simp [Word.gen, Word.comp, Word.ofEq, Word.whiskerLeft,
        Word.whiskerRight, Slab.addLeft, Slab.addRight, Diag.pt]))
  · exact congrArg proj.map (homMk_congr (by
      simp [Word.gen, Word.comp, Word.ofEq, Word.whiskerRight, Slab.addRight, Diag.pt]))

/-- The cup of the other sign: a cup, a positive curl and a crossing. -/
theorem ofWord_cup_flip (l : List Bool) (s : Bool) (r : List Bool) {v w : List Bool}
    (h : IsPath v (⟨l, .cup s, r⟩ :: (twistSlabs 1 s l ((!s) :: r) ++
      [⟨l, .box (true, s, !s), r⟩])) w)
    (h' : IsPath v [⟨l, .cup (!s), r⟩] w) : ofWord _ h = ofWord _ h' := by
  refine ofWord_eq_of_map l r h h'
    (x := ⟨[], .cup s, []⟩ :: (twistSlabs 1 s [] [!s] ++ [⟨[], .box (true, s, !s), []⟩]))
    (x' := [⟨[], .cup (!s), []⟩])
    (by simp [twistSlabs_map, Slab.addLeft, Slab.addRight])
    (by simp [Slab.addLeft, Slab.addRight]) ?_
  intro a b h h'
  obtain rfl : a = [] := by simpa [Slab.src, Gen.dom] using h'.1
  obtain rfl : b = [!s, s] := by simpa [Slab.tgt, IsPath, Gen.cod] using h'.2.symm
  refine Eq.trans ?_ ((cup'_eq s).symm.trans ?_)
  · rw [braiding_pt_pt]
    exact congrArg proj.map (homMk_congr (by
      simp [twistSlabs, curlSlabs, Word.gen, Word.comp, Word.ofEq, Word.whiskerLeft,
        Word.whiskerRight, Slab.addLeft, Slab.addRight, Diag.pt]
      rfl))
  · exact congrArg proj.map (homMk_congr (by simp [Word.gen]))

/-- The cap of the other sign: a positive curl, a crossing and a cap. -/
theorem ofWord_cap_flip (l : List Bool) (s : Bool) (r : List Bool) {v w : List Bool}
    (h : IsPath v (twistSlabs 1 s l ((!s) :: r) ++ [⟨l, .box (true, s, !s), r⟩,
      ⟨l, .cap s, r⟩]) w)
    (h' : IsPath v [⟨l, .cap (!s), r⟩] w) : ofWord _ h = ofWord _ h' := by
  refine ofWord_eq_of_map l r h h'
    (x := twistSlabs 1 s [] [!s] ++ [⟨[], .box (true, s, !s), []⟩, ⟨[], .cap s, []⟩])
    (x' := [⟨[], .cap (!s), []⟩])
    (by simp [twistSlabs_map, Slab.addLeft, Slab.addRight])
    (by simp [Slab.addLeft, Slab.addRight]) ?_
  intro a b h h'
  obtain rfl : a = [s, !s] := by simpa [Slab.src, Gen.dom] using h'.1
  obtain rfl : b = [] := by simpa [Slab.tgt, IsPath, Gen.cod] using h'.2.symm
  refine Eq.trans ?_ ((cap'_eq s).symm.trans ?_)
  · rw [braiding_pt_pt]
    exact congrArg proj.map (homMk_congr (by
      simp [twistSlabs, curlSlabs, Word.gen, Word.comp, Word.ofEq, Word.whiskerLeft,
        Word.whiskerRight, Slab.addLeft, Slab.addRight, Diag.pt]
      rfl))
  · exact congrArg proj.map (homMk_congr (by simp [Word.gen]))

/-! ### Delta tangles -/

/-- Delta tangles: words from the empty sign word with their target, modulo delta steps. -/
def DeltaTangle : Type :=
  Σ u : List Bool, Quot fun W W' : {W : List (Slab RibbonCat.sig) // IsPath [] W u} =>
    DeltaStep [] u W.1 W'.1

namespace DeltaTangle

/-- The sign word at the top. -/
abbrev top (x : DeltaTangle) : List Bool := x.1

/-- The delta tangle of a word. -/
def mk {u : List Bool} (W : List (Slab RibbonCat.sig)) (h : IsPath [] W u) : DeltaTangle :=
  ⟨u, Quot.mk _ ⟨W, h⟩⟩

/-- The delta tangle without strands. -/
def empty : DeltaTangle := mk (u := []) [] rfl

theorem exists_eq_mk (x : DeltaTangle) :
    ∃ (u : List Bool) (W : List (Slab RibbonCat.sig)) (h : IsPath [] W u), x = mk W h := by
  obtain ⟨u, q⟩ := x
  induction q using Quot.ind with | _ W =>
  exact ⟨u, W.1, W.2, rfl⟩

theorem mk_congr {u : List Bool} {W W' : List (Slab RibbonCat.sig)} {h : IsPath [] W u}
    {h' : IsPath [] W' u} (e : W = W') : mk W h = mk W' h' := by
  subst e
  rfl

theorem mk_eq_of_step {u : List Bool} {W W' : List (Slab RibbonCat.sig)} {h : IsPath [] W u}
    {h' : IsPath [] W' u} (e : DeltaStep [] u W W') : mk W h = mk W' h' :=
  congrArg (Sigma.mk u) (Quot.sound e)

theorem eqvGen_of_mk_eq {u : List Bool} {W W' : List (Slab RibbonCat.sig)} {h : IsPath [] W u}
    {h' : IsPath [] W' u} (e : mk W h = mk W' h') :
    Relation.EqvGen (DeltaStep [] u) W W' := by
  suffices ∀ a b : {W : List (Slab RibbonCat.sig) // IsPath [] W u},
      Relation.EqvGen (fun W W' : {W // IsPath [] W u} => DeltaStep [] u W.1 W'.1) a b →
        Relation.EqvGen (DeltaStep [] u) a.1 b.1 from
    this ⟨W, h⟩ ⟨W', h'⟩ (Quot.eqvGen_exact (eq_of_heq (Sigma.mk.inj e).2))
  intro a b e'
  clear e
  induction e' with
  | rel a b h => exact .rel _ _ h
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

open Classical in
/-- A word put on top of a delta tangle; nothing, if it does not fit. -/
def push (X : List (Slab RibbonCat.sig)) (x : DeltaTangle) : DeltaTangle :=
  if h : IsPath x.1 X (X.foldl (fun _ s => s.tgt) x.1) then
    ⟨_, Quot.lift (fun W => Quot.mk _ ⟨W.1 ++ X, W.2.append h⟩) (fun W W' e => Quot.sound (by
      obtain ⟨W, hW⟩ := W
      obtain ⟨W', hW'⟩ := W'
      cases e with
      | same h₁ h₂ e =>
        exact .same (h₁.append h) (h₂.append h) (by rw [ofWord_append h₁ h, ofWord_append h₂ h, e])
      | insert W₁ W₂ l s t u r h₁ h₂ =>
        simpa [List.append_assoc] using DeltaStep.insert W₁ (W₂ ++ X) l s t u r h₁ (h₂.append h)))
      x.2⟩
  else x

theorem foldl_tgt {u w : List Bool} {X : List (Slab RibbonCat.sig)} (h : IsPath u X w) :
    X.foldl (fun _ s => s.tgt) u = w := by
  induction X generalizing u with
  | nil => exact h
  | cons s X ih => exact ih h.2

theorem push_mk {u w : List Bool} {W X : List (Slab RibbonCat.sig)} (hW : IsPath [] W u)
    (h : IsPath u X w) : push X (mk W hW) = mk (W ++ X) (hW.append h) := by
  obtain rfl := foldl_tgt h
  exact dif_pos h

theorem push_of_not {x : DeltaTangle} {X : List (Slab RibbonCat.sig)}
    (h : ∀ w, ¬IsPath x.1 X w) : push X x = x := dif_neg (h _)

theorem top_push {x : DeltaTangle} {X : List (Slab RibbonCat.sig)} {w : List Bool}
    (h : IsPath x.1 X w) : (push X x).top = w := by
  obtain ⟨u, W, hW, rfl⟩ := x.exists_eq_mk
  rw [push_mk hW h]
  rfl

theorem push_push {x : DeltaTangle} {X Y : List (Slab RibbonCat.sig)} {u w : List Bool}
    (h : IsPath x.1 X u) (h' : IsPath u Y w) : push Y (push X x) = push (X ++ Y) x := by
  obtain ⟨v, W, hW, rfl⟩ := x.exists_eq_mk
  rw [push_mk hW h, push_mk _ h', push_mk hW (h.append h')]
  exact mk_congr (List.append_assoc _ _ _)

theorem push_nil (x : DeltaTangle) : push [] x = x := by
  obtain ⟨v, W, hW, rfl⟩ := x.exists_eq_mk
  have h : IsPath (S := RibbonCat.sig) v [] v := rfl
  rw [push_mk hW h]
  exact mk_congr (List.append_nil _)

/-- Words with one morphism do the same. -/
theorem push_congr {x : DeltaTangle} {X X' : List (Slab RibbonCat.sig)} {w : List Bool}
    (h : IsPath x.1 X w) (h' : IsPath x.1 X' w) (e : ofWord X h = ofWord X' h') :
    push X x = push X' x := by
  obtain ⟨v, W, hW, rfl⟩ := x.exists_eq_mk
  replace e : ofWord (v := v) X h = ofWord (v := v) X' h' := e
  rw [push_mk hW h, push_mk hW h']
  exact mk_eq_of_step (.same _ _ ((ofWord_append hW h).trans
    ((congrArg (ofWord W hW ≫ ·) e).trans (ofWord_append hW h').symm)))

/-- Two distant generators may be interchanged. -/
theorem push_interchange {x : DeltaTangle} (l m r : List Bool) (g g' : Gen RibbonCat.sig)
    (hx : x.top = l ++ (g.dom ++ (m ++ (g'.dom ++ r)))) :
    push [⟨l ++ (g.cod ++ m), g', r⟩] (push [⟨l, g, m ++ (g'.dom ++ r)⟩] x) =
      push [⟨l, g, m ++ (g'.cod ++ r)⟩] (push [⟨l ++ (g.dom ++ m), g', r⟩] x) := by
  have h1 : IsPath x.1 [⟨l, g, m ++ (g'.dom ++ r)⟩] (l ++ (g.cod ++ (m ++ (g'.dom ++ r)))) :=
    ⟨hx, rfl⟩
  have h2 : IsPath (l ++ (g.cod ++ (m ++ (g'.dom ++ r)))) [⟨l ++ (g.cod ++ m), g', r⟩]
      (l ++ (g.cod ++ (m ++ (g'.cod ++ r)))) :=
    ⟨by simp [Slab.src, List.append_assoc], by simp [IsPath, Slab.tgt, List.append_assoc]⟩
  have h3 : IsPath x.1 [⟨l ++ (g.dom ++ m), g', r⟩] (l ++ (g.dom ++ (m ++ (g'.cod ++ r)))) :=
    ⟨by simp [Slab.src, List.append_assoc, show x.1 = _ from hx],
      by simp [IsPath, Slab.tgt, List.append_assoc]⟩
  have h4 : IsPath (l ++ (g.dom ++ (m ++ (g'.cod ++ r)))) [⟨l, g, m ++ (g'.cod ++ r)⟩]
      (l ++ (g.cod ++ (m ++ (g'.cod ++ r)))) := ⟨rfl, rfl⟩
  rw [push_push h1 h2, push_push h3 h4]
  refine push_congr (h1.append h2) (h3.append h4) (congrArg proj.map ?_)
  exact homMk_eq_of_steps (.single (Step.mk [] [] (Basic.interchange l m r g g')))
    (X := Obj.mk x.1) (Y := Obj.mk (l ++ (g.cod ++ (m ++ (g'.cod ++ r))))) _ _

end DeltaTangle

end FiniteTypeFoundations

end
