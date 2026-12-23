/-
The rim of two neighbouring parts of a diagram.
-/
import Canon.Lemmas.Diagram.Rim

/-!
# The rim of two discs side by side

Let three discs make up a diagram.  The arcs that lead from one of them to the second one are
neighbours on its rim, and so are those that lead to the third one.  Therefore the rim of two of the
discs together consists of the other arcs of both rims.

## Main results

* `Diagram.PD.IsRim.exists_isRotated_two`: the arcs from one part to another are neighbours.
* `Diagram.PD.IsRim.union`: the rim of two parts.
-/

namespace Diagram

namespace PD

variable {D : PD} {X Y Z : Set D.Crossing}

/-- A function on the regions that is the same on both sides of all arcs at a connected set of
crossings takes one value only there. -/
theorem eq_of_forall_edge {M : Type*} (hZ : ((SimpleGraph.fromRel D.Adj).induce Z).Preconnected)
    {g : D.Dart → M} (hg : ∀ d, g (D.nextCorner d) = g d)
    (h : ∀ d : D.Dart, d.1 ∈ Z → g (D.edge d) = g d) {x y : D.Dart} (hx : x.1 ∈ Z) (hy : y.1 ∈ Z) :
    g x = g y := by
  have hsame : ∀ t ∈ Z, ∀ j k, g (t, j) = g (t, k) := by
    intro t ht j k
    have h4 : ∀ j, g (t, j + 1) = g (t, j) := fun j => by
      have h5 : D.nextCorner (D.edge (t, j)) = (t, j + 1) := nextCorner_edge D (t, j)
      rw [← h5, hg, h (t, j) ht]
    have h5 : ∀ (n : ℕ), g (t, j + n) = g (t, j) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, ← add_assoc, h4, ih]
    have h6 := h5 (k - j).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h6
    exact h6.symm
  have h4 := SimpleGraph.preconnected_iff_closed.1 hZ {t | t ∈ Z ∧ ∀ j, g (t, j) = g y}
    (fun t ht => ht.1) ⟨y.1, hy, fun j => hsame _ hy j _⟩ ?_
  · exact (h4.ge hx).2 x.2
  · rintro a ⟨ha, ha'⟩ b hb hab
    obtain ⟨j, rfl⟩ : D.Adj a b := by
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
      · exact h
      · exact D.adj_symm h
    exact ⟨hb, fun k => (hsame _ hb k _).trans ((h (a, j) ha).trans (ha' j))⟩

/-- Along a rim a function on the regions changes only at those arcs where it does so. -/
theorem eq_of_isChain {M : Type*} {g : D.Dart → M} (hg : ∀ d, g (D.nextCorner d) = g d)
    {a : D.Dart} : ∀ {s : List D.Dart} {x : D.Dart},
      (x :: (s ++ [a])).IsChain (fun a b => D.nextCorner.SameCycle (D.edge a) b) →
        (∀ d ∈ s, g (D.edge d) = g d) → g a = g (D.edge x)
  | [], x, h, _ => (CombinatorialMapB.eq_of_sameCycle (θ := D.nextCorner) (o := g) hg
      (by simpa using h)).symm
  | d :: s, x, h, hs => by
    rw [List.cons_append, List.isChain_cons_cons] at h
    rw [eq_of_isChain hg h.2 fun e he => hs e (List.mem_cons_of_mem d he), hs d (by simp)]
    exact (CombinatorialMapB.eq_of_sameCycle (θ := D.nextCorner) (o := g) hg h.1).symm

/-- The arcs that lead from one part of a diagram to a second and to a third one do not alternate on
its rim. -/
theorem IsRim.not_alternate (hX : D.IsDiscPart X)
    (hY : ((SimpleGraph.fromRel D.Adj).induce Y).Preconnected)
    (hZ : ((SimpleGraph.fromRel D.Adj).induce Z).Preconnected) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) {x y a b : D.Dart} {w w' : List D.Dart}
    (h : D.IsRim X (x :: (w ++ y :: w'))) (hx : (D.edge x).1 ∈ Y) (hy : (D.edge y).1 ∈ Y)
    (ha : a ∈ w) (ha' : (D.edge a).1 ∈ Z) (hb : b ∈ w') (hb' : (D.edge b).1 ∈ Z) : False := by
  have hmem := fun d hd => (h.mem_iff d).1 hd
  have hxX := hmem x (by simp)
  have hyX := hmem y (by simp)
  have hn := h.nodup
  rw [List.nodup_cons, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨g, hg, hg'⟩ := exists_potential_of_preconnected hX.inside hY hxX.1 hx hyX.1 hy
  have hne : ∀ d e : D.Dart, d.1 ∈ X → (D.edge e).1 ∈ Y → d ≠ D.edge e := fun d e hd he h =>
    Set.disjoint_left.1 hXY hd (h ▸ he)
  have hout : ∀ d : D.Dart, d.1 ∈ X → (D.edge d).1 ∉ X →
      g d - g (D.edge d) = (if d = y then 1 else 0) - if d = x then 1 else 0 := fun d hd hd' => by
    rw [hg' d (fun h => hd' h.2) fun h => Set.disjoint_left.1 hXY hd h.1]
    simp [arcFlow, Pi.single_apply, hne d x hd hx, hne d y hd hy]
  have key : ∀ d ∈ w ++ w', g (D.edge d) = g d := fun d hd => by
    have hd' := hmem d (by rcases List.mem_append.1 hd with h | h <;> simp [h])
    have e2 : d ≠ x ∧ d ≠ y := by
      rcases List.mem_append.1 hd with h | h
      · exact ⟨fun e => hn.1 (by simp [← e, h]), fun e => hn.2.2.2 d h d (by simp [← e]) rfl⟩
      · exact ⟨fun e => hn.1 (by simp [← e, h]), fun e => hn.2.2.1.1 (e ▸ h)⟩
    have h1 := hout d hd'.1 hd'.2
    rw [if_neg e2.1, if_neg e2.2] at h1
    linarith
  have hc := h.chain
  rw [Cycle.chain_coe_cons] at hc
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem ha
  obtain ⟨w₃, w₄, rfl⟩ := List.append_of_mem hb
  have ga : g a = g (D.edge x) := by
    refine eq_of_isChain hg (s := w₁) ?_ fun d hd => key d (by simp [hd])
    have e : x :: (w₁ ++ a :: w₂ ++ y :: (w₃ ++ b :: w₄) ++ [x]) =
        x :: (w₁ ++ [a]) ++ (w₂ ++ y :: (w₃ ++ b :: w₄) ++ [x]) := by simp
    exact (e ▸ hc).left_of_append
  have gb : g x = g (D.edge y) ∧ g b = g (D.edge y) := by
    have e : x :: (w₁ ++ a :: w₂ ++ y :: (w₃ ++ b :: w₄) ++ [x]) =
        x :: (w₁ ++ a :: w₂) ++ y :: (w₃ ++ b :: w₄ ++ [x]) := by simp
    have h1 := (e ▸ hc).right_of_append
    refine ⟨eq_of_isChain hg h1 fun d hd => key d (List.mem_append_right _ hd),
      eq_of_isChain hg (s := w₃) ?_ fun d hd => key d (by simp [hd])⟩
    have e' : y :: (w₃ ++ b :: w₄ ++ [x]) = y :: (w₃ ++ [b]) ++ (w₄ ++ [x]) := by simp
    exact (e' ▸ h1).left_of_append
  have h1 := hout x hxX.1 hxX.2
  rw [if_pos rfl, if_neg fun e => hn.1 (by simp [e])] at h1
  -- outside the first two parts the function takes one value only
  have h2 : g (D.edge a) = g (D.edge b) := eq_of_forall_edge hZ hg (fun d hd => ?_) ha' hb'
  · rw [key a (by simp), key b (by simp), ga, gb.2, ← gb.1] at h2
    linarith
  · have h3 := hg' d (fun h => Set.disjoint_left.1 hXZ h.1 hd)
      fun h => Set.disjoint_left.1 hYZ h.1 hd
    have e1 : ∀ e : D.Dart, e.1 ∈ X → d ≠ e := fun e he h => Set.disjoint_left.1 hXZ he (h ▸ hd)
    have e2 : ∀ e : D.Dart, (D.edge e).1 ∈ Y → d ≠ D.edge e := fun e he h =>
      Set.disjoint_left.1 hYZ he (h ▸ hd)
    simp [arcFlow, e1 x hxX.1, e1 y hyX.1, e2 x hx, e2 y hy] at h3
    linarith

/-- **The arcs that lead from one part of a diagram to another are neighbours** on its rim, if three
parts make up the diagram. -/
theorem IsRim.exists_isRotated_two (hX : D.IsDiscPart X)
    (hY : ((SimpleGraph.fromRel D.Adj).induce Y).Preconnected)
    (hZ : ((SimpleGraph.fromRel D.Adj).induce Z).Preconnected) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hU : Xᶜ ⊆ Y ∪ Z) {l : List D.Dart}
    (h : D.IsRim X l) : ∃ u v, l ~r u ++ v ∧ (∀ d ∈ u, (D.edge d).1 ∈ Y) ∧
      ∀ d ∈ v, (D.edge d).1 ∈ Z := by
  have hor : ∀ d ∈ l, (D.edge d).1 ∈ Y ∨ (D.edge d).1 ∈ Z := fun d hd => hU ((h.mem_iff d).1 hd).2
  have first : ∀ (W : Set D.Crossing) (t : List D.Dart), (∀ d ∈ t, (D.edge d).1 ∉ W) ∨
      ∃ t₁ d t₂, t = t₁ ++ d :: t₂ ∧ (D.edge d).1 ∈ W ∧ ∀ e ∈ t₁, (D.edge e).1 ∉ W := by
    intro W t
    induction t with
    | nil => simp
    | cons d t ih =>
      by_cases hd : (D.edge d).1 ∈ W
      · exact Or.inr ⟨[], d, t, rfl, hd, by simp⟩
      · rcases ih with ih | ⟨t₁, e, t₂, rfl, he, h1⟩
        · exact Or.inl (by simpa [hd] using ih)
        · exact Or.inr ⟨d :: t₁, e, t₂, rfl, he, by simpa [hd] using h1⟩
  rcases first Z l with h1 | ⟨s, z, s', rfl, hz, -⟩
  · exact ⟨l, [], by rw [List.append_nil], fun d hd => (hor d hd).resolve_right (h1 d hd), by simp⟩
  have r1 : s ++ z :: s' ~r z :: (s' ++ s) := List.isRotated_append
  rcases first Y (s' ++ s) with h1 | ⟨t₁, y, t₂, e, hy, h1⟩
  · refine ⟨[], z :: (s' ++ s), r1, by simp, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact hz
    · exact (hor d (r1.mem_iff.2 hd)).resolve_left (h1 d hd')
  rw [e] at r1
  have r2 : s ++ z :: s' ~r y :: (t₂ ++ z :: t₁) := r1.trans
    (List.isRotated_append (l := z :: t₁) (l' := y :: t₂))
  have ht₁ : ∀ d ∈ z :: t₁, (D.edge d).1 ∈ Z := fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact hz
    · exact (hor d (r1.mem_iff.2 (List.mem_append_left (_ :: _) hd))).resolve_left (h1 d hd')
  rcases first Z t₂ with h2 | ⟨t₃, a, t₄, rfl, ha, h2⟩
  · refine ⟨y :: t₂, z :: t₁, r2, fun d hd => ?_, ht₁⟩
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact hy
    · exact (hor d (r2.mem_iff.2 (List.mem_append_left (_ :: _) hd))).resolve_right (h2 d hd')
  refine ⟨y :: t₃, a :: t₄ ++ z :: t₁, by simpa using r2, fun d hd => ?_, fun d hd => ?_⟩
  · rcases List.mem_cons.1 hd with rfl | hd'
    · exact hy
    · exact (hor d (r2.mem_iff.2 (by simp [hd']))).resolve_right (h2 d hd')
  · rcases List.mem_append.1 hd with hd' | hd'
    swap
    · exact ht₁ d hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact ha
    refine (hor d (r2.mem_iff.2 (by simp [hd']))).resolve_left fun hdY => ?_
    obtain ⟨t₅, t₆, rfl⟩ := List.append_of_mem hd'
    have h3 := h.of_isRotated r2
    rw [show t₃ ++ a :: (t₅ ++ d :: t₆) ++ z :: t₁ = t₃ ++ a :: t₅ ++ d :: (t₆ ++ z :: t₁) by
      simp] at h3
    exact h3.not_alternate hX hY hZ hXY hXZ hYZ hy hdY (a := a) (b := z) (by simp) ha (by simp) hz

/-- The rim of a part passes one after the other, clockwise, through the other ends of neighbouring
arcs on the rim of another part. -/
theorem IsRim.exists_isRotated_map (hY : D.IsDiscPart Y) {l : List D.Dart} (h : D.IsRim Y l)
    {us : List D.Dart} (hus : us ≠ []) (hn : us.Nodup)
    (hr : us.IsChain fun a b => D.nextCorner.SameCycle (D.edge a) b)
    (hu : ∀ d ∈ us, d.1 ∉ Y ∧ (D.edge d).1 ∈ Y) : ∃ t, l ~r (us.map D.edge).reverse ++ t := by
  have hu' : ∀ d ∈ us, (D.edge d).1 ∈ Y ∧ (D.edge (D.edge d)).1 ∉ Y := fun d hd =>
    ⟨(hu d hd).2, by rw [D.edge_edge]; exact (hu d hd).1⟩
  induction us with
  | nil => exact absurd rfl hus
  | cons u us ih =>
    cases us with
    | nil => simpa using h.exists_cons (hu' u (by simp)).1 (hu' u (by simp)).2
    | cons u' us =>
      rw [List.isChain_cons_cons] at hr
      obtain ⟨t, ht⟩ := ih (by simp) hn.of_cons hr.2 (fun d hd => hu d (List.mem_cons_of_mem u hd))
        fun d hd => hu' d (List.mem_cons_of_mem u hd)
      rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at ht
      have hne := List.nodup_cons.1 (hn.map D.edgePerm.injective)
      change D.edge u ∉ (u' :: us).map D.edge ∧ _ at hne
      rw [List.map_cons, List.mem_cons, not_or] at hne
      obtain ⟨t', rfl⟩ := (h.of_isRotated ht).exists_append_cons hY (y := D.edge u)
        (fun hmem => hne.1.2 (List.mem_reverse.1 hmem)) (Ne.symm hne.1.1) (hu' u (by simp)).1
        (hu' u (by simp)).2 (by rw [D.edge_edge]; exact hr.1.symm)
      exact ⟨t', by simpa using ht⟩

/-- Two chains make one if the last term of the first one and the first one of the second one are
left out and their neighbours fit. -/
theorem _root_.List.IsChain.append_of_ends {α : Type*} {R : α → α → Prop} {a b p : α}
    {s t : List α} (h : (p :: (s ++ [a])).IsChain R) (h' : (b :: t).IsChain R)
    (hR : ∀ x y, R x a → R b y → R x y) : (p :: (s ++ t)).IsChain R := by
  induction s generalizing p with
  | nil =>
    cases t with
    | nil => simp
    | cons c t =>
      rw [List.isChain_cons_cons] at h'
      exact List.isChain_cons_cons.2 ⟨hR p c (by simpa using h) h'.1, h'.2⟩
  | cons c s ih =>
    rw [List.cons_append, List.isChain_cons_cons] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- **The rim of two parts side by side** consists of the other arcs of both rims. -/
theorem IsRim.union (hY : D.IsDiscPart Y) (hXY : Disjoint X Y) {u v l : List D.Dart}
    (h : D.IsRim X (u ++ v)) (h' : D.IsRim Y l) (hu : ∀ d ∈ u, (D.edge d).1 ∈ Y)
    (hv : ∀ d ∈ v, (D.edge d).1 ∉ Y) (hne : u ≠ []) :
    ∃ w, l ~r (u.map D.edge).reverse ++ w ∧ D.IsRim (X ∪ Y) (w ++ v) := by
  have hmem := fun d => h.mem_iff d
  have hd : ∀ {c : D.Crossing}, c ∈ X → c ∉ Y := fun hc => Set.disjoint_left.1 hXY hc
  obtain ⟨a, x, e'⟩ : ∃ a x, u = a ++ [x] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  obtain ⟨y, b, e⟩ := List.exists_cons_of_ne_nil hne
  have h1 := h.chain
  have r1 : u ++ v ~r x :: (v ++ a) := by
    rw [e', List.append_assoc]
    exact List.isRotated_append
  rw [Cycle.coe_eq_coe.2 r1, Cycle.chain_coe_cons, List.append_assoc, ← e', e,
    List.isChain_cons_split] at h1
  obtain ⟨w, hw⟩ := h'.exists_isRotated_map hY hne h.nodup.of_append_left (e ▸ h1.2) fun d hd' =>
    ⟨hd ((hmem d).1 (List.mem_append_left _ hd')).1, hu d hd'⟩
  have hn := hw.nodup_iff.1 h'.nodup
  have hmem' := fun d => (h'.of_isRotated hw).mem_iff d
  have hwY : ∀ d ∈ w, d.1 ∈ Y ∧ (D.edge d).1 ∉ Y := fun d hd' =>
    (hmem' d).1 (List.mem_append_right _ hd')
  refine ⟨w, hw, hn.of_append_right.append h.nodup.of_append_right fun d h2 h3 =>
    hd ((hmem d).1 (List.mem_append_right _ h3)).1 (hwY d h2).1, fun d => ?_, ?_⟩
  · rw [List.mem_append, Set.mem_union, Set.mem_union, not_or]
    constructor
    · rintro (h2 | h2)
      · refine ⟨Or.inr (hwY d h2).1, fun h3 => ?_, (hwY d h2).2⟩
        have h4 := (hmem (D.edge d)).2 ⟨h3, by rw [D.edge_edge]; exact fun h => hd h (hwY d h2).1⟩
        rcases List.mem_append.1 h4 with h5 | h5
        · exact (List.nodup_append.1 hn).2.2 d
            (List.mem_reverse.2 (List.mem_map.2 ⟨_, h5, D.edge_edge d⟩)) d h2 rfl
        · exact hv _ h5 (by rw [D.edge_edge]; exact (hwY d h2).1)
      · have h3 := (hmem d).1 (List.mem_append_right _ h2)
        exact ⟨Or.inl h3.1, h3.2, hv d h2⟩
    · rintro ⟨h2 | h2, h3, h4⟩
      · exact Or.inr ((List.mem_append.1 ((hmem d).2 ⟨h2, h3⟩)).resolve_left fun h => h4 (hu d h))
      · refine Or.inl ((List.mem_append.1 ((hmem' d).2 ⟨h2, h4⟩)).resolve_left fun h5 => ?_)
        obtain ⟨d', h6, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h5)
        rw [D.edge_edge] at h3
        exact h3 ((hmem d').1 (List.mem_append_left _ h6)).1
  · have h2 := (h'.of_isRotated hw).chain
    have r2 : (u.map D.edge).reverse ++ w ~r D.edge y :: (w ++ (b.map D.edge).reverse) := by
      rw [e, List.map_cons, List.reverse_cons, List.append_assoc]
      exact List.isRotated_append
    rw [Cycle.coe_eq_coe.2 r2, Cycle.chain_coe_cons, List.append_assoc, ← List.reverse_cons,
      ← List.map_cons, ← e, e', List.map_append, List.reverse_append] at h2
    have h3 := (List.isChain_cons_split.1 h2).1.append_of_ends h1.1 fun _ _ h4 h5 => h4.trans h5
    rw [← List.append_assoc] at h3
    rcases hs : w ++ v with - | ⟨c, s⟩
    · exact Cycle.Chain.nil _
    · rw [hs, List.cons_append, List.isChain_cons_cons, D.edge_edge] at h3
      rw [Cycle.chain_coe_cons]
      exact h3.2.replace_ends (fun _ h => h) fun _ h => h.trans h3.1

end PD

end Diagram
