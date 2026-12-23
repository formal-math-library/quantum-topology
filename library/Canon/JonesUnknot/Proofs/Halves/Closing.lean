/-
The Jones polynomial of a knot diagram that is made up of two discs.
-/
import Canon.JonesUnknot.Proofs.Halves.Directed
import Canon.JonesUnknot.Proofs.Halves.Vector
import Canon.JonesUnknot.Proofs.SimpleDiagrams
import Canon.Lemmas.LinkPoly.CableKnot
import Canon.Lemmas.LinkPoly.JonesExactValues

/-!
# The Jones polynomial from two discs

A knot diagram that is made up of two discs has as its Jones polynomial a unit times a sum over the
smoothings of the two discs, in which only the matchings of the ends on the rims matter.  The unit
depends on the number of crossings and on the number of negative ones.

## Main definitions

* `RefinedNotions.JonesUnknot.Disc.gaps`: the arcs between two discs put together, all but one.
* `RefinedNotions.JonesUnknot.Disc.curves`: the number of closed curves, but for one, when two discs
  are put together.

## Main results

* `RefinedNotions.JonesUnknot.Disc.AreHalves.jonesAt_eq`: the Jones polynomial of a diagram that is
  made up of two discs.
* `RefinedNotions.JonesUnknot.Draws.exists_sum_eq`: what the Jones polynomial `1` says about the
  vectors of the two discs.
-/

open scoped Manifold

namespace RefinedNotions.JonesUnknot.Disc

open Diagram EndMatching

/-- A disc made crossing by crossing names each of its darts once. -/
theorem IsGrown.perm_darts {m : ℕ} {A : Disc} (h : IsGrown m A) :
    A.darts.Perm (List.range (4 * A.size)) := by
  induction h with
  | single b => exact .refl _
  | rotate _ p ih => exact ((List.rotate_perm _ p).append_left _).trans ih
  | @attach A _ r h0 h4 hr b _ ih =>
    refine (perm_darts_attach h4.le hr.le).trans ((ih.append_right _).trans (.of_eq ?_))
    rw [List.range_eq_range', List.range_eq_range']
    simpa [Disc.attach, mul_add] using List.range'_append_1 (s := 0) (m := 4 * A.size) (n := 4)

variable {A B : Disc} {P : PD} {φ ψ : ℕ → P.Dart}

/-- The place of a dart, by the place of the first dart of its crossing. -/
theorem IsPlaced.eq_turn (h : A.IsPlaced P φ) {d : ℕ} (hd : d < 4 * A.size) :
    φ d = ((φ (4 * (d / 4))).1, (φ (4 * (d / 4))).2 + (d % 4 : ℕ)) := by
  have := h.turn (d / 4) (by omega) (d % 4) (by omega)
  rwa [Nat.div_add_mod] at this

/-- Different darts have different places. -/
theorem IsPlaced.eq_of_apply_eq (h : A.IsPlaced P φ) {d d' : ℕ} (hd : d < 4 * A.size)
    (hd' : d' < 4 * A.size) (hdd : φ d = φ d') : d = d' := by
  rw [h.eq_turn hd, h.eq_turn hd', Prod.mk.injEq] at hdd
  have h1 := h.injective (d / 4) (by omega) (d' / 4) (by omega) hdd.1
  have h2 := hdd.2
  rw [h1, add_right_inj, ZMod.natCast_eq_natCast_iff'] at h2
  omega

/-- Each crossing of a diagram that is made up of two discs lies in exactly one of them. -/
theorem AreHalves.exists_equiv (h : A.AreHalves B P φ ψ) :
    ∃ e : Fin A.size ⊕ Fin B.size ≃ P.Crossing, (∀ c, e (.inl c) = (φ (4 * c)).1) ∧
      ∀ c, e (.inr c) = (ψ (4 * c)).1 := by
  let f : Fin A.size ⊕ Fin B.size → P.Crossing :=
    Sum.elim (fun c => (φ (4 * c)).1) fun c => (ψ (4 * c)).1
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨?_, by simp [h.card]⟩
    rintro (c | c) (c' | c') hc
    · exact congrArg Sum.inl (Fin.ext (h.left.injective c c.2 c' c'.2 hc))
    · exact (h.ne c c.2 c' c'.2 hc).elim
    · exact (h.ne c' c'.2 c c.2 hc.symm).elim
    · exact congrArg Sum.inr (Fin.ext (h.right.injective c c.2 c' c'.2 hc))
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl, fun _ => rfl⟩

/-- The darts of a diagram that is made up of two discs, with their numbers in the discs. -/
theorem AreHalves.exists_names (h : A.AreHalves B P φ ψ) :
    ∃ g : P.Dart → ℕ ⊕ ℕ, (∀ d < 4 * A.size, g (φ d) = .inl d) ∧
      (∀ d < 4 * B.size, g (ψ d) = .inr d) ∧
        ∀ x, (∃ d < 4 * A.size, φ d = x) ∨ ∃ d < 4 * B.size, ψ d = x := by
  obtain ⟨e, he1, he2⟩ := h.exists_equiv
  have hall : ∀ x, (∃ d < 4 * A.size, φ d = x) ∨ ∃ d < 4 * B.size, ψ d = x := fun x => by
    have key : ∀ {A : Disc} {φ : ℕ → P.Dart} (h : A.IsPlaced P φ) (c : Fin A.size),
        (φ (4 * c)).1 = x.1 → ∃ d < 4 * A.size, φ d = x := fun {A φ} h c hc => by
      have := c.2
      have h4 := ZMod.val_lt (x.2 - (φ (4 * c)).2)
      refine ⟨4 * c + (x.2 - (φ (4 * c)).2).val, by omega, ?_⟩
      rw [h.turn c c.2 _ h4, hc, ZMod.natCast_zmod_val, add_sub_cancel]
    obtain ⟨c, hc⟩ := e.surjective x.1
    rcases c with c | c
    · exact Or.inl (key h.left c (by rw [← he1, hc]))
    · exact Or.inr (key h.right c (by rw [← he2, hc]))
  have hne : ∀ d < 4 * A.size, ∀ d' < 4 * B.size, φ d ≠ ψ d' := fun d hd d' hd' hdd => by
    rw [h.left.eq_turn hd, h.right.eq_turn hd', Prod.mk.injEq] at hdd
    exact h.ne (d / 4) (by omega) (d' / 4) (by omega) hdd.1
  have hg : ∀ x, ∃ y : ℕ ⊕ ℕ, (∀ d < 4 * A.size, φ d = x → y = .inl d) ∧
      ∀ d < 4 * B.size, ψ d = x → y = .inr d := fun x => by
    obtain ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ := hall x
    · exact ⟨.inl d, fun d' hd' h' => congrArg _ (h.left.eq_of_apply_eq hd' hd h').symm,
        fun d' hd' h' => (hne d hd d' hd' h'.symm).elim⟩
    · exact ⟨.inr d, fun d' hd' h' => (hne d' hd' d hd h').elim,
        fun d' hd' h' => congrArg _ (h.right.eq_of_apply_eq hd' hd h').symm⟩
  choose g hg using hg
  exact ⟨g, fun d hd => (hg _).1 d hd rfl, fun d hd => (hg _).2 d hd rfl, hall⟩

/-- The ends of the short arcs of two discs side by side. -/
abbrev Ends : Type := (ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ)

/-- The arcs between two discs that are put together, except for the first one. -/
def gaps (A B : Disc) : List (Ends × Ends) :=
  (A.rim.zip B.rim.reverse).tail.map fun p => (.inl (.inr p.1), .inr (.inr p.2))

/-- The arcs of two discs side by side. -/
def sideArcs (A B : Disc) : List (Ends × Ends) :=
  renamed .inl (renamed .inr A.edges) ++ renamed .inr (renamed .inr B.edges)

/-- The arcs that are joined when two discs are put together, all but one. -/
theorem AreHalves.exists_joined (h : A.AreHalves B P φ ψ)
    (hA : A.darts.Perm (List.range (4 * A.size)))
    (hB : B.darts.Perm (List.range (4 * B.size))) (hne : A.rim ≠ []) :
    ∃ (d₀ : P.Dart) (μ : P.Dart ⊕ Bool → Ends), Function.Injective μ ∧
      (∀ d < 4 * A.size, μ (.inl (φ d)) = .inl (.inl d)) ∧
      (∀ d < 4 * B.size, μ (.inl (ψ d)) = .inr (.inl d)) ∧
      (endsOf (sideArcs A B ++ gaps A B)).Nodup ∧
      (∀ x ∈ endsOf (sideArcs A B ++ gaps A B), ∃ d : ℕ ⊕ ℕ, x = Sum.map .inr .inr d) ∧
      ∀ z, glueAll (Sum.map Sum.swap Sum.swap) (sideArcs A B ++ gaps A B) (μ z) =
        μ (cut P.edge d₀ z) := by
  obtain ⟨g, hg1, hg2, hall⟩ := h.exists_names
  obtain ⟨a, la, hla⟩ := List.exists_cons_of_ne_nil hne
  have hlen : B.rim.length = A.rim.length := by simpa using congrArg List.length h.rim
  have hne' : B.rim.reverse ≠ [] := fun h' => hne (List.length_eq_zero_iff.1 (by
    rw [← hlen, ← List.length_reverse, h', List.length_nil]))
  obtain ⟨b, lb, hlb⟩ := List.exists_cons_of_ne_nil hne'
  have hrim : B.rim.reverse.map ψ = A.rim.map fun d => P.edge (φ d) := by
    rw [List.map_reverse, h.rim, List.reverse_reverse, List.map_map]
    rfl
  have hzip : ∀ (l l' : List ℕ), l'.map ψ = l.map (fun d => P.edge (φ d)) →
      ∀ p ∈ l.zip l', P.edge (φ p.1) = ψ p.2 := fun l => by
    induction l with
    | nil => simp
    | cons c l ih =>
      rintro (_ | ⟨c', l'⟩) hl p hp
      · simp at hp
      · simp only [List.map_cons, List.cons.injEq] at hl
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hl.1.symm
        · exact ih l' hl.2 p hp
  rw [hla, hlb] at hrim
  have hgap := hzip _ _ hrim
  have hab : P.edge (φ a) = ψ b := hgap (a, b) (by simp)
  have hrimA : ∀ d ∈ a :: la, d < 4 * A.size := fun d hd => h.left.rim_lt d (hla ▸ hd)
  have hrimB : ∀ d ∈ b :: lb, d < 4 * B.size := fun d hd =>
    h.right.rim_lt d (List.mem_reverse.1 (hlb ▸ hd))
  let far : ℕ ⊕ ℕ → Ends := Sum.map .inr .inr
  let K : Ends → Ends := Sum.map Sum.swap Sum.swap
  set L := sideArcs A B ++ gaps A B with hL
  have hgaps : gaps A B = (la.map fun d => far (.inl d)).zip (lb.map fun d => far (.inr d)) := by
    rw [gaps, hla, hlb, List.zip_cons_cons, List.tail_cons, List.zip_map]
    rfl
  -- the ends that are joined: all but two
  have hperm : (endsOf L ++ [far (.inl a), far (.inr b)]).Perm
      ((List.range (4 * A.size)).map (fun d => far (.inl d)) ++
        (List.range (4 * B.size)).map fun d => far (.inr d)) := by
    have h1 := (show (endsOf A.edges ++ a :: la).Perm (List.range (4 * A.size)) by
      rwa [← hla]).map fun d => far (.inl d)
    have h2 := (((List.reverse_perm B.rim).append_left _).trans hB).map fun d => far (.inr d)
    have h3 : (endsOf (gaps A B)).Perm
        ((la.map fun d => far (.inl d)) ++ lb.map fun d => far (.inr d)) := by
      rw [hgaps]
      refine perm_endsOf_zip ?_
      have h4 := congrArg List.length hla
      have h5 := congrArg List.length hlb
      rw [List.length_reverse, hlen] at h5
      simpa [h4] using h5
    have h6 : endsOf (sideArcs A B) = (endsOf A.edges).map (fun d => far (.inl d)) ++
        (endsOf B.edges).map fun d => far (.inr d) := by
      simp [sideArcs, endsOf, renamed, List.flatMap_map, List.map_flatMap, far]
    have h7 : endsOf L = endsOf (sideArcs A B) ++ endsOf (gaps A B) := List.flatMap_append
    rw [hlb] at h2
    have h8 : ∀ (u v l l' : List Ends) (x y : Ends),
        (u ++ v ++ (l ++ l') ++ [x, y]).Perm ((u ++ x :: l) ++ (v ++ y :: l')) :=
      fun u v l l' x y => Multiset.coe_eq_coe.1 (by
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add,
          Multiset.coe_nil]
        abel)
    rw [h7, h6]
    refine ((h3.append_left _).append_right _).trans ((h8 _ _ _ _ _ _).trans ?_)
    simp only [List.map_append, List.map_cons] at h1 h2
    exact h1.append h2
  have hnd : (endsOf L ++ [far (.inl a), far (.inr b)]).Nodup := by
    rw [hperm.nodup_iff]
    refine (List.nodup_range.map ?_).append (List.nodup_range.map ?_) ?_
    · exact fun x y hxy => by simpa [far] using hxy
    · exact fun x y hxy => by simpa [far] using hxy
    · intro x hx hx'
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨d', -, hd⟩ := List.mem_map.1 hx'
      simp [far] at hd
  obtain ⟨hndL, -, hnot⟩ := List.nodup_append.1 hnd
  have hfa : far (.inl a) ∉ endsOf L := fun hx => hnot _ hx _ (by simp) rfl
  have hfb : far (.inr b) ∉ endsOf L := fun hx => hnot _ hx _ (by simp) rfl
  have hfar : ∀ x ∈ endsOf L, ∃ d, x = far d := fun x hx => by
    have := hperm.mem_iff.1 (List.mem_append_left _ hx)
    simp only [List.mem_append, List.mem_map] at this
    obtain ⟨d, -, rfl⟩ | ⟨d, -, rfl⟩ := this <;> exact ⟨_, rfl⟩
  have hgi : Function.Injective g := fun x y hxy => by
    obtain ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ := hall x <;>
      obtain ⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩ := hall y
    · rw [hg1 d hd, hg1 d' hd'] at hxy
      rw [Sum.inl_injective hxy]
    · rw [hg1 d hd, hg2 d' hd'] at hxy
      cases hxy
    · rw [hg2 d hd, hg1 d' hd'] at hxy
      cases hxy
    · rw [hg2 d hd, hg2 d' hd'] at hxy
      rw [Sum.inr_injective hxy]
  have hga := hg1 a (hrimA a (by simp))
  have hgb := hg2 b (hrimB b (by simp))
  -- each pair comes from an arc of the diagram
  have hpair : ∀ p ∈ L, ∃ x, p = (far (g x), far (g (P.edge x))) := fun p hp => by
    simp only [hL, sideArcs, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨h1, h2⟩ := h.left.edge_lt q hq'
      exact ⟨φ q.1, by rw [h.left.edge q hq', hg1 _ h1, hg1 _ h2]; rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨h1, h2⟩ := h.right.edge_lt q hq'
      exact ⟨ψ q.1, by rw [h.right.edge q hq', hg2 _ h1, hg2 _ h2]; rfl⟩
    · rw [gaps, hla, hlb, List.zip_cons_cons, List.tail_cons] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have h1 := List.of_mem_zip hq
      refine ⟨φ q.1, ?_⟩
      rw [hgap q (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hq),
        hg1 _ (hrimA _ (List.mem_cons_of_mem _ h1.1)),
        hg2 _ (hrimB _ (List.mem_cons_of_mem _ h1.2))]
      rfl
  have hKK : ∀ z, K (K z) = z := by
    rintro ((z | z) | (z | z)) <;> rfl
  have hnear : ∀ d d', K (far d) ≠ far d' := by
    rintro (d | d) (d' | d') <;> simp [K, far]
  have hfari : Function.Injective far := by
    rintro (d | d) (d' | d') <;> simp [far]
  obtain ⟨-, c2, c3⟩ := glueAll_short L (M := K) hndL
    (fun x _ y _ hxy => Function.LeftInverse.injective hKK hxy) fun x hx hx' => by
      obtain ⟨d, rfl⟩ := hfar x hx
      obtain ⟨d', hd⟩ := hfar _ hx'
      exact hnear _ _ hd
  refine ⟨φ a, Sum.elim (fun x => K (far (g x))) fun c => far (cond c (.inr b) (.inl a)), ?_,
    fun d hd => ?_, fun d hd => ?_, hndL, hfar, ?_⟩
  · rintro (x | (_ | _)) (y | (_ | _)) hxy
    · exact congrArg _ (hgi (hfari (Function.LeftInverse.injective hKK hxy)))
    all_goals first
      | rfl
      | simp only [Sum.elim_inl, Sum.elim_inr, cond_true, cond_false] at hxy
    exacts [(hnear _ _ hxy).elim, (hnear _ _ hxy).elim, (hnear _ _ hxy.symm).elim,
      absurd (hfari hxy) (by simp), (hnear _ _ hxy.symm).elim, absurd (hfari hxy) (by simp)]
  · show K (far (g (φ d))) = _
    rw [hg1 d hd]
    rfl
  · show K (far (g (ψ d))) = _
    rw [hg2 d hd]
    rfl
  · have hfree : ∀ d, far d ∉ endsOf L → glueAll K L (K (far d)) = far d := fun d hd => by
      have h9 : ∀ y ∈ endsOf L, K y ≠ K (far d) := fun y hy hyd => by
        have hy' : y = far d := by rw [← hKK y, hyd, hKK]
        exact hd (hy' ▸ hy)
      rw [c3 _ h9, hKK]
    have hfree' : ∀ d, glueAll K L (far d) = K (far d) := fun d => c3 _ fun y hy => by
      obtain ⟨d', rfl⟩ := hfar y hy
      exact hnear _ _
    rintro (x | (_ | _))
    · simp only [cut, Sum.elim_inl]
      split_ifs with hx hx'
      · rw [hx, hga]
        exact hfree _ hfa
      · rw [hx', hab, hgb]
        exact hfree _ hfb
      · have hx1 : far (g x) ∈ endsOf L ++ [far (.inl a), far (.inr b)] := by
          refine hperm.mem_iff.2 ?_
          obtain ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ := hall x
          · rw [hg1 d hd]
            exact List.mem_append_left _ (List.mem_map.2 ⟨d, List.mem_range.2 hd, rfl⟩)
          · rw [hg2 d hd]
            exact List.mem_append_right _ (List.mem_map.2 ⟨d, List.mem_range.2 hd, rfl⟩)
        have hx2 : far (g x) ∈ endsOf L := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            hfari.eq_iff] at hx1
          rcases hx1 with h1 | h1 | h1
          · exact h1
          · exact (hx (hgi (h1.trans hga.symm))).elim
          · exact (hx' (hab ▸ hgi (h1.trans hgb.symm))).elim
        obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx2
        obtain ⟨h1, h2⟩ := c2 p hp
        obtain ⟨y, rfl⟩ := hpair p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false, hfari.eq_iff, hgi.eq_iff] at hxp
        rcases hxp with rfl | rfl
        · exact h1
        · rw [P.edge_edge]
          exact h2
    · exact (hfree' _).trans (congrArg (fun y => K (far y)) hga.symm)
    · exact (hfree' _).trans (congrArg (fun y => K (far y)) (hab ▸ hgb).symm)

/-- The label of the crossing `c` of a placed disc is that of the diagram. -/
theorem IsPlaced.isOver_eq (h : A.IsPlaced P φ) {c : ℕ} (hc : c < A.size) :
    P.isOver (φ (4 * c + 1)) = A.over.getD c false :=
  h.isOver c _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h.length_over ▸ hc)]
    rfl)

/-- A placed disc has the smoothings of the diagram. -/
theorem IsPlaced.smooth_eq (h : A.IsPlaced P φ) {c : ℕ} (hc : c < A.size) (s : Bool) :
    ∀ p ∈ renamed φ (smoothed (A.over.getD c false) s c), P.smooth (fun _ => s) p.1 = p.2 := by
  have e1 := h.turn c hc 1 (by omega)
  have e2 := h.turn c hc 2 (by omega)
  have e3 := h.turn c hc 3 (by omega)
  have o1 := h.isOver_eq hc
  rw [Nat.cast_one] at e1
  rw [e1, P.isOver_rot] at o1
  have o2 : P.isOver (φ (4 * c + 2)) = !A.over.getD c false := by
    have : (φ (4 * c)).2 + (2 : ℕ) = (φ (4 * c)).2 + 1 + 1 := by rw [add_assoc]; rfl
    rw [e2, this, P.isOver_rot, P.isOver_rot, o1]
  have o1' : P.isOver (φ (4 * c + 1)) = A.over.getD c false := h.isOver_eq hc
  intro p hp
  unfold smoothed at hp
  split_ifs at hp with hs <;>
    simp only [renamed, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp <;> rcases hp with rfl | rfl <;> simp only [PD.smooth]
  · rw [if_neg (by rw [← hs, ← o1]; simp), e3, sub_eq_add_neg]
    rfl
  · rw [if_pos (o1'.trans hs), e1, e2, add_assoc]
    rfl
  · rw [if_pos (by revert hs o1; cases P.isOver (φ (4 * c)) <;> cases s <;> simp), e1]
  · rw [if_pos (by rw [o2]; revert hs; cases A.over.getD c false <;> cases s <;> simp), e2, e3,
      add_assoc]
    rfl

/-- The smoothings of a crossing of a placed disc join its four darts. -/
theorem IsPlaced.perm_smoothed (h : A.IsPlaced P φ) {c : ℕ} (hc : c < A.size) (b s : Bool) :
    (endsOf (renamed φ (smoothed b s c))).Perm [((φ (4 * c)).1, 0), ((φ (4 * c)).1, 1),
      ((φ (4 * c)).1, 2), ((φ (4 * c)).1, 3)] := by
  have key : ∀ j : ZMod 4, [j, j + 3, j + 1, j + 2].Perm [0, 1, 2, 3] ∧
      [j, j + 1, j + 2, j + 3].Perm [0, 1, 2, 3] := by decide
  have h1 := h.turn c hc 1 (by omega)
  have h2 := h.turn c hc 2 (by omega)
  have h3 := h.turn c hc 3 (by omega)
  unfold smoothed
  split_ifs
  · have := (key (φ (4 * c)).2).1.map (Prod.mk (φ (4 * c)).1)
    simpa [renamed, endsOf, h1, h2, h3] using this
  · have := (key (φ (4 * c)).2).2.map (Prod.mk (φ (4 * c)).1)
    simpa [renamed, endsOf, h1, h2, h3] using this

/-- The sign of a crossing of a placed disc. -/
theorem IsPlaced.sign_eq_one_iff (h : A.IsPlaced P φ) (o : P.Orientation) {c : ℕ}
    (hc : c < A.size) : P.sign o (φ (4 * c)).1 = 1 ↔
      (o.out (φ (4 * c)) == o.out (φ (4 * c + 1))) ≠ A.over.getD c false := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) → (∀ i, g (i + 1) = !g i) → ∀ j,
      ((f 0 == f 1) != g 1) = ((f j == f (j + 1)) != g (j + 1)) := by decide
  have e1 := h.turn c hc 1 (by omega)
  rw [Nat.cast_one] at e1
  have := key (fun i => o.out ((φ (4 * c)).1, i)) (fun i => P.isOver ((φ (4 * c)).1, i))
    (fun i => o.out_opp ((φ (4 * c)).1, i)) (P.isOver_rot _) (φ (4 * c)).2
  rw [← h.isOver_eq hc, e1, PD.sign, PD.oddOver]
  simp only [Prod.mk.eta] at this
  rw [this]
  split_ifs with h' <;> simpa using h'

/-- The smoothings of the crossings of a disc join all its darts. -/
theorem endsOf_smoothed_perm (b s : ℕ → Bool) (n : ℕ) :
    (endsOf ((List.range n).flatMap fun c => smoothed (b c) (s c) c)).Perm
      (List.range (4 * n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (endsOf (smoothed (b n) (s n) n)).Perm (List.range' (4 * n) 4) := by
      unfold smoothed
      split_ifs
      · exact ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).cons _
      · exact .refl _
    have h2 : List.range (4 * (n + 1)) = List.range (4 * n) ++ List.range' (4 * n) 4 := by
      rw [List.range_eq_range', List.range_eq_range', mul_add, mul_one]
      simpa using (List.range'_append_1 (s := 0) (m := 4 * n) (n := 4)).symm
    rw [List.range_succ, List.flatMap_append, h2]
    show (endsOf (_ ++ _)).Perm _
    rw [show ∀ l l' : List (ℕ × ℕ), endsOf (l ++ l') = endsOf l ++ endsOf l' from
      fun l l' => List.flatMap_append]
    exact ih.append (by simpa using h1)

/-- The smoothings of the crossings of a diagram that is made up of two discs. -/
theorem AreHalves.exists_isPick (h : A.AreHalves B P φ ψ) :
    ∃ pick : P.Crossing → Bool → List (P.Dart × P.Dart), IsPick pick ∧
      (∀ c < A.size, ∀ s, pick (φ (4 * c)).1 s =
        renamed φ (smoothed (A.over.getD c false) s c)) ∧
      ∀ c < B.size, ∀ s, pick (ψ (4 * c)).1 s =
        renamed ψ (smoothed (B.over.getD c false) s c) := by
  obtain ⟨e, he1, he2⟩ := h.exists_equiv
  let f : Fin A.size ⊕ Fin B.size → Bool → List (P.Dart × P.Dart) :=
    Sum.elim (fun c s => renamed φ (smoothed (A.over.getD c false) s c))
      fun c s => renamed ψ (smoothed (B.over.getD c false) s c)
  refine ⟨fun k => f (e.symm k), ⟨fun k s => ?_, fun k s => ?_⟩, fun c hc s => ?_, fun c hc s => ?_⟩
  · obtain ⟨c | c, rfl⟩ := e.surjective k
    · rw [e.symm_apply_apply]
      exact h.left.smooth_eq c.2 s
    · rw [e.symm_apply_apply]
      exact h.right.smooth_eq c.2 s
  · obtain ⟨c | c, rfl⟩ := e.surjective k
    · rw [e.symm_apply_apply, he1]
      exact h.left.perm_smoothed c.2 _ s
    · rw [e.symm_apply_apply, he2]
      exact h.right.perm_smoothed c.2 _ s
  · show f (e.symm _) s = _
    rw [← he1 ⟨c, hc⟩, e.symm_apply_apply]
    rfl
  · show f (e.symm _) s = _
    rw [← he2 ⟨c, hc⟩, e.symm_apply_apply]
    rfl

/-- The labels of the crossings with their numbers. -/
theorem zipIdx_eq_map_range (l : List Bool) :
    l.zipIdx = (List.range l.length).map fun c => (l.getD c false, c) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  simp [List.getElem?_eq_getElem hi]

/-- The factors of the crossings of a disc in the Jones polynomial. -/
theorem prod_sign {R : Type*} [CommRing R] (x : Rˣ) {A : Disc} (hA : A.over.length = A.size)
    (u : ℕ → Bool) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ c < A.size, p c ↔ (u (4 * c) == u (4 * c + 1)) ≠ A.over.getD c false) :
    ((List.range A.size).map fun c => -(if p c then (x : R) else ((x⁻¹ : Rˣ) : R) ^ 2)).prod =
      (-(x : R)) ^ A.size * ((x⁻¹ : Rˣ) : R) ^ (3 * A.negative u) := by
  have key : ∀ l : List ℕ, (l.map fun c => -(if p c then (x : R) else ((x⁻¹ : Rˣ) : R) ^ 2)).prod =
      (-(x : R)) ^ l.length * ((x⁻¹ : Rˣ) : R) ^ (3 * l.countP fun c => ¬ p c) := fun l => by
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.length_cons, List.countP_cons]
      by_cases hc : p c
      · simp [hc, pow_succ]
        ring
      · have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := x.mul_inv
        simp only [hc, if_false, not_false_eq_true, decide_true, if_true]
        linear_combination (-(x : R)) ^ l.length * ((x⁻¹ : Rˣ) : R) ^
          (3 * l.countP fun c => ¬ p c) * ((x⁻¹ : Rˣ) : R) ^ 2 * hx
  have hn : A.negative u = (List.range A.size).countP fun c => ¬ p c := by
    rw [negative, zipIdx_eq_map_range, hA, List.countP_map]
    refine List.countP_congr fun c hc => ?_
    have := hp c (List.mem_range.1 hc)
    simp [this]
  rw [key, hn, List.length_range]

/-- **The Jones polynomial of a diagram that is made up of two discs.** -/
theorem AreHalves.jonesAt_eq {R : Type*} [CommRing R] (h : A.AreHalves B P φ ψ)
    (hA : A.darts.Perm (List.range (4 * A.size)))
    (hB : B.darts.Perm (List.range (4 * B.size))) (hne : A.rim ≠ [])
    (hl : P.loops = 0) (o : P.Orientation) (x : Rˣ) :
    LinkPoly.jonesAt x P o =
      (-(x : R)) ^ (A.size + B.size) * ((x⁻¹ : Rˣ) : R) ^
          (3 * (A.negative (fun d => o.out (φ d)) + B.negative fun d => o.out (ψ d))) *
        A.sumWith x fun M => B.sumWith x fun N =>
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ closed (Sum.map M N) (gaps A B) := by
  obtain ⟨d₀, μ, hμ, hμ1, hμ2, hnd, hfar, hjoin⟩ := h.exists_joined hA hB hne
  obtain ⟨pick, hp, hp1, hp2⟩ := h.exists_isPick
  let name : ℕ ⊕ ℕ → P.Crossing := Sum.elim (fun c => (φ (4 * c)).1) fun c => (ψ (4 * c)).1
  let cs : List (ℕ ⊕ ℕ) := (List.range A.size).map .inl ++ (List.range B.size).map .inr
  let pairs : ℕ ⊕ ℕ → Bool → List (Ends × Ends) :=
    Sum.elim (fun c s => renamed (fun d => .inl (.inl d)) (smoothed (A.over.getD c false) s c))
      fun c s => renamed (fun d => .inr (.inl d)) (smoothed (B.over.getD c false) s c)
  have hmem : ∀ c, c ∈ cs ↔ (∃ i < A.size, c = .inl i) ∨ ∃ i < B.size, c = .inr i := fun c => by
    simp [cs, eq_comm]
  have hcs : ∀ k, k ∈ cs.map name := fun k => by
    obtain ⟨e, he1, he2⟩ := h.exists_equiv
    obtain ⟨c | c, rfl⟩ := e.surjective k
    · exact List.mem_map.2 ⟨.inl c, (hmem _).2 (.inl ⟨c, c.2, rfl⟩), (he1 c).symm⟩
    · exact List.mem_map.2 ⟨.inr c, (hmem _).2 (.inr ⟨c, c.2, rfl⟩), (he2 c).symm⟩
  have hcs' : cs.Nodup := (List.nodup_range.map Sum.inl_injective).append
    (List.nodup_range.map Sum.inr_injective) fun c hc hc' => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
      simp at hc'
  have hcnd : (cs.map name).Nodup := by
    refine (List.nodup_map_iff_inj_on hcs').2 fun c hc c' hc' hcc => ?_
    obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := (hmem c).1 hc <;>
      obtain ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ := (hmem c').1 hc'
    · exact congrArg _ (h.left.injective i hi j hj hcc)
    · exact (h.ne i hi j hj hcc).elim
    · exact (h.ne j hj i hi hcc.symm).elim
    · exact congrArg _ (h.right.injective i hi j hj hcc)
  rw [jonesAt_eq_total x o hl hp d₀ hcs hcnd, ← total_renamed hμ _ _ hjoin, List.map_map,
    List.map_map]
  let u : ℕ ⊕ ℕ → R := fun c => -(if P.sign o (name c) = 1 then (x : R) else ((x⁻¹ : Rˣ) : R) ^ 2)
  let w : ℕ ⊕ ℕ → Bool → R := fun _ b => if b then (x : R) else 1
  have hlt : ∀ (b s : Bool) (c : ℕ), ∀ p ∈ smoothed b s c, p.1 < 4 * (c + 1) ∧ p.2 < 4 * (c + 1) :=
    fun b s c p hp => by
      unfold smoothed at hp
      split_ifs at hp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
        rcases hp with rfl | rfl <;> constructor <;> show _ < _ <;> omega
  have hnear : ∀ c ∈ cs, ∀ s, renamed μ ((pick (name c) s).map fun p => (.inl p.1, .inl p.2)) =
      pairs c s := fun c hc s => by
    obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := (hmem c).1 hc
    · simp only [name, pairs, Sum.elim_inl, hp1 i hi, renamed, List.map_map]
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨h1, h2⟩ := hlt _ _ _ p hp
      exact Prod.ext (hμ1 _ (by omega)) (hμ1 _ (by omega))
    · simp only [name, pairs, Sum.elim_inr, hp2 i hi, renamed, List.map_map]
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨h1, h2⟩ := hlt _ _ _ p hp
      exact Prod.ext (hμ2 _ (by omega)) (hμ2 _ (by omega))
  rw [List.map_congr_left (g := fun c => ((u c * w c false, pairs c false),
    (u c * w c true, pairs c true))) fun c hc => by
      simp only [Function.comp_apply, hnear c hc, jonesWeight, decide_eq_true_eq, u, w],
    total_mul_left]
  congr 1
  · rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    have h1 := prod_sign x h.left.length_over (fun d => o.out (φ d))
      (fun c => P.sign o (φ (4 * c)).1 = 1) fun c hc => h.left.sign_eq_one_iff o hc
    have h2 := prod_sign x h.right.length_over (fun d => o.out (ψ d))
      (fun c => P.sign o (ψ (4 * c)).1 = 1) fun c hc => h.right.sign_eq_one_iff o hc
    refine (congrArg₂ _ h1 h2).trans ?_
    ring
  · have hK : ∀ z : Ends, Sum.map Sum.swap Sum.swap (Sum.map Sum.swap Sum.swap z) = z := by
      rintro ((z | z) | (z | z)) <;> rfl
    have hKne : ∀ z : Ends, Sum.map Sum.swap Sum.swap z ≠ z := by
      rintro ((z | z) | (z | z)) <;> simp
    have hgap : closed (glueAll (Sum.map Sum.swap Sum.swap) (sideArcs A B)) (gaps A B) = 0 := by
      obtain ⟨h1, -, -⟩ := glueAll_short _ hnd (M := Sum.map Sum.swap Sum.swap)
        (fun x _ y _ hxy => Function.LeftInverse.injective hK hxy) fun x hx hx' => by
          obtain ⟨d | d, rfl⟩ := hfar x hx <;> obtain ⟨d' | d', hd⟩ := hfar _ hx' <;> simp at hd
      rw [closed_append] at h1
      omega
    have hends : ∀ s : ℕ ⊕ ℕ → Bool, (endsOf (sideArcs A B ++ (gaps A B ++
        cs.flatMap fun c => pairs c (s c)))).Nodup := fun s => by
      have h1 := endsOf_smoothed_perm (fun c => A.over.getD c false) (fun c => s (.inl c)) A.size
      have h2 := endsOf_smoothed_perm (fun c => B.over.getD c false) (fun c => s (.inr c)) B.size
      have h3 : endsOf (cs.flatMap fun c => pairs c (s c)) =
          (endsOf ((List.range A.size).flatMap fun c =>
            smoothed (A.over.getD c false) (s (.inl c)) c)).map (fun d => .inl (.inl d)) ++
          (endsOf ((List.range B.size).flatMap fun c =>
            smoothed (B.over.getD c false) (s (.inr c)) c)).map (fun d => .inr (.inl d)) := by
        simp [cs, pairs, endsOf, renamed, List.flatMap_map, List.map_flatMap, List.flatMap_assoc]
      have h4 : endsOf (sideArcs A B ++ (gaps A B ++ cs.flatMap fun c => pairs c (s c))) =
          endsOf (sideArcs A B ++ gaps A B) ++ endsOf (cs.flatMap fun c => pairs c (s c)) := by
        rw [← List.append_assoc]
        exact List.flatMap_append
      rw [h4, h3]
      refine hnd.append (((h1.nodup_iff.2 List.nodup_range).map ?_).append
        ((h2.nodup_iff.2 List.nodup_range).map ?_) ?_) ?_
      · exact fun x y hxy => by simpa using hxy
      · exact fun x y hxy => by simpa using hxy
      · intro x hx hx'
        obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
        simp at hx'
      · intro x hx hx'
        obtain ⟨d | d, rfl⟩ := hfar x hx <;> simp at hx'
    have h1 := total_append (-(x : R) - ((x⁻¹ : Rˣ) : R)) (cs.map fun c =>
      ((w c false, pairs c false), (w c true, pairs c true))) []
      (glueAll (Sum.map Sum.swap Sum.swap) (sideArcs A B ++ gaps A B))
    rw [List.append_nil] at h1
    rw [h1]
    have h2 := totalWith_glueAll (-(x : R) - ((x⁻¹ : Rˣ) : R)) (fun _ => 1) w pairs hcs' hK hKne
      hgap hends fun _ _ _ _ => rfl
    refine h2.trans ?_
    have h3 : glueAll (Sum.map Sum.swap Sum.swap) (sideArcs A B) = Sum.map A.arcs B.arcs := by
      rw [sideArcs, glueAll_append, glueAll_sumMap_inl, glueAll_sumMap_inr]
      rfl
    have h4 : (cs.map fun c => ((w c false, pairs c false), (w c true, pairs c true))) =
        ((A.steps (x : R) Sum.inl).map fun c =>
            ((c.1.1, renamed .inl c.1.2), (c.2.1, renamed .inl c.2.2))) ++
          (B.steps (x : R) Sum.inl).map fun c =>
            ((c.1.1, renamed .inr c.1.2), (c.2.1, renamed .inr c.2.2)) := by
      simp only [cs, steps, zipIdx_eq_map_range, h.left.length_over, h.right.length_over,
        List.map_append, List.map_map]
      congr 1 <;> refine List.map_congr_left fun c _ => ?_ <;>
        simp [w, pairs, renamed, Function.comp_def]
    rw [h3, h4, totalWith_sumMap]
    simp only [mul_one]
    rfl

/-- An orientation of a diagram gives a direction to the strands of a placed disc. -/
theorem IsPlaced.isDirected (h : A.IsPlaced P φ) (o : P.Orientation) :
    A.IsDirected fun d => o.out (φ d) where
  opp c hc i hi := by
    have h1 := h.turn c hc i (by omega)
    have h2 := h.turn c hc (i + 2) (by omega)
    have h3 := o.out_opp (φ (4 * c + i))
    rw [← h3, add_assoc, h2, h1]
    simp [PD.opp, add_assoc]
  edge e he := by rw [← h.edge e he, o.out_edge]

/-- Arcs leave a disc that is made crossing by crossing. -/
theorem IsGrown.rim_ne_nil {m : ℕ} (h : IsGrown m A) : A.rim ≠ [] := by
  induction h with
  | single b => exact List.cons_ne_nil _ _
  | rotate _ p ih => exact fun h => ih (List.rotate_eq_nil_iff.1 h)
  | @attach A _ r h0 h4 hr b _ ih =>
    intro h
    have := congrArg List.length (List.append_eq_nil_iff.1 h).1
    simp only [List.length_range', List.length_nil] at this
    omega

/-- The number of closed curves, but for one, when two discs are put together in which `κ` and `κ'`
match the `m` places of the rims. -/
def curves (m : ℕ) (κ κ' : List ℕ) : ℕ :=
  closed (Sum.map (fun i => κ.getD i 0) fun i => κ'.getD i 0)
    ((List.range (m - 1)).map fun i => (.inl (i + 1), .inr (m - 2 - i)))

/-- Only the partners of the ends that are joined matter for the number of circles. -/
theorem closed_congr {X : Type*} [DecidableEq X] (ps : List (X × X)) {M N : X → X}
    (h : ∀ z ∈ endsOf ps, M z = N z) : closed M ps = closed N ps := by
  induction ps generalizing M N with
  | nil => rfl
  | cons p r ih =>
    have hends : endsOf (p :: r) = p.1 :: p.2 :: endsOf r := rfl
    rw [hends] at h
    have h1 := h p.1 (by simp)
    have h2 := h p.2 (by simp)
    have h3 : closed (glue M p.1 p.2) r = closed (glue N p.1 p.2) r := ih fun z hz => by
      simp only [glue, h1, h2, h z (by simp [hz])]
    rw [closed, closed, h1, h3]

/-- The curves that close when two discs are put together, by the places of the rims. -/
theorem closed_gaps (hA : A.rim.Nodup) (hB : B.rim.Nodup) (hl : B.rim.length = A.rim.length)
    {κ κ' : List ℕ} (hκ : κ ∈ matchings A.rim.length) (hκ' : κ' ∈ matchings A.rim.length)
    (M N : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    closed (Sum.map (rejoin M (A.rim.map .inr) fun i => κ.getD i 0)
      (rejoin N (B.rim.map .inr) fun i => κ'.getD i 0)) (gaps A B) =
        curves A.rim.length κ κ' := by
  set m := A.rim.length with hm
  have hinj : ∀ {l : List ℕ}, l.Nodup → ∀ {i j : ℕ}, i < l.length → j < l.length →
      l.getD i 0 = l.getD j 0 → i = j := fun {l} hl' {i j} hi hj hij => by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
    exact (hl'.getElem_inj_iff).1 hij
  have key : ∀ {C : Disc} (hC : C.rim.Nodup) (hCm : C.rim.length = m) {κ : List ℕ}
      (hκ : κ ∈ matchings m) (M : ℕ ⊕ ℕ → ℕ ⊕ ℕ) {i : ℕ} (hi : i < m),
      rejoin M (C.rim.map .inr) (fun i => κ.getD i 0) (.inr (C.rim.getD i 0)) =
        .inr (C.rim.getD (κ.getD i 0) 0) := fun {C} hC hCm {κ} hκ M {i} hi => by
    have hj : κ.getD i 0 < m := (isFree_of_mem_matchings hκ).mem i hi
    have h1 := rejoin_getElem (M := M) (κ := fun i => κ.getD i 0) (hC.map Sum.inr_injective)
      (i := i) (by simpa [hCm] using hi) (by simpa [hCm] using hj)
    rw [List.getD_eq_getElem _ _ (hCm.symm ▸ hi), List.getD_eq_getElem _ _ (hCm.symm ▸ hj)]
    simpa only [List.getElem_map] using h1
  let ν : ℕ ⊕ ℕ → Ends := Sum.map (fun i => .inr (A.rim.getD i 0)) fun i => .inr (B.rim.getD i 0)
  let S : Set (ℕ ⊕ ℕ) := {z | Sum.elim (· < m) (· < m) z}
  have hren : gaps A B = renamed ν
      ((List.range (m - 1)).map fun i => (.inl (i + 1), .inr (m - 2 - i))) := by
    refine List.ext_getElem (by simp [gaps, renamed, hl]; omega) fun i h1 h2 => ?_
    have hi : i < m - 1 := by simpa [renamed] using h2
    have h3 : i + 1 < A.rim.length := by omega
    have h4 : m - 2 - i < B.rim.length := by omega
    have h5 : B.rim.length - 1 - 1 - i = m - 2 - i := by omega
    simp [gaps, renamed, ν, h3, h4, h5]
  rw [hren]
  refine (glueAll_renamed_on (S := S) ?_ ?_ ?_ _ ?_).2.1
  · rintro (i | i) hi (j | j) hj hij
    · exact congrArg _ (hinj hA hi hj (by simpa [ν] using hij))
    · simp [ν] at hij
    · simp [ν] at hij
    · exact congrArg _ (hinj hB (hl ▸ hi) (hl ▸ hj) (by simpa [ν] using hij))
  · rintro (i | i) hi
    · exact (isFree_of_mem_matchings hκ).mem i hi
    · exact (isFree_of_mem_matchings hκ').mem i hi
  · rintro (i | i) hi
    · exact congrArg Sum.inl (key hA rfl hκ M hi)
    · exact congrArg Sum.inr (key hB hl hκ' N hi)
  · intro z hz
    obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    obtain rfl | rfl := hz
    · show i + 1 < m
      omega
    · show m - 2 - i < m
      omega

/-- The bilinear form of two discs that are put together, in coordinates. -/
theorem sumWith_gaps {R : Type*} [CommRing R] {x : Rˣ} {a b : List ℕ → R} (ha : A.HasVector x a)
    (hb : B.HasVector x b) (hA : A.darts.Nodup) (hB : B.darts.Nodup)
    (hl : B.rim.length = A.rim.length) :
    (A.sumWith x fun M => B.sumWith x fun N =>
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ closed (Sum.map M N) (gaps A B)) =
        ∑ κ ∈ matchings A.rim.length, ∑ κ' ∈ matchings A.rim.length,
          a κ * b κ' * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ curves A.rim.length κ κ' := by
  have hgap : ∀ M M' N N' : ℕ ⊕ ℕ → ℕ ⊕ ℕ, (∀ d, M (.inr d) = M' (.inr d)) →
      (∀ d, N (.inr d) = N' (.inr d)) →
        closed (Sum.map M N) (gaps A B) = closed (Sum.map M' N') (gaps A B) :=
    fun M M' N N' hM hN => closed_congr _ fun z hz => by
      obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      obtain rfl | rfl := hz
      · exact congrArg Sum.inl (hM _)
      · exact congrArg Sum.inr (hN _)
  rw [ha.sumWith_eq hA fun M M' hM => congrArg _ (funext fun N =>
    congrArg _ (hgap M M' N N (fun d => hM _ fun _ _ => Sum.inl_ne_inr) fun _ => rfl))]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [hb.sumWith_eq hB fun N N' hN =>
    congrArg _ (hgap _ _ N N' (fun _ => rfl) fun d => hN _ fun _ _ => Sum.inl_ne_inr), hl,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ' hκ' => ?_
  rw [closed_gaps (List.nodup_append.1 hA).2.1 (List.nodup_append.1 hB).2.1 hl hκ hκ', mul_assoc]

/-- **The Jones polynomial `1` in two discs.** -/
theorem _root_.RefinedNotions.JonesUnknot.Draws.exists_sum_eq {m m' : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : Draws K A B)
    (hA : IsGrown m A) (hB : IsGrown m' B) {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hV : LinkPoly.jones P o = 1) :
    ∃ u v : ℕ → Bool, A.IsDirected u ∧ B.IsDirected v ∧
      B.rim.map v = ((A.rim.map u).map not).reverse ∧
        ∀ {R : Type*} [CommRing R] {x : Rˣ} {a b : List ℕ → R}, A.HasVector x a →
          B.HasVector x b → ∑ κ ∈ matchings A.rim.length, ∑ κ' ∈ matchings A.rim.length,
            a κ * b κ' * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ curves A.rim.length κ κ' =
              (-((x⁻¹ : Rˣ) : R)) ^ (A.size + B.size) *
                (x : R) ^ (3 * (A.negative u + B.negative v)) := by
  obtain ⟨Q, q, φ, ψ, hQ, hh, -⟩ := h
  have hsize : 0 < A.size := by
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hA.rim_ne_nil
    have := hh.left.rim_lt a (by simp [hl])
    omega
  have hloops : Q.loops = 0 :=
    Q.loops_eq_zero_of_numComponents_eq_one hQ.numComponents_eq (by rw [hh.card]; omega)
  refine ⟨fun d => q.out (φ d), fun d => q.out (ψ d), hh.left.isDirected q, hh.right.isDirected q,
    ?_, fun {R} _ x a b ha hb => ?_⟩
  · have := congrArg (List.map q.out) hh.rim
    rw [List.map_map, List.map_reverse, List.map_map, List.map_map] at this
    refine this.trans ?_
    rw [List.map_map]
    congr 2
    funext d
    exact q.out_edge _
  · have hl : B.rim.length = A.rim.length := by simpa using congrArg List.length hh.rim
    rw [← sumWith_gaps ha hb hA.nodup_darts hB.nodup_darts hl]
    have h1 := hh.jonesAt_eq hA.perm_darts hB.perm_darts hA.rim_ne_nil hloops q x
    rw [← LinkPoly.eval₂_jones_eq_jonesAt,
      ConjectureProofs.JonesUnknot.jones_eq_of_isDiagramOfSphere hQ hP, hV, map_one] at h1
    have h2 : ∀ k, (x : R) ^ k * ((x⁻¹ : Rˣ) : R) ^ k = 1 := fun k => by
      rw [← mul_pow, x.mul_inv, one_pow]
    have h3 : (-((x⁻¹ : Rˣ) : R)) ^ (A.size + B.size) * (-(x : R)) ^ (A.size + B.size) = 1 := by
      rw [← mul_pow, neg_mul_neg, x.inv_mul, one_pow]
    have key : ∀ U V X Y S : R, U * V = 1 → X * Y = 1 → 1 = V * Y * S → S = U * X :=
      fun U V X Y S h3 h2 h1 => by
        linear_combination -S * X * Y * h3 - S * h2 - U * X * h1
    exact key _ _ _ _ _ h3 (h2 _) h1

end RefinedNotions.JonesUnknot.Disc
