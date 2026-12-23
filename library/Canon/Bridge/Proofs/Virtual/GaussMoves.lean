import Canon.Bridge.Proofs.Virtual.GaussDiagram
import Canon.Lemmas.GaussDiagram.MoveInvariants
import Canon.Lemmas.GaussDiagram.ReadOff
import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Lemmas.Knot.GaussCircles

/-!
# Moves of Gauss diagrams in the two parts of the library

The successor form of a Gauss diagram has as many circles as the diagram, and renumberings and
the three moves of Gauss diagrams become isomorphisms and moves of the successor forms.

* `GaussDiagramB.numCircles_toSuccessor`
* `GaussDiagramB.isIso_toSuccessor`, `isFirstMove_toSuccessor`, `isSecondMove_toSuccessor`,
  `isThirdMove_toSuccessor`
* `GaussDiagramB.VirtualEquiv.toSuccessor`: virtually equivalent diagrams have virtually
  equivalent successor forms.
-/

namespace GaussDiagramB

variable {n : ℕ}

section Circles

variable (G : GaussDiagramB n)

/-- An end on a circle can be put first in the word of the circle. -/
theorem exists_circle_eq_cons_nodup {i : Fin n} {x : Fin G.arrows × Bool} (hx : x ∈ G.circle i) :
    ∃ l : List (Fin G.arrows × Bool), G.circle i = ((x :: l : List _) : Cycle _) ∧
      (x :: l).Nodup := by
  obtain ⟨m, hm⟩ := exists_list_eq_cycle (G.circle i)
  have hx' : x ∈ m := by rw [hm] at hx; exact Cycle.mem_coe_iff.1 hx
  have hnd : m.Nodup := by have := G.nodup i; rw [hm] at this; exact this
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx'
  have hr : (s ++ x :: t) ~r (x :: (t ++ s)) := by
    simpa using List.isRotated_append (l := s) (l' := x :: t)
  exact ⟨t ++ s, hm.trans (Cycle.coe_eq_coe.2 hr), hr.nodup_iff.1 hnd⟩

/-- The step along the circles, in any word of a circle. -/
theorem next_apply_eq_formPerm {i : Fin n} {m : List (Fin G.arrows × Bool)}
    (hm : G.circle i = (m : Cycle _)) (hnd : m.Nodup) {x : Fin G.arrows × Bool} (hx : x ∈ m) :
    G.next x = m.formPerm x := by
  classical
  choose out hout using fun j => exists_list_eq_cycle (G.circle j)
  have hc : ∀ j, G.circle j = ((if j = i then m else out j : List _) : Cycle _) := fun j => by
    split_ifs with h
    · rw [h, hm]
    · exact hout j
  have hx' : x ∈ (fun j => if j = i then m else out j) i := by simpa using hx
  rw [G.next_eq_list_next (ends := fun j => if j = i then m else out j) hc hx',
    List.formPerm_apply_mem_eq_next hnd x hx]
  congr 1
  simp

/-- Repeated steps along a circle run through its word. -/
theorem next_iterate_apply {i : Fin n} {x : Fin G.arrows × Bool}
    {l : List (Fin G.arrows × Bool)} (hl : G.circle i = ((x :: l : List _) : Cycle _))
    (hnd : (x :: l).Nodup) (k : ℕ) :
    G.next^[k] x = (x :: l)[k % (x :: l).length]'(Nat.mod_lt _ (by simp)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      G.next_apply_eq_formPerm hl hnd (List.getElem_mem _),
      List.formPerm_apply_getElem _ hnd]
    simp [Nat.add_mod]

/-- An end lies on one circle only. -/
theorem eq_of_mem_circle {x : Fin G.arrows × Bool} {i j : Fin n} (hi : x ∈ G.circle i)
    (hj : x ∈ G.circle j) : i = j := by
  obtain ⟨c, hc⟩ := G.mem_iff x
  rw [(hc i).1 hi, (hc j).1 hj]

/-- An injective renaming of a cyclic word carries the successor along. -/
theorem map_next_eq_formPerm {β : Type*} [DecidableEq β] (f : Fin G.arrows × Bool → β)
    (hf : Function.Injective f) {i : Fin n} {m : List β}
    (hm : (G.circle i).map f = (m : Cycle _)) {x : Fin G.arrows × Bool} (hx : x ∈ G.circle i) :
    f (G.next x) = m.formPerm (f x) := by
  obtain ⟨l, hl, hnd⟩ := G.exists_circle_eq_cons_nodup hx
  rw [hl, Cycle.map_coe, Cycle.coe_eq_coe] at hm
  have hndf : ((x :: l).map f).Nodup := hnd.map hf
  rw [← List.formPerm_eq_of_isRotated hndf hm]
  have h0 : (0 : ℕ) < (x :: l).length := by simp
  have e := List.formPerm_apply_getElem ((x :: l).map f) hndf 0 (by simp)
  simp only [List.getElem_map, List.getElem_cons_zero, List.length_map] at e
  rw [e, ← Function.iterate_one G.next, G.next_iterate_apply hl hnd 1]

/-- Steps of the successor form are the steps of the diagram. -/
theorem toSuccessor_iterate_next (x : Fin G.arrows × Bool) (k : ℕ) :
    G.toSuccessor.next^[k] (endFlip G.arrows x) = endFlip G.arrows (G.next^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact G.toSuccessor_next _

/-- The successor form has as many circles as the diagram. -/
theorem numCircles_toSuccessor : G.toSuccessor.numCircles = n := by
  classical
  choose comp hcomp using G.mem_iff
  have hmem : ∀ x, x ∈ G.circle (comp x) := fun x => (hcomp x _).2 rfl
  have hpos : ∀ i, (G.circle i).length ≠ 0 → ∃ x, x ∈ G.circle i := fun i h => by
    obtain ⟨m, hm⟩ := exists_list_eq_cycle (G.circle i)
    rcases m with _ | ⟨a, m⟩
    · exact absurd (by rw [hm]; rfl) h
    · exact ⟨a, by rw [hm]; exact Cycle.mem_coe_iff.2 List.mem_cons_self⟩
  have hne : ∀ x, (G.circle (comp x)).length ≠ 0 := fun x h => by
    obtain ⟨m, hm⟩ := exists_list_eq_cycle (G.circle (comp x))
    have hx := hmem x
    rw [hm] at h hx
    rw [Cycle.length_coe, List.length_eq_zero_iff] at h
    rw [h] at hx
    exact List.not_mem_nil hx
  have hrespect : ∀ a b, G.toSuccessor.circleSetoid a b →
      comp (endFlip G.arrows a) = comp (endFlip G.arrows b) := by
    intro a b h
    obtain ⟨k, hk⟩ := Canon.GaussDiagram.circleSetoid_iff.1 h
    obtain ⟨x, rfl⟩ := (endFlip G.arrows).surjective a
    rw [toSuccessor_iterate_next] at hk
    rw [← hk]
    simp only [endFlip_apply, Bool.not_not]
    clear hk h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (G.eq_of_mem_circle (G.next_mem_circle (hmem _)) (hmem _))
  let F : Quotient G.toSuccessor.circleSetoid → {i // (G.circle i).length ≠ 0} :=
    Quotient.lift (fun a => ⟨comp (endFlip G.arrows a), hne _⟩)
      fun a b h => Subtype.ext (hrespect a b h)
  have hF : Function.Bijective F := by
    constructor
    · intro q q' h
      induction q using Quotient.inductionOn with | _ a => ?_
      induction q' using Quotient.inductionOn with | _ b => ?_
      obtain ⟨x, rfl⟩ := (endFlip G.arrows).surjective a
      obtain ⟨y, rfl⟩ := (endFlip G.arrows).surjective b
      have h' : comp (endFlip G.arrows (endFlip G.arrows x)) =
          comp (endFlip G.arrows (endFlip G.arrows y)) := congrArg Subtype.val h
      have hxy : comp x = comp y := by simpa using h'
      obtain ⟨l, hl, hnd⟩ := G.exists_circle_eq_cons_nodup (hmem x)
      have hy : y ∈ x :: l := by
        have := hmem y
        rw [← hxy, hl] at this
        exact Cycle.mem_coe_iff.1 this
      obtain ⟨k, hk, hky⟩ := List.getElem_of_mem hy
      refine Quotient.sound (Canon.GaussDiagram.circleSetoid_iff.2 ⟨k, ?_⟩)
      refine (G.toSuccessor_iterate_next x k).trans (congrArg (endFlip G.arrows) ?_)
      rw [G.next_iterate_apply hl hnd k]
      simpa only [Nat.mod_eq_of_lt hk] using hky
    · rintro ⟨i, hi⟩
      obtain ⟨x, hx⟩ := hpos i hi
      refine ⟨Quotient.mk _ (endFlip G.arrows x), Subtype.ext ?_⟩
      show comp (endFlip G.arrows (endFlip G.arrows x)) = i
      simpa using ((hcomp x i).1 hx).symm
  rw [Canon.GaussDiagram.numCircles_eq_card_quotient, Nat.card_eq_of_bijective F hF,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  show _ + (Finset.univ.filter fun i => (G.circle i).length = 0).card = n
  rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

end Circles

/-- Renaming a cyclic word does not change its length. -/
theorem length_cycle_map {α β : Type*} (f : α → β) (c : Cycle α) :
    (c.map f).length = c.length := by
  obtain ⟨m, rfl⟩ := exists_list_eq_cycle c
  simp

/-- Renumbered diagrams have isomorphic successor forms. -/
theorem isIso_toSuccessor {G G' : GaussDiagramB n} (h : G.Iso G') :
    G.toSuccessor.IsIso G'.toSuccessor := by
  obtain ⟨ρ, σ, hc, hs⟩ := h
  refine ⟨?_, σ, fun a => by simp [toSuccessor, hs a], fun x => ?_⟩
  · show (Finset.univ.filter fun i => (G.circle i).length = 0).card =
      (Finset.univ.filter fun i => (G'.circle i).length = 0).card
    refine Finset.card_equiv ρ fun i => ?_
    simp [← hc i, length_cycle_map]
  · obtain ⟨y, rfl⟩ := (endFlip G.arrows).surjective x
    obtain ⟨i, hi⟩ := G.mem_iff y
    have hy : y ∈ G.circle i := (hi i).2 rfl
    obtain ⟨m, hm⟩ := exists_list_eq_cycle (G'.circle (ρ i))
    have hndm : m.Nodup := by have := G'.nodup (ρ i); rw [hm] at this; exact this
    have hf : Function.Injective (Prod.map σ id : Fin G.arrows × Bool → _) :=
      σ.injective.prodMap Function.injective_id
    have h1 := G.map_next_eq_formPerm _ hf ((hc i).trans hm) hy
    have hmem : Prod.map σ id y ∈ m := by
      rw [← Cycle.mem_coe_iff, ← hm, ← hc i]
      exact Cycle.mem_map.2 ⟨y, hy, rfl⟩
    rw [← G'.next_apply_eq_formPerm hm hndm hmem] at h1
    exact (G'.toSuccessor_next (Prod.map σ id y)).trans
      ((congrArg (endFlip G'.arrows) h1.symm).trans (congrArg (Prod.map σ id) (G.toSuccessor_next y)).symm)

/-- A diagram induced on some arrows has as successor form an erasure of the other arrows. -/
theorem isErasure_toSuccessor {G G' : GaussDiagramB n} {ι : Fin G.arrows → Fin G'.arrows}
    (h : IsSubdiagram G G' ι) (S : Finset (Fin G'.arrows))
    (hS : ∀ x, (∃ y, ι y = x) ↔ x ∉ S) : G'.toSuccessor.IsErasure G.toSuccessor S := by
  obtain ⟨hι, hc, hs⟩ := h
  refine ⟨G.numCircles_toSuccessor.trans G'.numCircles_toSuccessor.symm, ⟨ι, hι⟩, fun a => hS a,
    fun a => by simp [toSuccessor, hs a], fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (endFlip G.arrows).surjective x
  obtain ⟨i, hi⟩ := G.mem_iff y
  have hy : y ∈ G.circle i := (hi i).2 rfl
  set p : Fin G'.arrows × Bool → Bool := fun e => decide (∃ b, ι b = e.1) with hp
  set z : Fin G'.arrows × Bool := Prod.map ι id y with hz
  obtain ⟨m, hm⟩ := exists_list_eq_cycle (G'.circle i)
  have hfil : (G.circle i).map (Prod.map ι id) = ((m.filter p : List _) : Cycle _) := by
    rw [hc i, hm]; rfl
  have hzm : z ∈ G'.circle i := by
    have h' : z ∈ (G.circle i).map (Prod.map ι id) := Cycle.mem_map.2 ⟨y, hy, rfl⟩
    rw [hfil, Cycle.mem_coe_iff] at h'
    rw [hm, Cycle.mem_coe_iff]
    exact (List.mem_filter.1 h').1
  obtain ⟨l, hl, hnd⟩ := G'.exists_circle_eq_cons_nodup hzm
  have hpz : p z = true := decide_eq_true ⟨y.1, rfl⟩
  have hmap : (G.circle i).map (Prod.map ι id) = ((z :: l.filter p : List _) : Cycle _) := by
    rw [hc i, hl, ← List.filter_cons_of_pos hpz]
    rfl
  have hnd' : (z :: l.filter p).Nodup := by
    rw [← List.filter_cons_of_pos hpz]; exact hnd.filter _
  have hnext := G.map_next_eq_formPerm _ (hι.prodMap Function.injective_id) hmap hy
  have hgoal : ∃ k : ℕ, 0 < k ∧ G'.next^[k] z = (z :: l.filter p).formPerm z ∧
      ∀ j : ℕ, 0 < j → j < k → p (G'.next^[j] z) = false := by
    rcases hflt : l.filter p with _ | ⟨w, rest⟩
    · refine ⟨(z :: l).length, by simp, ?_, fun j hj hj' => ?_⟩
      · rw [G'.next_iterate_apply hl hnd]
        simp
      · rw [G'.next_iterate_apply hl hnd j]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        simp only [Nat.mod_eq_of_lt hj', List.getElem_cons_succ]
        exact Bool.eq_false_iff.2 (List.filter_eq_nil_iff.1 hflt _ (List.getElem_mem _))
    · obtain ⟨a, b, rfl, ha, -, -⟩ := List.filter_eq_cons_iff.1 hflt
      refine ⟨a.length + 1, by omega, ?_, fun j hj hj' => ?_⟩
      · rw [hflt] at hnd'
        rw [G'.next_iterate_apply hl hnd]
        have e : (a.length + 1) % (z :: (a ++ w :: b)).length = a.length + 1 :=
          Nat.mod_eq_of_lt (by simp)
        simp only [e, List.getElem_cons_succ]
        have e' := List.formPerm_apply_getElem (z :: w :: rest) hnd' 0 (by simp)
        simp only [List.getElem_cons_zero] at e'
        rw [e', List.getElem_append_right le_rfl]
        simp
      · rw [G'.next_iterate_apply hl hnd j]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        simp only [Nat.mod_eq_of_lt (show j + 1 < (z :: (a ++ w :: b)).length by simp; omega),
          List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega)]
        exact Bool.eq_false_iff.2 (ha _ (List.getElem_mem _))
  obtain ⟨k, hk, hk1, hk2⟩ := hgoal
  have hflip : ∀ u : Fin G.arrows × Bool, (Prod.map ι id (endFlip G.arrows u) : _ × Bool) =
      endFlip G'.arrows (Prod.map ι id u) := fun u => rfl
  refine ⟨k, hk, ?_, fun j hj hj' => ?_⟩
  · refine (G'.toSuccessor_iterate_next z k).trans ?_
    refine (congrArg (endFlip G'.arrows) (hk1.trans hnext.symm)).trans ?_
    exact (congrArg (Prod.map ι id) (G.toSuccessor_next y)).symm
  · show (G'.toSuccessor.next^[j] (endFlip G'.arrows z)).1 ∈ S
    rw [toSuccessor_iterate_next]
    have := hk2 j hj hj'
    rw [hp, decide_eq_false_iff_not, hS, not_not] at this
    exact this

/-- A first move gives a first move of the successor forms. -/
theorem isFirstMove_toSuccessor {G G' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega1Move G G') : G'.toSuccessor.IsFirstMove G.toSuccessor := by
  obtain ⟨a, ι, hr, hadj, hsub⟩ := h
  have he := isErasure_toSuccessor hsub {a} fun x => by simpa using hr x
  rcases hadj with h | h
  · exact ⟨a, true, (G'.toSuccessor_next (tail a)).trans (congrArg _ h), he⟩
  · exact ⟨a, false, (G'.toSuccessor_next (head a)).trans (congrArg _ h), he⟩

/-- A second move gives a second move of the successor forms. -/
theorem isSecondMove_toSuccessor {G G' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega2Move G G') : G'.toSuccessor.IsSecondMove G.toSuccessor := by
  obtain ⟨a, b, ι, hab, hr, hsign, ht, hh, hsub⟩ := h
  have he := isErasure_toSuccessor hsub {a, b} fun x => by simpa using hr x
  refine ⟨a, b, hab, fun h => ?_, ?_, ?_, he⟩
  · have h' : G'.sign a = 1 ↔ G'.sign b = 1 := by
      rw [← toSuccessor_isPositive, ← toSuccessor_isPositive]
      exact iff_of_eq (congrArg (· = true) h)
    rcases Int.units_eq_one_or (G'.sign a) with ha | ha <;>
      rcases Int.units_eq_one_or (G'.sign b) with hb | hb <;> simp [ha, hb] at h' hsign
  · exact ht.imp (fun h => (G'.toSuccessor_next (tail a)).trans (congrArg _ h))
      fun h => (G'.toSuccessor_next (tail b)).trans (congrArg _ h)
  · exact hh.imp (fun h => (G'.toSuccessor_next (head a)).trans (congrArg _ h))
      fun h => (G'.toSuccessor_next (head b)).trans (congrArg _ h)

/-- The exchange of the six ends of a triangle is an involution. -/
theorem triangleSwap_triangleSwap {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x : Fin m × Bool) : triangleSwap a b c (triangleSwap a b c x) = x := by
  obtain ⟨d, e⟩ := x
  simp only [triangleSwap, tail, head, Equiv.Perm.mul_apply]
  rcases eq_or_ne d a with rfl | hda <;> rcases eq_or_ne d b with rfl | hdb <;>
    rcases eq_or_ne d c with rfl | hdc <;> cases e <;>
    simp_all [Equiv.swap_apply_def, Prod.ext_iff, eq_comm]

/-- A diagram whose words are the renamed, exchanged words of `G` has as successor form the
successor form of `G` with the exchange of the triangle made. -/
theorem isIso_toSuccessor_triangle {G G' : GaussDiagramB n} {a b c : Fin G.arrows} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : Fin G.arrows ≃ Fin G'.arrows)
    (hc' : ∀ i, G'.circle i = (G.circle i).map (Prod.map σ id ∘ triangleSwap a b c))
    (hs : ∀ x, G'.sign (σ x) = G.sign x) :
    Canon.GaussDiagram.IsIso { G.toSuccessor with
      next := G.toSuccessor.triangleSwap a b c * G.toSuccessor.next *
        G.toSuccessor.triangleSwap a b c } G'.toSuccessor := by
  refine ⟨?_, σ, fun x => by simp [toSuccessor, hs], fun x => ?_⟩
  · show (Finset.univ.filter fun i => (G.circle i).length = 0).card =
      (Finset.univ.filter fun i => (G'.circle i).length = 0).card
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
    rw [hc' i, length_cycle_map]
  · obtain ⟨w, rfl⟩ := (endFlip G.arrows).surjective x
    set g := triangleSwap a b c with hg
    have hgg : ∀ v, g (g v) = v := triangleSwap_triangleSwap hab hac hbc
    have hswap : ∀ v, G.toSuccessor.triangleSwap a b c (endFlip G.arrows v) =
        endFlip G.arrows (g v) := fun v => by
      simp only [hg, Canon.GaussDiagram.triangleSwap, triangleSwap, Equiv.Perm.mul_apply,
        (endFlip G.arrows).injective.map_swap]
      rfl
    obtain ⟨i, hi⟩ := G.mem_iff (g w)
    have hy : g w ∈ G.circle i := (hi i).2 rfl
    obtain ⟨m, hm⟩ := exists_list_eq_cycle (G'.circle i)
    have hndm : m.Nodup := by have := G'.nodup i; rw [hm] at this; exact this
    have hf : Function.Injective (Prod.map σ id ∘ g : Fin G.arrows × Bool → _) :=
      (σ.injective.prodMap Function.injective_id).comp g.injective
    have h1 := G.map_next_eq_formPerm _ hf ((hc' i).symm.trans hm) hy
    have hmem : (Prod.map σ id ∘ g) (g w) ∈ m := by
      rw [← Cycle.mem_coe_iff, ← hm, hc' i]
      exact Cycle.mem_map.2 ⟨g w, hy, rfl⟩
    rw [← G'.next_apply_eq_formPerm hm hndm hmem] at h1
    simp only [Function.comp_apply, hgg] at h1
    show G'.toSuccessor.next (endFlip G'.arrows (Prod.map σ id w)) =
      Prod.map σ id ((G.toSuccessor.triangleSwap a b c * G.toSuccessor.next *
        G.toSuccessor.triangleSwap a b c) (endFlip G.arrows w))
    rw [toSuccessor_next, ← h1, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hswap,
      toSuccessor_next, hswap]
    rfl

/-- A third move gives a third move of the successor forms. -/
theorem isThirdMove_toSuccessor {G G' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move G G') : G.toSuccessor.IsThirdMove G'.toSuccessor := by
  obtain ⟨a, b, c, o, σ, hab, hac, hbc, hT, hM, hB, hc', hs⟩ := h
  have key : ∀ (u : ℤˣ) (x y : Fin G.arrows × Bool), G.Follows u x y →
      if decide (u = 1) then G.toSuccessor.next (endFlip _ x) = endFlip _ y
      else G.toSuccessor.next (endFlip _ y) = endFlip _ x := by
    intro u x y hf
    rcases hf with ⟨hu, h⟩ | ⟨hu, h⟩
    · rw [hu]; exact (G.toSuccessor_next x).trans (congrArg _ h)
    · rw [hu]; exact (G.toSuccessor_next y).trans (congrArg _ h)
  refine ⟨a, b, c, hab, hbc, hac, decide (o * G.sign a * G.sign c = 1),
    decide (o * G.sign a * G.sign b = 1), decide (o = 1), key _ _ _ hT, key _ _ _ hM,
    key _ _ _ hB, ?_, ?_, ?_⟩
  · rcases Int.units_eq_one_or o with ho | ho <;>
      rcases Int.units_eq_one_or (G.sign a) with h1 | h1 <;>
      rcases Int.units_eq_one_or (G.sign b) with h2 | h2 <;> simp [ho, h1, h2]
  · rcases Int.units_eq_one_or o with ho | ho <;>
      rcases Int.units_eq_one_or (G.sign a) with h1 | h1 <;>
      rcases Int.units_eq_one_or (G.sign b) with h2 | h2 <;>
      rcases Int.units_eq_one_or (G.sign c) with h3 | h3 <;> simp [ho, h1, h2, h3]
  · exact isIso_toSuccessor_triangle hab hac hbc σ hc' hs

/-- Virtually equivalent Gauss diagrams have virtually equivalent successor forms. -/
theorem VirtualEquiv.toSuccessor {G G' : GaussDiagramB n} (h : G.VirtualEquiv G') :
    G.toSuccessor.IsVirtuallyEquivalent G'.toSuccessor := by
  induction h with
  | rel A B h =>
    rcases h with h | h | h | h
    · exact .rel _ _ (Or.inl (isIso_toSuccessor h))
    · exact .symm _ _ (.rel _ _ (Or.inr (Or.inl (isFirstMove_toSuccessor h))))
    · exact .symm _ _ (.rel _ _ (Or.inr (Or.inr (Or.inl (isSecondMove_toSuccessor h)))))
    · exact .rel _ _ (Or.inr (Or.inr (Or.inr (isThirdMove_toSuccessor h))))
  | refl A => exact .refl _
  | symm A B _ ih => exact .symm _ _ ih
  | trans A B C _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end GaussDiagramB
