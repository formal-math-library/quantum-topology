import Canon.Bridge.Proofs.Virtual.GaussMoves
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Gauss
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# From successor maps back to cyclic words

Every Gauss diagram given by a successor map on `n` circles is the successor form of a diagram on
`n` numbered circles, and two of these are virtually equivalent as soon as their successor forms
are.

* `GaussDiagramB.exists_toSuccessor_eq`
* `GaussDiagramB.iso_of_isIso_toSuccessor`
* `GaussDiagramB.virtualEquiv_of_toSuccessor`
-/

open Function

namespace Canon.GaussDiagram

variable {G H H' : GaussDiagram}

/-- Two results of erasing the same arrows differ by a renumbering. -/
theorem isIso_of_isErasure {S : Finset (Fin G.numArrows)} (h : G.IsErasure H S)
    (h' : G.IsErasure H' S) : H.IsIso H' := by
  obtain ⟨e, hr, hs, hn, hc⟩ := (isErasure_iff S).1 h
  obtain ⟨e', hr', hs', hn', hc'⟩ := (isErasure_iff S).1 h'
  have hinj : ∀ {m} {f : Fin m → Fin G.numArrows}, Injective (Prod.map f (id : Bool → Bool)) →
      Injective f := fun {m} {f} hf a b hab =>
    congrArg Prod.fst (hf (a₁ := (a, true)) (a₂ := (b, true)) (Prod.ext hab rfl))
  have hrange : Set.range e = Set.range e' := Set.ext fun a => (hr a).trans (hr' a).symm
  let σ : Fin H.numArrows ≃ Fin H'.numArrows :=
    (Equiv.ofInjective e (hinj hn.injective)).trans
      ((Equiv.setCongr hrange).trans (Equiv.ofInjective e' (hinj hn'.injective)).symm)
  have hσ : ∀ a, e' (σ a) = e a := fun a => by
    simp [σ, Equiv.apply_ofInjective_symm]
  let τ : Fin H.numArrows × Bool ≃ Fin H'.numArrows × Bool := σ.prodCongr (Equiv.refl Bool)
  have hτ : Prod.map e' id ∘ τ = Prod.map e id := funext fun x => Prod.ext (hσ x.1) rfl
  have hnext : H.next = (τ.trans H'.next).trans τ.symm := hn.unique (hτ ▸ hn'.reindex τ)
  have hnx : ∀ x, H'.next (τ x) = τ (H.next x) := fun x => by simp [hnext]
  refine ⟨?_, σ, fun a => by rw [hs', hσ, hs], hnx⟩
  have hcirc := numCircles_congr (G := { H with numEmptyCircles := H'.numEmptyCircles }) (G' := H')
    τ hnx rfl
  rw [hc'] at hcirc
  simp only [numCircles] at hc hcirc
  omega

end Canon.GaussDiagram

namespace GaussDiagramB

variable {n : ℕ}

/-- A circle that carries an arrow end has one in its word. -/
theorem exists_mem_of_length_ne_zero {α : Type*} {c : Cycle α} (h : c.length ≠ 0) :
    ∃ x, x ∈ c := by
  obtain ⟨m, rfl⟩ := exists_list_eq_cycle c
  rcases m with _ | ⟨a, m⟩
  · simp at h
  · exact ⟨a, Cycle.mem_coe_iff.2 List.mem_cons_self⟩

/-- A circle without arrow ends has the empty word. -/
theorem eq_nil_of_length_eq_zero {α : Type*} {c : Cycle α} (h : c.length = 0) : c = Cycle.nil := by
  obtain ⟨m, rfl⟩ := exists_list_eq_cycle c
  rw [Cycle.length_coe, List.length_eq_zero_iff] at h
  rw [h]
  rfl

/-- An end comes back to itself exactly after multiples of the length of its word. -/
theorem next_iterate_eq_self_iff (G : GaussDiagramB n) {i : Fin n} {x : Fin G.arrows × Bool}
    {l : List (Fin G.arrows × Bool)} (hl : G.circle i = ((x :: l : List _) : Cycle _))
    (hnd : (x :: l).Nodup) (k : ℕ) : G.next^[k] x = x ↔ (x :: l).length ∣ k := by
  rw [G.next_iterate_apply hl hnd k, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    exact (hnd.getElem_inj_iff (hj := by simp)).1 (h.trans (List.getElem_cons_zero ..).symm)
  · intro h
    simp only [h, List.getElem_cons_zero]

/-- A renaming of the ends that respects the steps respects the words of the circles. -/
theorem circle_eq_map_of_next {G G' : GaussDiagramB n}
    (f : Fin G.arrows × Bool ≃ Fin G'.arrows × Bool) (hf : ∀ y, G'.next (f y) = f (G.next y))
    {i j : Fin n} {y : Fin G.arrows × Bool} (hy : y ∈ G.circle i) (hy' : f y ∈ G'.circle j) :
    G'.circle j = (G.circle i).map f := by
  obtain ⟨l, hl, hnd⟩ := G.exists_circle_eq_cons_nodup hy
  obtain ⟨l', hl', hnd'⟩ := G'.exists_circle_eq_cons_nodup hy'
  have hit : ∀ k, G'.next^[k] (f y) = f (G.next^[k] y) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hf]
  have hper : ∀ k, (y :: l).length ∣ k ↔ (f y :: l').length ∣ k := fun k => by
    rw [← G.next_iterate_eq_self_iff hl hnd, ← G'.next_iterate_eq_self_iff hl' hnd', hit,
      f.injective.eq_iff]
  have hlen : (f y :: l').length = (y :: l).length :=
    Nat.dvd_antisymm ((hper _).1 dvd_rfl) ((hper _).2 dvd_rfl)
  have hlist : f y :: l' = (y :: l).map f := by
    refine List.ext_getElem (by simpa using hlen) fun k hk hk' => ?_
    have hk0 : k < (y :: l).length := hlen ▸ hk
    have h1 := G.next_iterate_apply hl hnd k
    have h2 := G'.next_iterate_apply hl' hnd' k
    simp only [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk0] at h1 h2
    rw [List.getElem_map, ← h1, ← h2, hit]
  rw [hl', hlist, hl, Cycle.map_coe]

/-- Diagrams with isomorphic successor forms differ by a renumbering. -/
theorem iso_of_isIso_toSuccessor {G G' : GaussDiagramB n}
    (h : G.toSuccessor.IsIso G'.toSuccessor) : G.Iso G' := by
  classical
  obtain ⟨-, e, hpos, hn⟩ := h
  have hsign : ∀ a, G.sign a = G'.sign (e a) := fun a => by
    have := hpos a
    rcases Int.units_eq_one_or (G.sign a) with h1 | h1 <;>
      rcases Int.units_eq_one_or (G'.sign (e a)) with h2 | h2 <;>
      simp [toSuccessor, h1, h2] at this ⊢
  let f : Fin G.arrows × Bool ≃ Fin G'.arrows × Bool := e.prodCongr (Equiv.refl Bool)
  have hf : ∀ y, G'.next (f y) = f (G.next y) := fun y => by
    refine (endFlip G'.arrows).injective ?_
    refine (G'.toSuccessor_next (f y)).symm.trans ?_
    exact (hn (endFlip G.arrows y)).trans (congrArg (Prod.map e id) (G.toSuccessor_next y))
  choose c hc using G'.mem_iff
  choose y hy using fun i : {i // (G.circle i).length ≠ 0} => exists_mem_of_length_ne_zero i.2
  have hmap : ∀ i, G'.circle (c (f (y i))) = (G.circle i).map f := fun i =>
    circle_eq_map_of_next f hf (hy i) ((hc _ _).2 rfl)
  let F : {i // (G.circle i).length ≠ 0} → {j // (G'.circle j).length ≠ 0} := fun i =>
    ⟨c (f (y i)), by rw [hmap, length_cycle_map]; exact i.2⟩
  have hF : Bijective F := by
    constructor
    · intro i i' h
      have h' : c (f (y i)) = c (f (y i')) := congrArg Subtype.val h
      have hm : f (y i) ∈ (G.circle i').map f := by
        rw [← hmap i', ← h']
        exact (hc _ _).2 rfl
      obtain ⟨z, hz, hzy⟩ := Cycle.mem_map.1 hm
      exact Subtype.ext (G.eq_of_mem_circle (hy i) (f.injective hzy ▸ hz))
    · rintro ⟨j, hj⟩
      obtain ⟨z, hz⟩ := exists_mem_of_length_ne_zero hj
      obtain ⟨x, rfl⟩ := f.surjective z
      obtain ⟨i, hi⟩ := G.mem_iff x
      have hx : x ∈ G.circle i := (hi i).2 rfl
      have hi0 : (G.circle i).length ≠ 0 := fun h0 => by
        rw [eq_nil_of_length_eq_zero h0] at hx
        exact Cycle.notMem_nil _ hx
      refine ⟨⟨i, hi0⟩, Subtype.ext (G'.eq_of_mem_circle (x := f x) ?_ hz)⟩
      show f x ∈ G'.circle (c (f (y ⟨i, hi0⟩)))
      rw [hmap]
      exact Cycle.mem_map.2 ⟨x, hx, rfl⟩
  have hcard : Fintype.card {i // ¬(G.circle i).length ≠ 0} =
      Fintype.card {j // ¬(G'.circle j).length ≠ 0} :=
    Fintype.card_compl_eq_card_compl _ _ (Fintype.card_of_bijective hF)
  let ρ : Equiv.Perm (Fin n) :=
    (Equiv.ofBijective F hF).subtypeCongr (Fintype.equivOfCardEq hcard)
  refine ⟨ρ, e, fun i => ?_, hsign⟩
  by_cases hi : (G.circle i).length ≠ 0
  · have : ρ i = F ⟨i, hi⟩ := by simp [ρ, Equiv.subtypeCongr, hi]
    rw [this]
    exact (hmap ⟨i, hi⟩).symm
  · have : ρ i = Fintype.equivOfCardEq hcard ⟨i, hi⟩ := by simp [ρ, Equiv.subtypeCongr, hi]
    rw [this, eq_nil_of_length_eq_zero (not_not.1 hi),
      eq_nil_of_length_eq_zero (not_not.1 (Fintype.equivOfCardEq hcard ⟨i, hi⟩).2)]
    rfl

/-- A diagram induces one on the arrows outside any given set. -/
theorem exists_isSubdiagram (G : GaussDiagramB n) (S : Finset (Fin G.arrows)) :
    ∃ (G₂ : GaussDiagramB n) (ι : Fin G₂.arrows → Fin G.arrows),
      (∀ x, (∃ y, ι y = x) ↔ x ∉ S) ∧ IsSubdiagram G₂ G ι := by
  classical
  let ι : Fin (Sᶜ).card → Fin G.arrows := fun a => ((Sᶜ).equivFin.symm a : Fin G.arrows)
  have hι : Injective ι := fun a b h => (Sᶜ).equivFin.symm.injective (Subtype.ext h)
  have hr : ∀ x, (∃ y, ι y = x) ↔ x ∉ S := fun x => by
    refine ⟨?_, fun h => ⟨(Sᶜ).equivFin ⟨x, Finset.mem_compl.2 h⟩, by simp [ι]⟩⟩
    rintro ⟨y, rfl⟩
    exact Finset.mem_compl.1 ((Sᶜ).equivFin.symm y).2
  let p : Fin G.arrows × Bool → Bool := fun e => decide (∃ b, ι b = e.1)
  have hF : Injective (Prod.map ι (id : Bool → Bool)) := hι.prodMap injective_id
  choose m hm using fun i => exists_list_eq_cycle (G.circle i)
  have hpre : ∀ i, ∃ w : List (Fin (Sᶜ).card × Bool), w.map (Prod.map ι id) = (m i).filter p := by
    intro i
    refine Set.mem_range.1 ?_
    rw [Set.range_list_map]
    intro x hx
    obtain ⟨b, hb⟩ := of_decide_eq_true (List.mem_filter.1 hx).2
    exact ⟨(b, x.2), Prod.ext hb rfl⟩
  choose w hw using hpre
  have hmem : ∀ e i, e ∈ w i ↔ Prod.map ι id e ∈ G.circle i := fun e i => by
    rw [← List.mem_map_of_injective hF, hw, hm, Cycle.mem_coe_iff, List.mem_filter]
    simp [p]
  let G₂ : GaussDiagramB n :=
    { arrows := (Sᶜ).card
      circle := fun i => (w i : Cycle _)
      nodup := fun i => by
        have h := G.nodup i
        rw [hm] at h
        exact List.Nodup.of_map (Prod.map ι id) (hw i ▸ h.filter _)
      mem_iff := fun e => by
        obtain ⟨i, hi⟩ := G.mem_iff (Prod.map ι id e)
        exact ⟨i, fun j => Cycle.mem_coe_iff.trans ((hmem e j).trans (hi j))⟩
      sign := fun a => G.sign (ι a) }
  refine ⟨G₂, ι, hr, hι, fun i => ?_, fun _ => rfl⟩
  show ((w i : Cycle _)).map (Prod.map ι id) = filterCycle p (G.circle i)
  rw [Cycle.map_coe, hw, hm]
  rfl

/-- Every diagram given by a successor map is the successor form of one on numbered circles. -/
theorem exists_toSuccessor_eq (H : Canon.GaussDiagram) (h : H.numCircles = n) :
    ∃ G : GaussDiagramB n, G.toSuccessor = H := by
  classical
  rw [Canon.GaussDiagram.numCircles_eq_card_quotient] at h
  obtain ⟨k, ⟨ε⟩⟩ := Finite.exists_equiv_fin (Quotient H.circleSetoid)
  rw [Nat.card_congr ε, Nat.card_fin] at h
  let r : Fin k → Fin H.numArrows × Bool := fun q => (ε.symm q).out
  let P : Fin k → ℕ := fun q => minimalPeriod H.next (r q)
  have hP : ∀ q, 0 < P q := fun q =>
    minimalPeriod_pos_of_mem_periodicPts ⟨orderOf H.next, orderOf_pos _, by
      rw [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  let w : Fin k → List (Fin H.numArrows × Bool) := fun q =>
    (List.range (P q)).map fun j => endFlip H.numArrows (H.next^[j] (r q))
  have hnd : ∀ q, (w q).Nodup := fun q =>
    List.nodup_range.map_on fun i hi j hj hij => iterate_injOn_Iio_minimalPeriod
      (List.mem_range.1 hi) (List.mem_range.1 hj) ((endFlip _).injective hij)
  have hmem : ∀ z q, endFlip H.numArrows z ∈ w q ↔ ε (Quotient.mk _ z) = q := by
    intro z q
    simp only [w, List.mem_map, List.mem_range, (endFlip H.numArrows).injective.eq_iff]
    rw [← ε.eq_symm_apply, ← Quotient.out_eq (ε.symm q), eq_comm (a := Quotient.mk _ z)]
    refine ⟨fun ⟨j, _, hj⟩ => Quotient.sound (Canon.GaussDiagram.circleSetoid_iff.2 ⟨j, hj⟩),
      fun hq => ?_⟩
    obtain ⟨j, hj⟩ := Canon.GaussDiagram.circleSetoid_iff.1 (Quotient.exact hq)
    exact ⟨j % P q, Nat.mod_lt _ (hP q), iterate_mod_minimalPeriod_eq.trans hj⟩
  let C : Fin n → Cycle (Fin H.numArrows × Bool) := fun i =>
    if hi : (i : ℕ) < k then (w ⟨i, hi⟩ : Cycle _) else Cycle.nil
  let G : GaussDiagramB n :=
    { arrows := H.numArrows
      circle := C
      nodup := fun i => by
        by_cases hi : (i : ℕ) < k
        · simp only [C, dif_pos hi]
          exact hnd _
        · simp [C, dif_neg hi]
      mem_iff := fun e => by
        obtain ⟨z, rfl⟩ := (endFlip H.numArrows).surjective e
        refine ⟨(ε (Quotient.mk _ z)).castLE (by omega), fun j => ?_⟩
        by_cases hj : (j : ℕ) < k
        · simp only [C, dif_pos hj, Cycle.mem_coe_iff, hmem]
          simp [Fin.ext_iff, eq_comm]
        · simp only [C, dif_neg hj]
          refine iff_of_false (Cycle.notMem_nil _) fun hji => hj ?_
          simp [hji]
      sign := fun a => if H.isPositive a then 1 else -1 }
  have hnext : ∀ z, G.next (endFlip H.numArrows z) = endFlip H.numArrows (H.next z) := by
    intro z
    set q := ε (Quotient.mk _ z) with hq
    have hz : endFlip H.numArrows z ∈ w q := (hmem z q).2 rfl
    have hci : G.circle (q.castLE (by omega)) = (w q : Cycle _) := by simp [G, C]
    refine (G.next_apply_eq_formPerm hci (hnd q) hz).trans ?_
    obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hz
    have hj' : j < P q := by simpa [w] using hj
    rw [← hjz, List.formPerm_apply_getElem _ (hnd q)]
    have hzj : H.next^[j] (r q) = z := (endFlip _).injective (by simpa [w] using hjz)
    simp only [w, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply', hzj]
  refine ⟨G, ?_⟩
  obtain ⟨a, ne, nx, pos⟩ := H
  show Canon.GaussDiagram.mk _ _ _ _ = _
  congr 1
  · have hfil : (Finset.univ.filter fun i => (G.circle i).length = 0) =
        Finset.univ.filter fun i : Fin n => ¬(i : ℕ) < k := by
      refine Finset.filter_congr fun i _ => ?_
      by_cases hi : (i : ℕ) < k
      · have := (hP ⟨i, hi⟩).ne'
        simp [G, C, hi, w, this]
      · simp [G, C, hi]
    rw [hfil, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin]
    dsimp only at h ⊢
    omega
  · refine Equiv.ext fun z => ?_
    show endFlip _ (G.next (endFlip _ z)) = nx z
    exact (congrArg (endFlip _) (hnext z)).trans ((endFlip a).symm_apply_apply (nx z))
  · funext x
    cases hx : pos x <;> simp [G, hx]

/-- An erasure of a successor form comes from an induced diagram, up to renumbering. -/
theorem exists_subdiagram_iso {G G' : GaussDiagramB n} {S : Finset (Fin G.arrows)}
    (h : G.toSuccessor.IsErasure G'.toSuccessor S) :
    ∃ (G₂ : GaussDiagramB n) (ι : Fin G₂.arrows → Fin G.arrows),
      (∀ x, (∃ y, ι y = x) ↔ x ∉ S) ∧ IsSubdiagram G₂ G ι ∧ G₂.Iso G' := by
  obtain ⟨G₂, ι, hr, hsub⟩ := G.exists_isSubdiagram S
  exact ⟨G₂, ι, hr, hsub, iso_of_isIso_toSuccessor
    (Canon.GaussDiagram.isIso_of_isErasure (isErasure_toSuccessor hsub S hr) h)⟩

/-- A step between successor forms joins the diagrams. -/
theorem virtualEquiv_of_virtualStep {G G' : GaussDiagramB n}
    (h : G.toSuccessor.VirtualStep G'.toSuccessor) : G.VirtualEquiv G' := by
  have hsucc : ∀ (x y : Fin G.arrows × Bool),
      G.toSuccessor.next (endFlip _ x) = endFlip _ y → G.next x = y := fun x y hxy =>
    (endFlip G.arrows).injective ((G.toSuccessor_next x).symm.trans hxy)
  rcases h with h | ⟨a, b, hab, he⟩ | ⟨a, a', hne, hsg, ht, hh, he⟩ | h
  · exact .rel _ _ (Or.inl (iso_of_isIso_toSuccessor h))
  · obtain ⟨G₂, ι, hr, hsub, hiso⟩ := exists_subdiagram_iso he
    have hadj : G.Adjacent (tail a) (head a) := by
      cases b
      · exact Or.inr (hsucc (head a) (tail a) hab)
      · exact Or.inl (hsucc (tail a) (head a) hab)
    exact .trans _ G₂ _ (.symm _ _ (.rel _ _ (Or.inr (Or.inl
      ⟨a, ι, fun x => by simpa using hr x, hadj, hsub⟩)))) (.rel _ _ (Or.inl hiso))
  · obtain ⟨G₂, ι, hr, hsub, hiso⟩ := exists_subdiagram_iso he
    have hsign : G.sign a * G.sign a' = -1 := by
      rcases Int.units_eq_one_or (G.sign a) with h1 | h1 <;>
        rcases Int.units_eq_one_or (G.sign a') with h2 | h2 <;>
        simp [h1, h2] at hsg ⊢
    exact .trans _ G₂ _ (.symm _ _ (.rel _ _ (Or.inr (Or.inr (Or.inl
      ⟨a, a', ι, hne, fun x => by simpa using hr x, hsign,
        ht.imp (hsucc (tail a) (tail a')) (hsucc (tail a') (tail a)),
        hh.imp (hsucc (head a) (head a')) (hsucc (head a') (head a)), hsub⟩)))))
      (.rel _ _ (Or.inl hiso))
  · obtain ⟨a, b, c, hab, hbc, hac, oT, oM, oB, hT, hM, hB, h1, h2, hiso⟩ := h
    set o : ℤˣ := if oB then 1 else -1 with ho
    have hfol : ∀ (d : Bool) (u : ℤˣ) (x y : Fin G.arrows × Bool), u = (if d then 1 else -1) →
        (if d then G.toSuccessor.next (endFlip _ x) = endFlip _ y
          else G.toSuccessor.next (endFlip _ y) = endFlip _ x) → G.Follows u x y := by
      rintro (_ | _) u x y rfl hd
      · exact Or.inr ⟨by simp, hsucc y x hd⟩
      · exact Or.inl ⟨by simp, hsucc x y hd⟩
    have hu : o * G.sign a * G.sign c = (if oT then 1 else -1) ∧
        o * G.sign a * G.sign b = (if oM then 1 else -1) := by
      rcases Int.units_eq_one_or (G.sign a) with ha | ha <;>
        rcases Int.units_eq_one_or (G.sign b) with hb | hb <;>
        rcases Int.units_eq_one_or (G.sign c) with hc | hc <;>
        cases oT <;> cases oM <;> cases oB <;> simp [o, ha, hb, hc] at h1 h2 ⊢
    let g := triangleSwap a b c
    have hgg : ∀ v, g (g v) = v := triangleSwap_triangleSwap hab hac hbc
    let G₃ : GaussDiagramB n :=
      { arrows := G.arrows
        circle := fun i => (G.circle i).map g
        nodup := fun i => by
          obtain ⟨m, hm⟩ := exists_list_eq_cycle (G.circle i)
          have h := G.nodup i
          rw [hm] at h ⊢
          exact h.map g.injective
        mem_iff := fun e => by
          obtain ⟨i, hi⟩ := G.mem_iff (g e)
          refine ⟨i, fun j => Cycle.mem_map.trans ⟨?_, fun hj => ⟨g e, (hi j).2 hj, hgg e⟩⟩⟩
          rintro ⟨v, hv, rfl⟩
          exact (hi j).1 ((hgg v).symm ▸ hv)
        sign := G.sign }
    have hid : (Prod.map (Equiv.refl (Fin G.arrows)) (id : Bool → Bool) ∘ g) = g := rfl
    have hc' : ∀ i, G₃.circle i = (G.circle i).map
        (Prod.map (Equiv.refl (Fin G.arrows)) id ∘ triangleSwap a b c) := fun i => by rw [hid]
    have hmove : VirtualEquiv.IsOmega3Move G G₃ :=
      ⟨a, b, c, o, Equiv.refl _, hab, hac, hbc, hfol oT _ _ _ hu.1 hT, hfol oM _ _ _ hu.2 hM,
        hfol oB _ _ _ ho hB, hc', fun _ => rfl⟩
    have hiso' := (isIso_toSuccessor_triangle (G' := G₃) hab hac hbc (Equiv.refl _) hc'
      fun _ => rfl).symm
    obtain ⟨he, s, hs, hn⟩ := hiso'
    obtain ⟨he', s', hs', hn'⟩ := hiso
    refine .trans _ G₃ _ (.rel _ _ (Or.inr (Or.inr (Or.inr hmove))))
      (.rel _ _ (Or.inl (iso_of_isIso_toSuccessor ⟨he.trans he', s.trans s', fun x => ?_,
        fun x => ?_⟩)))
    · exact (hs' (s x)).trans (hs x)
    · exact (hn' (Prod.map s id x)).trans (congrArg (Prod.map s' id) (hn x))

/-- Diagrams with virtually equivalent successor forms are virtually equivalent. -/
theorem virtualEquiv_of_toSuccessor {G G' : GaussDiagramB n}
    (h : G.toSuccessor.IsVirtuallyEquivalent G'.toSuccessor) : G.VirtualEquiv G' := by
  suffices ∀ A B, Canon.GaussDiagram.IsVirtuallyEquivalent A B →
      ∀ G G' : GaussDiagramB n, G.toSuccessor = A → G'.toSuccessor = B → G.VirtualEquiv G' from
    this _ _ h G G' rfl rfl
  intro A B hAB
  induction hAB with
  | rel A B hr =>
    rintro G G' rfl rfl
    exact virtualEquiv_of_virtualStep hr
  | refl A =>
    intro G G' hG hG'
    refine .rel _ _ (Or.inl (iso_of_isIso_toSuccessor ?_))
    rw [hG, hG']
    exact A.isIso_refl
  | symm A B _ ih => exact fun G G' hG hG' => .symm _ _ (ih G' G hG' hG)
  | trans A M B hAM _ ih₁ ih₂ =>
    intro G G' hG hG'
    obtain ⟨K, hK⟩ := exists_toSuccessor_eq M
      ((Canon.GaussDiagram.IsVirtuallyEquivalent.numCircles_eq hAM).symm.trans
        (hG ▸ G.numCircles_toSuccessor))
    exact .trans _ _ _ (ih₁ G K hG hK) (ih₂ K G' hK hG')

end GaussDiagramB
