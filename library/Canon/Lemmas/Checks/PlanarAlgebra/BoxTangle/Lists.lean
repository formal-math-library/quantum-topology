import Canon.Lemmas.Checks.PlanarAlgebra.LabelledTangle

/-!
# Lists of slices between two edges

A labelled tangle with `a` end points on its upper edge and `b` on its lower edge is a list of
slices `w`, read downwards. Read upwards, with the lower strings of every box led up on its right,
it is a list `up w` from `b` strands to `a`. The isotopies of both kinds of lists are the same.

## Main results

* `Checks.LabelledTangle.exists_equiv_isoIn_up`: lists that give one labelled tangle are isotopic
  when they are read upwards.
* `Checks.LabelledTangle.exists_isoIn_up_of_valid`: all lists between the two edges arise in this
  way.
-/

universe u

open ShadedPlanar FurtherNotions.PlanarIsotopy

namespace Checks.LabelledTangle

/-! ### Names and labels of boxes -/

section Names

variable {ι κ : Type} {L : ℕ → Type u} {f : ι → Sigma L} {f' : κ → Sigma L} {x : List (Slice ι)}
  {y : List (Slice κ)}

/-- The labels of the boxes can be read off from the list of slices. -/
theorem map_discs (f : ι → Sigma L) (x : List (Slice ι)) :
    (discs x).map f = (label f x).filterMap fun g => g.2.getRight? := by
  induction x with
  | nil => rfl
  | cons g x ih =>
    rw [discs_cons, List.map_append, ih, label_cons, List.filterMap_cons]
    cases g <;> rfl

/-- Two complete lists of names that carry the same labels differ by a bijection. -/
theorem exists_equiv_of_map_eq {l : List ι} {l' : List κ} (hl : l.Nodup) (hl' : l'.Nodup)
    (h : ∀ i, i ∈ l) (h' : ∀ i, i ∈ l') (hf : l.map f = l'.map f') :
    ∃ τ : ι ≃ κ, l.map τ = l' ∧ f = f' ∘ τ := by
  classical
  have hn : l.length = l'.length := by simpa using congrArg List.length hf
  let e := hl.getEquivOfForallMemList l h
  let e' := hl'.getEquivOfForallMemList l' h'
  have he : ∀ t (ht : t < l.length),
      (e.symm.trans ((finCongr hn).trans e')) l[t] = l'[t] := fun t ht => by
    have h1 : e.symm l[t] = ⟨t, ht⟩ := e.symm_apply_eq.2 rfl
    simp only [Equiv.trans_apply, h1]
    rfl
  refine ⟨e.symm.trans ((finCongr hn).trans e'), ?_, ?_⟩
  · exact List.ext_getElem (by simpa using hn) fun t h1 h2 => by
      rw [List.getElem_map]
      exact he t _
  · funext i
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (h i)
    rw [Function.comp_apply, he]
    have h1 := List.getElem_of_eq hf (i := t) (by simpa using ht)
    simpa using h1

/-- A list of slices with labels determines the list with names. -/
theorem map_eq_of_label_eq {τ : ι → κ} (h : label f x = label f' y)
    (hτ : (discs x).map τ = discs y) : x.map (Slice.map τ) = y := by
  induction x generalizing y with
  | nil => exact (List.map_eq_nil_iff.1 h.symm).symm
  | cons g x ih =>
    obtain ⟨k, y, rfl, hg, hy⟩ := List.map_eq_cons_iff.1 h.symm
    rw [discs_cons, discs_cons] at hτ
    cases g with
    | min p => cases k <;> cases hg; exact congrArg (_ :: ·) (ih hy.symm hτ)
    | max p => cases k <;> cases hg; exact congrArg (_ :: ·) (ih hy.symm hτ)
    | disc p i =>
      cases k with
      | min q => cases hg
      | max q => cases hg
      | disc q j =>
        obtain rfl : q = p := congrArg Prod.fst hg
        obtain ⟨rfl, h1⟩ := List.cons.inj hτ
        exact congrArg (_ :: ·) (ih hy.symm h1)

/-- The labels of a list with renamed boxes. -/
theorem label_map_comp (τ : ι → κ) (x : List (Slice ι)) :
    label f' (x.map (Slice.map τ)) = label (f' ∘ τ) x := by
  rw [label, label, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  cases g <;> rfl

/-- A list with renamed boxes has the same labels. -/
theorem label_map (τ : ι ≃ κ) (y : List (Slice κ)) :
    label (f' ∘ τ) (y.map (Slice.map τ.symm)) = label f' y := by
  rw [label_map_comp, Function.comp_assoc, τ.self_comp_symm, Function.comp_id]

/-- Discs are renamed without moving them. -/
theorem shift_zero_comp_map (τ : ι → κ) : (fun g : Slice ι => (g.map τ).shift 0) = Slice.map τ := by
  funext g
  cases g <;> simp [Slice.shift, Slice.setPos, Slice.map, Slice.pos]

/-- The boxes of a list with renamed boxes. -/
theorem discs_map (τ : ι → κ) (x : List (Slice ι)) :
    discs (x.map (Slice.map τ)) = (discs x).map τ := by
  rw [← shift_zero_comp_map, ShadedPlanar.discs_map_shift]

/-- A list with renamed boxes is read upwards. -/
theorem up_map {X : ι → ShadedPlanar.Colour} {X' : κ → ShadedPlanar.Colour} {τ : ι → κ}
    (hX : ∀ i, X' (τ i) = X i) (x : List (Slice ι)) :
    (up X x).map (Slice.map τ) = up X' (x.map (Slice.map τ)) := by
  have h1 : ∀ p n, (maxes p n).map (Slice.map τ) = maxes p n := fun p n => by
    simp [maxes, Slice.map]
  induction x with
  | nil => rfl
  | cons g x ih =>
    rw [up_cons, List.map_append, ih, List.map_cons, up_cons]
    refine congrArg _ ?_
    cases g with
    | min p => rfl
    | max p => rfl
    | disc p i =>
      show Slice.disc p (τ i) :: List.map _ _ = Slice.disc p (τ i) :: _
      rw [h1, hX]

/-- The picture of a list with renamed boxes. -/
theorem draw_map {X : ι → ShadedPlanar.Colour} {X' : κ → ShadedPlanar.Colour} {τ : ι → κ}
    (hX : ∀ i, X' (τ i) = X i) (b : ℕ) (x : List (Slice ι)) :
    (draw X b x).map (fun g => (g.map τ).shift 0) = draw X' b (x.map (Slice.map τ)) := by
  rw [shift_zero_comp_map, draw, draw, List.map_append, up_map hX]
  simp [mins, Slice.map]

end Names

/-! ### Isotopic lists -/

section Isotopic

variable {ι : Type} {L : ℕ → Type u} {f : ι → Sigma L} {s : Bool} {a b : ℕ}

/-- Lists of slices that give one labelled tangle are isotopic when they are read upwards, up to the
names of the boxes. -/
theorem exists_equiv_isoIn_up {κ : Type} {f' : κ → Sigma L} {x : List (Slice ι)}
    {y : List (Slice κ)} {hx : PlanarAlgebraB.Valid s a (label f x) b}
    {hy : PlanarAlgebraB.Valid s a (label f' y) b}
    (h : PlanarAlgebraB.TangleB.ofWord _ hx = PlanarAlgebraB.TangleB.ofWord _ hy)
    (hxd : (discs x).Nodup) (hxm : ∀ i, i ∈ discs x) (hyd : (discs y).Nodup)
    (hym : ∀ i, i ∈ discs y) : ∃ σ : ι ≃ κ, f = f' ∘ σ ∧
      IsoIn (colour f) b a (up (colour f) x) (up (colour f) (y.map (Slice.map σ.symm))) := by
  obtain ⟨z, hz, h1⟩ := exists_isoIn_up h rfl
  have hp := h1.perm_discs
  rw [discs_up, discs_up] at hp
  have hp' := ((List.reverse_perm _).symm.trans hp).trans (List.reverse_perm _)
  obtain ⟨σ, hσ, rfl⟩ := exists_equiv_of_map_eq (f := f) (f' := f') (hp'.nodup_iff.1 hxd) hyd
    (fun i => hp'.mem_iff.1 (hxm i)) hym (by rw [map_discs, map_discs, hz])
  have h2 : y.map (Slice.map σ.symm) = z := map_eq_of_label_eq hz.symm (by simp [← hσ])
  exact ⟨σ, rfl, h2 ▸ h1⟩

/-- Every list of slices between the two edges is isotopic to a labelled tangle that is read
upwards. -/
theorem exists_isoIn_up_of_valid {u : List (Slice ι)} (hu : Valid (colour f) s b u a) :
    ∃ x, PlanarAlgebraB.Valid s a (label f x) b ∧ IsoIn (colour f) b a u (up (colour f) x) :=
  have hx := valid_down hu 0
  ⟨down (colour f) u, hx, (red_up_down (colour f) u _ _ (valid_iff.1 (valid_up hx 0)).1).2.symm⟩

end Isotopic

end Checks.LabelledTangle
