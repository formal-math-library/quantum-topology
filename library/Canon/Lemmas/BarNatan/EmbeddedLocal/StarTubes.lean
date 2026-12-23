/-
Stars arise from disks by attaching tubes to the component through one port.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.StarSpan

/-!
# Stars from disks and tubes

A cobordism that consists of disks becomes a star at the port `s` when tubes are attached between
the component through `s` and others.  So a function of cobordisms that respects the relation `4Tu`
is zero on all stars as soon as it is zero on enough cobordisms.

## Main results

* `BarNatan.Cobordism.attach_attach`: tubes may be attached in any order.
* `BarNatan.Cobordism.IsStar.exists_foldr_attach`: every star comes from disks.
* `BarNatan.Cobordism.IsStar.eq_zero`: functions that respect `4Tu`.
-/

open Finset

namespace BarNatan.Cobordism

variable {k : ℕ} {O O' : Smoothing k}

section Order

variable (C : Cobordism O O') (p q r t x y : Port O O')

/-- A tube joins two components, and nothing else. -/
theorem attach_rel_iff : (C.attach p q).rel.r x y ↔
    ∀ E : Setoid (Port O O'), C.rel ≤ E → E.r p q → E.r x y := by
  refine ⟨fun h E hE hpq => ?_, fun h => h _ (fun u v huv => (attach_rel C p q u v).2 (Or.inl huv))
    ((attach_rel C p q p q).2 (Or.inr ⟨Or.inl (C.rel.refl p), Or.inr (C.rel.refl q)⟩))⟩
  rcases (attach_rel C p q x y).1 h with h | ⟨h1, h2⟩
  · exact hE h
  · have h3 : ∀ z, C.rel.r p z ∨ C.rel.r q z → E.r p z := fun z h =>
      h.elim (fun h => hE h) fun h => E.trans hpq (hE h)
    exact E.trans (E.symm (h3 x h1)) (h3 y h2)

/-- **Tubes may be attached in any order.** -/
theorem attach_attach : (C.attach p q).attach r t = (C.attach r t).attach p q := by
  classical
  have hr : ∀ p q r t x y : Port O O', ((C.attach p q).attach r t).rel.r x y →
      ((C.attach r t).attach p q).rel.r x y := fun p q r t x y h =>
    (attach_rel_iff _ _ _ _ _).2 fun E hE hpq => (attach_rel_iff _ _ _ _ _).1 h E
      (fun u v huv => (attach_rel_iff _ _ _ _ _).1 huv E
        (fun _ _ h => hE ((attach_rel C r t _ _).2 (Or.inl h))) hpq)
      (hE ((attach_rel C r t r t).2 (Or.inr ⟨Or.inl (C.rel.refl r), Or.inr (C.rel.refl t)⟩)))
  refine ext' (fun x y => ⟨hr p q r t x y, hr r t p q x y⟩) (fun x => ?_) ?_
  · have h : ∀ u v, C.rel.r u v ↔ (Quotient.mk C.rel u) = Quotient.mk C.rel v := fun u v =>
      Quotient.eq.symm
    have hg : ∀ u, C.genus u = Quotient.lift C.genus C.genus_congr (Quotient.mk C.rel u) :=
      fun u => rfl
    simp only [attach_genus, attach_rel, h, hg]
    generalize Quotient.lift C.genus C.genus_congr = g
    generalize Quotient.mk C.rel p = p, Quotient.mk C.rel q = q, Quotient.mk C.rel r = r,
      Quotient.mk C.rel t = t, Quotient.mk C.rel x = x
    grind
  · simp only [attach_closed]

end Order

variable {s : Port O O'} {C D : Cobordism O O'}

/-- A tube between any two components may be attached before the tubes to `s`. -/
theorem foldr_attach (l : List (Port O O')) (x y : Port O O') :
    l.foldr (fun z Y => Y.attach z s) (C.attach x y) =
      (l.foldr (fun z Y => Y.attach z s) C).attach x y := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [List.foldr_cons, List.foldr_cons, ih, attach_attach]

/-- **Every star at `s` arises from disks** by attaching tubes to the component through `s`. -/
theorem IsStar.exists_foldr_attach (hC : C.IsStar s) (hD : D.closed = 0) (hg : ∀ x, D.genus x = 0)
    (hr : ∀ x y, D.rel.r x y → O.OnCircle O' x y) :
    ∃ l : List (Port O O'), C = l.foldr (fun z Y => Y.attach z s) D := by
  induction h : C.genus s + #(C.cls s) using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    subst h
    by_cases h0 : C.genus s = 0
    · by_cases h1 : ∀ x, C.rel.r s x → O.OnCircle O' s x
      · refine ⟨[], ext' (fun x y => ⟨fun h => ?_, fun h => C.rel_of_onCircle (hr x y h)⟩)
          (fun x => ?_) (hC.closed.trans hD.symm)⟩
        · refine D.rel_of_onCircle ?_
          by_cases hx : C.rel.r s x
          · exact O.onCircle_trans O' (O.onCircle_symm O' (h1 x hx)) (h1 y (C.rel.trans hx h))
          · exact hC.onCircle x y hx h
        · rw [List.foldr_nil, hg]
          by_cases hx : C.rel.r s x
          exacts [(C.genus_congr s x hx).symm.trans h0, hC.genus_eq_zero x hx]
      · push Not at h1
        obtain ⟨x, hx, hxs⟩ := h1
        have hxs' : ¬ O.OnCircle O' x s := fun h => hxs (O.onCircle_symm O' h)
        obtain ⟨C₀, rfl, hc, hr₀, hg₀⟩ :=
          C.exists_eq_attach_of_not_onCircle (C.rel.symm hx) hxs'
        have hs : ∀ u, C₀.rel.r s u ↔ (C₀.attach x s).rel.r s u ∧ ¬ O.OnCircle O' x u := fun u =>
          (hr₀ s u).trans (and_congr_right fun _ => iff_false_left hxs')
        have hstar : C₀.IsStar s := by
          refine ⟨hc.trans hC.closed, fun u hu => Nat.le_zero.1 ((hg₀ u).trans_eq ?_),
            fun u v hu huv => ?_⟩
          · by_cases hu' : (C₀.attach x s).rel.r s u
            exacts [((C₀.attach x s).genus_congr s u hu').symm.trans h0, hC.genus_eq_zero u hu']
          · by_cases hu' : (C₀.attach x s).rel.r s u
            · have h2 : O.OnCircle O' x u := by
                by_contra h2
                exact hu ((hs u).2 ⟨hu', h2⟩)
              exact O.onCircle_trans O' (O.onCircle_symm O' h2) (((hr₀ u v).1 huv).2.1 h2)
            · exact hC.onCircle u v hu' ((hr₀ u v).1 huv).1
        obtain ⟨l, hl⟩ := ih _ (Nat.add_lt_add_of_le_of_lt (hg₀ s) (card_lt_card
          ⟨fun u hu => (mem_cls _).2 ((hs u).1 ((mem_cls _).1 hu)).1, fun h =>
            ((hs x).1 ((mem_cls _).1 (h ((mem_cls _).2 hx)))).2 (O.onCircle_refl O' x)⟩)) hstar rfl
        exact ⟨x :: l, by rw [List.foldr_cons, ← hl]⟩
    · obtain ⟨C₀, rfl, hc, hr₀, hg₀, hlt⟩ := C.exists_eq_attach_self h0
      have hcls : C₀.cls s = (C₀.attach s s).cls s := Finset.ext fun u => by
        rw [mem_cls, mem_cls, hr₀]
      obtain ⟨l, hl⟩ := ih (C₀.genus s + #(C₀.cls s))
        (by rw [hcls]; exact Nat.add_lt_add_right hlt _)
        ⟨hc.trans hC.closed, fun u hu => Nat.le_zero.1 ((hg₀ u).trans_eq
          (hC.genus_eq_zero u (mt (hr₀ s u).2 hu))),
          fun u v hu huv => hC.onCircle u v (mt (hr₀ s u).2 hu) ((hr₀ u v).1 huv)⟩ rfl
      exact ⟨s :: l, by rw [List.foldr_cons, ← hl]⟩

/-- **Functions that respect `4Tu`** for attached tubes.  Let the function be zero on a set `𝒳` of
cobordisms, one of which consists of disks, such that for each of them every port is joined to `s`
by a chain of ports between which a tube may be attached inside `𝒳`.  Then the function is zero on
all stars at `s`. -/
theorem IsStar.eq_zero {M : Type*} [AddCommGroup M] {f : Cobordism O O' → M}
    (hf : ∀ C p q r t, f (attach C p q) + f (attach C r t) = f (attach C p r) + f (attach C q t))
    {𝒳 : Set (Cobordism O O')} (h0 : ∀ X ∈ 𝒳, f X = 0) (hs : ∀ X ∈ 𝒳, X.attach s s ∈ 𝒳)
    (hx : ∀ X ∈ 𝒳, ∀ x, Relation.EqvGen (fun x y => X.attach x y ∈ 𝒳) x s) (hD : D ∈ 𝒳)
    (hDc : D.closed = 0) (hDg : ∀ x, D.genus x = 0) (hDr : ∀ x y, D.rel.r x y → O.OnCircle O' x y)
    (hC : C.IsStar s) : f C = 0 := by
  obtain ⟨l, rfl⟩ := hC.exists_foldr_attach hDc hDg hDr
  clear hC hDc hDg hDr
  induction l generalizing D with
  | nil => exact h0 D hD
  | cons x l ih =>
    rw [List.foldr_cons]
    set Y := l.foldr (fun z Y => Y.attach z s) D with hY
    have h1 : ∀ u v, D.attach u v ∈ 𝒳 → f (Y.attach u v) = 0 := fun u v h => by
      rw [hY, ← foldr_attach]
      exact ih h
    have h2 := Setoid.eqvGen_le (s := Setoid.ker fun u => f (Y.attach u s) = 0)
      (r := fun u v => D.attach u v ∈ 𝒳) (fun u v h => ?_) (hx D hD x)
    · exact (Eq.symm h2).mp (h1 s s (hs D hD))
    · have h3 := hf Y u v s s
      rw [h1 u v h, h1 s s (hs D hD), add_zero] at h3
      refine propext ⟨fun h4 => ?_, fun h4 => ?_⟩
      · rwa [h4, zero_add, eq_comm] at h3
      · rwa [h4, add_zero, eq_comm] at h3

end BarNatan.Cobordism
