import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingWick

/-!
# Pairing with powers of struts

Pairing a diagram with the `m`-th power of the struts that join each glued colour to a kept one
renames the glued colours, `m!` times, when the diagram has exactly `m` glued legs, and gives zero
otherwise.

## Main results

* `DiagramSpace.strut_comm`: a strut has no direction.
* `DiagramSpace.wick_mul_strut`: gluing against one strut.
* `DiagramSpace.pairing_linkStruts_pow`: the pairing with a power of the struts.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' S : Type}

/-- A change of colours renames the ends of a strut. -/
theorem recolour_strut (u : C → C') (x y : C) :
    recolour k u (strut k x y) = strut k (u x) (u y) := by
  rw [strut_eq, recolour_of, strut_eq]
  refine congrArg (of k (strutsGraph Unit)) (funext fun l => ?_)
  rcases l with l | l <;> rfl

/-- A strut has no direction. -/
theorem strut_comm (x y : C) : strut k x y = strut k y x := by
  rw [strut_eq, strut_eq]
  refine Eq.trans (of_map (strutsGraph Unit) (Equiv.refl (Fin 0)) (Equiv.sumComm Unit Unit)
    (strutColours x y) (strutColours y x) fun i => ?_).symm
    (congrArg (fun G => of k G (strutColours y x)) ?_)
  · rcases i with i | i <;> rfl
  · refine Diagram.ext fun z => ?_
    rcases z with ⟨v, i⟩ | i | i
    · exact v.elim0
    · rfl
    · rfl

/-- A strut with an end of a glued colour is forgotten. -/
theorem keepLeft_strut_inr (s : S) (y : C ⊕ S) : keepLeft k (strut k (Sum.inr s) y) = 0 := by
  rw [strut_eq]
  exact keepLeft_of_inr _ _ (l := Sum.inl ()) rfl

/-- When no pair of colours of a diagram has a weight, gluing does nothing to it. -/
theorem glueExp_of_forall_eq_zero (δ : k) (w : Sym2 C → k) {V L : Type} [Fintype V] [Fintype L]
    (G : Diagram V L) (col : L → C) (h : ∀ l l', w s(col l, col l') = 0) :
    glueExp δ w (of k G col) = of k G col := by
  have hz : (fun z : Sym2 L => w (z.map col)) = 0 := by
    funext z
    induction z using Sym2.ind with
    | _ a b => exact h a b
  rw [show of k G col = recolour k col (of k G id) from (recolour_of col G id).symm,
    glueExp_recolour, hz, glueExp_zero]

/-- Gluing against a strut from a glued colour to a kept one moves one leg. -/
theorem wick_mul_strut (δ : k) (w : Sym2 S → k) (a : S) (c : C)
    (x : DiagramSpace k (C ⊕ S)) :
    wick δ w (x * strut k (Sum.inr a) (Sum.inl c)) =
      wick δ w (legMoveHom (fun j => rightWeight w s(Sum.inr a, j)) (Sum.inl c) x) := by
  rw [wick_apply, glueExp_mul_strut δ _ _ _ (fun j => rightWeight_inl w c j), map_add, map_mul,
    keepLeft_strut_inr, mul_zero, zero_add, wick_apply, legMove_apply]

variable [Fintype S]

variable (k) in
/-- The struts that join each glued colour `i` to the kept colour `v i`. -/
def linkStruts (v : S → C') : DiagramSpace k (C' ⊕ S) :=
  ∑ i : S, strut k (Sum.inl (v i)) (Sum.inr i)

variable (k) in
/-- One leg of a glued colour of the first copy moved to the kept colour that it is joined to. -/
def linkMove (v : S → C') :
    Derivation k (DiagramSpace k ((C ⊕ C') ⊕ (S ⊕ S))) (DiagramSpace k ((C ⊕ C') ⊕ (S ⊕ S))) :=
  ∑ i : S, legMove (fun j => rightWeight (crossWeight k S) s(Sum.inr (Sum.inr i), j))
    (Sum.inl (Sum.inr (v i)))

/-- The derivation as a sum. -/
theorem linkMove_apply (v : S → C') (x : DiagramSpace k ((C ⊕ C') ⊕ (S ⊕ S))) :
    linkMove k v x = ∑ i : S,
      legMoveHom (fun j => rightWeight (crossWeight k S) s(Sum.inr (Sum.inr i), j))
        (Sum.inl (Sum.inr (v i))) x := by
  rw [linkMove, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

/-- The struts in the second copy are not moved. -/
theorem linkMove_linkStruts (v : S → C') :
    linkMove (C := C) k v (recolour k pairingInr (linkStruts k v)) = 0 := by
  rw [linkStruts, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [linkMove_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [recolour_strut, strut_eq, legMoveHom_of]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h : rightWeight (crossWeight k S) s((Sum.inr (Sum.inr j) : (C ⊕ C') ⊕ (S ⊕ S)),
      strutColours (pairingInr (Sum.inl (v i))) (pairingInr (Sum.inr i)) l) = 0 := by
    rcases l with l | l
    · exact rightWeight_inl' _ _ _
    · exact (rightWeight_inr _ _ _).trans
        ((crossWeight_mk _ _).trans (if_neg Sum.inl_ne_inr))
  rw [h, zero_smul]

/-- A power of the struts moves as many legs. -/
theorem wick_mul_linkStruts_pow (v : S → C') (m : ℕ)
    (x : DiagramSpace k ((C ⊕ C') ⊕ (S ⊕ S))) :
    wick 0 (crossWeight k S) (x * recolour k pairingInr (linkStruts k v) ^ m) =
      wick 0 (crossWeight k S) ((⇑(linkMove (C := C) k v))^[m] x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ y, wick 0 (crossWeight k S) (y * recolour k pairingInr (linkStruts k v)) =
        wick 0 (crossWeight k S) (linkMove (C := C) k v y) := fun y => by
      rw [linkStruts, map_sum, Finset.mul_sum, map_sum, linkMove_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [recolour_strut, strut_comm]
      exact wick_mul_strut 0 _ _ _ y
    rw [pow_succ, ← mul_assoc, h1, Derivation.leibniz, Derivation.leibniz_pow,
      linkMove_linkStruts]
    simp only [smul_eq_mul, mul_zero, smul_zero, zero_add]
    rw [mul_comm, ih, ← Function.iterate_succ_apply]

/-- All glued colours renamed to the kept colours they are joined to. -/
def linkTarget (v : S → C') : (C ⊕ C') ⊕ (S ⊕ S) → C ⊕ C' :=
  Sum.elim id (Sum.elim (Sum.inr ∘ v) (Sum.inr ∘ v))

open Classical in
/-- Moving `m` legs and forgetting the glued colours. -/
theorem wick_linkMove_iterate (v : S → C') {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (m : ℕ) (col : L → (C ⊕ C') ⊕ (S ⊕ S))
    (hcol : ∀ l s, col l ≠ Sum.inr (Sum.inr s)) :
    wick 0 (crossWeight k S) ((⇑(linkMove (C := C) k v))^[m] (of k G col)) =
      if (Finset.univ.filter fun l => (col l).isRight).card = m then
        m.factorial • of k G (linkTarget v ∘ col) else 0 := by
  induction m generalizing col with
  | zero =>
    rw [Function.iterate_zero_apply, wick_apply, glueExp_of_forall_eq_zero]
    · rcases colours_left_or_right col with ⟨c, rfl⟩ | ⟨l, s, hl⟩
      · rw [keepLeft_of, if_pos (by simp), Nat.factorial_zero, one_smul]
        rfl
      · rw [keepLeft_of_inr G col hl, if_neg]
        exact Finset.card_ne_zero.mpr ⟨l, by simp [hl]⟩
    · intro l l'
      rcases h1 : col l with y | i | i
      · exact rightWeight_inl _ _ _
      · rcases h2 : col l' with y | j | j
        · exact rightWeight_inl' _ _ _
        · simp [crossWeight_mk]
        · exact absurd h2 (hcol l' j)
      · exact absurd h1 (hcol l i)
  | succ m ih =>
    set R := Finset.univ.filter fun l => (col l).isRight with hR
    have hD : linkMove (C := C) k v (of k G col) =
        ∑ l ∈ R, of k G (Function.update col l (Sum.inl (linkTarget v (col l)))) := by
      rw [linkMove_apply]
      simp only [legMoveHom_of]
      rw [Finset.sum_comm, hR, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases h : col l with y | i | i
      · simp
      · simp [linkTarget, crossWeight_mk, Finset.sum_ite_eq']
      · exact absurd h (hcol l i)
    rw [Function.iterate_succ_apply, hD]
    have hlin : ∀ (s : Finset L) (f : L → DiagramSpace k ((C ⊕ C') ⊕ (S ⊕ S))),
        wick 0 (crossWeight k S) ((⇑(linkMove (C := C) k v))^[m] (∑ l ∈ s, f l)) =
          ∑ l ∈ s, wick 0 (crossWeight k S) ((⇑(linkMove (C := C) k v))^[m] (f l)) := by
      intro s f
      simp only [← map_sum, ← Derivation.coeFn_coe, ← Module.End.coe_pow]
    rw [hlin]
    have hl : ∀ l ∈ R, wick 0 (crossWeight k S) ((⇑(linkMove (C := C) k v))^[m]
        (of k G (Function.update col l (Sum.inl (linkTarget v (col l)))))) =
        if R.card = m + 1 then m.factorial • of k G (linkTarget v ∘ col) else 0 := by
      intro l hl
      rw [ih _ fun l' s => ?_]
      · refine if_congr ?_ (congrArg (fun f => m.factorial • of k G f) (funext fun l' => ?_)) rfl
        · have he : (Finset.univ.filter fun l' =>
              (Function.update col l (Sum.inl (linkTarget v (col l))) l').isRight) = R.erase l := by
            ext l'
            by_cases h : l' = l
            · subst h; simp
            · simp [h, hR]
          rw [he, Finset.card_erase_of_mem hl]
          have := Finset.card_pos.mpr ⟨l, hl⟩
          omega
        · by_cases h : l' = l
          · subst h
            simp [linkTarget]
          · simp [Function.update_of_ne h]
      · by_cases h : l' = l
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hcol l' s
    rw [Finset.sum_congr rfl hl, Finset.sum_const]
    split_ifs with h
    · rw [h, smul_smul, ← Nat.factorial_succ]
    · exact smul_zero _

open Classical in
/-- **The pairing with a power of the struts** renames the glued colours. -/
theorem pairing_linkStruts_pow (v : S → C') (m : ℕ) {V L : Type} [Fintype V] [Fintype L]
    [DecidableEq L] (G : Diagram V L) (c : L → C ⊕ S) :
    pairing k C C' S (of k G c) (linkStruts k v ^ m) =
      if Fintype.card (GlueLeg c) = m then m.factorial • of k G (Sum.map id v ∘ c) else 0 := by
  rw [pairing_eq_wick, map_pow, recolour_of, wick_mul_linkStruts_pow,
    wick_linkMove_iterate v G m _ fun l s => ?_]
  · refine if_congr (iff_of_eq (congrArg (· = m) ?_))
      (congrArg (fun f => m.factorial • of k G f) (funext fun l => ?_)) rfl
    · rw [Fintype.card_subtype]
      refine congrArg Finset.card (Finset.filter_congr fun l _ => ?_)
      rcases h : c l with y | y <;> simp [pairingInl, h]
    · rcases h : c l with y | y <;> simp [pairingInl, linkTarget, h]
  · rcases h : c l with y | y <;> simp [pairingInl, h]

end DiagramSpace

end FiniteTypeFoundations

end
