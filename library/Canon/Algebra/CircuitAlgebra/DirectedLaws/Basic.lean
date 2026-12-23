import Canon.Algebra.CircuitAlgebra.DirectedLaws.Prelude
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace DirectedCircuitAlgebra.WiringDiagram

/-- Two wiring diagrams with the same arcs and circles are equal. -/
theorem eq_of_arc_circles {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    {D D' : WiringDiagram ins out} (ha : ∀ x, D.arc x = D'.arc x)
    (hc : D.circles = D'.circles) : D = D' := by
  rcases D with ⟨a, c⟩
  rcases D' with ⟨a', c'⟩
  obtain rfl : a = a' := Equiv.ext ha
  obtain rfl : c = c' := hc
  rfl

section Walks

variable {T U G : Type} [Fintype G]

/-- A walk that reaches the head `u` at any step ends at `u`. -/
theorem walkEquiv_eq_of_iterate (F : T ⊕ G ≃ U ⊕ G) (t : T) (u : U) (k : ℕ)
    (h : (Sum.elim Sum.inl fun g => F (Sum.inr g))^[k] (F (Sum.inl t)) = Sum.inl u) :
    walkEquiv F t = u := by
  set f : U ⊕ G → U ⊕ G := Sum.elim Sum.inl fun g => F (Sum.inr g) with hf
  have fix : ∀ m v, f^[m] (Sum.inl v) = Sum.inl v := fun m v => Function.iterate_fixed rfl m
  have he := walk_ends F t
  obtain ⟨u', hu'⟩ : ∃ u', f^[Fintype.card G] (F (Sum.inl t)) = Sum.inl u' := by
    rcases hx : f^[Fintype.card G] (F (Sum.inl t)) with u' | g
    · exact ⟨u', rfl⟩
    · rw [← hf, hx] at he
      simp at he
  have h1 : f^[Fintype.card G + k] (F (Sum.inl t)) = Sum.inl u := by
    rw [Function.iterate_add_apply, h, fix]
  have h2 : f^[k + Fintype.card G] (F (Sum.inl t)) = Sum.inl u' := by
    rw [Function.iterate_add_apply, hu', fix]
  rw [Nat.add_comm, h2] at h1
  obtain rfl : u' = u := Sum.inl_injective h1
  obtain ⟨_, h4⟩ := Sum.eq_left_iff_getLeft_eq.mp hu'
  exact h4

/-- A point that ever leaves the glued points has left them within their number of steps. -/
theorem iterate_card_isLeft (F : T ⊕ G ≃ U ⊕ G) (x : U ⊕ G) (k : ℕ)
    (h : ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[k] x).isLeft) :
    ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G] x).isLeft := by
  set f : U ⊕ G → U ⊕ G := Sum.elim Sum.inl fun g => F (Sum.inr g)
  have fix : ∀ m v, f^[m] (Sum.inl v) = Sum.inl v := fun m v => Function.iterate_fixed rfl m
  have stay : ∀ m n, (f^[m] x).isLeft → (f^[m + n] x).isLeft := by
    intro m n hm
    rcases hx : f^[m] x with v | g
    · rw [Nat.add_comm, Function.iterate_add_apply, hx, fix]
      rfl
    · rw [hx] at hm
      simp at hm
  by_contra hn
  have allr : ∀ i ≤ Fintype.card G, ¬ (f^[i] x).isLeft := by
    intro i hi hl
    obtain ⟨n, hn'⟩ := Nat.exists_eq_add_of_le hi
    rw [hn'] at hn
    exact hn (stay i n hl)
  have allR : ∀ i : Fin (Fintype.card G + 1), (f^[i] x).isRight := by
    intro i
    have := allr i (Nat.lt_succ_iff.mp i.2)
    rcases hx : f^[i] x with v | g
    · rw [hx] at this
      simp at this
    · rfl
  have hR : ∀ (y : U ⊕ G) (hy : y.isRight), y = Sum.inr (y.getRight hy) := by
    intro y hy
    rcases y with v | g
    · simp at hy
    · rfl
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card G + 1) => (f^[i] x).getRight (allR i)) (by simp)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
  have heq : f^[b] x = f^[a] x := by
    rw [hR _ (allR a), hR _ (allR b)]
    exact congrArg Sum.inr he.symm
  obtain ⟨d, hd⟩ : ∃ d, (b : ℕ) = a + (d + 1) := ⟨b - a - 1, by omega⟩
  have per : ∀ m, f^[a + m * (d + 1)] x = f^[a] x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show a + (m + 1) * (d + 1) = (d + 1) + (a + m * (d + 1)) by ring,
        Function.iterate_add_apply, ih, ← Function.iterate_add_apply, Nat.add_comm, ← hd, heq]
  have big := stay k (a + k * (d + 1) - k) h
  have hk : k ≤ k * (d + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos d)
  rw [show k + (a + k * (d + 1) - k) = a + k * (d + 1) by omega, per] at big
  exact allr a (Nat.lt_succ_iff.mp a.2) big

/-- A gluing in which every glued point eventually leaves the glued points has no cycles. -/
theorem cycleCount_eq_zero (F : T ⊕ G ≃ U ⊕ G)
    (h : ∀ g, ∃ k, ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[k] (Sum.inr g)).isLeft) :
    cycleCount F = 0 := by
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun q => ?_⟩)
  induction q using Quot.ind with | mk a => ?_
  obtain ⟨g, hg⟩ := a
  obtain ⟨k, hk⟩ := h g
  have hl := iterate_card_isLeft F _ k hk
  rcases hx : (Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G] (Sum.inr g) with v | g'
  · rw [hx] at hg
    simp at hg
  · rw [hx] at hl
    simp at hl

/-- A gluing counts one cycle when some glued point `g₀` never leaves the glued points and every
glued point that never leaves them is reached from `g₀` by steps among glued points. -/
theorem cycleCount_eq_one (F : T ⊕ G ≃ U ⊕ G) (g₀ : G)
    (h₀ : ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G] (Sum.inr g₀)).isRight)
    (h : ∀ g, ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G] (Sum.inr g)).isRight →
      Relation.ReflTransGen (fun a b => F (Sum.inr a) = Sum.inr b) g₀ g) :
    cycleCount F = 1 := by
  set f : U ⊕ G → U ⊕ G := Sum.elim Sum.inl fun g => F (Sum.inr g) with hf
  have step : ∀ a b, F (Sum.inr a) = Sum.inr b → (f^[Fintype.card G] (Sum.inr a)).isRight →
      (f^[Fintype.card G] (Sum.inr b)).isRight := by
    intro a b hab ha
    rcases hb : f^[Fintype.card G] (Sum.inr b) with v | g
    · have hl : (f^[Fintype.card G + 1] (Sum.inr a)).isLeft := by
        rw [Function.iterate_succ_apply]
        show (f^[Fintype.card G] (F (Sum.inr a))).isLeft
        rw [hab, hb]
        rfl
      have := iterate_card_isLeft F _ _ hl
      rw [← hf] at this
      rcases hx : f^[Fintype.card G] (Sum.inr a) with v' | g'
      · rw [hx] at ha
        simp at ha
      · rw [hx] at this
        simp at this
    · rfl
  have reach : ∀ g, Relation.ReflTransGen (fun a b => F (Sum.inr a) = Sum.inr b) g₀ g →
      ∃ hg : (f^[Fintype.card G] (Sum.inr g)).isRight,
        (Quot.mk _ ⟨g, hg⟩ : Quot fun a b : {g // (f^[Fintype.card G] (Sum.inr g)).isRight} =>
          F (Sum.inr a.1) = Sum.inr b.1) = Quot.mk _ ⟨g₀, h₀⟩ := by
    intro g hr
    induction hr with
    | refl => exact ⟨h₀, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨hb, eqb⟩ := ih
      refine ⟨step _ _ hbc hb, Eq.trans ?_ eqb⟩
      exact (Quot.sound (r := fun a b : {g // (f^[Fintype.card G] (Sum.inr g)).isRight} =>
        F (Sum.inr a.1) = Sum.inr b.1) (a := ⟨_, hb⟩) (b := ⟨_, step _ _ hbc hb⟩) hbc).symm
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun q q' => ?_⟩, ⟨Quot.mk _ ⟨g₀, h₀⟩⟩⟩
  induction q using Quot.ind with | mk a => ?_
  induction q' using Quot.ind with | mk b => ?_
  obtain ⟨ha, ea⟩ := reach a.1 (h a.1 a.2)
  obtain ⟨hb, eb⟩ := reach b.1 (h b.1 b.2)
  exact ea.trans eb.symm

end Walks

section Glue

variable {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (D : WiringDiagram ins out) {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ × ℕ} (Ds : ∀ j, WiringDiagram (ins' j) (ins j))

/-- From an outer incoming point, the gluing follows the outer diagram. -/
theorem glue_inl_inl (a : Fin out.1) :
    glue D Ds (Sum.inl (Sum.inl a)) =
      Sum.elim (fun b => Sum.inl (Sum.inl b)) (fun q => Sum.inr (Sum.inr q))
        (D.arc (Sum.inl a)) := by
  rcases h : D.arc (Sum.inl a) with b | q <;> simp [glue, Equiv.sumSumSumComm, h]

/-- From a glued outgoing point of an input, the gluing follows the outer diagram. -/
theorem glue_inr_inl (q : Σ j, Fin (ins j).2) :
    glue D Ds (Sum.inr (Sum.inl q)) =
      Sum.elim (fun b => Sum.inl (Sum.inl b)) (fun q => Sum.inr (Sum.inr q))
        (D.arc (Sum.inr q)) := by
  rcases h : D.arc (Sum.inr q) with b | q' <;> simp [glue, Equiv.sumSumSumComm, h]

/-- From an outgoing point of an input of an inner diagram, the gluing follows that diagram. -/
theorem glue_inl_inr (j : ι) (k : κ j) (c : Fin (ins' j k).2) :
    glue D Ds (Sum.inl (Sum.inr ⟨⟨j, k⟩, c⟩)) =
      Sum.elim (fun b => Sum.inr (Sum.inl ⟨j, b⟩)) (fun q => Sum.inl (Sum.inr ⟨⟨j, q.1⟩, q.2⟩))
        ((Ds j).arc (Sum.inr ⟨k, c⟩)) := by
  rcases h : (Ds j).arc (Sum.inr ⟨k, c⟩) with b | q <;>
    simp [glue, Equiv.sumSumSumComm, Equiv.sigmaSumDistrib, Equiv.sigmaAssoc, Sigma.map, h]

/-- From a glued incoming point of an input, the gluing follows the inner diagram there. -/
theorem glue_inr_inr (j : ι) (c : Fin (ins j).1) :
    glue D Ds (Sum.inr (Sum.inr ⟨j, c⟩)) =
      Sum.elim (fun b => Sum.inr (Sum.inl ⟨j, b⟩)) (fun q => Sum.inl (Sum.inr ⟨⟨j, q.1⟩, q.2⟩))
        ((Ds j).arc (Sum.inl c)) := by
  rcases h : (Ds j).arc (Sum.inl c) with b | q <;>
    simp [glue, Equiv.sumSumSumComm, Equiv.sigmaSumDistrib, Equiv.sigmaAssoc, Sigma.map, h]

end Glue

/-- The identity sends an outer incoming point to the same incoming point of its input. -/
theorem id_arc_inl (t : ℕ × ℕ) (a : Fin t.1) : (id t).arc (Sum.inl a) = Sum.inr ⟨0, a⟩ :=
  rfl

/-- The identity sends an outgoing point of its input to the same outer outgoing point. -/
theorem id_arc_inr (t : ℕ × ℕ) (i : Fin 1) (b : Fin t.2) :
    (id t).arc (Sum.inr ⟨i, b⟩) = Sum.inl b :=
  rfl

/-- The renumbering of the points of a re-indexed diagram, read backwards along a composite, is
read backwards along each factor in turn. -/
theorem renumber_trans_symm_apply {ι ι' ι'' : Type} {β : ι → Type} {n : ℕ} (e : ι ≃ ι')
    (e' : ι' ≃ ι'') (z : Fin n ⊕ Σ i'', β ((e.trans e').symm i'')) :
    ((Equiv.refl (Fin n)).sumCongr (Equiv.sigmaCongrLeft' (β := β) (e.trans e'))).symm z =
      ((Equiv.refl (Fin n)).sumCongr (Equiv.sigmaCongrLeft' (β := β) e)).symm
        (((Equiv.refl (Fin n)).sumCongr
          (Equiv.sigmaCongrLeft' (β := fun i' => β (e.symm i')) e')).symm z) := by
  rcases z with a | ⟨i, b⟩ <;> rfl

/-- Re-indexing along the identity changes nothing. -/
theorem reindex_refl : ReindexRefl := by
  intro ι _ ins out D
  refine eq_of_arc_circles (fun x => ?_) rfl
  have hT : ((Equiv.refl (Fin out.1)).sumCongr
      (Equiv.sigmaCongrLeft' (β := fun i => Fin (ins i).2) (Equiv.refl ι))).symm x = x := by
    rcases x with a | ⟨i, b⟩ <;> rfl
  apply ((Equiv.refl (Fin out.2)).sumCongr
    (Equiv.sigmaCongrLeft' (β := fun i => Fin (ins i).1) (Equiv.refl ι))).symm.injective
  simp only [reindex, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hT]
  rcases D.arc x with a | ⟨i, b⟩ <;> rfl

/-- Re-indexing twice is re-indexing along the composite. -/
theorem reindex_reindex : ReindexReindex := by
  intro ι ι' ι'' _ _ _ ins out e e' D
  refine eq_of_arc_circles (fun x => ?_) rfl
  have key : ∀ (n : ℕ) (β : ι → Type),
      ((((Equiv.refl (Fin n)).sumCongr (Equiv.sigmaCongrLeft' (β := β) e)).trans
        ((Equiv.refl (Fin n)).sumCongr (Equiv.sigmaCongrLeft' (β := fun i' => β (e.symm i')) e'))) :
          Fin n ⊕ (Σ i, β i) ≃ Fin n ⊕ Σ i'', β ((e.trans e').symm i'')) =
        (Equiv.refl (Fin n)).sumCongr (Equiv.sigmaCongrLeft' (β := β) (e.trans e')) := by
    intro n β
    exact Equiv.symm_bijective.injective
      (Equiv.ext fun z => (renumber_trans_symm_apply e e' z).symm)
  show _ = (((Equiv.refl (Fin out.1)).sumCongr
      (Equiv.sigmaCongrLeft' (β := fun i => Fin (ins i).2) (e.trans e'))).symm.trans
    (D.arc.trans ((Equiv.refl (Fin out.2)).sumCongr
      (Equiv.sigmaCongrLeft' (β := fun i => Fin (ins i).1) (e.trans e'))))) x
  rw [← key, ← key]
  rfl

/-- Gluing a diagram into the identity gives the diagram back, renumbered. -/
theorem id_comp : IdComp := by
  intro κ _ ins t D
  refine eq_of_arc_circles (fun x => ?_) ?_
  · rw [comp_arc]
    rcases x with a | ⟨⟨j, k⟩, c⟩
    · rcases h : D.arc (Sum.inl a) with b | ⟨k, c⟩
      · refine walkEquiv_eq_of_iterate _ _ _ 2 ?_
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, glue_inl_inl,
          id_arc_inl, Sum.elim_inr, glue_inr_inr, h, Sum.elim_inl, glue_inr_inl, id_arc_inr]
        show _ = Sum.inl (((Equiv.refl _).sumCongr _) (D.arc (Sum.inl a)))
        rw [h]
        rfl
      · refine walkEquiv_eq_of_iterate _ _ _ 1 ?_
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, glue_inl_inl,
          id_arc_inl, Sum.elim_inr, glue_inr_inr, h]
        show _ = Sum.inl (((Equiv.refl _).sumCongr _) (D.arc (Sum.inl a)))
        rw [h]
        rfl
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rcases h : D.arc (Sum.inr ⟨k, c⟩) with b | ⟨k', c'⟩
      · refine walkEquiv_eq_of_iterate _ _ _ 1 ?_
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, glue_inl_inr, h,
          Sum.elim_inl, Sum.elim_inr, glue_inr_inl, id_arc_inr]
        show _ = Sum.inl (((Equiv.refl _).sumCongr _) (D.arc (Sum.inr ⟨k, c⟩)))
        rw [h]
        rfl
      · refine walkEquiv_eq_of_iterate _ _ _ 0 ?_
        simp only [Function.iterate_zero_apply, glue_inl_inr, h, Sum.elim_inr]
        show _ = Sum.inl (((Equiv.refl _).sumCongr _) (D.arc (Sum.inr ⟨k, c⟩)))
        rw [h]
        rfl
  · rw [comp_circles, cycleCount_eq_zero]
    · simp [id, reindex]
    · rintro (⟨j, b⟩ | ⟨j, a⟩)
      · exact ⟨1, by simp [glue_inr_inl, id_arc_inr]⟩
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        rcases h : D.arc (Sum.inl a) with b | q
        · exact ⟨2, by simp [glue_inr_inr, h, glue_inr_inl, id_arc_inr]⟩
        · exact ⟨1, by simp [glue_inr_inr, h]⟩

/-- Gluing identities into every input gives the diagram back, renumbered. -/
theorem comp_id : CompId := by
  intro ι _ ins out D
  refine eq_of_arc_circles (fun x => ?_) ?_
  · rw [comp_arc]
    rcases x with a | ⟨⟨j, k⟩, c⟩
    · rcases h : D.arc (Sum.inl a) with b | ⟨j, c⟩
      · refine walkEquiv_eq_of_iterate _ _ _ 0 ?_
        simp only [Function.iterate_zero_apply, glue_inl_inl, h, Sum.elim_inl]
        show _ = Sum.inl (((Equiv.refl _).sumCongr _) (D.arc (Sum.inl a)))
        rw [h]
        rfl
      · refine walkEquiv_eq_of_iterate _ _ _ 1 ?_
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, glue_inl_inl, h,
          Sum.elim_inr, glue_inr_inr, id_arc_inl]
        show _ = Sum.inl (((Equiv.refl _).sumCongr _) (D.arc (Sum.inl a)))
        rw [h]
        rfl
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      rcases h : D.arc (Sum.inr ⟨j, c⟩) with b | ⟨j', c'⟩
      · refine walkEquiv_eq_of_iterate _ _ _ 1 ?_
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, glue_inl_inr,
          id_arc_inr, Sum.elim_inl, Sum.elim_inr, glue_inr_inl, h]
        show _ = Sum.inl (((Equiv.refl _).sumCongr _) (D.arc (Sum.inr ⟨j, c⟩)))
        rw [h]
        rfl
      · refine walkEquiv_eq_of_iterate _ _ _ 2 ?_
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, glue_inl_inr,
          id_arc_inr, Sum.elim_inl, Sum.elim_inr, glue_inr_inl, h, glue_inr_inr, id_arc_inl]
        show _ = Sum.inl (((Equiv.refl _).sumCongr _) (D.arc (Sum.inr ⟨j, c⟩)))
        rw [h]
        rfl
  · rw [comp_circles, cycleCount_eq_zero]
    · simp [id, reindex]
    · rintro (⟨j, b⟩ | ⟨j, a⟩)
      · rcases h : D.arc (Sum.inr ⟨j, b⟩) with b' | ⟨j', c'⟩
        · exact ⟨1, by simp [glue_inr_inl, h]⟩
        · exact ⟨2, by simp [glue_inr_inl, h, glue_inr_inr, id_arc_inl]⟩
      · exact ⟨1, by simp [glue_inr_inr, id_arc_inl]⟩

end DirectedCircuitAlgebra.WiringDiagram
