import Canon.Lemmas.Tangle.OutsideCircles
import Canon.Lemmas.Tangle.CutOpen
import Canon.Lemmas.Diagram.ConnectedSum
import Canon.Lemmas.Diagram.Dart

/-!
# A link diagram made of two diagrams cut open and glued along the cuts

Let the diagram `E'` be made of the diagrams `E₁` and `E₂`, each cut along `k` arcs and glued
along the cuts (`Diagram.PD.IsCutSum`).  The crossings of `E'` are the crossings of `E₁` and
those of `E₂` (`Diagram.PD.IsCutSum.crossingEquiv`), so a state of `E'` is a state of `E₁`
together with a state of `E₂`.  Its circles are counted on the two cut diagrams
(`Diagram.PD.IsCutSum.numCircles_glued`): they are the closed curves of the resolution of the
second cut diagram, and the curves of the first cut diagram closed up by the pairing of the end
points that the resolution of the second one induces.  Summing over the states, the Kauffman
state sum of `E'` is the closure of the product, in the Temperley–Lieb category, of the brackets
of the two cut diagrams (`Diagram.PD.IsCutSum.bracketAt_eq`).
-/

namespace Diagram

namespace PD

open Sum TemperleyLiebB StateCircles

section CutOpen

variable (E : PD) {k : ℕ} {x : Fin k → E.Dart} (hx : Function.Injective x)
  (hxe : ∀ i j, E.edge (x i) ≠ x j)

/-- The dart at an end of a cut arc is joined to its end point. -/
theorem cutOpen_edge_elim (p : Fin k ⊕ Fin k) :
    (E.cutOpen hx hxe).edge (inl (Sum.elim x (E.edge ∘ x) p)) = inr p := by
  rcases p with i | i
  · exact cutEdge_x E hx i
  · exact cutEdge_edge_x E hx hxe i

/-- An end point of the cut diagram is joined to the dart at its end of the cut arc. -/
theorem cutOpen_edge_inr (p : Fin k ⊕ Fin k) :
    (E.cutOpen hx hxe).edge (inr p) = inl (Sum.elim x (E.edge ∘ x) p) := by
  rcases p with i | i <;> rfl

/-- The darts of the arcs that are not cut are joined as in the diagram. -/
theorem cutOpen_edge_of_ne {d : E.Dart} (hd : ∀ p, Sum.elim x (E.edge ∘ x) p ≠ d) :
    (E.cutOpen hx hxe).edge (inl d) = inl (E.edge d) :=
  cutEdge_of_ne E (fun i => hd (inl i)) (fun i => hd (inr i))

/-- The next dart counterclockwise at a crossing is the partner of a dart in one of the two
smoothings. -/
theorem exists_smooth_eq_rot (d : E.Dart) : ∃ b : Bool, E.smooth (fun _ => b) d = (d.1, d.2 + 1) :=
  ⟨E.isOver d, if_pos rfl⟩

end CutOpen

/-- The crossings at which a state made of two states takes a given value are those of the two
states. -/
theorem card_filter_sumElim {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (e : α ⊕ β ≃ γ)
    (s₁ : α → Bool) (s₂ : β → Bool) (b : Bool) :
    (Finset.univ.filter fun c => Sum.elim s₁ s₂ (e.symm c) = b).card =
      (Finset.univ.filter fun c => s₁ c = b).card +
        (Finset.univ.filter fun c => s₂ c = b).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp e,
    Fintype.sum_sum_type]
  simp

variable {E₁ E₂ E' : PD} {k : ℕ} {x₁ : Fin k → E₁.Dart} {x₂ : Fin k → E₂.Dart}
  {Φ : E₁.Dart ⊕ E₂.Dart ≃ E'.Dart}

namespace IsCutSum

variable (h : IsCutSum E₁ E₂ E' x₁ x₂ Φ)

include h

/-- The constant states of `E'` smooth the darts as the constant states of `E₁` and `E₂` do. -/
theorem smooth_const (b : Bool) (u : E₁.Dart ⊕ E₂.Dart) :
    E'.smooth (fun _ => b) (Φ u) =
      Φ (Sum.map (E₁.smooth fun _ => b) (E₂.smooth fun _ => b) u) := by
  cases b
  · exact h.smooth_false u
  · exact h.smooth_true u

/-- Turning about a crossing of `E'` stays within the darts of one crossing of `E₁` or `E₂`. -/
theorem exists_apply_eq_add (u : E₁.Dart ⊕ E₂.Dart) (n : ℕ) :
    ∃ v, Sum.map Prod.fst Prod.fst v = Sum.map Prod.fst Prod.fst u ∧
      Φ v = ((Φ u).1, (Φ u).2 + (n : ZMod 4)) := by
  induction n with
  | zero => exact ⟨u, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, hΦv⟩ := ih
    obtain ⟨b, hb⟩ := E'.exists_smooth_eq_rot (Φ v)
    refine ⟨Sum.map (E₁.smooth fun _ => b) (E₂.smooth fun _ => b) v, ?_, ?_⟩
    · rw [← hv]
      rcases v with d | d
      · exact congrArg inl (E₁.smooth_fst _ d)
      · exact congrArg inr (E₂.smooth_fst _ d)
    · rw [← h.smooth_const b v, hb, hΦv]
      refine Prod.ext rfl ?_
      push_cast
      ring

/-- Darts of `E'` at one crossing come from darts of `E₁` or `E₂` at one crossing. -/
theorem fst_eq_of_apply_fst_eq {u v : E₁.Dart ⊕ E₂.Dart} (huv : (Φ u).1 = (Φ v).1) :
    Sum.map Prod.fst Prod.fst u = Sum.map Prod.fst Prod.fst v := by
  obtain ⟨w, hw, hΦw⟩ := h.exists_apply_eq_add u ((Φ v).2 - (Φ u).2).val
  have e : Φ w = Φ v := by
    rw [hΦw]
    refine Prod.ext huv ?_
    show (Φ u).2 + (((Φ v).2 - (Φ u).2).val : ZMod 4) = (Φ v).2
    rw [ZMod.natCast_zmod_val]
    ring
  rw [← hw, Φ.injective e]

/-- Darts of `E₁` or `E₂` at one crossing go to darts of `E'` at one crossing. -/
theorem apply_fst_eq_of_fst_eq {u v : E₁.Dart ⊕ E₂.Dart}
    (huv : Sum.map Prod.fst Prod.fst u = Sum.map Prod.fst Prod.fst v) : (Φ u).1 = (Φ v).1 := by
  have key : ∀ (w : E₁.Dart ⊕ E₂.Dart) (n : ℕ),
      (Φ (Sum.map (fun d : E₁.Dart => (d.1, d.2 + (n : ZMod 4)))
        (fun d : E₂.Dart => (d.1, d.2 + (n : ZMod 4))) w)).1 = (Φ w).1 := by
    intro w n
    induction n with
    | zero =>
      have e : Sum.map (fun d : E₁.Dart => (d.1, d.2 + ((0 : ℕ) : ZMod 4)))
          (fun d : E₂.Dart => (d.1, d.2 + ((0 : ℕ) : ZMod 4))) w = w := by
        rcases w with d | d <;> simp
      rw [e]
    | succ n ih =>
      rw [← ih]
      rcases w with d | d
      · obtain ⟨b, hb⟩ := E₁.exists_smooth_eq_rot (d.1, d.2 + (n : ZMod 4))
        have e := h.smooth_const b (inl (d.1, d.2 + (n : ZMod 4)))
        rw [Sum.map_inl, hb] at e
        have e2 : ((d.1, d.2 + (n : ZMod 4) + 1) : E₁.Dart) = (d.1, d.2 + ((n + 1 : ℕ) : ZMod 4)) :=
          Prod.ext rfl (by push_cast; ring)
        rw [Sum.map_inl, Sum.map_inl, ← e2, ← e]
        exact E'.smooth_fst _ _
      · obtain ⟨b, hb⟩ := E₂.exists_smooth_eq_rot (d.1, d.2 + (n : ZMod 4))
        have e := h.smooth_const b (inr (d.1, d.2 + (n : ZMod 4)))
        rw [Sum.map_inr, hb] at e
        have e2 : ((d.1, d.2 + (n : ZMod 4) + 1) : E₂.Dart) = (d.1, d.2 + ((n + 1 : ℕ) : ZMod 4)) :=
          Prod.ext rfl (by push_cast; ring)
        rw [Sum.map_inr, Sum.map_inr, ← e2, ← e]
        exact E'.smooth_fst _ _
  rcases u with ⟨c, i⟩ | ⟨c, i⟩ <;> rcases v with ⟨c', i'⟩ | ⟨c', i'⟩
  · obtain rfl : c = c' := Sum.inl_injective huv
    have e := key (inl (c, i)) (i' - i).val
    rw [Sum.map_inl, ZMod.natCast_zmod_val] at e
    rw [← e]
    exact congrArg (fun j => (Φ (inl (c, j))).1) (by ring)
  · exact absurd huv Sum.inl_ne_inr
  · exact absurd huv Sum.inr_ne_inl
  · obtain rfl : c = c' := Sum.inr_injective huv
    have e := key (inr (c, i)) (i' - i).val
    rw [Sum.map_inr, ZMod.natCast_zmod_val] at e
    rw [← e]
    exact congrArg (fun j => (Φ (inr (c, j))).1) (by ring)

/-- The crossings of `E'` are the crossings of `E₁` and those of `E₂`. -/
noncomputable def crossingEquiv : E₁.Crossing ⊕ E₂.Crossing ≃ E'.Crossing :=
  Equiv.ofBijective
    (fun c => (Φ (Sum.map (fun c => (c, (0 : ZMod 4))) (fun c => (c, (0 : ZMod 4))) c)).1)
    ⟨fun c c' hcc' => by
        have e := h.fst_eq_of_apply_fst_eq hcc'
        rcases c with c | c <;> rcases c' with c' | c'
        · exact e
        · exact e
        · exact e
        · exact e,
      fun c' => by
        refine ⟨Sum.map Prod.fst Prod.fst (Φ.symm (c', 0)), ?_⟩
        have e : (Φ (Sum.map (fun c => (c, (0 : ZMod 4))) (fun c => (c, (0 : ZMod 4)))
            (Sum.map Prod.fst Prod.fst (Φ.symm (c', 0))))).1 = (Φ (Φ.symm (c', 0))).1 := by
          refine h.apply_fst_eq_of_fst_eq ?_
          rcases Φ.symm (c', 0) with d | d <;> rfl
        rw [Equiv.apply_symm_apply] at e
        exact e⟩

/-- The crossing of `E'` that corresponds to the crossing of a dart of `E₁` or `E₂` is the
crossing of the corresponding dart of `E'`. -/
theorem crossingEquiv_fst (u : E₁.Dart ⊕ E₂.Dart) :
    h.crossingEquiv (Sum.map Prod.fst Prod.fst u) = (Φ u).1 := by
  refine h.apply_fst_eq_of_fst_eq ?_
  rcases u with d | d <;> rfl

/-- An arc of `E₁` that is not cut is an arc of `E'`. -/
theorem edge_symm_inl {d : E₁.Dart} (hd : ∀ p, Sum.elim x₁ (E₁.edge ∘ x₁) p ≠ d) :
    Φ.symm (E'.edge (Φ (inl d))) = inl (E₁.edge d) := by
  rw [h.edge_inl d (fun i => hd (inl i)) (fun i => hd (inr i)), Equiv.symm_apply_apply]

/-- An arc of `E₂` that is not cut is an arc of `E'`. -/
theorem edge_symm_inr {d : E₂.Dart} (hd : ∀ p, Sum.elim x₂ (E₂.edge ∘ x₂) p ≠ d) :
    Φ.symm (E'.edge (Φ (inr d))) = inr (E₂.edge d) := by
  rw [h.edge_inr d (fun i => hd (inl i)) (fun i => hd (inr i)), Equiv.symm_apply_apply]

/-- In `E'` each end of a cut arc of `E₁` is joined to the other end of the cut arc of `E₂` with
the same number. -/
theorem edge_symm_elim_inl (p : Fin k ⊕ Fin k) :
    Φ.symm (E'.edge (Φ (inl (Sum.elim x₁ (E₁.edge ∘ x₁) p)))) =
      inr (Sum.elim x₂ (E₂.edge ∘ x₂) p.swap) := by
  rcases p with i | i
  · rw [Sum.elim_inl, h.edge_x i, Equiv.symm_apply_apply]
    rfl
  · rw [Sum.elim_inr, Function.comp_apply, h.edge_edge_x i, Equiv.symm_apply_apply]
    rfl

/-- In `E'` each end of a cut arc of `E₂` is joined to the other end of the cut arc of `E₁` with
the same number. -/
theorem edge_symm_elim_inr (p : Fin k ⊕ Fin k) :
    Φ.symm (E'.edge (Φ (inr (Sum.elim x₂ (E₂.edge ∘ x₂) p)))) =
      inl (Sum.elim x₁ (E₁.edge ∘ x₁) p.swap) := by
  have e := h.edge_symm_elim_inl p.swap
  rw [Sum.swap_swap] at e
  rw [← e, Equiv.apply_symm_apply, E'.edge_edge, Equiv.symm_apply_apply]

/-- **The circles of two diagrams cut open and glued.**  For states `s₁`, `s₂` of `E₁`, `E₂`,
the closed curves of the corresponding state of `E'` are the closed curves of the resolution
`s₂` of the second cut diagram, together with the closed curves of the first cut diagram in the
state `s₁`, closed up by the pairing of its end points that the resolution `s₂` of the second
cut diagram induces. -/
theorem numCircles_glued (hx₁ : Function.Injective x₁) (hxe₁ : ∀ i j, E₁.edge (x₁ i) ≠ x₁ j)
    (hx₂ : Function.Injective x₂) (hxe₂ : ∀ i j, E₂.edge (x₂ i) ≠ x₂ j) (s₁ : E₁.State)
    (s₂ : E₂.State) :
    E₂.loops + StateCircles.numCircles (fun u => Φ.symm (E'.edge (Φ u)))
        (Sum.map (E₁.smooth s₁) (E₂.smooth s₂)) =
      (E₂.cutOpen hx₂ hxe₂).numCircles s₂ +
        StateCircles.numCircles (E₁.cutOpen hx₁ hxe₁).edge
          (Sum.map (E₁.smooth s₁) (flipPartner ((E₂.cutOpen hx₂ hxe₂).partner s₂))) := by
  classical
  let θ : (Fin k ⊕ Fin k) ⊕ E₁.Dart ≃ (E₁.cutOpen hx₁ hxe₁).Dart :=
    (Equiv.sumCongr (Equiv.sumComm (Fin k) (Fin k)) (Equiv.refl E₁.Dart)).trans
      (Equiv.sumComm (Fin k ⊕ Fin k) E₁.Dart)
  let Γ : (Fin k ⊕ Fin k) ⊕ E₁.Dart → (Fin k ⊕ Fin k) ⊕ E₁.Dart := fun w =>
    θ.symm ((E₁.cutOpen hx₁ hxe₁).edge (θ w))
  have hΓ : ∀ w, Γ (Γ w) = w := fun w => by
    show θ.symm ((E₁.cutOpen hx₁ hxe₁).edge (θ (θ.symm ((E₁.cutOpen hx₁ hxe₁).edge (θ w))))) = w
    rw [Equiv.apply_symm_apply, (E₁.cutOpen hx₁ hxe₁).edge_edge, Equiv.symm_apply_apply]
  have hΓf : ∀ w, Γ w ≠ w := fun w e => by
    have e' : θ (θ.symm ((E₁.cutOpen hx₁ hxe₁).edge (θ w))) = θ w := congrArg θ e
    rw [Equiv.apply_symm_apply] at e'
    exact (E₁.cutOpen hx₁ hxe₁).edge_ne (θ w) e'
  have key := (E₂.cutOpen hx₂ hxe₂).numCircles_add_numCircles_outside s₂
    (E₁.smooth_involutive s₁) (E₁.smooth_ne s₁) hΓ hΓf
  -- the pairing of the end points of the second diagram, closed up by the first diagram
  have d2 : StateCircles.numCircles (Sum.map ((E₂.cutOpen hx₂ hxe₂).partner s₂) (E₁.smooth s₁)) Γ =
      StateCircles.numCircles (E₁.cutOpen hx₁ hxe₁).edge
        (Sum.map (E₁.smooth s₁) (flipPartner ((E₂.cutOpen hx₂ hxe₂).partner s₂))) := by
    rw [Contraction.numCircles_comm]
    refine (Contraction.numCircles_congr _ _ _ _ θ (fun u => ?_) (fun u => ?_)).symm
    · exact Equiv.apply_symm_apply θ _
    · rcases u with q | d
      · show inr ((E₂.cutOpen hx₂ hxe₂).partner s₂ q).swap =
          inr (flipPartner ((E₂.cutOpen hx₂ hxe₂).partner s₂) q.swap)
        rw [flipPartner, Sum.swap_swap]
      · rfl
  -- the darts of the glued diagram
  have hΓ_inl : ∀ q : Fin k ⊕ Fin k, Γ (inl q) = inr (Sum.elim x₁ (E₁.edge ∘ x₁) q.swap) := by
    intro q
    show θ.symm ((E₁.cutOpen hx₁ hxe₁).edge (inr q.swap)) = _
    rw [cutOpen_edge_inr]
    rfl
  have hΓ_att : ∀ p : Fin k ⊕ Fin k, Γ (inr (Sum.elim x₁ (E₁.edge ∘ x₁) p)) = inl p.swap := by
    intro p
    show θ.symm ((E₁.cutOpen hx₁ hxe₁).edge (inl (Sum.elim x₁ (E₁.edge ∘ x₁) p))) = _
    rw [cutOpen_edge_elim]
    rfl
  have hΓ_ne : ∀ d : E₁.Dart, (∀ p, Sum.elim x₁ (E₁.edge ∘ x₁) p ≠ d) →
      Γ (inr d) = inr (E₁.edge d) := by
    intro d hd
    show θ.symm ((E₁.cutOpen hx₁ hxe₁).edge (inl d)) = _
    rw [cutOpen_edge_of_ne E₁ hx₁ hxe₁ hd]
    rfl
  have hα_att : ∀ q : Fin k ⊕ Fin k, (E₂.cutOpen hx₂ hxe₂).outsideEdge (E₁.smooth s₁)
      (inl (Sum.elim x₂ (E₂.edge ∘ x₂) q)) = inr (inl q) := by
    intro q
    show Equiv.sumAssoc _ _ _ (Sum.map (E₂.cutOpen hx₂ hxe₂).edge (E₁.smooth s₁)
      (inl (inl (Sum.elim x₂ (E₂.edge ∘ x₂) q)))) = _
    rw [Sum.map_inl, cutOpen_edge_elim]
    rfl
  have hα_ne : ∀ c : E₂.Dart, (∀ q, Sum.elim x₂ (E₂.edge ∘ x₂) q ≠ c) →
      (E₂.cutOpen hx₂ hxe₂).outsideEdge (E₁.smooth s₁) (inl c) = inl (E₂.edge c) := by
    intro c hc
    show Equiv.sumAssoc _ _ _ (Sum.map (E₂.cutOpen hx₂ hxe₂).edge (E₁.smooth s₁)
      (inl (inl c))) = _
    rw [Sum.map_inl, cutOpen_edge_of_ne E₂ hx₂ hxe₂ hc]
    rfl
  have hα_p : ∀ q : Fin k ⊕ Fin k, (E₂.cutOpen hx₂ hxe₂).outsideEdge (E₁.smooth s₁)
      (inr (inl q)) = inl (Sum.elim x₂ (E₂.edge ∘ x₂) q) := by
    intro q
    show Equiv.sumAssoc _ _ _ (Sum.map (E₂.cutOpen hx₂ hxe₂).edge (E₁.smooth s₁)
      (inl (inr q))) = _
    rw [Sum.map_inl, cutOpen_edge_inr]
    rfl
  have d1 : StateCircles.numCircles ((E₂.cutOpen hx₂ hxe₂).outsideEdge (E₁.smooth s₁))
        (Sum.map ((E₂.cutOpen hx₂ hxe₂).smooth s₂) Γ) =
      StateCircles.numCircles (fun u => Φ.symm (E'.edge (Φ u)))
        (Sum.map (E₁.smooth s₁) (E₂.smooth s₂)) := by
    let j : E₁.Dart ⊕ E₂.Dart → E₂.Dart ⊕ ((Fin k ⊕ Fin k) ⊕ E₁.Dart) :=
      Sum.elim (fun d => inr (inr d)) inl
    let lab : E₂.Dart ⊕ ((Fin k ⊕ Fin k) ⊕ E₁.Dart) → E₁.Dart ⊕ E₂.Dart :=
      Sum.elim inr (Sum.elim (fun q => inr (Sum.elim x₂ (E₂.edge ∘ x₂) q)) inl)
    -- the two kinds of steps of the big system
    have relα : ∀ w w' : E₂.Dart ⊕ ((Fin k ⊕ Fin k) ⊕ E₁.Dart),
        (E₂.cutOpen hx₂ hxe₂).outsideEdge (E₁.smooth s₁) w = w' →
        circleSetoid ((E₂.cutOpen hx₂ hxe₂).outsideEdge (E₁.smooth s₁))
          (Sum.map ((E₂.cutOpen hx₂ hxe₂).smooth s₂) Γ) w w' := by
      intro w w' e
      subst e
      exact Contraction.rel_fst _ _ w
    have relΓ : ∀ w w' : (Fin k ⊕ Fin k) ⊕ E₁.Dart, Γ w = w' →
        circleSetoid ((E₂.cutOpen hx₂ hxe₂).outsideEdge (E₁.smooth s₁))
          (Sum.map ((E₂.cutOpen hx₂ hxe₂).smooth s₂) Γ) (inr w) (inr w') := by
      intro w w' e
      subst e
      exact Contraction.rel_snd _ _ (inr w)
    have relS : ∀ c : E₂.Dart,
        circleSetoid ((E₂.cutOpen hx₂ hxe₂).outsideEdge (E₁.smooth s₁))
          (Sum.map ((E₂.cutOpen hx₂ hxe₂).smooth s₂) Γ) (inl c) (inl (E₂.smooth s₂ c)) := by
      intro c
      have e : (E₂.cutOpen hx₂ hxe₂).smooth s₂ c = E₂.smooth s₂ c :=
        congrFun (cutOpen_smooth E₂ hx₂ hxe₂ s₂) c
      have e' := Contraction.rel_snd ((E₂.cutOpen hx₂ hxe₂).outsideEdge (E₁.smooth s₁))
          (Sum.map ((E₂.cutOpen hx₂ hxe₂).smooth s₂) Γ) (inl c)
      exact e ▸ e'
    refine Contraction.numCircles_eq _ _ _ _ j lab (fun u => ?_) (fun u => ?_) (fun u => ?_)
      (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · rcases u with d | c <;> rfl
    · rcases u with d | c
      · by_cases hd : ∃ p, Sum.elim x₁ (E₁.edge ∘ x₁) p = d
        · obtain ⟨p, rfl⟩ := hd
          rw [h.edge_symm_elim_inl]
          exact Contraction.rel_trans (relΓ _ _ (hΓ_att p)) (relα _ _ (hα_p p.swap))
        · have hd' : ∀ p, Sum.elim x₁ (E₁.edge ∘ x₁) p ≠ d := fun p hp => hd ⟨p, hp⟩
          rw [h.edge_symm_inl hd']
          exact relΓ _ _ (hΓ_ne d hd')
      · by_cases hc : ∃ q, Sum.elim x₂ (E₂.edge ∘ x₂) q = c
        · obtain ⟨q, rfl⟩ := hc
          rw [h.edge_symm_elim_inr]
          exact Contraction.rel_trans (relα _ _ (hα_att q)) (relΓ _ _ (hΓ_inl q))
        · have hc' : ∀ q, Sum.elim x₂ (E₂.edge ∘ x₂) q ≠ c := fun q hq => hc ⟨q, hq⟩
          rw [h.edge_symm_inr hc']
          exact relα _ _ (hα_ne c hc')
    · rcases u with d | c
      · exact relα (inr (inr d)) _ rfl
      · exact relS c
    · rcases w with c | q | d
      · by_cases hc : ∃ q, Sum.elim x₂ (E₂.edge ∘ x₂) q = c
        · obtain ⟨q, rfl⟩ := hc
          exact Or.inl ((congrArg lab (hα_att q)).trans rfl)
        · have hc' : ∀ q, Sum.elim x₂ (E₂.edge ∘ x₂) q ≠ c := fun q hq => hc ⟨q, hq⟩
          exact Or.inr (Or.inl ((congrArg lab (hα_ne c hc')).trans (h.edge_symm_inr hc').symm))
      · exact Or.inl ((congrArg lab (hα_p q)).trans rfl)
      · exact Or.inr (Or.inr rfl)
    · rcases w with c | q | d
      · exact Or.inr (Or.inr (congrArg inr (congrFun (cutOpen_smooth E₂ hx₂ hxe₂ s₂) c)))
      · exact Or.inr (Or.inl ((congrArg (fun w => lab (inr w)) (hΓ_inl q)).trans
          (h.edge_symm_elim_inr q).symm))
      · by_cases hd : ∃ p, Sum.elim x₁ (E₁.edge ∘ x₁) p = d
        · obtain ⟨p, rfl⟩ := hd
          exact Or.inr (Or.inl ((congrArg (fun w => lab (inr w)) (hΓ_att p)).trans
            (h.edge_symm_elim_inl p).symm))
        · have hd' : ∀ p, Sum.elim x₁ (E₁.edge ∘ x₁) p ≠ d := fun p hp => hd ⟨p, hp⟩
          exact Or.inr (Or.inl ((congrArg (fun w => lab (inr w)) (hΓ_ne d hd')).trans
            (h.edge_symm_inl hd').symm))
    · rcases w with c | q | d
      · exact Contraction.rel_refl _ _ _
      · exact relα _ _ (hα_p q)
      · exact Contraction.rel_refl _ _ _
  rw [d2, d1] at key
  exact key.symm

/-- A state of `E'` made of a state of `E₁` and a state of `E₂` smooths the darts as the two
states do. -/
theorem smooth_apply (s₁ : E₁.State) (s₂ : E₂.State) (u : E₁.Dart ⊕ E₂.Dart) :
    E'.smooth (fun c => Sum.elim s₁ s₂ (h.crossingEquiv.symm c)) (Φ u) =
      Φ (Sum.map (E₁.smooth s₁) (E₂.smooth s₂) u) := by
  have e : h.crossingEquiv.symm (Φ u).1 = Sum.map Prod.fst Prod.fst u := by
    rw [← h.crossingEquiv_fst u, Equiv.symm_apply_apply]
  have e2 : E'.smooth (fun c => Sum.elim s₁ s₂ (h.crossingEquiv.symm c)) (Φ u) =
      E'.smooth (fun _ => Sum.elim s₁ s₂ (Sum.map Prod.fst Prod.fst u)) (Φ u) := by
    show (if E'.isOver (Φ u) = Sum.elim s₁ s₂ (h.crossingEquiv.symm (Φ u).1) then _ else _) =
      (if E'.isOver (Φ u) = Sum.elim s₁ s₂ (Sum.map Prod.fst Prod.fst u) then _ else _)
    rw [e]
  rw [e2, h.smooth_const]
  rcases u with d | d <;> rfl

/-- The circles of a state of `E'` made of a state of `E₁` and a state of `E₂`. -/
theorem numCircles_elim (hx₁ : Function.Injective x₁) (hxe₁ : ∀ i j, E₁.edge (x₁ i) ≠ x₁ j)
    (hx₂ : Function.Injective x₂) (hxe₂ : ∀ i j, E₂.edge (x₂ i) ≠ x₂ j) (s₁ : E₁.State)
    (s₂ : E₂.State) :
    E'.numCircles (fun c => Sum.elim s₁ s₂ (h.crossingEquiv.symm c)) =
      E₁.loops + ((E₂.cutOpen hx₂ hxe₂).numCircles s₂ +
        StateCircles.numCircles (E₁.cutOpen hx₁ hxe₁).edge
          (Sum.map (E₁.smooth s₁) (flipPartner ((E₂.cutOpen hx₂ hxe₂).partner s₂)))) := by
  rw [E'.numCircles_eq, h.loops, ← h.numCircles_glued hx₁ hxe₁ hx₂ hxe₂ s₁ s₂,
    Contraction.numCircles_congr E'.edge (E'.smooth _) (fun u => Φ.symm (E'.edge (Φ u)))
      (Sum.map (E₁.smooth s₁) (E₂.smooth s₂)) Φ (fun u => Equiv.apply_symm_apply Φ _)
      (fun u => (h.smooth_apply s₁ s₂ u).symm)]
  omega

/-- **The bracket of two diagrams cut open and glued.**  If every resolution of the two cut
diagrams pairs the end points without crossings, the Kauffman state sum of the glued diagram is
the closure of the product of the brackets of the two cut diagrams. -/
theorem bracketAt_eq (hx₁ : Function.Injective x₁) (hxe₁ : ∀ i j, E₁.edge (x₁ i) ≠ x₁ j)
    (hx₂ : Function.Injective x₂) (hxe₂ : ∀ i j, E₂.edge (x₂ i) ≠ x₂ j) {R : Type*} [CommRing R]
    (A : Rˣ) (hd₁ : ∀ s, IsDiagram ((E₁.cutOpen hx₁ hxe₁).partner s))
    (hd₂ : ∀ s, IsDiagram ((E₂.cutOpen hx₂ hxe₂).partner s)) :
    LinkPoly.bracketAt A E' =
      markovTrace R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) k
        (compose (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ((E₁.cutOpen hx₁ hxe₁).kauffmanSumAt A)
          ((E₂.cutOpen hx₂ hxe₂).kauffmanSumAt A)) := by
  classical
  -- closing a product with a diagram on the right
  have hswap : ∀ (x : Diagram k k →₀ R) (g : Diagram k k),
      pairSum (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) Sum.swap
          (compose (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) x (Finsupp.single g 1)) =
        pairSum (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) (flipPartner g.1) x := by
    intro x g
    have e := pairSum_compose_single_right (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) x g
      (isPairing_idPartner k)
    rw [(stack_idPartner_left (isPairing_flipPartner g.isPairing)).1,
      (stack_idPartner_left (isPairing_flipPartner g.isPairing)).2, pow_zero, one_mul] at e
    exact e
  have hW₂ : (E₂.cutOpen hx₂ hxe₂).kauffmanSumAt A =
      ∑ s : (E₂.cutOpen hx₂ hxe₂).State,
        Finsupp.single ((E₂.cutOpen hx₂ hxe₂).pairing s (hd₂ s))
          ((A : R) ^ (Finset.univ.filter fun c => s c = false).card *
            ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
            (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (E₂.cutOpen hx₂ hxe₂).numCircles s) := by
    unfold TangleB.RawPD.kauffmanSumAt
    exact Finset.sum_congr rfl fun s _ => dif_pos (hd₂ s)
  have hC : ∀ κ : Fin k ⊕ Fin k → Fin k ⊕ Fin k, (E₁.cutOpen hx₁ hxe₁).closedSumAt A κ =
      ∑ s : E₁.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
          (E₁.loops + StateCircles.numCircles (E₁.cutOpen hx₁ hxe₁).edge
            (Sum.map (E₁.smooth s) κ)) := by
    intro κ
    unfold TangleB.RawPD.closedSumAt
    refine Finset.sum_congr rfl fun s _ => ?_
    have e := cutOpen_smooth E₁ hx₁ hxe₁ s
    rw [e]
    rfl
  have hR : pairSum (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) Sum.swap
        (compose (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ((E₁.cutOpen hx₁ hxe₁).kauffmanSumAt A)
          ((E₂.cutOpen hx₂ hxe₂).kauffmanSumAt A) : Diagram k k →₀ R) =
      ∑ s : E₂.State,
        (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
            ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
            (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (E₂.cutOpen hx₂ hxe₂).numCircles s *
          (E₁.cutOpen hx₁ hxe₁).closedSumAt A
            (flipPartner ((E₂.cutOpen hx₂ hxe₂).partner s)) := by
    rw [hW₂, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hκ := isPairing_flipPartner ((E₂.cutOpen hx₂ hxe₂).pairing s (hd₂ s)).isPairing
    rw [← Finsupp.smul_single_one, map_smul, map_smul, smul_eq_mul, hswap]
    congr 1
    exact TangleB.RawPD.pairSum_kauffmanSumAt A (E₁.cutOpen hx₁ hxe₁) hd₁ hκ.1
      (fun p e => (hκ.2 p).1 e)
  refine Eq.trans ?_ ((markovTrace_eq_pairSum _ k _).trans hR).symm
  unfold LinkPoly.bracketAt
  rw [← Equiv.sum_comp ((Equiv.sumArrowEquivProdArrow E₁.Crossing E₂.Crossing Bool).symm.trans
    (Equiv.arrowCongr h.crossingEquiv (Equiv.refl Bool))), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [hC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  have e1 : ((Equiv.sumArrowEquivProdArrow E₁.Crossing E₂.Crossing Bool).symm.trans
      (Equiv.arrowCongr h.crossingEquiv (Equiv.refl Bool))) (s₁, s₂) =
      fun c => Sum.elim s₁ s₂ (h.crossingEquiv.symm c) := rfl
  rw [e1, h.numCircles_elim hx₁ hxe₁ hx₂ hxe₂ s₁ s₂, card_filter_sumElim, card_filter_sumElim,
    pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

end IsCutSum

end PD

end Diagram
