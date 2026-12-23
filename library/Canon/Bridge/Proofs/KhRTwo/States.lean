/-
Circles of the states of a code.
-/
import Canon.Bridge.Proofs.LevineZemke.CarriedDots

/-!
# Circles of states

Two slots of a code are on one circle of a state when edges and smoothings join them.

## Main results

* `KhRTwo.circleThrough_eq_iff`: slots on one circle.
* `KhRTwo.markedCircle_surjective`: every circle has a marked point.
* `KhRTwo.markedCircle_eq_inr_iff`: a free circle is its own marked point.
-/

noncomputable section

open Function Relation
open Canon.LinkHomology (MarkedPoint markedCircle)

namespace KhRTwo

/-- What two injective maps reach from an element is its orbit. -/
theorem mem_closureUnder_iff {α : Type*} [Fintype α] [DecidableEq α] {f g : α → α}
    (hf : Injective f) (hg : Injective g) {x y : α} :
    y ∈ Canon.closureUnder f g x ↔ EqvGen (fun a b => f a = b ∨ g a = b) x y := by
  set step : Finset α → Finset α := fun S => S ∪ S.image f ∪ S.image g with hstep
  have hmem : ∀ {S y}, y ∈ step S ↔ y ∈ S ∨ (∃ z ∈ S, f z = y) ∨ ∃ z ∈ S, g z = y := by
    simp [hstep]
  have hle : ∀ S, S ⊆ step S := fun S y h => hmem.2 (.inl h)
  have hfix : ∀ n, step (step^[n] {x}) = step^[n] {x} ∨ n < (step^[n] {x}).card := by
    intro n
    induction n with
    | zero => exact .inr (by simp)
    | succ n ih =>
      rw [iterate_succ_apply']
      by_cases h : step (step^[n] {x}) = step^[n] {x}
      · exact .inl (congrArg step h)
      · exact .inr ((Nat.succ_le_of_lt (ih.resolve_left h)).trans_lt
          (Finset.card_lt_card ((hle _).ssubset_of_ne (Ne.symm h))))
  have h : step (Canon.closureUnder f g x) = Canon.closureUnder f g x :=
    (hfix (Fintype.card α)).resolve_right (Finset.card_le_univ _).not_gt
  constructor
  · suffices key : ∀ n, ∀ y ∈ step^[n] {x}, EqvGen (fun a b => f a = b ∨ g a = b) x y from
      key _ y
    intro n
    induction n with
    | zero => exact fun y hy => Finset.mem_singleton.1 hy ▸ .refl _
    | succ n ih =>
      intro y hy
      rw [iterate_succ_apply'] at hy
      rcases hmem.1 hy with hy | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      exacts [ih y hy, .trans _ _ _ (ih z hz) (.rel _ _ (.inl rfl)),
        .trans _ _ _ (ih z hz) (.rel _ _ (.inr rfl))]
  · suffices key : ∀ a b, EqvGen (fun a b => f a = b ∨ g a = b) a b →
        (a ∈ Canon.closureUnder f g x ↔ b ∈ Canon.closureUnder f g x) from fun hy => by
      refine (key _ _ hy).1 ?_
      have hn : ∀ n, x ∈ step^[n] {x} := fun n => by
        induction n with
        | zero => exact Finset.mem_singleton_self x
        | succ n ih => exact iterate_succ_apply' step n _ ▸ hle _ ih
      exact hn _
    -- an injective map of a finite set to itself comes from nowhere else
    have back : ∀ {k : α → α}, Injective k → (∀ a ∈ Canon.closureUnder f g x,
        k a ∈ Canon.closureUnder f g x) → ∀ a, a ∈ Canon.closureUnder f g x ↔
          k a ∈ Canon.closureUnder f g x := fun hk hc a => ⟨hc a, fun ha => by
      rw [← Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hc)
        (Finset.card_image_of_injective _ hk).ge] at ha
      exact hk.mem_finset_image.1 ha⟩
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact back hf (fun a ha => h ▸ hmem.2 (.inr (.inl ⟨a, ha, rfl⟩))) a
      · exact back hg (fun a ha => h ▸ hmem.2 (.inr (.inr ⟨a, ha, rfl⟩))) a
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'

variable {D : Canon.UnorientedDiagram} (B : Finset (Fin D.numCrossings))

/-- Smoothings join slots in pairs. -/
theorem smoothPartner_involutive : Involutive (D.smoothPartner B) := by
  rintro ⟨c, s⟩
  by_cases h : c ∈ B <;> simp only [Canon.UnorientedDiagram.smoothPartner, h, if_true, if_false,
    Prod.mk.injEq, true_and] <;> fin_cases s <;> rfl

/-- Slots are on one circle of a state when edges and smoothings join them. -/
theorem circleThrough_eq_iff {x y : Fin D.numCrossings × Fin 4} :
    D.circleThrough B x = D.circleThrough B y ↔
      EqvGen (fun a b => D.edge a = b ∨ D.smoothPartner B a = b) x y := by
  have key : ∀ {x y}, y ∈ D.circleSlots B x ↔ _ :=
    mem_closureUnder_iff D.edge.injective (smoothPartner_involutive B).injective
  refine ⟨fun h => key.1 ?_, fun h => congrArg Sum.inl (Subtype.ext (Finset.ext fun z => ?_))⟩
  · rw [show D.circleSlots B x = D.circleSlots B y from
      congrArg Subtype.val (Sum.inl_injective h)]
    exact key.2 (.refl y)
  · exact key.trans (Iff.trans
      ⟨fun h' => .trans _ _ _ (.symm _ _ h) h', fun h' => .trans _ _ _ h h'⟩ key.symm)

/-- Every circle has a marked point. -/
theorem markedCircle_surjective : Surjective fun p : MarkedPoint D => markedCircle p B := by
  rintro (⟨S, hS⟩ | k)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
    exact ⟨.inl x, rfl⟩
  · exact ⟨.inr k, rfl⟩

/-- A free circle is its own marked point. -/
theorem markedCircle_eq_inr_iff {p : MarkedPoint D} {k : Fin D.numFreeCircles} :
    markedCircle p B = .inr k ↔ p = .inr k := by
  rcases p with x | j
  · exact iff_of_false Sum.inl_ne_inr Sum.inl_ne_inr
  · exact Sum.inr_injective.eq_iff.trans Sum.inr_injective.eq_iff.symm

end KhRTwo

end
