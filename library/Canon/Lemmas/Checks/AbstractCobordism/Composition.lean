/-
Products and gluings of abstract cobordisms.
-/
import Canon.Lemmas.Checks.AbstractCobordism.Gluing
import Canon.Lemmas.OpenClosedTFT.Marked.DatumCylinder

/-!
# Identity and composition of abstract cobordisms

The identity and the composition of `BarNatan.Cobordism` are those of surfaces: the record of a
product with an interval is the identity, and the record of a surface glued from two cobordisms
placed atop each other is the composite of their records.

## Main results

* `Checks.AbstractCobordism.isRecord_cylinder`: the record of a product.
* `Checks.AbstractCobordism.isRecord_comp`: the record of a gluing.
-/

open Set Function

noncomputable section

namespace Checks.AbstractCobordism

open BarNatan OpenClosedTFT
open SurfaceDatum (middleSwap involutive_middleSwap middleSwap_eq_self_iff)

variable {k : ℕ} {O O' O'' : Smoothing k} {X Y Z : CompactOrientedCurve}

/-- Two boundary points name the same arc exactly when they are its ends. -/
theorem arcAt_eq_iff (O : Smoothing k) (i j : Fin k) :
    arcAt O i = arcAt O j ↔ j = i ∨ j = O.pair i := by
  have hor : ∀ i, (arcAt O i : Fin k) = i ∨ (arcAt O i : Fin k) = O.pair i := fun i => by
    by_cases hi : Even (i : ℕ)
    · exact Or.inl (congrArg Subtype.val (arcAt_coe O ⟨i, hi⟩))
    · exact Or.inr (arcAt_of_not_even O hi)
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    rcases hor i with hi | hi <;> rcases hor j with hj | hj <;> rw [hi, hj] at h'
    · exact Or.inl h'.symm
    · exact Or.inr (by rw [h', O.pair_pair])
    · exact Or.inr h'.symm
    · exact Or.inl (by rw [← O.pair_pair j, ← h', O.pair_pair])
  · rintro (rfl | rfl)
    exacts [rfl, (arcAt_pair O i).symm]

/-- **The identity.**  The product of an interval with a curve drawn as `O` prescribes is a
cobordism from `O` to `O`, and its record is the identity of `O`. -/
theorem isRecord_cylinder (P : Drawing O X) : HasSides (OpenClosedBordism.cylinder X) P P ∧
    IsRecord (OpenClosedBordism.cylinder X) P P (Cobordism.id O) := by
  refine (hasSides_and_isRecord_iff (MarkedSurface.hasDatum_cylinder P)).2
    ⟨?_, fun _ => rfl, ?_, fun _ => rfl, fun g => ?_⟩
  · refine Equiv.ext ?_
    rintro (a | a)
    · exact congrArg Sum.inr (Subtype.ext (O.pair_pair a).symm)
    · rfl
  · have hl : ∀ l m : O.Loop, (Sum.inl l : O.Loop ⊕ Start k) = .inl m ↔ l = m := fun _ _ =>
      Sum.inl_injective.eq_iff
    rintro (i | l | l) (j | m | m)
    · exact (Cobordism.id_rel_inl_iff O i j).trans
        ((arcAt_eq_iff O i j).symm.trans Sum.inr_injective.eq_iff.symm)
    · exact iff_of_false Sum.inl_ne_inr Sum.inr_ne_inl
    · exact iff_of_false Sum.inl_ne_inr Sum.inr_ne_inl
    · exact iff_of_false Sum.inr_ne_inl Sum.inl_ne_inr
    · exact (Cobordism.id_rel_inr_iff O (.inl l) (.inl m)).trans (hl l m).symm
    · exact (Cobordism.id_rel_inr_iff O (.inl l) (.inr m)).trans (hl l m).symm
    · exact iff_of_false Sum.inr_ne_inl Sum.inl_ne_inr
    · exact (Cobordism.id_rel_inr_iff O (.inr l) (.inl m)).trans (hl l m).symm
    · exact (Cobordism.id_rel_inr_iff O (.inr l) (.inr m)).trans (hl l m).symm
  · refine Eq.symm (Nat.card_eq_zero.2 (Or.inl ⟨?_⟩))
    rintro ⟨l | a, hp, -⟩
    · exact hp ⟨.inr (.inl l), rfl⟩
    · exact hp ⟨.inl a, congrArg Sum.inr (arcAt_coe O a)⟩

/-- **Composition.**  If `V` is glued from the cobordism `W₁` from `O` to `O'` and the cobordism
`W₂` from `O'` to `O''` placed atop it, then `V` is a cobordism from `O` to `O''`, and its record
is the composite of those of `W₁` and `W₂`. -/
theorem isRecord_comp {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : OpenClosedBordism.IsGluing W₁ W₂ V j₁ j₂) {P : Drawing O X} {Q : Drawing O' Y}
    {R : Drawing O'' Z} {C₁ : Cobordism O O'} {C₂ : Cobordism O' O''} (h₁ : HasSides W₁ P Q)
    (hC₁ : IsRecord W₁ P Q C₁) (h₂ : HasSides W₂ Q R) (hC₂ : IsRecord W₂ Q R C₂) :
    HasSides V P R ∧ IsRecord V P R (C₁.comp C₂) := by
  obtain ⟨d₁, hd₁⟩ := (MarkedSurface.ofBordism W₁ P Q.reverse).exists_hasDatum
  obtain ⟨d₂, hd₂⟩ := (MarkedSurface.ofBordism W₂ Q R.reverse).exists_hasDatum
  have hinj : ∀ A B C : Type, Injective (Sum.map Sum.inl Sum.inr : A ⊕ C → (A ⊕ B) ⊕ (B ⊕ C)) :=
    fun _ _ _ => Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inr_injective⟩
  have hran : ∀ A B C : Type, range (Sum.map Sum.inl Sum.inr : A ⊕ C → (A ⊕ B) ⊕ (B ⊕ C)) =
      {x | middleSwap A B C x = x} := fun _ _ _ => Set.ext fun x => (middleSwap_eq_self_iff x).symm
  obtain ⟨e, he⟩ := (d₁.disjointUnion d₂).exists_isContraction involutive_middleSwap
    involutive_middleSwap (hinj _ _ _) (hinj _ _ _) (hran _ _ _) (hran _ _ _)
  exact (hasSides_and_isRecord_iff (MarkedSurface.hasDatum_of_isGluing h hd₁ hd₂ he)).2
    (IsGlued.describes ((hasSides_and_isRecord_iff hd₁).1 ⟨h₁, hC₁⟩)
      ((hasSides_and_isRecord_iff hd₂).1 ⟨h₂, hC₂⟩) he)

end Checks.AbstractCobordism
