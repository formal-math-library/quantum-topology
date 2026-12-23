import Canon.CategoryTheory.Triangulated.Filtered
import Mathlib.CategoryTheory.ComposableArrows.Basic

universe w v u

open CategoryTheory Limits Opposite CochainComplex ZeroObject

/-- `ℤ̄ = ℤ ∪ {-∞, +∞}`. -/
local notation "ℤ∞" => WithBot (WithTop ℤ)

namespace FilteredDerivedCategory.ForgetSanity

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The step index: `0` on `i ≤ p`, `1` on `i > p`. -/
def stepIndex (p : ℤ) (i : ℤ∞) : Fin 2 := if i ≤ ((p : WithTop ℤ) : ℤ∞) then 0 else 1

lemma stepIndex_monotone (p : ℤ) : Monotone (stepIndex p) := by
  intro i j h
  unfold stepIndex
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Fin.zero_le _
  · exact absurd (h.trans h2) h1
  · exact le_rfl

/-- The arrow `0 ⟶ K` in the opposite category, as a functor `Fin 2 ⥤ C(A)ᵒᵖ`. -/
noncomputable abbrev arrowOp (K : CochainComplex C ℤ) : ComposableArrows (CochainComplex C ℤ)ᵒᵖ 1 :=
  ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K).op

lemma mono_arrowOp_map (K : CochainComplex C ℤ) :
    ∀ (a b : Fin 2) (u : a ⟶ b), Mono ((arrowOp K).map u).unop
  | 0, 0, u => by rw [Subsingleton.elim u (𝟙 _), CategoryTheory.Functor.map_id, unop_id]; infer_instance
  | 1, 1, u => by rw [Subsingleton.elim u (𝟙 _), CategoryTheory.Functor.map_id, unop_id]; infer_instance
  | 0, 1, _ => mono_of_source_iso_zero _ (Iso.refl _)
  | 1, 0, u => absurd (leOfHom u) (by decide)

lemma isIso_arrowOp_map (K : CochainComplex C ℤ) (a b : Fin 2) (u : a ⟶ b) (h : a = b) :
    IsIso ((arrowOp K).map u).unop := by
  subst h
  rw [Subsingleton.elim u (𝟙 _), CategoryTheory.Functor.map_id, unop_id]
  infer_instance

/-- `K` placed in filtration degree `p`: `F^i K = K` for `i ≤ p`, `F^i K = 0` for `i > p`. -/
noncomputable def placed (K : CochainComplex C ℤ) (p : ℤ) : Filtered C :=
  ⟨(stepIndex_monotone p).functor.op ⋙ (arrowOp K).leftOp,
    ⟨fun _ _ _ ↦ mono_arrowOp_map K _ _ _, p, p + 1,
      fun i hi ↦ isIso_arrowOp_map K _ _ _ (by
        change stepIndex p ⊥ = stepIndex p i
        rw [show stepIndex p ⊥ = 0 from if_pos bot_le, show stepIndex p i = 0 from if_pos hi]),
      fun i hi ↦ by
        change IsZero (Opposite.unop ((arrowOp K).obj (stepIndex p i)))
        have : stepIndex p i = 1 := if_neg fun h ↦ absurd
          (WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 (hi.trans h))) (by omega)
        rw [this]
        exact isZero_zero _⟩⟩

lemma placed_obj_of_le (K : CochainComplex C ℤ) (p : ℤ) (i : ℤ∞)
    (hi : i ≤ ((p : WithTop ℤ) : ℤ∞)) : (placed K p).obj.obj (op i) = K := by
  change Opposite.unop ((arrowOp K).obj (stepIndex p i)) = K
  rw [show stepIndex p i = 0 from if_pos hi]
  rfl

lemma isZero_placed_obj (K : CochainComplex C ℤ) (p : ℤ) (i : ℤ∞)
    (hi : ¬ i ≤ ((p : WithTop ℤ) : ℤ∞)) : IsZero ((placed K p).obj.obj (op i)) := by
  change IsZero (Opposite.unop ((arrowOp K).obj (stepIndex p i)))
  rw [show stepIndex p i = 1 from if_neg hi]
  exact isZero_zero _

variable [HasDerivedCategory.{w} C]

/-- `ω` is the underlying complex: on every filtered complex `X`, `ω X ≅ X(-∞) = K` in `DA`.
Catalogue: rt-con-forgetful-functor-omega-dfa-da. -/
theorem forget_obj_iso (X : Filtered C) :
    Nonempty ((forget C).obj ((Filtered.quasiIso C).Q.obj X) ≅
      DerivedCategory.Q.obj (X.obj.obj (op ⊥))) :=
  ⟨Iso.refl _⟩

/-- `ω` forgets the filtration: `K` placed in any filtration degree `p` (in particular `p < 0`,
where `F^0 K = 0`) is sent to `K`.
Catalogue: rt-con-forgetful-functor-omega-dfa-da. -/
theorem forget_placed (K : CochainComplex C ℤ) (p : ℤ) :
    Nonempty ((forget C).obj ((Filtered.quasiIso C).Q.obj (placed K p)) ≅
      DerivedCategory.Q.obj K) :=
  ⟨DerivedCategory.Q.mapIso (eqToIso (placed_obj_of_le K p ⊥ bot_le))⟩

/-- `F^0` of a complex placed in filtration degree `-1` is zero: `F^0 K = F^0 K⟨-1⟩ = 0`.
Catalogue: rt-con-functor-f-0-dfa-dfa. -/
theorem isZero_forget_filtrationPart_placed_neg (K : CochainComplex C ℤ) :
    IsZero ((forget C).obj ((filtrationPart C 0).obj
      ((Filtered.quasiIso C).Q.obj (placed K (-1))))) := by
  refine Functor.map_isZero DerivedCategory.Q (isZero_placed_obj K (-1) _ ?_)
  show ¬ max (⊥ : ℤ∞) _ ≤ _
  rw [max_eq_right bot_le]
  exact fun h ↦ absurd (WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 h)) (by omega)

/-- `F^0` of a complex placed in filtration degree `0` has underlying complex `K`
(`F^0 K⟨0⟩ = K`): `F^0` is the `0`-th step, not the `1`-st.
Catalogue: rt-con-functor-f-0-dfa-dfa. -/
theorem forget_filtrationPart_placed_zero (K : CochainComplex C ℤ) :
    Nonempty ((forget C).obj ((filtrationPart C 0).obj
      ((Filtered.quasiIso C).Q.obj (placed K 0))) ≅ DerivedCategory.Q.obj K) := by
  refine ⟨DerivedCategory.Q.mapIso (eqToIso (placed_obj_of_le K 0 _ ?_))⟩
  show max (⊥ : ℤ∞) _ ≤ _
  rw [max_eq_right bot_le]

end FilteredDerivedCategory.ForgetSanity
