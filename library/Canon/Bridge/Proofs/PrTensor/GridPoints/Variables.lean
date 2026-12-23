import Canon.Lemmas.PrOperad.Multilinear
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Functors that depend on some of their variables

Functors of several variables that depend only on some of the variables, and are cocontinuous and
linear in each of these.

## Main definitions

* `PrTensor.IsFunctorOf`: a functor depends only on given variables.
-/

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace PrTensor

variable {k : Type w} [CommRing k] {I : Type} [DecidableEq I] {C : I → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] {D D₁ D₂ : Type u}
  [Category.{v} D] [Category.{v} D₁] [Category.{v} D₂] [Preadditive D] [Preadditive D₁]
  [Preadditive D₂] [Linear k D] [Linear k D₁] [Linear k D₂]

/-- Two functors of several variables, cocontinuous in each, without a common variable, substituted
in a functor of two variables that is cocontinuous in each, give one that is cocontinuous in each
variable. -/
theorem isCocontinuousMultilinear_prod' {I₁ I₂ : Type} [DecidableEq I₁] [DecidableEq I₂]
    {ι₁ : I₁ → I} {ι₂ : I₂ → I} (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (h : ∀ i₁ i₂, ι₁ i₁ ≠ ι₂ i₂) (h' : ∀ i, (∃ i₁, ι₁ i₁ = i) ∨ ∃ i₂, ι₂ i₂ = i)
    {G₁ : (∀ i, C (ι₁ i)) ⥤ D₁} (hG₁ : IsCocontinuousMultilinear k G₁)
    {G₂ : (∀ i, C (ι₂ i)) ⥤ D₂} (hG₂ : IsCocontinuousMultilinear k G₂) {T : D₁ ⥤ D₂ ⥤ D}
    (hT₁ : ∀ X, (T.obj X).Additive ∧ (T.obj X).Linear k ∧
      PreservesColimitsOfSize.{v, v} (T.obj X))
    (hT₂ : ∀ Y, (T.flip.obj Y).Additive ∧ (T.flip.obj Y).Linear k ∧
      PreservesColimitsOfSize.{v, v} (T.flip.obj Y)) :
    IsCocontinuousMultilinear k
      ((Pi.comap C ι₁ ⋙ G₁).prod' (Pi.comap C ι₂ ⋙ G₂) ⋙ Functor.uncurry.obj T) := by
  refine isCocontinuousMultilinear_of_forall_iso k _ fun i x => ?_
  obtain ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ := h' i
  · obtain ⟨_, _, _⟩ := hG₁ i₁ fun i => x (ι₁ i)
    obtain ⟨_, _, _⟩ := hT₂ (G₂.obj fun i => x (ι₂ i))
    refine ⟨(single (fun i => x (ι₁ i)) i₁ ⋙ G₁) ⋙ T.flip.obj (G₂.obj fun i => x (ι₂ i)),
      inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
    refine ?_ ≪≫ eqToIso (congrArg₂ (fun P Q => (P ⋙ G₁).prod' (Q ⋙ G₂) ⋙ Functor.uncurry.obj T)
      (single_comp_comap x h₁ i₁) (single_comp_comap_of_forall_ne x ι₂ (ι₁ i₁) (h i₁))).symm
    exact NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp
  · obtain ⟨_, _, _⟩ := hG₂ i₂ fun i => x (ι₂ i)
    obtain ⟨_, _, _⟩ := hT₁ (G₁.obj fun i => x (ι₁ i))
    refine ⟨(single (fun i => x (ι₂ i)) i₂ ⋙ G₂) ⋙ T.obj (G₁.obj fun i => x (ι₁ i)),
      inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
    refine ?_ ≪≫ eqToIso (congrArg₂ (fun P Q => (P ⋙ G₁).prod' (Q ⋙ G₂) ⋙ Functor.uncurry.obj T)
      (single_comp_comap_of_forall_ne x ι₁ (ι₂ i₂) fun i₁ => (h i₁ i₂).symm)
      (single_comp_comap x h₂ i₂)).symm
    exact NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp

variable (k) in
/-- The functor `F` of several variables *depends only on the variables in `A`*, and it is
cocontinuous and linear in each of them. -/
def IsFunctorOf (A : I → Prop) (F : (∀ i, C i) ⥤ D) : Prop :=
  ∃ G : (∀ i : {i // A i}, C i.1) ⥤ D, IsCocontinuousMultilinear k G ∧
    F = Pi.comap C Subtype.val ⋙ G

/-- A constant functor depends on no variable. -/
theorem isFunctorOf_const (d : D) :
    IsFunctorOf k (fun _ => False) ((Functor.const (∀ i, C i)).obj d) :=
  ⟨(Functor.const _).obj d, fun i => i.2.elim, rfl⟩

/-- The projection to a variable depends on this variable alone. -/
theorem isFunctorOf_eval (i : I) : IsFunctorOf k (fun j => j = i) (Pi.eval C i) := by
  refine ⟨Pi.eval (fun j : {j // j = i} => C j.1) ⟨i, rfl⟩, ?_, rfl⟩
  rintro ⟨_, rfl⟩ x
  rw [single_comp_eval_self]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Composition with a cocontinuous linear functor does not change the variables. -/
theorem IsFunctorOf.comp {A : I → Prop} {F : (∀ i, C i) ⥤ D₁} (h : IsFunctorOf k A F) (H : D₁ ⥤ D)
    [H.Additive] [H.Linear k] [PreservesColimitsOfSize.{v, v} H] : IsFunctorOf k A (F ⋙ H) := by
  obtain ⟨G, hG, rfl⟩ := h
  refine ⟨G ⋙ H, fun i x => ?_, rfl⟩
  obtain ⟨_, _, _⟩ := hG i x
  exact ⟨inferInstanceAs ((single x i ⋙ G) ⋙ H).Additive,
    inferInstanceAs (((single x i ⋙ G) ⋙ H).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{v, v} ((single x i ⋙ G) ⋙ H))⟩

/-- A functor of two variables, applied to functors of disjoint sets of variables, depends on all of
these. -/
theorem IsFunctorOf.prod {A₁ A₂ A : I → Prop} (hA : ∀ i, A i ↔ A₁ i ∨ A₂ i)
    (hA' : ∀ i, A₁ i → ¬ A₂ i) {F₁ : (∀ i, C i) ⥤ D₁} (h₁ : IsFunctorOf k A₁ F₁)
    {F₂ : (∀ i, C i) ⥤ D₂} (h₂ : IsFunctorOf k A₂ F₂) {T : D₁ ⥤ D₂ ⥤ D}
    (hT₁ : ∀ X, (T.obj X).Additive ∧ (T.obj X).Linear k ∧
      PreservesColimitsOfSize.{v, v} (T.obj X))
    (hT₂ : ∀ Y, (T.flip.obj Y).Additive ∧ (T.flip.obj Y).Linear k ∧
      PreservesColimitsOfSize.{v, v} (T.flip.obj Y)) :
    IsFunctorOf k A (F₁.prod' F₂ ⋙ Functor.uncurry.obj T) := by
  obtain ⟨G₁, hG₁, rfl⟩ := h₁
  obtain ⟨G₂, hG₂, rfl⟩ := h₂
  refine ⟨_, isCocontinuousMultilinear_prod' (C := fun i : {i // A i} => C i.1)
    (ι₁ := fun i : {i // A₁ i} => ⟨i.1, (hA _).2 (.inl i.2)⟩)
    (ι₂ := fun i : {i // A₂ i} => ⟨i.1, (hA _).2 (.inr i.2)⟩)
    (fun i j h => Subtype.ext (congrArg (fun i : {i // A i} => i.1) h))
    (fun i j h => Subtype.ext (congrArg (fun i : {i // A i} => i.1) h))
    (fun i j h => hA' _ i.2 ((congrArg (fun i : {i // A i} => i.1) h : i.1 = j.1) ▸ j.2))
    (fun i => ((hA _).1 i.2).imp (fun h => ⟨⟨i.1, h⟩, rfl⟩) fun h => ⟨⟨i.1, h⟩, rfl⟩)
    hG₁ hG₂ hT₁ hT₂, rfl⟩

/-- The set of variables can be described in another way. -/
theorem IsFunctorOf.congr {A B : I → Prop} (h : ∀ i, A i ↔ B i) {F : (∀ i, C i) ⥤ D}
    (hF : IsFunctorOf k A F) : IsFunctorOf k B F := by
  obtain rfl : A = B := funext fun i => propext (h i)
  exact hF

end PrTensor
