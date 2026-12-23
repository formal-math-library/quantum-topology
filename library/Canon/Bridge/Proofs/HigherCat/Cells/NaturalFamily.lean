/-
Families of monoidal products from natural families along the span of a functor from Segal's
category.
-/
import Canon.Lemmas.HigherCat.HoCat
import Canon.TensorCat.TC.Presentation

/-!
# Families of monoidal products from natural families

A family that is natural along the two Segal maps and the multiplication of a functor from Segal's
category, in the sense of `TensorCat.TCPresentation.IsNaturalComposite`, is a family of monoidal
products in the sense of `TensorCat.IsSymmetricTensorFamily` when no exchanges are prescribed:
an invertible arrow becomes an isomorphism of the homotopy category and a commuting square of
arrows a commuting square.

* `HigherCat.isSymmetricTensorFamily_of_isNaturalComposite`
-/

noncomputable section

universe u

open CategoryTheory HigherCat.NUpleSimplicialSpace
open TensorCat (IsCompositeArrow foldMorphism)
open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare IsNaturalComposite)

namespace HigherCat

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- A composite arrow has the composite class. -/
theorem hoCat_homMk_comp_of_isCompositeArrow {x y z : X.Obj} {f : (X.homSpace x y).Obj}
    {g : (X.homSpace y z).Obj} {h : (X.homSpace x z).Obj} (H : IsCompositeArrow X f g h) :
    hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk h := by
  obtain ⟨t, h₁, h₂, h₃⟩ := H
  rw [← hoCat.homMk_eq_of_isEquivalentObj h₁, ← hoCat.homMk_eq_of_isEquivalentObj h₂,
    ← hoCat.homMk_eq_of_isEquivalentObj h₃, hoCat.homMk_comp]

/-- A commuting square of arrows gives a commuting square in the homotopy category. -/
theorem hoCat_homMk_comp_eq_of_isCommutingSquare {a b c d : X.Obj} {f : (X.homSpace a b).Obj}
    {g : (X.homSpace b d).Obj} {f' : (X.homSpace a c).Obj} {g' : (X.homSpace c d).Obj}
    (H : IsCommutingSquare X f g f' g') :
    hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk f' ≫ hoCat.homMk g' := by
  obtain ⟨h, h₁, h₂⟩ := H
  rw [hoCat_homMk_comp_of_isCompositeArrow h₁, hoCat_homMk_comp_of_isCompositeArrow h₂]

/-- An invertible arrow has an invertible class. -/
theorem isIso_hoCat_homMk_of_isInvertibleArrow {x y : X.Obj} {f : (X.homSpace x y).Obj}
    (H : IsInvertibleArrow X f) : IsIso (hoCat.homMk f) := by
  obtain ⟨g, h₁, h₂⟩ := H
  exact ⟨hoCat.homMk g, (hoCat_homMk_comp_of_isCompositeArrow h₁).trans (hoCat.homMk_idHom x),
    (hoCat_homMk_comp_of_isCompositeArrow h₂).trans (hoCat.homMk_idHom y)⟩

/-- A natural family along the span of a functor from Segal's category is a family of monoidal
products, with no exchanges prescribed, when the functor is symmetric monoidal. -/
theorem isSymmetricTensorFamily_of_isNaturalComposite
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A)
    {T : Type*} {S : T → T → Type*}
    {B : Type*} [IsEmpty B] {l r : B → T} {F G K : T → (A.obj (1 : ℕ)).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
    {Fb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
    {Gb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
    {Kb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}
    (H : IsNaturalComposite (A.map (SegalGamma.segalMorphism 2 0))
      (A.map (SegalGamma.segalMorphism 2 1)) (A.map foldMorphism) F G K Fm Gm Km) :
    TensorCat.IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb := by
  obtain ⟨t, a, b, c, hinv, hnat⟩ := H
  refine ⟨hA, fun τ => hoCat.mk (t τ),
    fun τ => @asIso _ _ _ _ (hoCat.homMk (a τ))
      (isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).1),
    fun τ => @asIso _ _ _ _ (hoCat.homMk (b τ))
      (isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).2.1),
    fun τ => @asIso _ _ _ _ (hoCat.homMk (c τ))
      (isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).2.2),
    fun {τ τ'} s => ?_, fun β => isEmptyElim β⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := hnat s
  refine ⟨hoCat.homMk u, ?_, ?_, ?_⟩
  · exact (congrArg (· ≫ _) (hoCat.map_map_homMk _ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₁)
  · exact (congrArg (· ≫ _) (hoCat.map_map_homMk _ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₂)
  · exact (congrArg (· ≫ _) (hoCat.map_map_homMk _ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₃)

end HigherCat

end
