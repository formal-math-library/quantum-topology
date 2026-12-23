/-
Functoriality of the maps of Yoneda algebras and non-vanishing of Yoneda products.
-/
import Canon.Algebra.Homology.ExtAlgebra
import Canon.Lemmas.Algebra.Homology.ExtNaturality

/-!
# Functoriality of the Yoneda algebra

## Main results

* `CategoryTheory.Abelian.Ext.mapExactFunctor_comp_functor`: a composite of exact functors
  induces the composite on `Ext`.
* `CategoryTheory.Abelian.ExtAlgebra.mapTo_id`, `CategoryTheory.Abelian.ExtAlgebra.mapTo_comp`:
  the homomorphisms of Yoneda algebras respect identities and composites.
* `CategoryTheory.Abelian.ExtAlgebra.of_extClass_mul_ne_zero`: the class of a self-extension with
  projective middle term has a non-zero product with each non-zero class of positive degree.
-/

noncomputable section

universe t w w' w'' v v' v'' u u' u''

open CategoryTheory.Limits

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [(F ⋙ G).Additive] [PreservesFiniteLimits (F ⋙ G)] [PreservesFiniteColimits (F ⋙ G)]

/-- A composite of exact functors induces the composite of the maps on `Ext`. -/
theorem Ext.mapExactFunctor_comp_functor [EnoughProjectives C] {n : ℕ} {X Y : C}
    (α : Ext X Y n) :
    α.mapExactFunctor (F ⋙ G) = (α.mapExactFunctor F).mapExactFunctor G := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 α
    simp [Ext.mapExactFunctor_mk₀]
  | succ n ih =>
    obtain ⟨L, P, f, g, w, hS, α', -, rfl⟩ := Ext.exists_extClass_comp α
    have h : hS.extClass.mapExactFunctor (F ⋙ G) =
        (hS.extClass.mapExactFunctor F).mapExactFunctor G := by
      rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
      exact (Ext.mapExactFunctor_extClass G (hS.map_of_exact F)).symm
    rw [Ext.mapExactFunctor_comp, h, ih, ← Ext.mapExactFunctor_comp, ← Ext.mapExactFunctor_comp]

namespace ExtAlgebra

variable (k : Type t) [CommRing k] [Linear k C] [Linear k D] [Linear k E]

/-- Two homomorphisms out of a Yoneda algebra that agree on every class are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A] {X : C}
    {φ ψ : ExtAlgebra X →ₐ[k] A}
    (h : ∀ (n : ℕ) (f : Ext X X n), φ (of n f) = ψ (of n f)) : φ = ψ := by
  refine AlgHom.ext fun x => ?_
  induction x using ExtAlgebra.induction_on with
  | zero => rw [map_zero, map_zero]
  | of' n f => exact h n f
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The identity functor and the identity isomorphism give the identity. -/
theorem mapTo_id [EnoughProjectives C] (X : C) :
    mapTo k (𝟭 C) (Iso.refl X) = AlgHom.id k (ExtAlgebra X) := by
  refine algHom_ext k fun n f => ?_
  rw [mapTo_of, Ext.mapExactFunctor_id, AlgHom.id_apply]
  simp

variable [F.Linear k] [G.Linear k] [(F ⋙ G).Linear k]

/-- The homomorphisms of exact functors compose as the functors do. -/
theorem mapTo_comp [EnoughProjectives C] {X : C} {Y : D} {Z : E} (e : F.obj X ≅ Y)
    (e' : G.obj Y ≅ Z) :
    (mapTo k G e').comp (mapTo k F e) = mapTo k (F ⋙ G) (G.mapIso e ≪≫ e') := by
  refine algHom_ext k fun n f => ?_
  rw [AlgHom.comp_apply, mapTo_of, mapTo_of, mapTo_of, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    ← Ext.mapExactFunctor_comp_functor]
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom]
  rw [← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀]

/-- The class of a self-extension with projective middle term has a non-zero product with every
non-zero class of positive degree. -/
theorem of_extClass_mul_ne_zero {X P : C} [Projective P] {i : X ⟶ P} {p : P ⟶ X} {w : i ≫ p = 0}
    (hS : (ShortComplex.mk i p w).ShortExact) {n : ℕ} {x : Ext X X (n + 1)} (hx : x ≠ 0) :
    of (n + 1) x * of 1 hS.extClass ≠ 0 := by
  intro h
  rw [of_mul_of] at h
  have h0 : hS.extClass.comp x (add_comm 1 (n + 1)) = 0 :=
    DirectSum.of_injective (β := fun m => Ext X X m) _ (h.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS X x (add_comm 1 (n + 1)) h0
  exact hx (hy.symm.trans (by
    rw [show y = 0 from y.eq_zero_of_projective]
    exact Ext.comp_zero _ _ _ _ _))

end ExtAlgebra

end CategoryTheory.Abelian

end
