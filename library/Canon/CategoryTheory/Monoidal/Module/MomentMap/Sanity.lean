/-
Tests for quantum moment maps, braided opposites and balancings.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra.Sanity
import Canon.CategoryTheory.Monoidal.AlgebraObject.QuantumMomentMap
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.TensorCat.Ribbon
import Canon.Lemmas.CoendAlgebra.CrossedCharacter
import Canon.Lemmas.CoendAlgebra.CrossedMoment
import Canon.Lemmas.CoendAlgebra.CrossedNative
import Canon.Lemmas.CoendAlgebra.CrossedUnnatural
import Canon.Lemmas.CoendAlgebra.CrossedValues
import Canon.Lemmas.CoendAlgebra.MomentMapAction
import Canon.Lemmas.FurtherNotions.AnnulusCategory.MomentMap
import Canon.Lemmas.FurtherNotions.AnnulusCategory.PunctureMap
import Canon.Lemmas.TensorCat.BraidLineAction
import Canon.Lemmas.TensorCat.BraidedPairing
import Canon.Lemmas.TensorCat.PointModule
import Canon.TensorCat.BraidedModule.Sanity
import Canon.Lemmas.FurtherNotions.MathlibLinks.BraidedOpposite
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Tests for quantum moment maps

* A moment map is unique.
* Functors of module categories carry moment maps to moment maps.  So the moment map of an object of
  a module category over the category of the annulus is the one that the action induces.
* The conjugate of an automorphism of the action is the mate at every dual, so it is unique there;
  the translation by `z` has that by `z⁻¹` as conjugate, not itself; with a ribbon twist the loop
  `E`, turned twice back in its frame, has `E⁻¹`.
* The algebra of the coend algebra of crossed sets has the explicit product of pairs and
  is commutative through the crossing that passes `V*` by the braiding and `V` by its inverse.
* For the regular module, with its monodromy twisted by a monoidal automorphism `u` of the
  identity functor, the moment map of the unit object is given by the character `u⁻¹`, and that
  of the automorphism `u` of the action alone by the character `u`.
* For the regular module over the crossed sets of any group every object `N` has a moment map:
  an algebra map to the braided opposite of its endomorphisms, which carries `n` to `s • n` on the
  point `(s, c)` of the coend exactly when `c` is the inverse of the degree of `s • n`.
  For the inverse monodromy `E⁻¹` the moment map is an algebra map to the endomorphisms
  themselves.
* The internal endomorphisms of the left action evaluate the second factor first; for the free
  crossed set of `S₃` on a point of degree `1` those of the right action admit no moment map.
* For the modules over an algebra `B` and the free module, `ρ_Γ` is the source's composite into
  `B`; only natural families `Γ` have moment maps.  If the coend algebra acts on these modules
  through a map to `B`, the moment map of the automorphism given by this action is that map.
* The regular module over a category with a twist `θ` is balanced over it by `θ⁻¹`, by no other
  automorphism with the same value at the unit, and in the braided line not by the identity.
  With `θ` in the place of `θ⁻¹`, (3.6) would force the squares of double braidings to act
  trivially; nothing is balanced over an automorphism that is not a twist.
* The braided opposite of the coend algebra of the crossed sets of `S₃` has another product,
  with a value that the inverse braiding does not give.  For algebras over a commutative ring the
  braided opposite is the opposite algebra.
-/

namespace MomentMapSanity

universe v u u' u''

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj BraidedCategory
open MomentMapModels

noncomputable section

section General

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

omit [BraidedCategory A] in
/-- Maps into an internal endomorphism object are determined by their adjuncts. -/
theorem hom_ext_ev (O : M) [(actionLeft A O).IsLeftAdjoint] {X : A}
    {f g : X ⟶ (actionLeft A O).rightAdjoint.obj O}
    (h : O ⊴ᵣ f ≫ internalHomEv O O = O ⊴ᵣ g ≫ internalHomEv O O) : f = g := by
  apply ((Adjunction.ofIsLeftAdjoint (actionLeft A O)).homEquiv X O).symm.injective
  simp only [Adjunction.homEquiv_counit, internalHomEv] at h ⊢
  exact h

omit [BraidedCategory A] in
/-- The adjunct of a map, followed by the evaluation, is the map. -/
theorem homEquiv_ev (O : M) [(actionLeft A O).IsLeftAdjoint] {X : A} (f : O ⊙ᵣ X ⟶ O) :
    O ⊴ᵣ (Adjunction.ofIsLeftAdjoint (actionLeft A O)).homEquiv X O f ≫ internalHomEv O O =
      f := by
  have h := ((Adjunction.ofIsLeftAdjoint (actionLeft A O)).homEquiv X O).symm_apply_apply f
  simp only [Adjunction.homEquiv_counit] at h
  exact h

theorem coend_hom_ext (F : CoendAlgebra A) {X : A} {f g : F.X ⟶ X}
    (h : ∀ (V : A) [HasRightDual V], F.ι V ≫ f = F.ι V ≫ g) : f = g := by
  obtain ⟨k, -, hk⟩ := F.universal X (fun V _ => F.ι V ≫ f) fun V W _ _ φ => by
    rw [← Category.assoc, F.dinatural, Category.assoc]
  exact (hk f fun V _ => rfl).trans (hk g fun V _ => (h V).symm).symm

/-- The product of the internal endomorphisms of the left action evaluates the second factor
first: it carries the second factor to the object and evaluates, then evaluates the first. -/
theorem braidedOpposite_internalEnd_mul_ev (N : M) [(actionLeft A N).IsLeftAdjoint] :
    N ⊴ᵣ μ[(Mon.braidedOpposite (internalEnd (A := A) N)).X] ≫ internalHomEv N N =
      N ⊴ᵣ (β_ (internalEnd N).X (internalEnd N).X).hom ≫
        (αᵣ N (internalEnd N).X (internalEnd N).X).hom ≫
          internalHomEv N N ⊵ᵣ (internalEnd N).X ≫ internalHomEv N N :=
  (congrArg (· ≫ internalHomEv N N) (actionHomRight_comp N _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (homEquiv_ev N _)))

/-- The unit of the internal endomorphisms of the left action evaluates to the unit isomorphism. -/
theorem braidedOpposite_internalEnd_one_ev (N : M) [(actionLeft A N).IsLeftAdjoint] :
    N ⊴ᵣ η[(Mon.braidedOpposite (internalEnd (A := A) N)).X] ≫ internalHomEv N N = (ρᵣ N).hom :=
  homEquiv_ev N _

omit [BraidedCategory A] in
/-- An endomorphism of `O ⊙ᵣ a`, for `a` the dual of `V`, is fixed by its contraction with `V`:
so at the object an automorphism of the action that realises a monodromy is fixed by it. -/
theorem eq_of_contraction_eq (O : M) (V : A) [HasRightDual V]
    {f g : O ⊙ᵣ (Vᘁ : A) ⟶ O ⊙ᵣ (Vᘁ : A)}
    (h : f ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv ≫ O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom =
      g ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv ≫ O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom) : f = g := by
  let X : A := (Vᘁ : A)
  let e := (αᵣ O X V).inv ≫ O ⊴ᵣ ε_ V X ≫ (ρᵣ O).hom
  let back := (ρᵣ (O ⊙ᵣ X)).inv ≫ (O ⊙ᵣ X) ⊴ᵣ η_ V X ≫ (αᵣ (O ⊙ᵣ X) V X).hom
  have hback : ∀ q : O ⊙ᵣ X ⟶ O ⊙ᵣ X,
      back ≫ (q ⊵ᵣ V) ⊵ᵣ X = q ≫ back := fun q => by
    have h₁ : (αᵣ (O ⊙ᵣ X) V X).hom ≫ (q ⊵ᵣ V) ⊵ᵣ X =
        q ⊵ᵣ (V ⊗ X) ≫ (αᵣ (O ⊙ᵣ X) V X).hom := by
      simp only [← actionHom_id]
      rw [← actionAssocIso_hom_naturality, id_tensorHom_id]
    simp only [back, Category.assoc]
    rw [h₁, action_exchange_assoc]
    have h₂ : (ρᵣ (O ⊙ᵣ X)).inv ≫ q ⊵ᵣ 𝟙_ A = q ≫ (ρᵣ (O ⊙ᵣ X)).inv := by simp
    rw [reassoc_of% h₂]
  have hid : back ≫ e ⊵ᵣ X = 𝟙 _ := by
    have h₁ : (αᵣ O X (V ⊗ X)).hom ≫ (αᵣ (O ⊙ᵣ X) V X).hom ≫ (αᵣ O X V).inv ⊵ᵣ X =
        O ⊴ᵣ (α_ X V X).inv ≫ (αᵣ O (X ⊗ V) X).hom := by
      rw [← cancel_epi (O ⊴ᵣ (α_ X V X).hom), actionHom_associator_assoc,
        hom_inv_actionHomLeft, Category.comp_id, ← actionHomRight_comp_assoc, Iso.hom_inv_id,
        actionHomRight_id, Category.id_comp]
    have h₂ : (αᵣ O (𝟙_ A) X).hom ≫ (ρᵣ O).hom ⊵ᵣ X = O ⊴ᵣ (λ_ X).hom :=
      (actionHom_leftUnitor X O).symm
    have h₃ : (ρᵣ (O ⊙ᵣ X)).inv ≫ (αᵣ O X (𝟙_ A)).inv = O ⊴ᵣ (ρ_ X).inv := by
      have : IsIso (O ⊴ᵣ (ρ_ X).hom) := by infer_instance
      rw [← cancel_epi (O ⊴ᵣ (ρ_ X).hom), ← actionHomRight_comp (f := (ρ_ X).hom),
        Iso.hom_inv_id, actionHomRight_id, actionHom_rightUnitor]
      simp
    simp only [back, e, Category.assoc, comp_actionHomLeft, action_actionHomRight]
    rw [reassoc_of% h₁, show (O ⊴ᵣ ε_ V X) ⊵ᵣ X =
      (αᵣ O (X ⊗ V) X).inv ≫ O ⊴ᵣ (ε_ V X ▷ X) ≫ (αᵣ O (𝟙_ A) X).hom by simp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, h₂]
    rw [reassoc_of% h₃]
    simp only [← actionHomRight_comp]
    rw [ExactPairing.coevaluation_evaluation_assoc]
    simp
  have hall : ∀ q : O ⊙ᵣ X ⟶ O ⊙ᵣ X, back ≫ (q ⊵ᵣ V ≫ e) ⊵ᵣ X = q := fun q => by
    rw [comp_actionHomLeft, reassoc_of% (hback q), hid, Category.comp_id]
  rw [← hall f, ← hall g]
  exact congrArg (fun t => back ≫ t ⊵ᵣ X) h

omit [BraidedCategory A] in
/-- The coevaluation beside an object and the evaluation after it cancel. -/
theorem coevaluation_beside (Q : M) (V : A) [HasRightDual V] :
    ((ρᵣ Q).inv ≫ Q ⊴ᵣ η_ V (Vᘁ : A) ≫ (αᵣ Q V (Vᘁ : A)).hom) ⊵ᵣ V ≫
      (αᵣ (Q ⊙ᵣ V) (Vᘁ : A) V).inv ≫ (Q ⊙ᵣ V) ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ (Q ⊙ᵣ V)).hom = 𝟙 _ := by
  have h₁ : (αᵣ Q V (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ (Q ⊙ᵣ V) (Vᘁ : A) V).inv =
      (αᵣ Q (V ⊗ (Vᘁ : A)) V).inv ≫ Q ⊴ᵣ (α_ V (Vᘁ : A) V).hom ≫ (αᵣ Q V ((Vᘁ : A) ⊗ V)).hom := by
    rw [← cancel_mono (αᵣ (Q ⊙ᵣ V) (Vᘁ : A) V).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← cancel_epi (αᵣ Q (V ⊗ (Vᘁ : A)) V).hom, Iso.hom_inv_id_assoc, actionHom_associator]
  simp only [comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% h₁]
  have h₂ : (Q ⊴ᵣ η_ V (Vᘁ : A)) ⊵ᵣ V ≫ (αᵣ Q (V ⊗ (Vᘁ : A)) V).inv =
      (αᵣ Q (𝟙_ A) V).inv ≫ Q ⊴ᵣ (η_ V (Vᘁ : A) ▷ V) := by simp
  have h₃ : (ρᵣ Q).inv ⊵ᵣ V ≫ (αᵣ Q (𝟙_ A) V).inv = Q ⊴ᵣ (λ_ V).inv := by
    have : IsIso (Q ⊴ᵣ (λ_ V).hom) := by infer_instance
    rw [← cancel_mono (Q ⊴ᵣ (λ_ V).hom), ← actionHomRight_comp (f := (λ_ V).inv),
      Iso.inv_hom_id, actionHomRight_id, actionHom_leftUnitor]
    simp
  have h₄ : (αᵣ Q V (𝟙_ A)).hom ≫ (ρᵣ (Q ⊙ᵣ V)).hom = Q ⊴ᵣ (ρ_ V).hom :=
    (actionHom_rightUnitor V Q).symm
  simp only [action_actionHomRight, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h₂, reassoc_of% h₃, h₄]
  simp only [← actionHomRight_comp]
  rw [ExactPairing.evaluation_coevaluation_assoc]
  simp

omit [BraidedCategory A] in
/-- A conjugate at `N` is at every dual the mate: the coevaluation, then `Γ`, then the evaluation.
Conversely an automorphism with these values is the conjugate. -/
theorem isConjugateAt_iff (N : M) (Γ G : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) :
    IsConjugateAt N Γ G ↔ ∀ (V : A) [HasRightDual V],
      (G N (Vᘁ : A)).hom =
        (ρᵣ (N ⊙ᵣ (Vᘁ : A))).inv ≫ (N ⊙ᵣ (Vᘁ : A)) ⊴ᵣ η_ V (Vᘁ : A) ≫
          (αᵣ (N ⊙ᵣ (Vᘁ : A)) V (Vᘁ : A)).hom ≫
            ((Γ (N ⊙ᵣ (Vᘁ : A)) V).hom ≫ (αᵣ N (Vᘁ : A) V).inv ≫
              N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom) ⊵ᵣ (Vᘁ : A) := by
  -- a map and its mate have the same contraction
  have key : ∀ (V : A) [HasRightDual V] (f : (N ⊙ᵣ (Vᘁ : A)) ⊙ᵣ V ⟶ N),
      ((ρᵣ (N ⊙ᵣ (Vᘁ : A))).inv ≫ (N ⊙ᵣ (Vᘁ : A)) ⊴ᵣ η_ V (Vᘁ : A) ≫
          (αᵣ (N ⊙ᵣ (Vᘁ : A)) V (Vᘁ : A)).hom ≫ f ⊵ᵣ (Vᘁ : A)) ⊵ᵣ V ≫
        (αᵣ N (Vᘁ : A) V).inv ≫ N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom = f := fun V _ f => by
    let P := (N ⊙ᵣ (Vᘁ : A)) ⊙ᵣ V
    have hα : (f ⊵ᵣ (Vᘁ : A)) ⊵ᵣ V ≫ (αᵣ N (Vᘁ : A) V).inv ≫ N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom =
        (αᵣ P (Vᘁ : A) V).inv ≫ P ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ P).hom ≫ f := by
      have h := actionAssocIso_hom_naturality (D := M) f (𝟙 (Vᘁ : A)) (𝟙 V)
      simp only [id_tensorHom_id, actionHom_id] at h
      rw [← cancel_epi (αᵣ P (Vᘁ : A) V).hom, Iso.hom_inv_id_assoc, ← reassoc_of% h,
        Iso.hom_inv_id_assoc, ← action_exchange_assoc, actionUnitIso_hom_naturality]
    have h₀ := congrArg (· ≫ f) (coevaluation_beside (N ⊙ᵣ (Vᘁ : A)) V)
    simp only [comp_actionHomLeft, Category.assoc, Category.id_comp] at h₀ ⊢
    rw [hα]
    exact h₀
  exact ⟨fun h V _ => eq_of_contraction_eq N V ((h V).trans (key V _).symm),
    fun h V _ => by rw [h V]; exact key V _⟩

omit [BraidedCategory A] in
/-- Two conjugates of the same automorphism agree at the object and every dual. -/
theorem eq_of_isConjugateAt (N : M) {Γ G G' : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (h : IsConjugateAt N Γ G) (h' : IsConjugateAt N Γ G') (V : A) [HasRightDual V] :
    (G N (Vᘁ : A)).hom = (G' N (Vᘁ : A)).hom :=
  ((isConjugateAt_iff N Γ G).1 h V).trans ((isConjugateAt_iff N Γ G').1 h' V).symm

omit [BraidedCategory A] in
/-- The identity is its own conjugate. -/
theorem isConjugateAt_refl (N : M) :
    IsConjugateAt N (fun _ (_ : A) => Iso.refl _) (fun _ _ => Iso.refl _) := fun V _ => by simp

/-- The moment map of an object of a braided module category is unique. -/
theorem eq_of_isMomentMap (E : TensorCat.BraidedModuleCategory A M) (F : CoendAlgebra A) (N : M)
    [(actionLeft A N).IsLeftAdjoint] {ρ ρ' : F.X ⟶ (internalEnd N).X}
    (h : IsMomentMap F N E.aut ρ) (h' : IsMomentMap F N E.aut ρ') : ρ = ρ' :=
  coend_hom_ext F fun V _ => hom_ext_ev N ((h.2 V).trans (h'.2 V).symm)

/-- The moment map of a braided module category carries `V` to the object past `V*`, loops it
backwards, carries it back and evaluates. -/
theorem isMomentMap_iff_inverse_loop (E : TensorCat.BraidedModuleCategory A M) (F : CoendAlgebra A)
    (N : M) [(actionLeft A N).IsLeftAdjoint] (ρ : F.X ⟶ (internalEnd N).X) :
    IsMomentMap F N E.aut ρ ↔ ∀ (V : A) [HasRightDual V],
      N ⊴ᵣ (F.ι V ≫ ρ) ≫ internalHomEv N N =
        N ⊴ᵣ (β_ (Vᘁ : A) V).hom ≫ (αᵣ N V (Vᘁ : A)).hom ≫ (E.aut N V).inv ⊵ᵣ (Vᘁ : A) ≫
          (αᵣ N V (Vᘁ : A)).inv ≫ N ⊴ᵣ (β_ (Vᘁ : A) V).inv ≫
            N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom := by
  have key : ∀ (V : A) [HasRightDual V],
      N ⊴ᵣ (β_ (Vᘁ : A) V).hom ≫ (αᵣ N V (Vᘁ : A)).hom ≫ (E.aut N V).inv ⊵ᵣ (Vᘁ : A) ≫
        (αᵣ N V (Vᘁ : A)).inv ≫ N ⊴ᵣ (β_ (Vᘁ : A) V).inv ≫
          N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom =
      (αᵣ N (Vᘁ : A) V).hom ≫ (E.aut N (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ N (Vᘁ : A) V).inv ≫
          N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom := fun V _ => by
    have h := congrArg (· ≫ (ρᵣ N).hom)
      (TensorCat.BraidedModuleCategory.conj_inv_comp_pairing E N (ε_ V (Vᘁ : A)))
    simpa only [Category.assoc] using h
  exact ⟨fun h V _ => (h.2 V).trans (key V).symm,
    fun h => ⟨fun f g => E.aut_naturality f g, fun V _ => (h V).trans (key V)⟩⟩

/-- On a dual pair the loop that passes by the inverse braiding and runs once around the object
contracts as `E⁻¹` on the dual. -/
theorem passed_loop_contraction (E : TensorCat.BraidedModuleCategory A M) (O : M) (V : A)
    [HasRightDual V] :
    (E.aut O (Vᘁ : A)).inv ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv ≫ O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom =
      ((αᵣ O (Vᘁ : A) V).symm ≪≫ (actionLeft A O).mapIso (β_ V (Vᘁ : A)).symm ≪≫
        αᵣ O V (Vᘁ : A) ≪≫ ((curriedAction A M).obj (Vᘁ : A)).mapIso (E.aut O V) ≪≫
          (αᵣ O V (Vᘁ : A)).symm ≪≫ (actionLeft A O).mapIso (β_ V (Vᘁ : A)) ≪≫
            αᵣ O (Vᘁ : A) V).hom ≫
        (αᵣ O (Vᘁ : A) V).inv ≫ O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom := by
  let X : A := (Vᘁ : A)
  let α := αᵣ O X V
  let D := (β_ X V).hom ≫ (β_ V X).hom
  let E₂ := (E.aut (O ⊙ᵣ X) V).hom
  let E₁ := (E.aut O X).hom ⊵ᵣ V
  have hn := E.aut_naturality (𝟙 O) (ε_ V X)
  rw [id_actionHom, TensorCat.BraidedModuleCategory.aut_tensorUnit, Iso.refl_hom,
    Category.comp_id] at hn
  have hc := E.aut_naturality (𝟙 O) D
  rw [id_actionHom, E.aut_tensor] at hc
  rw [E.aut_tensor] at hn
  have hcomm : E₁ ≫ E₂ = E₂ ≫ E₁ := by
    have h := E.aut_naturality (E.aut O X).hom (𝟙 V)
    rwa [actionHom_id] at h
  have hDD : O ⊴ᵣ D = O ⊴ᵣ (β_ X V).hom ≫ O ⊴ᵣ (β_ V X).hom := actionHomRight_comp _ _ _
  have hpass : α.hom ≫ E₂ ≫ E₁ ≫ α.inv ≫ O ⊴ᵣ D ≫ O ⊴ᵣ ε_ V X = O ⊴ᵣ ε_ V X := by
    have : IsIso (O ⊴ᵣ D) := by rw [hDD]; infer_instance
    refine (cancel_epi (O ⊴ᵣ D)).1 (Eq.trans ?_ (congrArg (O ⊴ᵣ D ≫ ·) hn).symm)
    have h := congrArg (· ≫ O ⊴ᵣ ε_ V X) hc
    simp only [hDD, Category.assoc] at h ⊢
    exact h.symm
  have hL : ((αᵣ O X V).symm ≪≫ (actionLeft A O).mapIso (β_ V X).symm ≪≫ αᵣ O V X ≪≫
      ((curriedAction A M).obj X).mapIso (E.aut O V) ≪≫ (αᵣ O V X).symm ≪≫
        (actionLeft A O).mapIso (β_ V X) ≪≫ αᵣ O X V).hom =
      E₂ ≫ α.inv ≫ O ⊴ᵣ D ≫ α.hom := by
    simp [E₂, α, E.aut_action, hDD]
    rfl
  refine Eq.trans ?_ (congrArg (· ≫ α.inv ≫ O ⊴ᵣ ε_ V X ≫ (ρᵣ O).hom) hL).symm
  change (E.aut O X).inv ⊵ᵣ V ≫ α.inv ≫ O ⊴ᵣ ε_ V X ≫ (ρᵣ O).hom = _
  have : IsIso E₁ := ((actionRight M V).mapIso (E.aut O X)).isIso_hom
  rw [← cancel_epi E₁]
  simp only [E₁, hom_inv_actionHomLeft_assoc, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hcomm, ← cancel_epi α.hom, Iso.hom_inv_id_assoc, reassoc_of% hpass]

/-- With a ribbon twist `θ` the conjugate of the loop `E` of a disc, turned twice backwards in
its frame, is the inverse loop `E⁻¹`. -/
theorem isConjugateAt_framed (E : TensorCat.BraidedModuleCategory A M) (θ : 𝟭 A ≅ 𝟭 A)
    (hθ : TensorCat.IsTwist θ)
    (hdual : ∀ (V : A) [HasRightDual V],
      rightAdjointMate (X := V) (Y := V) (θ.hom.app V) = θ.hom.app (Vᘁ : A))
    (O : M) :
    IsConjugateAt O
      (fun n a => (actionLeft A n).mapIso ((θ.app a).symm ≪≫ (θ.app a).symm) ≪≫ E.aut n a)
      (fun n a => (E.aut n a).symm) := by
  suffices key : ∀ (V : A) [HasRightDual V],
      (αᵣ O (Vᘁ : A) V).hom ≫ ((O ⊙ᵣ (Vᘁ : A)) ⊴ᵣ (θ.inv.app V ≫ θ.inv.app V) ≫
        (E.aut (O ⊙ᵣ (Vᘁ : A)) V).hom) ≫ (αᵣ O (Vᘁ : A) V).inv ≫
          O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom =
      (αᵣ O (Vᘁ : A) V).hom ≫ (E.aut O (Vᘁ : A)).inv ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv ≫
        O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom by
    exact fun V _ => ((cancel_epi (αᵣ O (Vᘁ : A) V).hom).1 (key V)).symm
  intro V _
  let D : (Vᘁ : A) ⊗ V ⟶ (Vᘁ : A) ⊗ V := (β_ (Vᘁ : A) V).hom ≫ (β_ V (Vᘁ : A)).hom
  have h1 : θ.hom.app (𝟙_ A) = 𝟙 _ := by
    have hn := θ.hom.naturality (λ_ (𝟙_ A)).hom
    dsimp only [Functor.id_map] at hn
    rw [hθ (𝟙_ A) (𝟙_ A)] at hn
    have hid : θ.hom.app (𝟙_ A) ⊗ₘ θ.hom.app (𝟙_ A) = (λ_ (𝟙_ A)).hom ≫ (θ.hom.app (𝟙_ A) ≫
        θ.hom.app (𝟙_ A)) ≫ (λ_ (𝟙_ A)).inv := by
      rw [MonoidalCategory.tensorHom_def']
      dsimp only [Functor.id_obj]
      simp only [MonoidalCategory.id_whiskerLeft, MonoidalCategory.whiskerRight_id,
        ← unitors_inv_equal, ← unitors_equal, Category.assoc, Iso.inv_hom_id_assoc]
    rw [hid] at hn
    simp [← unitors_equal] at hn
    exact ((cancel_epi (θ.hom.app (𝟙_ A))).1 (hn.symm.trans (Category.comp_id _).symm))
  have hD : D ≫ (Vᘁ : A) ◁ (θ.hom.app V ≫ θ.hom.app V) ≫ ε_ V (Vᘁ : A) = ε_ V (Vᘁ : A) := by
    have hn := θ.hom.naturality (ε_ V (Vᘁ : A))
    dsimp only [Functor.id_map] at hn
    rw [hθ, h1, Category.comp_id, Category.assoc, Category.assoc] at hn
    dsimp only [Functor.id_obj] at hn
    rw [← hdual V,
      MonoidalCategory.tensorHom_def, Category.assoc, ← whisker_exchange_assoc,
      rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc] at hn
    simpa only [D, Category.assoc] using hn.symm
  let P : O ⊙ᵣ ((Vᘁ : A) ⊗ V) ⟶ O ⊙ᵣ ((Vᘁ : A) ⊗ V) :=
    (αᵣ O (Vᘁ : A) V).hom ≫ (E.aut (O ⊙ᵣ (Vᘁ : A)) V).hom ≫ (αᵣ O (Vᘁ : A) V).inv
  let Q : O ⊙ᵣ ((Vᘁ : A) ⊗ V) ⟶ O ⊙ᵣ ((Vᘁ : A) ⊗ V) :=
    (αᵣ O (Vᘁ : A) V).hom ≫ (E.aut O (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv
  let R : O ⊙ᵣ ((Vᘁ : A) ⊗ V) ⟶ O ⊙ᵣ ((Vᘁ : A) ⊗ V) :=
    (αᵣ O (Vᘁ : A) V).hom ≫ (E.aut O (Vᘁ : A)).inv ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv
  let T : O ⊙ᵣ ((Vᘁ : A) ⊗ V) ⟶ O ⊙ᵣ ((Vᘁ : A) ⊗ V) :=
    O ⊴ᵣ ((Vᘁ : A) ◁ (θ.inv.app V ≫ θ.inv.app V))
  let T' : O ⊙ᵣ ((Vᘁ : A) ⊗ V) ⟶ O ⊙ᵣ ((Vᘁ : A) ⊗ V) :=
    O ⊴ᵣ ((Vᘁ : A) ◁ (θ.hom.app V ≫ θ.hom.app V))
  let e : O ⊙ᵣ ((Vᘁ : A) ⊗ V) ⟶ O := O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom
  have hRQ : R ≫ Q = 𝟙 _ := by
    simp only [R, Q, Category.assoc, Iso.inv_hom_id_assoc, inv_hom_actionHomLeft_assoc,
      Iso.hom_inv_id]
  have hPQ : P ≫ Q = Q ≫ P := by
    have h := E.aut_naturality (E.aut O (Vᘁ : A)).hom (𝟙 V)
    rw [actionHom_id] at h
    simp only [P, Q, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h]
  have hDe : O ⊴ᵣ D ≫ P ≫ Q ≫ e = e := by
    have hn := E.aut_naturality (𝟙 O) (ε_ V (Vᘁ : A))
    rw [id_actionHom, TensorCat.BraidedModuleCategory.aut_tensorUnit, Iso.refl_hom,
      Category.comp_id, E.aut_tensor] at hn
    refine Eq.trans ?_ (congrArg (· ≫ (ρᵣ O).hom) hn.symm)
    simp only [e, P, Q, D, actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc]
  have hDT : O ⊴ᵣ D ≫ T' ≫ e = e := by
    simp only [T', e, ← actionHomRight_comp_assoc, hD]
  have hPe : P ≫ e = R ≫ T' ≫ e := by
    have : IsIso D := inferInstanceAs (IsIso (_ ≫ _))
    refine (cancel_epi Q).1 ?_
    have hQR : Q ≫ R = 𝟙 _ := by
      simp only [R, Q, Category.assoc, Iso.inv_hom_id_assoc, hom_inv_actionHomLeft_assoc,
        Iso.hom_inv_id]
    rw [reassoc_of% hQR, ← reassoc_of% hPQ]
    exact (cancel_epi (O ⊴ᵣ D)).1 (hDe.trans hDT.symm)
  have hTQ : T ≫ R = R ≫ T := by
    have hT : T = (αᵣ O (Vᘁ : A) V).hom ≫ (O ⊙ᵣ (Vᘁ : A)) ⊴ᵣ (θ.inv.app V ≫ θ.inv.app V) ≫
        (αᵣ O (Vᘁ : A) V).inv := by
      rw [action_actionHomRight]
      simp [T]
    rw [hT]
    simp only [R, Category.assoc, Iso.inv_hom_id_assoc]
    dsimp only [Functor.id_obj]
    rw [← action_exchange_assoc]
  have hTT : T ≫ T' = 𝟙 _ := by
    simp only [T, T', ← actionHomRight_comp, ← whiskerLeft_comp]
    simp
  have hk : (αᵣ O (Vᘁ : A) V).hom ≫ ((O ⊙ᵣ (Vᘁ : A)) ⊴ᵣ (θ.inv.app V ≫ θ.inv.app V) ≫
      (E.aut (O ⊙ᵣ (Vᘁ : A)) V).hom) ≫ (αᵣ O (Vᘁ : A) V).inv ≫ e = T ≫ P ≫ e := by
    simp only [T, P, action_actionHomRight, Category.assoc, Iso.hom_inv_id_assoc, Functor.id_obj]
  refine hk.trans ?_
  rw [hPe, reassoc_of% hTQ, reassoc_of% hTT]
  simp only [R, e, Category.assoc]

/-- The product of the algebra of a coend algebra on two coend maps: braid, then the coend map
of the tensor product. -/
theorem toMon_mul_ι (F : CoendAlgebra A) (V W : A) [HasRightDual V] [HasRightDual W] :
    (F.ι V ⊗ₘ F.ι W) ≫ μ[F.toMon.X] =
      coendBraid (Vᘁ : A) V (Wᘁ : A) W ≫ @CoendAlgebra.ι _ _ _ _ F (V ⊗ W) hasRightDualTensor :=
  F.mul_ι V W

/-- The algebra of a coend algebra has its object, product and unit. -/
theorem toMon_data (F : CoendAlgebra A) :
    F.toMon.X = F.X ∧ μ[F.toMon.X] = F.mul ∧ η[F.toMon.X] = F.one :=
  ⟨rfl, rfl, rfl⟩

/-- The unit of the algebra of a coend algebra is the coend map of the unit object. -/
theorem toMon_one (F : CoendAlgebra A) :
    η[F.toMon.X] = (λ_ (𝟙_ A)).inv ≫ F.ι (𝟙_ A) :=
  F.one_eq

/-- The algebra maps out of the algebra of a coend algebra are the dinatural families that respect
the unit and carry the product to the braid followed by the map of the tensor product. -/
theorem existsUnique_toMon_hom (F : CoendAlgebra A) (B : Mon A)
    (g : ∀ (V : A) [HasRightDual V], (Vᘁ : A) ⊗ V ⟶ B.X)
    (hg : ∀ (V W : A) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ g V = (Wᘁ : A) ◁ f ≫ g W)
    (hone : (λ_ (𝟙_ A)).inv ≫ g (𝟙_ A) = η[B.X])
    (hmul : ∀ (V W : A) [HasRightDual V] [HasRightDual W], (g V ⊗ₘ g W) ≫ μ[B.X] =
      coendBraid (Vᘁ : A) V (Wᘁ : A) W ≫ @g (V ⊗ W) hasRightDualTensor) :
    ∃! f : F.toMon ⟶ B, ∀ (V : A) [HasRightDual V], F.ι V ≫ f.hom = g V := by
  obtain ⟨h, hh, hu⟩ := F.universal B.X g hg
  have h1 : η[F.toMon.X] ≫ h = η[B.X] := by
    change F.one ≫ h = _
    rw [F.one_eq, Category.assoc, hh, hone]
  have h2 : μ[F.toMon.X] ≫ h = (h ⊗ₘ h) ≫ μ[B.X] := by
    change F.mul ≫ h = _
    refine F.tensor_ext fun V W _ _ => ?_
    refine (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (F.mul_ι V W))).trans
      ((Category.assoc _ _ _).trans (congrArg (coendBraid _ _ _ _ ≫ ·) ?_))).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ[B.X]) ?_)).trans (hmul V W)).symm
    · exact @hh (V ⊗ W) hasRightDualTensor
    · rw [tensorHom_comp_tensorHom, hh, hh]
  exact ⟨Mon.Hom.mk' h h1 h2, hh, fun f hf => Mon.Hom.ext (hu f.hom hf)⟩

/-- The algebra does not depend on the coend algebra chosen: those of any two are isomorphic by a
unique isomorphism of algebras that respects the coend maps. -/
theorem existsUnique_toMon_iso (F F' : CoendAlgebra A) :
    ∃! e : F.toMon ≅ F'.toMon, ∀ (V : A) [HasRightDual V], F.ι V ≫ e.hom.hom = F'.ι V := by
  obtain ⟨f, hf, -⟩ := existsUnique_toMon_hom F F'.toMon (fun V _ => F'.ι V) F'.dinatural
    F'.one_eq.symm (fun V W _ _ => F'.mul_ι V W)
  obtain ⟨g, hg, -⟩ := existsUnique_toMon_hom F' F.toMon (fun V _ => F.ι V) F.dinatural
    F.one_eq.symm (fun V W _ _ => F.mul_ι V W)
  refine ⟨⟨f, g, Mon.Hom.ext ((F.universal _ _ F.dinatural).unique (fun V _ => ?_) fun V _ => ?_),
    Mon.Hom.ext ((F'.universal _ _ F'.dinatural).unique (fun V _ => ?_) fun V _ => ?_)⟩, hf,
    fun e he => Iso.ext (Mon.Hom.ext ((F.universal _ _ F'.dinatural).unique he hf))⟩
  · change F.ι V ≫ f.hom ≫ g.hom = F.ι V
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom) (hf V))).trans (hg V)
  · exact Category.comp_id _
  · change F'.ι V ≫ g.hom ≫ f.hom = F'.ι V
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.hom) (hg V))).trans (hf V)
  · exact Category.comp_id _

/-- The braided opposite keeps the unit, and keeps the product of a commutative algebra. -/
theorem braidedOpposite_of_isCommMonObj (C : Mon A) [IsCommMonObj C.X] :
    η[(Mon.braidedOpposite C).X] = η[C.X] ∧ μ[(Mon.braidedOpposite C).X] = μ[C.X] :=
  ⟨rfl, IsCommMonObj.mul_comm C.X⟩

end General

section Functors

open Functor.LaxRightLinear

attribute [local instance] endofunctorMonoidalCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]
  {M' : Type u''} [Category.{v} M'] [MonoidalRightAction A M']

/-- Functors of module categories carry moment maps to moment maps: if `Φ` takes the automorphism
`Γ` of the action to `Γ'` and the object `N` to `N'`, then the moment map of `N'` is that of `N`,
followed by the map `End(N) ⟶ End(N')` given by `Φ`. -/
theorem isMomentMap_endMap (Φ : M ⥤ M') [Φ.LaxRightLinear A] (F : CoendAlgebra A) {N : M} {N' : M'}
    (i : Φ.obj N ≅ N') [(actionLeft A N).IsLeftAdjoint] [(actionLeft A N').IsLeftAdjoint]
    {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a} {Γ' : ∀ (m : M') (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (hΓ' : ∀ {m m' : M'} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (Γ' m' a').hom = (Γ' m a).hom ≫ (f ⊙ᵣₘ g))
    (hΦ : ∀ m a, μᵣ Φ m a ≫ Φ.map (Γ m a).hom = (Γ' (Φ.obj m) a).hom ≫ μᵣ Φ m a)
    {ρ : F.X ⟶ (internalEnd N).X} (h : IsMomentMap F N Γ ρ) :
    IsMomentMap F N' Γ' (ρ ≫ endMap Φ i) :=
  h.comp_endMap Φ i hΓ' hΦ

/-- The same for the monodromy of a puncture, whose moment map is that of its conjugate. -/
theorem isMomentMap_endMap_of_isConjugateAt (Φ : M ⥤ M') [Φ.LaxRightLinear A] (F : CoendAlgebra A)
    {N : M} {N' : M'} (i : Φ.obj N ≅ N') [(actionLeft A N).IsLeftAdjoint]
    [(actionLeft A N').IsLeftAdjoint]
    {Γ G : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a} {Γ' G' : ∀ (m : M') (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (hΓ' : ∀ {m m' : M'} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (Γ' m' a').hom = (Γ' m a).hom ≫ (f ⊙ᵣₘ g))
    (hG' : ∀ {m m' : M'} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (G' m' a').hom = (G' m a).hom ≫ (f ⊙ᵣₘ g))
    (hΦ : ∀ m a, μᵣ Φ m a ≫ Φ.map (Γ m a).hom = (Γ' (Φ.obj m) a).hom ≫ μᵣ Φ m a)
    (hG : IsConjugateAt N Γ G) (hG'' : IsConjugateAt N' Γ' G')
    {ρ : F.X ⟶ (internalEnd N).X} (h : IsMomentMap F N G ρ) :
    IsMomentMap F N' G' (ρ ≫ endMap Φ i) := by
  refine ⟨hG', fun V _ => ?_⟩
  have n₁ := hΓ' (i.inv ⊵ᵣ (Vᘁ : A)) (𝟙 V)
  rw [actionHom_id] at n₁
  have n₂ : (i.inv ⊵ᵣ (Vᘁ : A)) ⊵ᵣ V ≫ (αᵣ (Φ.obj N) (Vᘁ : A) V).inv =
      (αᵣ N' (Vᘁ : A) V).inv ≫ i.inv ⊵ᵣ ((Vᘁ : A) ⊗ V) := by
    rw [actionHomLeft_tensor, Iso.inv_hom_id_assoc]
  have n₃ := hΓ' (μᵣ Φ N (Vᘁ : A)) (𝟙 V)
  rw [actionHom_id] at n₃
  refine (congrArg (fun t => N' ⊴ᵣ t ≫ internalHomEv N' N')
    (Category.assoc (F.ι V) ρ (endMap Φ i)).symm).trans
      ((comp_endMap_ev Φ i (F.ι V ≫ ρ)).trans ?_)
  refine (congrArg (fun t => i.inv ⊵ᵣ _ ≫ μᵣ Φ N _ ≫ Φ.map t ≫ i.hom) (h.2 V)).trans ?_
  rw [hG V, hG'' V]
  simp only [Functor.map_comp, Category.assoc]
  rw [μᵣ_associativity_assoc, reassoc_of% hΦ, reassoc_of% n₃,
    μᵣ_associativity_inv_assoc, ← μᵣ_naturality_right_assoc,
    ← μᵣ_unitality_assoc]
  simp only [actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% n₁, reassoc_of% n₂,
    ← action_exchange_assoc, ← actionUnitIso_hom_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- A right module category `M` over `D` as one over `A`, along the tensor functor `G`. -/
@[instance_reducible]
def alongFunctor {D : Type u''} [Category.{v} D] [MonoidalCategory D] (G : A ⥤ D) [G.Monoidal]
    (M : Type u') [Category.{v} M] [MonoidalRightAction D M] : MonoidalRightAction A M :=
  actionOfMonoidalFunctorToEndofunctor (G ⋙ curriedAction D M)

/-- The action of `D` on the object `N` of `M`, as a functor of module categories over `A`. -/
@[instance_reducible]
def actionLaxRightLinear {D : Type u''} [Category.{v} D] [MonoidalCategory D] (G : A ⥤ D)
    [G.Monoidal] {M : Type u'} [Category.{v} M] [MonoidalRightAction D M] (N : M) :
    letI := alongFunctor G D
    letI := alongFunctor G M
    (actionLeft D N).LaxRightLinear A :=
  letI := alongFunctor G D
  letI := alongFunctor G M
  { μᵣ := fun d a => (αᵣ N d (G.obj a)).inv
    μᵣ_naturality_right := fun d a a' f => by
      change (N ⊙ᵣ d) ⊴ᵣ G.map f ≫ (αᵣ N d (G.obj a')).inv =
        (αᵣ N d (G.obj a)).inv ≫ N ⊴ᵣ (d ◁ G.map f)
      simp
    μᵣ_naturality_left := fun {d d'} f a => by
      change (N ⊴ᵣ f) ⊵ᵣ G.obj a ≫ (αᵣ N d' (G.obj a)).inv =
        (αᵣ N d (G.obj a)).inv ≫ N ⊴ᵣ (f ▷ G.obj a)
      simp
    μᵣ_associativity := fun d a b => by
      change (αᵣ N d (G.obj (a ⊗ b))).inv ≫
          N ⊴ᵣ (d ◁ Functor.OplaxMonoidal.δ G a b ≫ (α_ d (G.obj a) (G.obj b)).inv) =
        ((N ⊙ᵣ d) ⊴ᵣ Functor.OplaxMonoidal.δ G a b ≫ (αᵣ (N ⊙ᵣ d) (G.obj a) (G.obj b)).hom) ≫
          (αᵣ N d (G.obj a)).inv ⊵ᵣ G.obj b ≫ (αᵣ N (d ⊗ G.obj a) (G.obj b)).inv
      rw [action_actionHomRight, actionHomRight_comp]
      simp only [Category.assoc, Iso.cancel_iso_inv_left]
      congr 1
      rw [← cancel_epi (N ⊴ᵣ (α_ d (G.obj a) (G.obj b)).hom), ← actionHomRight_comp,
        Iso.hom_inv_id, actionHomRight_id, actionHom_associator_assoc]
      simp
    μᵣ_unitality := fun d => by
      change (N ⊙ᵣ d) ⊴ᵣ Functor.OplaxMonoidal.η G ≫ (ρᵣ (N ⊙ᵣ d)).hom =
        (αᵣ N d (G.obj (𝟙_ A))).inv ≫ N ⊴ᵣ (d ◁ Functor.OplaxMonoidal.η G ≫ (ρ_ d).hom)
      rw [action_actionHomRight, actionHomRight_comp, actionHom_rightUnitor]
      simp }

/-- **Agreement with Proposition 4.2.**  Let the tensor category `D` act on `M` from the right, and
let `G : A ⥤ D` be a tensor functor with an automorphism `ν`, as for the category `∫_Ann A` of the
annulus and its loop.  Then `M` is a module category over `A`, and let `E`, the action of `ν`, make
it a braided one.  The moment map of an object `N` of `M` is the moment map of the unit object of
`D`, for the annulus the source's identification of `F` with `End(𝟙)` (Proposition 4.10), followed
by the map `End(𝟙) ⟶ End(N)` given by the action of `D` on `N`. -/
theorem isMomentMap_of_action {D : Type u''} [Category.{v} D] [MonoidalCategory D] (G : A ⥤ D)
    [G.Monoidal] (ν : G ≅ G) {M : Type u'} [Category.{v} M] [MonoidalRightAction D M]
    (F : CoendAlgebra A) (N : M) :
    letI := alongFunctor G D
    letI := alongFunctor G M
    letI := actionLaxRightLinear G N
    ∀ (E : TensorCat.BraidedModuleCategory A M), (∀ m a, (E.aut m a).hom = m ⊴ᵣ ν.hom.app a) →
      ∀ [(actionLeft A (𝟙_ D)).IsLeftAdjoint] [(actionLeft A N).IsLeftAdjoint]
        (ρ : F.X ⟶ (internalEnd (𝟙_ D)).X),
        IsMomentMap F (𝟙_ D) (fun d a => (actionLeft D d).mapIso (ν.app a)) ρ →
          IsMomentMap F N E.aut (ρ ≫ endMap (actionLeft D N) (ρᵣ N)) := by
  let _ := alongFunctor G D
  let _ := alongFunctor G M
  let _ := actionLaxRightLinear G N
  refine fun E hE {_ _} ρ hρ => isMomentMap_endMap (actionLeft D N) F (ρᵣ N)
    E.aut_naturality (fun d a => ?_) hρ
  rw [hE]
  change (αᵣ N d (G.obj a)).inv ≫ N ⊴ᵣ (d ◁ ν.hom.app a) =
    (N ⊙ᵣ d) ⊴ᵣ ν.hom.app a ≫ (αᵣ N d (G.obj a)).inv
  simp

open FurtherNotions.AnnulusCategory TensorCat TensorCat.DrinfeldCenter CategoryTheory.Obj in
/-- **The annulus itself.**  The discs in the annulus are the free modules over the coend algebra
`F`.  They act on every braided module category with internal Homs: maps of discs that come from `A`
as in the module category, and the disc that goes once round the annulus as the automorphism `E`.
The moment map of an object `N` is the map from `F`, the internal endomorphisms of the unit, to
those of `N` that this action gives. -/
theorem isMomentMap_annulus [∀ X : A, (tensorLeft X).IsLeftAdjoint]
    [∀ N : M, (actionLeft A N).IsLeftAdjoint] (F : CoendAlgebra A) (E : BraidedModuleCategory A M) :
    (∀ {a b : A} (f : a ⟶ b) (N : M), (annulusAction F E).actionHomLeft
        (FreeMod.inc f : (FreeMod.of a : Annulus F) ⟶ FreeMod.of b) N = N ⊴ᵣ f) ∧
      (∀ (V : A) [HasRightDual V] (N : M),
        (annulusAction F E).actionHomLeft (loop F V) N = (E.aut N (Vᘁ : A)).hom) ∧
      ∀ (N : M) (ρ : F.X ⟶ (internalEnd N).X), IsMomentMap F N E.aut ρ ↔
        N ⊴ᵣ ρ ≫ internalHomEv N N =
          (annulusAction F E).actionHomLeft (unitMap (central F)) N ≫ (ρᵣ N).hom :=
  ⟨annulusAction_inc F E, annulusAction_loop F E, isMomentMap_iff_annulusAction F E⟩

attribute [local instance] FactorizationHomology.Bridge.leftActionOfRight in
open FurtherNotions.AnnulusCategory TensorCat TensorCat.DrinfeldCenter CategoryTheory.Obj in
/-- **The annulus near a puncture.**  Let `Γ` carry the discs once round a puncture.  The discs in
the annulus act from the right: maps of discs that come from `A` as in the module category, and the
disc that goes once round the annulus as the inverse of `Γ`.  Let `G` be the conjugate of `Γ` at the
object `O`.  Its moment map is the map from `F`, the internal endomorphisms of the unit, to those of
`O` that this action gives. -/
theorem isMomentMap_puncture [∀ X : A, (tensorLeft X).IsLeftAdjoint]
    [∀ N : M, (actionLeft A N).IsLeftAdjoint] (F : CoendAlgebra A)
    {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (h : Supplements.IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm) :
    (∀ {a b : A} (f : a ⟶ b) (O : M), (punctureAction F h).actionHomRight O
        (FreeMod.inc f : (FreeMod.of a : Annulus F) ⟶ FreeMod.of b) = O ⊴ᵣ f) ∧
      (∀ (V : A) [HasRightDual V] (O : M),
        (punctureAction F h).actionHomRight O (loop F V) = (Γ O (Vᘁ : A)).inv) ∧
      ∀ (O : M) (G : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a),
        (∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
          (f ⊙ᵣₘ g) ≫ (G m' a').hom = (G m a).hom ≫ (f ⊙ᵣₘ g)) → IsConjugateAt O Γ G →
        ∀ ρ : F.X ⟶ (internalEnd O).X, IsMomentMap F O G ρ ↔
          O ⊴ᵣ ρ ≫ internalHomEv O O =
            (punctureAction F h).actionHomRight O (unitMap (central F)) ≫ (ρᵣ[A] O).hom :=
  ⟨fun f O => punctureAction_inc F h O f, fun V _ O => punctureAction_loop F h O V,
    fun O G hG hc ρ => isMomentMap_iff_punctureAction F h O G hG hc ρ⟩

end Functors

section RegularModule

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] (B : A) [MonObj B]

/-- Maps of `B`-modules out of the free module on `X` are the maps out of `X`. -/
def freeHomEquiv (X : A) (N : Mod A B) : (Mod.regular B ⊙ᵣ X ⟶ N) ≃ (X ⟶ N.X) where
  toFun f := (λ_ X).inv ≫ η[B] ▷ X ≫ f.hom
  invFun g := Mod.Hom.mk' (B ◁ g ≫ γ[B, N.X]) (by
    change ((α_ B B X).inv ≫ μ[B] ▷ X) ≫ B ◁ g ≫ γ[B, N.X] =
      B ◁ (B ◁ g ≫ γ[B, N.X]) ≫ γ[B, N.X]
    rw [Category.assoc, ← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, show μ[B] ▷ N.X ≫ γ[B, N.X] = (α_ B B N.X).hom ≫ B ◁ γ[B, N.X] ≫ γ[B, N.X]
        from ModObj.mul_smul_self B N.X]
    simp)
  left_inv f := Mod.hom_ext _ _ (by
    have key : ∀ g : B ⊗ X ⟶ N.X, ((α_ B B X).inv ≫ μ[B] ▷ X) ≫ g = B ◁ g ≫ γ[B, N.X] →
        B ◁ ((λ_ X).inv ≫ η[B] ▷ X ≫ g) ≫ γ[B, N.X] = g := fun g hg => by
      rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Category.assoc, ← hg]
      simp only [Category.assoc]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, MonObj.mul_one]
      monoidal
    exact key f.hom f.isModHom.smul_hom)
  right_inv g := by
    change (λ_ X).inv ≫ η[B] ▷ X ≫ B ◁ g ≫ γ[B, N.X] = g
    rw [← whisker_exchange_assoc, show η[B] ▷ N.X ≫ γ[B, N.X] = (λ_ N.X).hom from
      ModObj.one_smul_self B N.X]
    simp

omit [BraidedCategory A] in
/-- Acting on the free module `B` has as right adjoint the forgetful functor. -/
theorem isLeftAdjoint_actionLeft_regular :
    (actionLeft A (Mod.regular B)).IsLeftAdjoint :=
  (Adjunction.mkOfHomEquiv (G := Mod.forget B)
    { homEquiv := fun X N => freeHomEquiv B X N
      homEquiv_naturality_left_symm := fun {X' X N} f g => Mod.hom_ext _ _ (by
        change B ◁ (f ≫ g) ≫ γ[B, N.X] = B ◁ f ≫ B ◁ g ≫ γ[B, N.X]
        exact (congrArg (· ≫ γ[B, N.X]) (MonoidalCategory.whiskerLeft_comp B f g)).trans
          (Category.assoc _ _ _))
      homEquiv_naturality_right := fun {X N N'} f g => by
        change (λ_ X).inv ≫ η[B] ▷ X ≫ f.hom ≫ g.hom = ((λ_ X).inv ≫ η[B] ▷ X ≫ f.hom) ≫ g.hom
        exact ((Category.assoc _ _ _).trans
          (congrArg _ (Category.assoc _ _ _))).symm }).isLeftAdjoint

attribute [local instance] isLeftAdjoint_actionLeft_regular

/-- A map into the internal endomorphisms of the free module `B` read as a map into `B`, by the
unit of `B`. -/
def toB {X : A} (r : X ⟶ (internalEnd (A := A) (Mod.regular B)).X) : X ⟶ B :=
  freeHomEquiv B X (Mod.regular B) (Mod.regular B ⊴ᵣ r ≫ internalHomEv _ _)

omit [BraidedCategory A] in
/-- Every map into `B` is read off from exactly one map into the internal endomorphisms. -/
theorem bijective_toB (X : A) : Function.Bijective (toB B (X := X)) := by
  refine ((freeHomEquiv B X (Mod.regular B)).bijective).comp ?_
  have h : ∀ r : X ⟶ (internalEnd (A := A) (Mod.regular B)).X,
      Mod.regular B ⊴ᵣ r ≫ internalHomEv _ _ =
        ((Adjunction.ofIsLeftAdjoint (actionLeft A (Mod.regular B))).homEquiv X _).symm r :=
    fun r => by simp only [internalHomEv]; rfl
  simp only [h]
  exact Equiv.bijective _

/-- For the category of modules over an algebra `B` and the free module `B`, the source's case,
`ρ_Γ` read as a map into `B` is given on `V* ⊗ V` by the unit of `B`, then `Γ_{B,V*}` beside `V`,
then the evaluation. -/
theorem isMomentMap_regular_iff (F : CoendAlgebra A)
    (Γ : ∀ (m : Mod A B) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a)
    (hΓ : ∀ {m m' : Mod A B} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g))
    (ρ : F.X ⟶ (internalEnd (A := A) (Mod.regular B)).X) :
    IsMomentMap F (Mod.regular B) Γ ρ ↔ ∀ (V : A) [HasRightDual V],
      F.ι V ≫ toB B ρ = (λ_ (Vᘁ ⊗ V)).inv ≫ η[B] ▷ (Vᘁ ⊗ V) ≫ (α_ B (Vᘁ : A) V).inv ≫
        (Γ (Mod.regular B) (Vᘁ : A)).hom.hom ▷ V ≫ (α_ B (Vᘁ : A) V).hom ≫
          B ◁ ε_ V (Vᘁ : A) ≫ (ρ_ B).hom := by
  refine Iff.trans (and_iff_right hΓ) (forall₂_congr fun V _ => ?_)
  have h₁ : toB B (F.ι V ≫ ρ) = F.ι V ≫ toB B ρ := by
    simp only [toB]
    change (λ_ _).inv ≫ η[B] ▷ _ ≫ (B ◁ (F.ι V ≫ ρ) ≫ _) =
      F.ι V ≫ (λ_ _).inv ≫ η[B] ▷ F.X ≫ (B ◁ ρ ≫ _)
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
    exact congrArg ((λ_ _).inv ≫ η[B] ▷ _ ≫ ·) ((congrArg (· ≫ _)
      (MonoidalCategory.whiskerLeft_comp B _ _)).trans (Category.assoc _ _ _))
  rw [← (freeHomEquiv B _ (Mod.regular B)).injective.eq_iff]
  exact Eq.congr_left h₁

/-- The source's operator `L_A` on `M ⊗ V*`, for a `B`-module `M` on which the coend algebra acts
through `r`: create `V ⊗ V*` on the right, carry `V* ⊗ V` across `M` and let it act on `M`.  The
pair crosses `M` through the field goal, for which the coend algebra is commutative; with the
braiding of the whole pair the operator would in general not be linear over `B = F`. -/
def coendOperator (F : CoendAlgebra A) (r : F.X ⟶ B) (M : Mod A B) (V : A) [HasRightDual V] :
    M.X ⊗ (Vᘁ : A) ⟶ M.X ⊗ (Vᘁ : A) :=
  M.X ◁ ((ρ_ (Vᘁ : A)).inv ≫ (Vᘁ : A) ◁ η_ V (Vᘁ : A) ≫ (α_ (Vᘁ : A) V (Vᘁ : A)).inv) ≫
    (α_ M.X ((Vᘁ : A) ⊗ V) (Vᘁ : A)).inv ≫
      (fieldGoal M.X V ≫ (F.ι V ≫ r) ▷ M.X ≫ γ[B, M.X]) ▷ (Vᘁ : A)

/-- **Agreement with Proposition 4.10 and Corollary 4.11.**  Let the coend algebra `F` act on the
modules over `B` through `r : F ⟶ B`, and let this action give the automorphism `Γ`, which is the
source's `L_A` at the duals.  Then the moment map of the free module `B` is `r`.  For `B = F` and
`r` the identity, the modules are those over the category of the annulus. -/
theorem isMomentMap_iff_eq_of_coendOperator (F : CoendAlgebra A) (r : F.X ⟶ B)
    (Γ : ∀ (m : Mod A B) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a)
    (hΓ : ∀ {m m' : Mod A B} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g))
    (h : ∀ (M : Mod A B) (V : A) [HasRightDual V],
      (Γ M (Vᘁ : A)).hom.hom = coendOperator B F r M V)
    (ρ : F.X ⟶ (internalEnd (A := A) (Mod.regular B)).X) :
    IsMomentMap F (Mod.regular B) Γ ρ ↔ toB B ρ = r := by
  have key (V : A) [HasRightDual V] (f : (Vᘁ : A) ⊗ V ⟶ B) :
      (λ_ (Vᘁ ⊗ V)).inv ≫ η[B] ▷ (Vᘁ ⊗ V) ≫ (α_ B (Vᘁ : A) V).inv ≫
        (B ◁ ((ρ_ (Vᘁ : A)).inv ≫ (Vᘁ : A) ◁ η_ V (Vᘁ : A) ≫ (α_ (Vᘁ : A) V (Vᘁ : A)).inv) ≫
          (α_ B ((Vᘁ : A) ⊗ V) (Vᘁ : A)).inv ≫
            (fieldGoal B V ≫ f ▷ B ≫ μ[B]) ▷ (Vᘁ : A)) ▷ V ≫
          (α_ B (Vᘁ : A) V).hom ≫ B ◁ ε_ V (Vᘁ : A) ≫ (ρ_ B).hom = f := by
    have hg : η[B] ▷ ((Vᘁ : A) ⊗ V) ≫ fieldGoal B V =
        (λ_ ((Vᘁ : A) ⊗ V)).hom ≫ (ρ_ ((Vᘁ : A) ⊗ V)).inv ≫ ((Vᘁ : A) ⊗ V) ◁ η[B] := by
      calc _ = 𝟙 _ ⊗≫ (η[B] ▷ (Vᘁ : A) ≫ (β_ B (Vᘁ : A)).hom) ▷ V ⊗≫
            (Vᘁ : A) ◁ (β_ V B).inv ⊗≫ 𝟙 _ := by rw [fieldGoal]; monoidal
        _ = 𝟙 _ ⊗≫ (Vᘁ : A) ◁ (η[B] ▷ V ≫ (β_ V B).inv) ⊗≫ 𝟙 _ := by
          rw [braiding_naturality_left, braiding_tensorUnit_left]; monoidal
        _ = _ := by rw [braiding_inv_naturality_left, braiding_inv_tensorUnit_right]; monoidal
    have hb : η[B] ▷ ((Vᘁ : A) ⊗ V) ≫ fieldGoal B V ≫ f ▷ B ≫ μ[B] =
        (λ_ ((Vᘁ : A) ⊗ V)).hom ≫ f := by
      rw [reassoc_of% hg, whisker_exchange_assoc, MonObj.mul_one]
      simp
    calc _ = 𝟙 _ ⊗≫ (η[B] ▷ ((Vᘁ : A) ⊗ (𝟙_ A ⊗ V)) ≫
          B ◁ ((Vᘁ : A) ◁ η_ V (Vᘁ : A) ▷ V)) ⊗≫
            (fieldGoal B V ≫ f ▷ B ≫ μ[B]) ▷ ((Vᘁ : A) ⊗ V) ⊗≫
              B ◁ ε_ V (Vᘁ : A) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Vᘁ : A) ◁ η_ V (Vᘁ : A) ▷ V ⊗≫
          (η[B] ▷ ((Vᘁ : A) ⊗ V) ≫ fieldGoal B V ≫ f ▷ B ≫ μ[B]) ▷
            ((Vᘁ : A) ⊗ V) ⊗≫ B ◁ ε_ V (Vᘁ : A) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (Vᘁ : A) ◁ η_ V (Vᘁ : A) ▷ V ⊗≫
          (f ▷ ((Vᘁ : A) ⊗ V) ≫ B ◁ ε_ V (Vᘁ : A)) ⊗≫ 𝟙 _ := by
        rw [hb]; monoidal
      _ = 𝟙 _ ⊗≫ (Vᘁ : A) ◁ (η_ V (Vᘁ : A) ▷ V ⊗≫ V ◁ ε_ V (Vᘁ : A)) ⊗≫ f ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = f := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [isMomentMap_regular_iff B F Γ hΓ]
  have hV (V : A) [HasRightDual V] : (λ_ (Vᘁ ⊗ V)).inv ≫ η[B] ▷ (Vᘁ ⊗ V) ≫
      (α_ B (Vᘁ : A) V).inv ≫ (Γ (Mod.regular B) (Vᘁ : A)).hom.hom ▷ V ≫
        (α_ B (Vᘁ : A) V).hom ≫ B ◁ ε_ V (Vᘁ : A) ≫ (ρ_ B).hom = F.ι V ≫ r := by
    rw [h]
    exact key V (F.ι V ≫ r)
  exact ⟨fun hρ => (F.universal _ (fun V _ => F.ι V ≫ r) fun V W _ _ φ => by
      rw [← Category.assoc, F.dinatural, Category.assoc]).unique
        (fun V _ => (hρ V).trans (hV V)) fun _ _ => rfl,
    fun hρ V _ => (congrArg (F.ι V ≫ ·) hρ).trans (hV V).symm⟩

end RegularModule

section Unit

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

attribute [local instance] isLeftAdjoint_actionLeft_unit

/-- A character of the coend algebra as a map to the internal endomorphisms of the unit. -/
def ofCharacter (F : CoendAlgebra A) (g : F.X ⟶ 𝟙_ A) (h₁ : F.one ≫ g = 𝟙 _)
    (h₂ : F.mul ≫ g = (g ⊗ₘ g) ≫ (λ_ (𝟙_ A)).hom) :
    F.toMon ⟶ internalEnd (A := A) (𝟙_ A) :=
  Mon.Hom.mk' (unitLift g) (one_unitLift F g h₁) (mul_unitLift F g h₂)

theorem braiding_mul_internalEnd_unit (F : CoendAlgebra A) (g : F.X ⟶ 𝟙_ A)
    (h : F.mul ≫ g = (g ⊗ₘ g) ≫ (λ_ (𝟙_ A)).hom) :
    F.mul ≫ unitLift g = (unitLift g ⊗ₘ unitLift g) ≫ (β_ _ _).hom ≫
      μ[(actionLeft A (𝟙_ A)).rightAdjoint.obj (𝟙_ A)] := by
  rw [BraidedCategory.braiding_naturality_assoc, ← mul_unitLift F g h]
  refine hom_ext_ev (𝟙_ A) ?_
  simp only [actionHomRight_comp, Category.assoc, unitLift_ev]
  change 𝟙_ A ◁ F.mul ≫ (λ_ F.X).hom ≫ g =
    𝟙_ A ◁ (β_ F.X F.X).hom ≫ 𝟙_ A ◁ F.mul ≫ (λ_ F.X).hom ≫ g
  rw [leftUnitor_naturality_assoc, leftUnitor_naturality_assoc, h,
    ← BraidedCategory.braiding_naturality_assoc, braiding_leftUnitor, unitors_equal]

/-- A character of the coend algebra as a map to the braided opposite of the internal
endomorphisms of the unit. -/
def ofCharacterOp (F : CoendAlgebra A) (g : F.X ⟶ 𝟙_ A) (h₁ : F.one ≫ g = 𝟙 _)
    (h₂ : F.mul ≫ g = (g ⊗ₘ g) ≫ (λ_ (𝟙_ A)).hom) :
    F.toMon ⟶ Mon.braidedOpposite (internalEnd (A := A) (𝟙_ A)) :=
  Mon.Hom.mk' (unitLift g) (one_unitLift F g h₁) (braiding_mul_internalEnd_unit F g h₂)

end Unit

section Crossed

open CrossedRel

variable {G : Type} [CommGroup G]

attribute [local instance] isLeftAdjoint_actionLeft_unit

/-- For the regular module over the crossed sets of an abelian group, with its monodromy
followed by the action of `z`, the moment map of the unit object is the character of `z`: on
the free crossed set it relates `(a, b)` to the point exactly when `b = z • a`. -/
theorem exists_isMomentMap_crossed (z : G) :
    ∃ (ρ : (crossedCoend G).toMon ⟶
        Mon.braidedOpposite (internalEnd (A := CrossedRel G) (𝟙_ (CrossedRel G))))
      (g : coend G ⟶ 𝟙_ (CrossedRel G)),
      IsMomentMap (crossedCoend G) (𝟙_ _)
          (twist (translate z) (translate_tensor z) (regular (CrossedRel G))).aut ρ.hom ∧
        𝟙_ (CrossedRel G) ⊴ᵣ ρ.hom ≫ internalHomEv (𝟙_ _) (𝟙_ _) = (λ_ (coend G)).hom ≫ g ∧
          ∀ a b : G, Hom.rel (coendι (orbit (1 : G)) ≫ g) ((a, b) : G × G) PUnit.unit ↔
            b = z * a := by
  refine ⟨ofCharacterOp (crossedCoend G) (character z) (one_character z) (mul_character z),
    character z, (isMomentMap_iff_inverse_loop _ _ _ _).2 fun V _ => ?_, unitLift_ev _,
    fun a b => ?_⟩
  · refine (comp_unitLift_ev (coendι V) (character z)).trans ?_
    rw [ι_character]
    rw [twist_regular_aut_unit_inv]
    simp [← unitors_equal]
  · constructor
    · rintro ⟨q, ⟨v, hv, -, hm⟩, hq⟩
      obtain rfl : a = v := hv
      obtain rfl : q.move = z := hq
      exact hm
    · rintro rfl
      exact ⟨⟨(orbit (1 : G)).deg a, z⟩, ⟨a, rfl, rfl, rfl⟩, rfl⟩

/-- Example: for the regular module of the crossed sets of an abelian group, the vacuum marking,
the moment map of the unit object is the counit: evaluation on every component. -/
theorem exists_isMomentMap_regular (G : Type) [CommGroup G] :
    ∃ ρ : (crossedCoend G).toMon ⟶
        Mon.braidedOpposite (internalEnd (A := CrossedRel G) (𝟙_ (CrossedRel G))),
      IsMomentMap (crossedCoend G) (𝟙_ _) (regular (CrossedRel G)).aut ρ.hom ∧
        ∀ (V : CrossedRel G) [HasRightDual V],
          𝟙_ (CrossedRel G) ⊴ᵣ ((crossedCoend G).ι V ≫ ρ.hom) ≫
              internalHomEv (𝟙_ (CrossedRel G)) (𝟙_ _) =
            𝟙_ (CrossedRel G) ⊴ᵣ ε_ V (Vᘁ : CrossedRel G) ≫ (ρᵣ (𝟙_ (CrossedRel G))).hom := by
  have hval : ∀ (V : CrossedRel G) [HasRightDual V],
      𝟙_ (CrossedRel G) ⊴ᵣ (coendι V ≫ unitLift (character 1)) ≫
          internalHomEv (𝟙_ (CrossedRel G)) (𝟙_ _) =
        𝟙_ (CrossedRel G) ◁ ε_ V (Vᘁ : CrossedRel G) ≫ (ρ_ (𝟙_ (CrossedRel G))).hom := by
    intro V _
    refine (comp_unitLift_ev (coendι V) (character 1)).trans ?_
    have h : (translate (1 : G)).inv.app V = 𝟙 V := hom_ext fun x y => by
      change (MulAction.toPerm (1 : G)).symm x = y ↔ x = y
      simp [MulAction.toPerm_symm_apply]
    rw [ι_character, h]
    refine (congrArg (fun z => (λ_ _).hom ≫ z) ?_).trans
      ((leftUnitor_naturality (ε_ V (Vᘁ : CrossedRel G))).symm.trans (by rw [unitors_equal]))
    exact (congrArg (· ≫ ε_ V (Vᘁ : CrossedRel G))
      (MonoidalCategory.whiskerLeft_id (Vᘁ : CrossedRel G) V)).trans (Category.id_comp _)
  refine ⟨ofCharacterOp (crossedCoend G) (character 1) (one_character _) (mul_character _),
    (isMomentMap_iff_inverse_loop _ _ _ _).2 fun V _ => (hval V).trans ?_, hval⟩
  have h₁ : ((regular (CrossedRel G)).aut (𝟙_ (CrossedRel G)) V).inv = 𝟙 _ := by
    change (β_ (𝟙_ (CrossedRel G)) V).hom ≫ (β_ V (𝟙_ (CrossedRel G))).hom = _
    simp
  rw [h₁]
  simp

/-- Across a pair the translation by `z` of the second disc is that by `z⁻¹` of the first: the
conjugate of the translation by `z` is the translation by `z⁻¹`. -/
theorem isConjugateAt_translate (z : G) (N : CrossedRel G) :
    IsConjugateAt N (fun m a => whiskerLeftIso m ((translate z).app a))
      (fun m a => whiskerLeftIso m ((translate z⁻¹).app a)) := fun V _ => by
  change (N ◁ (translate z⁻¹).hom.app (Vᘁ : CrossedRel G)) ▷ V ≫
      (α_ N (Vᘁ : CrossedRel G) V).hom ≫ N ◁ ε_ V (Vᘁ : CrossedRel G) ≫ (ρ_ N).hom =
    (N ⊗ (Vᘁ : CrossedRel G)) ◁ (translate z).hom.app V ≫
      (α_ N (Vᘁ : CrossedRel G) V).hom ≫ N ◁ ε_ V (Vᘁ : CrossedRel G) ≫ (ρ_ N).hom
  have hn := (translate z).hom.naturality (ε_ V (Vᘁ : CrossedRel G))
  rw [translate_tensor] at hn
  have h₁ : (translate z).hom.app (𝟙_ (CrossedRel G)) = 𝟙 _ :=
    hom_ext fun _ _ => iff_of_true rfl rfl
  rw [h₁] at hn
  dsimp only [Functor.id_map, Functor.id_obj] at hn
  rw [Category.comp_id] at hn
  have hz : (translate z⁻¹).hom.app (Vᘁ : CrossedRel G) ≫ (translate z).hom.app _ = 𝟙 _ :=
    hom_ext fun x y => by
      constructor
      · rintro ⟨w, h, h'⟩
        obtain rfl : z⁻¹ • x = w := h
        obtain rfl : z • z⁻¹ • x = y := h'
        exact (smul_inv_smul z x).symm
      · rintro (rfl : x = y)
        exact ⟨z⁻¹ • x, rfl, smul_inv_smul z x⟩
  have key : (translate z⁻¹).hom.app (Vᘁ : CrossedRel G) ▷ V ≫ ε_ V (Vᘁ : CrossedRel G) =
      (Vᘁ : CrossedRel G) ◁ (translate z).hom.app V ≫ ε_ V (Vᘁ : CrossedRel G) := by
    conv_lhs => rw [hn, MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
      hz, id_whiskerRight, Category.id_comp]
  simp only [whisker_assoc, Category.assoc,
    Iso.inv_hom_id_assoc, tensor_whiskerLeft, Functor.id_obj]
  rw [← whiskerLeft_comp_assoc, key, whiskerLeft_comp_assoc]

/-- For `ℤ/3` the translation by a generator is not its own conjugate: the conjugate goes the
other way. -/
theorem not_isConjugateAt_translate :
    ¬ IsConjugateAt (𝟙_ (CrossedRel (Multiplicative (ZMod 3))))
      (fun m a => whiskerLeftIso m ((translate (Multiplicative.ofAdd (1 : ZMod 3))).app a))
      (fun m a => whiskerLeftIso m ((translate (Multiplicative.ofAdd (1 : ZMod 3))).app a)) := by
  intro h
  let z : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  let V : CrossedRel (Multiplicative (ZMod 3)) := orbit 1
  have e := eq_of_isConjugateAt _ (isConjugateAt_translate z _) h V
  have hr : Hom.rel (𝟙_ (CrossedRel (Multiplicative (ZMod 3))) ◁
      (translate z).hom.app (Vᘁ : CrossedRel (Multiplicative (ZMod 3))))
      ((PUnit.unit, 1) : PUnit × Multiplicative (ZMod 3))
      ((PUnit.unit, z * 1) : PUnit × Multiplicative (ZMod 3)) := ⟨rfl, rfl⟩
  have e' : (whiskerLeftIso (𝟙_ _) ((translate z⁻¹).app _)).hom =
      (whiskerLeftIso (𝟙_ _)
        ((translate z).app (Vᘁ : CrossedRel (Multiplicative (ZMod 3))))).hom := e
  simp only [whiskerLeftIso_hom, Iso.app_hom] at e'
  rw [← e'] at hr
  obtain ⟨-, hq⟩ := hr
  change z⁻¹ * 1 = z * 1 at hq
  exact absurd hq (by decide)

/-- The automorphism of the action that translates by `z⁻¹`, which contracts on a pair as the
translation of its second factor by `z`, has as moment map at the unit object a map of algebras,
the character of `z⁻¹`. -/
theorem exists_isMomentMap_crossed_translate (z : G) :
    ∃ (m : (crossedCoend G).toMon ⟶ internalEnd (A := CrossedRel G) (𝟙_ (CrossedRel G)))
      (g : coend G ⟶ 𝟙_ (CrossedRel G)),
      IsMomentMap (crossedCoend G) (𝟙_ _)
          (fun m a => whiskerLeftIso m ((translate z⁻¹).app a)) m.hom ∧
        𝟙_ (CrossedRel G) ⊴ᵣ m.hom ≫ internalHomEv (𝟙_ _) (𝟙_ _) = (λ_ (coend G)).hom ≫ g ∧
          ∀ a b : G, Hom.rel (coendι (orbit (1 : G)) ≫ g) ((a, b) : G × G) PUnit.unit ↔
            z * b = a := by
  let T : ∀ m a : CrossedRel G, m ⊗ a ≅ m ⊗ a :=
    fun m a => whiskerLeftIso m ((translate z⁻¹).app a)
  have hag : ∀ (V : CrossedRel G) [HasRightDual V],
      (T (𝟙_ _) (Vᘁ : CrossedRel G)).hom ▷ V ≫ (α_ (𝟙_ _) (Vᘁ : CrossedRel G) V).hom ≫
          𝟙_ (CrossedRel G) ◁ ε_ V (Vᘁ : CrossedRel G) ≫ (ρ_ _).hom =
        (𝟙_ _ ⊗ (Vᘁ : CrossedRel G)) ◁ (translate z).hom.app V ≫
          (α_ (𝟙_ _) (Vᘁ : CrossedRel G) V).hom ≫
            𝟙_ (CrossedRel G) ◁ ε_ V (Vᘁ : CrossedRel G) ≫ (ρ_ _).hom :=
    fun V _ => isConjugateAt_translate z _ V
  refine ⟨ofCharacter (crossedCoend G) (character z⁻¹) (one_character _) (mul_character _),
    character z⁻¹, ⟨fun {m m' a a'} f g => ?_, fun V _ => ?_⟩, unitLift_ev _, fun a b => ?_⟩
  · change (f ⊗ₘ g) ≫ m' ◁ (translate z⁻¹).hom.app a' =
      m ◁ (translate z⁻¹).hom.app a ≫ (f ⊗ₘ g)
    have hn : g ≫ (translate z⁻¹).hom.app a' = (translate z⁻¹).hom.app a ≫ g :=
      (translate z⁻¹).hom.naturality g
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hn,
      MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]
    rfl
  · refine Eq.trans ((comp_unitLift_ev (coendι V) (character z⁻¹)).trans ?_)
      (congrArg ((α_ _ _ _).inv ≫ ·) (hag V)).symm
    have h : (translate z⁻¹).inv.app V = (translate z).hom.app V :=
      hom_ext fun x y => by
        change (MulAction.toPerm z⁻¹).symm x = y ↔ z • x = y
        simp [MulAction.toPerm_symm_apply]
    rw [ι_character, h]
    simp [← unitors_equal]
  · constructor
    · rintro ⟨q, ⟨v, hv, -, hm⟩, hq⟩
      obtain rfl : a = v := hv
      obtain hq : q.move = z⁻¹ := hq
      change b = q.move * a at hm
      rw [hm, hq, mul_inv_cancel_left]
    · intro h
      exact ⟨⟨(orbit (1 : G)).deg a, z⁻¹⟩, ⟨a, rfl, rfl, eq_inv_mul_of_mul_eq h⟩, rfl⟩

/-- The automorphisms of `m ⊗ a` that are the identity at the unit object and translate `a` by a
generator elsewhere. -/
def unnaturalAut (m a : CrossedRel (Multiplicative (ZMod 3))) : m ⊗ a ≅ m ⊗ a :=
  open scoped Classical in
  if m = 𝟙_ _ then Iso.refl _
  else whiskerLeftIso m ((translate (Multiplicative.ofAdd (1 : ZMod 3))).app a)

/-- Only automorphisms of the action functor have moment maps: a family that is the trivial one
at the object, so has there the formula of the counit, and is not natural has none. -/
theorem not_exists_isMomentMap_unnatural :
    ¬ ∃ ρ : (crossedCoend (Multiplicative (ZMod 3))).X ⟶
        (internalEnd (A := CrossedRel (Multiplicative (ZMod 3))) (𝟙_ (CrossedRel _))).X,
      IsMomentMap (crossedCoend (Multiplicative (ZMod 3))) (𝟙_ _) unnaturalAut ρ := by
  rintro ⟨ρ, h, -⟩
  let X : CrossedRel (Multiplicative (ZMod 3)) := orbit 1
  let f : X ⟶ 𝟙_ _ := (⟨fun _ _ => True, fun {x _} _ => by
      exact (show ∀ t : Multiplicative (ZMod 3), t * 1 * t⁻¹ = 1 by intro t; simp) x,
    fun _ _ _ _ => trivial⟩ : Hom X (𝟙_ (CrossedRel (Multiplicative (ZMod 3)))))
  have hX : X ≠ 𝟙_ _ := fun e => by
    have : Subsingleton X.α := by rw [e]; exact inferInstanceAs (Subsingleton PUnit)
    exact absurd (show (1 : Multiplicative (ZMod 3)) = Multiplicative.ofAdd (1 : ZMod 3) from
      this.elim _ _) (by decide)
  have h' := h f (𝟙 X)
  rw [unnaturalAut, if_pos rfl, unnaturalAut, if_neg hX] at h'
  have hr : Hom.rel ((f ⊗ₘ 𝟙 X) ≫ (Iso.refl (𝟙_ _ ⊗ X)).hom)
      ((1, 1) : Multiplicative (ZMod 3) × Multiplicative (ZMod 3))
      ((PUnit.unit, 1) : PUnit × Multiplicative (ZMod 3)) := ⟨_, ⟨trivial, rfl⟩, rfl⟩
  erw [h'] at hr
  obtain ⟨q, ⟨-, hq⟩, -, hq'⟩ := hr
  have hq₁ : Multiplicative.ofAdd (1 : ZMod 3) * 1 = q.2 := hq
  have hq₂ : q.2 = (1 : Multiplicative (ZMod 3)) := hq'
  rw [hq₂] at hq₁
  revert hq₁
  decide

/-- The double braiding of `m` with the free crossed set on a point of degree `1`, and the identity
of `m ⊗ a` for every other `a`: a family that is natural in `m` alone. -/
def oneSidedAut (m a : CrossedRel (Multiplicative (ZMod 3))) : m ⊗ a ≅ m ⊗ a :=
  open scoped Classical in
  if a = orbit 1 then β_ m a ≪≫ β_ a m else Iso.refl _

/-- Nor has a family a moment map that is natural in the object of the module alone, though it is
the trivial one at the unit object. -/
theorem not_exists_isMomentMap_oneSided :
    ¬ ∃ ρ : (crossedCoend (Multiplicative (ZMod 3))).X ⟶
        (internalEnd (A := CrossedRel (Multiplicative (ZMod 3))) (𝟙_ (CrossedRel _))).X,
      IsMomentMap (crossedCoend (Multiplicative (ZMod 3))) (𝟙_ _) oneSidedAut ρ := by
  rintro ⟨ρ, h, -⟩
  let X : CrossedRel (Multiplicative (ZMod 3)) := orbit 1
  let Y : CrossedRel (Multiplicative (ZMod 3)) := orbit (Multiplicative.ofAdd 1)
  have hd : ∀ x : X.α, X.deg x = 1 :=
    show ∀ t : Multiplicative (ZMod 3), t * 1 * t⁻¹ = 1 by intro t; simp
  let g : X ⟶ X ⊗ X := (⟨fun x p => p = (x, x), fun {x p} hp => by
      subst hp
      exact ((congrArg₂ (· * ·) (hd x) (hd x)).trans ((mul_one 1).trans (hd x).symm)).symm,
    fun t x p hp => by subst hp; rfl⟩ : Hom X (X ⊗ X))
  have hX : X ⊗ X ≠ X := fun e => by
    have := congrArg (fun Z : CrossedRel (Multiplicative (ZMod 3)) => Nat.card Z.α) e
    change Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) =
      Nat.card (Multiplicative (ZMod 3)) at this
    simp at this
  have h' := h (𝟙 Y) g
  rw [oneSidedAut, if_neg hX, oneSidedAut, if_pos rfl] at h'
  have hr : Hom.rel ((𝟙 Y ⊗ₘ g) ≫ (Iso.refl (Y ⊗ X ⊗ X)).hom)
      ((1, 1) : Multiplicative (ZMod 3) × Multiplicative (ZMod 3))
      ((1, 1, 1) : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) :=
    ⟨_, ⟨rfl, rfl⟩, rfl⟩
  erw [h'] at hr
  obtain ⟨r, ⟨s, hs, hs'⟩, -, hq⟩ := hr
  have h₁ : 1 * Multiplicative.ofAdd (1 : ZMod 3) * 1⁻¹ * 1 = s.1 := congrArg Prod.fst hs
  have h₂ : s.1 = r.2 := congrArg Prod.snd hs'
  have h₃ : (1 : Multiplicative (ZMod 3)) = r.2 := congrArg Prod.fst hq
  exact absurd (h₁.trans (h₂.trans h₃.symm)) (by decide)

/-- In the algebra of the coend algebra of crossed sets the point `(s₁, c₁)` times `(s₂, c₂)` is
defined when `c₂ = c₁ t`, for `t = s₁⁻¹ c₁ s₁ c₁⁻¹`, and is then `(s₁ t s₂ t⁻¹, c₁)`. -/
theorem rel_toMon_mul_crossed (G : Type) [Group G] (s₁ c₁ s₂ c₂ : G) (q : CoendPt G) :
    Hom.rel μ[(crossedCoend G).toMon.X]
        (((⟨s₁, c₁⟩ : CoendPt G), (⟨s₂, c₂⟩ : CoendPt G)) : CoendPt G × CoendPt G) q ↔
      c₂ = c₁ * (s₁⁻¹ * c₁ * s₁ * c₁⁻¹) ∧
        q = ⟨s₁ * (s₁⁻¹ * c₁ * s₁ * c₁⁻¹) * s₂ * (s₁⁻¹ * c₁ * s₁ * c₁⁻¹)⁻¹, c₁⟩ :=
  rel_coendMul _ _ _

/-- The algebra of the coend algebra of crossed sets is commutative through a field goal: a factor
`V* ⊗ V` on the right of a product passes to the left by the braiding at `V*` and the inverse
braiding at `V`. -/
theorem toMon_fieldGoal_crossed (G : Type) [Group G] (V : CrossedRel G) [HasRightDual V] :
    (crossedCoend G).toMon.X ◁ (crossedCoend G).ι V ≫ μ[(crossedCoend G).toMon.X] =
      ((α_ (crossedCoend G).toMon.X (Vᘁ : CrossedRel G) V).inv ≫
        (β_ _ (Vᘁ : CrossedRel G)).hom ▷ V ≫ (α_ _ _ V).hom ≫
        (Vᘁ : CrossedRel G) ◁ (β_ V _).inv ≫ (α_ _ V _).inv) ≫
        (crossedCoend G).ι V ▷ _ ≫ μ[(crossedCoend G).toMon.X] :=
  whiskerLeft_coendι_coendMul V

/-- The braided opposite of the coend algebra of the crossed sets of `S₃` has another product. -/
theorem braidedOpposite_coend_ne (F : CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3))))
    (e : F.X = coend _) (h : F.mul ≫ eqToHom e = (eqToHom e ⊗ₘ eqToHom e) ≫ coendMul) :
    μ[(Mon.braidedOpposite F.toMon).X] ≠ μ[F.toMon.X] := by
  intro h'
  refine coendMul_ne_braiding_coendMul ((cancel_epi (eqToHom e ⊗ₘ eqToHom e)).1 ?_)
  rw [BraidedCategory.braiding_naturality_assoc, ← h]
  exact ((congrArg (· ≫ eqToHom e) h').symm.trans (Category.assoc _ _ _))

/-- The braid in the product matters: for every coend algebra of the crossed sets of `S₃`, the
product in its algebra of the coend maps of the free crossed sets on points of degrees `(0 1)` and
`(1 2)` is not the one in which the first pair crosses by the inverse braiding. -/
theorem toMon_mul_ι_ne_inverse_braid (F : CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3))))
    (V W : CrossedRel (Equiv.Perm (Fin 3))) (hV : V = orbit (Equiv.swap 0 1))
    (hW : W = orbit (Equiv.swap 1 2)) :
    (F.ι V ⊗ₘ F.ι W) ≫ μ[F.toMon.X] ≠
      ((α_ ((Vᘁ : CrossedRel _) ⊗ V) (Wᘁ : CrossedRel _) W).inv ≫
        (β_ (Wᘁ : CrossedRel _) ((Vᘁ : CrossedRel _) ⊗ V)).inv ▷ W ≫
        (α_ (Wᘁ : CrossedRel _) ((Vᘁ : CrossedRel _) ⊗ V) W).hom ≫
        (Wᘁ : CrossedRel _) ◁ (α_ (Vᘁ : CrossedRel _) V W).hom ≫
        (α_ (Wᘁ : CrossedRel _) (Vᘁ : CrossedRel _) (V ⊗ W)).inv) ≫
      @CoendAlgebra.ι _ _ _ _ F (V ⊗ W) hasRightDualTensor :=
  CoendAlgebraSanity.crossed_mul_ι_ne_inverse_braid F V W hV hW

/-- No algebra of a coend algebra of the crossed sets of `S₃` is commutative, so its braided
opposite has another product, whichever coend algebra is taken. -/
theorem braidedOpposite_toMon_ne (F : CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3)))) :
    μ[(Mon.braidedOpposite F.toMon).X] ≠ μ[F.toMon.X] :=
  fun h => CoendAlgebraSanity.crossed_mul_ne_braiding_mul F h.symm

end Crossed

section Objects

open CrossedRel

variable {G : Type} [Group G]

/-- The action of the coend of crossed sets on a crossed set `N`: the point `(s, c)` carries `n`
to `s • n` when `c` is the inverse of the degree of `s • n`. -/
def objectAction (N : CrossedRel G) : N ⊗ coend G ⟶ N :=
  (⟨fun p n' => n' = p.2.base • p.1 ∧ p.2.move = (N.deg n')⁻¹,
    fun {p n'} ⟨h₁, h₂⟩ => by
      change N.deg p.1 * (p.2.base⁻¹ * p.2.move * p.2.base * p.2.move⁻¹) = N.deg n'
      rw [h₂, h₁, N.deg_smul]
      group,
    fun g p n' ⟨h₁, h₂⟩ => ⟨by
      change g • n' = (g * p.2.base * g⁻¹) • g • p.1
      rw [h₁, smul_smul, smul_smul]
      group, by
      change g * p.2.move * g⁻¹ = (N.deg (g • n'))⁻¹
      rw [h₂, N.deg_smul]
      group⟩⟩ : Hom (N ⊗ coend G) N)

theorem one_objectAction (N : CrossedRel G) :
    N ◁ coendOne ≫ objectAction N = (ρ_ N).hom := by
  refine hom_ext fun p n' => ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨n, q⟩, ⟨h₁, h₂⟩, h₃, -⟩
    obtain rfl : p.1 = n := h₁
    have h₂' : q.base = 1 := h₂
    change p.1 = n'
    rw [h₃, h₂', one_smul]
  · obtain rfl : p.1 = n' := h
    exact ⟨((p.1, (⟨1, (N.deg p.1)⁻¹⟩ : CoendPt G)) : N.α × CoendPt G), ⟨rfl, rfl⟩,
      (one_smul _ _).symm, rfl⟩

/-- The action is one of the opposite algebra: a product acts by its second factor, carried
past the first, and then by the first. -/
theorem mul_objectAction (N : CrossedRel G) :
    N ◁ coendMul ≫ objectAction N = N ◁ (β_ (coend G) (coend G)).hom ≫
      (α_ N (coend G) (coend G)).inv ≫ objectAction N ▷ coend G ≫ objectAction N := by
  refine hom_ext fun p n' => ?_
  obtain ⟨n, p₁, p₂⟩ := p
  constructor
  · rintro ⟨⟨m, q⟩, ⟨hm, hc, hq⟩, h₁, h₂⟩
    obtain rfl : n = m := hm
    obtain rfl : q = p₁.mul p₂ := hq
    change p₂.move = p₁.move * p₁.twist at hc
    change n' = (p₁.base * p₁.twist * p₂.base * p₁.twist⁻¹) • n at h₁
    change p₁.move = (N.deg n')⁻¹ at h₂
    refine ⟨((n, (p₁.twist • p₂, p₁)) : N.α × CoendPt G × CoendPt G), ⟨rfl, rfl⟩,
      (((n, p₁.twist • p₂), p₁) : (N.α × CoendPt G) × CoendPt G), rfl,
      (((p₁.twist * p₂.base * p₁.twist⁻¹) • n, p₁) : N.α × CoendPt G),
      ⟨⟨rfl, ?_⟩, rfl⟩, ?_, h₂⟩
    · have hn : n' = p₁.base • (p₁.twist * p₂.base * p₁.twist⁻¹) • n := by
        rw [h₁, smul_smul]
        group
      change p₁.twist * p₂.move * p₁.twist⁻¹ =
        (N.deg ((p₁.twist * p₂.base * p₁.twist⁻¹) • n))⁻¹
      rw [hc, show p₁.twist * (p₁.move * p₁.twist) * p₁.twist⁻¹ =
        p₁.base⁻¹ * p₁.move * p₁.base by rw [CoendPt.twist]; group]
      rw [h₂, hn, N.deg_smul p₁.base]
      group
    · change n' = p₁.base • (p₁.twist * p₂.base * p₁.twist⁻¹) • n
      rw [h₁, smul_smul]
      group
  · rintro ⟨⟨m, q₁, q₂⟩, ⟨hm, hq⟩, _, rfl, ⟨m', q'⟩, ⟨⟨h₃, h₄⟩, hq'⟩, h₅, h₆⟩
    obtain rfl : n = m := hm
    obtain ⟨hq₁, hq₂⟩ : q₁ = p₁.twist • p₂ ∧ q₂ = p₁ :=
      Prod.ext_iff.1 ((rel_braiding_coend _ _ _).1 hq)
    subst q₁ q₂
    have hq'' : q' = p₁ := hq'.symm
    subst q' 
    change m' = (p₁.twist * p₂.base * p₁.twist⁻¹) • n at h₃
    change p₁.twist * p₂.move * p₁.twist⁻¹ = (N.deg m')⁻¹ at h₄
    change n' = p₁.base • m' at h₅
    change p₁.move = (N.deg n')⁻¹ at h₆
    refine ⟨((n, p₁.mul p₂) : N.α × CoendPt G), ⟨rfl, ?_, rfl⟩, ?_, h₆⟩
    · change p₂.move = p₁.move * p₁.twist
      rw [show p₂.move = p₁.twist⁻¹ * (N.deg m')⁻¹ * p₁.twist by rw [← h₄]; group,
        CoendPt.twist, h₆, h₅, N.deg_smul]
      group
    · change n' = (p₁.base * p₁.twist * p₂.base * p₁.twist⁻¹) • n
      rw [h₅, h₃, smul_smul]
      group

/-- The action of the coend of crossed sets by the loop: the point `(s, c)` carries `n`, of
degree `c`, to `c s⁻¹ c⁻¹ • n`. -/
def loopAction (N : CrossedRel G) : N ⊗ coend G ⟶ N :=
  (⟨fun p n' => n' = (p.2.move * p.2.base⁻¹ * p.2.move⁻¹) • p.1 ∧ p.2.move = N.deg p.1,
    fun {p n'} ⟨h₁, h₂⟩ => by
      change N.deg p.1 * (p.2.base⁻¹ * p.2.move * p.2.base * p.2.move⁻¹) = N.deg n'
      rw [h₁, N.deg_smul, h₂]
      group,
    fun g p n' ⟨h₁, h₂⟩ => ⟨by
      change g • n' = (g * p.2.move * g⁻¹ * (g * p.2.base * g⁻¹)⁻¹ *
        (g * p.2.move * g⁻¹)⁻¹) • g • p.1
      rw [h₁, smul_smul, smul_smul]
      group, by
      change g * p.2.move * g⁻¹ = N.deg (g • p.1)
      rw [h₂, N.deg_smul]⟩⟩ : Hom (N ⊗ coend G) N)

theorem one_loopAction (N : CrossedRel G) :
    N ◁ coendOne ≫ loopAction N = (ρ_ N).hom := by
  refine hom_ext fun p n' => ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨n, q⟩, ⟨h₁, h₂⟩, h₃, -⟩
    obtain rfl : p.1 = n := h₁
    have h₂' : q.base = 1 := h₂
    change p.1 = n'
    rw [h₃, h₂', inv_one, _root_.mul_one, mul_inv_cancel, one_smul]
  · obtain rfl : p.1 = n' := h
    refine ⟨((p.1, (⟨1, N.deg p.1⟩ : CoendPt G)) : N.α × CoendPt G), ⟨rfl, rfl⟩, ?_, rfl⟩
    change p.1 = (N.deg p.1 * (1 : G)⁻¹ * (N.deg p.1)⁻¹) • p.1
    rw [inv_one, _root_.mul_one, mul_inv_cancel, one_smul]

/-- The action by the loop is one of the algebra itself: a product acts by its first factor, and
then by its second. -/
theorem mul_loopAction (N : CrossedRel G) :
    N ◁ coendMul ≫ loopAction N = (α_ N (coend G) (coend G)).inv ≫
      loopAction N ▷ coend G ≫ loopAction N := by
  refine hom_ext fun p n' => ?_
  obtain ⟨n, p₁, p₂⟩ := p
  constructor
  · rintro ⟨⟨m, q⟩, ⟨hm, hc, hq⟩, h₁, h₂⟩
    obtain rfl : n = m := hm
    obtain rfl : q = p₁.mul p₂ := hq
    change p₂.move = p₁.move * p₁.twist at hc
    change n' = (p₁.move * (p₁.base * p₁.twist * p₂.base * p₁.twist⁻¹)⁻¹ * p₁.move⁻¹) • n at h₁
    change p₁.move = N.deg n at h₂
    refine ⟨(((n, p₁), p₂) : (N.α × CoendPt G) × CoendPt G), rfl,
      (((p₁.move * p₁.base⁻¹ * p₁.move⁻¹) • n, p₂) : N.α × CoendPt G),
      ⟨⟨rfl, h₂⟩, rfl⟩, ?_, ?_⟩
    · change n' = (p₂.move * p₂.base⁻¹ * p₂.move⁻¹) •
        (p₁.move * p₁.base⁻¹ * p₁.move⁻¹) • n
      rw [h₁, smul_smul, hc, CoendPt.twist]
      group
    · change p₂.move = N.deg ((p₁.move * p₁.base⁻¹ * p₁.move⁻¹) • n)
      rw [hc, N.deg_smul, ← h₂, CoendPt.twist]
      group
  · rintro ⟨_, rfl, ⟨m, q'⟩, ⟨⟨h₃, h₄⟩, hq'⟩, h₅, h₆⟩
    have hq'' : q' = p₂ := hq'.symm
    subst q'
    change m = (p₁.move * p₁.base⁻¹ * p₁.move⁻¹) • n at h₃
    change p₁.move = N.deg n at h₄
    change n' = (p₂.move * p₂.base⁻¹ * p₂.move⁻¹) • m at h₅
    change p₂.move = N.deg m at h₆
    have hc : p₂.move = p₁.move * p₁.twist := by
      rw [h₆, h₃, N.deg_smul, ← h₄, CoendPt.twist]
      group
    refine ⟨((n, p₁.mul p₂) : N.α × CoendPt G), ⟨rfl, hc, rfl⟩, ?_, h₄⟩
    change n' = (p₁.move * (p₁.base * p₁.twist * p₂.base * p₁.twist⁻¹)⁻¹ * p₁.move⁻¹) • n
    rw [h₅, h₃, smul_smul, hc, CoendPt.twist]
    group

/-- For the regular module over the crossed sets of any group, every object `N` has a moment map,
a map of algebras to the braided opposite of its internal endomorphisms: the point `(s, c)`
carries `n` to `s • n` exactly when `c` is the inverse of the degree of `s • n`. -/
theorem exists_isMomentMap_crossed_object (N : CrossedRel G)
    [(actionLeft (CrossedRel G) N).IsLeftAdjoint] :
    ∃ ρ : (crossedCoend G).toMon ⟶ Mon.braidedOpposite (internalEnd (A := CrossedRel G) N),
      IsMomentMap (crossedCoend G) N (regular (CrossedRel G)).aut ρ.hom ∧
        ∀ (n n' : N.α) (s c : G),
          Hom.rel (N ⊴ᵣ ρ.hom ≫ internalHomEv N N)
              ((n, (⟨s, c⟩ : CoendPt G)) : N.α × CoendPt G) n' ↔
            n' = s • n ∧ c = (N.deg n')⁻¹ := by
  let r : coend G ⟶ (actionLeft (CrossedRel G) N).rightAdjoint.obj N :=
    (Adjunction.ofIsLeftAdjoint (actionLeft (CrossedRel G) N)).homEquiv _ _ (objectAction N)
  have tr {X : CrossedRel G} (f : N ⊙ᵣ X ⟶ N) := homEquiv_ev N f
  have hr : N ◁ r ≫ internalHomEv (A := CrossedRel G) N N = objectAction N := tr _
  have h₁ : coendOne ≫ r = η[(actionLeft (CrossedRel G) N).rightAdjoint.obj N] := by
    refine hom_ext_ev N (Eq.trans ?_ (tr (ρᵣ N).hom).symm)
    rw [actionHomRight_comp, Category.assoc]
    exact (congrArg (N ◁ coendOne ≫ ·) hr).trans (one_objectAction N)
  have h₂ : coendMul ≫ r = (r ⊗ₘ r) ≫ (β_ _ _).hom ≫
      μ[(actionLeft (CrossedRel G) N).rightAdjoint.obj N] := by
    refine hom_ext_ev N ?_
    have hμ := tr ((αᵣ N _ _).hom ≫ internalHomEv (A := CrossedRel G) N N ⊵ᵣ _ ≫
      internalHomEv N N)
    rw [BraidedCategory.braiding_naturality_assoc]
    simp only [actionHomRight_comp, Category.assoc]
    refine Eq.trans ?_ (congrArg (fun q => N ◁ (β_ (coend G) (coend G)).hom ≫
      N ◁ (r ⊗ₘ r) ≫ q) hμ).symm
    refine ((congrArg (N ◁ coendMul ≫ ·) hr).trans (mul_objectAction N)).trans ?_
    change _ = N ◁ (β_ (coend G) (coend G)).hom ≫ N ◁ (r ⊗ₘ r) ≫ (α_ N _ _).inv ≫
      internalHomEv (A := CrossedRel G) N N ▷ _ ≫ internalHomEv (A := CrossedRel G) N N
    rw [MonoidalCategory.tensorHom_def r r, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, hr,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hr]
  refine ⟨Mon.Hom.mk' r h₁ h₂,
    ⟨fun f g => (regular (CrossedRel G)).aut_naturality f g, fun V _ => ?_⟩, fun n n' s c => ?_⟩
  · change N ◁ (coendι V ≫ r) ≫ internalHomEv (A := CrossedRel G) N N = _
    rw [whiskerLeft_comp, Category.assoc, hr]
    refine hom_ext fun p m => ?_
    obtain ⟨n, d, v⟩ := p
    change (∃ q, Hom.rel (N ◁ coendι V) _ q ∧ Hom.rel (objectAction N) q m) ↔
      Hom.rel ((α_ N (Vᘁ : CrossedRel G) V).inv ≫
        ((β_ (Vᘁ : CrossedRel G) N).inv ≫ (β_ N (Vᘁ : CrossedRel G)).inv) ▷ V ≫
          (α_ N (Vᘁ : CrossedRel G) V).hom ≫ N ◁ ε_ V (Vᘁ : CrossedRel G) ≫ (ρ_ N).hom) _ m
    simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
      rel_associator_inv, rel_braiding_inv, rel_rightUnitor_hom, exists_tensor, exists_eq_left']
    constructor
    · rintro ⟨_, q, ⟨rfl, w, hw, hb, hv⟩, hm, hc⟩
      change m = q.base • n at hm
      change q.move = (N.deg m)⁻¹ at hc
      change v = q.move • w at hv
      have hd : ((Vᘁ : CrossedRel G).deg d)⁻¹ • n = m := by
        rw [hm, deg_of_rel_evaluation hw, inv_inv, ← hb]
      refine ⟨_, _, v, ⟨rfl, rfl⟩, _, PUnit.unit, ⟨rfl, ?_⟩, hd⟩
      rw [hd, ← hc, hv]
      exact smul_rel (ε_ V (Vᘁ : CrossedRel G)) q.move hw
    · rintro ⟨x, y, v', ⟨hxy, rfl⟩, x', _, ⟨hx', he⟩, hx⟩
      obtain ⟨hx₁, hy₁⟩ := Prod.ext_iff.1 hxy
      dsimp only at hx₁ hy₁
      have hm : ((Vᘁ : CrossedRel G).deg d)⁻¹ • n = m := hx₁.trans (hx'.trans hx)
      rw [← hy₁, hm] at he
      have hw : Hom.rel (ε_ V (Vᘁ : CrossedRel G))
          ((d, N.deg m • v) : (Vᘁ : CrossedRel G).α × V.α) PUnit.unit := by
        have h' := smul_rel (ε_ V (Vᘁ : CrossedRel G)) (N.deg m) he
        rw [smul_tensorObj] at h'
        simp only [smul_inv_smul] at h'
        exact h'
      refine ⟨n, (⟨V.deg (N.deg m • v), (N.deg m)⁻¹⟩ : CoendPt G),
        ⟨rfl, _, hw, rfl, (inv_smul_smul _ _).symm⟩, ?_, rfl⟩
      change m = V.deg (N.deg m • v) • n
      rw [← inv_inv (V.deg (N.deg m • v)), ← deg_of_rel_evaluation hw, hm]
  · exact iff_of_eq (congrArg (fun f => Hom.rel f _ n') hr)

/-- For the regular module over the crossed sets of any group and the inverse monodromy `E⁻¹`,
the moment map of every object `N` is a map of algebras to the internal endomorphisms
themselves: the point `(s, c)` carries the `n` of degree
`c` to `c s⁻¹ c⁻¹ • n`. -/
theorem exists_isMomentMap_symm_crossed_object (N : CrossedRel G)
    [(actionLeft (CrossedRel G) N).IsLeftAdjoint] :
    ∃ m : (crossedCoend G).toMon ⟶ internalEnd (A := CrossedRel G) N,
      IsMomentMap (crossedCoend G) N (fun n a => ((regular (CrossedRel G)).aut n a).symm) m.hom ∧
        ∀ (n n' : N.α) (s c : G),
          Hom.rel (N ⊴ᵣ m.hom ≫ internalHomEv N N)
              ((n, (⟨s, c⟩ : CoendPt G)) : N.α × CoendPt G) n' ↔
            n' = (c * s⁻¹ * c⁻¹) • n ∧ c = N.deg n := by
  let r : coend G ⟶ (actionLeft (CrossedRel G) N).rightAdjoint.obj N :=
    (Adjunction.ofIsLeftAdjoint (actionLeft (CrossedRel G) N)).homEquiv _ _ (loopAction N)
  have tr {X : CrossedRel G} (f : N ⊙ᵣ X ⟶ N) := homEquiv_ev N f
  have hr : N ◁ r ≫ internalHomEv (A := CrossedRel G) N N = loopAction N := tr _
  have h₁ : coendOne ≫ r = η[(actionLeft (CrossedRel G) N).rightAdjoint.obj N] := by
    refine hom_ext_ev N (Eq.trans ?_ (tr (ρᵣ N).hom).symm)
    rw [actionHomRight_comp, Category.assoc]
    exact (congrArg (N ◁ coendOne ≫ ·) hr).trans (one_loopAction N)
  have h₂ : coendMul ≫ r = (r ⊗ₘ r) ≫
      μ[(actionLeft (CrossedRel G) N).rightAdjoint.obj N] := by
    refine hom_ext_ev N ?_
    have hμ := tr ((αᵣ N _ _).hom ≫ internalHomEv (A := CrossedRel G) N N ⊵ᵣ _ ≫
      internalHomEv N N)
    simp only [actionHomRight_comp, Category.assoc]
    refine Eq.trans ?_ (congrArg (fun q => N ◁ (r ⊗ₘ r) ≫ q) hμ).symm
    refine ((congrArg (N ◁ coendMul ≫ ·) hr).trans (mul_loopAction N)).trans ?_
    change _ = N ◁ (r ⊗ₘ r) ≫ (α_ N _ _).inv ≫
      internalHomEv (A := CrossedRel G) N N ▷ _ ≫ internalHomEv (A := CrossedRel G) N N
    rw [MonoidalCategory.tensorHom_def r r, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, hr,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hr]
  refine ⟨Mon.Hom.mk' r h₁ h₂,
    ⟨fun f g => by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc,
        (regular (CrossedRel G)).aut_naturality f g, Iso.inv_hom_id_assoc],
      fun V _ => Eq.trans ?_ (congrArg ((αᵣ N (Vᘁ : CrossedRel G) V).hom ≫ ·)
        (passed_loop_contraction (regular (CrossedRel G)) N V)).symm⟩, fun n n' s c => ?_⟩
  · change N ◁ (coendι V ≫ r) ≫ internalHomEv (A := CrossedRel G) N N = _
    rw [whiskerLeft_comp, Category.assoc, hr]
    refine hom_ext fun p m => ?_
    obtain ⟨n, d, v⟩ := p
    change (∃ q, Hom.rel (N ◁ coendι V) _ q ∧ Hom.rel (loopAction N) q m) ↔
      Hom.rel ((α_ N (Vᘁ : CrossedRel G) V).inv ≫ ((α_ N (Vᘁ : CrossedRel G) V).hom ≫
        N ◁ (β_ V (Vᘁ : CrossedRel G)).inv ≫ (α_ N V (Vᘁ : CrossedRel G)).inv ≫
          ((β_ V N).inv ≫ (β_ N V).inv) ▷ (Vᘁ : CrossedRel G) ≫
            (α_ N V (Vᘁ : CrossedRel G)).hom ≫ N ◁ (β_ V (Vᘁ : CrossedRel G)).hom ≫
              (α_ N (Vᘁ : CrossedRel G) V).inv) ≫ (α_ N (Vᘁ : CrossedRel G) V).hom ≫
                N ◁ ε_ V (Vᘁ : CrossedRel G) ≫ (ρ_ N).hom) _ m
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
      rel_associator_inv, rel_braiding_hom, rel_braiding_inv, rel_rightUnitor_hom, exists_tensor,
      exists_eq_left']
    constructor
    · rintro ⟨_, q, ⟨rfl, w, hw, hb, hv⟩, hm, hc⟩
      change m = (q.move * q.base⁻¹ * q.move⁻¹) • n at hm
      change q.move = N.deg n at hc
      change v = q.move • w at hv
      have hn : (V.deg v)⁻¹ • n = m := by
        rw [hm, hv, V.deg_smul, hb]
        group
      refine ⟨_, _, _, ⟨rfl, rfl⟩, _, _, _, ⟨rfl, rfl⟩, _, _, _, ⟨rfl, rfl⟩, _, PUnit.unit,
        ⟨rfl, ?_⟩, hn⟩
      have hv1 : (V.deg ((N.deg ((V.deg v)⁻¹ • n))⁻¹ • v)) • (V.deg v)⁻¹ • d =
          ((N.deg ((V.deg v)⁻¹ • n))⁻¹ * N.deg n) • d := by
        rw [smul_smul, N.deg_smul, V.deg_smul]
        group
      rw [hv1, show (N.deg ((V.deg v)⁻¹ • n))⁻¹ • v =
        ((N.deg ((V.deg v)⁻¹ • n))⁻¹ * N.deg n) • w by rw [hv, hc, smul_smul]]
      exact smul_rel (ε_ V (Vᘁ : CrossedRel G)) _ hw
    · rintro ⟨x, x₁, y, ⟨hn, hxy⟩, x₂, y₁, y₂, ⟨h₂', rfl⟩, x', x₃, y', ⟨h₃, h₄⟩, x₄, y₃,
        ⟨h₅, he⟩, hx⟩
      obtain rfl : n = x := hn
      obtain ⟨rfl, hy⟩ := Prod.ext_iff.1 hxy
      dsimp only at hy h₂' h₄
      obtain ⟨hx₂, hy₁⟩ := Prod.ext_iff.1 h₂'
      obtain ⟨hx₃, hy'⟩ := Prod.ext_iff.1 h₄
      dsimp only at hx₂ hy₁ hx₃ hy'
      have hm : (V.deg v)⁻¹ • n = m := hx₂.trans (h₃.trans (h₅.trans hx))
      rw [← hy', ← hx₃, ← hy₁, ← hy] at he
      have hw : Hom.rel (ε_ V (Vᘁ : CrossedRel G))
          ((d, (N.deg n)⁻¹ • v) : (Vᘁ : CrossedRel G).α × V.α) PUnit.unit := by
        have hd : V.deg ((N.deg ((V.deg v)⁻¹ • n))⁻¹ • v) • (V.deg v)⁻¹ • d =
            ((N.deg ((V.deg v)⁻¹ • n))⁻¹ * N.deg n) • d := by
          rw [smul_smul, N.deg_smul, V.deg_smul]
          group
        rw [hd, show (N.deg ((V.deg v)⁻¹ • n))⁻¹ • v =
          ((N.deg ((V.deg v)⁻¹ • n))⁻¹ * N.deg n) • (N.deg n)⁻¹ • v by
            rw [smul_smul, mul_inv_cancel_right]] at he
        exact (smul_rel_iff (ε_ V (Vᘁ : CrossedRel G)) _).1 he
      refine ⟨n, (⟨V.deg ((N.deg n)⁻¹ • v), N.deg n⟩ : CoendPt G),
        ⟨rfl, _, hw, rfl, (smul_inv_smul _ _).symm⟩, ?_, rfl⟩
      change m = (N.deg n * (V.deg ((N.deg n)⁻¹ • v))⁻¹ * (N.deg n)⁻¹) • n
      rw [← hm, V.deg_smul]
      group
  · exact iff_of_eq (congrArg (fun f => Hom.rel f _ n') hr)

end Objects

section NotNative

open CrossedRel

/-- The free crossed set of `S₃` on a point of degree `1` has a moment map into the internal
endomorphisms of the left action and none into those of the right action: no map of algebras
into the latter evaluates to `E` on `V*` followed by the evaluation. -/
theorem exists_isMomentMap_not_native :
    ∃ _ : (actionLeft (CrossedRel (Equiv.Perm (Fin 3)))
        (orbit (1 : Equiv.Perm (Fin 3)))).IsLeftAdjoint,
      (∃ ρ : (crossedCoend (Equiv.Perm (Fin 3))).toMon ⟶
            Mon.braidedOpposite (internalEnd (orbit (1 : Equiv.Perm (Fin 3)))),
          IsMomentMap (crossedCoend (Equiv.Perm (Fin 3))) (orbit (1 : Equiv.Perm (Fin 3)))
            (regular (CrossedRel (Equiv.Perm (Fin 3)))).aut ρ.hom) ∧
        ¬ ∃ m : (crossedCoend (Equiv.Perm (Fin 3))).toMon ⟶
              internalEnd (orbit (1 : Equiv.Perm (Fin 3))),
          ∀ (V : CrossedRel (Equiv.Perm (Fin 3))) [HasRightDual V],
            orbit (1 : Equiv.Perm (Fin 3)) ⊴ᵣ ((crossedCoend _).ι V ≫ m.hom) ≫
                internalHomEv (orbit 1) (orbit 1) =
              (αᵣ (orbit 1) (Vᘁ : CrossedRel _) V).hom ≫
                ((regular (CrossedRel _)).aut (orbit 1) (Vᘁ : CrossedRel _)).hom ⊵ᵣ V ≫
                  (αᵣ (orbit 1) (Vᘁ : CrossedRel _) V).inv ≫
                    orbit 1 ⊴ᵣ ε_ V (Vᘁ : CrossedRel _) ≫ (ρᵣ (orbit 1)).hom := by
  have hA : (actionLeft (CrossedRel (Equiv.Perm (Fin 3)))
      (orbit (1 : Equiv.Perm (Fin 3)))).IsLeftAdjoint :=
    inferInstanceAs (tensorLeft (orbit (1 : Equiv.Perm (Fin 3)))).IsLeftAdjoint
  obtain ⟨ρ, hρ, hv⟩ := exists_isMomentMap_crossed_object (orbit (1 : Equiv.Perm (Fin 3)))
  refine ⟨hA, ⟨ρ, hρ⟩, ?_⟩
  rintro ⟨m, hm⟩
  have e : m.hom = ρ.hom := coend_hom_ext (crossedCoend _) fun V _ =>
    hom_ext_ev _ ((hm V).trans (hρ.2 V).symm)
  refine not_mul_native_objectValue m.hom (fun n n' s c => ?_) (IsMonHom.mul_hom m.hom)
  rw [e]
  exact hv n n' s c

end NotNative

section Symmetric

open CrossedRel

/-- In the braided opposite of the coend algebra of the crossed sets of `S₃` the product of
`(1, (1 2))` and `((1 2), (0 1))` is `((1 2), (0 1))`; with the inverse braiding in the place of
the braiding these two have no product. -/
theorem braidedOpposite_permCoend_rel :
    Hom.rel μ[(Mon.braidedOpposite permCoend).X]
      ((⟨1, Equiv.swap 1 2⟩, ⟨Equiv.swap 1 2, Equiv.swap 0 1⟩) :
        CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3)))
      (⟨Equiv.swap 1 2, Equiv.swap 0 1⟩ : CoendPt (Equiv.Perm (Fin 3))) :=
  ⟨_, (rel_braiding_coend _ _ _).2 rfl, (rel_coendMul _ _ _).2 (by decide +kernel)⟩

end Symmetric

section Balancing

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The regular module over a category with a twist `θ` is balanced over it, by `θ⁻¹`. -/
theorem regular_isBalancedBy (θ : 𝟭 A ≅ 𝟭 A) (hθ : TensorCat.IsTwist θ) :
    (regular A).IsBalancedBy θ θ.symm := by
  refine ⟨hθ, fun m x => ?_⟩
  change θ.inv.app (m ⊗ x) =
    (θ.inv.app m ⊗ₘ θ.inv.app x) ≫ (β_ x m).inv ≫ (β_ m x).inv
  rw [← cancel_epi (θ.hom.app (m ⊗ x)),
    Iso.hom_inv_id_app, hθ m x]
  simp

/-- Over a twist the balancing automorphisms are the solutions of (3.6) with the clockwise
turn of discs. -/
theorem isBalancedBy_iff_of_isTwist {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]
    (E : TensorCat.BraidedModuleCategory A M) (θ : 𝟭 A ≅ 𝟭 A) (hθ : TensorCat.IsTwist θ)
    (φ : 𝟭 M ≅ 𝟭 M) : E.IsBalancedBy θ φ ↔ ∀ (m : M) (x : A),
      φ.hom.app (m ⊙ᵣ x) = (φ.hom.app m ⊙ᵣₘ θ.inv.app x) ≫ (E.aut m x).hom :=
  and_iff_right hθ

/-- The loop commutes with the two automorphisms by naturality, so (3.6) may be read with the loop
first as well. -/
theorem isBalancedBy_iff_aut_first {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]
    (E : TensorCat.BraidedModuleCategory A M) (θ : 𝟭 A ≅ 𝟭 A) (φ : 𝟭 M ≅ 𝟭 M) :
    E.IsBalancedBy θ φ ↔ TensorCat.IsTwist θ ∧ ∀ (m : M) (x : A),
      φ.hom.app (m ⊙ᵣ x) = (E.aut m x).hom ≫ (φ.hom.app m ⊙ᵣₘ θ.inv.app x) :=
  and_congr_right fun _ => forall_congr' fun m => forall_congr' fun x => by
    rw [show (φ.hom.app m ⊙ᵣₘ θ.inv.app x) ≫ (E.aut m x).hom =
      (E.aut m x).hom ≫ (φ.hom.app m ⊙ᵣₘ θ.inv.app x) from
      E.aut_naturality (φ.hom.app m) (θ.inv.app x)]

/-- With the twist itself in the place of its inverse, (3.6) and (3.2) force the square of each
double braiding to act trivially on every object of the module. -/
theorem sq_doubleBraiding_of_printed {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]
    (E : TensorCat.BraidedModuleCategory A M) (θ : 𝟭 A ≅ 𝟭 A) (hθ : TensorCat.IsTwist θ)
    (φ : 𝟭 M ≅ 𝟭 M) (h : ∀ (m : M) (x : A),
      φ.hom.app (m ⊙ᵣ x) = (φ.hom.app m ⊙ᵣₘ θ.hom.app x) ≫ (E.aut m x).hom) (m : M) (x y : A) :
    m ⊴ᵣ (((β_ x y).hom ≫ (β_ y x).hom) ≫ (β_ x y).hom ≫ (β_ y x).hom) = 𝟙 _ := by
  have key := φ.hom.naturality (αᵣ m x y).hom
  dsimp only [Functor.id_map] at key
  change (αᵣ m x y).hom ≫ φ.hom.app ((m ⊙ᵣ x) ⊙ᵣ y) = φ.hom.app (m ⊙ᵣ (x ⊗ y)) ≫ _ at key
  rw [h (m ⊙ᵣ x) y, h m x, h m (x ⊗ y), hθ x y, E.aut_tensor] at key
  have hex : (E.aut (m ⊙ᵣ x) y).hom ≫ (E.aut m x).hom ⊵ᵣ y =
      (E.aut m x).hom ⊵ᵣ y ≫ (E.aut (m ⊙ᵣ x) y).hom := by
    have h' := E.aut_naturality (E.aut m x).hom (𝟙 y)
    rw [actionHom_id] at h'
    exact h'.symm
  have hs : (φ.hom.app m ⊙ᵣₘ (θ.hom.app x ⊗ₘ θ.hom.app y)) ≫
      m ⊴ᵣ ((β_ x y).hom ≫ (β_ y x).hom) =
      m ⊴ᵣ ((β_ x y).hom ≫ (β_ y x).hom) ≫
        (φ.hom.app m ⊙ᵣₘ (θ.hom.app x ⊗ₘ θ.hom.app y)) := by
    rw [← id_actionHom, ← actionHom_comp, ← actionHom_comp]
    congr 1
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · simp
  have hl : φ.hom.app m ⊙ᵣₘ ((β_ x y).hom ≫ (β_ y x).hom ≫
      (θ.hom.app x ⊗ₘ θ.hom.app y)) = m ⊴ᵣ ((β_ x y).hom ≫ (β_ y x).hom) ≫
        (φ.hom.app m ⊙ᵣₘ (θ.hom.app x ⊗ₘ θ.hom.app y)) := by
    rw [← id_actionHom, ← actionHom_comp, Category.id_comp, Category.assoc]
  have hc : ((φ.hom.app m ⊙ᵣₘ θ.hom.app x) ≫ (E.aut m x).hom) ⊙ᵣₘ θ.hom.app y =
      ((φ.hom.app m ⊙ᵣₘ θ.hom.app x) ⊙ᵣₘ θ.hom.app y) ≫ (E.aut m x).hom ⊵ᵣ y := by
    rw [← actionHom_id, ← actionHom_comp]
    exact congrArg _ (Category.comp_id _).symm
  rw [hl, hc] at key
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at key
  rw [← actionHomRight_comp_assoc, reassoc_of% hs, hex,
    ← actionAssocIso_hom_naturality_assoc] at key
  refine (cancel_mono ((φ.hom.app m ⊙ᵣₘ (θ.hom.app x ⊗ₘ θ.hom.app y)) ≫
    (αᵣ m x y).hom ≫ (E.aut m x).hom ⊵ᵣ y ≫ (E.aut (m ⊙ᵣ x) y).hom)).1 ?_
  rw [Category.id_comp, actionHomRight_comp, Category.assoc]
  exact key.symm

/-- A balancing automorphism of the regular module is determined by its value at the unit. -/
theorem regular_isBalancedBy_unique (θ : 𝟭 A ≅ 𝟭 A) {φ φ' : 𝟭 A ≅ 𝟭 A}
    (h : (regular A).IsBalancedBy θ φ) (h' : (regular A).IsBalancedBy θ φ')
    (h₁ : φ.hom.app (𝟙_ A) = φ'.hom.app (𝟙_ A)) : φ = φ' := by
  ext x
  have hn := φ.hom.naturality (λ_ x).hom
  have hn' := φ'.hom.naturality (λ_ x).hom
  dsimp only [Functor.id_map, Functor.id_obj] at hn hn'
  have he : φ.hom.app (𝟙_ A ⊗ x) = φ'.hom.app (𝟙_ A ⊗ x) :=
    (h.2 (𝟙_ A) x).trans ((congrArg (fun g => (g ⊙ᵣₘ θ.inv.app x) ≫ _) h₁).trans
      (h'.2 (𝟙_ A) x).symm)
  rw [he, ← hn'] at hn
  exact (cancel_epi _).1 hn

open CategoryTheory.EnrichedSanity BraidLine

/-- In the braided line with the twist `v ↦ v²` the regular module is balanced by the
automorphisms labelled `-v²`, and not by the identity. -/
theorem braidLine_isBalancedBy :
    (regular BraidLine).IsBalancedBy squareTwist squareTwist.symm ∧
      ¬ (regular BraidLine).IsBalancedBy squareTwist
        (Iso.refl _) := by
  refine ⟨regular_isBalancedBy _ fun a b => BraidLine.hom_ext ?_, fun h => ?_⟩
  · rw [lab_comp_of_eq _ _ rfl]
    erw [lab_comp_of_eq _ _ (add_comm b.val a.val)]
    change (a.val + b.val) * (a.val + b.val) = a.val * b.val +
      (b.val * a.val + if a.val + b.val = a.val + b.val then a.val * a.val + b.val * b.val else 0)
    rw [if_pos rfl]
    ring
  · have h' := congrArg lab (h.2 ⟨1⟩ ⟨1⟩)
    revert h'
    decide

/-- The genuine twist `v ↦ v²` of the braided line is itself no balancing of the regular module
over it: (3.6) alone fails, at `m = x = 1`. -/
theorem braidLine_not_isBalancedBy_self :
    TensorCat.IsTwist squareTwist ∧
      ¬ (regular BraidLine).IsBalancedBy squareTwist squareTwist := by
  refine ⟨braidLine_isBalancedBy.1.1, fun h => ?_⟩
  have h' := congrArg lab (h.2 ⟨1⟩ ⟨1⟩)
  revert h'
  decide

/-- The twist `v ↦ v²` of the braided line is a twist. -/
theorem isTwist_squareTwist : TensorCat.IsTwist squareTwist :=
  braidLine_isBalancedBy.1.1

/-- Over the twist of the braided line the balancing automorphisms of the regular module are
those labelled `c - v²`: by (3.6) the loop and the inverse of the twist fix the label at each
object from the label at `0`. -/
theorem braidLine_isBalancedBy_iff (φ : 𝟭 BraidLine ≅ 𝟭 BraidLine) :
    (regular BraidLine).IsBalancedBy squareTwist φ ↔ ∀ a : ℤ,
      lab (φ.hom.app (⟨a⟩ : BraidLine)) = lab (φ.hom.app (⟨0⟩ : BraidLine)) - a * a := by
  refine ⟨fun h a => ?_, fun h => ⟨isTwist_squareTwist, fun ⟨m⟩ ⟨x⟩ => BraidLine.hom_ext ?_⟩⟩
  · have h' := congrArg lab (h.2 ⟨0⟩ ⟨a⟩)
    change lab (φ.hom.app (⟨0 + a⟩ : BraidLine)) =
      if 0 + a = 0 + a then (if 0 + a = 0 + a then lab (φ.hom.app (⟨0⟩ : BraidLine)) + -(a * a)
        else 0) + (if 0 + a = 0 + a then -(a * 0) + -(0 * a) else 0) else 0 at h'
    simp only [if_true] at h'
    have e : lab (φ.hom.app (⟨0 + a⟩ : BraidLine)) = lab (φ.hom.app (⟨a⟩ : BraidLine)) :=
      congrArg (fun z : BraidLine => lab (φ.hom.app z)) (BraidLine.ext (zero_add a))
    rw [← e, h']
    ring
  · change lab (φ.hom.app (⟨m + x⟩ : BraidLine)) =
      if m + x = m + x then (if m + x = m + x then lab (φ.hom.app (⟨m⟩ : BraidLine)) + -(x * x)
        else 0) + (if m + x = m + x then -(x * m) + -(m * x) else 0) else 0
    simp only [if_true]
    rw [h (m + x), h m]
    ring

/-- The one-point module is balanced over the twist of the braided line, so only the law of the
twist can refute a balancing of it. -/
theorem isBalancedBy_point :
    letI := PointModule.action BraidLine
    (PointModule.braided BraidLine).IsBalancedBy squareTwist (Iso.refl _) :=
  ⟨isTwist_squareTwist, fun _ _ => Subsingleton.elim _ _⟩

/-- Over the identity of the braided line, which is no balancing, the one-point module has no
balancing, although the coherence holds there for every automorphism. -/
theorem not_isBalancedBy_point :
    letI := PointModule.action BraidLine
    ¬ (PointModule.braided BraidLine).IsBalancedBy (Iso.refl _) (Iso.refl _) := by
  intro h
  have h' := congrArg lab (h.1 ⟨1⟩ ⟨1⟩)
  revert h'
  decide

/-- With the twist itself in the place of its inverse no automorphism of the regular module of
the braided line, whose double braiding is not the identity, solves (3.6). -/
theorem braidLine_not_exists_printed_balancing :
    ¬ ∃ φ : 𝟭 BraidLine ≅ 𝟭 BraidLine, ∀ m x : BraidLine, φ.hom.app (m ⊙ᵣ x) =
      (φ.hom.app m ⊙ᵣₘ squareTwist.hom.app x) ≫ ((regular BraidLine).aut m x).hom := by
  rintro ⟨φ, h⟩
  have key : ∀ a b : ℤ, lab (φ.hom.app (⟨a + b⟩ : BraidLine)) =
      lab (φ.hom.app (⟨a⟩ : BraidLine)) + b * b - 2 * (a * b) := fun a b => by
    have h' := congrArg lab (h ⟨a⟩ ⟨b⟩)
    change lab (φ.hom.app (⟨a + b⟩ : BraidLine)) =
      if a + b = a + b then
        (if a + b = a + b then lab (φ.hom.app (⟨a⟩ : BraidLine)) + b * b else 0) +
          (if a + b = a + b then -(b * a) + -(a * b) else 0) else 0 at h'
    simp only [if_true] at h'
    rw [h']
    ring
  have h₁ : lab (φ.hom.app (⟨1⟩ : BraidLine)) = lab (φ.hom.app (⟨0⟩ : BraidLine)) + 1 := by
    have h := key 0 1
    ring_nf at h ⊢
    exact h
  have h₂ : lab (φ.hom.app (⟨2⟩ : BraidLine)) = lab (φ.hom.app (⟨1⟩ : BraidLine)) - 1 := by
    have h := key 1 1
    ring_nf at h ⊢
    exact h
  have h₃ : lab (φ.hom.app (⟨2⟩ : BraidLine)) = lab (φ.hom.app (⟨0⟩ : BraidLine)) + 4 := by
    have h := key 0 2
    ring_nf at h ⊢
    exact h
  linarith

end Balancing

end

/-- For algebras over a commutative ring the braided opposite is Mathlib's opposite algebra, with
the same elements. -/
theorem exists_algEquiv_braidedOpposite {R : Type u} [CommRing R] (C : Mon (ModuleCat.{u} R)) :
    ∃ e : ModuleCat.monModuleEquivalenceAlgebra.functor.obj (Mon.braidedOpposite C) ≃ₐ[R]
        (ModuleCat.monModuleEquivalenceAlgebra.functor.obj C)ᵐᵒᵖ,
      ∀ x : C.X, e x = MulOpposite.op x :=
  FurtherNotions.exists_algEquiv_braidedOpposite C

end MomentMapSanity
