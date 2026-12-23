/-
The theories of ribbon equivalent categories on surfaces without marked points.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.Closed
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.TensorCat.RibbonEquivalence

/-!
# The theories of ribbon equivalent categories on unmarked surfaces

Let two modular categories be ribbon equivalent.  Their Reshetikhin–Turaev theories with one
square root of the dimension are isomorphic on surfaces without marked points, naturally for
bordisms without ribbons.

## Main results

* `DefectTQFT.RT.exists_plainIso_of_preservesTwist`: the isomorphism along an equivalence.
* `DefectTQFT.RT.exists_plainIso`: the isomorphism for ribbon equivalent categories.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set BordismB
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.RT.Recolour

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  {k : Type w} [Field k]

omit [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B] in
/-- Unmarked surfaces have the unmarked surface of the disjoint union as their union. -/
theorem ofExtended_sum (S T : BordismB.ExtendedSurface) :
    (DecoratedSurface.ofExtended S : DecoratedSurface B).sum (DecoratedSurface.ofExtended T) =
      DecoratedSurface.ofExtended (S.sum T) := by
  simp only [DecoratedSurface.sum, DecoratedSurface.ofExtended]
  congr 1
  exact eq_empty_of_forall_notMem fun _ hp => by
    rcases hp with ⟨p, hp, -⟩ | ⟨p, hp, -⟩ <;> exact notMem_empty p hp

/-- Naturality of isomorphisms read through equalities of the spaces. -/
theorem conj_natural {A A' B B' a a' b b' : ModuleCat.{w} k} (pA : A = a) (pB : B = b)
    (qA : A' = a') (qB : B' = b') {m : A ⟶ B} {f : a ⟶ b} {m' : A' ⟶ B'} {g : a' ⟶ b'}
    (hm : m = eqToHom pA ≫ f ≫ eqToHom pB.symm) (hm' : m' = eqToHom qA ≫ g ≫ eqToHom qB.symm)
    {φ : a ≅ a'} {ψ : b ≅ b'} (key : f ≫ ψ.hom = φ.hom ≫ g) :
    m ≫ (eqToIso pB ≪≫ ψ ≪≫ eqToIso qB.symm).hom =
      (eqToIso pA ≪≫ φ ≪≫ eqToIso qA.symm).hom ≫ m' := by
  subst pA pB qA qB hm hm'
  simpa using key

/-- Compatibility with a unit read through equalities of the spaces. -/
theorem conj_unit {I A A' a a' : ModuleCat.{w} k} (p : A = a) (q : A' = a') (u : I ≅ A)
    (u' : I ≅ A') {ψ : a ≅ a'}
    (key : (u ≪≫ eqToIso p).hom ≫ ψ.hom = (u' ≪≫ eqToIso q).hom) :
    u.hom ≫ (eqToIso p ≪≫ ψ ≪≫ eqToIso q.symm).hom = u'.hom := by
  subst p q
  simpa using key

end DefectTQFT.RT.Recolour

namespace DefectTQFT.RT

open Recolour

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]
  {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C'] [RigidCategory C'] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 C' ≅ 𝟭 C'} {D : k}

/-- **The theories of two categories identified by an equivalence agree on unmarked surfaces.**
The isomorphisms are natural for bordisms without ribbons, whatever graphs without figure
represent them, and respect disjoint unions and the empty surface. -/
theorem exists_plainIso_of_preservesTwist {F : C ⥤ C'} [F.Braided] [F.Additive] [F.Linear k]
    [F.IsEquivalence] (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (h : TensorCat.PreservesTwist F θ θ') (Z : RTTheory k θ D) (Z' : RTTheory k θ' D) :
    ∃ Φ : ∀ S : BordismB.ExtendedSurface,
        Z.obj (DecoratedSurface.ofExtended S) ≅ Z'.obj (DecoratedSurface.ofExtended S),
      (∀ (S T : BordismB.ExtendedSurface) (W : BordismB S.surface T.surface) (n : ℤ)
        (G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
          (S' := DecoratedSurface.ofExtended T) W)
        (G' : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C'))
          (S' := DecoratedSurface.ofExtended T) W), G.figure = (∅, ∅) → G'.figure = (∅, ∅) →
          Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T)
              ⟨W, G, n⟩ ≫ (Φ T).hom =
            (Φ S).hom ≫ Z'.map (S := DecoratedSurface.ofExtended S)
              (T := DecoratedSurface.ofExtended T) ⟨W, G', n⟩) ∧
      (∀ (S T : BordismB.ExtendedSurface)
        (e : (DecoratedSurface.ofExtended S : DecoratedSurface C).sum
          (DecoratedSurface.ofExtended T) = DecoratedSurface.ofExtended (S.sum T))
        (e' : (DecoratedSurface.ofExtended S : DecoratedSurface C').sum
          (DecoratedSurface.ofExtended T) = DecoratedSurface.ofExtended (S.sum T)),
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e) ≫ (Φ (S.sum T)).hom =
          ((Φ S).hom ⊗ₘ (Φ T).hom) ≫ (Z'.μ _ _).hom ≫ eqToHom (congrArg Z'.obj e')) ∧
      Z.unit.hom ≫ (Φ BordismB.ExtendedSurface.empty).hom = Z'.unit.hom := by
  let R₁ := (IsoGraph.isRecolouring_fst (F := F) θ).toIsStrictOnObjects
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  have hσ₁ : Function.Surjective (IsoGraph.fst (F := F)).obj := fun c => ⟨IsoGraph.of F c, rfl⟩
  have hσ₂ : Function.Surjective (IsoGraph.snd (F := F)).obj := fun c =>
    ⟨⟨F.objPreimage c, c, F.objObjPreimageIso c⟩, rfl⟩
  have : (IsoGraph.snd (F := F)).Full :=
    ⟨fun {X Y} f => ⟨F.preimage (X.iso.hom ≫ f ≫ Y.iso.inv), by
      show X.iso.inv ≫ F.map (F.preimage _) ≫ Y.iso.hom = f
      rw [F.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact (Category.assoc _ _ _).trans
        ((congrArg (f ≫ ·) Y.iso.inv_hom_id).trans (Category.comp_id f))⟩⟩
  have hZ₁ := Z.isGraphTQFT.1
  have hZ₂ := Z'.isGraphTQFT.1
  have hU₁ := Z.isGraphTQFT.2.1
  have hU₂ := Z'.isGraphTQFT.2.1
  have hsum : ∀ S T : DecoratedSurface (IsoGraph F),
      S.marks = ∅ → T.marks = ∅ → (S.sum T).marks = ∅ := fun S T hS hT =>
    eq_empty_of_forall_notMem fun _ hp => by
      rcases hp with ⟨p, hp, -⟩ | ⟨p, hp, -⟩
      · exact notMem_empty p (hS ▸ hp)
      · exact notMem_empty p (hT ▸ hp)
  obtain ⟨Ψ, hnat, hμ, hε⟩ := exists_monoidalIso_on (Recolour.isGraphFunctor R₁ hZ₁)
    (Recolour.isGraphFunctor R₂ hZ₂) (closedValue_fst_snd hθ hD h Z Z')
    (P := fun S => S.marks = ∅)
    hsum rfl
    (fun S hS => span_pullMap_eq_top R₁ hZ₁ hU₁ (Function.surjInv_eq hσ₁)
      fun p hp => absurd (hS ▸ hp) (notMem_empty p))
    (fun S hS => span_pullMap_eq_top R₂ hZ₂ hU₂ (Function.surjInv_eq hσ₂)
      fun p hp => absurd (hS ▸ hp) (notMem_empty p))
    (fun S hS => eq_zero_of_forall_pullMap R₁ hZ₁ hU₁ (Function.surjInv_eq hσ₁)
      fun p hp => absurd (hS ▸ hp) (notMem_empty p))
    (fun S hS => eq_zero_of_forall_pullMap R₂ hZ₂ hU₂ (Function.surjInv_eq hσ₂)
      fun p hp => absurd (hS ▸ hp) (notMem_empty p))
  let T₀ : BordismB.ExtendedSurface → DecoratedSurface (IsoGraph F) := DecoratedSurface.ofExtended
  have a₁ : ∀ S, (∅ : Set (MarkedPoint C S.surface)) =
      mark (IsoGraph.fst (F := F)) '' (T₀ S).marks := fun S => (image_empty _).symm
  have a₂ : ∀ S, (∅ : Set (MarkedPoint C' S.surface)) =
      mark (IsoGraph.snd (F := F)) '' (T₀ S).marks := fun S => (image_empty _).symm
  refine ⟨fun S => eqToIso (obj_surfaceWith (T₀ S) (a₁ S)) ≪≫ Ψ (T₀ S) rfl ≪≫
    eqToIso (obj_surfaceWith (T₀ S) (a₂ S)).symm, fun S T W n G G' hG hG' => ?_,
    fun S T e e' => ?_, ?_⟩
  · let N : DecoratedCobordism (T₀ S) (T₀ T) := DecoratedCobordism.plain rfl rfl W n
    have hN : N.graph.figure = (∅, ∅) :=
      CobordismGraph.figure_withoutRibbons (S := T₀ S) (S' := T₀ T) rfl rfl W
    have f₁ : (graph R₁ N.graph (hA := a₁ S) (hB := a₁ T)).figure = (∅, ∅) := by
      refine (figure_graph R₁ N.graph).trans ((congrArg _ hN).trans ?_)
      exact Prod.ext (image_empty _) (image_empty _)
    have f₂ : (graph R₂ N.graph (hA := a₂ S) (hB := a₂ T)).figure = (∅, ∅) := by
      refine (figure_graph R₂ N.graph).trans ((congrArg _ hN).trans ?_)
      exact Prod.ext (image_empty _) (image_empty _)
    have d₁ : (cobordism R₁ N (a₁ S) (a₁ T)).IsDiffeomorphic ⟨W, G, n⟩ :=
      ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W,
        ((BordismFigure.map_id_eq _).trans f₁).trans hG.symm, rfl⟩
    have d₂ : (cobordism R₂ N (a₂ S) (a₂ T)).IsDiffeomorphic ⟨W, G', n⟩ :=
      ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W,
        ((BordismFigure.map_id_eq _).trans f₂).trans hG'.symm, rfl⟩
    have m₁ := (hZ₁.map_congr _ _ d₁).symm.trans (map_cobordism R₁ Z.map N (a₁ S) (a₁ T))
    have m₂ := (hZ₂.map_congr _ _ d₂).symm.trans (map_cobordism R₂ Z'.map N (a₂ S) (a₂ T))
    exact conj_natural (obj_surfaceWith (T₀ S) (a₁ S)) (obj_surfaceWith (T₀ T) (a₁ T))
      (obj_surfaceWith (T₀ S) (a₂ S)) (obj_surfaceWith (T₀ T) (a₂ T)) m₁ m₂
      (hnat (S := T₀ S) (T := T₀ T) rfl rfl N)
  · have main : ∀ {A A' U : DecoratedSurface C} {B B' V : DecoratedSurface C'}
        {R : DecoratedSurface (IsoGraph F)} (hR : R.marks = ∅), R = (T₀ S).sum (T₀ T) →
        ∀ (pA : A = surface IsoGraph.fst (T₀ S)) (pA' : A' = surface IsoGraph.fst (T₀ T))
          (pU : U = surface IsoGraph.fst R) (pB : B = surface IsoGraph.snd (T₀ S))
          (pB' : B' = surface IsoGraph.snd (T₀ T)) (pV : V = surface IsoGraph.snd R)
          (q : A.sum A' = U) (q' : B.sum B' = V),
        (Z.μ A A').hom ≫ eqToHom (congrArg Z.obj q) ≫
            (eqToHom (congrArg Z.obj pU) ≫ (Ψ R hR).hom ≫ eqToHom (congrArg Z'.obj pV).symm) =
          ((eqToHom (congrArg Z.obj pA) ≫ (Ψ (T₀ S) rfl).hom ≫
                eqToHom (congrArg Z'.obj pB).symm) ⊗ₘ
              (eqToHom (congrArg Z.obj pA') ≫ (Ψ (T₀ T) rfl).hom ≫
                eqToHom (congrArg Z'.obj pB').symm)) ≫
            (Z'.μ B B').hom ≫ eqToHom (congrArg Z'.obj q') := by
      intro A A' U B B' V R hR hR' pA pA' pU pB pB' pV q q'
      subst hR'
      subst pA
      subst pA'
      subst pU
      subst pB
      subst pB'
      subst pV
      have key := hμ (T₀ S) (T₀ T) rfl rfl
      simp only [pullμ, Iso.trans_hom, eqToIso.hom, Category.assoc] at key
      simpa using key
    simp only [Iso.trans_hom]
    exact main rfl (ofExtended_sum S T).symm (surfaceWith_eq _ _ (a₁ S))
      (surfaceWith_eq _ _ (a₁ T)) (surfaceWith_eq _ _ (a₁ (S.sum T)))
      (surfaceWith_eq _ _ (a₂ S)) (surfaceWith_eq _ _ (a₂ T))
      (surfaceWith_eq _ _ (a₂ (S.sum T))) e e'
  · exact conj_unit (obj_surfaceWith (T₀ _) (a₁ _)) (obj_surfaceWith (T₀ _) (a₂ _)) Z.unit
      Z'.unit hε

/-- **The theories of ribbon equivalent categories agree on unmarked surfaces**, naturally and
monoidally for bordisms without ribbons. -/
theorem exists_plainIso (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (h : TensorCat.IsRibbonEquivalent k θ θ') (Z : RTTheory k θ D) (Z' : RTTheory k θ' D) :
    ∃ Φ : ∀ S : BordismB.ExtendedSurface,
        Z.obj (DecoratedSurface.ofExtended S) ≅ Z'.obj (DecoratedSurface.ofExtended S),
      (∀ (S T : BordismB.ExtendedSurface) (W : BordismB S.surface T.surface) (n : ℤ)
        (G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
          (S' := DecoratedSurface.ofExtended T) W)
        (G' : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C'))
          (S' := DecoratedSurface.ofExtended T) W), G.figure = (∅, ∅) → G'.figure = (∅, ∅) →
          Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T)
              ⟨W, G, n⟩ ≫ (Φ T).hom =
            (Φ S).hom ≫ Z'.map (S := DecoratedSurface.ofExtended S)
              (T := DecoratedSurface.ofExtended T) ⟨W, G', n⟩) ∧
      (∀ (S T : BordismB.ExtendedSurface)
        (e : (DecoratedSurface.ofExtended S : DecoratedSurface C).sum
          (DecoratedSurface.ofExtended T) = DecoratedSurface.ofExtended (S.sum T))
        (e' : (DecoratedSurface.ofExtended S : DecoratedSurface C').sum
          (DecoratedSurface.ofExtended T) = DecoratedSurface.ofExtended (S.sum T)),
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e) ≫ (Φ (S.sum T)).hom =
          ((Φ S).hom ⊗ₘ (Φ T).hom) ≫ (Z'.μ _ _).hom ≫ eqToHom (congrArg Z'.obj e')) ∧
      Z.unit.hom ≫ (Φ BordismB.ExtendedSurface.empty).hom = Z'.unit.hom := by
  obtain ⟨-, -, F, _, ⟨_, _, -⟩, _, hF⟩ := h
  exact exists_plainIso_of_preservesTwist hθ hD hF Z Z'

end DefectTQFT.RT

end
