import Canon.BraidedDualizability.CentralAdjunction.Proofs.ActionTransport
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CentralIso
import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition

/-!
# Composites of central algebras along isomorphisms of central structures

A composite of central algebras stays one, with the same projection, when the central structure
of a factor or of the composite is replaced by an isomorphic one.

## Main definitions

* `BraidedDualizability.CentralStructureIso.compositionFst`: a change in the first factor.
* `BraidedDualizability.CentralStructureIso.compositionSnd`: a change in the second factor.
* `BraidedDualizability.CentralStructureIso.compositionTarget`: a change in the composite.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B]
  (P : C × D ⥤ T) [P.Monoidal]

/-- The crossing of a pair of central objects past a pair is natural in the central objects. -/
theorem pairCrossing_naturality_central {Z Z' : Canon.DrinfeldCenter C}
    {W W' : Canon.DrinfeldCenter D} (f : Z ⟶ Z') (g : W ⟶ W') (p : C × D) :
    Canon.pairCrossing P Z W p ≫ P.obj p ◁ P.map (f.f ×ₘ g.f) =
      P.map (f.f ×ₘ g.f) ▷ P.obj p ≫ Canon.pairCrossing P Z' W' p := by
  have h : Prod.mkHom (Z.2.β p.1).hom (W.2.β p.2).hom ≫ p ◁ (f.f ×ₘ g.f) =
      (f.f ×ₘ g.f) ▷ p ≫ Prod.mkHom (Z'.2.β p.1).hom (W'.2.β p.2).hom :=
    Prod.ext (f.comm p.1).symm (g.comm p.2).symm
  simp only [Canon.pairCrossing, Category.assoc]
  rw [δ_natural_right, ← P.map_comp_assoc, h, P.map_comp_assoc, μ_natural_left_assoc]

/-- Crossings past one object compose. -/
theorem crossing_comp {W X Y Z : T} {κ₁ : W ⊗ X ⟶ X ⊗ W} {κ₂ : Y ⊗ X ⟶ X ⊗ Y}
    {κ₃ : Z ⊗ X ⟶ X ⊗ Z} {f : W ⟶ Y} {g : Y ⟶ Z} (hf : κ₁ ≫ X ◁ f = f ▷ X ≫ κ₂)
    (hg : κ₂ ≫ X ◁ g = g ▷ X ≫ κ₃) : κ₁ ≫ X ◁ (f ≫ g) = (f ≫ g) ▷ X ≫ κ₃ := by
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% hf, hg, comp_whiskerRight, Category.assoc]

variable {P} {F F' : B ⥤ C} {G G' : B ⥤ D}

omit [MonoidalCategory B] in
/-- Moving an object across by an isomorphism composed with changes of the two functors. -/
theorem middleCore_move {L : C ⥤ T} [L.Monoidal] {R : D ⥤ T} [R.Monoidal] (θ : F ⋙ L ≅ G ⋙ R)
    (ρ : F' ≅ F) (σ : G ≅ G') (c : C) (b : B) (d : D) :
    (Canon.middleCore (Functor.isoWhiskerRight ρ L ≪≫ θ ≪≫ Functor.isoWhiskerRight σ R)
        c b d).hom =
      (L.map (c ◁ ρ.hom.app b) ⊗ₘ R.map (𝟙 d)) ≫ (Canon.middleCore θ c b d).hom ≫
        (L.map (𝟙 c) ⊗ₘ R.map (σ.hom.app b ▷ d)) := by
  simp only [Canon.middleCore, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Iso.app_hom, Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom,
    Category.assoc, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    CategoryTheory.Functor.map_id, tensorHom_id, id_tensorHom]
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    Functor.comp_obj]
  rw [← MonoidalCategory.whiskerLeft_comp _ (R.map _ ▷ _), μ_natural_left,
    MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc (L.map _), ← δ_natural_right,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc]

omit [MonoidalCategory B] in
/-- The balancing by a middle isomorphism moved along isomorphisms of the functors into the two
factors is the balancing by the original one between the two moved actions. -/
theorem middleBalance_move (θ : F ⋙ Canon.inclLeft C D ⋙ P ≅ G ⋙ Canon.inclRight C D ⋙ P)
    (ρ : F' ≅ F) (σ : G ≅ G') (c : C) (b : B) (d : D) :
    (Canon.middleBalance (Functor.isoWhiskerRight ρ _ ≪≫ θ ≪≫ Functor.isoWhiskerRight σ _)
        c b d).hom =
      P.map (c ◁ ρ.hom.app b ×ₘ 𝟙 d) ≫ (Canon.middleBalance θ c b d).hom ≫
        P.map (𝟙 c ×ₘ σ.hom.app b ▷ d) := by
  have h := middleCore_move θ ρ σ c b d
  simp only [Functor.comp_map] at h
  simp only [Canon.middleBalance, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Canon.splitPair_hom_naturality_assoc, ← Canon.splitPair_inv_naturality]
  erw [h]
  simp only [Category.assoc]

end

section Universal

universe w v

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {T : Type u₃} [Category.{v} T] [MonoidalCategory T] [Preadditive T] [Linear k T]
  {B : Type u₄} [Category.{v} B] [MonoidalCategory B]
  {P : C × D ⥤ T} [P.Monoidal] {F F' : B ⥤ C} [F.Monoidal] [F'.Monoidal]
  {G G' : B ⥤ D} [G.Monoidal] [G'.Monoidal]

/-- A balanced Deligne–Kelly product given by a middle isomorphism stays one when the two
functors into the factors are replaced by monoidally isomorphic ones. -/
theorem isBalancedDeligneKellyProduct_middle_move
    (θ : F ⋙ Canon.inclLeft C D ⋙ P ≅ G ⋙ Canon.inclRight C D ⋙ P) [NatTrans.IsMonoidal θ.hom]
    (ρ : F' ≅ F) [NatTrans.IsMonoidal ρ.hom] (σ : G ≅ G') [NatTrans.IsMonoidal σ.hom]
    (θ₁ : F' ⋙ Canon.inclLeft C D ⋙ P ≅ G' ⋙ Canon.inclRight C D ⋙ P)
    [NatTrans.IsMonoidal θ₁.hom]
    (hθ₁ : θ₁ = Functor.isoWhiskerRight ρ _ ≪≫ θ ≪≫ Functor.isoWhiskerRight σ _)
    (h₁ : ∀ c, Canon.IsRightExactLinear k ((Functor.curry.obj P).obj c))
    (h₂ : ∀ d, Canon.IsRightExactLinear k ((Functor.curry.obj P).flip.obj d))
    (h : letI := Canon.restrictRightAction F C; letI := Canon.restrictLeftAction G D;
      (Canon.middleBalancedFunctor θ h₁ h₂).IsBalancedDeligneKellyProduct) :
    letI := Canon.restrictRightAction F' C
    letI := Canon.restrictLeftAction G' D
    (Canon.middleBalancedFunctor θ₁ h₁ h₂).IsBalancedDeligneKellyProduct := by
  have hm : NatTrans.IsMonoidal ρ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal ρ.inv)
  have key := @isBalancedDeligneKellyProduct_changeAction k _ B _ _ C _ _ D _ _ F _ G _ C _ _ _
    (MonoidalCategory.selRightfAction C) D _ _ _ (MonoidalCategory.selfLeftAction D) T _ _ _
    F' _ G' _ ρ.symm hm σ inferInstance (Canon.middleBalancedFunctor θ h₁ h₂) h
  have e : Canon.middleBalancedFunctor θ₁ h₁ h₂ =
      @changeAction k _ B _ _ C _ _ D _ _ F _ G _ C _ _ _
        (MonoidalCategory.selRightfAction C) D _ _ _ (MonoidalCategory.selfLeftAction D) T _ _ _
        F' _ G' _ ρ.symm hm σ inferInstance (Canon.middleBalancedFunctor θ h₁ h₂) := by
    subst hθ₁
    simp only [Canon.middleBalancedFunctor, changeAction]
    congr 1
    funext c b d
    exact Iso.ext (middleBalance_move θ ρ σ c b d)
  rw [e]
  exact key

end Universal

namespace CentralStructureIso

universe u

variable {k : Type u} [Field k] {A B E : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {T : Canon.TensorCat.{u, u, u + 1} k}

section Fst

variable {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}
  {D : Canon.CentralAlgebra B E} {G : Canon.CentralAlgebra A E}

/-- The isomorphism of the underlying functors on the second category, in reverse. -/
noncomputable def rightForgetInv (e : CentralStructureIso s t) :
    (Canon.CentralAlgebra.mk T t).rightFunctor ≅ (Canon.CentralAlgebra.mk T s).rightFunctor :=
  Functor.isoWhiskerRight e.rightIso.symm _

/-- The isomorphism of the underlying functors on the first category. -/
noncomputable def leftForget (e : CentralStructureIso s t) :
    (Canon.CentralAlgebra.mk T s).leftFunctor ≅ (Canon.CentralAlgebra.mk T t).leftFunctor :=
  Functor.isoWhiskerRight e.leftIso _

instance (e : CentralStructureIso s t) : NatTrans.IsMonoidal e.rightForgetInv.hom := by
  dsimp [rightForgetInv]; infer_instance

instance (e : CentralStructureIso s t) : NatTrans.IsMonoidal e.leftForget.hom := by
  dsimp [leftForget]; infer_instance

/-- The projection of a composite whose first factor is given by a central structure is
monoidal. -/
noncomputable instance (γ : Canon.CentralAlgebraComposition (Canon.CentralAlgebra.mk T s) D G) :
    γ.proj.Monoidal :=
  γ.monoidal

/-- A composite with first factor `⟨T, s⟩` as one with first factor `⟨T, t⟩`, along an
isomorphism of central structures from `s` to `t`; the projection is unchanged. -/
noncomputable def compositionFst (e : CentralStructureIso s t)
    (γ : Canon.CentralAlgebraComposition (Canon.CentralAlgebra.mk T s) D G) :
    Canon.CentralAlgebraComposition (Canon.CentralAlgebra.mk T t) D G where
  proj := γ.proj
  monoidal := γ.monoidal
  cocontinuousBilinear := γ.cocontinuousBilinear
  middle := Functor.isoWhiskerRight e.rightForgetInv _ ≪≫ γ.middle
  middle_isMonoidal := by
    have := γ.middle_isMonoidal
    dsimp; infer_instance
  middle_crossing b p :=
    crossing_comp (pairCrossing_naturality_central γ.proj (e.rightIso.inv.app b) (𝟙 _) p)
      (γ.middle_crossing b p)
  leftIso := γ.leftIso ≪≫ Functor.isoWhiskerRight e.leftForget _
  leftIso_isMonoidal := by
    have := γ.leftIso_isMonoidal
    dsimp; infer_instance
  leftIso_crossing a p :=
    crossing_comp (γ.leftIso_crossing a p)
      (pairCrossing_naturality_central γ.proj (e.leftIso.hom.app a) (𝟙 _) p)
  rightIso := γ.rightIso
  rightIso_isMonoidal := γ.rightIso_isMonoidal
  rightIso_crossing := γ.rightIso_crossing
  universal := by
    have := γ.middle_isMonoidal
    have : NatTrans.IsMonoidal (Iso.refl D.leftFunctor).hom := by dsimp; infer_instance
    have : NatTrans.IsMonoidal (Functor.isoWhiskerRight e.rightForgetInv
        (Canon.inclLeft T.carrier D.carrier ⋙ γ.proj) ≪≫ γ.middle).hom := by
      dsimp; infer_instance
    exact isBalancedDeligneKellyProduct_middle_move γ.middle e.rightForgetInv (Iso.refl _) _
      (by ext; simp) _ _ γ.universal

end Fst

section Snd

variable {C : Canon.CentralAlgebra A B}
  {s t : Canon.CentralStructure k B.carrier E.carrier T.carrier} {G : Canon.CentralAlgebra A E}

/-- The isomorphism of the underlying functors on the second category. -/
noncomputable def rightForget (e : CentralStructureIso s t) :
    (Canon.CentralAlgebra.mk T s).rightFunctor ≅ (Canon.CentralAlgebra.mk T t).rightFunctor :=
  Functor.isoWhiskerRight e.rightIso _

instance (e : CentralStructureIso s t) : NatTrans.IsMonoidal e.rightForget.hom := by
  dsimp [rightForget]; infer_instance

/-- The projection of a composite whose second factor is given by a central structure is
monoidal. -/
noncomputable instance (γ : Canon.CentralAlgebraComposition C (Canon.CentralAlgebra.mk T s) G) :
    γ.proj.Monoidal :=
  γ.monoidal

/-- A composite with second factor `⟨T, s⟩` as one with second factor `⟨T, t⟩`, along an
isomorphism of central structures from `s` to `t`; the projection is unchanged. -/
noncomputable def compositionSnd (e : CentralStructureIso s t)
    (γ : Canon.CentralAlgebraComposition C (Canon.CentralAlgebra.mk T s) G) :
    Canon.CentralAlgebraComposition C (Canon.CentralAlgebra.mk T t) G where
  proj := γ.proj
  monoidal := γ.monoidal
  cocontinuousBilinear := γ.cocontinuousBilinear
  middle := γ.middle ≪≫ Functor.isoWhiskerRight e.leftForget _
  middle_isMonoidal := by
    have := γ.middle_isMonoidal
    dsimp; infer_instance
  middle_crossing b p :=
    crossing_comp (γ.middle_crossing b p)
      (pairCrossing_naturality_central γ.proj (𝟙 _) (e.leftIso.hom.app b) p)
  leftIso := γ.leftIso
  leftIso_isMonoidal := γ.leftIso_isMonoidal
  leftIso_crossing := γ.leftIso_crossing
  rightIso := γ.rightIso ≪≫ Functor.isoWhiskerRight e.rightForget _
  rightIso_isMonoidal := by
    have := γ.rightIso_isMonoidal
    dsimp; infer_instance
  rightIso_crossing x p :=
    crossing_comp (γ.rightIso_crossing x p)
      (pairCrossing_naturality_central γ.proj (𝟙 _) (e.rightIso.hom.app x) p)
  universal := by
    have := γ.middle_isMonoidal
    have : NatTrans.IsMonoidal (Iso.refl C.rightFunctor).hom := by dsimp; infer_instance
    have : NatTrans.IsMonoidal (γ.middle ≪≫ Functor.isoWhiskerRight e.leftForget
        (Canon.inclRight C.carrier T.carrier ⋙ γ.proj)).hom := by
      dsimp; infer_instance
    exact isBalancedDeligneKellyProduct_middle_move γ.middle (Iso.refl _) e.leftForget _
      (by ext; simp) _ _ γ.universal

end Snd

section Target

variable {C : Canon.CentralAlgebra A B} {D : Canon.CentralAlgebra B E}
  {s t : Canon.CentralStructure k A.carrier E.carrier T.carrier}

/-- A composite `⟨T, s⟩` as a composite `⟨T, t⟩` of the same factors, along an isomorphism of
central structures from `s` to `t`; the projection and the middle isomorphism are unchanged. -/
noncomputable def compositionTarget (e : CentralStructureIso s t)
    (γ : Canon.CentralAlgebraComposition C D (Canon.CentralAlgebra.mk T s)) :
    Canon.CentralAlgebraComposition C D (Canon.CentralAlgebra.mk T t) where
  proj := γ.proj
  monoidal := γ.monoidal
  cocontinuousBilinear := γ.cocontinuousBilinear
  middle := γ.middle
  middle_isMonoidal := γ.middle_isMonoidal
  middle_crossing := γ.middle_crossing
  leftIso := e.leftForget.symm ≪≫ γ.leftIso
  leftIso_isMonoidal := by
    have := γ.leftIso_isMonoidal
    dsimp; infer_instance
  leftIso_crossing a p :=
    crossing_comp ((e.leftIso.inv.app a).comm (γ.proj.obj p)).symm (γ.leftIso_crossing a p)
  rightIso := e.rightForgetInv ≪≫ γ.rightIso
  rightIso_isMonoidal := by
    have := γ.rightIso_isMonoidal
    dsimp; infer_instance
  rightIso_crossing x p :=
    crossing_comp ((e.rightIso.inv.app x).comm (γ.proj.obj p)).symm (γ.rightIso_crossing x p)
  universal := γ.universal

end Target

end CentralStructureIso

end BraidedDualizability
