/-
The dolphin functor to the centre of the bimodules over a pair.
-/
import Canon.Lemmas.DefectTQFT.Walls.CentreHom
import Canon.Lemmas.DefectTQFT.Walls.DolphinDescent
import Canon.Lemmas.DefectTQFT.Walls.DolphinLax

/-!
# The functor of pairs of local modules to the centre of the bimodules

* `DefectTQFT.Walls.dolPre`: the bimodule `N ⊗ K` of two local modules, as a bimodule over the
  pair; its underlying object is `N ⊗ K`.
* `DefectTQFT.Walls.dolFunctor`: `(N, K) ↦ N ⊗ K` with the dolphin half-braiding, a functor to
  the centre of the bimodules.
* `DefectTQFT.Walls.dolTensorHom`: its comparison with products, induced by
  `DefectTQFT.Walls.dolMul`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj ComonObj
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- The bimodule of two local modules, over the pair. -/
def dolPre (N : LocalMod A) (K : LocalMod B) : BimodulesOverPair hA hB :=
  dolBimod N K

variable (N N' : LocalMod A) (K K' : LocalMod B)

omit [IsIdempotentComplete E] [IsCommMonObj B] in
/-- Its half-braiding is central. -/
theorem isCentralLift_dol : IsCentralLift (P := dolPre hA hB N K) (dolHB N K) :=
  isCentralAction_dol N K

/-- The object of the centre of the bimodules given by two local modules. -/
def dolCentre : DrinfeldCenter (BimodulesOverPair hA hB) :=
  (isCentralLift_dol hA hB N K).centre

variable [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The morphism of bimodules of a morphism of pairs of local modules. -/
def preMap {p q : LocalMod A × LocalMod B} (f : p ⟶ q) :
    dolPre hA hB p.1 p.2 ⟶ dolPre hA hB q.1 q.2 :=
  show dolBimod p.1 p.2 ⟶ dolBimod q.1 q.2 from
  { hom := f.1.1 ⊗ₘ f.2.1
    left_act_hom := by
      change dolL p.1 p.2 ≫ (f.1.1 ⊗ₘ f.2.1) = A ◁ (f.1.1 ⊗ₘ f.2.1) ≫ dolL q.1 q.2
      have h : ((β_ A p.1.X).hom ≫ p.1.act) ≫ f.1.1 = A ◁ f.1.1 ≫ (β_ A q.1.X).hom ≫ q.1.act :=
        LocalMod.hom_lact f.1
      simp only [dolL, Category.assoc]
      rw [← tensorHom_id ((β_ A p.1.X).hom ≫ p.1.act) p.2.X, tensorHom_comp_tensorHom, h,
        Category.id_comp, ← tensorHom_id ((β_ A q.1.X).hom ≫ q.1.act) q.2.X,
        ← id_tensorHom A (f.1.1 ⊗ₘ f.2.1), associator_inv_naturality_assoc,
        tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
    right_act_hom := by
      change dolR p.1 p.2 ≫ (f.1.1 ⊗ₘ f.2.1) = (f.1.1 ⊗ₘ f.2.1) ▷ B ≫ dolR q.1 q.2
      have h : p.2.act ≫ f.2.1 = f.2.1 ▷ B ≫ q.2.act := f.2.2
      simp only [dolR, Category.assoc]
      rw [← id_tensorHom p.1.X p.2.act, tensorHom_comp_tensorHom, h, Category.id_comp,
        ← tensorHom_id (f.1.1 ⊗ₘ f.2.1) B, associator_naturality_assoc,
        ← id_tensorHom q.1.X q.2.act, tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id] }

/-- **The dolphin functor** to the centre of the bimodules. -/
def dolFunctor : LocalMod A × LocalMod B ⥤ DrinfeldCenter (BimodulesOverPair hA hB) where
  obj p := dolCentre hA hB p.1 p.2
  map {p q} f := DrinfeldCenter.homMk (preMap hA hB f) fun Q =>
    (isCentralLift_dol hA hB p.1 p.2).comm_braidHom (isCentralLift_dol hA hB q.1 q.2)
      (preMap hA hB f) ((dolLax A B).map f).comm Q
  map_id p := DrinfeldCenter.hom_ext (hom_ext_underlying
    (congrArg Center.Hom.f ((dolLax A B).map_id p)))
  map_comp f g := DrinfeldCenter.hom_ext (hom_ext_underlying
    (congrArg Center.Hom.f ((dolLax A B).map_comp f g)))

omit [IsIdempotentComplete E] in
/-- The product of dolphins is balanced over the pair. -/
theorem dolMul_balanced :
    IsBalancedOverPair ((BimodulesOverPair.bimod hA hB).obj (dolPre hA hB N K))
      ((BimodulesOverPair.bimod hA hB).obj (dolPre hA hB N' K'))
      ((dolMul N N' K K').f : (under hA hB).obj (dolPre hA hB N K) ⊗
        (under hA hB).obj (dolPre hA hB N' K') ⟶
          (under hA hB).obj (dolPre hA hB (N ⊗ N') (K ⊗ K'))) :=
  balanced_intro _ (dolMul_balanced_left N N' K K') (dolMul_balanced_right N N' K K')

/-- The comparison exists. -/
theorem exists_preMul : ∃ g : dolPre hA hB N K ⊗ dolPre hA hB N' K' ⟶
      dolPre hA hB (N ⊗ N') (K ⊗ K'),
    proj hA hB (dolPre hA hB N K) (dolPre hA hB N' K') ≫ (under hA hB).map g =
      (dolMul N N' K K').f :=
  exists_descend _ (dolMul_balanced hA hB N N' K K') (dolMul_outer_left N N' K K')
    (dolMul_outer_right N N' K K')

/-- The comparison of bimodules. -/
def preMul (p q : LocalMod A × LocalMod B) :
    dolPre hA hB p.1 p.2 ⊗ dolPre hA hB q.1 q.2 ⟶ dolPre hA hB (p ⊗ q).1 (p ⊗ q).2 :=
  (exists_preMul hA hB p.1 q.1 p.2 q.2).choose

/-- The comparison after the projection is the product of dolphins. -/
theorem proj_preMul (p q : LocalMod A × LocalMod B) :
    proj hA hB (dolPre hA hB p.1 p.2) (dolPre hA hB q.1 q.2) ≫
        (under hA hB).map (preMul hA hB p q) =
      (Functor.LaxMonoidal.μ (dolLax A B) p q).f :=
  (exists_preMul hA hB p.1 q.1 p.2 q.2).choose_spec

/-- The comparison after the projection, followed by a further morphism. -/
theorem proj_preMul_assoc (p q : LocalMod A × LocalMod B) {Z : E}
    (g : (under hA hB).obj (dolPre hA hB (p ⊗ q).1 (p ⊗ q).2) ⟶ Z) :
    proj hA hB (dolPre hA hB p.1 p.2) (dolPre hA hB q.1 q.2) ≫
        (under hA hB).map (preMul hA hB p q) ≫ g =
      (Functor.LaxMonoidal.μ (dolLax A B) p q).f ≫ g :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (proj_preMul hA hB p q))

instance isIso_preMul (p q : LocalMod A × LocalMod B) : IsIso (preMul hA hB p q) := by
  obtain ⟨g, hg⟩ := exists_dolMul_desc p.1 q.1 p.2 q.2
    (proj hA hB (dolPre hA hB p.1 p.2) (dolPre hA hB q.1 q.2))
    (proj_balancedA (dolPre hA hB p.1 p.2) (dolPre hA hB q.1 q.2))
    (proj_balancedB (dolPre hA hB p.1 p.2) (dolPre hA hB q.1 q.2))
  have : IsIso ((under hA hB).map (preMul hA hB p q)) := by
    refine ⟨g, ?_, ?_⟩
    · rw [← cancel_epi (proj hA hB (dolPre hA hB p.1 p.2) (dolPre hA hB q.1 q.2))]
      refine (proj_preMul_assoc hA hB p q g).trans (hg.trans (Category.comp_id _).symm)
    · have : Epi (Functor.LaxMonoidal.μ (dolLax A B) p q).f := epi_dolMul p.1 q.1 p.2 q.2
      refine (cancel_epi (Functor.LaxMonoidal.μ (dolLax A B) p q).f).1 ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hg)).trans ?_
      exact (proj_preMul hA hB p q).trans (Category.comp_id _).symm
  exact isIso_of_reflects_iso _ (under hA hB)

/-- The comparison of the dolphin functor with products, in the centre of the bimodules. -/
def dolTensorHom (p q : LocalMod A × LocalMod B) :
    dolCentre hA hB p.1 p.2 ⊗ dolCentre hA hB q.1 q.2 ⟶
      dolCentre hA hB (p ⊗ q).1 (p ⊗ q).2 :=
  DrinfeldCenter.homMk (X := dolCentre hA hB p.1 p.2 ⊗ dolCentre hA hB q.1 q.2)
    (Y := dolCentre hA hB (p ⊗ q).1 (p ⊗ q).2) (preMul hA hB p q) fun Q =>
      (isCentralLift_dol hA hB p.1 p.2).comm_tensor (isCentralLift_dol hA hB q.1 q.2)
        (isCentralLift_dol hA hB _ _) _ (fun U => by
          rw [proj_preMul]
          refine ((Functor.LaxMonoidal.μ (dolLax A B) p q).comm U).trans ?_
          change ((α_ _ _ _).hom ≫ _ ◁ _ ≫ (α_ _ _ _).inv ≫ _ ▷ _ ≫ (α_ _ _ _).hom) ≫ _ = _
          exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
              (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))) Q

instance isIso_dolTensorHom (p q : LocalMod A × LocalMod B) :
    IsIso (dolTensorHom hA hB p q) := by
  have : IsIso ((DrinfeldCenter.forget _).map (dolTensorHom hA hB p q)) :=
    inferInstanceAs (IsIso (preMul hA hB p q))
  exact isIso_of_reflects_iso _ (DrinfeldCenter.forget _)

/-- The unit comparison as a morphism of bimodules. -/
def preUnit :
    𝟙_ (BimodulesOverPair hA hB) ⟶ dolPre hA hB (𝟙_ (LocalMod A)) (𝟙_ (LocalMod B)) :=
  show pairUnit A B ⟶ dolBimod (LocalMod.unit A) (LocalMod.unit B) from
  { hom := 𝟙 (A ⊗ B)
    left_act_hom := by
      change ((α_ A A B).inv ≫ μ[A] ▷ B) ≫ 𝟙 _ =
        A ◁ 𝟙 (A ⊗ B) ≫ (α_ A A B).inv ≫ ((β_ A A).hom ≫ μ[A]) ▷ B
      rw [IsCommMonObj.mul_comm, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id]
    right_act_hom := by
      change ((α_ A B B).hom ≫ A ◁ μ[B]) ≫ 𝟙 _ =
        𝟙 (A ⊗ B) ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B]
      rw [id_whiskerRight, Category.id_comp, Category.comp_id] }

/-- The unit comparison, generated by the two units. -/
theorem ε_preUnit :
    Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map (preUnit hA hB) =
      (Functor.LaxMonoidal.ε (dolLax A B)).f :=
  (Category.comp_id _).trans dolLax_ε_f.symm

/-- The unit comparison as a morphism of the centre of the bimodules. -/
def dolUnitHom : 𝟙_ (DrinfeldCenter (BimodulesOverPair hA hB)) ⟶
    dolCentre hA hB (𝟙_ (LocalMod A)) (𝟙_ (LocalMod B)) :=
  DrinfeldCenter.homMk (X := 𝟙_ (DrinfeldCenter (BimodulesOverPair hA hB)))
    (Y := dolCentre hA hB (𝟙_ (LocalMod A)) (𝟙_ (LocalMod B))) (preUnit hA hB) fun Q =>
      (isCentralLift_dol hA hB _ _).comm_unit _ (fun U => by
        rw [ε_preUnit]
        refine ((Functor.LaxMonoidal.ε (dolLax A B)).comm U).trans ?_
        exact Category.assoc _ _ _) Q

instance isIso_dolUnitHom : IsIso (dolUnitHom hA hB) := by
  have : IsIso ((under hA hB).map (preUnit hA hB)) := inferInstanceAs (IsIso (𝟙 (A ⊗ B)))
  have : IsIso ((DrinfeldCenter.forget _).map (dolUnitHom hA hB)) :=
    isIso_of_reflects_iso (preUnit hA hB) (under hA hB)
  exact isIso_of_reflects_iso _ (DrinfeldCenter.forget _)

end DefectTQFT.Walls
