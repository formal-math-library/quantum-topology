import Canon.Lemmas.CategoryTheory.Monoidal.AdjunctionBraided
import Canon.Lemmas.CategoryTheory.Monoidal.LaxLift
import Mathlib.CategoryTheory.Sites.Monoidal

/-!
# The direct image of sheaves is a lax monoidal functor

Let `F` be a continuous functor between sites. The direct image along `F` of a sheaf is its
composition with `F`. It is a lax monoidal functor: on the tensor product of the underlying
presheaves, its structure maps are those of sheaves. It is lax braided if the values of the sheaves
belong to a braided category.
-/

open CategoryTheory Limits Opposite MonoidalCategory Functor LaxMonoidal OplaxMonoidal

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CategoryTheory

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

variable {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {A : Type*} [Category* A] [MonoidalCategory A]
  [HasWeakSheafify J A] [(J.W (A := A)).IsMonoidal]

/-- The underlying presheaf of a sheaf is a lax monoidal functor. -/
@[implicit_reducible]
def laxMonoidalSheafToPresheaf : (sheafToPresheaf J A).LaxMonoidal :=
  (sheafificationAdjunction J A).rightAdjointLaxMonoidal

attribute [local instance] laxMonoidalSheafToPresheaf

instance isMonoidal_sheafificationAdjunction : (sheafificationAdjunction J A).IsMonoidal :=
  inferInstance

variable [HasWeakSheafify K A] [(K.W (A := A)).IsMonoidal] (F : C ⥤ D) [F.IsContinuous J K]

/-- The direct image of sheaves is a lax monoidal functor. -/
@[implicit_reducible]
def laxMonoidalSheafPushforward : (F.sheafPushforwardContinuous A J K).LaxMonoidal :=
  letI : (F.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A).LaxMonoidal :=
    inferInstanceAs (sheafToPresheaf K A ⋙ (whiskeringLeft _ _ A).obj F.op).LaxMonoidal
  (sheafificationAdjunction J A).laxMonoidalLift _

attribute [local instance] laxMonoidalSheafPushforward

/-- The tensor product of sections of direct images is their tensor product as sections of the
original sheaves. -/
theorem μ_sheafPushforward (G H : Sheaf K A) :
    μ (sheafToPresheaf J A) ((F.sheafPushforwardContinuous A J K).obj G)
        ((F.sheafPushforwardContinuous A J K).obj H) ≫
      (μ (F.sheafPushforwardContinuous A J K) G H).hom =
        whiskerLeft F.op (μ (sheafToPresheaf K A) G H) :=
  letI : (F.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A).LaxMonoidal :=
    inferInstanceAs (sheafToPresheaf K A ⋙ (whiskeringLeft _ _ A).obj F.op).LaxMonoidal
  ((sheafificationAdjunction J A).μ_laxMonoidalLift (F.sheafPushforwardContinuous A J K) G H).trans
    (NatTrans.ext (funext fun _ ↦ Category.id_comp _))

/-- The unit section of a direct image is the unit section of the original sheaf. -/
theorem ε_sheafPushforward :
    ε (sheafToPresheaf J A) ≫ (ε (F.sheafPushforwardContinuous A J K)).hom =
      whiskerLeft F.op (ε (sheafToPresheaf K A)) :=
  letI : (F.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A).LaxMonoidal :=
    inferInstanceAs (sheafToPresheaf K A ⋙ (whiskeringLeft _ _ A).obj F.op).LaxMonoidal
  ((sheafificationAdjunction J A).ε_laxMonoidalLift (F.sheafPushforwardContinuous A J K)).trans
    (NatTrans.ext (funext fun _ ↦ Category.id_comp _))

/-- The transformation of direct images that a transformation of functors induces is monoidal. -/
instance {F F' : C ⥤ D} [F.IsContinuous J K] [F'.IsContinuous J K] (e : F ⟶ F') :
    (sheafPushforwardContinuousNatTrans e A J K).IsMonoidal where
  unit := (sheafificationAdjunction J A).unit_hom_ext <| NatTrans.ext <| funext fun V ↦ by
    have h₁ := congr_app (ε_sheafPushforward F' (A := A) (J := J) (K := K)) V
    have h₂ := congr_app (ε_sheafPushforward F (A := A) (J := J) (K := K)) V
    have h₃ := (ε (sheafToPresheaf K A)).naturality (e.app V.unop).op
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    exact h₃.symm.trans ((Category.id_comp _).trans h₂.symm)
  tensor G H := (sheafificationAdjunction J A).tensor_hom_ext <| NatTrans.ext <| funext fun V ↦ by
    have h₁ := congr_app (μ_sheafPushforward F' (J := J) G H) V
    have h₂ := congr_app (μ_sheafPushforward F (J := J) G H) V
    have h₃ := (μ (sheafToPresheaf K A) G H).naturality (e.app V.unop).op
    have h₄ := congr_app (μ_natural (sheafToPresheaf J A)
      ((sheafPushforwardContinuousNatTrans e A J K).app G)
      ((sheafPushforwardContinuousNatTrans e A J K).app H)) V
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine h₃.symm.trans ((congrArg (_ ≫ ·) h₂.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans (Category.assoc _ _ _))

variable {B : Type*} [Category* B] {I : GrothendieckTopology B} [HasWeakSheafify I A]
  [(I.W (A := A)).IsMonoidal]

section Comp

variable {F : B ⥤ C} {G : C ⥤ D} [F.IsContinuous I J] [G.IsContinuous J K]
  [(F ⋙ G).IsContinuous I K]

/-- The direct image along a composition is the composition of the direct images, as a monoidal
functor. -/
instance : (sheafPushforwardContinuousComp F G A I J K).hom.IsMonoidal where
  unit := (sheafificationAdjunction I A).unit_hom_ext <| NatTrans.ext <| funext fun V ↦ by
    have h₁ := congr_app (ε_sheafPushforward F (A := A) (J := I) (K := J)) V
    have h₂ := congr_app (ε_sheafPushforward G (A := A) (J := J) (K := K)) (op (F.obj V.unop))
    have h₃ := congr_app (ε_sheafPushforward (F ⋙ G) (A := A) (J := I) (K := K)) V
    refine Eq.trans (congrArg (_ ≫ ·) (Category.comp_id _)) ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans (h₂.trans h₃.symm)
  tensor M N := (sheafificationAdjunction I A).tensor_hom_ext <| NatTrans.ext <| funext fun V ↦ by
    have h₁ := congr_app (μ_sheafPushforward F (J := I) ((G.sheafPushforwardContinuous A J K).obj M)
      ((G.sheafPushforwardContinuous A J K).obj N)) V
    have h₂ := congr_app (μ_sheafPushforward G (J := J) M N) (op (F.obj V.unop))
    have h₃ := congr_app (μ_sheafPushforward (F ⋙ G) (J := I) M N) V
    have h₄ : ((sheafPushforwardContinuousComp F G A I J K).hom.app M ⊗ₘ
      (sheafPushforwardContinuousComp F G A I J K).hom.app N) = 𝟙 _ := id_tensorHom_id _ _
    refine Eq.trans (congrArg (_ ≫ ·) (Category.comp_id _)) ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
      ((h₂.trans h₃.symm).trans ?_)
    exact congrArg (fun f ↦ _ ≫ f.hom.app V) ((Category.id_comp _).symm.trans
      (congrArg (· ≫ μ ((F ⋙ G).sheafPushforwardContinuous A I K) M N) h₄.symm))

end Comp

/-- The direct image along a functor isomorphic to a composition is the composition of the direct
images, as a monoidal functor. -/
instance {F : B ⥤ C} {G : C ⥤ D} {H : B ⥤ D} (e : F ⋙ G ≅ H) [F.IsContinuous I J]
    [G.IsContinuous J K] [H.IsContinuous I K] :
    (sheafPushforwardContinuousComp' e A I J K).hom.IsMonoidal :=
  have := isContinuous_comp F G I J K
  inferInstanceAs ((sheafPushforwardContinuousComp F G A I J K).hom ≫
    sheafPushforwardContinuousNatTrans e.inv A I K).IsMonoidal

/-- The direct image along the identity is the identity, as a monoidal functor. -/
instance : (sheafPushforwardContinuousId A J).hom.IsMonoidal where
  unit := (sheafificationAdjunction J A).unit_hom_ext <| NatTrans.ext <| funext fun V ↦ by
    have h₁ := congr_app (ε_sheafPushforward (𝟭 C) (A := A) (J := J) (K := J)) V
    refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans (h₁.trans (Category.comp_id _).symm)
  tensor M N := (sheafificationAdjunction J A).tensor_hom_ext <| NatTrans.ext <| funext fun V ↦ by
    have h₁ := congr_app (μ_sheafPushforward (𝟭 C) (J := J) (K := J) M N) V
    have h₄ : ((sheafPushforwardContinuousId A J).hom.app M ⊗ₘ
      (sheafPushforwardContinuousId A J).hom.app N) = 𝟙 _ := id_tensorHom_id _ _
    refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans (h₁.trans ?_)
    refine (Category.comp_id _).symm.trans ?_
    exact congrArg (fun f : M ⊗ N ⟶ M ⊗ N ↦ _ ≫ f.hom.app V) (h₄.symm.trans
      (Category.comp_id _).symm)

/-- The counit of the adjunction between the direct images along adjoint functors is monoidal. -/
instance {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.IsContinuous J K] [G.IsContinuous K J] :
    (adj.sheafPushforwardContinuous (E := A) J K).counit.IsMonoidal :=
  have := isContinuous_comp F G J K J
  inferInstanceAs ((sheafPushforwardContinuousComp F G A J K J).hom ≫
    sheafPushforwardContinuousNatTrans adj.unit A J J ≫
      (sheafPushforwardContinuousId A J).hom).IsMonoidal

section Braided

variable [BraidedCategory A]

/-- The underlying presheaf of a sheaf is a lax braided functor. -/
@[implicit_reducible]
def laxBraidedSheafToPresheaf : (sheafToPresheaf J A).LaxBraided where
  braided := (sheafificationAdjunction J A).μ_braiding

attribute [local instance] laxBraidedSheafToPresheaf

/-- The direct image of sheaves is a lax braided functor. -/
@[implicit_reducible]
def laxBraidedSheafPushforward : (F.sheafPushforwardContinuous A J K).LaxBraided where
  braided G H := (sheafificationAdjunction J A).tensor_hom_ext <| NatTrans.ext <| funext fun V ↦ by
    have h₁ := congr_app (μ_sheafPushforward F (J := J) G H) V
    have h₂ := congr_app (μ_sheafPushforward F (J := J) H G) V
    have h₃ := congr_app (LaxBraided.braided (F := sheafToPresheaf K A) G H) (op (F.obj V.unop))
    have h₄ := congr_app (LaxBraided.braided (F := sheafToPresheaf J A)
      ((F.sheafPushforwardContinuous A J K).obj G) ((F.sheafPushforwardContinuous A J K).obj H)) V
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (h₃.trans ?_))
    refine (congrArg (_ ≫ ·) h₂.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄.symm).trans ?_)
    exact Category.assoc _ _ _

end Braided

end CategoryTheory
