/-
The symmetric monoidal structure of the category of Moore and Tachikawa.
-/
import Canon.FurtherTheorems.MooreTachikawa.Category

/-!
# The symmetric monoidal category of Moore and Tachikawa

## Main definitions

* `FurtherTheorems.MooreTachikawa.HS.monoidalCategory`,
  `FurtherTheorems.MooreTachikawa.HS.symmetricCategory`: the structure given by products of groups and
  of varieties.
* `FurtherTheorems.MooreTachikawa.HS.evaluation`, `FurtherTheorems.MooreTachikawa.HS.coevaluation`: the
  cotangent bundle of a group as a pairing and as a copairing.
-/

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra

namespace FurtherTheorems.MooreTachikawa.HS

open Correspondence
open HamiltonianWitness (trivialGroup cotangentTrivialGroup)

/-- The product of two groups. -/
def prod (G H : HS) : HS :=
  ⟨prodGroup G.group H.group, isReductive_tensorProduct G.isReductive H.isReductive⟩

/-- The product of two morphisms. -/
def prodHom {G G' H H' : HS} (f : G ⟶ H) (g : G' ⟶ H') : G.prod G' ⟶ H.prod H' :=
  Quotient.map₂ Correspondence.prod (fun _ _ h _ _ h' ↦ Isomorphic.prod h h') f g

section Structure

/-- The product of groups and of varieties, with the trivial group as its unit. -/
@[reducible]
def monoidalCategoryStruct : MonoidalCategoryStruct HS where
  tensorObj := prod
  tensorHom := prodHom
  whiskerLeft G _ _ g := prodHom (𝟙 G) g
  whiskerRight f G := prodHom f (𝟙 G)
  tensorUnit := ⟨trivialGroup, LanglandsSatake.isReductive_field ℂ⟩
  associator G H K := ofIso (prodAssoc G.group H.group K.group)
  leftUnitor G := ofIso (trivialProd G.group)
  rightUnitor G := ofIso (prodTrivial G.group)

attribute [local instance] monoidalCategoryStruct

theorem id_tensorHom_id (G H : HS) : 𝟙 G ⊗ₘ 𝟙 H = 𝟙 (G ⊗ H) :=
  homMk_eq.mpr (((isCotangent_cotangent G.group).prod (isCotangent_cotangent H.group)).isomorphic
    (isCotangent_cotangent _))

theorem ofHom_tensorHom {G G' H H' : HS} (φ : G.group.functions →ₐc[ℂ] H.group.functions)
    (ψ : G'.group.functions →ₐc[ℂ] H'.group.functions) :
    ofHom φ ⊗ₘ ofHom ψ = (ofHom (prodMap φ ψ) : G ⊗ G' ⟶ H ⊗ H') := by
  rw [← Category.id_comp (ofHom (prodMap φ ψ) : G ⊗ G' ⟶ H ⊗ H'), ← id_tensorHom_id]
  exact (homMk_eq.mpr (prod_pullTarget _ _ φ ψ)).trans (homMk_ofHom _ _).symm

theorem tensorHom_comp {G₁ H₁ K₁ G₂ H₂ K₂ : HS} (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂) (g₁ : H₁ ⟶ K₁)
    (g₂ : H₂ ⟶ K₂) : (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  induction f₁ using Quotient.inductionOn with | _ X₁
  induction f₂ using Quotient.inductionOn with | _ X₂
  induction g₁ using Quotient.inductionOn with | _ Y₁
  induction g₂ using Quotient.inductionOn with | _ Y₂
  exact homMk_comp_eq.mpr ((isComposite_comp X₁ Y₁).prod (isComposite_comp X₂ Y₂) H₁.isReductive
    H₂.isReductive)

theorem associator_naturality {G₁ G₂ G₃ H₁ H₂ H₃ : HS} (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂)
    (f₃ : G₃ ⟶ H₃) : ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ H₁ H₂ H₃).hom = (α_ G₁ G₂ G₃).hom ≫
      (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  induction f₁ using Quotient.inductionOn with | _ X₁
  induction f₂ using Quotient.inductionOn with | _ X₂
  induction f₃ using Quotient.inductionOn with | _ X₃
  exact (homMk_ofHom _ _).trans ((homMk_eq.mpr (prod_assoc X₁ X₂ X₃)).trans (ofHom_homMk _ _).symm)

theorem leftUnitor_naturality {G H : HS} (f : G ⟶ H) :
    (𝟙 (𝟙_ HS) ⊗ₘ f) ≫ (λ_ H).hom = (λ_ G).hom ≫ f := by
  induction f using Quotient.inductionOn with | _ X
  obtain ⟨e, -⟩ := isCotangent_cotangent trivialGroup
  exact (homMk_ofHom _ _).trans ((homMk_eq.mpr
    (trivial_prod (e.symm.trans cotangentTrivialGroup) X)).trans (ofHom_homMk _ _).symm)

theorem rightUnitor_naturality {G H : HS} (f : G ⟶ H) :
    (f ⊗ₘ 𝟙 (𝟙_ HS)) ≫ (ρ_ H).hom = (ρ_ G).hom ≫ f := by
  induction f using Quotient.inductionOn with | _ X
  obtain ⟨e, -⟩ := isCotangent_cotangent trivialGroup
  exact (homMk_ofHom _ _).trans ((homMk_eq.mpr
    (prod_trivial (e.symm.trans cotangentTrivialGroup) X)).trans (ofHom_homMk _ _).symm)

theorem pentagon (W X Y Z : HS) : ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫
    (𝟙 W ⊗ₘ (α_ X Y Z).hom) = (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  rw [← ofHom_id Z, ← ofHom_id W]
  refine (congrArg₂ (· ≫ ·) (ofHom_tensorHom _ _) (congrArg ((α_ W (X ⊗ Y) Z).hom ≫ ·)
    (ofHom_tensorHom _ _))).trans ?_
  exact (congrArg _ (ofHom_comp _ _)).trans ((ofHom_comp _ _).trans ((congrArg ofHom
    (prodAssoc_pentagon W.group X.group Y.group Z.group)).trans (ofHom_comp _ _).symm))

theorem triangle (X Y : HS) : (α_ X (𝟙_ HS) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) =
    ((ρ_ X).hom ⊗ₘ 𝟙 Y) := by
  rw [← ofHom_id Y, ← ofHom_id X]
  exact (congrArg ((α_ X (𝟙_ HS) Y).hom ≫ ·) (ofHom_tensorHom _ _)).trans ((ofHom_comp _ _).trans
    ((congrArg ofHom (prodAssoc_triangle X.group Y.group)).trans (ofHom_tensorHom _ _).symm))

/-- The monoidal structure of the category `HS`: the product of groups and the product of varieties,
with the trivial group as the unit.  The associativity and unit isomorphisms are those of the groups.

See more: moore-tachikawa-2d-tqfts-whose p.6
Convention: an isomorphism of groups is read as a morphism through the cotangent bundle; the symmetry is the instance `symmetricCategory`. -/
instance monoidalCategory : MonoidalCategory HS :=
  .ofTensorHom id_tensorHom_id (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) tensorHom_comp
    associator_naturality leftUnitor_naturality rightUnitor_naturality pentagon triangle

end Structure

/-- Morphisms are multiplied as varieties. -/
theorem homMk_tensorHom {G G' H H' : HS} (X : Correspondence G.group H.group)
    (Y : Correspondence G'.group H'.group) : homMk X ⊗ₘ homMk Y = homMk (X.prod Y) :=
  rfl

/-- The exchange of the factors of a product. -/
def swap (G H : HS) : G ⊗ H ≅ H ⊗ G :=
  ofIso (prodComm G.group H.group)

theorem swap_naturality {G₁ G₂ H₁ H₂ : HS} (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂) :
    (f₁ ⊗ₘ f₂) ≫ (swap H₁ H₂).hom = (swap G₁ G₂).hom ≫ (f₂ ⊗ₘ f₁) := by
  induction f₁ using Quotient.inductionOn with | _ X₁
  induction f₂ using Quotient.inductionOn with | _ X₂
  exact (homMk_ofHom _ _).trans ((homMk_eq.mpr (prod_comm X₁ X₂)).trans (ofHom_homMk _ _).symm)

theorem hexagon (X Y Z : HS) : (α_ X Y Z).hom ≫ (swap X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
    ((swap X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ Y X Z).hom ≫ (𝟙 Y ⊗ₘ (swap X Z).hom) := by
  rw [← ofHom_id Z, ← ofHom_id Y]
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (ofHom_tensorHom _ _) (congrArg ((α_ Y X Z).hom ≫ ·)
    (ofHom_tensorHom _ _))).symm
  exact (congrArg _ (ofHom_comp _ _)).trans ((ofHom_comp _ _).trans ((congrArg ofHom
    (prodAssoc_hexagon X.group Y.group Z.group)).trans
      ((congrArg _ (ofHom_comp _ _)).trans (ofHom_comp _ _)).symm))

theorem hexagon_symm (X Y Z : HS) : (α_ X Y Z).inv ≫ (swap (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
    (𝟙 X ⊗ₘ (swap Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((swap X Z).hom ⊗ₘ 𝟙 Y) := by
  rw [← ofHom_id X, ← ofHom_id Y]
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (ofHom_tensorHom _ _) (congrArg ((α_ X Z Y).inv ≫ ·)
    (ofHom_tensorHom _ _))).symm
  exact (congrArg _ (ofHom_comp _ _)).trans ((ofHom_comp _ _).trans ((congrArg ofHom
    (prodAssoc_symm_hexagon X.group Y.group Z.group)).trans
      ((congrArg _ (ofHom_comp _ _)).trans (ofHom_comp _ _)).symm))

/-- The symmetry of the monoidal category `HS`, which exchanges the factors of a product of groups.

See more: moore-tachikawa-2d-tqfts-whose p.6
Convention: the monoidal structure is the instance `monoidalCategory`. -/
instance symmetricCategory : SymmetricCategory HS where
  braiding := swap
  braiding_naturality_right G _ _ f := swap_naturality (𝟙 G) f
  braiding_naturality_left f G := swap_naturality f (𝟙 G)
  hexagon_forward := hexagon
  hexagon_reverse := hexagon_symm
  symmetry G H := (ofHom_comp _ _).trans ((congrArg ofHom
    (prodComm_prodComm G.group H.group)).trans (ofHom_id _))

/-- The evaluation `p_G` from `G × G` to the trivial group: the cotangent bundle `T*G` with its action
of `G × G`.

See more: moore-tachikawa-2d-tqfts-whose p.6 -/
def evaluation (G : HS) : G ⊗ G ⟶ 𝟙_ HS :=
  homMk (cotangent G.group).toSource

/-- The coevaluation `q_G` from the trivial group to `G × G`: the cotangent bundle `T*G` with its action
of `G × G`.

See more: moore-tachikawa-2d-tqfts-whose p.6 -/
def coevaluation (G : HS) : 𝟙_ HS ⟶ G ⊗ G :=
  homMk (cotangent G.group).toTarget

end FurtherTheorems.MooreTachikawa.HS
