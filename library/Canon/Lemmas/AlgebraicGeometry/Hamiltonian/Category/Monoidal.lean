/-
The symmetric monoidal category of reductive groups and affine Hamiltonian schemes.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Category
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Interchange

/-!
# The symmetric monoidal category of affine Hamiltonian schemes

Groups and schemes are multiplied, and the symmetry exchanges the factors.

## Main definitions

* `HamiltonianCat.monoidalCategory`, `HamiltonianCat.symmetricCategory`: the structure.
-/

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra HamiltonianAlgebra FurtherTheorems.MooreTachikawa
open HamiltonianWitness (trivialGroup cotangentTrivialGroup)

namespace HamiltonianCat

variable {reduced : Prop}

/-- The product of two groups. -/
def prod (G H : HamiltonianCat reduced) : HamiltonianCat reduced :=
  ⟨prodGroup G.group H.group, isReductive_tensorProduct G.isReductive H.isReductive⟩

/-- The product of two morphisms. -/
def prodHom {G G' H H' : HamiltonianCat reduced} (f : G ⟶ H) (g : G' ⟶ H') :
    G.prod G' ⟶ H.prod H' :=
  Quotient.map₂ (fun (X : {X : Between G.group H.group // X.IsMorphism reduced})
    (Y : {Y : Between G'.group H'.group // Y.IsMorphism reduced}) ↦
      ⟨X.1.external Y.1, X.2.external Y.2⟩) (fun _ _ h _ _ h' ↦ Isomorphic.external h h') f g

section Structure

/-- The product of groups and of schemes, with the trivial group as its unit. -/
@[reducible]
def monoidalCategoryStruct (reduced : Prop) : MonoidalCategoryStruct (HamiltonianCat reduced) where
  tensorObj := prod
  tensorHom := prodHom
  whiskerLeft G _ _ g := prodHom (𝟙 G) g
  whiskerRight f G := prodHom f (𝟙 G)
  tensorUnit := ⟨trivialGroup, LanglandsSatake.isReductive_field ℂ⟩
  associator G H K := ofIso (prodAssoc G.group H.group K.group)
  leftUnitor G := ofIso (trivialProd G.group)
  rightUnitor G := ofIso (prodTrivial G.group)

attribute [local instance] monoidalCategoryStruct

/-- Morphisms are multiplied as schemes. -/
theorem homMk_tensorHom {G G' H H' : HamiltonianCat reduced} (X : Between G.group H.group)
    (hX : X.IsMorphism reduced) (Y : Between G'.group H'.group) (hY : Y.IsMorphism reduced) :
    homMk X hX ⊗ₘ homMk Y hY = (homMk (X.external Y) (hX.external hY) : G ⊗ G' ⟶ H ⊗ H') :=
  rfl

theorem id_tensorHom_id (G H : HamiltonianCat reduced) : 𝟙 G ⊗ₘ 𝟙 H = 𝟙 (G ⊗ H) := by
  obtain ⟨e, he⟩ := ((FurtherTheorems.MooreTachikawa.isCotangent_cotangent G.group).prod
    (FurtherTheorems.MooreTachikawa.isCotangent_cotangent H.group)).isomorphic
      (FurtherTheorems.MooreTachikawa.isCotangent_cotangent (prodGroup G.group H.group))
  refine homMk_eq.2 (isomorphic_iff.2 ⟨e, he.bracket, ?_, ?_⟩)
  · rintro (_ | _)
    exacts [he.source_act, he.target_act]
  · rintro (_ | _)
    exacts [he.source_comoment, he.target_comoment]

theorem ofHom_tensorHom {G G' H H' : HamiltonianCat reduced}
    (φ : G.group.functions →ₐc[ℂ] H.group.functions)
    (ψ : G'.group.functions →ₐc[ℂ] H'.group.functions) :
    ofHom φ ⊗ₘ ofHom ψ = (ofHom (prodMap φ ψ) : G ⊗ G' ⟶ H ⊗ H') := by
  rw [← Category.id_comp (ofHom (prodMap φ ψ) : G ⊗ G' ⟶ H ⊗ H'), ← id_tensorHom_id]
  exact (homMk_eq.2 (external_pullTarget _ _ φ ψ)).trans (homMk_ofHom _ _ _).symm

theorem tensorHom_comp {G₁ H₁ K₁ G₂ H₂ K₂ : HamiltonianCat reduced} (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂)
    (g₁ : H₁ ⟶ K₁) (g₂ : H₂ ⟶ K₂) : (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  induction f₁ using Quotient.inductionOn with | _ X₁
  induction f₂ using Quotient.inductionOn with | _ X₂
  induction g₁ using Quotient.inductionOn with | _ Y₁
  induction g₂ using Quotient.inductionOn with | _ Y₂
  exact homMk_comp_eq.2 ((isCompositeThrough_comp X₁ Y₁).external (isCompositeThrough_comp X₂ Y₂)
    H₁.isReductive H₂.isReductive X₂.2 Y₂.2)

theorem associator_naturality {G₁ G₂ G₃ H₁ H₂ H₃ : HamiltonianCat reduced} (f₁ : G₁ ⟶ H₁)
    (f₂ : G₂ ⟶ H₂) (f₃ : G₃ ⟶ H₃) : ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ H₁ H₂ H₃).hom =
      (α_ G₁ G₂ G₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  obtain ⟨X₁, h₁, rfl⟩ := exists_homMk f₁
  obtain ⟨X₂, h₂, rfl⟩ := exists_homMk f₂
  obtain ⟨X₃, h₃, rfl⟩ := exists_homMk f₃
  exact (homMk_ofHom _ _ _).trans ((homMk_eq.2 (external_assoc X₁ X₂ X₃)).trans
    (ofHom_homMk _ _ _).symm)

theorem leftUnitor_naturality {G H : HamiltonianCat reduced} (f : G ⟶ H) :
    (𝟙 (𝟙_ (HamiltonianCat reduced)) ⊗ₘ f) ≫ (λ_ H).hom = (λ_ G).hom ≫ f := by
  obtain ⟨X, hX, rfl⟩ := exists_homMk f
  obtain ⟨e, -⟩ := isCotangent_cotangent trivialGroup
  exact (homMk_ofHom _ _ _).trans ((homMk_eq.2
    (trivial_external (e.symm.trans cotangentTrivialGroup) X)).trans (ofHom_homMk _ _ _).symm)

theorem rightUnitor_naturality {G H : HamiltonianCat reduced} (f : G ⟶ H) :
    (f ⊗ₘ 𝟙 (𝟙_ (HamiltonianCat reduced))) ≫ (ρ_ H).hom = (ρ_ G).hom ≫ f := by
  obtain ⟨X, hX, rfl⟩ := exists_homMk f
  obtain ⟨e, -⟩ := isCotangent_cotangent trivialGroup
  exact (homMk_ofHom _ _ _).trans ((homMk_eq.2
    (external_trivial (e.symm.trans cotangentTrivialGroup) X)).trans (ofHom_homMk _ _ _).symm)

theorem pentagon (W X Y Z : HamiltonianCat reduced) : ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫
    (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  rw [← ofHom_id Z, ← ofHom_id W]
  refine (congrArg₂ (· ≫ ·) (ofHom_tensorHom _ _) (congrArg ((α_ W (X ⊗ Y) Z).hom ≫ ·)
    (ofHom_tensorHom _ _))).trans ?_
  exact (congrArg _ (ofHom_comp _ _)).trans ((ofHom_comp _ _).trans ((congrArg ofHom
    (prodAssoc_pentagon W.group X.group Y.group Z.group)).trans (ofHom_comp _ _).symm))

theorem triangle (X Y : HamiltonianCat reduced) :
    (α_ X (𝟙_ (HamiltonianCat reduced)) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = ((ρ_ X).hom ⊗ₘ 𝟙 Y) := by
  rw [← ofHom_id Y, ← ofHom_id X]
  exact (congrArg ((α_ X (𝟙_ (HamiltonianCat reduced)) Y).hom ≫ ·) (ofHom_tensorHom _ _)).trans
    ((ofHom_comp _ _).trans ((congrArg ofHom (prodAssoc_triangle X.group Y.group)).trans
      (ofHom_tensorHom _ _).symm))

/-- The monoidal structure given by products of groups and of affine Hamiltonian schemes, with the
trivial group as the unit.  The associativity and unit isomorphisms are those of the groups. -/
instance monoidalCategory : MonoidalCategory (HamiltonianCat reduced) :=
  .ofTensorHom id_tensorHom_id (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) tensorHom_comp
    associator_naturality leftUnitor_naturality rightUnitor_naturality pentagon triangle

end Structure

/-- The identity of the trivial group is the point. -/
theorem homMk_eq_id_unit {T : Between trivialGroup trivialGroup} {hT : T.IsMorphism reduced} :
    homMk T hT = 𝟙 (𝟙_ (HamiltonianCat reduced)) ↔ Function.Bijective (algebraMap ℂ T.carrier) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, -⟩ := homMk_eq_id.1 h
    let e' := cotangentTrivialGroup.symm.trans e
    exact (funext fun r ↦ (AlgHomClass.commutes e' r).symm : ⇑(algebraMap ℂ T.carrier) = e') ▸
      e'.bijective
  · obtain ⟨X, hX, hid⟩ := exists_homMk (𝟙 (𝟙_ (HamiltonianCat reduced)))
    have h₁ : (homMk T hT : 𝟙_ (HamiltonianCat reduced) ⟶ 𝟙_ _) ▷ 𝟙_ _ ≫ (λ_ _).hom =
        (λ_ _).hom ≫ 𝟙 _ := by
      rw [← tensorHom_id, hid]
      exact (homMk_ofHom _ _ _).trans ((homMk_eq.2 (trivial_external
        (AlgEquiv.ofBijective (Algebra.ofId ℂ T.carrier) h).symm X)).trans (ofHom_homMk _ _ _).symm)
    rw [unitors_equal, MonoidalCategory.rightUnitor_naturality] at h₁
    exact (cancel_epi _).1 h₁

/-- The exchange of the factors of a product. -/
def swap (G H : HamiltonianCat reduced) : G ⊗ H ≅ H ⊗ G :=
  ofIso (prodComm G.group H.group)

theorem swap_naturality {G₁ G₂ H₁ H₂ : HamiltonianCat reduced} (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂) :
    (f₁ ⊗ₘ f₂) ≫ (swap H₁ H₂).hom = (swap G₁ G₂).hom ≫ (f₂ ⊗ₘ f₁) := by
  obtain ⟨X₁, h₁, rfl⟩ := exists_homMk f₁
  obtain ⟨X₂, h₂, rfl⟩ := exists_homMk f₂
  exact (homMk_ofHom _ _ _).trans ((homMk_eq.2 (external_comm X₁ X₂)).trans
    (ofHom_homMk _ _ _).symm)

theorem hexagon (X Y Z : HamiltonianCat reduced) :
    (α_ X Y Z).hom ≫ (swap X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((swap X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ Y X Z).hom ≫ (𝟙 Y ⊗ₘ (swap X Z).hom) := by
  rw [← ofHom_id Z, ← ofHom_id Y]
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (ofHom_tensorHom _ _) (congrArg ((α_ Y X Z).hom ≫ ·)
    (ofHom_tensorHom _ _))).symm
  exact (congrArg _ (ofHom_comp _ _)).trans ((ofHom_comp _ _).trans ((congrArg ofHom
    (prodAssoc_hexagon X.group Y.group Z.group)).trans
      ((congrArg _ (ofHom_comp _ _)).trans (ofHom_comp _ _)).symm))

theorem hexagon_symm (X Y Z : HamiltonianCat reduced) :
    (α_ X Y Z).inv ≫ (swap (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (𝟙 X ⊗ₘ (swap Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((swap X Z).hom ⊗ₘ 𝟙 Y) := by
  rw [← ofHom_id X, ← ofHom_id Y]
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (ofHom_tensorHom _ _) (congrArg ((α_ X Z Y).inv ≫ ·)
    (ofHom_tensorHom _ _))).symm
  exact (congrArg _ (ofHom_comp _ _)).trans ((ofHom_comp _ _).trans ((congrArg ofHom
    (prodAssoc_symm_hexagon X.group Y.group Z.group)).trans
      ((congrArg _ (ofHom_comp _ _)).trans (ofHom_comp _ _)).symm))

/-- The symmetry that exchanges the factors of a product of groups. -/
instance symmetricCategory : SymmetricCategory (HamiltonianCat reduced) where
  braiding := swap
  braiding_naturality_right G _ _ f := swap_naturality (𝟙 G) f
  braiding_naturality_left f G := swap_naturality f (𝟙 G)
  hexagon_forward := hexagon
  hexagon_reverse := hexagon_symm
  symmetry G H := (ofHom_comp _ _).trans ((congrArg ofHom
    (prodComm_prodComm G.group H.group)).trans (ofHom_id _))

end HamiltonianCat
