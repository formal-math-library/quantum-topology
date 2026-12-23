import Canon.AlgebraicGeometry.Group.Reductive.Semisimple
import Mathlib.CategoryTheory.IsomorphismClasses


universe u

open CategoryTheory AlgebraicGeometry TensorProduct

noncomputable section

namespace CommAlgCat

variable (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

def extendScalars : CommAlgCat.{u} K ⥤ CommAlgCat.{u} L where
  obj R := of L (L ⊗[K] R)
  map f := ofHom (Algebra.TensorProduct.map (AlgHom.id L L) f.hom)
  map_id _ := hom_ext Algebra.TensorProduct.map_id
  map_comp f g := hom_ext (Algebra.TensorProduct.map_id_comp g.hom f.hom)

end CommAlgCat

namespace AlgebraicGroup

variable {K : Type u} [Field K]

def IsAlmostSimple (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    Prop :=
  IsSemisimple G ∧ AffineGroupScheme.IsConnected G ∧ (∃ R, center G R ≠ ⊤) ∧
    ∀ N : AffineGroupScheme.SmoothConnectedNormalSubgroup G,
      (∀ R, (N.ι.app R).hom.range = ⊥) ∨ ∀ R, (N.ι.app R).hom.range = ⊤

def IsGeometricallyAlmostSimple (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  IsAlmostSimple (AffineGroupScheme.restrictBase (SeparableClosure K) G)

variable (K) in
def splitSimplyConnectedAlmostSimpleClasses :
    Set (Quotient (isIsomorphicSetoid (CommAlgCat.{u} K ⥤ GrpCat.{u}))) :=
  {c | ∃ G : CommAlgCat.{u} K ⥤ GrpCat.{u}, Quotient.mk _ G = c ∧
    ∃ _ : (G ⋙ forget GrpCat).IsCorepresentable,
      AffineGroupScheme.IsSplit G ∧ IsGeometricallyAlmostSimple G ∧ IsSimplyConnected G}

abbrev restrictionOfScalars (L : Type u) [Field L] [Algebra K L]
    (H : CommAlgCat.{u} L ⥤ GrpCat.{u}) : CommAlgCat.{u} K ⥤ GrpCat.{u} :=
  CommAlgCat.extendScalars K L ⋙ H

def pi {n : ℕ} (H : Fin n → CommAlgCat.{u} K ⥤ GrpCat.{u}) : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (∀ i, (H i).obj R)
  map φ := GrpCat.ofHom (MonoidHom.piMap fun i => ((H i).map φ).hom)
  map_id R := by
    ext x i
    simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, ConcreteCategory.hom_ofHom,
      MonoidHom.piMap_apply, MonoidHom.id_apply]
  map_comp φ ψ := by
    ext x i
    simp only [Functor.map_comp, GrpCat.hom_comp, ConcreteCategory.hom_ofHom,
      MonoidHom.piMap_apply, MonoidHom.coe_comp, Function.comp_apply]

def prod (S T : CommAlgCat.{u} K ⥤ GrpCat.{u}) : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (S.obj R × T.obj R)
  map φ := GrpCat.ofHom ((S.map φ).hom.prodMap (T.map φ).hom)
  map_id R := by
    ext x <;>
    simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, ConcreteCategory.hom_ofHom,
      MonoidHom.coe_prodMap, MonoidHom.coe_id, Prod.map_id, id_eq, MonoidHom.id_apply]
  map_comp φ ψ := by
    ext x <;>
    simp only [Functor.map_comp, GrpCat.hom_comp, ConcreteCategory.hom_ofHom,
      MonoidHom.coe_prodMap, MonoidHom.coe_comp, Prod.map_fst, Prod.map_snd, Function.comp_apply]

/-- `π : A ⟶ B` presents the affine group scheme `B` as the quotient of `A` by a central subgroup:
the kernel of `π` is central, and each point of `B` lifts to `A` after a faithfully flat extension
of finite presentation. -/
def IsCentralQuotient {A B : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(B ⋙ forget GrpCat).IsCorepresentable] (π : A ⟶ B) : Prop :=
  (∀ R, (π.app R).hom.ker ≤ center A R) ∧
    ∀ (R : CommAlgCat.{u} K) (b : B.obj R), ∃ (S : CommAlgCat.{u} K) (f : R ⟶ S),
      f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
        ∃ a : A.obj S, (π.app S).hom a = (B.map f).hom b

/-- A six-step presentation of the affine group scheme `G`: `S` is the quotient, by a central
subgroup, of a product of Weil restrictions of simply connected, geometrically almost simple groups
`H i` over finite separable extensions `L i` of `K`, and `G` is the quotient, by a central subgroup,
of the product of `S` with a torus `T`. -/
structure SixStepPresentation (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] where
  n : ℕ
  L : Fin n → Type u
  [field : ∀ i, Field (L i)]
  [algebra : ∀ i, Algebra K (L i)]
  finiteDimensional : ∀ i, FiniteDimensional K (L i)
  isSeparable : ∀ i, Algebra.IsSeparable K (L i)
  H : ∀ i, CommAlgCat.{u} (L i) ⥤ GrpCat.{u}
  [corep : ∀ i, (H i ⋙ forget GrpCat).IsCorepresentable]
  isTwist : ∀ i, ∃ (H₀ : CommAlgCat.{u} (L i) ⥤ GrpCat.{u})
    (_ : (H₀ ⋙ forget GrpCat).IsCorepresentable), AffineGroupScheme.IsSplit H₀ ∧
      IsGeometricallyAlmostSimple H₀ ∧ IsSimplyConnected H₀ ∧
      Nonempty (AffineGroupScheme.restrictBase (SeparableClosure (L i)) (H i) ≅
        AffineGroupScheme.restrictBase (SeparableClosure (L i)) H₀)
  S : CommAlgCat.{u} K ⥤ GrpCat.{u}
  [corepS : (S ⋙ forget GrpCat).IsCorepresentable]
  π₁ : pi (fun i => restrictionOfScalars (L i) (H i)) ⟶ S
  isCentralQuotient_π₁ : IsCentralQuotient π₁
  T : CommAlgCat.{u} K ⥤ GrpCat.{u}
  [corepT : (T ⋙ forget GrpCat).IsCorepresentable]
  isTorus : AffineGroupScheme.IsTorus T
  π₂ : prod S T ⟶ G
  isCentralQuotient_π₂ : IsCentralQuotient π₂

attribute [instance] SixStepPresentation.field SixStepPresentation.algebra
  SixStepPresentation.corep SixStepPresentation.corepS SixStepPresentation.corepT

end AlgebraicGroup
