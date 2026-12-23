import Canon.CategoryTheory.Presentable.DGCategory.Coalgebra
import Mathlib.Algebra.Category.CommHopfAlgCat


universe v w u

noncomputable section

open CategoryTheory MonoidalCategory Limits Opposite Functor
open scoped MonObj ComonObj HopfObj

instance CommAlgCat.symmetricCategory (k : Type u) [CommRing k] :
    SymmetricCategory (CommAlgCat.{u} k) where
  symmetry S T := by
    ext : 1; dsimp
    ext <;> simp only [coe_tensorObj, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
      AlgEquiv.coe_toAlgHom, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.comm_tmul, AlgHom.id_comp,
      AlgHom.coe_id, id_eq]

namespace CategoryTheory

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

def Comon.coaug (B : Under (𝟙_ (Comon C))) : 𝟙_ C ⟶ B.right.X := B.hom.hom

def Comon.Comod.trivialAug (B : Under (𝟙_ (Comon C))) (X : C) : B.right.Comod where
  X := X
  coact := (λ_ X).inv ≫ Comon.coaug B ▷ X
  coact_counit := by
    have h : Comon.coaug B ≫ ε[B.right.X] = 𝟙 _ := IsComonHom.hom_counit B.hom.hom
    rw [Category.assoc, ← comp_whiskerRight, h, id_whiskerRight, Category.comp_id]
  coact_assoc := by
    have h : Comon.coaug B ≫ Δ[B.right.X] = (λ_ (𝟙_ C)).inv ≫ Comon.coaug B ▷ 𝟙_ C ≫
        B.right.X ◁ Comon.coaug B := (IsComonHom.hom_comul B.hom.hom).trans
      (congrArg ((λ_ (𝟙_ C)).inv ≫ ·) (MonoidalCategory.tensorHom_def _ _))
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← comp_whiskerRight_assoc (Comon.coaug B) Δ[B.right.X], h, comp_whiskerRight,
      comp_whiskerRight]
    simp only [Category.assoc]
    rw [associator_naturality_middle, associator_naturality_left_assoc, ← whisker_exchange_assoc]
    monoidal

end CategoryTheory

namespace AlgebraicGeometry.AffineGroupScheme

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [HopfAlgebra k A]

abbrev coordComon : Comon (CommAlgCat.{u} k) :=
  Comon.MonOpOpToComonObj (Mon.mk (op (CommAlgCat.of k A)))

def unitComonHom : 𝟙_ (Comon (CommAlgCat.{u} k)) ⟶ coordComon k A :=
  Comon.Hom.mk' (CommAlgCat.ofHom (Algebra.ofId k A))
    ((CommAlgCat.isInitialSelf (R := k)).hom_ext _ _)
    ((CommAlgCat.isInitialSelf (R := k)).hom_ext _ _)

variable {k} {O : Type w} [Category.{v} O] [MonoidalCategory O] [SymmetricCategory O]
  (Q : CommAlgCat.{u} k ⥤ O) [Q.Monoidal]

def qcohUnitHom : 𝟙_ (Comon O) ⟶ Q.mapComon.obj (𝟙_ (Comon (CommAlgCat.{u} k))) :=
  Comon.Hom.mk' (LaxMonoidal.ε Q)
    (by
      change LaxMonoidal.ε Q ≫ (Q.map (𝟙 _) ≫ OplaxMonoidal.η Q) = 𝟙 _
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Monoidal.ε_η])
    (by
      change LaxMonoidal.ε Q ≫ (Q.map (λ_ (𝟙_ (CommAlgCat.{u} k))).inv ≫
        OplaxMonoidal.δ Q _ _) = (λ_ (𝟙_ O)).inv ≫ (LaxMonoidal.ε Q ⊗ₘ LaxMonoidal.ε Q)
      rw [Functor.Monoidal.map_leftUnitor_inv, Category.assoc, Category.assoc,
        Functor.Monoidal.μ_δ, Category.comp_id, tensorHom_def', ← leftUnitor_inv_naturality_assoc])

def qcohAug : Under (𝟙_ (Comon O)) :=
  Under.mk (qcohUnitHom Q ≫ Q.mapComon.map (unitComonHom k A))

structure QCohHopf where
  [hopf : HopfObj (Q.obj (CommAlgCat.of k A))]
  mul_eq : μ[Q.obj (CommAlgCat.of k A)] = LaxMonoidal.μ Q _ _ ≫
    Q.map (CommAlgCat.ofHom (Algebra.TensorProduct.lmul' k (S := A)))
  one_eq : η[Q.obj (CommAlgCat.of k A)] =
    LaxMonoidal.ε Q ≫ Q.map (CommAlgCat.ofHom (Algebra.ofId k A))
  comul_eq : Δ[Q.obj (CommAlgCat.of k A)] = Q.map Δ[(coordComon k A).X] ≫ OplaxMonoidal.δ Q _ _
  counit_eq : ε[Q.obj (CommAlgCat.of k A)] = Q.map ε[(coordComon k A).X] ≫ OplaxMonoidal.η Q
  antipode_eq :
    𝒮[Q.obj (CommAlgCat.of k A)] = Q.map (CommAlgCat.ofHom (HopfAlgebra.antipodeAlgHom k A))
  comm : IsCommMonObj (Q.obj (CommAlgCat.of k A))

variable (k) in
def classifyingPair : CoalgComodPair (CommAlgCat.{u} k) :=
  ⟨Under.mk (unitComonHom k A), Comon.Comod.trivialAug _ (𝟙_ _)⟩

def barConv {O' : Type w} [Category.{v} O'] (Qs : (CommAlgCat.{u} k)ᵒᵖ ⥤ O')
    (B : (classifyingPair k A).CoBar) : SimplicialObject O' :=
  B.obj.op ⋙ Qs

variable [HasEqualizers O]

def invG : (qcohAug A Q).right.Comod ⥤ O where
  obj D := equalizer ((λ_ D.X).inv ≫ Comon.coaug (qcohAug A Q) ▷ D.X) D.coact
  map {M N} f := equalizer.lift (equalizer.ι _ _ ≫ f.hom) (by
    have h := equalizer.condition_assoc ((λ_ M.X).inv ≫ Comon.coaug (qcohAug A Q) ▷ M.X) M.coact
      ((qcohAug A Q).right.X ◁ f.hom)
    simp only [Category.assoc] at h ⊢
    rw [← f.comm, ← h, leftUnitor_inv_naturality_assoc, whisker_exchange])
  map_id D := equalizer.hom_ext (by
    rw [equalizer.lift_ι, Category.id_comp]; exact Category.comp_id _)
  map_comp f g := equalizer.hom_ext (by
    simp only [equalizer.lift_ι, Category.assoc, equalizer.lift_ι_assoc]
    rfl)

def invGι (D : (qcohAug A Q).right.Comod) : (invG A Q).obj D ⟶ D.X := equalizer.ι _ _

end AlgebraicGeometry.AffineGroupScheme
