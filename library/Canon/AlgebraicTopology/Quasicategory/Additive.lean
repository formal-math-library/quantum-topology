import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon

universe v u

open CategoryTheory Limits Simplicial

noncomputable section

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

def coprodToProd (A B : C) [HasBinaryCoproduct A B] [HasBinaryProduct A B] : A ⨿ B ⟶ A ⨯ B :=
  coprod.desc (prod.lift (𝟙 A) 0) (prod.lift 0 (𝟙 B))

def shear (A : C) [HasBinaryCoproduct A A] [HasBinaryProduct A A] : A ⨿ A ⟶ A ⨯ A :=
  prod.lift (coprod.desc (𝟙 A) 0) (codiag A)

end CategoryTheory.Limits

namespace SSet

structure IsSemiadditive (X : SSet.{u}) : Prop where
  quasicategory : X.Quasicategory
  hasFiniteProducts : X.HasFiniteProducts
  hasFiniteCoproducts : ∀ (K : SSet.{u}) [K.Finite] [K.HasDimensionLT 1] (p : K ⟶ X),
    ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c
  hasZeroObject : HasZeroObject (hoFunctor.obj X)
  hasBinaryProducts : HasBinaryProducts (hoFunctor.obj X)
  hasBinaryCoproducts : HasBinaryCoproducts (hoFunctor.obj X)
  isIso_coprodToProd : letI := hasZeroObject; letI := hasBinaryProducts; letI := hasBinaryCoproducts
    letI := HasZeroObject.zeroMorphismsOfZeroObject (C := hoFunctor.obj X)
    ∀ A B : hoFunctor.obj X, IsIso (coprodToProd A B)

structure IsAdditive (X : SSet.{u}) : Prop extends IsSemiadditive X where
  isIso_shear : letI := hasZeroObject; letI := hasBinaryProducts; letI := hasBinaryCoproducts
    letI := HasZeroObject.zeroMorphismsOfZeroObject (C := hoFunctor.obj X)
    ∀ A : hoFunctor.obj X, IsIso (shear A)

end SSet

universe w

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

def sigmaToPi {S : Type w} [DecidableEq S] (f : S → C) [HasCoproduct f] [HasProduct f] :
    ∐ f ⟶ ∏ᶜ f :=
  Sigma.desc fun s => Pi.lift fun t => if h : s = t then eqToHom (congrArg f h) else 0

theorem isIso_sigmaToPi_empty [HasZeroObject C] (f : PEmpty.{w + 1} → C) [HasCoproduct f]
    [HasProduct f] : IsIso (sigmaToPi f) := by
  refine ⟨⟨0, ?_, ?_⟩⟩
  · ext s
    exact s.elim
  · ext t
    exact t.elim

theorem sigmaToPi_matrix {S : Type w} [DecidableEq S] (f : S → C) [HasCoproduct f]
    [HasProduct f] (s t : S) :
    Sigma.ι f s ≫ sigmaToPi f ≫ Pi.π f t =
      if h : s = t then eqToHom (congrArg f h) else 0 := by
  simp only [sigmaToPi, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt,
    Cofan.mk_ι_app, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]

theorem isIso_sigmaToPi_of_hasBiproduct {S : Type w} [DecidableEq S] (f : S → C)
    [HasBiproduct f] : IsIso (sigmaToPi f) := by
  have : sigmaToPi f = (biproduct.isoCoproduct f).inv ≫ (biproduct.isoProduct f).hom := by
    ext s t
    simp only [sigmaToPi, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, limit.lift_π, Fan.mk_pt,
      Fan.mk_π_app, biproduct.isoCoproduct_inv, biproduct.isoProduct_hom, colimit.ι_desc_assoc,
      Discrete.functor_obj_eq_as, Category.assoc, biproduct.ι_π]
  rw [this]
  infer_instance

theorem coprodToProd_eq_sigmaToPi (A B : C) [HasBinaryCoproduct A B] [HasBinaryProduct A B] :
    letI : HasCoproduct (pairFunction A B) := inferInstanceAs (HasColimit (pair A B))
    letI : HasProduct (pairFunction A B) := inferInstanceAs (HasLimit (pair A B))
    coprodToProd A B = sigmaToPi (pairFunction A B) := by
  let : HasCoproduct (pairFunction A B) := inferInstanceAs (HasColimit (pair A B))
  let : HasProduct (pairFunction A B) := inferInstanceAs (HasLimit (pair A B))
  refine coprod.hom_ext (prod.hom_ext ?_ ?_) (prod.hom_ext ?_ ?_)
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (sigmaToPi_matrix (pairFunction A B) .left .left)).symm
    simp only [coprodToProd, prod.lift_fst, coprod.inl_desc, ↓reduceDIte, pairFunction_left]
    rfl
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (sigmaToPi_matrix (pairFunction A B) .left .right)).symm
    simp only [coprodToProd, prod.lift_snd, coprod.inl_desc, reduceCtorEq, ↓reduceDIte]
    rfl
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (sigmaToPi_matrix (pairFunction A B) .right .left)).symm
    simp only [coprodToProd, prod.lift_fst, coprod.inr_desc, reduceCtorEq, ↓reduceDIte]
    rfl
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (sigmaToPi_matrix (pairFunction A B) .right .right)).symm
    simp only [coprodToProd, prod.lift_snd, coprod.inr_desc, ↓reduceDIte, pairFunction_right]
    rfl

end CategoryTheory.Limits

namespace SSet

theorem isIso_sigmaToPi_walkingPair_of_isSemiadditive {X : SSet.{u}} (h : X.IsSemiadditive)
    (A B : hoFunctor.obj X) :
    letI := h.hasZeroObject; letI := h.hasBinaryProducts; letI := h.hasBinaryCoproducts
    letI := HasZeroObject.zeroMorphismsOfZeroObject (C := hoFunctor.obj X)
    letI : HasCoproduct (pairFunction A B) := inferInstanceAs (HasColimit (pair A B))
    letI : HasProduct (pairFunction A B) := inferInstanceAs (HasLimit (pair A B))
    IsIso (sigmaToPi (pairFunction A B)) := by
  let := h.hasZeroObject; let := h.hasBinaryProducts; let := h.hasBinaryCoproducts
  let := HasZeroObject.zeroMorphismsOfZeroObject (C := hoFunctor.obj X)
  let : HasCoproduct (pairFunction A B) := inferInstanceAs (HasColimit (pair A B))
  let : HasProduct (pairFunction A B) := inferInstanceAs (HasLimit (pair A B))
  rw [← coprodToProd_eq_sigmaToPi]
  exact h.isIso_coprodToProd A B

end SSet
