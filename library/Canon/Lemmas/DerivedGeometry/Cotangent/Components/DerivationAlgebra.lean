import Canon.Lemmas.DerivedGeometry.AnimatedDG.ComponentsPresheaf
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.ShapeMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroPoints
import Mathlib.RingTheory.Derivation.Basic

/-!
# The derivation on components of a derivation of animated algebras

The components of a pair of an animated algebra and a module are the points of an ordinary pair,
and every derivation of animated algebras induces an ordinary derivation between these.

## Main results

* `DerivedGeometry.derivationsOf.exists_inducesOnComponents`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open TrivSqZeroExt (fstHom)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The presheaf of components of a vertex is that of its map. -/
theorem componentsOfVertex_eq_componentsPresheaf {C : Type} [Category.{u} C]
    (F : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) :
    componentsOfVertex F = componentsPresheaf (SSet.homOfVertex F) := by
  conv_lhs => rw [← SSet.diagramVertex_homOfVertex_eq F]
  exact componentsOfVertex_diagramVertex _

/-- The components of an animated algebra are productive. -/
theorem isProductive_algebraComponents (A : (animatedAlgebras k) _⦋0⦌) :
    PolynomialAlgebraCat.IsProductive (animatedAlgebras.components A) := by
  have h := A.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id_apply] at h
  rw [animatedAlgebras.components, componentsOfVertex_eq_componentsPresheaf]
  exact ⟨(isProductPreserving_componentsPresheaf k _ h).1,
    (isProductPreserving_componentsPresheaf k _ h).2⟩

/-- The components of a pair are productive. -/
theorem isProductive_pairComponents (X : (animatedModules k) _⦋0⦌) :
    PolynomialModuleCat.IsProductive (animatedModules.components X) := by
  have h : IsProductPreservingModule k (SSet.homOfVertex X.1) := by
    have h := X.2 (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id_apply] at h
    exact h
  rw [animatedModules.components, componentsOfVertex_eq_componentsPresheaf]
  refine ⟨InfinityCat.nonempty_unique_π₀ h.1, fun P Q => ?_⟩
  rw [componentsPresheaf_map _ (PolynomialModuleCat.inl P Q),
    componentsPresheaf_map _ (PolynomialModuleCat.inr P Q)]
  exact InfinityCat.bijective_mapπ₀_pair (h.2 P Q)

namespace derivationsOf

open PolynomialModuleCat

variable {f : (animatedAlgebraMaps k) _⦋0⦌} (d : (derivationsOf f) _⦋0⦌)

/-- A derivation of animated algebras induces an ordinary derivation on components. -/
theorem exists_inducesOnComponents :
    ∃ (A₀ B₀ M₀ : Type u) (_ : CommRing A₀) (_ : CommRing B₀) (_ : Algebra k A₀)
      (_ : Algebra k B₀) (_ : Algebra A₀ B₀) (_ : IsScalarTower k A₀ B₀) (_ : AddCommGroup M₀)
      (_ : Module B₀ M₀) (_ : Module A₀ M₀) (_ : IsScalarTower A₀ B₀ M₀)
      (D : Derivation A₀ B₀ M₀),
      ∃ a l, derivationsOf.InducesOnComponents (A₀ := A₀) (B₀ := B₀) (M₀ := M₀) d a l D := by
  obtain ⟨A₀, ⟨a⟩⟩ := PolynomialAlgebraCat.exists_iso_points
    (isProductive_algebraComponents (derivationsOf.source d))
  obtain ⟨B₀, M₀, ⟨l⟩⟩ := PolynomialModuleCat.exists_iso_points
    (isProductive_pairComponents (derivationsOf.pair d))
  let instK : Module k M₀ := Module.compHom M₀ (algebraMap k B₀)
  have : IsScalarTower k B₀ M₀ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let instOp : Module B₀ᵐᵒᵖ M₀ := Module.compHom M₀ (RingEquiv.toOpposite B₀).symm.toRingHom
  have : IsCentralScalar B₀ M₀ := ⟨fun _ _ => rfl⟩
  let β : animatedAlgebras.components (derivationsOf.source d) ⟶
      (zeroModule k).op ⋙ animatedModules.components (derivationsOf.pair d) :=
    derivations.componentsBase d.1
  let v : (zeroModule k).op ⋙ animatedModules.components (derivationsOf.pair d) ⟶
      (differentials k).op ⋙ animatedModules.components (derivationsOf.pair d) :=
    derivations.componentsValue d.1
  obtain ⟨φ₀, hφ₀⟩ := PolynomialAlgebraCat.exists_map_points
    (a.inv ≫ β ≫ Functor.whiskerLeft (zeroModule k).op l.hom ≫ zeroModulePointsIso.hom)
  obtain ⟨s, hs⟩ := PolynomialAlgebraCat.exists_map_points
    (zeroModulePointsIso.inv ≫ Functor.whiskerLeft (zeroModule k).op l.inv ≫ v ≫
      Functor.whiskerLeft (differentials k).op l.hom ≫ differentialsPointsIso.hom)
  let algA : Algebra A₀ B₀ := φ₀.toRingHom.toAlgebra
  have hAB : IsScalarTower k A₀ B₀ :=
    IsScalarTower.of_algebraMap_eq fun c => (φ₀.commutes c).symm
  let modA : Module A₀ M₀ := Module.compHom M₀ φ₀.toRingHom
  have hABM : IsScalarTower A₀ B₀ M₀ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have base : ∀ (R : PolynomialAlgebraCat k) (x : (animatedAlgebras.components
      (derivationsOf.source d)).obj (op R)),
      (l.hom.app (op ((zeroModule k).obj R)) (β.app (op R) x)).1 =
        φ₀.comp (a.hom.app (op R) x) := fun R x => by
    refine Eq.trans ?_ (hφ₀ R (a.hom.app (op R) x))
    simp [zeroModulePointsIso]
    rfl
  -- the value of the derivation, read in the points
  let z (R : PolynomialAlgebraCat k) (y : (animatedModules.components (derivationsOf.pair d)).obj
      (op ((zeroModule k).obj R))) :
      (R.Ring →ₐ[k] B₀) × (Fin R.arity → M₀) :=
    l.hom.app (op ((differentials k).obj R)) (v.app (op R) y)
  have value : ∀ R y, squareZeroPoint (z R y).1 (z R y).2 =
      s.comp (l.hom.app (op ((zeroModule k).obj R)) y).1 := fun R y => by
    refine Eq.trans ?_ (hs R (zeroModulePointsIso.hom.app (op R)
      (l.hom.app (op ((zeroModule k).obj R)) y)))
    simp [z, differentialsPointsIso]
    rfl
  have hproj : ∀ R y, (z R y).1 = (l.hom.app (op ((zeroModule k).obj R)) y).1 := fun R y => by
    have hn := ConcreteCategory.congr_hom (l.hom.naturality ((toDifferentials k).app R).op)
      (v.app (op R) y)
    have hp := ConcreteCategory.congr_hom
      (NatTrans.congr_app (derivations.componentsValue_projection d.1) (op R)) y
    refine ((AlgHom.comp_id _).symm).trans ((congrArg Prod.fst hn).symm.trans ?_)
    exact congrArg (fun t => (l.hom.app (op ((zeroModule k).obj R)) t).1) hp
  have hbase : ∀ R x i, (z R (β.app (op R) x)).2 i = 0 := fun R x i => by
    have hn := ConcreteCategory.congr_hom (l.hom.naturality ((ofDifferentials k).app R).op)
      (β.app (op R) x)
    have hp := ConcreteCategory.congr_hom
      (NatTrans.congr_app (derivations.componentsBase_componentsValue d.1) (op R)) x
    refine (congrArg (fun t => (l.hom.app (op ((differentials k).obj R)) t).2 i) hp).trans ?_
    refine (congrFun (congrArg Prod.snd hn) i).trans ?_
    let y₀ : (R.Ring →ₐ[k] B₀) × (Fin 0 → M₀) :=
      l.hom.app (op ((zeroModule k).obj R)) (β.app (op R) x)
    change (∑ j : Fin 0, y₀.1 (((ofDifferentials k).app R).matrix i j) • y₀.2 j) = 0
    exact Fin.sum_univ_zero _
  have hs₁ : ∀ b : B₀, (s b).fst = b := fun b => by
    let R : PolynomialAlgebraCat k := ⟨1⟩
    let y := l.inv.app (op ((zeroModule k).obj R))
      (((MvPolynomial.aeval fun _ : Fin 1 => b), fun i : Fin 0 => i.elim0) :
        (R.Ring →ₐ[k] B₀) × (Fin 0 → M₀))
    have hy : (l.hom.app (op ((zeroModule k).obj R)) y).1 =
        MvPolynomial.aeval fun _ : Fin 1 => b :=
      congrArg Prod.fst (ConcreteCategory.congr_hom
        (NatTrans.congr_app l.inv_hom_id (op ((zeroModule k).obj R))) _)
    have h := DFunLike.congr_fun (value R y) (MvPolynomial.X 0)
    have h₁ := congrArg TrivSqZeroExt.fst h
    rw [fst_squareZeroPoint, hproj, hy] at h₁
    have e := MvPolynomial.aeval_X (R := k) (fun _ : Fin 1 => b) 0
    exact ((congrArg (fun t => (s t).fst) e).symm.trans h₁.symm).trans e
  have hs₂ : ∀ x : A₀, (s (φ₀ x)).snd = 0 := fun x => by
    let R : PolynomialAlgebraCat k := ⟨1⟩
    let t := a.inv.app (op R) ((MvPolynomial.aeval fun _ : Fin 1 => x) : R.Ring →ₐ[k] A₀)
    have h := congrArg TrivSqZeroExt.snd
      (DFunLike.congr_fun (value R (β.app (op R) t)) (MvPolynomial.X 0))
    rw [snd_squareZeroPoint, base] at h
    simp only [hbase, smul_zero, Finset.sum_const_zero] at h
    have e : (a.hom.app (op R) t : R.Ring →ₐ[k] A₀) = MvPolynomial.aeval fun _ : Fin 1 => x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app a.inv_hom_id (op R)) _
    rw [e] at h
    exact (congrArg (fun t => (s (φ₀ t)).snd)
      (MvPolynomial.aeval_X (R := k) (fun _ : Fin 1 => x) 0)).symm.trans h.symm
  let D : Derivation A₀ B₀ M₀ :=
    { toFun := fun b => (s b).snd
      map_add' := fun x y => by simp
      map_smul' := fun x b => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hs₁]
        change φ₀ x • (s b).snd + MulOpposite.op (s b).fst • (s (φ₀ x)).snd = x • (s b).snd
        rw [hs₂, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, hs₁,
          op_smul_eq_smul] }
  refine ⟨A₀, B₀, M₀, inferInstance, inferInstance, inferInstance, inferInstance, algA, hAB,
    inferInstance, inferInstance, modA, hABM, D, a, l, fun R x => base R x, fun R y => ?_⟩
  refine Prod.ext (hproj R y) (funext fun i => ?_)
  have h := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (value R y) (MvPolynomial.X i))
  refine Eq.trans ?_ h
  exact ((congrArg TrivSqZeroExt.snd (MvPolynomial.aeval_X _ i)).trans (by simp; rfl)).symm

end derivationsOf

end DerivedGeometry
