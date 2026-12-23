import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.UnitInterval


open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Bundle
open scoped Manifold ContDiff

universe u

structure TopCat.Correspondence (X Y : TopCat.{u}) where
  apex : TopCat.{u}
  toProd : C(apex, X × Y)

namespace TopCat.Correspondence

variable {X Y W : TopCat.{u}}

def homotopyFiberProduct (Z : Correspondence X Y) (Z' : Correspondence Y W) :
    Set (Z.apex × C(unitInterval, Y) × Z'.apex) :=
  {t | t.2.1 0 = (Z.toProd t.1).2 ∧ t.2.1 1 = (Z'.toProd t.2.2).1}

def comp (Z : Correspondence X Y) (Z' : Correspondence Y W) : Correspondence X W where
  apex := TopCat.of (Z.homotopyFiberProduct Z')
  toProd := ⟨fun t => ((Z.toProd t.1.1).1, (Z'.toProd t.1.2.2).2), by fun_prop⟩

def ev (X : TopCat.{u}) : Correspondence (TopCat.of PUnit.{u + 1}) (TopCat.of (X × X)) :=
  ⟨X, ⟨fun x => (PUnit.unit, (x, x)), by fun_prop⟩⟩

def coev (X : TopCat.{u}) : Correspondence (TopCat.of (X × X)) (TopCat.of PUnit.{u + 1}) :=
  ⟨X, ⟨fun x => ((x, x), PUnit.unit), by fun_prop⟩⟩

def id (X : TopCat.{u}) : Correspondence X X :=
  ⟨X, ⟨fun x => (x, x), by fun_prop⟩⟩

def tensor {X' Y' : TopCat.{u}} (Z : Correspondence X Y) (Z' : Correspondence X' Y') :
    Correspondence (TopCat.of (X × X')) (TopCat.of (Y × Y')) :=
  ⟨TopCat.of (Z.apex × Z'.apex), ⟨fun p => (((Z.toProd p.1).1, (Z'.toProd p.2).1),
    ((Z.toProd p.1).2, (Z'.toProd p.2).2)), by fun_prop⟩⟩

def map {X' Y' : TopCat.{u}} (Z : Correspondence X Y) (f : C(X, X')) (g : C(Y, Y')) :
    Correspondence X' Y' :=
  ⟨Z.apex, (f.prodMap g).comp Z.toProd⟩

structure HomotopyEquiv (Z Z' : Correspondence X Y) where
  toHomotopyEquiv : ContinuousMap.HomotopyEquiv Z.apex Z'.apex
  homotopic_toProd : (Z'.toProd.comp toHomotopyEquiv.toFun).Homotopic Z.toProd

end TopCat.Correspondence

namespace SSet

structure Family (C : QCat.{u}) where
  space : TopCat.{u}
  localSystem : TopCat.toSSet.obj space ⟶ C.obj

variable {C : QCat.{u}}

structure Family.Hom (A B : Family C) where
  apex : TopCat.{u}
  toProd : C(apex, A.space × B.space)
  transformation : TopCat.toSSet.obj apex ⊗ Δ[1] ⟶ C.obj
  transformation_zero : ι₀ ≫ transformation =
    TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst.comp toProd)) ≫ A.localSystem
  transformation_one : ι₁ ≫ transformation =
    TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.snd.comp toProd)) ≫ B.localSystem

noncomputable def Family.tensor (μ : C.obj ⊗ C.obj ⟶ C.obj) (A B : Family C) : Family C where
  space := TopCat.of (A.space × B.space)
  localSystem := lift (TopCat.toSSet.map (TopCat.ofHom ContinuousMap.fst))
    (TopCat.toSSet.map (TopCat.ofHom ContinuousMap.snd)) ≫
      (A.localSystem ⊗ₘ B.localSystem) ≫ μ

noncomputable def Family.unit (one : C.obj _⦋0⦌) : Family C :=
  ⟨TopCat.of PUnit.{u + 1}, const one⟩

noncomputable def Family.Hom.tensor (μ : C.obj ⊗ C.obj ⟶ C.obj) {A B A' B' : Family C}
    (φ : A.Hom B) (ψ : A'.Hom B') : (Family.tensor μ A A').Hom (Family.tensor μ B B') where
  apex := TopCat.of (φ.apex × ψ.apex)
  toProd := ⟨fun p => (((φ.toProd p.1).1, (ψ.toProd p.2).1),
    ((φ.toProd p.1).2, (ψ.toProd p.2).2)), by fun_prop⟩
  transformation := lift
    ((TopCat.toSSet.map (TopCat.ofHom ContinuousMap.fst) ▷ Δ[1]) ≫ φ.transformation)
    ((TopCat.toSSet.map (TopCat.ofHom ContinuousMap.snd) ▷ Δ[1]) ≫ ψ.transformation) ≫ μ
  transformation_zero := by
    simp only [Family.tensor, comp_lift_assoc, ι₀_comp_assoc, φ.transformation_zero,
      ψ.transformation_zero, lift_map_assoc, comp_lift_assoc, ← Functor.map_comp_assoc]
    rfl
  transformation_one := by
    simp only [Family.tensor, comp_lift_assoc, ι₁_comp_assoc, φ.transformation_one,
      ψ.transformation_one, lift_map_assoc, ← Functor.map_comp_assoc]
    rfl

noncomputable def QCat.discretePoint : QCat.{u} := ⟨nerve (Discrete PUnit.{u + 1}), inferInstance⟩

abbrev Fam : Type (u + 1) := Family QCat.discretePoint.{u}

structure PointedFamily (C : QCat.{u}) extends Family C where
  basepoint : space

noncomputable def PointedFamily.eval (A : PointedFamily C) : C.obj _⦋0⦌ :=
  A.localSystem.app _ (TopCat.toSSetObj₀Equiv.symm A.basepoint)

structure PointedFamily.Hom (A B : PointedFamily C) extends Family.Hom A.toFamily B.toFamily where
  basepoint : apex
  toProd_basepoint : toProd basepoint = (A.basepoint, B.basepoint)

noncomputable def PointedFamily.evalHom {A B : PointedFamily C} (φ : A.Hom B) : C.obj _⦋1⦌ :=
  yonedaEquiv (lift (const (TopCat.toSSetObj₀Equiv.symm φ.basepoint)) (𝟙 Δ[1]) ≫
    φ.transformation)

/-- A map `p` of simplicial sets is a coCartesian fibration if it is an inner fibration (Mathlib's
`innerFibrations`: right lifting against the inner horn inclusions) and every edge of the base
starting at the image of a vertex `x` lifts to a `p`-coCartesian edge starting at `x`. The source
asks that the map of slices out of such an edge be a trivial Kan fibration, which is equivalent
(`SSet.isCocartesianFibration_iff_trivialFibrations_sliceMap`).

See more: lurie-htt p.139 ; lurie-htt p.134
Convention: the dual of HTT Definition 2.4.2.1 written out on `p` itself: the source of an edge is its face `δ 1`, and a coCartesian edge fills the horns `Λ[n, 0]`, `n ≥ 2`, that start with it, the dual of HTT Remark 2.4.1.4. -/
def IsCocartesianFibration {C D : SSet.{u}} (p : C ⟶ D) : Prop :=
  innerFibrations p ∧ ∀ (x : C _⦋0⦌) (g : D _⦋1⦌), D.δ 1 g = p.app _ x →
    ∃ f : C _⦋1⦌, C.δ 1 f = x ∧ p.app _ f = g ∧ IsCocartesianEdge p f

structure CategoricalChainComplex (n : ℕ) where
  total : Fin n → QCat.{u}
  base : Fin n → QCat.{u}
  proj : ∀ k, (total k).obj ⟶ (base k).obj
  isCocartesianFibration : ∀ k, IsCocartesianFibration (proj k)
  base_zero : ∀ h : 0 < n, trivialFibrations (toUnit (base ⟨0, h⟩).obj)
  unit : ∀ k, (base k).obj _⦋0⦌
  fiberInclusion : ∀ (k : ℕ) (h : k + 1 < n),
    (base ⟨k + 1, h⟩).obj ⟶ (total ⟨k, by omega⟩).obj
  isFiber : ∀ (k : ℕ) (h : k + 1 < n), IsPullback (fiberInclusion k h) (toUnit _)
    (proj ⟨k, by omega⟩) (SSet.const (unit ⟨k, by omega⟩))

end SSet

namespace Manifold

variable {X : Type*} [TopologicalSpace X] (n : ℕ) (V : X → Type*) [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Bundle.IsRankVectorBundle n V]

local notation "ℝᵏ" => EuclideanSpace ℝ (Fin (n - Module.finrank ℝ E))

noncomputable instance : TopologicalSpace (XStructure n V I M) :=
  .induced (fun s => (s.toFun,
    (⟨fun p => Pullback.lift (F := EuclideanSpace ℝ (Fin n)) (⇑s.toFun)
      ⟨p.proj, s.fiberEquiv p.proj p.2⟩, (Pullback.continuous_lift _ V _).comp
        s.continuous_toFun_total⟩ :
      C(TotalSpace (E × ℝᵏ) ((TangentSpace I : M → Type _) ×ᵇ Trivial M ℝᵏ),
        TotalSpace (EuclideanSpace ℝ (Fin n)) V)))) inferInstance

noncomputable def xStructureFamily : SSet.Fam :=
  ⟨TopCat.of (XStructure n V I M), SSet.const (ComposableArrows.mk₀ (Discrete.mk default))⟩

end Manifold
