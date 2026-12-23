import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis
import Canon.CategoryTheory.Presentable.DGCategory
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Topology.Algebra.Constructions


open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Bundle Topology
open scoped Manifold ContDiff

namespace SSet

def IsSifted.{u} (K : SSet.{u}) : Prop :=
  K.Quasicategory ∧ Nonempty (K _⦋0⦌) ∧ IsFinal (lift (𝟙 K) (𝟙 K))

end SSet

namespace EuclideanSpace

abbrev unitDisk (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1

def IsRectilinearEmbedding {n : ℕ} (f : unitDisk n → unitDisk n) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ v : EuclideanSpace ℝ (Fin n),
    ∀ x, (f x : EuclideanSpace ℝ (Fin n)) = c • (x : EuclideanSpace ℝ (Fin n)) + v

end EuclideanSpace

def RectilinearDisks (_n : ℕ) : Type := ℕ

namespace RectilinearDisks

variable {n : ℕ}

abbrev Space (n k : ℕ) : Type := Fin k × EuclideanSpace.unitDisk n

def Hom (n k l : ℕ) : Type :=
  {f : Space n k → Space n l // IsOpenEmbedding f ∧ ∀ i, ∃ (j : _)
    (g : EuclideanSpace.unitDisk n → EuclideanSpace.unitDisk n),
      EuclideanSpace.IsRectilinearEmbedding g ∧ ∀ x, f (i, x) = (j, g x)}

instance (k l : ℕ) : TopologicalSpace (Hom n k l) :=
  .induced (fun f => (⟨f.1, f.2.1.continuous⟩ : C(Space n k, Space n l))) inferInstance

def Hom.id (k : ℕ) : Hom n k k :=
  ⟨_root_.id, .id, fun i => ⟨i, _root_.id, ⟨1, by norm_num, 0, fun x => by
    simp only [id_eq, one_smul, add_zero]⟩, fun _ => rfl⟩⟩

def Hom.comp {k l m : ℕ} (f : Hom n k l) (g : Hom n l m) : Hom n k m :=
  ⟨g.1 ∘ f.1, g.2.1.comp f.2.1, fun i => by
    obtain ⟨j, g₁, ⟨c₁, hc₁, v₁, h₁⟩, e₁⟩ := f.2.2 i
    obtain ⟨j', g₂, ⟨c₂, hc₂, v₂, h₂⟩, e₂⟩ := g.2.2 j
    refine ⟨j', g₂ ∘ g₁, ⟨c₂ * c₁, by positivity, c₂ • v₁ + v₂, fun x => ?_⟩, fun x => ?_⟩
    · simp only [Function.comp_apply, h₂, h₁, smul_add, smul_smul, add_assoc]
    · simp only [Function.comp_apply, e₁, e₂]⟩

instance : Category (RectilinearDisks n) where
  Hom k l := Hom n k l
  id k := Hom.id k
  comp f g := Hom.comp f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end RectilinearDisks

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

variable (n I M) in
abbrev Framing : Type _ := XStructure n (Trivial Unit ℝⁿ) I M

variable (n) in
def unitDiskOpens : TopologicalSpace.Opens ℝⁿ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

structure FramedDiskEmbedding (φ : Framing n I M) (k : ℕ) where
  toFun : Fin k → unitDiskOpens n → M
  contMDiff (i : Fin k) : ContMDiff 𝓘(ℝ, ℝⁿ) I ∞ (toFun i)
  isOpenEmbedding : IsOpenEmbedding fun p : Fin k × unitDiskOpens n => toFun p.1 p.2
  homotopy : C(unitInterval × (Fin k × unitDiskOpens n), (ℝⁿ →L[ℝ] ℝⁿ)ˣ)
  homotopy_zero (p : Fin k × unitDiskOpens n) : homotopy (0, p) = 1
  homotopy_one (p : Fin k × unitDiskOpens n) :
    (((homotopy (1, p) : ℝⁿ →L[ℝ] ℝⁿ)) : ℝⁿ →ₗ[ℝ] ℝⁿ) =
      (φ.fiberEquiv (toFun p.1 p.2)).toLinearMap ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ
        (mfderiv 𝓘(ℝ, ℝⁿ) I (toFun p.1) p.2).toLinearMap

noncomputable instance (φ : Framing n I M) (k : ℕ) :
    TopologicalSpace (FramedDiskEmbedding φ k) :=
  .induced (fun η => ((⟨_, η.isOpenEmbedding.continuous⟩ : C(Fin k × unitDiskOpens n, M)),
    η.homotopy)) inferInstance

def FramedDisks (φ : Framing n I M) : Type _ := Σ k : ℕ, FramedDiskEmbedding φ k

def FramedDisks.forget {φ : Framing n I M} (X : FramedDisks φ) : RectilinearDisks n := X.1

end Manifold
