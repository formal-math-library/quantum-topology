import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Topology.Connected.PathConnected


open CategoryTheory MonoidalCategory Topology TopologicalSpace unitInterval

noncomputable section

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace TopMfld

variable {n : ℕ}

def IsDiskUnion : ObjectProperty (TopMfld n) := fun M ↦ ∃ k : ℕ, Nonempty (M ≃ₜ Fin k × 𝔼 n)

instance : (IsDiskUnion (n := n)).IsMonoidal where
  prop_unit :=
    have : IsEmpty (𝟙_ (TopMfld n)).carrier := inferInstanceAs (IsEmpty Empty)
    ⟨0, ⟨Homeomorph.empty⟩⟩
  prop_tensor := by
    rintro M N ⟨k, ⟨e⟩⟩ ⟨l, ⟨f⟩⟩
    exact ⟨k + l, ⟨(e.sumCongr f).trans <| Homeomorph.sumProdDistrib.symm.trans <|
      finSumFinEquiv.toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl _)⟩⟩

def isotopyEquivalence : MorphismProperty (TopMfld n) := fun M N f ↦
  ∃ g : N ⟶ M, Joined (f ≫ g) (𝟙 M) ∧ Joined (g ≫ f) (𝟙 N)

end TopMfld

namespace TopDisk

variable {n : ℕ}

abbrev Over (M : TopMfld n) : Type 1 := CostructuredArrow TopMfld.IsDiskUnion.ι M

end TopDisk

namespace TopMfld

variable {n : ℕ}

structure DiskOverMap {k : ℕ} [NeZero k] (M : TopMfld n) (N : TopMfldBd k) (f : C(M, N)) where
  source : TopDisk.Over M
  target : Opens N
  target_isDiskUnion : ∃ a b : ℕ, Nonempty (target ≃ₜ (Fin a × 𝔼 k) ⊕ Fin b × EuclideanHalfSpace k)
  isotopy : C(I, source.left.obj ⟶ M)
  isotopy_zero : isotopy 0 = source.hom
  isotopy_one : ∀ x, f (isotopy 1 x) ∈ target

end TopMfld

namespace Pointed

def active : MorphismProperty Pointed.{u} := fun X Y f ↦ Hom.toFun f ⁻¹' {Y.point} = {X.point}

def inert : MorphismProperty Pointed.{u} := fun _X Y f ↦ ∀ y, y ≠ Y.point → ∃! x, Hom.toFun f x = y

def inertOver {O : Type*} [Category O] (p : O ⥤ Pointed.{u}) : MorphismProperty O :=
  fun _ _ φ ↦ inert (p.map φ) ∧ p.IsStronglyCocartesian (p.map φ) φ

end Pointed
