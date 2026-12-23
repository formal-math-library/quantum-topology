import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.Covering.Basic
import Mathlib.LinearAlgebra.Orientation
import Canon.Topology.VectorBundle.Framing
import Canon.CategoryTheory.Monoidal.TwistedCenter

universe u v

open Bundle Manifold CategoryTheory MonoidalCategory

structure Manifold.DFraming {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (D : ℕ) where
  finrank_le : Module.finrank ℝ E ≤ D
  toFraming : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin (D - Module.finrank ℝ E)) × E)
    (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - Module.finrank ℝ E))) ×ᵇ TangentSpace I)

structure Manifold.RSpinStructure {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H) (M : Type u) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (r : ℕ) where
  orientation : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin 2)
  exists_frame : ∀ x₀ : M, ∃ U ∈ nhds x₀, ∃ v : Fin 2 → M → TangentBundle I M,
    (∀ k, ContinuousOn (v k) U) ∧ ∀ x ∈ U, ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace I x),
      (∀ k, (v k x).proj = x ∧ b k = (v k x).2) ∧ b.orientation = orientation x
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  proj : carrier → {v : TangentBundle I M // v.2 ≠ 0}
  isCoveringMap : IsCoveringMap proj
  encard_preimage : ∀ v, (proj ⁻¹' {v}).encard = r
  isConnected_preimage_fiber : ∀ x : M, IsConnected (proj ⁻¹' {v | v.1.proj = x})

attribute [instance] Manifold.RSpinStructure.topologicalSpace

structure Manifold.RSpinStructure.Iso {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {M : Type u} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {r : ℕ} (s t : Manifold.RSpinStructure I M r) where
  orientation_eq : s.orientation = t.orientation
  toHomeomorph : s.carrier ≃ₜ t.carrier
  proj_comp : t.proj ∘ toHomeomorph = s.proj

def Bordism.handle (m k : ℕ) : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m - k))) :=
  Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1

def Bordism.handleIncoming (m k : ℕ) :
    Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m - k))) :=
  Metric.sphere 0 1 ×ˢ Metric.closedBall 0 1

def Bordism.handleOutgoing (m k : ℕ) :
    Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m - k))) :=
  Metric.closedBall 0 1 ×ˢ Metric.sphere 0 1

abbrev Bordism.saddle := Bordism.handle 2 1

abbrev Bordism.oneHandle := Bordism.handle 3 1

abbrev Bordism.twoHandle := Bordism.handle 3 2

namespace CategoryTheory

variable {T : Type u} [Category.{v} T] [MonoidalCategory T]

def framedCircleTwist (S : T ≌ T) : ℤ → T ⥤ T
  | Int.ofNat m => S.inverse.monoidalPow m
  | Int.negSucc m => S.functor.monoidalPow (m + 1)

instance framedCircleTwist.monoidal (S : T ≌ T) [S.functor.Monoidal] [S.inverse.Monoidal]
    [S.IsMonoidal] : ∀ n, (framedCircleTwist S n).Monoidal
  | Int.ofNat m => inferInstanceAs (S.inverse.monoidalPow m).Monoidal
  | Int.negSucc m => inferInstanceAs (S.functor.monoidalPow (m + 1)).Monoidal

def framedCircleCategory (S : T ≌ T) [S.functor.Monoidal] [S.inverse.Monoidal] [S.IsMonoidal]
    (n : ℤ) : Type (max u v) :=
  TwistedCenter (framedCircleTwist S n)

instance (S : T ≌ T) [S.functor.Monoidal] [S.inverse.Monoidal] [S.IsMonoidal] (n : ℤ) :
    Category (framedCircleCategory S n) :=
  inferInstanceAs (Category (TwistedCenter _))

end CategoryTheory
