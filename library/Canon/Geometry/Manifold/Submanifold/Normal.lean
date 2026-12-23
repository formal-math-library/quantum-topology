import Canon.Topology.VectorBundle.Framing
import Canon.Topology.VectorBundle.Classical.Operations
import Canon.Geometry.Manifold.Transversality
import Canon.Geometry.Manifold.Orientation
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Sphere


open Bundle Set Topology
open scoped Manifold ContDiff

universe u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

noncomputable instance QuotientNormalBundle.TotalSpace.topologicalSpace [IsManifold J 1 N]
    {F' : Type*} {f : M → N} {S : ∀ x, Submodule ℝ (TangentSpace J (f x))} :
    TopologicalSpace (TotalSpace F' fun x => TangentSpace J (f x) ⧸ S x) :=
  TopologicalSpace.coinduced
    (fun p : TotalSpace F (f *ᵖ (TangentSpace J : N → Type _)) =>
      TotalSpace.mk' F' p.proj (Submodule.Quotient.mk (p := S p.proj) p.2))
    inferInstance

variable [IsManifold J 1 N]

variable (M) in
def StableTangentialFraming [IsManifold I 1 M] : Type _ :=
  Bundle.StableFraming E (TangentSpace I : M → Type _)

end Manifold

def Orientation.IsInducedOnKer {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {k m : ℕ} (L : V →ₗ[ℝ] W) (oV : Orientation ℝ V (Fin (k + m)))
    (oW : Orientation ℝ W (Fin m)) (oK : Orientation ℝ (LinearMap.ker L) (Fin k)) : Prop :=
  ∀ (bK : Module.Basis (Fin k) ℝ (LinearMap.ker L)) (bW : Module.Basis (Fin m) ℝ W)
    (bV : Module.Basis (Fin (k + m)) ℝ V), (∀ i, bV (Fin.castAdd m i) = bK i) →
    (∀ j, L (bV (Fin.natAdd k j)) = bW j) → bW.orientation = oW →
    (bK.orientation = oK ↔ bV.orientation = oV)

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] {n : ℕ}

noncomputable def FormOrientation.orientationAt (o : FormOrientation I M n) (x : M) :
    Orientation ℝ (TangentSpace I x) (Fin n) :=
  Quotient.lift (s := VolumeForm.setoid I M (n := n))
    (fun vol => rayOfNeZero ℝ (vol.toFun x) (vol.ne_zero x))
    (fun _ _ h => (ray_eq_iff _ _).2 (h x)) o

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [FiniteDimensional ℝ F]

def IsInducedPreimageOrientation {k m : ℕ} (oM : FormOrientation I M (k + m))
    (oN : FormOrientation J N m) (f : M → N) (y : N)
    (oV : ∀ x : f ⁻¹' {y}, Orientation ℝ
      (LinearMap.ker (mfderiv I J f (x : M) :
        TangentSpace I (x : M) →ₗ[ℝ] TangentSpace J (f x))) (Fin k)) :
    Prop :=
  IsRegularValue I J f y ∧ ∀ x : f ⁻¹' {y},
    Orientation.IsInducedOnKer
      (mfderiv I J f (x : M) : TangentSpace I (x : M) →ₗ[ℝ] TangentSpace J (f x))
      (oM.orientationAt (x : M)) (oN.orientationAt y) (oV x)

end Manifold
