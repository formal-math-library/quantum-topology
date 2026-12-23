import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Ray
import Mathlib.Algebra.Algebra.Bilinear


open Set
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

structure VolumeForm [FiniteDimensional ℝ E] (n : ℕ) where
  toFun : ∀ x : M, TangentSpace I x [⋀^Fin n]→ₗ[ℝ] ℝ
  finrank_eq : Module.finrank ℝ E = n
  ne_zero : ∀ x, toFun x ≠ 0
  contMDiffOn_coord : ∀ (x₀ : M) (v : Fin n → E), ContMDiffOn I 𝓘(ℝ) ∞
    (fun x ↦ toFun x fun i ↦ tangentCoordChange I x₀ x x (v i)) (chartAt H x₀).source

variable [FiniteDimensional ℝ E] {n : ℕ}

instance VolumeForm.setoid : Setoid (VolumeForm I M n) where
  r a b := ∀ x, SameRay ℝ (a.toFun x) (b.toFun x)
  iseqv := ⟨fun _ _ ↦ SameRay.refl _, fun h x ↦ (h x).symm,
    @fun _ b _ h h' x ↦ (h x).trans (h' x) fun h0 ↦ (b.ne_zero x h0).elim⟩

def FormOrientation (n : ℕ) : Type _ := Quotient (VolumeForm.setoid I M (n := n))

variable {I M} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
  [TopologicalSpace G] (J : ModelWithCorners ℝ F G) {N : Type*} [TopologicalSpace N]
  [ChartedSpace G N] [IsManifold J ∞ N]

variable (I) in
structure NormalForm [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (f : M → N)
    (k : ℕ) where
  toFun : ∀ p : M, TangentSpace J (f p) [⋀^Fin k]→ₗ[ℝ] ℝ
  finrank_add : Module.finrank ℝ E + k = Module.finrank ℝ F
  injective_mfderiv : ∀ p, Function.Injective (mfderiv I J f p)
  ne_zero : ∀ p, toFun p ≠ 0
  eq_zero_of_mem : ∀ p (w : Fin k → TangentSpace J (f p)) (j : Fin k),
    w j ∈ LinearMap.range (mfderiv I J f p : TangentSpace I p →ₗ[ℝ] TangentSpace J (f p)) →
      toFun p w = 0
  contMDiffOn_coord : ∀ (p₀ : M) (v : Fin k → F), ContMDiffOn I 𝓘(ℝ) ∞
    (fun p ↦ toFun p fun i ↦ tangentCoordChange J (f p₀) (f p) (f p) (v i))
    (f ⁻¹' (chartAt G (f p₀)).source)

variable {J} [FiniteDimensional ℝ F] {f : M → N} {k : ℕ}

instance NormalForm.setoid : Setoid (NormalForm I J f k) where
  r a b := ∀ p, SameRay ℝ (a.toFun p) (b.toFun p)
  iseqv := ⟨fun _ _ ↦ SameRay.refl _, fun h x ↦ (h x).symm,
    @fun _ b _ h h' x ↦ (h x).trans (h' x) fun h0 ↦ (b.ne_zero x h0).elim⟩

variable (I J f k) in
def Coorientation : Type _ := Quotient (NormalForm.setoid (I := I) (J := J) (f := f) (k := k))

def NormalForm.IsCoorientationOf {m : ℕ} (η : NormalForm I J f k)
    (ωM : VolumeForm I M n) (ωN : VolumeForm J N m) (h : n + k = m) : Prop :=
  ∀ p, ∃ c : ℝ, 0 < c ∧ ∀ (v : Fin n → TangentSpace I p) (w : Fin k → TangentSpace J (f p)),
    ωM.toFun p v * η.toFun p w =
      c * ωN.toFun (f p) fun j ↦
        Fin.append (fun i ↦ mfderiv I J f p (v i)) w (Fin.cast h.symm j)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P]

noncomputable def NormalForm.pullback (η : NormalForm I J f k) (π : P → N)
    (z : {z : P × M // π z.1 = f z.2}) : TangentSpace K z.1.1 [⋀^Fin k]→ₗ[ℝ] ℝ :=
  (η.toFun z.1.2).compLinearMap
    (ContinuousLinearMap.toLinearMap (@id (E' →L[ℝ] F) (mfderiv K J π z.1.1)))

noncomputable def NormalForm.transverseInter {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold K ∞ M'] [FiniteDimensional ℝ E'] {f' : M' → N} {k' : ℕ}
    (η : NormalForm I J f k) (η' : NormalForm K J f' k') (z : {z : M × M' // f z.1 = f' z.2}) :
    TangentSpace J (f z.1.1) [⋀^Fin (k + k')]→ₗ[ℝ] ℝ :=
  ((LinearMap.mul' ℝ ℝ).compAlternatingMap ((η.toFun z.1.1 : F [⋀^Fin k]→ₗ[ℝ] ℝ).domCoprod
    (η'.toFun z.1.2 : F [⋀^Fin k']→ₗ[ℝ] ℝ))).domDomCongr finSumFinEquiv

variable (K I) in
structure VerticalForm [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {X : Type*}
    [TopologicalSpace X] [ChartedSpace H' X] [IsManifold K ∞ X] (π : X → M) (m : ℕ) where
  toFun : ∀ x : X, TangentSpace K x [⋀^Fin m]→ₗ[ℝ] ℝ
  finrank_add : Module.finrank ℝ E + m = Module.finrank ℝ E'
  contMDiff : ContMDiff K I ∞ π
  surjective_mfderiv : ∀ x, Function.Surjective (mfderiv K I π x)
  ne_zero_ker : ∀ x, ∃ v : Fin m → TangentSpace K x,
    (∀ i, v i ∈ LinearMap.ker (mfderiv K I π x : TangentSpace K x →ₗ[ℝ] TangentSpace I (π x))) ∧
      toFun x v ≠ 0
  contMDiffOn_coord : ∀ (x₀ : X) (v : Fin m → E'), ContMDiffOn K 𝓘(ℝ) ∞
    (fun x ↦ toFun x fun i ↦ tangentCoordChange K x₀ x x (v i)) (chartAt H' x₀).source

noncomputable def VolumeForm.totalSpaceForm [FiniteDimensional ℝ E'] {X : Type*}
    [TopologicalSpace X] [ChartedSpace H' X] [IsManifold K ∞ X] {m : ℕ} (ωB : VolumeForm I M n)
    (π : X → M) (ν : VerticalForm I K π m) (x : X) :
    TangentSpace K x [⋀^Fin (n + m)]→ₗ[ℝ] ℝ :=
  ((LinearMap.mul' ℝ ℝ).compAlternatingMap
    (((ωB.toFun (π x)).compLinearMap
      (ContinuousLinearMap.toLinearMap (@id (E' →L[ℝ] E) (mfderiv K I π x)))).domCoprod
      (ν.toFun x : E' [⋀^Fin m]→ₗ[ℝ] ℝ))).domDomCongr finSumFinEquiv

end Manifold
