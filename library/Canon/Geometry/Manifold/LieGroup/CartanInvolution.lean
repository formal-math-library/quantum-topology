import Canon.Geometry.Manifold.Hermitian.Basic
import Canon.RepresentationTheory.Lie.GKModule
import Canon.AlgebraicGeometry.Group.Reductive.Simple
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Complex.Module


open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]

def IsOneParameterSubgroup (φ : ℝ → G) : Prop :=
  (∀ s t, φ (s + t) = φ s * φ t) ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ φ

variable (G) in
open Classical in
def exp (v : E) : G :=
  if h : ∃ φ : ℝ → G, IsOneParameterSubgroup I φ ∧ mfderiv 𝓘(ℝ, ℝ) I φ 0 (1 : ℝ) = v then
    h.choose 1
  else 1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def lieDerivative (π : G →* (V →L[ℂ] V)) (X : E) (φ : V) : V :=
  deriv (fun t : ℝ => π (exp I G (t • X)) φ) 0

def contDiffVectors (π : G →* (V →L[ℂ] V)) : ℕ → Submodule ℂ V
  | 0 => ⊤
  | k + 1 =>
    { carrier := {φ | φ ∈ contDiffVectors π k ∧ ∀ X : E, ∃ ψ ∈ contDiffVectors π k,
        HasDerivAt (fun t : ℝ => π (exp I G (t • X)) φ) ψ 0}
      zero_mem' := ⟨zero_mem _, fun X => ⟨0, zero_mem _, by
        simp only [map_zero]
        exact hasDerivAt_const _ _⟩⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun X => by
        obtain ⟨ψa, hψa, ha'⟩ := ha.2 X
        obtain ⟨ψb, hψb, hb'⟩ := hb.2 X
        have hf : (fun t : ℝ => π (exp I G (t • X)) (a + b)) =
            fun t : ℝ => π (exp I G (t • X)) a + π (exp I G (t • X)) b :=
          funext fun t => map_add _ a b
        exact ⟨ψa + ψb, add_mem hψa hψb, hf ▸ ha'.add hb'⟩⟩
      smul_mem' := fun c a ha => ⟨Submodule.smul_mem _ c ha.1, fun X => by
        obtain ⟨ψ, hψ, ha'⟩ := ha.2 X
        have hf : (fun t : ℝ => π (exp I G (t • X)) (c • a)) =
            fun t : ℝ => c • π (exp I G (t • X)) a :=
          funext fun t => map_smul _ c a
        exact ⟨c • ψ, Submodule.smul_mem _ c hψ, hf ▸ ha'.const_smul c⟩⟩ }

def smoothVectors (π : G →* (V →L[ℂ] V)) : Submodule ℂ V :=
  ⨅ k, contDiffVectors I π k

end LieGroup

namespace Representation

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]

def IsLocallyFiniteOn (ρ : Representation k G V) (H : Subgroup G) : Prop :=
  ∀ v : V, ∃ W : Submodule k V, Module.Finite k W ∧ v ∈ W ∧ ∀ h ∈ H, ∀ w ∈ W, ρ h w ∈ W

end Representation

namespace AlgebraicGeometry.AffineGroupScheme

variable (G : CommAlgCat.{0} ℝ ⥤ GrpCat.{0})

def complexCoordinates (g : valueGroup G ℂ) :
    ((G ⋙ forget GrpCat) ⟶ forget (CommAlgCat.{0} ℝ)) → ℂ :=
  fun f => f.app (CommAlgCat.of ℝ ℂ) g

def twistedRealPoints (θ : G ⟶ G) : Subgroup (valueGroup G ℂ) :=
  MonoidHom.eqLocus (G.map (CommAlgCat.ofHom (Complex.conjAe : ℂ →ₐ[ℝ] ℂ))).hom
    (θ.app (CommAlgCat.of ℝ ℂ)).hom

def IsCartanInvolution (θ : G ⟶ G) : Prop :=
  θ ≫ θ = 𝟙 G ∧ IsCompact (complexCoordinates G '' (twistedRealPoints G θ : Set (valueGroup G ℂ)))

end AlgebraicGeometry.AffineGroupScheme
