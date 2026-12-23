/-
Goldman's product formula for the Poisson brackets of trace functions of `GL(n)`.
-/
import Canon.Goldman.CupPairing
import Canon.Goldman.Differential
import Canon.Goldman.LoopBracket
import Canon.Goldman.RealCharacter
import Canon.FundamentalGroup.FreeLoop
import Canon.LinearAlgebra.BilinearForm.PoissonBracket
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Goldman's product formula

The Poisson bracket of a symplectic form is `{F, H} = dF (X_H)` with `Ω (X_H, ·) = dH`.  On the
set of classes of representations with smallest centraliser the tangent space at a class is the
first cohomology, so the formula is stated at each such representation, with the differential of
a trace function computed along curves of representations.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Quaternion
open groupCohomology

noncomputable section

namespace Goldman

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- **Goldman's product formula.**  Let `S` be a closed connected oriented surface with
fundamental group `π` and let `G` be `GL(n, K)` for `K` the reals, the complex numbers or the
quaternions, a real Lie group with the form `B(X, Y) = tr_ℝ (X Y)` and the function
`f(A) = tr_ℝ A`.  Let `φ` be a representation whose centraliser has the dimension of the centre
of `G`, and write `H` for `H¹(π; 𝔤_φ)`.

* Every cocycle is the velocity of a smooth curve of representations through `φ`, and every such
  velocity is a cocycle.
* There is a nondegenerate alternating form `Ω` on `H` with `Ω [u] [v] = ⟨B_* (u ∪ v), [S]⟩`.
* Every function `ψ ↦ f (ψ γ)` has a differential at `φ`, a functional on `H`.
* For closed curves `α`, `β` in general position, the Poisson bracket of their functions at `φ`,
  taken with their differentials and `Ω`, is `∑_p ε(p) f (φ (α_p β_p))`.

Catalogue: qt-thm-w-goldman-s-product-formula-for-poisson-brackets-o
Convention: stated pointwise: at a class `φ` of the manifold, tangent space `H¹`; `π` multiplies the first loop first; the bracket is `{F, H} = dF (X_H)` with `Ω (X_H, ·) = dH`; the dimension of a centraliser in `G` is that of the algebra of matrices commuting with the image, whose invertible elements it is.
First proved or stated (we believe): Goldman (1986), Invariant functions on Lie groups and Hamiltonian flows of surface group representations. -/
theorem poissonBracket_realCharacter
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (oS : Manifold.Orientation (𝓡 2) S) (x : S)
    {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    [CompleteSpace K]
    (hK : Nonempty (K ≃ₐ[ℝ] ℝ) ∨ Nonempty (K ≃ₐ[ℝ] ℂ) ∨ Nonempty (K ≃ₐ[ℝ] ℍ[ℝ])) (n : ℕ)
    (φ : (FundamentalGroup S x)ᵐᵒᵖ →* (Matrix (Fin n) (Fin n) K)ˣ)
    (hφ : Module.finrank ℝ (Subalgebra.centralizer ℝ
        (Set.range fun γ => (φ γ : Matrix (Fin n) (Fin n) K))) =
      Module.finrank ℝ (Subalgebra.center ℝ (Matrix (Fin n) (Fin n) K))) :
    let I := 𝓘(ℝ, Matrix (Fin n) (Fin n) K)
    let A := Rep.of ((LieGroup.adRepresentation I (Matrix (Fin n) (Fin n) K)ˣ).comp φ)
    let f := fun (γ : (FundamentalGroup S x)ᵐᵒᵖ)
        (ψ : (FundamentalGroup S x)ᵐᵒᵖ →* (Matrix (Fin n) (Fin n) K)ˣ) =>
      realCharacter (ψ γ : Matrix (Fin n) (Fin n) K)
    (∀ u : cocycles₁ A, ∃ c, IsSmoothCurve I c ∧ c 0 = φ ∧ ∀ δ, u δ = velocity I c δ) ∧
    (∀ c, IsSmoothCurve I c → c 0 = φ → ∃ u : cocycles₁ A, ∀ δ, u δ = velocity I c δ) ∧
    (∀ γ, ∃ L : H1 A →ₗ[ℝ] ℝ, IsDifferentialAt I φ (f γ) L) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∃ Ω : LinearMap.BilinForm ℝ (H1 A), Ω.IsAlt ∧ Ω.Nondegenerate ∧
      (∀ c, IsFundamentalGroupCycle oS x c → ∀ u v : cocycles₁ A,
        Ω (H1π A u) (H1π A v) = cupPairing I (realTraceForm K (Fin n)) φ c u v) ∧
      ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, MeetsInGeneralPosition α β →
        ∀ γα γβ : (FundamentalGroup S x)ᵐᵒᵖ,
          FundamentalGroup.RepresentsLoop γα.unop ⟨α, α.contMDiff.continuous⟩ →
          FundamentalGroup.RepresentsLoop γβ.unop ⟨β, β.contMDiff.continuous⟩ →
          ∀ g : {st : Circle × Circle // α st.1 = β st.2} → (FundamentalGroup S x)ᵐᵒᵖ,
            (∀ st, FundamentalGroup.RepresentsLoop (g st).unop
              (productLoop α β st.1.1 st.1.2 st.2)) →
            ∀ Lα Lβ : H1 A →ₗ[ℝ] ℝ,
              IsDifferentialAt I φ (f γα) Lα → IsDifferentialAt I φ (f γβ) Lβ →
              LinearMap.BilinForm.IsPoissonBracket Ω Lα Lβ
                (∑ᶠ st, (intersectionSign oS α β st.1.1 st.1.2 : ℝ) * f (g st) φ) :=
  sorry

end Goldman
