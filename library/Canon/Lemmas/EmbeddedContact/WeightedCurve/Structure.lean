/-
Almost complex structures on the product of a contact three-manifold with the line.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Basic

/-!
# Tamed structures

An almost complex structure on the product of the line with a contact manifold need not preserve
the kernel of the contact form `α`. For estimates it is enough that it takes the direction of the
line to the Reeb field and that `dα` is positive on all other complex lines. For the structure of a
symplectisation the curves and currents below are the usual ones.

## Main definitions

* `EmbeddedContact.IsTamedStructure α X`: these structures.
* `EmbeddedContact.Parametrisation.IsTamedCurve α X`: holomorphic curves with ends at closed orbits.
* `EmbeddedContact.IsTamedCurrent α X p m 𝒞`: the current `𝒞` of such curves goes from the orbit set
  `p` to the orbit set `m`.
-/

universe u

open scoped Manifold ContDiff
open Set FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (X : M → ℝ × Space →L[ℝ] ℝ × Space)

/-- The structure `X` of the product with the line takes the direction of the line to the Reeb field
of `α`, and `dα` is positive on the complex lines that do not contain this field. -/
structure IsTamedStructure : Prop extends IsInvariantStructure X where
  apply_height (x : M) : (X x (1, 0)).1 = 0 ∧ Manifold3.IsReebVector α x (X x (1, 0)).2
  extDeriv_pos (x : M) (w : ℝ × Space) (hw : ∀ c : ℝ, w.2 ≠ c • (X x (1, 0)).2) :
    0 < Manifold.extDeriv (𝓡 3) α x ![w.2, (X x w).2]

/-- The map is a holomorphic curve for the structure `X`: the surface is a connected compact Riemann
surface, the map is smooth and holomorphic off the punctures, which are ends at covers of closed
orbits, and it is somewhere injective. -/
def Parametrisation.IsTamedCurve (u : Parametrisation M) : Prop :=
  CompactSpace u.Domain ∧ T2Space u.Domain ∧ ConnectedSpace u.Domain ∧
    IsManifold 𝓘(ℂ) ω u.Domain ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior ∧
    (∀ z ∈ u.interior, ∀ h,
      curveDeriv u z (Complex.I * h) = X (u.map z).2 (curveDeriv u z h)) ∧
    (∀ p ∈ u.punctures, ∃ σ C k, u.IsEnd α p σ C k) ∧
    ∃ z ∈ u.interior, (∀ z' ∈ u.interior, u.map z' = u.map z → z' = z) ∧ curveDeriv u z ≠ 0

/-- Each subset in the support of `𝒞` is the image of a holomorphic curve for the structure `X`, and
the ends of these curves, with the multiplicities, add up to the orbit sets `p` at plus infinity and
`m` at minus infinity. -/
def IsTamedCurrent (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ) : Prop :=
  ∃ (u : ↥𝒞.support → Parametrisation M) (P N : ↥𝒞.support → (Set M →₀ ℕ)),
    (∀ k, (u k).IsTamedCurve α X ∧ (u k).image = (k : Set (ℝ × M)) ∧
      (u k).HasEnds α (P k) (N k)) ∧
    p = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • P k ∧
    m = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • N k

end EmbeddedContact
