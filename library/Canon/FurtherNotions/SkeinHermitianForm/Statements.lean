/-
The Hermitian form of the SO(3) theory on the space of a Heegaard splitting, by surgery and by
gluing.
-/
import Canon.Bordism.SphereTimesCircle
import Canon.Clasper.FramedSurgery
import Canon.WRT.SkeinHermitianForm
import Canon.WRT.SkeinHermitianForm.GluingForm
import Canon.WRT.SkeinHermitianForm.MeridianLink

/-!
# The Hermitian form of the `SO(3)` theory is the form by gluing

The condition `WRT.IsBHMVHermitianForm` reads the Hermitian form on the space of a Heegaard
splitting in the 3-sphere, with meridians coloured by the Kirby colour.  It is the form that pairs
two links of the handlebody `H` to the invariant of the closed manifold `H ∪ -H` with these links.
-/

open scoped Manifold ContDiff
open BordismB Metric Skein WRT

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- **The Hermitian form of the `SO(3)` theory is the form by gluing.**  Let `s` be a Heegaard
splitting `S³ = H ∪_Σ H'` of genus `g` and `c` the collar of `Σ` in `H`, the half in `H` of the
bicollar that belongs to `s`.  Let `p ≥ 3` be odd, `A` a primitive `2p`-th root of unity and
`D = √p / |A² - A⁻²|`.

* The invariant `τ` with the global dimension `D` has exactly one value on every closed connected
  oriented 3-manifold with a framed link in it.  The value is `1 / D` on `S³` and `1` on `S² × S¹`.
* The handlebody `H` has a double `N = H ∪_Σ -H`.
* Let the framed link `L` be a system of meridians of `H` with the framing of `Σ`.  Its linking
  matrix is zero.  Let `L₁` be a framed link in `H` off the collar and `L₂` a framed link in
  `Σ × ℝ`.  Then surgery on the 3-sphere along `L` gives `N`, by a map `φ` that carries `L₁`
  together with the copy in the collar of the image of `L₂` under `(x, t) ↦ (x, -t)` onto `L₁` in
  `H` together with the copy of `L₂` in the collar of `Σ` in `-H`.
* There is exactly one Hermitian form by gluing, `⟨[L₁], [L₂]⟩ = τ(N, L₁ ∪ L̄₂)`, on the space of
  the splitting, and it is the only form that meets the condition `WRT.IsBHMVHermitianForm`.
* With the constant `η = (A² - A⁻²) / (i √p)` of Blanchet, Habegger, Masbaum and Vogel in the place
  of `1 / D` the form is multiplied by `(sign η) ^ (g + 1)`.

Catalogue: qt-thm-w-std-bridge-2-28-is-bhmvhermitian-form
First proved or stated (we believe): This library. -/
theorem isBHMVHermitianForm_iff_isGluingForm (s : HeegaardSplitting oF g) {c : F × ℝ → s.lower}
    (hc : ∀ x t, (c (x, t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      s.bicollar (x, -1 / (1 + Real.exp t)))
    {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * p)) {D : ℝ}
    (hD : D = √p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) {η : ℂ}
    (hη : η = ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) / (Complex.I * √p)) :
    ((∀ (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
        (K : FramedLink (𝓡 3) M.carrier),
          ∃! z, IsSurgeryValue p A D M.carrier M.orientation K z) ∧
      IsSurgeryValue p A D _ (Manifold.sphereOrientation 3) ∅ (1 / D) ∧
      ∀ M : ClosedOrientedManifold 3, M.IsSphereTimesCircle →
        IsSurgeryValue p A D M.carrier M.orientation ∅ 1) ∧
    (∃ N i₁ i₂, IsHandlebodyDouble s N i₁ i₂) ∧
    (∀ L, IsMeridianLink s L → L.toLink.linkingMatrix L.framing = 0 ∧
      ∀ N i₁ i₂, IsHandlebodyDouble s N i₁ i₂ →
        ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
          Disjoint (L₁ : Set s.lower) (Set.range c) →
            ∃ (T : Knot.Tube L.toLink) (φ : _ → N.carrier) (ν : Fin g → ℝ × ℂ → N.carrier),
              L.IsFramedBy T ∧
              Clasper.IsFramedSurgery s.orientation (fun i => T i) N.orientation φ ν ∧
              φ '' (Subtype.val '' ((L₁ : Set s.lower) ∪
                  c '' (Prod.map id Neg.neg '' (L₂ : Set (F × ℝ))))) =
                i₁ '' (Subtype.val '' (L₁ : Set s.lower)) ∪
                  i₂ '' (Subtype.val '' (c '' (L₂ : Set (F × ℝ))))) ∧
    (∃! B, IsGluingForm s p A D B) ∧
    (∀ B, IsBHMVHermitianForm s p A B ↔ IsGluingForm s p A D B) ∧
    ∀ B, IsGluingForm s p A D B ↔
      IsGluingForm s p A η⁻¹ (((Real.sign η.re ^ (g + 1) : ℝ) : ℂ) • B) := sorry

end ComparisonTheorems.SkeinHermitianForm
