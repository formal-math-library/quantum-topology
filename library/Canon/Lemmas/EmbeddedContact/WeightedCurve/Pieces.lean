/-
Holomorphic currents in a symplectisation, cut into pieces of the plane.
-/
import Canon.Lemmas.EmbeddedContact.Index.Homotopy
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCurve
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Thick

/-!
# Holomorphic currents in pieces

The curves of a holomorphic current are cut into finitely many pieces, each in one chart of the
surface. Integrals over the current are sums of integrals over parts of the plane.

## Main definitions

* `EmbeddedContact.IsChartPartition c A`: a partition of a surface into parts of charts.
* `EmbeddedContact.tamingForm α a b`: the two-form `a ds ∧ α + b dα`.
* `EmbeddedContact.IsIntersectionCount α u c`: the function `c` counts intersections of discs with
  the curve `u`.
* `EmbeddedContact.IsCurrentCount α X 𝒞 c`: the same for a current.
* `EmbeddedContact.IsTiledCurrent α X p m S c d A φ`: a current in pieces.
* `EmbeddedContact.inBox`, `boxVector`, `boxMeasure`: the pieces in coordinates.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Function Metric MeasureTheory FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

/-- The sets `A j` form a partition of the surface, and each of them lies in a compact part of the
chart at `c j`. -/
structure IsChartPartition {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {N : ℕ}
    (c : Fin N → S) (A : Fin N → Set S) : Prop where
  existsUnique_mem (x : S) : ∃! j, x ∈ A j
  exists_isCompact (j : Fin N) : ∃ K, IsCompact K ∧ A j ⊆ K ∧ K ⊆ (chartAt ℂ (c j)).source
  measurableSet (j : Fin N) : MeasurableSet (chartAt ℂ (c j) '' A j)

/-- The density of the two-form `df ∧ dg` on the plane. -/
def planeJacobian (f g : ℂ → ℝ) (ζ : ℂ) : ℝ :=
  fderiv ℝ f ζ 1 * fderiv ℝ g ζ Complex.I - fderiv ℝ f ζ Complex.I * fderiv ℝ g ζ 1

variable {M : Type u} {N : ℕ} (d : Fin N → ℕ) (A : Fin N → Set ℂ) (φ : Fin N → ℂ → ℝ × M)

/-- The integral over the pieces `φ j` on `A j`, with the multiplicities `d j`. -/
def pieceIntegral (F : (ℂ → ℝ × M) → ℂ → ℝ) : ℝ := ∑ j, d j * ∫ ζ in A j, F (φ j) ζ

variable (Φ : ℂ × ℂ → ℝ × M) (W : Set (ℂ × ℂ))

/-- The points of the pieces in the coordinates `Φ` on `W`. -/
def inBox (t : Fin N × ℂ) : ℂ × ℂ := invFunOn Φ W (φ t.1 t.2)

/-- The tangent vectors of the pieces in the coordinates `Φ` on `W`. -/
def boxVector (t : Fin N × ℂ) : ℂ × ℂ := fderiv ℝ (fun ζ => inBox φ Φ W (t.1, ζ)) t.2 1

/-- The sum of the plane measures on the parts of the pieces in the image of `W`. -/
def boxMeasure : Measure (Fin N × ℂ) :=
  (∑ j, d j • (MeasureTheory.volume.restrict (A j)).map (Prod.mk j)).restrict
    {t | φ t.1 t.2 ∈ Φ '' W}

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X : M → ℝ × Space →L[ℝ] ℝ × Space)

/-- The two-form `a ds ∧ α + b dα` on the product of the line with `M`. -/
def tamingForm (a b : ℝ) (x : M) (v w : ℝ × Space) : ℝ :=
  a * (v.1 * α x (fun _ => w.2) - w.1 * α x fun _ => v.2) +
    b * Manifold.extDeriv (𝓡 3) α x ![v.2, w.2]

/-- The density of the two-form `g ds ∧ α + h dα` on a map of the plane. -/
def tamingDensity (g h : ℝ × M → ℝ) (ψ : ℂ → ℝ × M) (ζ : ℂ) : ℝ :=
  tamingForm α (g (ψ ζ)) (h (ψ ζ)) (ψ ζ).2 (curveDeriv (planeMap ∅ ψ) ζ 1)
    (curveDeriv (planeMap ∅ ψ) ζ Complex.I)

/-- The function `c` counts, with signs, the intersections of discs with the curve `u`, if their
boundaries do not meet it. -/
def IsIntersectionCount (u : Parametrisation M) (c : (ℂ → ℝ × M) → ℤ) : Prop :=
  ∀ D : ℂ → ℝ × M, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D → (∀ z, ‖z‖ = 1 → D z ∉ u.image) →
    HasIntersectionNumber α (ball 0 1 ×ˢ u.interior) D u.map (c D)

/-- The function `c` counts, with signs and multiplicities, the intersections of discs with the
current `𝒞`. -/
def IsCurrentCount (𝒞 : Set (ℝ × M) →₀ ℕ) (c : (ℂ → ℝ × M) → ℤ) : Prop :=
  ∃ (u : ↥𝒞.support → Parametrisation M) (c' : ↥𝒞.support → (ℂ → ℝ × M) → ℤ),
    (∀ k, (u k).IsTamedCurve α X ∧ (u k).image = (k : Set (ℝ × M)) ∧
      IsIntersectionCount α (u k) (c' k)) ∧
    ∀ D, c D = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) * c' k D

/-- The holomorphic maps `φ j` on the parts `A j` of the plane, with the multiplicities `d j`, are
the pieces of a current from `p` to `m` with the support `S`. They satisfy Stokes' theorem, also for
forms that do not vanish at the ends, and the function `c` counts their intersections with discs. -/
structure IsTiledCurrent (p m : Set M →₀ ℕ) (S : Set (ℝ × M)) (c : (ℂ → ℝ × M) → ℤ) : Prop where
  measurableSet (j : Fin N) : MeasurableSet (A j)
  exists_isHolomorphicMap (j : Fin N) :
    ∃ U, IsOpen U ∧ A j ⊆ U ∧ MapsTo (φ j) U S ∧ IsHolomorphicMap X U (φ j)
  exists_volume_pos (x : ℝ × M) (hx : x ∈ S) (W : Set (ℝ × M)) (hW : W ∈ 𝓝 x) : ∃ j, 0 < d j ∧
    0 < MeasureTheory.volume {ζ ∈ A j | φ j ζ ∈ W ∧ curveDeriv (planeMap ∅ (φ j)) ζ ≠ 0}
  isDiscCount : IsDiscCount S c
  pieceIntegral_eq_zero (f g : ℝ × M → ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ f →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ g → HasCompactSupport f → HasCompactSupport g →
      pieceIntegral d A φ (fun ψ => planeJacobian (f ∘ ψ) (g ∘ ψ)) = 0
  pieceIntegral_eq (f : ℝ → ℝ) (a b : ℝ) : ContDiff ℝ ∞ f → (∀ᶠ s in atBot, f s = a) →
    (∀ᶠ s in atTop, f s = b) →
      (∀ j, IntegrableOn (tamingDensity α (fun x => deriv f x.1) (fun x => f x.1) (φ j)) (A j)) ∧
      pieceIntegral d A φ (tamingDensity α (fun x => deriv f x.1) fun x => f x.1) =
        b * action α p - a * action α m
  hasDiscIntegral (W : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × M) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K : ℝ)
    (D : ℂ → ℂ × ℂ) : IsOpen W → IsBox X W Φ J → IsNearlyStandard J K W → ContDiff ℝ ∞ D →
      MapsTo D (closedBall 0 1) W → HasDiscIntegral J W (Φ ⁻¹' S) (boxMeasure d A φ Φ W)
        (inBox φ Φ W) (boxVector φ Φ W) D (c (Φ ∘ D))

end EmbeddedContact
