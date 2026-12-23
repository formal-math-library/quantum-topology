/-
Gluing of two polarised manifolds along boundary components of opposite polarisation.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.FieldTheory.BVBFV.PairResidual
import Canon.Manifold.CutAlong
import Canon.Manifold.Orientation.Sum

/-!
# Gluing polarised manifolds

A closed manifold `Σ` is a union of components of `∂₂M₁` and, with the opposite orientation, of
`∂₁M₂`.  Gluing gives `M` with boundary what is left, polarised as it was.  The residual fields
of the pieces form `V₁ × V₂`.  On it the quadratic part `σ ∫_Σ b₂ a₁` of the glued state gives a
differential, and a compatible identification embeds `V_M` as its cohomology: `a` restricts to
`M₁` and classes supported in `M₂` come from there, and the same for `b` with the pieces
exchanged.

## Main definitions

* `BVBFV.BoundaryGluing P₁ P₂ P`: `P` is `P₁` glued to `P₂`.
* `BVBFV.pairForm b₁ b₂`: the pairing on `V₁ × V₂`.
* `BVBFV.seamForm G G₁ G₂`: the quadratic form `σ ∫_Σ b₂ a₁`.
* `BVBFV.IsFormDifferential b Q D`: the differential given by a quadratic form.
* `BVBFV.IsCompatibleIdentification G b₁ b₂ b Φ`: the identification of `V_M` in `V₁ × V₂`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The polarised manifold `P` is obtained by **gluing** `P₁` and `P₂` along a closed manifold `S`:

* `S` is identified by `seam₁` with a union of components of `∂₂` of `P₁`, preserving orientation,
  and by `seam₂` with one of `∂₁` of `P₂`, reversing it;
* `fold` exhibits the disjoint union of the two pieces as `P` cut along `seam`, preserving
  orientations;
* `outer` identifies the boundary of `P` with what is left of the boundaries of the pieces, and
  with it the polarisation.

See more: cmr-perturbative-quantum-gauge p.42
Convention: the glued manifold is given with its folding map, not built, its smooth structure depending on a choice of collars only up to diffeomorphism; the polarisations on the seam are mirror to the source's; `S` may consist of several components or none. -/
structure BoundaryGluing (P₁ P₂ P : PolarisedManifold n) where
  /-- The seam. -/
  S : Type
  [topS : TopologicalSpace S]
  [chartedS : ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [smoothS : IsManifold (𝓡 n) ∞ S]
  [t2S : T2Space S]
  [compactS : CompactSpace S]
  /-- The orientation of the seam, as boundary of the first piece. -/
  seamOrientation : Manifold.Orientation (𝓡 n) S
  /-- The seam in the boundary of the first piece. -/
  seam₁ : S → P₁.N
  /-- It is a smooth orientation preserving embedding onto components in the `B`-part. -/
  seam₁_spec : ContMDiff (𝓡 n) (𝓡 n) ∞ seam₁ ∧ Topology.IsEmbedding seam₁ ∧
    seamOrientation.Preserves P₁.boundaryOrientation seam₁ ∧ IsClopen (Set.range seam₁) ∧
    Set.range seam₁ ⊆ P₁.bPart
  /-- The seam in the boundary of the second piece. -/
  seam₂ : S → P₂.N
  /-- It is a smooth orientation reversing embedding onto components in the `A`-part. -/
  seam₂_spec : ContMDiff (𝓡 n) (𝓡 n) ∞ seam₂ ∧ Topology.IsEmbedding seam₂ ∧
    seamOrientation.Reverses P₂.boundaryOrientation seam₂ ∧ IsClopen (Set.range seam₂) ∧
    Set.range seam₂ ⊆ P₂.aPart
  /-- The seam in the glued manifold. -/
  seam : S → P.M
  /-- The folding map. -/
  fold : P₁.M ⊕ P₂.M → P.M
  /-- The pieces are the glued manifold cut along the seam. -/
  isCutAlong : Manifold.IsCutAlong (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (𝓡 n) seam fold
    (Sum.inl ∘ P₁.incl ∘ seam₁) (Sum.inr ∘ P₂.incl ∘ seam₂)
  /-- The folding map preserves orientation. -/
  preserves_fold : (P₁.orientation.sum P₂.orientation).Preserves P.orientation fold
  /-- The boundary of the glued manifold in the boundaries of the pieces. -/
  outer : P.N → P₁.N ⊕ P₂.N
  /-- It is smooth, injective, onto the complement of the seam, over the folding map, and carries
  the `A`-part to the `A`-parts. -/
  outer_spec : ContMDiff (𝓡 n) (𝓡 n) ∞ outer ∧ Function.Injective outer ∧
    Set.range outer = (Sum.inl '' (Set.range seam₁)ᶜ) ∪ (Sum.inr '' (Set.range seam₂)ᶜ) ∧
    (∀ z, P.incl z = fold (Sum.map P₁.incl P₂.incl (outer z))) ∧
    P.aPart = outer ⁻¹' (Sum.inl '' P₁.aPart ∪ Sum.inr '' P₂.aPart)

variable {P₁ P₂ P : PolarisedManifold n}

instance (G : BoundaryGluing P₁ P₂ P) : TopologicalSpace G.S := G.topS
instance (G : BoundaryGluing P₁ P₂ P) : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.S := G.chartedS
instance (G : BoundaryGluing P₁ P₂ P) : IsManifold (𝓡 n) ∞ G.S := G.smoothS
instance (G : BoundaryGluing P₁ P₂ P) : T2Space G.S := G.t2S
instance (G : BoundaryGluing P₁ P₂ P) : CompactSpace G.S := G.compactS

/-- The pairing of the residual fields of the two pieces together: the sum of their pairings.

See more: cmr-perturbative-quantum-gauge p.15
See more: cmr-perturbative-quantum-gauge p.43
Convention: the product of odd symplectic spaces, with the sum of the two forms. -/
def pairForm (b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ)
    (b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ) (g h : ℤ) :
    PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ h →ₗ[ℝ] ℝ :=
  (b₁ g h).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
    (b₂ g h).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

/-- The sign before the integral of the seam for a `b` of form degree `q` and an `a` of form
degree `p`: `σ = (-1) ^ n` times the sign of putting the coefficients to the left. -/
def seamSign (n q p : ℕ) : ℝ :=
  (-1) ^ n * (-1) ^ (q * (1 + p))

/-- One order of the quadratic form of the seam: the `b` of the second piece in `v`, then the `a`
of the first in `w`. -/
def orderedSeamForm (G : BoundaryGluing P₁ P₂ P) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
    {g h : ℤ} (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) : ℝ :=
  ∑ᶠ k, ∑ᶠ k', seamSign n k.1 k'.1 *
    Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
      (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂)
        (G₂.repB k.1 (v.2.2 k)).1.1)
      (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁)
        (G₁.repA k'.1 (w.1.1 k')).1.1))

/-- The term `-(-1) ^ (d - k) ∫_Σ b₁ a₂` of the glued exponent, the one quadratic in residual
fields, for `k = 1` and as a graded symmetric bilinear form on residual vectors.  In the letters
used here it is `σ ∫_Σ b₂ a₁` with `σ = (-1) ^ (d - 1)`.

See more: cmr-perturbative-quantum-gauge p.43
Convention: the term `-(-1) ^ (d - k) ∫_Σ b₁ a₂` of the glued exponent, with that coefficient, as a graded symmetric form, by graded polarisation (`½ ∑ zⁱ zʲ` times the value at `(eᵢ, eⱼ)`); seam oriented as boundary of the first piece, the source's `M₂`, so its `-σ ∫ b₁ a₂` over the opposite seam becomes this; coefficients left as in `effectiveAction`; representatives enter only by class, by Stokes. -/
def seamForm (G : BoundaryGluing P₁ P₂ P) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
    (g h : ℤ) (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) : ℝ :=
  orderedSeamForm G G₁ G₂ v w + koszulSign ℝ g h * orderedSeamForm G G₁ G₂ w v

/-- The linear maps `D` are the **differential defined by the quadratic form** `Q` on an odd
symplectic space: they lower the degree of the coordinate by one and `b (D v, w) = Q (v, w)`.
Such a `Q` is bilinear.  When it is graded symmetric, `D` is the Hamiltonian vector field of the
function `½ Q (x, x)`, and its square is zero exactly when this solves the classical master
equation.

See more: cmr-perturbative-quantum-gauge p.16
See more: standard textbooks
Convention: the Hamiltonian vector field of a quadratic function, up to a universal sign; its square is zero when the classical master equation holds. -/
def IsFormDifferential {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (Q : ∀ g h, V g → V h → ℝ)
    (D : ∀ g k, V g →ₗ[ℝ] V k) : Prop :=
  (∀ g k, k ≠ g - 1 → D g k = 0) ∧ ∀ g h v w, b (g - 1) h (D g (g - 1) v) w = Q g h v w

/-- The component in `H^p(M, ∂₁M)` of a residual field of degree `1 - p`. -/
def componentA (P : PolarisedManifold n) (p : ℕ) (v : ResidualFields P (1 - p)) :
    P.cohomologyA p :=
  v.1 ⟨p, by ring⟩

/-- The component in `H^q(M, ∂₂M)` of a residual field of degree `d - 2 - q`. -/
def componentB (P : PolarisedManifold n) (q : ℕ) (v : ResidualFields P ((n : ℤ) - 1 - q)) :
    P.cohomologyB q :=
  v.2 ⟨q, by ring⟩

/-- The linear maps `Φ` are a **compatible identification** of the residual fields of the glued
manifold inside those of the two pieces:

* they preserve the pairings and send each of the two kinds of classes to classes of that kind;
* the `a₁` of a class on `M` is its restriction to `M₁`, and the `a₂` of a class that is zero on
  `M₁` extends by zero to the class;
* the `b₂` of a class on `M` is its restriction to `M₂`, and the `b₁` of a class that is zero on
  `M₂` extends by zero to the class.

See more: cmr-perturbative-quantum-gauge p.47
See more: cmr-perturbative-quantum-gauge p.44
See more: cmr-perturbative-quantum-gauge p.46
Convention: inverse of the source's `(h₁, h₂)`, mirrored with the seam's polarisation, as a map into `V₁ × V₂` keeping the BV pairings `b₁, b₂, b`, a section of the fibration of p. 30: exactly (proved) its right inverses, for any extension of classes, by the propagator or not, so into `H̃` up to vectors exact for the seam; so inverse to the source's `h₁, h₂` up to its choices and vectors exact for the seam's differential, not always onto its `H̃`; any splittings of p. 47 compatible with the pairings, so the other component of a class not vanishing on a piece is not prescribed; extension by zero read on closed forms vanishing on a piece. -/
def IsCompatibleIdentification (G : BoundaryGluing P₁ P₂ P)
    (b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ)
    (b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ)
    (b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ)
    (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g) : Prop :=
  (∀ g h v w, pairForm b₁ b₂ g h (Φ g v) (Φ h w) = b g h v w) ∧
  (∀ g v, v.2 = 0 → (Φ g v).1.2 = 0 ∧ (Φ g v).2.2 = 0) ∧
  (∀ g v, v.1 = 0 → (Φ g v).1.1 = 0 ∧ (Φ g v).2.1 = 0) ∧
  (∀ (p : ℕ) (α : P.closedA p) (α₁ : P₁.closedA p),
    α₁.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
    componentA P₁ p (Φ _ (residualA P p (P.classA p α))).1 = P₁.classA p α₁ ∧
    (α₁.1.1 = 0 → ∃ (α' : P.closedA p) (α₂ : P₂.closedA p),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α'.1.1 = 0 ∧
      α₂.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α'.1.1 ∧
      componentA P₂ p (Φ _ (residualA P p (P.classA p α))).2 = P₂.classA p α₂ ∧
      P.classA p α' = P.classA p α)) ∧
  ∀ (q : ℕ) (β : P.closedB q) (β₂ : P₂.closedB q),
    β₂.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
    componentB P₂ q (Φ _ (residualB P q (P.classB q β))).2 = P₂.classB q β₂ ∧
    (β₂.1.1 = 0 → ∃ (β' : P.closedB q) (β₁ : P₁.closedB q),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β'.1.1 = 0 ∧
      β₁.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β'.1.1 ∧
      componentB P₁ q (Φ _ (residualB P q (P.classB q β))).1 = P₁.classB q β₁ ∧
      P.classB q β' = P.classB q β)

end BVBFV
