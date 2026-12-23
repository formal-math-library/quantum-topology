/-
Orthonormal frames of contact forms near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Linearised

/-!
# Framed tubes

Near a closed Reeb orbit we take coordinates `(t, z)` in which the contact form is
`(1 - H) dt + (x dy - y dx) / 2`, and the metric in which the Reeb field and the fields `1` and `i`
of the plane are orthonormal. We change `H` in narrow tubes until it is quadratic in `z` and its
flow is in normal form.

## Main definitions

* `EmbeddedContact.Flat.IsFramedTube`: these coordinates.
* `EmbeddedContact.Flat.narrowed δ H K`: the function that is `K` for `‖z‖ ≤ δ` and `H` for
  `‖z‖ ≥ 2 δ`.
* `EmbeddedContact.Flat.IsNondegenerateLoop T B`: linear fields of period `T` without periodic
  solutions.
* `EmbeddedContact.Flat.IsFrameChange Ψ C δ e e' α α' v v'`: frames and forms that differ only in
  tubes of radius `δ`.
* `EmbeddedContact.Flat.HasNormalDiscs K T r C G`: holomorphic discs across the axis of a tube.
-/

open Complex
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Coordinates of a contact form near a closed orbit in which the frame `e` consists of the Reeb
field, `1` and `i`. -/
structure IsFramedTube (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (T ρ : ℝ) (Ψ : ℝ × ℂ → M)
    (H : ℝ × ℂ → ℝ) : Prop extends IsContactTube α T ρ Ψ H where
  frame_zero (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) :
    e 0 (Ψ p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p (reebField H p)
  frame_one (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : e 1 (Ψ p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p (0, 1)
  frame_two (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : e 2 (Ψ p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p (0, I)

/-- The function that is `K` for `‖z‖ ≤ δ` and `H` for `‖z‖ ≥ 2 δ`. -/
def narrowed (δ : ℝ) (H K : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ :=
  K p + Real.smoothTransition ((‖p.2‖ ^ 2 / δ ^ 2 - 1) / 3) * (H p - K p)

/-- The quadratic function of the symmetric maps `B`. -/
def quadratic (B : ℝ → ℂ →L[ℝ] ℂ) (p : ℝ × ℂ) : ℝ := ⟪p.2, B p.1 p.2⟫ / 2

/-- Symmetric maps of period `T` whose linear field `z ↦ i B(t) z` has no periodic solutions. -/
structure IsNondegenerateLoop (T : ℝ) (B : ℝ → ℂ →L[ℝ] ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ B
  periodic : Function.Periodic B T
  inner_right (t : ℝ) (v w : ℂ) : ⟪B t v, w⟫ = ⟪v, B t w⟫
  eq_zero (k : ℕ) (hk : 0 < k) (w : ℝ → ℂ) (hw : ∀ t, HasDerivAt w (I * B t (w t)) t)
    (h : ∀ t, w (t + k * T) = w t) : w = 0

/-- In the tube of radius `δ` the function `f` is smooth, and its derivatives are bounded by `C`.
The second derivatives may be of size `C / s` up to the radii `2 * s`, for `s` in `R`. -/
def HasTubeBounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (C δ : ℝ) (R : Finset ℝ)
    (f : ℝ × ℂ → V) : Prop :=
  ∀ p : ℝ × ℂ, ‖p.2‖ < δ → ContDiffAt ℝ ∞ f p ∧ ‖fderiv ℝ f p‖ ≤ C ∧
    ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ C * (1 + ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹)

/-- The frame `e'`, the form `α'` and the components `v'` differ from `e`, `α` and `v` only in the
tubes `Ψ i` of radius `δ`. In the tubes their derivatives are bounded by `C`, with at most `C` radii
for the second derivatives, and the frame is standard on the axis. -/
structure IsFrameChange {ι : Type*} (Ψ : ι → ℝ × ℂ → M) (C δ : ℝ)
    (e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v v' : M → Fin 3 → ℝ) : Prop where
  eq_of_notMem (x : M) (hx : ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}) :
    α' x = α x ∧ v' x = v x ∧ ∀ k, e' k x = e k x
  exists_eq (i : ι) : ∃ (E : Fin 3 → ℝ × ℂ → ℝ × ℂ) (R : Finset ℝ), R.card ≤ C ∧ (∀ s ∈ R, 0 < s) ∧
    (∀ t, E 0 (t, 0) = (1, 0) ∧ E 1 (t, 0) = (0, 1) ∧ E 2 (t, 0) = (0, I)) ∧
    (∀ k, ∀ p : ℝ × ℂ, ‖p.2‖ < δ →
      e' k (Ψ i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p (E k p)) ∧
    (∀ k, HasTubeBounds C δ R (E k)) ∧ HasTubeBounds C δ R (fun p => v' (Ψ i p)) ∧
    HasTubeBounds C δ R fun p (k : Fin 3) => α' (Ψ i p) fun _ => e' k (Ψ i p)
  abs_sub_le (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) (w : ℝ × ℂ) :
    |α' (Ψ i p) (fun _ => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p w) -
      α (Ψ i p) (fun _ => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p w)| ≤ C * ‖p.2‖ ^ 2 * ‖w‖

/-- The discs `z ↦ G (t, z)` across the axis of the tube of radius `r` are holomorphic for the
almost complex structure `K`, and orthogonal to the axis.  Their second derivatives are bounded by
`C`. -/
structure HasNormalDiscs (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (T r C : ℝ)
    (G : ℝ × ℂ → ℝ × ℝ × ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ G
  periodic (t : ℝ) (z : ℂ) : G (t + T, z) = G (t, z) + (0, T, 0)
  apply_zero (t : ℝ) : G (t, 0) = (0, t, 0)
  fderiv_zero (t : ℝ) (w : ℂ) : fderiv ℝ G (t, 0) (0, w) = (0, 0, w)
  norm_le (p : ℝ × ℂ) : ‖p.2‖ < r → ‖fderiv ℝ (fderiv ℝ G) p‖ ≤ C
  apply_fderiv (p : ℝ × ℂ) (w : ℂ) : ‖p.2‖ < r →
    K (G p).2 (fderiv ℝ G p (0, w)) = fderiv ℝ G p (0, I * w)

end EmbeddedContact.Flat
