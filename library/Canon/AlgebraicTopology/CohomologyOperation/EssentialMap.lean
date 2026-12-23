import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Contractible

open Metric

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map `f : X → Y` is *essential* if it is not null-homotopic, i.e. not homotopic
to any constant map.
See more: Schwede, Symmetric spectra, §10.1, unnumbered, prose.
Catalogue: ht-def-essential-map. -/
def Essential (f : C(X, Y)) : Prop :=
  ¬ f.Nullhomotopic

end ContinuousMap

namespace MooreSpace

/-- The ambient real vector space `ℂ × ℝⁿ⁻¹ ≅ ℝⁿ⁺¹` (for `n ≥ 1`) of the `(n+1)`-cell of
`M(ℤ/m, n)`, with the product (max) norm: its unit ball is the polydisc `D² × Dⁿ⁻¹ ≅ Dⁿ⁺¹` and its
unit sphere is homeomorphic to `Sⁿ`.
See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-def-moore-space. -/
abbrev Ambient (n : ℕ) : Type := ℂ × EuclideanSpace ℝ (Fin (n - 1))

/-- The `m`-fold winding of the complex plane, `z ↦ ‖z‖ (z/‖z‖)ᵐ` and `0 ↦ 0`: it preserves the
norm and restricts to `z ↦ zᵐ` on the unit circle.
See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-def-moore-space. -/
noncomputable def winding (m : ℕ) : C(ℂ, ℂ) where
  toFun z := (‖z‖ : ℂ) * (z / ‖z‖) ^ m
  continuous_toFun := by
    have hn : Continuous fun z : ℂ => ((‖z‖ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp continuous_norm
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · have h0 : (‖(0 : ℂ)‖ : ℂ) * (0 / ‖(0 : ℂ)‖) ^ m = 0 := by simp
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (fun w => ?_) (continuous_norm.tendsto' 0 0 norm_zero)
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
        simp [norm_pow, Complex.norm_real, hw']
    · exact hn.continuousAt.mul ((continuousAt_id.div hn.continuousAt
        (by simpa using hz)).pow m)

/-- The degree-`m` attaching map `Sⁿ → Sⁿ` of the cell of `M(ℤ/m, n)`:
`(z, x) ↦ (‖z‖ (z/‖z‖)ᵐ, x)` on the unit sphere of `ℂ × ℝⁿ⁻¹`. Intended for `n ≥ 1`; at `n = 0`
(truncated `n - 1`) it is the `n = 1` map `S¹ → S¹`, a junk value, not a map `S⁰ → S⁰`.
Original citation: Hatcher, Algebraic Topology, Example 2.51.
See more: Møller, From singular chains to Alexander duality, 1.92 (Moore spaces).
Catalogue: ht-def-moore-space. -/
noncomputable def attachingMap (m n : ℕ) :
    C(sphere (0 : Ambient n) 1, sphere (0 : Ambient n) 1) where
  toFun p := ⟨(winding m p.1.1, p.1.2), by
    have hw : ‖winding m p.1.1‖ = ‖p.1.1‖ := by
      rcases eq_or_ne p.1.1 0 with h | h
      · simp [winding, h]
      · have h' : ‖p.1.1‖ ≠ 0 := norm_ne_zero_iff.2 h
        simp [winding, norm_pow, Complex.norm_real, h']
    have hp := p.2
    simp only [mem_sphere_iff_norm, sub_zero, Prod.norm_def] at hp ⊢
    rw [hw]
    exact hp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (winding m).continuous.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val

/-- The gluing relation of `Sⁿ ∪_f eⁿ⁺¹` on `Sⁿ ⊔ Dⁿ⁺¹`: a boundary point `x` of the cell is
identified with `f x ∈ Sⁿ`, `f = attachingMap m n`. Intended for `n ≥ 1`; at `n = 0` (truncated
`n - 1`) it is the `n = 1` relation, a junk value.
Original citation: Hatcher, Algebraic Topology, Example 2.51.
See more: Møller, From singular chains to Alexander duality, 1.92 (Moore spaces).
Catalogue: ht-def-moore-space. -/
inductive Rel (m n : ℕ) :
    sphere (0 : Ambient n) 1 ⊕ closedBall (0 : Ambient n) 1 →
      sphere (0 : Ambient n) 1 ⊕ closedBall (0 : Ambient n) 1 → Prop
  | glue (x : sphere (0 : Ambient n) 1) :
      Rel m n (.inr ⟨x.1, sphere_subset_closedBall x.2⟩) (.inl (attachingMap m n x))

end MooreSpace

/-- The Moore space `M(ℤ/m, n)` for `m ≥ 1` and `n ≥ 1`: the sphere `Sⁿ` with an `(n+1)`-cell
attached along the degree-`m` map `MooreSpace.attachingMap m n`, as the quotient of `Sⁿ ⊔ Dⁿ⁺¹`
by `MooreSpace.Rel m n` with the quotient topology. Its reduced homology is `ℤ/m` in degree `n`
and zero elsewhere.
Original citation: Hatcher, Algebraic Topology, Example 2.51.
See more: Møller, From singular chains to Alexander duality, 1.92 (Moore spaces).
Catalogue: ht-def-moore-space. -/
abbrev MooreSpace (m n : ℕ) [NeZero m] [NeZero n] : Type :=
  Quot (MooreSpace.Rel m n)

namespace MooreSpace

variable (m n : ℕ) [NeZero m] [NeZero n]

/-- The inclusion of the `n`-sphere `Sⁿ → M(ℤ/m, n)`.
Original citation: Hatcher, Algebraic Topology, Example 2.51.
See more: Møller, From singular chains to Alexander duality, 1.92 (Moore spaces).
Catalogue: ht-def-moore-space. -/
def sphereIncl : C(sphere (0 : Ambient n) 1, MooreSpace m n) :=
  ⟨fun x => Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- The characteristic map `Dⁿ⁺¹ → M(ℤ/m, n)` of the `(n+1)`-cell.
Original citation: Hatcher, Algebraic Topology, Example 2.51.
See more: Møller, From singular chains to Alexander duality, 1.92 (Moore spaces).
Catalogue: ht-def-moore-space. -/
def cellMap : C(closedBall (0 : Ambient n) 1, MooreSpace m n) :=
  ⟨fun x => Quot.mk _ (.inr x), continuous_quot_mk.comp continuous_inr⟩

end MooreSpace
