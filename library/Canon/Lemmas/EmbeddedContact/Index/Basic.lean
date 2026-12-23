/-
Counts of intersections, orders of sections and turns of frames.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder

/-!
# The ingredients of the index of a current

The index of a current is made of a number of zeros, a number of intersections and the indices of
orbits, for a section `ψ` of `ker α` without zeros on the orbits.  The notions below describe these
numbers for sections with degenerate zeros and over a part of the surfaces, and compare two
sections `ψ`.

## Main definitions

* `EmbeddedContact.TransverseOn α g g' C`: the intersections of `g` and `g'` in `C` are transverse.
* `EmbeddedContact.intersectionCount α g g' C`: their number, with signs.
* `EmbeddedContact.frameCoord α J ψ y v`: the vector `v` at `y` in the frame `(ψ, J ψ)`.
* `EmbeddedContact.HasSectionOrder α J f s z n`: the section `s` along `f` has the order `n` at `z`.
* `EmbeddedContact.HasTurns α J ψ ψ' C d`: along the orbit `C` the section `ψ'` turns `d` times in
  the frame `(ψ, J ψ)`.
* `EmbeddedContact.IsReparametrisation u u' φ`: the surfaces `u` and `u'` differ by the
  biholomorphic map `φ`.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold
open BorderedFloer.Strips.Adjunction (HasOrder)

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']

/-- The intersections of `g` and `g'` in the set `C` of pairs of points are transverse. -/
def TransverseOn (g : D → ℝ × M) (g' : D' → ℝ × M) (C : Set (D × D')) : Prop :=
  ∀ r ∈ C, g r.1 = g' r.2 → intersectionSign α g g' r.1 r.2 ≠ 0

/-- The number of intersections of `g` and `g'` in the set `C` of pairs of points, with signs. -/
def intersectionCount (g : D → ℝ × M) (g' : D' → ℝ × M) (C : Set (D × D')) : ℤ :=
  ∑ᶠ r ∈ C ∩ {r | g r.1 = g' r.2}, intersectionSign α g g' r.1 r.2

/-- The coordinates of a vector `v` of `ker α` at `y` in the frame `(ψ, J ψ)`, as a complex number;
they are read with `dα`. -/
def frameCoord (ψ : (x : M) → TangentSpace (𝓡 3) x) (y : M) (v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  let a : EuclideanSpace ℝ (Fin 3) := ψ y
  let b : EuclideanSpace ℝ (Fin 3) := J y (ψ y)
  let dα : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α y
  ⟨dα ![v, b] / dα ![a, b], dα ![a, v] / dα ![a, b]⟩

/-- The section `s` of `ker α` along `f` has the order `n` at the point `z`, which is its only zero
near `z` or none: in a frame of `ker α` near `f z` it turns `n` times round zero as the point goes
round `z`. -/
def HasSectionOrder (f : D → M) (s : D → EuclideanSpace ℝ (Fin 3)) (z : D) (n : ℤ) : Prop :=
  ∃ ψ : (x : M) → TangentSpace (𝓡 3) x, IsFrameOn α ψ {f z} ∧
    (∀ᶠ y in 𝓝 (f z), α y (fun _ => ψ y) = 0) ∧
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) (f z) ∧
    HasOrder (fun ζ => frameCoord α J ψ (f ((chartAt ℂ z).symm ζ)) (s ((chartAt ℂ z).symm ζ)))
      (chartAt ℂ z z) n

/-- In the frame `(ψ, J ψ)` the section `ψ'` of `ker α` turns `d` times along the orbit `C`. -/
def HasTurns (ψ ψ' : (x : M) → TangentSpace (𝓡 3) x) (C : Set M) (d : ℤ) : Prop :=
  ∃ (γ : ℝ → M) (T : ℝ) (φ : ℝ → ℝ), IsReebOrbit α γ T ∧ range γ = C ∧ Continuous φ ∧
    (∀ t, frameCoord α J ψ (γ t) (ψ' (γ t)) =
      ‖frameCoord α J ψ (γ t) (ψ' (γ t))‖ * Complex.exp (2 * Real.pi * φ t * Complex.I)) ∧
    φ T - φ 0 = d

/-- The punctured surface `u` is `u'` after the biholomorphic map `φ` of the closed surfaces. -/
structure IsReparametrisation (u u' : Parametrisation M) (φ : u.Domain ≃ₜ u'.Domain) : Prop where
  contMDiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ
  contMDiff_symm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ.symm
  mem_punctures_iff (z : u.Domain) : φ z ∈ u'.punctures ↔ z ∈ u.punctures
  map_eq (z : u.Domain) : z ∈ u.interior → u'.map (φ z) = u.map z

end EmbeddedContact
