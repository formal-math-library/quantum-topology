/-
The framed link of a surgery presentation of a ribbon graph, read in the other part of the library.
-/
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.RibbonGraph.SpaceChart

/-!
# The framed link of a surgery presentation

The annuli `κ i` of a surgery presentation, read in `ℝ³`, are a framed link of period one.  Its
image in the 3-sphere is the link of the tube of the presentation.

## Main definitions and results

* `RibbonGraphB.Diagram.annuliLink`: the annuli of a diagram as a framed link of period one.
* `CGP.IsSurgeryPresentation.link_eq`: the link of the presentation is its image in the sphere.
* `RibbonGraphB.Diagram.annulus_eq_imp`: two parameters with one point differ by an integer.
-/

open CategoryTheory Set
open scoped Manifold ContDiff Real

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  (Λ : Diagram A B) {n : ℕ} {κ : Fin n → Fin Λ.graph.ribbons}

/-- The velocity of a ribbon read in Euclidean space is the velocity in coordinates. -/
theorem deriv_ofCoords3_strand (ρ : Fin Λ.graph.ribbons) (t : ℝ) :
    deriv (fun u => Skein.ofCoords3 (Λ.strand ρ u)) t =
      Skein.ofCoords3 (deriv (Λ.strand ρ) t) :=
  (Skein.ofCoords3.hasFDerivAt.comp_hasDerivAt t
    ((Λ.strand_contDiff ρ).differentiable (by simp) t).hasDerivAt).deriv

/-- A function of period one at the fractional part. -/
private theorem periodic_fract {X : Type*} {f : ℝ → X} (h : Function.Periodic f 1) (s : ℝ) :
    f (Int.fract s) = f s := by
  have h' := h.sub_int_mul_eq ⌊s⌋ (x := s)
  rwa [mul_one] at h'

/-- The velocity of an annulus has period one. -/
theorem annulus_deriv_periodic {ρ : Fin Λ.graph.ribbons} (hρ : Λ.graph.annular ρ = true) :
    Function.Periodic (deriv (Λ.strand ρ)) 1 := fun s => by
  have h : (fun u => Λ.strand ρ (u + 1)) = Λ.strand ρ :=
    funext (Λ.annular_periodic ρ hρ).1
  rw [← deriv_comp_add_const (f := Λ.strand ρ) 1 s, h]

/-- Along an annulus the velocity and the framing are independent at every parameter. -/
theorem annulus_independent {ρ : Fin Λ.graph.ribbons} (hρ : Λ.graph.annular ρ = true) (s : ℝ) :
    LinearIndependent ℝ ![deriv (Λ.strand ρ) s, Λ.framing ρ s] := by
  have h := Λ.framing_independent ρ (Int.fract s)
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have h1 : deriv (Λ.strand ρ) (Int.fract s) = deriv (Λ.strand ρ) s := periodic_fract (Λ.annulus_deriv_periodic hρ) s
  have h2 : Λ.framing ρ (Int.fract s) = Λ.framing ρ s := periodic_fract (Λ.annular_periodic ρ hρ).2 s
  rwa [h1, h2] at h

/-- Two parameters of annuli with one point belong to one annulus and differ by an integer. -/
theorem annulus_eq_imp {ρ ρ' : Fin Λ.graph.ribbons} (hρ : Λ.graph.annular ρ = true)
    (hρ' : Λ.graph.annular ρ' = true) {s t : ℝ} (h : Λ.strand ρ s = Λ.strand ρ' t) :
    ρ = ρ' ∧ ∃ k : ℤ, t = s + k := by
  have hs : Λ.strand ρ (Int.fract s) = Λ.strand ρ s := periodic_fract (Λ.annular_periodic ρ hρ).1 s
  have ht : Λ.strand ρ' (Int.fract t) = Λ.strand ρ' t := periodic_fract (Λ.annular_periodic ρ' hρ').1 t
  have b := Int.fract_nonneg s
  have b' := Int.fract_lt_one s
  have c := Int.fract_nonneg t
  have c' := Int.fract_lt_one t
  obtain ⟨rfl, h' | ⟨-, h'⟩⟩ := Λ.strand_injective ρ ρ' (Int.fract s) (Int.fract t)
    ⟨b, b'.le⟩ ⟨c, c'.le⟩ (by rw [hs, ht, h])
  · refine ⟨rfl, ⌊t⌋ - ⌊s⌋, ?_⟩
    have := Int.fract_add_floor s
    have := Int.fract_add_floor t
    push_cast
    linarith
  · exfalso
    have : |Int.fract s - Int.fract t| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith

/-- The annuli `κ i` of a diagram as a framed link of period one in Euclidean space, with the
parametrisations and framing vectors of the diagram. -/
def annuliLink (hκ : Function.Injective κ) (hann : ∀ i, Λ.graph.annular (κ i) = true) :
    Canon.SpatialFramedLink where
  numComponents := n
  curve i t := Skein.ofCoords3 (Λ.strand (κ i) t)
  smooth i := Skein.ofCoords3.contDiff.comp (Λ.strand_contDiff (κ i))
  periodic i t := congrArg Skein.ofCoords3 ((Λ.annular_periodic (κ i) (hann i)).1 t)
  deriv_ne_zero i t := by
    rw [Λ.deriv_ofCoords3_strand, ← map_zero Skein.ofCoords3]
    exact fun h => (Λ.annulus_independent (hann i) t).ne_zero 0 (injective_ofCoords3 h)
  eq_imp i j s t h := by
    obtain ⟨hij, hk⟩ := Λ.annulus_eq_imp (hann i) (hann j) (injective_ofCoords3 h)
    exact ⟨hκ hij, hk⟩
  framing i t := Skein.ofCoords3 (Λ.framing (κ i) t)
  isFraming i :=
    { smooth := Skein.ofCoords3.contDiff.comp (Λ.framing_contDiff (κ i))
      periodic := fun t => congrArg Skein.ofCoords3 ((Λ.annular_periodic (κ i) (hann i)).2 t)
      ne_smul_deriv := fun t c h => by
        rw [Λ.deriv_ofCoords3_strand, ← map_smul] at h
        have h2 := (LinearIndependent.pair_iff).1 (Λ.annulus_independent (hann i) t) c (-1)
          (by rw [injective_ofCoords3 h]; simp)
        simp at h2 }

end RibbonGraphB.Diagram

namespace CGP

open Metric

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}

/-- The chart of the sphere on `ℝ × ℝ × ℝ` is the inverse projection after the coordinates. -/
theorem sphereChart_eq_stereoInv (p : ℝ × ℝ × ℝ) :
    sphereChart p = Knot.stereoInv (Skein.ofCoords3 p) := by
  rw [sphereChart, Skein.ofCoords3_apply]

/-- The tube of a presentation on the band between a component and its parallel. -/
theorem IsSurgeryPresentation.exists_band (h : IsSurgeryPresentation Tb φ Λ κ T) (i : Fin n) :
    ∃ ε > (0 : ℝ), ∀ s : ℝ, ∀ c ∈ Icc (0 : ℝ) 1,
      Tb i (2 * π * s, (c : ℂ)) = Knot.stereoInv
        ((Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).curve i s +
          (c * ε) • (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framing i s) := by
  obtain ⟨ε, hε, hband⟩ := (h.2.2.1 i).2.2
  refine ⟨ε, hε, fun s c hc => ?_⟩
  refine ((hband s c hc).symm.trans ?_)
  rw [sphereChart_eq_stereoInv, map_add, map_smul]
  rfl

/-- **The link of a presentation is the image in the sphere of the link of its annuli.** -/
theorem IsSurgeryPresentation.link_eq (h : IsSurgeryPresentation Tb φ Λ κ T) :
    L = (Knot.Link.ofPeriodOne (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink
      (Equiv.refl (Fin n))).toSphere := by
  refine Knot.Link.ext fun i t => ?_
  obtain ⟨ε, -, hband⟩ := h.exists_band i
  have := hband ((2 * π)⁻¹ * t) 0 ⟨le_rfl, zero_le_one⟩
  rw [mul_inv_cancel_left₀ (by positivity), Complex.ofReal_zero, Tb.core, zero_mul, zero_smul,
    add_zero] at this
  rw [this, Knot.Link.toSphere_apply]
  rfl

end CGP
