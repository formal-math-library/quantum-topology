/-
Lemmas only: the values of links in the zero section and in the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.LinkValue
import Canon.Lemmas.BareCurves.PhaseLinks
import Canon.Lemmas.BareCurves.PhaseProduct
import Canon.Lemmas.BareCurves.SpaceValue
import Canon.Lemmas.BareCurves.Value.Order
import Canon.Lemmas.Homfly.PlaneValue.Span

/-!
# Values of links in the zero section and in the shifted conormal

A framed link in the threefold consists of a link in space, which has a value when the framing
variable is a power of `s = q ^ (1/2)`, and of a link in the ring, which has a class in the skein.

## Main definitions

* `BareCurves.IsPhaseValue M P Φ`: the products of the values `P` in space with these classes.
* `BareCurves.IsBackwards K N L`: the framed knot `L` is the knot `K`, run backwards.
* `BareCurves.IsBraidValue hT M H`: the values of closed braids along a framed knot.

## Main results

* `BareCurves.exists_isPhaseValue`, `BareCurves.exists_isBraidValue`: the values exist.
-/

open AlgebraicTopology Manifold Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The powers of `q ^ (1/2)` have no negative powers of `z`. -/
theorem rootVar_zpow_mem_integralRing (m : ℤ) :
    ((rootVar ^ m : Scalarsˣ) : Scalars) ∈ integralRing :=
  zpow_mem_integralRing (fun n hn => (PowerSeries.coeff_coe _ n).trans (if_pos hn))
    (fun n hn => (PowerSeries.coeff_coe _ n).trans (if_pos hn)) m

/-- The value `Φ` of a link in the zero section and the shifted conormal is the value `P` of a link
in space, with the framing variable `s ^ M`, times the class of a link in the ring. -/
structure IsPhaseValue (M : ℤ) (P : ClosedLink (univ : Set ℂ) → Scalars)
    (Φ : ClosedLink phaseRegion → CountSkein Annulus.region) : Prop where
  isSkeinValue_space :
    IsSkeinValue (fun _ => ()) (fun _ => rootVar ^ M) (↑rootVar - ↑rootVar⁻¹ : Scalars) P
  apply_empty : P (ClosedLink.empty univ) = 1
  mem_integralRing : ∀ D, P D ∈ integralRing
  isSkeinValue :
    IsSkeinValue phasePart ![rootVar ^ M, framingVar] (↑rootVar - ↑rootVar⁻¹ : Scalars) Φ
  apply_eq : ∀ D₀ D₁ (L : ClosedLink phaseRegion),
    L.1.points = (pushUnion phaseInclude ![D₀.1, D₁.1]).points → Φ L = P D₀ • linkClass D₁

/-- **The values exist.** -/
theorem exists_isPhaseValue (M : ℤ) : ∃ P Φ, IsPhaseValue M P Φ := by
  obtain ⟨P, h1, h2, h3⟩ := exists_isSkeinValue_space M
  obtain ⟨Φ, h4, h5⟩ := exists_isSkeinValue_phaseRegion (a := ![rootVar ^ M, framingVar]) h1
    (isSkeinValue_linkClass Annulus.region)
  exact ⟨P, Φ, h1, h2, h3, h4, h5⟩

namespace IsPhaseValue

variable {M : ℤ} {P : ClosedLink (univ : Set ℂ) → Scalars}
  {Φ : ClosedLink phaseRegion → CountSkein Annulus.region} (h : IsPhaseValue M P Φ)
include h

/-- The values have no negative powers of `z`. -/
theorem mem_orderSubgroup (L : ClosedLink phaseRegion) :
    Φ L ∈ orderSubgroup Annulus.region 0 := by
  obtain ⟨D₀, D₁, hL⟩ := exists_points_eq_pushUnion L
  exact AddSubgroup.subset_closure ⟨D₁, P D₀, h.mem_integralRing D₀, h.apply_eq D₀ D₁ L hL⟩

/-- Curves with a small Euler characteristic have values of a high order in `z`. -/
theorem value_mem_orderSubgroup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {J : ℝ → EndoField E X}
    {i : SkeinCount.thickening phaseRegion → X} (S : ChainSystem phasePart J i) {z : Scalarsˣ}
    (hz : (z : Scalars) = ↑rootVar - ↑rootVar⁻¹) (q : ℝ × BareMap (range i)) :
    S.value ![rootVar ^ M, framingVar] z 1 Φ q ∈
      orderSubgroup Annulus.region (-eulerCharacteristic q.2.carrier) := by
  refine S.value_mem_orderSubgroup hz (fun k n hn => ?_) (fun _ => integralRing.one_mem)
    h.mem_orderSubgroup q.1 q.2
  fin_cases k
  · exact ⟨rootVar_zpow_mem_integralRing M n hn, by
      simpa using rootVar_zpow_mem_integralRing (-M) n hn⟩
  · exact ⟨HahnSeries.coeff_single_of_ne hn.ne, HahnSeries.coeff_single_of_ne hn.ne⟩

/-- The value of a link in the ring is its class. -/
theorem apply_eq_linkClass {L : ClosedLink phaseRegion} {D : ClosedLink Annulus.region}
    (hD : L.1.points = D.1.points) : Φ L = linkClass D := by
  rw [h.apply_eq _ _ L (points_eq_pushUnion_empty hD), h.apply_empty, one_smul]

end IsPhaseValue

/-- The framed knot `L` is the knot `K`, run backwards and framed by the field `N`. -/
def IsBackwards (K : KnotContact.SpaceKnot) (N : ℝ → KnotContact.Space)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∀ t, L.toFun 0 t = K 0 (-t) ∧
    ∃ r c : ℝ, 0 < r ∧ L.framing 0 t = r • N (-t) + c • deriv (K 0) (-t)

variable {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
  {T : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsTubularFamily L T)

/-- The closures of the braids `β` along a framed knot with the tube `T` have the values `H β` in
space, with the framing variable `s ^ M`. -/
def IsBraidValue (M : ℤ) {k : ℕ} (H : Braid.BraidGroup k → Scalars) : Prop :=
  ∀ β, ClosedSkein.pushMap hT.isEmbeddingFamily 1 (rootVar ^ M)⁻¹ (↑rootVar - ↑rootVar⁻¹)
    (fun _ => Annulus.braidClosure 1 (rootVar ^ M)⁻¹ _ β) =
      H β • ClosedSkein.mk 1 (rootVar ^ M)⁻¹ _ (ClosedLink.empty univ)

/-- Each link of space has a value. -/
theorem exists_eq_smul_empty {v : Scalarsˣ}
    (x : ClosedSkein (univ : Set ℂ) 1 v (↑rootVar - ↑rootVar⁻¹ : Scalars)) :
    ∃ c : Scalars, x = c • ClosedSkein.mk 1 v _ (ClosedLink.empty univ) := by
  obtain ⟨z', hz⟩ := isUnit_iff_exists_inv'.1 isUnit_rootVar_sub_inv
  induction x using ClosedSkein.induction_mk with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, (add_smul ..).symm⟩
  | smul r D =>
    obtain ⟨c, hc⟩ := exists_mk_eq_smul_empty 1 v _ hz D
    exact ⟨r * c, by rw [hc, smul_smul]⟩

/-- **The values of closed braids exist.** -/
theorem exists_isBraidValue (M : ℤ) (k : ℕ) :
    ∃ H : Braid.BraidGroup k → Scalars, IsBraidValue hT M H := by
  choose c hc using exists_eq_smul_empty (v := (rootVar ^ M)⁻¹)
  exact ⟨_, fun β => hc _⟩

end BareCurves
