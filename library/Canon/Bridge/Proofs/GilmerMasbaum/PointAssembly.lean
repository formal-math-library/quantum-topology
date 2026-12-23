/-
The lattice of a surface with banded points from maps and dual systems for all colourings.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LegPaths
import Canon.Bridge.Proofs.GilmerMasbaum.PointFreeness

/-!
# The lattice from the colourings of the points

Let `p = 2 m + 1`.  The colourings `c` of the `n` points by even numbers, each with loops `e` so
that `c i ≤ 2 (e i)`, have together as many coloured paths with legs as `g + n` petals have
coloured paths.  So when maps of the fillings of all of them into a space of at most that
dimension separate them, and each colouring has dual systems indexed by its paths with legs, these
are bases, and the lattice of each colouring is free and full.

## Main definitions

* `WRT.BandedPoints.recolour`: the same intervals with other colours.

## Main results

* `WRT.exists_basis_lattice_of_colourings`
-/

open scoped Manifold ContDiff
open BordismB Set Module

noncomputable section

namespace WRT

variable {S : ExtendedSurface}

/-- The same intervals with other colours. -/
def BandedPoints.recolour (P : BandedPoints S) (c : Fin P.count → ℕ) : BandedPoints S :=
  { P with colour := c }

namespace BandedPoints

/-- The colourings of the points by loops and even numbers at most twice them. -/
abbrev LoopColouring (m n : ℕ) : Type :=
  Σ e : Fin n → Fin m,
    {c : Fin n → Fin (2 * m - 1 + 1) // ∀ i, Even (c i : ℕ) ∧ (c i : ℕ) ≤ 2 * (e i : ℕ)}

/-- The points coloured by a colouring with loops. -/
abbrev withColouring (P : BandedPoints S) {m : ℕ} (x : LoopColouring m P.count) : BandedPoints S :=
  P.recolour fun i => (x.2.1 i : ℕ)

end BandedPoints

open PointStateSpace PointFilling BandedPoints
open Canon.BHMVPlanar (LegPath ColouredPath)

/-- **Freeness from all colourings.**  Maps of the fillings of every colouring into one space of
dimension at most the number of coloured paths of `g + n` petals, with functionals recovering the
values of the tests, and dual systems on the coloured paths with legs whose functionals are
combinations over `ℤ[ζ, 1/h]` of the tests in one connected manifold, make the lattice free and
full. -/
theorem exists_basis_lattice_of_colourings {m : ℕ} [Fact (2 * m + 1).Prime] {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hm : 1 ≤ m) [ConnectedSpace S.surface.carrier]
    (P : BandedPoints S) (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ 2 * m + 1) (g : ℕ)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (hW : finrank ℂ W ≤ Fintype.card (ColouredPath (2 * m - 1) m (g + P.count)))
    (Λ : ∀ x : LoopColouring m P.count, (PointFilling (P.withColouring x) →₀ ℂ) →ₗ[ℂ] W)
    (act : ∀ x : LoopColouring m P.count, (PointFilling (P.withColouring x) →₀ ℂ) →ₗ[ℂ]
      PointFilling (P.withColouring x) →₀ ℂ)
    (hact : ∀ x a, mkLinear (2 * m + 1) A (P.withColouring x) (act x a) =
      mkLinear (2 * m + 1) A (P.withColouring x) a)
    (hΛ : ∀ y (t : Test (P.withColouring y)), ∃ (ev : W →ₗ[ℂ] ℂ) (s : ℂ), s ≠ 0 ∧
      (∀ a, ev (Λ y a) = s * testEval (2 * m + 1) A t (act y a)) ∧
      ∀ x ≠ y, ∀ a, ev (Λ x a) = 0)
    (hdual : ∀ c : Fin P.count → ℕ, (∀ i, Even (c i) ∧ c i + 2 ≤ 2 * m) →
      ∃ (X : LegPath (2 * m - 1) m g c → PointStateSpace (2 * m + 1) A (P.recolour c))
        (Y : LegPath (2 * m - 1) m g c →
          PointStateSpace (2 * m + 1) A (P.recolour c) →ₗ[ℂ] ℂ)
        (u : LegPath (2 * m - 1) m g c → ℂ) (k : ℤ)
        (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier})
        (N : ExtendedBordismB S E'.1) (J : LegPath (2 * m - 1) m g c → ℕ)
        (r : ∀ z, Fin (J z) → localizedRing A)
        (K : ∀ z, Fin (J z) → {K : Set N.toBordismB.carrier //
          (P.recolour c).IsTangle N.toBordismB.inCollar K}),
        ConnectedSpace N.toBordismB.carrier ∧
        (∀ z, X z ∈ Submodule.span (localizedRing A)
          {v | ∃ F : PointFilling (P.recolour c), ConnectedSpace F.2.1.toBordismB.carrier ∧
            mk (2 * m + 1) A F = v}) ∧
        (∀ z, u z ≠ 0 ∧ (u z)⁻¹ ∈ localizedRing A) ∧
        (∀ z z', Y z (X z') =
          if z = z' then eta (2 * m + 1) A * kappa (2 * m + 1) A ^ k * u z else 0) ∧
        ∀ F z, Y z (mk (2 * m + 1) A F) =
          ∑ j, (r z j : ℂ) * PointFilling.testValue (2 * m + 1) A ⟨E', N, K z j⟩ F) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℂ (PointStateSpace (2 * m + 1) A P)),
      Submodule.span (integralRing (2 * m + 1) A) (range b) = lattice (2 * m + 1) A P ∧
        Submodule.span (coefficientField (2 * m + 1) A) (range b) =
          rationalForm (2 * m + 1) A P := by
  classical
  have hp2 : 2 * m + 1 ≠ 2 := by omega
  have hp3 : 3 ≤ 2 * m + 1 := by omega
  obtain ⟨v, hv⟩ := KirbyColour.exists_unit_eq_eta_mul hp2 hA (coe_mem_integralRing hp2 hA)
    I_mem_integralRing
  obtain ⟨w, hw⟩ := KirbyColour.exists_unit_eq_kappa hp2 hA (coe_mem_integralRing hp2 hA)
    I_mem_integralRing
  have hη : eta (2 * m + 1) A ≠ 0 := fun h0 => v.ne_zero (Subtype.ext (by
    rw [hv, h0, zero_mul]; rfl))
  have hκ : kappa (2 * m + 1) A ≠ 0 := fun h0 => w.ne_zero (Subtype.ext (by rw [hw, h0]; rfl))
  choose X Y u k E' N J r K hN hX hu hXY hY using fun x : LoopColouring m P.count =>
    hdual (fun i => (x.2.1 i : ℕ)) fun i => ⟨(x.2.2 i).1, by
      have h₁ := (x.2.2 i).2
      have h₂ := (x.1 i).isLt
      omega⟩
  have hcard : finrank ℂ W ≤ ∑ x : LoopColouring m P.count,
      Fintype.card (LegPath (2 * m - 1) m g fun i => (x.2.1 i : ℕ)) := by
    refine hW.trans (le_of_eq ?_)
    rw [← Canon.BHMVPlanar.sum_card_legPath (show 2 * m ≤ 2 * m - 1 + 1 by omega),
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun e _ => (Finset.sum_subtype _ (by simp) _)
  -- the colouring of the given points
  have hc : ∀ i, P.colour i < 2 * m - 1 + 1 := fun i => by have := (hP i).2; omega
  let x₀ : LoopColouring m P.count := ⟨fun _ => ⟨m - 1, by omega⟩, fun i => ⟨P.colour i, hc i⟩,
    fun i => ⟨(hP i).1, by
      have h := (hP i).2
      show P.colour i ≤ 2 * (m - 1)
      omega⟩⟩
  obtain ⟨b, hbX, hrepr⟩ := exists_bases_of_tests hp3 hA (fun x => P.withColouring x) Λ act hact
    hΛ X Y (fun x z => eta (2 * m + 1) A * kappa (2 * m + 1) A ^ k x * u x z)
    (fun x z => mul_ne_zero (mul_ne_zero hη (zpow_ne_zero _ hκ)) (hu x z).1) hXY hcard x₀
  refine exists_basis_lattice_of_coordinates (P := P) hp2 hA b (fun z => hbX z ▸ hX x₀ z)
    (E' x₀) (N x₀) (hN x₀) (k x₀) (fun z j => ⟨(u x₀ z)⁻¹, (hu x₀ z).2⟩ * r x₀ z j) (K x₀)
    fun F z => ?_
  refine (hrepr _ z).trans ?_
  refine (congrArg (fun q => _ * q) (hY x₀ F z)).trans ?_
  rw [mul_inv, mul_assoc, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Subring.coe_mul, mul_assoc]
  rfl

end WRT

end
