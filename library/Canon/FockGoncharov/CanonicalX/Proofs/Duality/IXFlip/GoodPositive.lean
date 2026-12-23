import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.CurveValue
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Horocycle
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Scaling
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading.Atlases

/-!
# The canonical map of the `X`-points gives good positive Laurent polynomials

The function of the curves of an `X`-point and its value are the same functions of the
coordinates of every chart. With the horocycle lengths this shows that the canonical function is
a Laurent polynomial with natural coefficients in every chart of the extended atlas.
-/

namespace ConjectureProofs.FGDuality.IXFlip

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

omit [Fintype E] in
/-- An `X`-point is given by its coordinates in the chart of the graph. -/
theorem ofCoord_coord (l : XTropicalPoint Γ) : XTropicalPoint.ofCoord l.coord = l := by
  have h : tropXChart Γ l.coord = l.chart := funext fun w => (l.chart_eq w).symm
  obtain ⟨x, c, hv⟩ := l
  simp only at h
  subst h
  rfl

omit [Fintype E] in
/-- Positive coordinates are not zero and stay so under a flip. -/
theorem aFlip_ne_zero {a : E → FractionRing (MvPolynomial E ℤ)}
    (ha : ∀ e, IsPositiveIn coord (a e)) (k e : E) : aFlip Γ k a e ≠ 0 :=
  (isPositiveIn_aFlip Γ k ha e).ne_zero_of_coord

variable (x : E → ℤ) {a : E → FractionRing (MvPolynomial E ℤ)}
  (ha : ∀ e, IsPositiveIn coord (a e)) (w : List E)

include ha

/-- The function of the curves is the same in the charts joined by a sequence of flips. -/
theorem curveValue_chart :
    (XTropicalPoint.ofCoord (tropXChart Γ x w) : XTropicalPoint (flips Γ w)).curveValue
        (aChart Γ a w) =
      (XTropicalPoint.ofCoord x : XTropicalPoint Γ).curveValue a := by
  induction w generalizing Γ x a with
  | nil => rfl
  | cons k w ih =>
    exact (ih (Γ.flip k) (tropXFlip Γ k x) (fun e => isPositiveIn_aFlip Γ k ha e)).trans
      (curveValue_flip k (.ofCoord x) a (fun e => (ha e).ne_zero_of_coord)
        (aFlip_ne_zero Γ ha k k))

/-- The horocycle length of a hole is the same in the charts joined by a sequence of flips. -/
theorem horocycleLength_chart (P : Γ.Hole) :
    horocycleLength (flips Γ w) (aChart Γ a w) (flipsHole Γ w P) = horocycleLength Γ a P := by
  induction w generalizing Γ a with
  | nil => rfl
  | cons k w ih =>
    exact (ih (Γ.flip k) (fun e => isPositiveIn_aFlip Γ k ha e) (flipHole Γ k P)).trans
      (horocycleLength_flipHole Γ k a (fun e => (ha e).ne_zero_of_coord) (aFlip_ne_zero Γ ha k k)
        P)

omit ha

/-- The sum of the coordinates around a hole is the same in the charts joined by a sequence of
flips. -/
theorem holeSum_chart (P : Γ.Hole) :
    (XTropicalPoint.ofCoord (tropXChart Γ x w) : XTropicalPoint (flips Γ w)).holeSum
        (flipsHole Γ w P) =
      (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum P := by
  induction w generalizing Γ x with
  | nil => rfl
  | cons k w ih =>
    exact (ih (Γ.flip k) (tropXFlip Γ k x) (flipHole Γ k P)).trans (holeSum_tropXFlip Γ k x P)

/-- **The canonical functions of the `X`-points are good positive Laurent polynomials** on the
`A`-space with the charts of the involutions of the holes. -/
theorem canonicalX_mem_goodPositive_extended (l : XTropicalPoint Γ) :
    canonicalX Γ l ∈ goodPositive (extendedAAtlas Γ) := by
  rw [goodPositive_eq (isPositiveAtlas_extendedAAtlas Γ), Subsemiring.mem_iInf]
  rintro ⟨σ, w⟩
  set A := twist Γ σ (coord : E → FractionRing (MvPolynomial E ℤ)) with hA
  have hA' : ∀ e, IsPositiveIn coord (A e) := isPositiveIn_twist Γ (fun e => .coord e) σ
  have hT : extendedAAtlas Γ (σ, w) = aChart Γ A w := funext fun e => by
    show (decorationInvolution Γ σ).toRingHom (aChart Γ coord w e) = _
    rw [map_aChart, hA]
    exact congrArg (fun b => aChart Γ b w e) (funext (decorationInvolution_apply_coord Γ σ))
  have hc : ∀ e : E, (coord e : FractionRing (MvPolynomial E ℤ)) ≠ 0 := fun e =>
    (IsPositiveIn.coord e).ne_zero_of_coord
  have hh := horocycleLength_coord_ne Γ
  obtain ⟨g, hg⟩ : ∃ g : Γ.Hole → FractionRing (MvPolynomial E ℤ),
      ∀ P, g P = if P ∈ σ then horocycleLength Γ coord P else 1 := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ P, g P ≠ 0 := fun P => by
    rw [hg]
    split_ifs
    · exact hh P
    · exact one_ne_zero
  have key : canonicalX Γ l = l.curveValue A * ∏ P, horocycleLength Γ A P ^
      if P ∈ σ then (l.holeSum P).toNat else (-l.holeSum P).toNat := by
    rw [canonicalX, value_eq_curveValue_mul l coord hc hh,
      curveValue_scaled l coord g hg0 A (fun d => by rw [hA, twist_fst, hg, hg]) hc, mul_assoc,
      ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun P _ => ?_)
    rw [hA, horocycleLength_twist Γ σ coord (fun P _ => hh P), hg]
    split_ifs
    · rw [show (l.holeSum P).natAbs = (-l.holeSum P).toNat + (l.holeSum P).toNat by omega,
        pow_add, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ (hh P))]
    · rw [one_pow, one_mul]
  rw [key, hT, ← ofCoord_coord Γ l, ← curveValue_chart Γ l.coord hA' w]
  refine mul_mem (curveValue_mem_closure _ _) (prod_mem fun P _ => pow_mem ?_ _)
  rw [← horocycleLength_chart Γ hA' w P]
  exact horocycleLength_mem_closure _ _

end ConjectureProofs.FGDuality.IXFlip
