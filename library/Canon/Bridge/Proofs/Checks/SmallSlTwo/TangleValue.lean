/-
The quantum trace in `ω` of a bottom tangle is the even Kirby bracket of its closure.
-/
import Canon.Bridge.Proofs.Checks.SmallSlTwo.ClosedBraid
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.ColourSeparation
import Canon.WRT.PerturbativeInvariant.Proofs.UnimodularOddColours

/-!
# The formula of `τ_ζ` and the Kauffman bracket

The universal invariant of `u_ζ(sl₂)` of a bottom tangle with framings, evaluated in every component
by the quantum trace in `ω`, is the Kauffman bracket of the closure in which every component carries
the sum of the even colours, each weighted by its quantum dimension. The normalising numbers are the
same brackets of the unknots of framing `±1`.

## Main results

* `QuantumGroup.SmallSlTwo.piTensorForm_eq_bracketEval`
* `QuantumGroup.SmallSlTwo.omegaTrace_eq_bracketEval`
-/

noncomputable section

open Finset
open scoped Manifold TensorProduct

namespace QuantumGroup.SmallSlTwo

open Canon (bracketEval LinkDiagram SpatialFramedLink)
open Canon.BraidBeads Canon.BraidGroup Canon.BraidWord
open Diagram.Sliced (IsClosureLink)

variable {ζ : ℂˣ} {ℓ : ℕ} [hodd : Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)]

/-- **The value of a bottom tangle.** The quantum trace in `ω` at the universal invariant of a
bottom tangle with framings is the even Kirby bracket of every diagram of the closure. -/
theorem piTensorForm_eq_bracketEval (hℓ : 1 < ℓ) {w : List (List Diagram.Elementary)} {n : ℕ}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : IsClosureLink w n K) (f : Fin n → ℤ) {A : ℂˣ} (hA : A ^ 2 = ζ⁻¹) {F : SpatialFramedLink}
    (e : Fin n ≃ Fin F.numComponents)
    (hF : (hK.1.toDiagram.framedClosure f).linkDiagram.toUnorientedDiagram.RepresentsFramed F)
    {D : LinkDiagram} (hD : D.RepresentsFramed F) :
    Hopf.piTensorForm ℂ (fun _ : Fin n => omegaTrace ζ ℓ)
        (PiTensorProduct.tprod ℂ (fun i => Hennings.zpowInverse (ribbonElement ζ ℓ) (-f i)) *
          Hopf.universalInvariant ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) w n) =
      bracketEval A (D.evenKirbyBracket ℓ) := by
  have hv := isRibbonElement ζ ℓ
  obtain ⟨r, hr⟩ := Canon.SlicedTangle.exists_representsFramed_reverseComponents hF
  obtain ⟨m, β, l, hl⟩ := exists_isLabelledClosure (F.reverseComponents r)
  obtain ⟨b, rfl⟩ := ofWord_surjective β
  rw [hv.piTensorForm_tprod_zpowInverse_mul _ f, ← hv.universalInvariant_toDiagram hK.1]
  rcases m with _ | m
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun hn => by
      obtain ⟨p, -⟩ := hl.surjective (e ⟨0, hn⟩)
      exact p.elim0
    obtain ⟨v, -, hv'⟩ := hl.isFramedClosure
    obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    have hc : (closureDiagram ([] : Canon.BraidWord 0)).IsIso (LinkDiagram.circles 0) :=
      ⟨rfl, Equiv.refl _, fun x => x.elim0, fun x => x.1.elim0⟩
    rw [hD.evenKirbyBracket_eq (hv'.of_isIso hc)
      (SpatialFramedLink.isIsotopicUnoriented_reverseComponents F r),
      LinkDiagram.evenKirbyBracket_circles_zero, map_one]
    refine (congrArg _ (Canon.universalInvariant_of_slices_nil _ _
      (Canon.BottomTangleDiagram.slices_eq_nil _))).trans ?_
    simp
  · obtain ⟨D', hD'⟩ := (F.reverseComponents r).exists_representsFramed
    rw [hD.evenKirbyBracket_eq hD' (SpatialFramedLink.isIsotopicUnoriented_reverseComponents F r)]
    refine (Canon.BottomTangleDiagram.lift_universalInvariant_eq_closedWordValue hv.toOther
      (isAdInvariant_omegaTrace ζ ℓ).toOther hK.1.toDiagram hr hl).trans ?_
    have h := Canon.RankOneBridge.eq_bracketEval_evenKirbyBracket_of_isColourValue (k := ℓ - 2)
      (by obtain ⟨c, hc⟩ := hodd.out; exact ⟨c - 1, by omega⟩)
      (isColourValue_closedWordValue hℓ b hl.surjective hl.apply_eq_iff hA) hl.isFramedClosure hD'
    rwa [Nat.sub_add_cancel hℓ] at h

/-- **The normalising numbers.** The quantum traces in `ω` of the ribbon element and of its inverse
are the even Kirby brackets of the unknots of framing `-1` and `1`. -/
theorem omegaTrace_eq_bracketEval {A : ℂˣ} (hA : A ^ 2 = ζ⁻¹) :
    omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) =
        bracketEval A (LinkDiagram.curl.evenKirbyBracket ℓ) ∧
      omegaTrace ζ ℓ (ribbonElement ζ ℓ) =
        bracketEval A (LinkDiagram.curl.mirror.evenKirbyBracket ℓ) := by
  obtain ⟨h₁, h₂⟩ := Canon.bracketEval_evenKirbyBracket_curls ℓ A
  have hq : ∀ i : ℕ, Canon.qNat (A ^ 2) (2 * i + 1) = balancedInt ζ (2 * (i : ℤ) + 1) := fun i => by
    have h := colorWeight_two_mul hA i
    rw [Canon.colorWeight, pow_mul, neg_one_sq, one_pow, one_mul, Canon.qInt_natCast] at h
    exact h
  have hz : ∀ (i : ℕ) (e : ℤ), (A : ℂ) ^ (e * (((2 * i : ℕ) : ℤ) * ((2 * i : ℕ) + 2))) =
      ((ζ : ℂ) ^ (2 * i * (i + 1))) ^ (-e) := fun i e => by
    have h : (A : ℂ) ^ 2 = (ζ : ℂ)⁻¹ := by
      rw [← Units.val_pow_eq_pow_val, hA, Units.val_inv_eq_inv_val]
    rw [show e * (((2 * i : ℕ) : ℤ) * ((2 * i : ℕ) + 2)) = (2 : ℕ) * ((2 * i * (i + 1) : ℕ) * e) by
      push_cast; ring, zpow_mul, zpow_natCast, h, zpow_mul, zpow_natCast, zpow_neg, ← inv_zpow,
      inv_pow]
  rw [h₁, h₂, omegaTrace_ribbonElement, omegaTrace_inverse_ribbonElement, Canon.evenKirbySum,
    Canon.evenKirbySum]
  refine ⟨sum_congr rfl fun i _ => ?_, sum_congr rfl fun i _ => ?_⟩ <;>
  · rw [Canon.kirbyTerm, OhtsukiGauss.cyclotomicBasis_zero_eq, hq, hz]
    simp
    ring

end QuantumGroup.SmallSlTwo

end
