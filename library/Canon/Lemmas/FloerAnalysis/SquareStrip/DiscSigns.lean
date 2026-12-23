/-
Signs of rigid holomorphic discs as signs of operators between square integrable paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Parity
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockDiskSign
import Canon.Lemmas.FloerAnalysis.SquareStrip.TurnedSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadClocks

/-!
# Signs of rigid discs between square integrable paths

The linearised equation of a rigid disc has a kernel of dimension one, which contains the velocity
of the disc.  A bounded equation that is positive on the velocity, a clock, makes the operator
invertible.  Its sign is that of the disc.

## Main definition

* `FloerAnalysis.Orientation.HasClockSign r G σ ε`: the sign of the operators with clocks.

## Main result

* `FloerAnalysis.Orientation.exists_isGreenLine_discs`: **coherent signs of the operators with
  clocks.**
-/

open scoped BoundedContinuousFunction ContDiff Manifold
open Set FarFloer.Signs HeegaardFloer
open FurtherProofs.InstantonKnot

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The operator of the disc `r` has the sign `ε`, if it is read in the frame that `G` gives and has
a clock.  This is a bounded equation that is positive on the velocity of the disc. -/
def HasClockSign (r : StripRep d X) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (σ : BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))) (ε : ℤ) : Prop :=
  ∃ ξ : sectionSubmodule d, (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    r.frame p (G p ((ξ : ℝ × ℝ → Fin d → ℂ) p)) =
      fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) p (0, 1)) ∧
    ∀ (B : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1)
      (ℓ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] Fin 1 → ℝ),
      (∀ t, IsSliceTerm (fun s => gaugePotential r G (s, t)) (B t)) → 0 < ℓ (squareEmb d ξ) 0 →
        let K := (greenOperator (timeGreen (intervalInverse 0 1)) B).prod ℓ ∘L .fst ℝ _ (Fin 0 → ℝ)
        K.IsInvertible ∧ σ K = ε

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {F : FramedTori (d := d) Tα Tβ} {P : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
    StripBorder d → ℤ}

/-- **Coherent signs of the operators with clocks** of rigid discs.  They are the signs of the
discs, and turns keep them.  The ends of a disc determine the number `k` of turns of its frame. -/
theorem exists_isGreenLine_discs (hsys : IsSignSystem sgn) (hins : IsNormalised sgn)
    (hF : F.ExtendsLocally) (hP : ∀ J ∈ P, IsTamedPath Tα Tβ J)
    {β : {a : Fin d → ℝ // IsGeneric a} → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hβ : ∀ a, IsSliceTerm (fun _ => diagI a.1) (β a)) :
    ∃ τ, IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) β τ ∧
      (∀ {k : ℤ} {a b a' b' : {a : Fin d → ℝ // IsGeneric a}}, a.1 = shiftEnd k a'.1 →
        b.1 = shiftEnd k b'.1 →
          FramesTurnSigns (TR.endRotation (shiftEnd k 0)) β τ a b a' b') ∧
      ∀ {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
        {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ},
        (orientationOfSigns hsys hins hF hP).HasDiskSign (complexPath d X) φ O ε →
        ∀ u ∈ O, ∀ {r : StripRep d X}, r.IsSmoothlyOver φ →
          (∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p)) →
          r.IsLinearization (complexPath d X) → ∀ {k G}, IsGauge F r x y k G →
            2 * k = 1 + levelSum F x - levelSum F y ∧
              HasClockSign r G (τ ⟨F.angle x, F.isGeneric x x.2⟩
                ⟨shiftEnd k (F.angle y), isGeneric_shiftEnd k (F.isGeneric y y.2)⟩) ε := by
  obtain ⟨τ, hτ, hread⟩ := hsys.exists_isGreenLine hβ
  refine ⟨τ, hτ, fun {k a b a' b'} ha hb => hsys.framesTurnSigns hβ hτ hread ha hb,
    fun {x y φ O ε} h u hu {r} hr hmap hlin {k G} hG => ?_⟩
  have hI := hP _ h.1
  obtain ⟨b, hm, hn, hb, ⟨v, hv, hvel, hpos⟩, hε⟩ := exists_framing_of_hasDiskSign h hu hr hmap hlin
  obtain ⟨ξ, hξ, rfl⟩ := (hG.change hr.1).bijOn_back.surjOn hv
  have hξ0 : modelOperator (gaugePotential r G) ξ = 0 := by
    rw [hG.modelOperator_eq hr.1 (fun s _ q v => complexPath_apply s q v) hξ.1.2.1]
    exact (congrArg _ hvel.2).trans (map_zero _)
  have ha := F.isGeneric x x.2
  have ha' := isGeneric_shiftEnd k (F.isGeneric y y.2)
  have hS := hG.isPotential hr.1
  have hf := hG.isModelFraming hI hF hr.1 hb
  refine ⟨?_, ⟨ξ, hξ⟩, hvel.1, fun B ℓ hB hℓ => ?_⟩
  · have h1 := hf.index_eq ha ha' hS
    rw [(changeBorder_level G _ b).1, (changeBorder_level G _ b).2, hm, hn] at h1
    rcases eq_or_ne d 0 with rfl | hd
    · simp at h1
    · have := NeZero.mk hd
      rw [sum_floor_shiftEnd] at h1
      simp only [levelSum]
      push_cast at h1
      linarith
  have hs := hread ⟨_, ha⟩ ⟨_, ha'⟩ _ _ B hS hB hf
  have hε' := (orientationSign_complexPath hI hF hr.1 hsys.isModelSign hG hb).symm.trans hε
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨h1, h2⟩ := hs.eq_of_pos (realises_greenOperator ha ha' hS hB)
    (hτ.isSignedLine.orients _ _)
    (subset_hull _ (greenOperator_mem_greenOperators hS hB (hβ ⟨_, ha⟩) (hβ ⟨_, ha'⟩)))
    (fun q hq => (areControlled_stripForms d q hq).1) hf.2.1 hm hn (u := ⟨ξ, hξ⟩) hξ0 hpos hℓ
  exact ⟨h1, h2.trans hε'⟩

end FloerAnalysis.Orientation
