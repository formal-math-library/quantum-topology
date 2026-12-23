/-
Half turns of the strip for square integrable paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Turn
import Canon.Lemmas.FloerAnalysis.SquareStrip.CoherentSigns
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameMaps
import Canon.Lemmas.FloerAnalysis.SquareStrip.PhaseTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.KeptValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowClocks

/-!
# Half turns of the strip

The half turn of the strip exchanges the edges and the ends. It carries the normal forms of the
Cauchy-Riemann operators to normal forms, with the opposite sign, and rotations of the values to
rotations.

## Main result

* `FloerAnalysis.Orientation.exists_turnedSigns`: **coherent signs on the turned strip.**
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory HeegaardFloer
open FarFloer.Signs
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation

variable {d : ℕ}

private theorem measurePreserving_flip : MeasurePreserving (fun s : ℝ => 1 - s)
    (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) := by
  have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  rwa [preimage_const_sub_Icc, sub_self, sub_zero] at h1

private def flipMap (d : ℕ) : IntervalFunctions d 0 1 →ₗᵢ[ℝ] IntervalFunctions d 0 1 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun s : ℝ => 1 - s) measurePreserving_flip

private theorem coeFn_flipMap (f : IntervalFunctions d 0 1) :
    flipMap d f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun s => f (1 - s) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_flip

private theorem flipMap_flipMap (f : IntervalFunctions d 0 1) : flipMap d (flipMap d f) = f := by
  refine Lp.ext ((coeFn_flipMap _).trans ?_)
  filter_upwards [measurePreserving_flip.quasiMeasurePreserving.ae (coeFn_flipMap f)] with s hs
  rw [hs, sub_sub_cancel]

/-- **The flip of the interval** exchanges its ends. -/
def flipInterval (d : ℕ) : IntervalFunctions d 0 1 ≃ₗᵢ[ℝ] IntervalFunctions d 0 1 where
  toFun := flipMap d
  invFun := flipMap d
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := flipMap_flipMap
  right_inv := flipMap_flipMap
  norm_map' := (flipMap d).norm_map

theorem coeFn_flipInterval (f : IntervalFunctions d 0 1) :
    flipInterval d f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun s => f (1 - s) :=
  coeFn_flipMap f

/-- The half turn of the paths. -/
def turnedPath (d : ℕ) :
    SquarePaths (IntervalFunctions d 0 1) ≃ₗᵢ[ℝ] SquarePaths (IntervalFunctions d 0 1) :=
  turnPath (show (-1 : ℝ) * -1 = 1 by norm_num) (flipInterval d)

/-- **Half turns of functions on the strip.** -/
theorem turnedPath_stripPath (f : targetSubmodule d) :
    turnedPath d (stripPath f) = stripPath ⟨turnBack d f, turnBack_mem_stripTargets f.2⟩ := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ t : ℝ, stripPath f (-1 * t) = stripSlice f (-1 * t) := by
    simpa only [neg_one_mul] using (Measure.measurePreserving_neg
      (volume : Measure ℝ)).quasiMeasurePreserving.ae (coeFn_stripPath f)
  filter_upwards [coeFn_turnPath (show (-1 : ℝ) * -1 = 1 by norm_num) (flipInterval d)
    (stripPath f), h1, coeFn_stripPath ⟨turnBack d f, turnBack_mem_stripTargets f.2⟩]
    with t h2 h3 h4
  refine h2.trans ?_
  rw [h3, h4]
  refine Lp.ext ((coeFn_flipInterval _).trans ?_)
  filter_upwards [measurePreserving_flip.quasiMeasurePreserving.ae (coeFn_stripSlice f (-1 * t)),
    coeFn_stripSlice ⟨turnBack d f, turnBack_mem_stripTargets f.2⟩ t] with s h5 h6
  rw [h5, h6]
  rw [turnBack_apply, StripTurn.turn_apply, neg_one_mul]

/-- Turned unknowns. -/
private theorem squareEmb_turnBack (u : sectionSubmodule d) :
    squareEmb d ⟨turnBack d u, turnBack_mem_stripSections u.2⟩ =
      -turnedPath d (squareEmb d u) + (2 * intervalMass 0 1) • turnedPath d (sectionPath d u) := by
  have h1 : sectionPath d u = stripPath (Submodule.inclusion sectionSubmodule_le u) := rfl
  rw [h1, turnedPath_stripPath, squareEmb, LinearMap.comp_apply, LinearMap.comp_apply, squareTarget,
    LinearMap.comp_apply, LinearMap.comp_apply, turnedPath_stripPath, ← map_neg, ← map_smul,
    ← map_add]
  refine congrArg stripPath (Subtype.ext (funext fun p => ?_))
  change -(Complex.I • modelOperator (squarePotential d) (turnBack d u) p) =
    - -(Complex.I • modelOperator (squarePotential d) u (StripTurn.turn p)) +
      (2 * intervalMass 0 1) • (u : ℝ × ℝ → Fin d → ℂ) (StripTurn.turn p)
  by_cases hp : p ∈ strip
  · have h2 (v : ℝ × ℝ) : fderivWithin ℝ (turnBack d u) strip p v =
        -fderivWithin ℝ (u : ℝ × ℝ → Fin d → ℂ) strip (StripTurn.turn p) v :=
      fderivWithin_turn_apply hp v
    rw [modelOperator, fieldOperator_apply _ _ _ hp, fieldOperator_apply _ _ _
      (StripTurn.turn_mem_strip_iff.2 hp), h2, h2, squarePotential_apply, squarePotential_apply,
      turnBack_apply, Gauge.mulI_apply, Gauge.mulI_apply, Complex.coe_smul]
    simp only [smul_add, smul_neg, smul_comm Complex.I (intervalMass 0 1), smul_smul Complex.I,
      Complex.I_mul_I]
    module
  · have h2 : StripTurn.turn p ∉ strip := fun h => hp (StripTurn.turn_mem_strip_iff.1 h)
    rw [modelOperator, fieldOperator_of_notMem _ _ _ hp, fieldOperator_of_notMem _ _ _ h2,
      u.2.1.1 _ h2, smul_zero, smul_zero, neg_zero, neg_zero, add_zero]

theorem turnedPath_symm : (turnedPath d).symm = turnedPath d :=
  turnPath_symm _ _

private theorem turnedPath_sectionPath (u : sectionSubmodule d) :
    turnedPath d (sectionPath d u) =
      sectionPath d ⟨turnBack d u, turnBack_mem_stripSections u.2⟩ :=
  turnedPath_stripPath _

/-- The Green operator of the turned paths. -/
private def turnedGreen (d : ℕ) : PathOperator (IntervalFunctions d 0 1) :=
  (turnedPath d).toContinuousLinearEquiv.conjContinuousAlgEquiv (stripGreen d)

private theorem turnedGreen_apply (f : SquarePaths (IntervalFunctions d 0 1)) :
    turnedGreen d (turnedPath d f) = turnedPath d (stripGreen d f) :=
  conj_turnPath_apply _ _ _ _

/-- The equation of the Green operator of the turned paths. -/
private theorem turnedGreen_eq (f : SquarePaths (IntervalFunctions d 0 1)) :
    turnedGreen d f = -stripGreen d f +
      (2 * intervalMass 0 1) • stripGreen d (turnedGreen d f) := by
  have h1 (f : SquarePaths (IntervalFunctions d 0 1)) :
      turnedGreen d (turnedPath d f) = -stripGreen d (turnedPath d f) +
        (2 * intervalMass 0 1) • stripGreen d (turnedGreen d (turnedPath d f)) := by
    refine congrFun ((denseRange_squareEmb d).equalizer (g := fun f => turnedGreen d (turnedPath d f))
      (h := fun f => -stripGreen d (turnedPath d f) +
        (2 * intervalMass 0 1) • stripGreen d (turnedGreen d (turnedPath d f)))
        (by fun_prop) (by fun_prop) (funext fun u => ?_)) f
    have h2 := congrArg (stripGreen d) (squareEmb_turnBack u)
    rw [timeGreen_squareEmb, ← turnedPath_sectionPath, map_add, map_neg, map_smul] at h2
    simpa only [Function.comp_apply, turnedGreen_apply, timeGreen_squareEmb] using h2
  simpa using h1 ((turnedPath d).symm f)

/-- The same equation in the other order. -/
private theorem turnedGreen_eq' (f : SquarePaths (IntervalFunctions d 0 1)) :
    turnedGreen d f = -stripGreen d f +
      (2 * intervalMass 0 1) • turnedGreen d (stripGreen d f) := by
  have h1 (f : SquarePaths (IntervalFunctions d 0 1)) : turnedPath d (turnedPath d f) = f := by
    conv_lhs => rw [← turnedPath_symm]
    exact (turnedPath d).symm_apply_apply f
  have h2 (f : SquarePaths (IntervalFunctions d 0 1)) :
      turnedGreen d f = turnedPath d (stripGreen d (turnedPath d f)) := by
    rw [← turnedGreen_apply, h1]
  have h3 := congrArg (turnedPath d) (turnedGreen_eq (turnedPath d f))
  rw [turnedGreen_apply, h1, map_add, map_neg, map_smul, ← h2, ← h2] at h3
  exact eq_neg_add_of_add_eq ((congrArg (· + turnedGreen d f) h3).trans (by abel))

private theorem greenOperator_mass (R : PathOperator (IntervalFunctions d 0 1))
    (f : SquarePaths (IntervalFunctions d 0 1)) :
    greenOperator R (.const ℝ (-(2 * intervalMass 0 1) • .id ℝ _)) f =
      f - (2 * intervalMass 0 1) • R f := by
  have h2 : fibreMul volume 2 (.const ℝ (-(2 * intervalMass 0 1) • .id ℝ _)) (R f) =
      -(2 * intervalMass 0 1) • R f := by
    refine Lp.ext ((coeFn_fibreMul _ _).trans ?_)
    filter_upwards [Lp.coeFn_smul (-(2 * intervalMass 0 1)) (R f)] with t ht
    rw [ht]
    rfl
  rw [greenOperator, add_apply, ContinuousLinearMap.comp_apply, h2, neg_smul, ← sub_eq_add_neg]
  rfl

/-- The operator which leads back to the first Green operator. -/
private theorem exists_equiv (d : ℕ) : ∃ G : SquarePaths (IntervalFunctions d 0 1) ≃L[ℝ]
    SquarePaths (IntervalFunctions d 0 1), G.toContinuousLinearMap =
      greenOperator (turnedGreen d) (.const ℝ (-(2 * intervalMass 0 1) • .id ℝ _)) ∧
        turnedGreen d ∘L G.symm.toContinuousLinearMap = -stripGreen d := by
  refine ⟨.equivOfInverse (greenOperator (turnedGreen d) (.const ℝ (-(2 * intervalMass 0 1) •
    .id ℝ _))) (greenOperator (stripGreen d) (.const ℝ (-(2 * intervalMass 0 1) • .id ℝ _)))
      (fun f => ?_) (fun f => ?_), rfl, ContinuousLinearMap.ext fun f => ?_⟩
  · rw [greenOperator_mass, greenOperator_mass, map_sub, map_smul]
    have h3 : (2 * intervalMass 0 1) • stripGreen d (turnedGreen d f) =
        turnedGreen d f + stripGreen d f := by
      conv_rhs => rw [turnedGreen_eq f]
      abel
    rw [h3]
    module
  · rw [greenOperator_mass, greenOperator_mass, map_sub, map_smul]
    have h3 : (2 * intervalMass 0 1) • turnedGreen d (stripGreen d f) =
        turnedGreen d f + stripGreen d f := by
      conv_rhs => rw [turnedGreen_eq' f]
      abel
    rw [h3]
    module
  · show turnedGreen d (greenOperator (stripGreen d) _ f) = -stripGreen d f
    rw [greenOperator_mass, map_sub, map_smul, sub_eq_iff_eq_add]
    exact turnedGreen_eq' f

/-- The turned terms of potentials. -/
private theorem IsSliceTerm.apply_flip {A A' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {β β' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} (h : IsSliceTerm A β)
    (h' : IsSliceTerm A' β') (hA : ∀ s, A' s = -A (1 - s)) (f : IntervalFunctions d 0 1) :
    β' (flipInterval d f) =
      -(flipInterval d (β f) + (2 * intervalMass 0 1) • flipInterval d f) := by
  have h1 : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun s => hermitian d ((hermitian d).symm (f s)) :=
    .of_forall fun s => ((hermitian d).apply_symm_apply _).symm
  have h2 := measurePreserving_flip.quasiMeasurePreserving.ae (h h1)
  have h3 : flipInterval d f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun s => hermitian d ((hermitian d).symm (f (1 - s))) := by
    filter_upwards [coeFn_flipInterval f] with s hs
    rw [hs, (hermitian d).apply_symm_apply]
  refine Lp.ext ((h' h3).trans ?_)
  filter_upwards [h2, h3, coeFn_flipInterval (β f),
    Lp.coeFn_neg (flipInterval d (β f) + (2 * intervalMass 0 1) • flipInterval d f),
    Lp.coeFn_add (flipInterval d (β f)) ((2 * intervalMass 0 1) • flipInterval d f),
    Lp.coeFn_smul (2 * intervalMass 0 1) (flipInterval d f)] with s h4 h5 h6 h7 h8 h9
  rw [h7, Pi.neg_apply, h8, Pi.add_apply, h9, Pi.smul_apply, h6, h4, h5, ← map_smul, ← map_add,
    ← map_neg, hA, squarePotential_apply, squarePotential_apply]
  refine congrArg (hermitian d) ?_
  simp only [neg_apply, smul_sub, smul_neg, Complex.coe_smul,
    smul_comm Complex.I (intervalMass 0 1), smul_smul Complex.I, Complex.I_mul_I]
  module

section Turned

variable {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {b b' : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
  (hS : ∀ p, S' p = -S (StripTurn.turn p)) (hb : ∀ x, IsSliceTerm (fun s => S (s, x)) (b x))
  (hb' : ∀ x, IsSliceTerm (fun s => S' (s, x)) (b' x))
include hS hb hb'

/-- The turned terms of potentials on the strip. -/
private theorem fibreMul_turnedPath (f : SquarePaths (IntervalFunctions d 0 1)) :
    fibreMul volume 2 b' (turnedPath d f) =
      -(turnedPath d (fibreMul volume 2 b f) + (2 * intervalMass 0 1) • turnedPath d f) := by
  have h1 (f) := coeFn_turnPath (show (-1 : ℝ) * -1 = 1 by norm_num) (flipInterval d) f
  have h2 : ∀ᵐ t : ℝ, fibreMul volume 2 b f (-1 * t) = b (-1 * t) (f (-1 * t)) := by
    simpa only [neg_one_mul] using (Measure.measurePreserving_neg
      (volume : Measure ℝ)).quasiMeasurePreserving.ae (coeFn_fibreMul b f)
  refine Lp.ext ((coeFn_fibreMul _ _).trans ?_)
  filter_upwards [h1 f, h2, h1 (fibreMul volume 2 b f), Lp.coeFn_neg (turnedPath d
    (fibreMul volume 2 b f) + (2 * intervalMass 0 1) • turnedPath d f), Lp.coeFn_add (turnedPath d
    (fibreMul volume 2 b f)) ((2 * intervalMass 0 1) • turnedPath d f),
    Lp.coeFn_smul (2 * intervalMass 0 1) (turnedPath d f)] with t h3 h4 h5 h6 h7 h8
  have h9 := IsSliceTerm.apply_flip (hb (-1 * t)) (hb' t) (fun s => (hS _).trans
    (by rw [StripTurn.turn_apply, neg_one_mul])) (f (-1 * t))
  change b' t (turnPath _ _ f t) = _
  rw [h3, h9, h6, Pi.neg_apply, h7, Pi.add_apply, h8, Pi.smul_apply]
  change _ = -(turnPath _ _ (fibreMul volume 2 b f) t + _ • turnPath _ _ f t)
  rw [h5, h3, h4]

/-- Operators with clocks on the turned strip. -/
private theorem clockOperator_turned {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] F}
    {G : SquarePaths (IntervalFunctions d 0 1) ≃L[ℝ] SquarePaths (IntervalFunctions d 0 1)}
    (hG : G.toContinuousLinearMap =
      greenOperator (turnedGreen d) (.const ℝ (-(2 * intervalMass 0 1) • .id ℝ _)))
    (hG1 : turnedGreen d ∘L G.symm.toContinuousLinearMap = -stripGreen d)
    (f : SquarePaths (IntervalFunctions d 0 1)) :
    clockOperator (stripGreen d) b'
      (-(θ ∘L (turnedPath d).toContinuousLinearEquiv.toContinuousLinearMap))
        (G (turnedPath d f)) =
      (turnedPath d (clockOperator (stripGreen d) b θ f).1,
        (clockOperator (stripGreen d) b θ f).2) := by
  have h1 : stripGreen d (G (turnedPath d f)) = -turnedPath d (stripGreen d f) := by
    rw [← turnedGreen_apply, eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero]
    have h2 := DFunLike.congr_fun hG1 (G (turnedPath d f))
    change turnedGreen d (G.symm (G (turnedPath d f))) = _ at h2
    rw [G.symm_apply_apply] at h2
    exact h2.symm
  have h2 : G (turnedPath d f) =
      turnedPath d f - (2 * intervalMass 0 1) • turnedPath d (stripGreen d f) := by
    rw [← turnedGreen_apply, ← greenOperator_mass, ← hG]
    rfl
  have h3 : turnedPath d (turnedPath d (stripGreen d f)) = stripGreen d f := by
    conv_lhs => rw [← turnedPath_symm]
    exact (turnedPath d).symm_apply_apply _
  refine Prod.ext ?_ ?_
  · change G (turnedPath d f) + fibreMul volume 2 b' (stripGreen d (G (turnedPath d f))) =
      turnedPath d (f + fibreMul volume 2 b (stripGreen d f))
    rw [h1, map_neg, fibreMul_turnedPath hS hb hb', h2, map_add]
    abel
  · change -θ (turnedPath d (stripGreen d (G (turnedPath d f)))) = θ (stripGreen d f)
    rw [h1, map_neg, map_neg, neg_neg, h3]

/-- Invertible operators with clocks are invertible on the turned strip. -/
theorem isInvertible_clockOperator_turned {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] F}
    (hi : (clockOperator (stripGreen d) b θ).IsInvertible) :
    (clockOperator (stripGreen d) b'
      (-(θ ∘L (turnedPath d).toContinuousLinearEquiv.toContinuousLinearMap))).IsInvertible := by
  obtain ⟨G, hG, hG1⟩ := exists_equiv d
  let e := (turnedPath d).toContinuousLinearEquiv
  have h1 : clockOperator (stripGreen d) b' (-(θ ∘L e.toContinuousLinearMap)) =
      (e.prodCongr (.refl ℝ F)).toContinuousLinearMap ∘L clockOperator (stripGreen d) b θ ∘L
        (G.symm.trans e.symm).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun f => ?_
    obtain ⟨g, rfl⟩ := (e.trans G).surjective f
    refine (clockOperator_turned hS hb hb' hG hG1 g).trans ?_
    change _ = e.prodCongr (.refl ℝ F) (clockOperator (stripGreen d) b θ
      (e.symm (G.symm (G (e g)))))
    rw [G.symm_apply_apply, e.symm_apply_apply]
    rfl
  rw [h1]
  exact ContinuousLinearMap.isInvertible_equiv.comp (hi.comp ContinuousLinearMap.isInvertible_equiv)

end Turned

/-- Flipped functions are multiplied by flipped maps. -/
private theorem flipInterval_fibreMul
    {M N : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hN : ∀ s v, N s v = M (1 - s) v) (f : IntervalFunctions d 0 1) :
    fibreMul (volume.restrict (Icc 0 1)) 2 N (flipInterval d f) =
      flipInterval d (fibreMul (volume.restrict (Icc 0 1)) 2 M f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul N (flipInterval d f), coeFn_flipInterval f,
    coeFn_flipInterval (fibreMul (volume.restrict (Icc 0 1)) 2 M f),
    measurePreserving_flip.quasiMeasurePreserving.ae (coeFn_fibreMul M f)] with s h1 h2 h3 h4
  rw [h1, h2, h3, h4, hN]

/-- **Coherent signs on the turned strip**, which are kept by rotations with a phase `φ` if they are
kept by those with the phase `φ (1 - s)` before. -/
theorem exists_turnedSigns {𝓧 : Type*} {A A' : 𝓧 × ℤ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ s x, A' s x = -A s (1 - x))
    {β β' : 𝓧 × ℤ → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hβ : ∀ s, IsSliceTerm (A s) (β s)) (hβ' : ∀ s, IsSliceTerm (A' s) (β' s)) {e : Fin d → ℝ}
    {φ φ' ψ ψ' : ℝ →ᵇ ℝ} (hψ : ∀ s, φ s = ψ (1 - s)) (hψ' : ∀ s, φ' s = -ψ' (1 - s))
    {τ : 𝓧 × ℤ → 𝓧 × ℤ → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))}
    (h : IsTurnedLine (one_mul (1 : ℝ)) (stripGreen d) β (phaseTurn e ψ) (phaseTerm e ψ ψ') τ)
    (hσ : (-1 : ℝ) * -1 = 1) :
    ∃ τ', IsTurnedLine hσ (stripGreen d) β' (phaseTurn e φ) (phaseTerm e φ φ') τ' ∧
      ∀ {s t n} {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        {b b' : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
        {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] Fin n → ℝ},
        (∀ p, S' p = -S (StripTurn.turn p)) →
        (∀ x, IsSliceTerm (fun s => S (s, x)) (b x)) →
        (∀ x, IsSliceTerm (fun s => S' (s, x)) (b' x)) →
          τ' s t (clockOperator (stripGreen d) b'
            (-(θ ∘L (turnedPath d).toContinuousLinearEquiv.toContinuousLinearMap)) ∘L
              .fst ℝ _ (Fin 0 → ℝ)) =
                τ s t (clockOperator (stripGreen d) b θ ∘L .fst ℝ _ (Fin 0 → ℝ)) := by
  obtain ⟨G, hG, hG1⟩ := exists_equiv d
  have hturn (s : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
      phaseField e φ s v = phaseField e ψ (1 - s) v := by
    obtain ⟨v, rfl⟩ := (hermitian d).surjective v
    rw [phaseField_apply, phaseField_apply, hψ]
  have hterm (f : IntervalFunctions d 0 1) :
      phaseTerm e φ φ' (flipInterval d f) = -flipInterval d (phaseTerm e ψ ψ' f) := by
    have h1 (s : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
        speedField e φ' s v = -speedField e ψ' (1 - s) v := by
      obtain ⟨v, rfl⟩ := (hermitian d).surjective v
      rw [speedField_apply, speedField_apply, hψ', neg_smul, neg_neg, map_neg, neg_neg]
    refine (flipInterval_fibreMul (M := -(speedField e ψ' * phaseField e ψ)) (fun s v => ?_)
      f).trans ?_
    · change speedField e φ' s (phaseField e φ s v) =
        -speedField e ψ' (1 - s) (phaseField e ψ (1 - s) v)
      rw [h1, hturn]
    · rw [map_neg, neg_apply, map_neg]
      rfl
  have h1 := ((h.turned (show (-1 : ℝ) * -1 = 1 by norm_num) hσ (mul_one (-1 : ℝ)).symm
    (flipInterval d) (v' := phaseTurn e φ) (flipInterval_fibreMul hturn)).comp_symm hG
      ((Commute.one_right _).smul_right _)).neg
  have h2 : -(turnedGreen d ∘L G.symm.toContinuousLinearMap) = stripGreen d := by
    rw [hG1, neg_neg]
  have h3 (s : 𝓧 × ℤ) : -((flipInterval d).toContinuousLinearEquiv.conjContinuousAlgEquiv (β s) -
      -(2 * intervalMass 0 1) • .id ℝ _) = β' s := by
    refine ContinuousLinearMap.ext fun f => ?_
    obtain ⟨f, rfl⟩ := (flipInterval d).surjective f
    rw [IsSliceTerm.apply_flip (hβ s) (hβ' s) (hA s)]
    change -(flipInterval d (β s ((flipInterval d).symm (flipInterval d f))) -
      -(2 * intervalMass 0 1) • flipInterval d f) = _
    rw [LinearIsometryEquiv.symm_apply_apply, neg_smul, sub_neg_eq_add]
  have h4 : -(flipInterval d).toContinuousLinearEquiv.conjContinuousAlgEquiv (phaseTerm e ψ ψ') =
      phaseTerm e φ φ' := by
    refine ContinuousLinearMap.ext fun f => ?_
    obtain ⟨f, rfl⟩ := (flipInterval d).surjective f
    rw [hterm]
    change -flipInterval d (phaseTerm e ψ ψ' ((flipInterval d).symm (flipInterval d f))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  change IsTurnedLine hσ (-(turnedGreen d ∘L G.symm.toContinuousLinearMap)) _ _ _ _ at h1
  simp only [h2, h3, h4] at h1
  refine ⟨_, h1, fun {s t n S S' b b' θ} hS hb hb' => ?_⟩
  have h4 : clockOperator (stripGreen d) b'
      (-(θ ∘L (turnedPath d).toContinuousLinearEquiv.toContinuousLinearMap)) ∘L
        .fst ℝ _ (Fin 0 → ℝ) = carried G (.refl ℝ _) (carried
          (turnedPath d).toContinuousLinearEquiv (turnedPath d).toContinuousLinearEquiv
            (clockOperator (stripGreen d) b θ ∘L .fst ℝ _ (Fin 0 → ℝ))) := by
    refine ContinuousLinearMap.ext fun u => ?_
    obtain ⟨f, hf⟩ := ((turnedPath d).toEquiv.trans G.toEquiv).surjective u.1
    have h5 : u = (G (turnedPath d f), u.2) := Prod.ext hf.symm rfl
    rw [h5]
    refine (clockOperator_turned hS hb hb' hG hG1 f).trans ?_
    change _ = carried (turnedPath d).toContinuousLinearEquiv (turnedPath d).toContinuousLinearEquiv
      (clockOperator (stripGreen d) b θ ∘L .fst ℝ _ (Fin 0 → ℝ))
        (G.symm (G (turnedPath d f)), u.2)
    rw [G.symm_apply_apply]
    change _ = (turnedPath d (clockOperator (stripGreen d) b θ
      ((turnedPath d).symm (turnedPath d f))).1, (clockOperator (stripGreen d) b θ
        ((turnedPath d).symm (turnedPath d f))).2)
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [h4]
  exact (BorderFunction.carried_apply _ _ _ _).trans (BorderFunction.carried_apply _ _ _ _)

end FloerAnalysis.Orientation
