/-
A system of signs of the normal forms restricted to the forms with a crossing at any angle added.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem

/-!
# Sign systems along a crossing at any angle

A stabilisation adds a last component with the angle `θ` of the new crossing at both ends.
Restricted to these normal forms, a normalised system of signs in dimension `d + 1` is one in
dimension `d`.  For `θ = -π/2` these are the systems of `FarFloer.Signs.restrictSigns`.

## Main definitions

* `Supplements.ContactIndependence.withAngle`: an angle added.
* `Supplements.ContactIndependence.angleSigns`: the restricted system.

## Main results

* `Supplements.ContactIndependence.isSignSystem_angleSigns`,
  `Supplements.ContactIndependence.isNormalised_angleSigns`: it is a normalised system.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace Supplements.ContactIndependence

variable {d : ℕ} {θ : ℝ}

/-- The angles with one more last. -/
def withAngle (θ : ℝ) (a : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.snoc a θ

/-- Generic angles stay generic. -/
theorem isGeneric_withAngle (hθ : IsGeneric fun _ : Fin 1 => θ) {a : Fin d → ℝ}
    (ha : IsGeneric a) :
    IsGeneric (withAngle θ a) := fun k => by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simpa [withAngle] using hθ 0
  · simpa [withAngle] using ha i

/-- Turning the first component commutes with adding the crossing. -/
theorem shiftEnd_withAngle (hd : 0 < d) (k : ℤ) (a : Fin d → ℝ) :
    shiftEnd k (withAngle θ a) = withAngle θ (shiftEnd k a) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [withAngle, shiftEnd, hd.ne']
  · simp [withAngle, shiftEnd]

/-- The diagonal terms split. -/
theorem diagI_withAngle (a : Fin d → ℝ) :
    diagI (withAngle θ a) = blockMap (lastSplitting d) (diagI a) (diagI (fun _ => θ)) := by
  ext z k
  refine Fin.lastCases ?_ (fun i => ?_) k <;>
    simp [blockMap, lastSplitting, FibreSplitting.inl, FibreSplitting.inr, FibreSplitting.fst,
      FibreSplitting.snd, diagI, CR.diagTerm_apply, withAngle, Fin.init]

/-- Rotations split. -/
theorem endRotation_withAngle (a : Fin d → ℝ) (s : ℝ) : TR.endRotation (withAngle θ a) s =
    blockMap (lastSplitting d) (TR.endRotation a s) (TR.endRotation (fun _ => θ) s) := by
  ext z k
  refine Fin.lastCases ?_ (fun i => ?_) k <;>
    simp [blockMap, lastSplitting, FibreSplitting.inl, FibreSplitting.inr, FibreSplitting.fst,
      FibreSplitting.snd, TR.endRotation_apply, withAngle, Fin.init]

/-- A potential with the crossing added. -/
def anglePotential (θ : ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  blockMap (lastSplitting d) (S p) (diagI (fun _ => θ))

/-- The signs of the lifted borders of the normal forms with the crossing added. -/
def angleSigns (θ : ℝ) (sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →
      (ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) → StripBorder (d + 1) → ℤ)
    (a b : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d) : ℤ :=
  sgn (withAngle θ a) (withAngle θ b) (anglePotential θ S) (liftBorder (lastSplitting d) f)

variable {a b : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}

/-- A potential with the crossing added is a potential. -/
theorem isPotential_angle (hS : IsPotential a b S) :
    IsPotential (withAngle θ a) (withAngle θ b) (anglePotential θ S) :=
  isPotential_of_endLimits ((contDiff_blockMap _ _).comp_contDiffOn hS.contDiffOn)
    ((hS.endLimit_left.comp_contDiff (contDiff_blockMap _ _)).congr_limit fun _ _ =>
      diagI_withAngle a)
    ((hS.endLimit_right.comp_contDiff (contDiff_blockMap _ _)).congr_limit fun _ _ =>
      diagI_withAngle b)

/-- A lifted framing frames the normal form with the crossing added. -/
theorem isModelFraming_liftBorder_angle (hθ : IsGeneric fun _ : Fin 1 => θ)
    (hf : IsModelFraming f S) :
    IsModelFraming (liftBorder (lastSplitting d) f) (anglePotential θ S) :=
  isFraming_liftBorder _ hθ (fun p _ => mulI_eq_block p) (fun _ _ => rfl) hf

/-- A turn commutes with adding the crossing. -/
theorem anglePotential_turnPotential (hd : 0 < d) (k : ℤ) :
    anglePotential θ (turnPotential k S) = turnPotential k (anglePotential θ S) := by
  funext q
  simp only [anglePotential, turnPotential, ← ContinuousLinearMap.mul_def,
    endRotation_shiftEnd_succ hd, blockMap_mul,
    diagI_shiftEnd_succ hd, blockMap_add, one_mul, mul_one, add_zero]

variable {sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →
  (ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) → StripBorder (d + 1) → ℤ}

/-- The restricted signs orient the normal forms. -/
theorem isModelSign_angleSigns (hθ : IsGeneric fun _ : Fin 1 => θ) (hs : IsModelSigns sgn)
    (ha : IsGeneric a) (hb : IsGeneric b) : IsModelSign a b (angleSigns θ sgn a b) := by
  have h := hs _ _ (isGeneric_withAngle hθ ha) (isGeneric_withAngle hθ hb)
  refine ⟨fun S f hS hf => h.eq_one_or _ _ (isPotential_angle hS)
    (isModelFraming_liftBorder_angle hθ hf), fun S f g hS hf hg => ?_, fun S f g σ hS hc hf hg hσ => ?_⟩
  · refine (h.mul_relSign _ _ _ (isPotential_angle hS) (isModelFraming_liftBorder_angle hθ hf)
      (isModelFraming_liftBorder_angle hθ hg)).trans (congrArg _ ?_)
    exact relSign_liftBorder _ hθ (fun p _ => mulI_eq_block p) (fun _ _ => rfl)
      hf hg
  · exact h.transport (fun τ => anglePotential θ (S τ)) _ _ σ
      (fun τ hτ => isPotential_angle (hS τ hτ)) (isSupContinuous_blockMap _ hc _)
      (isModelFraming_liftBorder_angle hθ hf) (isModelFraming_liftBorder_angle hθ hg)
      (transportSign_liftBorder _ hθ (A := fun _ _ => Gauge.mulI d) (B := S)
        (A' := fun _ _ => Gauge.mulI (d + 1)) (B' := fun τ => anglePotential θ (S τ))
        (fun _ _ p _ => mulI_eq_block p) (fun _ _ _ _ => rfl) hf hg hσ)

/-- **The restricted signs form a system.** -/
theorem isSignSystem_angleSigns (hθ : IsGeneric fun _ : Fin 1 => θ) (hd : 0 < d)
    (hs : IsSignSystem sgn) : IsSignSystem (angleSigns θ sgn) where
  isModelSign _ _ ha hb := isModelSign_angleSigns hθ hs.isModelSign ha hb
  translate a b ha hb S f t hS hf := by
    have h := hs.translate _ _ (isGeneric_withAngle hθ ha) (isGeneric_withAngle hθ hb) _ _ t
      (isPotential_angle hS) (isModelFraming_liftBorder_angle hθ hf)
    rw [← liftBorder_transport (o := stripShift t) (b := stripShift (-t)) (o' := stripShift t)
      (b' := stripShift (-t)) (lastSplitting d) (fun _ => rfl) fun _ => rfl] at h
    exact h
  turn a b ha hb S f k hS hf := by
    have h := hs.turn _ _ (isGeneric_withAngle hθ ha) (isGeneric_withAngle hθ hb) _ _ k
      (isPotential_angle hS) (isModelFraming_liftBorder_angle hθ hf)
    rw [shiftEnd_withAngle hd, shiftEnd_withAngle hd, ← anglePotential_turnPotential hd,
      ← liftBorder_transport (o := turnSection k) (b := turnSection (-k)) (lastSplitting d)
        (inclSection_turnSection hd k) (projSection_turnSection hd (-k))] at h
    exact h
  glue a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf' := by
    have hstat : ∀ {a b : Fin d → ℝ} {S}, IsStatic a b R S →
        IsStatic (withAngle θ a) (withAngle θ b) R (anglePotential θ S) := fun {a b S} h s t =>
      ⟨fun ht => by rw [anglePotential, (h s t).1 ht, diagI_withAngle],
        fun ht => by rw [anglePotential, (h s t).2 ht, diagI_withAngle]⟩
    obtain ⟨T₀, hT⟩ := hs.glue _ _ _ (isGeneric_withAngle hθ ha) (isGeneric_withAngle hθ hb)
      (isGeneric_withAngle hθ hc) R _ _ _ _ (isPotential_angle hS) (hstat hR)
      (isPotential_angle hS') (hstat hR') (isModelFraming_liftBorder_angle hθ hf)
      (isModelFraming_liftBorder_angle hθ hf')
    obtain ⟨T₁, hT₁⟩ := (exists_isSignSystem d).choose_spec.glue a b c ha hb hc R S S' f f' hS hR
      hS' hR' hf hf'
    refine ⟨max T₀ T₁, fun T hT' => ⟨(hT₁ T ((le_max_right _ _).trans hT')).1, ?_⟩⟩
    have e : glueField (anglePotential θ S) (anglePotential θ S') T =
        anglePotential θ (glueField S S' T) := funext fun q => by
      simp only [glueField, anglePotential]
      split_ifs <;> rfl
    have h := (hT T ((le_max_left _ _).trans hT')).2
    rw [e, ← liftBorder_gluedBorder] at h
    exact h

/-- **The restricted system is normalised.** -/
theorem isNormalised_angleSigns (hθ : IsGeneric fun _ : Fin 1 => θ) (hd : 0 < d)
    (hs : IsNormalised sgn) : IsNormalised (angleSigns θ sgn) := by
  intro a b ha hb n S S' M p v h f Q hf hQ
  set e := lastSplitting d
  set M' := fun q => blockMap e (M q) 1 with hM'
  have hM'c : ContDiffOn ℝ ∞ M' strip := (contDiff_blockMap e 1).comp_contDiffOn h.contDiffOn
  have hI : IsInsertion (withAngle θ a) (withAngle θ b) (anglePotential θ S)
      (anglePotential θ S') M' p fun k => (v k).comp e.fst := by
    refine
      { potential := isPotential_angle h.potential
        potential' := shiftEnd_withAngle hd (n : ℤ) b ▸ isPotential_angle h.potential'
        contDiffOn := hM'c
        map_smul_I := fun q hq w => ?_
        edges := fun t => ?_
        left := ((h.endLimit_left.comp_contDiff (contDiff_blockMap e 1)).congr_limit
          fun s _ => ?_).convergesAtEnd
        right := ((h.endLimit_right.comp_contDiff (contDiff_blockMap e 1)).congr_limit
          fun s _ => ?_).convergesAtEnd
        injective := h.injective
        interior := h.interior
        bijective := fun q hq hqp => ?_
        surjective := fun k z => ?_
        eq_zero_iff := fun k w => ?_
        simpleZero := fun k => ?_
        apply_smul_I := fun k w => ?_
        operator_comp := fun ξ hξ => ?_ }
    · simp only [hM', blockMap, add_apply, ContinuousLinearMap.comp_apply]
      rw [smul_add, show e.fst (Complex.I • w) = Complex.I • e.fst w from
          map_smul ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin 1 → ℂ)).comp
            e.equiv.symm.toContinuousLinearMap) Complex.I w,
        show e.snd (Complex.I • w) = Complex.I • e.snd w from
          map_smul ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin 1 → ℂ)).comp
            e.equiv.symm.toContinuousLinearMap) Complex.I w,
        h.map_smul_I q hq, e.inl_smul_I]
      simp [e.inr_smul_I]
    · simp only [hM', (h.edges t).1, (h.edges t).2]
      exact ⟨blockMap_one e, blockMap_one e⟩
    · rw [zeroRotation_zero]
      exact (blockMap_one e).symm
    · exact endRotation_shiftEnd_succ hd _ s
    · obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hq hqp)
      refine ContinuousLinearMap.isUnit_iff_bijective.1
        ⟨⟨M' q, blockMap e ↑u⁻¹ 1, ?_, ?_⟩, rfl⟩ <;>
        simp [hM', ← hu, blockMap_mul, blockMap_one]
    · obtain ⟨w, hw⟩ := h.surjective k z
      exact ⟨e.inl w, by simpa using hw⟩
    · constructor
      · intro hw
        obtain ⟨z, hz⟩ := (h.eq_zero_iff k _).1 (show v k (e.fst w) = 0 from hw)
        exact ⟨e.inl z + e.inr (e.snd w), by simp [hM', hz]⟩
      · rintro ⟨z, rfl⟩
        exact (h.eq_zero_iff k _).2 ⟨e.fst z, by simp [hM']⟩
    · obtain ⟨w, hw0, hw1, hw2⟩ := h.simpleZero k
      have hp : p k ∈ strip := ⟨Ioo_subset_Icc_self (h.interior k).1, mem_univ _⟩
      have hd' : ∀ r, (v k).comp e.fst (fderivWithin ℝ M' strip (p k) r (e.inl w)) =
          v k (fderivWithin ℝ M strip (p k) r w) := fun r => by
        have h1 := (h.contDiffOn _ hp).differentiableWithinAt (by simp)
        have h2 := (((hasFDerivWithinAt_const e.inl (p k) strip).clm_comp
          (h1.hasFDerivWithinAt.clm_comp (hasFDerivWithinAt_const e.fst (p k) strip))).add_const
            (e.inr.comp ((1 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)).comp e.snd))).fderivWithin
          (uniqueDiffOn_strip _ hp)
        rw [show fderivWithin ℝ M' strip (p k) = _ from h2]
        simp
      exact ⟨e.inl w, by simp [hM', hw0], by rwa [hd'], by rw [hd', hd', hw2]⟩
    · show v k (e.fst (Complex.I • w)) = _
      rw [show e.fst (Complex.I • w) = Complex.I • e.fst w from
          map_smul ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin 1 → ℂ)).comp
            e.equiv.symm.toContinuousLinearMap) Complex.I w, h.apply_smul_I]
      rfl
    · have hη : ContDiffOn ℝ ∞ (fun q => M' q (ξ q)) strip := hM'c.clm_apply hξ.1.2.1
      have h1 : (fun q => e.fst (modelOperator (anglePotential θ S') (fun q => M' q (ξ q)) q)) =
          fun q => M q (e.fst (modelOperator (anglePotential θ S) ξ q)) := by
        rw [← fieldOperator_comp e.fst (A := fun _ => Gauge.mulI (d + 1)) (B := anglePotential θ S')
          (A' := fun _ => Gauge.mulI d) (B' := S')
          (fun q _ z => by rw [mulI_eq_block q, fst_blockMap])
          (fun q _ z => fst_blockMap _ _ _ _) hη]
        rw [show (fun q => e.fst (M' q (ξ q))) = fun q => M q (e.fst (ξ q)) from
          funext fun q => fst_blockMap _ _ _ _]
        refine (h.operator_comp _ (comp_mem_stripSections e.fst
          (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hξ)).trans ?_
        have h3 := fieldOperator_comp e.fst (A := fun _ => Gauge.mulI (d + 1))
          (B := anglePotential θ S) (A' := fun _ => Gauge.mulI d) (B' := S)
          (fun q _ z => by rw [mulI_eq_block q, fst_blockMap])
          (fun q _ z => fst_blockMap _ _ _ _) hξ.1.2.1
        exact funext fun q => congrArg (M q) (congrFun h3 q)
      have h2 : (fun q => e.snd (modelOperator (anglePotential θ S') (fun q => M' q (ξ q)) q)) =
          fun q => e.snd (modelOperator (anglePotential θ S) ξ q) := by
        rw [← fieldOperator_comp e.snd (A := fun _ => Gauge.mulI (d + 1)) (B := anglePotential θ S')
          (A' := fun _ => Gauge.mulI 1)
          (B' := fun _ => diagI (fun _ => θ)) (fun q _ z => by rw [mulI_eq_block q, snd_blockMap])
          (fun q _ z => snd_blockMap _ _ _ _) hη,
          ← fieldOperator_comp e.snd (A := fun _ => Gauge.mulI (d + 1)) (B := anglePotential θ S)
          (A' := fun _ => Gauge.mulI 1)
          (B' := fun _ => diagI (fun _ => θ)) (fun q _ z => by rw [mulI_eq_block q, snd_blockMap])
          (fun q _ z => snd_blockMap _ _ _ _) hξ.1.2.1]
        congr 1
        exact funext fun q => by simp [hM']
      funext q
      rw [← e.inl_add_inr (modelOperator (anglePotential θ S') (fun q => M' q (ξ q)) q),
        show e.fst _ = _ from congrFun h1 q, show e.snd _ = _ from congrFun h2 q]
      simp [hM', blockMap]
  have hlift : IsLift M' (liftBorder e f) (fun u => Q (projSection e u)) :=
    ⟨fun i => proj_mem_stripForms e (hQ.mem i), fun ξ hξ => by
      show Q (projSection e fun q => M' q (ξ q)) = f.Q (projSection e ξ)
      refine (congrArg Q (funext fun q => fst_blockMap _ _ _ _)).trans (hQ.eq _ ?_)
      exact comp_mem_stripSections e.fst (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hξ⟩
  have key := hs _ _ (isGeneric_withAngle hθ ha) (isGeneric_withAngle hθ hb) _ _ _ _ _ _ hI
    (liftBorder e f) (fun u => Q (projSection e u)) (isModelFraming_liftBorder_angle hθ hf) hlift
  rw [shiftEnd_withAngle hd, ← liftBorder_sphereSumBorder e f M 1 Q p v] at key
  exact key

end Supplements.ContactIndependence

end
