/-
Orientations of two representatives whose operators differ by a crossing.
-/
import Canon.Lemmas.FloerApplications.Signs.EndLimitUnique
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.StructureGauge
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereFrame

/-!
# Orientations along a stabilisation

A representative in dimension `d + 1` whose operators along a family of paths are those of a
representative in dimension `d` along the scaled paths with a crossing added, and whose frames
match those of the framed tori blockwise on the edges and at the ends, has the lifted borders
oriented as the borders of the smaller one are by the restricted system of signs.

## Main results

* `FarFloer.Signs.orientationSign_liftBorder`: the orientation of a lifted border.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A rotation with the crossing's speed added splits. -/
theorem endRotation_withCrossing (a : Fin d → ℝ) (s : ℝ) :
    TR.endRotation (withCrossing a) s =
      blockMap (lastSplitting d) (TR.endRotation a s) (TR.endRotation crossAngle s) := by
  ext z k
  refine Fin.lastCases ?_ (fun i => ?_) k <;>
    simp [blockMap, lastSplitting, FibreSplitting.inl, FibreSplitting.inr, FibreSplitting.fst,
      FibreSplitting.snd, TR.endRotation_apply, withCrossing, Fin.init]

section Fields

variable (e : FibreSplitting d 1 (d + 1)) {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A block with the identity is invertible with the first block. -/
theorem inverse_blockMap (hA : IsUnit A) :
    IsUnit (blockMap e A (1 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) ∧
      Ring.inverse (blockMap e A 1) = blockMap e (Ring.inverse A) 1 := by
  let u : ((Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ))ˣ :=
    ⟨blockMap e A 1, blockMap e (Ring.inverse A) 1,
      by rw [blockMap_mul, Ring.mul_inverse_cancel _ hA, one_mul, blockMap_one],
      by rw [blockMap_mul, Ring.inverse_mul_cancel _ hA, one_mul, blockMap_one]⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

/-- The potential in a block gauge is blockwise. -/
theorem gaugedPotential_blockMap {G B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B' : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)}
    {c : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip)
    (hG : ContDiffOn ℝ ∞ G HeegaardFloer.strip) (hu : IsUnit (G p))
    (hB : B' p = blockMap e (B p) c) :
    gaugedPotential (fun q => blockMap e (G q) 1) B' p = blockMap e (gaugedPotential G B p) c := by
  obtain ⟨-, hinv⟩ := inverse_blockMap e hu
  have hd : ∀ v, fderivWithin ℝ (fun q => blockMap e (G q) 1) HeegaardFloer.strip p v =
      blockMap e (fderivWithin ℝ G HeegaardFloer.strip p v) 0 := fun v => by
    have h1 := (hG p hp).differentiableWithinAt (by simp)
    have h2 := (((hasFDerivWithinAt_const e.inl p HeegaardFloer.strip).clm_comp
      (h1.hasFDerivWithinAt.clm_comp (hasFDerivWithinAt_const e.fst p HeegaardFloer.strip))
        ).add_const
        (e.inr.comp ((1 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)).comp e.snd))).fderivWithin
      (uniqueDiffOn_strip p hp)
    rw [show fderivWithin ℝ (fun q => blockMap e (G q) 1) HeegaardFloer.strip p = _ from h2]
    ext w : 1
    simp [blockMap]
  simp only [gaugedPotential, gaugedLead, hinv, hd, hB, ← blockMap_mulI e, blockMap_mul,
    blockMap_add, mul_one, one_mul, mul_zero, zero_add]

/-- A border read in a block gauge is the lifted one. -/
theorem liftBorder_changeBorder (G H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (f : StripBorder d) :
    liftBorder e (changeBorder G H f) =
      changeBorder (fun q => blockMap e (G q) 1) (fun q => blockMap e (H q) 1) (liftBorder e f) :=
  liftBorder_transport e (fun u => funext fun q => by simp [inclSection])
    (fun u => funext fun q => by simp [projSection]) f

end Fields

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin (d + 1) → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y]
  {Tα' Tβ' : Set Y} {x' y' : Y} {φ' : WhitneyClass Tα' Tβ' x' y'}
  {F' : FramedTori (d := d + 1) Tα' Tβ'} {r' : StripRep (d + 1) Y}

omit [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y] in
/-- A gauge with the crossing added has at an end the limit of a gauge. -/
theorem convergesAtEnd_blockGauge [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y] (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : IsGauge F r x y k G) {z : X} {z' : Y} {σ : ℤˣ} (he : r.HasEnd z σ)
    (he' : r'.HasEnd z' σ) {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B' : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} {θ : Fin d → ℝ}
    (hend : ∀ l l', EndLimit (r.frameInChart z) l σ → EndLimit (r'.frameInChart z') l' σ →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ L M, l s * L = B * M →
        l' s * blockMap (lastSplitting d) L 1 =
          B' * blockMap (lastSplitting d) M (TR.endRotation crossAngle s))
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
      (fun s => B.comp (TR.endRotation θ s)) σ) :
    ConvergesAtEnd (fun p => (r'.frameInChart z' p).comp (blockMap (lastSplitting d) (G p) 1))
      (fun s => B'.comp (TR.endRotation (withCrossing θ) s)) σ := by
  obtain ⟨R, l, -, -, -, hl, -⟩ := exists_rep_end hr he
  obtain ⟨R', l', -, -, -, hl', -⟩ := exists_rep_end hr' he'
  obtain ⟨l₀, -, -, -, hm, -⟩ := hG.exists_endLimit hr he
    (H := fun s => B * TR.endRotation θ s) (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hlim
  have heq := eqOn_of_endLimit (hl.mul hm)
    (hG.endLimit_frameInChart_mul hr he (contDiffOn_const.clm_comp (contDiffOn_rotation θ)) hlim)
  refine ((hl'.mul (hm.comp_contDiff (contDiff_blockMap (lastSplitting d) 1))).congr_limit
    (m := fun s => B' * TR.endRotation (withCrossing θ) s) fun s hs => ?_).convergesAtEnd
  beta_reduce
  rw [endRotation_withCrossing, hend l l' hl hl' s hs _ _ (heq hs)]

variable {sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →
    (ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) → StripBorder (d + 1) → ℤ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
  {P : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y} {θ : ℝ → ℝ} {b : StripBorder d}

/-- **A lifted border is oriented by the restricted system.** -/
theorem orientationSign_liftBorder (hd : 0 < d) (hs : IsModelSigns sgn)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
    (hJ' : IsTamedPath Tα' Tβ' J') (hF' : F'.ExtendsLocally) (hr' : r'.IsOver φ')
    (hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα' Tβ' (P τ)) (hPc : ContinuousOn P (Icc 0 1))
    (hP1 : P 1 = Scaling.scaledPath (fun _ _ => 1) J')
    (hθ : ContDiff ℝ ∞ θ) (hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1) (hθ0 : θ 0 = 0) (hθ1 : θ 1 = 1)
    (hlead : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, lead r' (P τ) p =
      blockMap (lastSplitting d) (lead r (Scaling.scaledPath (fun _ _ => θ τ) J) p)
        (Gauge.mulI 1))
    (hpot : ∀ p ∈ HeegaardFloer.strip,
      r'.potential p = blockMap (lastSplitting d) (r.potential p) (diagI crossAngle))
    (hlate : ∃ T : ℝ, ∀ p ∈ HeegaardFloer.strip, (p.1 = 0 ∨ p.1 = 1 ∨ T < |p.2|) →
      GLUB.flatPath (P 0) p.1 (r'.map p) = Gauge.mulI (d + 1))
    (hx : F'.angle x' = withCrossing (F.angle x)) (hy : F'.angle y' = withCrossing (F.angle y))
    (hedge0 : ∀ (t : ℝ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ v, r.frame (0, t) (L v) = F.frameβ (r.map (0, t)) v) →
        ∀ w, r'.frame (0, t) (blockMap (lastSplitting d) L 1 w) = F'.frameβ (r'.map (0, t)) w)
    (hedge1 : ∀ (t : ℝ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ v, r.frame (1, t) (L v) = F.frameα (r.map (1, t)) v) →
        ∀ w, r'.frame (1, t) (blockMap (lastSplitting d) L 1 w) = F'.frameα (r'.map (1, t)) w)
    (hleft : ∀ l l', EndLimit (r.frameInChart x) l (-1) →
      EndLimit (r'.frameInChart x') l' (-1) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ L M,
        l s * L = (F.frameβ x).restrictScalars ℝ * M →
          l' s * blockMap (lastSplitting d) L 1 = (F'.frameβ x').restrictScalars ℝ *
            blockMap (lastSplitting d) M (TR.endRotation crossAngle s))
    (hright : ∀ l l', EndLimit (r.frameInChart y) l 1 →
      EndLimit (r'.frameInChart y') l' 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ L M,
        l s * L = (F.frameβ y).restrictScalars ℝ * M →
          l' s * blockMap (lastSplitting d) L 1 = (F'.frameβ y').restrictScalars ℝ *
            blockMap (lastSplitting d) M (TR.endRotation crossAngle s))
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    orientationSign sgn F' x' y' J' r' (liftBorder (lastSplitting d) b) =
      orientationSign (restrictSigns sgn) F x y J r b := by
  set e := lastSplitting d
  have hI := hJ.complex
  have hsX : IsModelSigns (restrictSigns sgn) := fun a b ha hb =>
    isModelSign_restrictSigns hs ha hb
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨f, hf⟩ := hI.exists_framing hF hr
  set Jt : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun τ =>
    Scaling.scaledPath (fun _ _ => θ τ) J with hJt
  have hJt0 : Jt 0 = complexPath d X := by rw [hJt]; simp only [hθ0, scaledPath_zero]
  have hJt1 : r.operator (Jt 1) = r.operator J := by
    rw [hJt]
    simp only [hθ1]
    exact hJ.scalingOperator_one r
  have hJr : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (Jt τ) ∧ r.IsOver φ :=
    fun τ _ => ⟨hJ.scaled (hθm τ), hr⟩
  have hc := isContinuousFamily_const hr
  have hJc : ContinuousOn Jt (Icc 0 1) := (continuous_scaledPath hJ hθ hθm).continuousOn
  obtain ⟨σ, hσ⟩ := exists_transportSign_of_tamed hF hJr hJc hc f b
  have hf0 : f.IsFraming (r.operator (Jt 0)) (stripSections d) (stripTargets d) (stripForms d) := by
    rwa [hJt0]
  have hb1 : b.IsFraming (r.operator (Jt 1)) (stripSections d) (stripTargets d) (stripForms d) := by
    rwa [hJt1]
  have hX := orientationSign_transport (x := x) (y := y) hF hsX (J := Jt) (r := fun _ => r) hJr hJc
    hc (fun _ _ _ _ _ _ _ h₀ h₁ hf hg hs' =>
      gaugeSign_transport hI hF hsX (fun _ _ => hr) hc h₀ h₁ hf hg hs') hf0 hb1 hσ
  have hleadop : ∀ τ, r.operator (Jt τ) = fieldOperator (lead r (Jt τ)) r.potential := fun τ =>
    operator_eq_fieldOperator r _
  have hσ' : TransportSign (fun τ => fieldOperator (lead r (Jt τ)) r.potential) (stripSections d)
      (stripTargets d) (stripForms d) f b σ :=
    transportSign_congr (fun τ _ u _ => by rw [hleadop]) hσ
  have hY0 := transportSign_liftBorder e isGeneric_crossAngle (A := fun τ => lead r (Jt τ))
    (B := fun _ => r.potential) (A' := fun τ => lead r' (P τ)) (B' := fun _ => r'.potential)
    hlead (fun _ _ p hp => hpot p hp) (by rwa [← hleadop]) (by rwa [← hleadop]) hσ'
  have hσY : TransportSign (fun τ => r'.operator (P τ)) (stripSections (d + 1))
      (stripTargets (d + 1)) (stripForms (d + 1)) (liftBorder e f) (liftBorder e b) σ :=
    transportSign_congr (fun τ _ u _ => by rw [operator_eq_fieldOperator r' (P τ)]) hY0
  have hlift : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ g : StripBorder d,
      g.IsFraming (r.operator (Jt τ)) (stripSections d) (stripTargets d) (stripForms d) →
      (liftBorder e g).IsFraming (r'.operator (P τ)) (stripSections (d + 1)) (stripTargets (d + 1))
        (stripForms (d + 1)) := fun τ hτ g hg => by
    rw [operator_eq_fieldOperator r' (P τ)]
    exact isFraming_liftBorder e isGeneric_crossAngle (hlead τ hτ) hpot (by rwa [← hleadop])
  have hI' := (hP 0 (left_mem_Icc.2 zero_le_one)).complex
  have hc' := isContinuousFamily_const hr'
  have hY := orientationSign_transport (x := x') (y := y') hF' hs (J := P) (r := fun _ => r')
    (fun τ hτ => ⟨hP τ hτ, hr'⟩) hPc hc'
    (fun _ _ _ _ _ _ _ h₀ h₁ hf hg hs' =>
      gaugeSign_transport hI' hF' hs (fun _ _ => hr') hc' h₀ h₁ hf hg hs')
    (hlift 0 (left_mem_Icc.2 zero_le_one) f hf0) (hlift 1 (right_mem_Icc.2 zero_le_one) b hb1) hσY
  -- the orientations at the start, in a gauge
  set G' : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) := fun q => blockMap e (G q) 1
  have hG₀ : IsStructureGauge F r (complexPath d X) x y k G :=
    { contDiffOn := hG.contDiffOn
      bijective := hG.bijective
      intertwines := fun p hp => ContinuousLinearMap.ext fun v => by
        show r.coframe p (Complex.I • r.frame p (G p v)) = G p (Complex.I • v)
        rw [← hG.map_smul_I p hp v]
        exact DFunLike.congr_fun (hr.2.1 p hp).2 _
      exists_time := ⟨0, fun _ _ _ => rfl⟩
      edge_zero := hG.edge_zero
      edge_one := hG.edge_one
      left := hG.left
      right := hG.right }
  have hG' : IsStructureGauge F' r' (P 0) x' y' k G' :=
    { contDiffOn := (contDiff_blockMap e 1).comp_contDiffOn hG.contDiffOn
      bijective := fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1
        (inverse_blockMap e (hG.isUnit hp)).1
      intertwines := fun p hp => by
        show lead r' (P 0) p * blockMap e (G p) 1 = blockMap e (G p) 1 * Gauge.mulI (d + 1)
        rw [hlead 0 (left_mem_Icc.2 zero_le_one) p hp, ← blockMap_mulI e, blockMap_mul,
          blockMap_mul, mul_one, one_mul, show lead r (Jt 0) p * G p = G p * Gauge.mulI d by
            rw [hJt0]; exact hG₀.intertwines p hp]
      exists_time := hlate
      edge_zero := fun t w => hedge0 t _ (hG.edge_zero t) w
      edge_one := fun t w => hedge1 t _ (hG.edge_one t) w
      left := by
        rw [hx]
        exact convergesAtEnd_blockGauge hr hr' hG hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1 hleft hG.left
      right := by
        rw [hy, shiftEnd_withCrossing hd]
        exact convergesAtEnd_blockGauge hr hr' hG hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2 hright hG.right }
  obtain ⟨ha, hb'⟩ := isGeneric_ends (F := F) hr k
  have hS := hG.isPotential hr
  have hM := hG.isModelFraming hI hF hr hf
  have h0 : orientationSign sgn F' x' y' (P 0) r' (liftBorder e f) =
      orientationSign (restrictSigns sgn) F x y (complexPath d X) r f := by
    rw [orientationSign_eq_of_structureGauge (hP 0 (left_mem_Icc.2 zero_le_one)) hr' hG' hF' hs
        (hlift 0 (left_mem_Icc.2 zero_le_one) f hf0),
      orientationSign_eq_of_structureGauge hI hr hG₀ hF hsX hf,
      (hsX _ _ ha hb').congr ha hb' hS (hG.gaugedPotential_eq hr) hM, hx, hy,
      shiftEnd_withCrossing hd,
      changeBorder_congr (f := liftBorder e f) (G := G') (G' := G')
        (H := fun q => blockMap e (Ring.inverse (G q)) 1) (H' := fun q => Ring.inverse (G' q))
        (hlift 0 (left_mem_Icc.2 zero_le_one) f hf0).1
        (hlift 0 (left_mem_Icc.2 zero_le_one) f hf0).2.1 (fun _ _ => rfl)
        (fun q hq => (inverse_blockMap e (hG.isUnit hq)).2),
      ← liftBorder_changeBorder]
    exact (hs _ _ (IsGeneric.withCrossing ha) (IsGeneric.withCrossing hb')).congr
      (IsGeneric.withCrossing ha) (IsGeneric.withCrossing hb') (IsPotential.block hS)
      (fun q hq => (gaugedPotential_blockMap e hq hG.contDiffOn (hG.isUnit hq) (hpot q hq)).trans
        (congrArg (blockMap e · _) (hG.gaugedPotential_eq hr hq)))
      (isModelFraming_liftBorder hM)
  rw [hP1, orientationSign_scaledPath_one hJ'] at hY
  have hX1 : orientationSign (restrictSigns sgn) F x y (Jt 1) r b =
      orientationSign (restrictSigns sgn) F x y J r b := by
    rw [hJt]
    simp only [hθ1]
    exact orientationSign_scaledPath_one hJ F _ r b
  rw [hY, h0, ← hX1, hX, hJt0]

end FarFloer.Signs

end
