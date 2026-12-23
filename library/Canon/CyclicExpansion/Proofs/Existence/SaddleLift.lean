import Canon.CyclicExpansion.Proofs.Existence.LiftValue
import Canon.CyclicExpansion.Proofs.Existence.SaddleRegions

/-!
# Lifts given by angles beside fibres

A link over the curves with smooth angles along them, which grow by integers round the curves, has
beside fibres the value of the lift winding uniformly by these integers.

## Main definitions

* `Canon.CurveSystem.angleLift`: the lift with given angles.

## Main results

* `Canon.CurveSystem.projValue_angleLift`: only the windings of the angles matter.
-/

noncomputable section

open Set Filter Function Topology Polynomial
open scoped Manifold ContDiff Real

namespace Canon

theorem windingPhase_zero (A : ℂˣ) (l r : ℤ) : windingPhase A 0 l r = 1 := by
  simp [windingPhase]

/-- The phase is multiplicative in the windings. -/
theorem windingPhase_add (A : ℂˣ) (b b' l r : ℤ) :
    windingPhase A (b + b') l r = windingPhase A b l r * windingPhase A b' l r := by
  rw [windingPhase, windingPhase, windingPhase, ← Units.val_mul, add_mul, zpow_add, zpow_add]
  exact congrArg _ (by ac_rfl)

namespace CurveSystem

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {C : CurveSystem X}

/-- The lift with given angles along the curves. -/
abbrev angleLift (C : CurveSystem X) (φ : Fin C.numCurves → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (b : Fin C.numCurves → ℤ)
    (hb : ∀ i t, φ i (t + 1) = φ i t + b i) :
    FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  ⟨C.numCurves, fun i t => (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
      (⟨C.curve i t, (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush (φ i t)),
    C.isFramedLinkBand_liftBand hφ fun i t => by rw [hb, circlePush_add_intCast]⟩

theorem disjoint_angleLift_link (φ : Fin C.numCurves → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (b : Fin C.numCurves → ℤ) (hb : ∀ i t, φ i (t + 1) = φ i t + b i)
    (m : FibreMarks C.support) : Disjoint (C.angleLift φ hφ b hb).image m.link.image :=
  Set.disjoint_left.2 fun q hq hq' => by
    obtain ⟨j, hj⟩ := m.fst_mem_of_mem_image hq'
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hq
    exact m.notMem j (hj ▸ mem_iUnion.2 ⟨i, t, rfl⟩)

variable [T2Space X] {o : ManifoldOrientation (𝓡 2) X} {A : ℂˣ}

/-- Beside fibres only the windings of the angles matter. -/
theorem projValue_angleLift (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ)
    (φ : Fin C.numCurves → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (b : Fin C.numCurves → ℤ) (hb : ∀ i t, φ i (t + 1) = φ i t + b i)
    (m : FibreMarks C.support) (c : X → ℂ[X]) :
    projValue Ψ ((C.angleLift φ hφ b hb).union m.link (C.disjoint_angleLift_link φ hφ b hb m))
        (C.liftColour c) =
      markedValue Ψ C b m fun j => c (m.frame j).proj := by
  let ψ : ℝ → Fin C.numCurves → ℝ → ℝ := fun s i t => (1 - s) * (b i * t) + s * φ i t
  have hψ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ψ p.1 i p.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul contDiff_snd)).add
      (contDiff_fst.mul ((hφ i).comp contDiff_snd))
  have hψb : ∀ s i t, ψ s i (t + 1) = ψ s i t + b i := fun s i t => by
    simp only [ψ, hb]; ring
  have hfam : FramedLink.IsSmoothFamily fun i (p : ℝ × ℝ) =>
      (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
        (⟨C.curve i p.2, (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush (ψ p.1 i p.2)) :=
    ⟨fun i => contMDiff_equivTangentBundleProd_symm.comp
        ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 2) : X → Type _)).comp
          (C.curve i).contMDiff_toFun).comp contDiff_snd.contMDiff).prodMk
          (contMDiff_circlePush.comp (hψ i).contMDiff)),
      fun s => C.isFramedLinkBand_liftBand (fun i => (hψ i).comp
        (contDiff_const.prodMk contDiff_id)) fun i t => by rw [hψb, circlePush_add_intCast]⟩
  have hdisj : ∀ s, Disjoint (hfam.member s).image
      ((FramedLink.isSmoothFamily_const m.link).member s).image := fun s =>
    Set.disjoint_left.2 fun q hq hq' => by
      obtain ⟨j, hj⟩ := m.fst_mem_of_mem_image (q := q) hq'
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hq
      exact m.notMem j (hj ▸ mem_iUnion.2 ⟨i, t, rfl⟩)
  have happ := hfam.append (FramedLink.isSmoothFamily_const m.link) hdisj
  rw [markedValue_eq_projValue]
  set L := (C.angleLift φ hφ b hb).union m.link (C.disjoint_angleLift_link φ hφ b hb m)
  have key : ∀ P : Fin (C.numCurves + m.num) → ℂ[X],
      SkeinModule.threadEach (o.prod TQFT.circleOrientation) A (C.markedLink b m) P =
        SkeinModule.threadEach (o.prod TQFT.circleOrientation) A L P := fun P => by
    refine SkeinModule.threadEach_eq_of_family (K := C.markedLink b m) (K' := L)
      (Equiv.refl (Fin (C.numCurves + m.num))) (fun _ => false) happ.1 happ.2 (fun a t => ?_)
      (fun a t => ?_) P
    · change (Fin.append _ _ : Fin (C.numCurves + m.num) →
        ℝ × ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)) a (0, t) =
          Fin.append (C.windLift b).band m.link.band a t
      induction a using Fin.addCases with
      | left a =>
        erw [Fin.append_left, Fin.append_left]
        simp [ψ, windBand]
      | right a => erw [Fin.append_right, Fin.append_right]
    · change (Fin.append _ _ : Fin (C.numCurves + m.num) →
        ℝ × ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)) a (1, t) =
          Fin.append (C.angleLift φ hφ b hb).band m.link.band a t
      induction a using Fin.addCases with
      | left a =>
        erw [Fin.append_left, Fin.append_left]
        simp [ψ]
      | right a => erw [Fin.append_right, Fin.append_right]
  refine congrArg Ψ (Eq.trans ?_ (key _).symm)
  refine congrArg (SkeinModule.threadEach _ A L) (funext fun a => congrArg (C.liftColour c) ?_)
  change (Fin.append (C.angleLift φ hφ b hb).band m.link.band a 0).proj.1 =
    (Fin.append (C.windLift b).band m.link.band a 0).proj.1
  change Fin (C.numCurves + m.num) at a
  induction a using Fin.addCases with
  | left a => erw [Fin.append_left, Fin.append_left]; rfl
  | right a => erw [Fin.append_right, Fin.append_right]

end CurveSystem

end Canon

end
