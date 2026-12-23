/-
Changes of parameters of systems of framed curves.
-/
import Canon.Bridge.Proofs.Skein.Marked.Curves
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Changes of parameters of framed curves

An increasing change of the parameter of each arc which fixes the ends, and of each loop which
commutes with the period, gives a system of framed curves joined to the first by one step of
isotopy.

## Main results

* `Skein.MarkedBridge.IsMarkedCurves.reparam`: the new system.
* `Skein.MarkedBridge.MarkedCurves.isStep_reparam`: the step.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- An increasing change of parameter of an arc: smooth, with positive derivative, fixing `0`
and `1`. -/
structure IsArcParameter (θ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  deriv_pos : ∀ t, 0 < deriv θ t
  map_zero : θ 0 = 0
  map_one : θ 1 = 1

/-- An increasing change of parameter of a loop: smooth, with positive derivative, commuting with
the period. -/
structure IsLoopParameter (θ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  deriv_pos : ∀ t, 0 < deriv θ t
  map_add_one : ∀ t, θ (t + 1) = θ t + 1

theorem IsArcParameter.id : IsArcParameter id :=
  ⟨contDiff_id, fun t => by simp, rfl, rfl⟩

theorem IsLoopParameter.id : IsLoopParameter id :=
  ⟨contDiff_id, fun t => by simp, fun _ => rfl⟩

theorem IsArcParameter.strictMono {θ : ℝ → ℝ} (h : IsArcParameter θ) : StrictMono θ :=
  strictMono_of_deriv_pos h.deriv_pos

theorem IsLoopParameter.strictMono {θ : ℝ → ℝ} (h : IsLoopParameter θ) : StrictMono θ :=
  strictMono_of_deriv_pos h.deriv_pos

theorem IsArcParameter.map_endTime {θ : ℝ → ℝ} (h : IsArcParameter θ) (b : Bool) :
    θ (endTime b) = endTime b := by
  cases b
  exacts [h.map_zero, h.map_one]

theorem IsArcParameter.mapsTo {θ : ℝ → ℝ} (h : IsArcParameter θ) :
    MapsTo θ (Icc 0 1) (Icc 0 1) := fun _ ht =>
  ⟨h.map_zero ▸ h.strictMono.monotone ht.1, h.map_one ▸ h.strictMono.monotone ht.2⟩

theorem IsArcParameter.image_Icc {θ : ℝ → ℝ} (h : IsArcParameter θ) :
    θ '' Icc 0 1 = Icc 0 1 := by
  refine Subset.antisymm h.mapsTo.image_subset fun t ht => ?_
  exact intermediate_value_Icc zero_le_one h.contDiff.continuous.continuousOn
    (by rwa [h.map_zero, h.map_one])

theorem IsLoopParameter.surjective {θ : ℝ → ℝ} (h : IsLoopParameter θ) : Surjective θ := by
  have hint : ∀ k : ℤ, θ k = θ 0 + k := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ i hi => push_cast at hi ⊢; rw [h.map_add_one, hi]; ring
    | pred i hi =>
      push_cast at hi ⊢
      have := h.map_add_one (-(i : ℝ) - 1)
      rw [sub_add_cancel, hi] at this
      linarith
  intro y
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show ((⌊y - θ 0⌋ : ℤ) : ℝ) ≤ (⌊y - θ 0⌋ + 1 : ℤ)
      by push_cast; linarith) h.contDiff.continuous.continuousOn (show y ∈ Icc _ _ by
    rw [hint, hint]
    push_cast
    constructor <;> linarith [Int.floor_le (y - θ 0), Int.lt_floor_add_one (y - θ 0)])
  exact ⟨t, ht⟩

theorem IsArcParameter.comp {θ η : ℝ → ℝ} (hθ : IsArcParameter θ) (hη : IsArcParameter η) :
    IsArcParameter (θ ∘ η) :=
  ⟨hθ.contDiff.comp hη.contDiff, fun t => by
    rw [deriv_comp t ((hθ.contDiff.differentiable (by simp)) _)
      ((hη.contDiff.differentiable (by simp)) _)]
    exact mul_pos (hθ.deriv_pos _) (hη.deriv_pos t),
    by simp [hη.map_zero, hθ.map_zero], by simp [hη.map_one, hθ.map_one]⟩

theorem IsLoopParameter.comp {θ η : ℝ → ℝ} (hθ : IsLoopParameter θ) (hη : IsLoopParameter η) :
    IsLoopParameter (θ ∘ η) :=
  ⟨hθ.contDiff.comp hη.contDiff, fun t => by
    rw [deriv_comp t ((hθ.contDiff.differentiable (by simp)) _)
      ((hη.contDiff.differentiable (by simp)) _)]
    exact mul_pos (hθ.deriv_pos _) (hη.deriv_pos t),
    fun t => by simp [hη.map_add_one, hθ.map_add_one]⟩

/-- The straight path to the identity consists of changes of parameters of arcs. -/
theorem IsArcParameter.mix {θ : ℝ → ℝ} (h : IsArcParameter θ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsArcParameter fun t => (1 - u) * t + u * θ t := by
  refine ⟨(contDiff_const.mul contDiff_id).add (contDiff_const.mul h.contDiff), fun t => ?_,
    by simp [h.map_zero], by simp [h.map_one]⟩
  have hd : HasDerivAt (fun t => (1 - u) * t + u * θ t) ((1 - u) * 1 + u * deriv θ t) t :=
    ((hasDerivAt_id t).const_mul _).add
      (((h.contDiff.differentiable (by simp)) t).hasDerivAt.const_mul u)
  rw [hd.deriv]
  rcases hu.1.eq_or_lt with rfl | h0
  · norm_num
  · nlinarith [h.deriv_pos t, mul_pos h0 (h.deriv_pos t), hu.2]

/-- The straight path to the identity consists of changes of parameters of loops. -/
theorem IsLoopParameter.mix {θ : ℝ → ℝ} (h : IsLoopParameter θ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsLoopParameter fun t => (1 - u) * t + u * θ t := by
  refine ⟨(contDiff_const.mul contDiff_id).add (contDiff_const.mul h.contDiff), fun t => ?_,
    fun t => by simp only [h.map_add_one]; ring⟩
  have hd : HasDerivAt (fun t => (1 - u) * t + u * θ t) ((1 - u) * 1 + u * deriv θ t) t :=
    ((hasDerivAt_id t).const_mul _).add
      (((h.contDiff.differentiable (by simp)) t).hasDerivAt.const_mul u)
  rw [hd.deriv]
  rcases hu.1.eq_or_lt with rfl | h0
  · norm_num
  · nlinarith [h.deriv_pos t, mul_pos h0 (h.deriv_pos t), hu.2]

/-- Scaling the first of two independent vectors keeps them independent. -/
theorem linearIndependent_smul_left {V : Type*} [AddCommGroup V] [Module ℝ V] {x y : V}
    (h : LinearIndependent ℝ ![x, y]) {r : ℝ} (hr : r ≠ 0) :
    LinearIndependent ℝ ![r • x, y] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [smul_smul] at hab
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ hab
  exact ⟨(mul_eq_zero.1 h1).resolve_right hr, h2⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- Changes of parameters of framed curves. -/
theorem IsMarkedCurves.reparam {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsMarkedCurves B loop arc) {θ : Fin n → ℝ → ℝ}
    {η : Fin m → ℝ → ℝ} (hθ : ∀ i, IsLoopParameter (θ i)) (hη : ∀ j, IsArcParameter (η j)) :
    IsMarkedCurves B (fun i t => loop i (θ i t)) fun j t => arc j (η j t) := by
  have hIoo : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, η j t ∈ Ioo (0 : ℝ) 1 := fun j t ht =>
    ⟨(hη j).map_zero ▸ (hη j).strictMono ht.1, (hη j).map_one ▸ (hη j).strictMono ht.2⟩
  have hproj : ∀ j, ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun u => (arc j u).proj) (Icc 0 1) :=
    fun j => (Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn (h.smooth j)
  have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (arc j (η j u)).proj) t =
      deriv (η j) t • arcVelocity (fun u => (arc j u).proj) (η j t) := by
    intro j t ht
    have hd : DifferentiableAt ℝ (η j) t := (hη j).contDiff.differentiable (by simp) t
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    have h1 : (fderivWithin ℝ (η j) (Icc 0 1) t : ℝ →L[ℝ] ℝ) 1 = deriv (η j) t • (1 : ℝ) := by
      rw [hd.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      simp
    rw [arcVelocity, show (fun u => (arc j (η j u)).proj) = (fun u => (arc j u).proj) ∘ η j from
        rfl,
      mfderivWithin_comp t ((hproj j _ ((hη j).mapsTo ht)).mdifferentiableWithinAt (by simp))
        hd.mdifferentiableAt.mdifferentiableWithinAt (hη j).mapsTo hu,
      mfderivWithin_eq_fderivWithin]
    exact (congrArg _ h1).trans (map_smul
      (mfderivWithin 𝓘(ℝ) thickeningModel (fun u => (arc j u).proj) (Icc 0 1) (η j t)) _ _)
  refine ⟨⟨fun i => (h.loops.smooth i).comp (hθ i).contDiff.contMDiff, fun i t => ?_,
      fun i j s t e => ?_, fun i t => ?_⟩,
    fun j => (h.smooth j).comp (hη j).contDiff.contMDiff.contMDiffOn (hη j).mapsTo,
    fun i j s hs t ht e => ?_, fun i j s t ht => h.disjoint i j _ _ ((hη j).mapsTo ht),
    fun i t => h.loop_interior i _, fun j t ht => h.arc_interior j _ (hIoo j t ht),
    fun j b => ?_, fun j b => ?_, fun j b => ?_, fun j t ht => ?_, fun j b => ?_⟩
  · show loop i (θ i (t + 1)) = loop i (θ i t)
    rw [(hθ i).map_add_one]
    exact h.loops.periodic i _
  · obtain ⟨rfl, k, hk⟩ := h.loops.injective i j _ _ e
    refine ⟨rfl, k, (hθ i).strictMono.injective ?_⟩
    have key : Periodic (fun t => θ i t - t) 1 := fun t => by
      simp only [(hθ i).map_add_one]; ring
    have := key.int_mul k s
    simp only [mul_one] at this
    linarith
  · have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (θ i) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (θ i) t)) :=
      ((hθ i).contDiff.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasMFDerivAt
    have hc : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun u => (loop i u).proj) (θ i t) :=
      ((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : F × ℝ → Type _)).comp
          (h.loops.smooth i)).mdifferentiableAt (by simp)
    let A : ℝ →L[ℝ] Vec3 := mfderiv 𝓘(ℝ) thickeningModel (fun u => (loop i u).proj) (θ i t)
    have hv : (curveVelocity thickeningModel (fun u => (loop i (θ i u)).proj) t : Vec3) =
        deriv (θ i) t •
          (curveVelocity thickeningModel (fun u => (loop i u).proj) (θ i t) : Vec3) := by
      have e := DFunLike.congr_fun (hc.hasMFDerivAt.comp t hd).mfderiv (1 : ℝ)
      refine e.trans ?_
      show A ((1 : ℝ) • deriv (θ i) t) = deriv (θ i) t • A 1
      rw [one_smul, ← map_smul, smul_eq_mul, mul_one]
    show LinearIndependent ℝ
      ![(curveVelocity thickeningModel (fun u => (loop i (θ i u)).proj) t : Vec3), _]
    rw [hv]
    exact linearIndependent_smul_left (h.loops.independent i (θ i t)) ((hθ i).deriv_pos t).ne'
  · obtain ⟨rfl, e'⟩ := h.injective i j _ ((hη i).mapsTo hs) _ ((hη j).mapsTo ht) e
    exact ⟨rfl, (hη i).strictMono.injective e'⟩
  · rw [(hη j).map_endTime]; exact h.end_boundary j b
  · rw [(hη j).map_endTime]; exact h.end_mem j b
  · rw [hvel j _ (endTime_mem b), (hη j).map_endTime]
    exact mul_ne_zero ((hη j).deriv_pos _).ne' (h.transverse j b)
  · rw [hvel j t ht]
    exact linearIndependent_smul_left (h.independent j _ ((hη j).mapsTo ht))
      ((hη j).deriv_pos t).ne'
  · rw [(hη j).map_endTime]; exact h.vertical j b

/-- A change of parameters is a step of isotopy. -/
theorem MarkedCurves.isStep_reparam (T : MarkedCurves F B) {θ : Fin T.numLoops → ℝ → ℝ}
    {η : Fin T.numArcs → ℝ → ℝ} (hθ : ∀ i, IsLoopParameter (θ i))
    (hη : ∀ j, IsArcParameter (η j)) :
    T.IsStep ⟨T.numLoops, T.numArcs, fun i t => T.loop i (θ i t), fun j t => T.arc j (η j t),
      T.isMarkedCurves.reparam hθ hη⟩ := by
  refine IsStep.of_Icc (Equiv.refl _) (fun _ => false) (Equiv.refl _) (fun _ => false)
    (Φ := fun i p => T.loop i ((1 - p.1) * p.2 + p.1 * θ i p.2))
    (Ψ := fun j p => T.arc j ((1 - p.1) * p.2 + p.1 * η j p.2))
    (fun i => ?_) (fun j => ?_)
    (fun u hu => T.isMarkedCurves.reparam (fun i => (hθ i).mix hu) fun j => (hη j).mix hu)
    (fun i t => by simp) (fun j t _ => by simp) (fun i t => ?_) fun j t _ => ?_
  · refine ((T.isMarkedCurves.loops.smooth i).comp (contMDiff_iff_contDiff.2 ?_)).contMDiffOn
    exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((hθ i).contDiff.comp contDiff_snd))
  · refine (T.isMarkedCurves.smooth j).comp (contMDiff_iff_contDiff.2 ?_).contMDiffOn
      fun p hp => ((hη j).mix hp.1).mapsTo hp.2
    exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((hη j).contDiff.comp contDiff_snd))
  · simp
  · simp

end Skein.MarkedBridge
