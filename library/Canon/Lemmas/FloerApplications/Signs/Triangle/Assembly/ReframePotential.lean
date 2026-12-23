/-
Potentials on the triangle that a change of frame carries to those of a second representative.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Transported
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Fields
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Potentials under changes of frame on the triangle

A change of frame along one map carries the structures read in one frame to those read in the
other, for every family at once, and carries one operator to the other when the potentials
correspond.  So when it does this for a tamed family, the first representative can be moved with
the scaling of the family so that the change carries it to the moved second one at every scaling.
In the coordinates of each end the potential moves by the difference of the structures times the
derivative in time of the change.

## Main definitions

* `FarFloer.Signs.triangleReframeChange`: the change of sections.
* `FarFloer.Signs.movedTriangleRep`: the moved representative.

## Main results

* `FarFloer.Signs.movedTriangleRep_potential_spec`: the potentials correspond at every scaling.
* `FarFloer.Signs.cornerRep_movedTriangleRep_potential`: the moved potential at the middle corner.
* `FarFloer.Signs.isOverTriangle_movedTriangleRep`: the moved representative lies over the class.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (SectionChange frameChange fieldMul)
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator triangleSections triangleTargets
  triangleForms triangleStrip triangleWeight cornerPoint cornerCoordinate cornerDerivative cornerRep
  scaleBy)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A section of constant value near a point inside the triangle. -/
theorem exists_bump_triangleSections {q : ℝ × ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (w : Fin d → ℂ) : ∃ u ∈ triangleSections d, u =ᶠ[𝓝 q] fun _ => w := by
  set ρ := min q.1 (1 - q.1) / 2
  have hρ : 0 < ρ := half_pos (lt_min hq.1.1 (sub_pos.2 hq.1.2))
  have hρ' : ρ ≤ q.1 / 2 ∧ ρ ≤ (1 - q.1) / 2 :=
    ⟨div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le,
      div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le⟩
  let β : ContDiffBump q := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  refine ⟨fun x => β x • w, ContactIndependence.mem_triangleSections_of_eq_zero
    (β.contDiff.smul contDiff_const) (a := q.1 / 2) (b := (1 + q.1) / 2) (R := |q.2| + ρ)
    (half_pos hq.1.1) (by linarith [hq.1.2]) fun x hx => ?_, ?_⟩
  · rw [β.zero_of_le_dist, zero_smul]
    show ρ ≤ dist x q
    rw [Prod.dist_eq, le_max_iff, Real.dist_eq, Real.dist_eq]
    rcases hx with hx | hx | hx
    · left
      rw [abs_of_nonpos] <;> linarith [hq.1.1]
    · left
      rw [abs_of_nonneg] <;> linarith [hq.1.2]
    · right
      linarith [abs_sub_abs_le_abs_sub x.2 q.2]
  · filter_upwards [β.eventuallyEq_one] with x hx
    simp [hx]

/-- A sum with two terms added and taken away. -/
theorem add_eq_add_add_sub {G : Type*} [AddCommGroup G] (a b c d : G) :
    a + b = a + c + d + (b - (c + d)) := by
  abel

/-- A change of the middle factor of a product, as a separate term. -/
theorem mul_add_change {R : Type*} [Ring R] (D x A A₁ y W : R) :
    D * (x + A * y + W) = D * (x + A₁ * y + W) + D * ((A - A₁) * y) := by
  rw [← mul_add, sub_mul]
  abel_nf

/-- **The conjugate operator.**  Where a field intertwines the leading fields and conjugates the
terms of order zero it carries the one operator to the other. -/
theorem triangleFieldOperator_fieldMul {A B A' B' C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (hC : DifferentiableWithinAt ℝ C strip p)
    (hA : A' p * C p = C p * A p)
    (hB : fderivWithin ℝ C strip p (1, 0) + A' p * fderivWithin ℝ C strip p (0, 1) + B' p * C p =
      C p * B p) {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : DifferentiableWithinAt ℝ ξ strip p) :
    triangleFieldOperator A' B' (fun q => C q (ξ q)) p = C p (triangleFieldOperator A B ξ p) := by
  rw [triangleFieldOperator_apply A' B' _ hp, triangleFieldOperator_apply A B _ hp,
    fderivWithin_clm_apply (FloerAnalysis.Orientation.uniqueDiffOn_strip p hp.1) hC hξ]
  have h2 := DFunLike.congr_fun hB (ξ p)
  have h1 := DFunLike.congr_fun hA (fderivWithin ℝ ξ strip p (0, 1))
  simp only [add_apply] at h2
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, map_smul, map_add]
  congr 1
  rw [show C p (A p (fderivWithin ℝ ξ strip p (0, 1))) =
      A' p (C p (fderivWithin ℝ ξ strip p (0, 1))) from h1.symm,
    show C p (B p (ξ p)) = _ from h2.symm]
  abel

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The part of the equation on the potentials that the change and the scaling move. -/
def movedTerm (r r' : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (t : ℝ)
    (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContactIndependence.frameStructure r' (scaledFamily t K) p *
      fderivWithin ℝ (frameChange r r' 0) strip p (0, 1) +
    (scaledTriangleRep r' K t).potential p * frameChange r r' 0 p

/-- The representative `r` moved with the scaling of `K` by `t`, so that the change of frame to `r'`
carries it to the second one moved. -/
def movedTriangleRep (r r' : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (t : ℝ) :
    StripRep d X :=
  (r.map, r.frame, r.coframe, fun p => r.potential p +
    frameChange r' r 0 p * (movedTerm r r' K t p - movedTerm r r' K 1 p))

/-- At the parameter one it is the representative. -/
theorem movedTriangleRep_one (r r' : StripRep d X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : movedTriangleRep r r' K 1 = r := by
  obtain ⟨u, f, g, B⟩ := r
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun p => ?_)))
  show B p + _ * (_ - _) = B p
  rw [sub_self, mul_zero, add_zero]

variable {r r' : StripRep d X} {K K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ × ℝ} {t : ℝ}

/-- A change of frame carries the structure in the one frame to that in the other. -/
theorem frameStructure_mul_frameChange (hm : r'.map p = r.map p)
    (hr : (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _)
    (hr' : (r'.frame p).comp (r'.coframe p) = ContinuousLinearMap.id ℝ _) :
    ContactIndependence.frameStructure r' K p * frameChange r r' 0 p =
      frameChange r r' 0 p * ContactIndependence.frameStructure r K p := by
  rw [frameChange_zero_eq]
  refine ContinuousLinearMap.ext fun w => ?_
  show r'.coframe p (show Fin d → ℂ from K (stripPoint p) (r'.map p)
      (r'.frame p (r'.coframe p (r.frame p w)))) =
    r'.coframe p (r.frame p (r.coframe p
      (show Fin d → ℂ from K (stripPoint p) (r.map p) (r.frame p w))))
  rw [show ∀ u, r'.frame p (r'.coframe p u) = u from DFunLike.congr_fun hr',
    show ∀ u, r.frame p (r.coframe p u) = u from DFunLike.congr_fun hr, hm]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The two changes of frame are inverse to each other. -/
theorem frameChange_zero_mul (hr : (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _)
    (hr' : (r'.coframe p).comp (r'.frame p) = ContinuousLinearMap.id ℝ _) :
    frameChange r r' 0 p * frameChange r' r 0 p = 1 := by
  rw [frameChange_zero_eq, frameChange_zero_eq]
  refine ContinuousLinearMap.ext fun w => ?_
  show r'.coframe p (r.frame p (r.coframe p (r'.frame p w))) = w
  rw [show ∀ u, r.frame p (r.coframe p u) = u from DFunLike.congr_fun hr]
  exact DFunLike.congr_fun hr' w

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A change of frame along no motion in time is the field of the changes. -/
theorem reframe_zero_eq (r r' : StripRep d X) (ξ : ℝ × ℝ → Fin d → ℂ) :
    r.reframe r' 0 ξ = fun p => frameChange r r' 0 p (ξ p) := by
  funext p
  simp [StripRep.reframe, frameChange_zero_eq]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The derivative read at the middle corner, with the term of order zero. -/
theorem scaleBy_conj_mul_derivative {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : A * A = -1) (c : ℂ)
    (P T B C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    scaleBy (starRingEnd ℂ c) A * (P + (A * T + B * C)) =
      c.re • P + c.im • T + A * (c.re • T - c.im • P) + scaleBy (starRingEnd ℂ c) A * B * C := by
  refine ContinuousLinearMap.ext fun w => ?_
  have h : ∀ z, A (A z) = -z := DFunLike.congr_fun hA
  show scaleBy (starRingEnd ℂ c) A (P w + (A (T w) + B (C w))) =
    c.re • P w + c.im • T w + A (c.re • T w - c.im • P w) + scaleBy (starRingEnd ℂ c) A (B (C w))
  simp only [scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    map_sub, h, Complex.conj_re, Complex.conj_im]
  module

/-- A representative whose potential differs from one with an end by a term that dies out there
has that end. -/
theorem hasEnd_add_potential {r r' : StripRep d X} {z : X} {σ : ℤˣ} {R T : ℝ}
    {E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (he : r.HasEnd z σ) (hmap : r'.map = r.map)
    (hframe : r'.frame = r.frame)
    (hs : ContDiffOn ℝ ∞ r.potential (FloerAnalysis.Orientation.endRegion σ R))
    (hE : FloerAnalysis.Orientation.EndLimit E (fun _ => 0) σ)
    (h : ∀ q ∈ strip, T < ((σ : ℤ) : ℝ) * q.2 → r'.potential q = r.potential q + E q) :
    r'.HasEnd z σ := by
  obtain ⟨l, l', hll, hl, hsrc, hm, hf, hp⟩ := he
  have hlim : ContDiffOn ℝ ∞ (fun s => (l' s).comp (derivWithin l (Icc 0 1) s)) (Icc 0 1) :=
    ((FloerAnalysis.Orientation.contDiffOn_inverse hl fun s hs' =>
      (⟨⟨l s, l' s, (hll s hs').1, (hll s hs').2⟩, rfl⟩ : IsUnit (l s))).mul
      (hl.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).congr fun s hs' => by
      rw [show Ring.inverse (l s) = l' s from
        Ring.inverse_unit (⟨l s, l' s, (hll s hs').1, (hll s hs').2⟩ : ((Fin d → ℂ) →L[ℝ]
          (Fin d → ℂ))ˣ)]
      rfl
  have hfc : r'.frameInChart z = r.frameInChart z := by
    obtain ⟨u, f, g, B⟩ := r'
    obtain rfl : u = r.map := hmap
    obtain rfl : f = r.frame := hframe
    rfl
  refine ⟨l, l', hll, hl, hmap ▸ hsrc, hmap ▸ hm, hfc ▸ hf, ?_⟩
  refine FloerAnalysis.Orientation.convergesAtEnd_congr_tail ?_ (R₀ := T) h
  exact (((FloerAnalysis.Orientation.endLimit_of_convergesAtEnd hs hlim hp).add hE).congr_limit
    fun s _ => (add_zero _).symm).convergesAtEnd

/-- The potential read at the middle corner is smooth at negative times. -/
theorem contDiffOn_cornerRep_potential [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
    {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} (hr : IsOverTriangle r K ψ)
    (hA : ContDiffOn ℝ ∞ (ContactIndependence.frameStructure r K) triangleStrip) :
    ContDiffOn ℝ ∞ (cornerRep r K).potential (FloerAnalysis.Orientation.endRegion (-1) 0) := by
  have hsub : FloerAnalysis.Orientation.endRegion (-1) 0 ⊆ {q : ℝ × ℝ | q.2 < 0} := fun q hq => by
    simpa using hq.2
  have hcp := contDiffOn_cornerPoint.mono hsub
  have hk := Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_cornerDerivative.mono hsub)
  exact (((Complex.reCLM.contDiff.comp_contDiffOn hk).smul contDiffOn_const).add
    ((Complex.imCLM.contDiff.comp_contDiffOn hk).smul
      (hA.comp hcp mapsTo_cornerPoint))).clm_comp (hr.2.2.2.1.comp hcp mapsTo_cornerPoint)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- **The change of frame as a change of sections.** -/
def triangleReframeChange (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p) :
    SectionChange (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d)
      (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d) :=
  have hm' : ∀ p ∈ triangleStrip, r.map p = r'.map p := fun p hp => (hm p hp).symm
  { out := fieldMul (frameChange r r' 0)
    back := fieldMul (frameChange r' r 0)
    bijOn_out := by
      have e : ∀ ξ, fieldMul (frameChange r r' 0) ξ = r.reframe r' 0 ξ := fun ξ =>
        (reframe_zero_eq r r' ξ).symm
      refine ⟨fun f hf => e f ▸ reframe_mem_triangleTargets hr hr' hm hf,
        fun f hf g hg h => ?_, fun f hf => ⟨r'.reframe r 0 f,
          reframe_mem_triangleTargets hr' hr hm' hf,
          (e _).trans (reframe_reframe_triangle hr' hr hf.1)⟩⟩
      rw [e, e] at h
      rw [← reframe_reframe_triangle hr hr' hf.1, h, reframe_reframe_triangle hr hr' hg.1]
    bijOn_back := by
      have e : ∀ ξ, fieldMul (frameChange r' r 0) ξ = r'.reframe r 0 ξ := fun ξ =>
        (reframe_zero_eq r' r ξ).symm
      refine ⟨fun f hf => e f ▸ reframe_mem_triangleSections hr' hr hm' hf,
        fun f hf g hg h => ?_, fun f hf => ⟨r.reframe r' 0 f,
          reframe_mem_triangleSections hr hr' hm hf,
          (e _).trans (reframe_reframe_triangle hr hr' hf.1.1)⟩⟩
      rw [e, e] at h
      rw [← reframe_reframe_triangle hr' hr hf.1.1, h, reframe_reframe_triangle hr' hr hg.1.1]
    form_mem := by
      rintro _ ⟨p, ℓ, hp, rfl⟩
      exact ⟨p, ℓ.comp (frameChange r' r 0 p), hp, rfl⟩
    exists_form := by
      rintro _ ⟨p, ℓ, hp, rfl⟩
      refine ⟨_, ⟨p, ℓ.comp (frameChange r r' 0 p), hp, rfl⟩, fun u hu => ?_⟩
      have h := DFunLike.congr_fun (frameChange_zero_mul (r := r) (r' := r') (hr.2.1 p hp).1
        (hr'.2.1 p hp).2) (u p)
      exact congrArg ℓ h.symm }

/-- The change of frame is differentiable in the strip on the triangle. -/
theorem differentiableWithinAt_frameChange (hr : IsOverTriangle r K ψ)
    (hr' : IsOverTriangle r' K₀ ψ) (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p)
    (hp : p ∈ triangleStrip) :
    DifferentiableWithinAt ℝ (frameChange r r' 0) strip p :=
  (contDiffWithinAt_strip (contDiffOn_frameChange_zero (isFramedOn_triangle hr)
    (isFramedOn_triangle hr') hm) hp).differentiableWithinAt (by simp)

/-- The derivative of the change of frame in a direction is smooth on the triangle. -/
theorem contDiffOn_fderivWithin_frameChange (hr : IsOverTriangle r K ψ)
    (hr' : IsOverTriangle r' K₀ ψ) (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p) (w : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ (frameChange r r' 0) strip p w) triangleStrip := by
  refine (((contDiffOn_frameChange_zero (isFramedOn_triangle hr) (isFramedOn_triangle hr')
    hm).fderivWithin uniqueDiffOn_triangleStrip (m := ∞) le_rfl).clm_apply
      (contDiffOn_const (c := w))).congr fun p hp => ?_
  rw [fderivWithin_triangleStrip _ hp]

variable (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
  (hr' : IsOverTriangle r' K ψ) (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p)
  (hop : ∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p)
include hK hr hr' hm hop

/-- **Corresponding operators fix the potential.** -/
theorem potential_eq_of_reframe (hp : p ∈ triangleStrip) :
    fderivWithin ℝ (frameChange r r' 0) strip p (1, 0) +
        ContactIndependence.frameStructure r' K p *
          fderivWithin ℝ (frameChange r r' 0) strip p (0, 1) +
        r'.potential p * frameChange r r' 0 p = frameChange r r' 0 p * r.potential p := by
  set C := frameChange r r' 0
  have hC := contDiffOn_frameChange_zero (isFramedOn_triangle hr) (isFramedOn_triangle hr') hm
  have hI : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ triangleStrip := fun q hq =>
    ContactIndependence.mem_triangleStrip_of_mem_interior hq
  have hd := contDiffOn_fderivWithin_frameChange hr hr' hm
  refine Set.EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (f := fun p => fderivWithin ℝ C strip p (1, 0) +
      ContactIndependence.frameStructure r' K p * fderivWithin ℝ C strip p (0, 1) +
        r'.potential p * C p) (g := fun p => C p * r.potential p) (fun q hq => ?_)
    (((hd _).continuousOn.add ((hK.contDiffOn_frameStructure hr').continuousOn.clm_comp
      (hd _).continuousOn)).add (hr'.2.2.2.1.continuousOn.clm_comp hC.continuousOn))
    (hC.continuousOn.clm_comp hr.2.2.2.1.continuousOn) hI
    (sdiff_subset.trans FloerAnalysis.Orientation.strip_subset_closure_interior) hp
  have hqtriangleStrip := hI hq
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨u, hu, hev⟩ := exists_bump_triangleSections hq w
  have hu0 : fderivWithin ℝ u strip q = 0 := by
    rw [(hev.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hev.eq_of_nhds]
    simp
  have hud : DifferentiableWithinAt ℝ u strip q :=
    differentiableWithinAt_strip hu.1.2.1 hqtriangleStrip
  have h := hop u hu q hq
  simp only [reframe_zero_eq, triangleOperator, if_pos hqtriangleStrip] at h
  rw [fderivWithin_clm_apply (FloerAnalysis.Orientation.uniqueDiffOn_strip q hqtriangleStrip.1)
    (differentiableWithinAt_frameChange hr hr' hm hqtriangleStrip) hud, hu0, hev.eq_of_nhds] at h
  simp only [ContinuousLinearMap.comp_zero,
    zero_apply, zero_add, ContinuousLinearMap.flip_apply, map_zero, map_smul] at h
  exact smul_right_injective _ (triangleWeight_pos hqtriangleStrip.2).ne' h

/-- **The potentials correspond at every scaling.** -/
theorem movedTriangleRep_potential_spec (t : ℝ) (hp : p ∈ triangleStrip) :
    fderivWithin ℝ (frameChange r r' 0) strip p (1, 0) + movedTerm r r' K t p =
      frameChange r r' 0 p * (movedTriangleRep r r' K t).potential p := by
  have e1 : movedTerm r r' K 1 p = ContactIndependence.frameStructure r' K p *
      fderivWithin ℝ (frameChange r r' 0) strip p (0, 1) +
        r'.potential p * frameChange r r' 0 p := by
    rw [movedTerm, scaledTriangleRep_potential_of_eq (hK.frameStructure_scaled_one r' hp)
      (hK.frameStructure_mul_self hr' hp), hK.frameStructure_scaled_one r' hp]
  show _ = frameChange r r' 0 p * (r.potential p + _)
  rw [mul_add, ← potential_eq_of_reframe hK hr hr' hm hop hp, ← mul_assoc,
    frameChange_zero_mul (hr.2.1 p hp).1 (hr'.2.1 p hp).2, one_mul, e1]
  exact add_eq_add_add_sub _ _ _ _

/-- **The change carries the moved operator** to that of the second representative moved. -/
theorem triangleOperator_movedTriangleRep (t : ℝ) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ triangleSections d) :
    triangleOperator (scaledTriangleRep r' K t) (scaledFamily t K) (r.reframe r' 0 ξ) =
      r.reframe r' 0 (triangleOperator (movedTriangleRep r r' K t) (scaledFamily t K) ξ) := by
  rw [reframe_zero_eq, reframe_zero_eq]
  funext p
  show triangleFieldOperator (ContactIndependence.frameStructure r' (scaledFamily t K))
      (scaledTriangleRep r' K t).potential (fun q => frameChange r r' 0 q (ξ q)) p =
    frameChange r r' 0 p (triangleFieldOperator (ContactIndependence.frameStructure r
      (scaledFamily t K)) (movedTriangleRep r r' K t).potential ξ p)
  by_cases hp : p ∈ triangleStrip
  · refine triangleFieldOperator_fieldMul hp (differentiableWithinAt_frameChange hr hr' hm hp)
      (frameStructure_mul_frameChange (hm p hp) (hr.2.1 p hp).1 (hr'.2.1 p hp).1) ?_
      (differentiableWithinAt_strip hξ.1.2.1 hp)
    rw [← movedTriangleRep_potential_spec hK hr hr' hm hop t hp, movedTerm]
    exact add_assoc _ _ _
  · rw [triangleFieldOperator_of_notMem _ _ _ hp, triangleFieldOperator_of_notMem _ _ _ hp,
      map_zero]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] hr hr' hm hop in
/-- **At the outer ends** the potential moves by the difference of the structures times the
derivative in time of the change. -/
theorem movedTriangleRep_potential_outer (t : ℝ) (hp : p ∈ triangleStrip) (h : 1 ≤ |p.2|) :
    (movedTriangleRep r r' K t).potential p = r.potential p + frameChange r' r 0 p *
      ((ContactIndependence.frameStructure r' (scaledFamily t K) p -
          ContactIndependence.frameStructure r' K p) *
        fderivWithin ℝ (frameChange r r' 0) strip p (0, 1)) := by
  have h1 := hK.frameStructure_scaled_one r' hp
  show r.potential p + _ * (_ - _) = _
  rw [movedTerm, movedTerm, h1,
    scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate h),
    scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate h), add_sub_add_right_eq_sub,
    sub_mul]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **At the middle corner**, in its coordinates, the same. -/
theorem cornerRep_movedTriangleRep_potential {q : ℝ × ℝ} (hq : q ∈ strip) (h2 : q.2 ≤ -2)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (cornerRep (movedTriangleRep r r' K t) (scaledFamily t K)).potential q =
      (cornerRep r K).potential q + frameChange r' r 0 (cornerPoint q) *
        ((ContactIndependence.frameStructure r' (scaledFamily t K) (cornerPoint q) -
            ContactIndependence.frameStructure r' K (cornerPoint q)) *
          fderivWithin ℝ (fun a => frameChange r r' 0 (cornerPoint a)) strip q (0, 1)) := by
  have hq0 : q.2 < 0 := by linarith
  have hp := (cornerPoint_mem hq hq0).1
  set p := cornerPoint q with hpdef
  set c := cornerDerivative q
  set D := frameChange r' r 0 p
  set P := fderivWithin ℝ (frameChange r r' 0) strip p (1, 0)
  set T := fderivWithin ℝ (frameChange r r' 0) strip p (0, 1) with hT
  set A₁ := ContactIndependence.frameStructure r' K p
  set W := (cornerRep r' K).potential q * frameChange r r' 0 p with hW
  have hDC : D * frameChange r r' 0 p = 1 := frameChange_zero_mul (hr'.2.1 p hp).1 (hr.2.1 p hp).2
  -- the potential read at the corner for any scaling
  have key : ∀ u ∈ Icc (0 : ℝ) 1,
      (cornerRep (movedTriangleRep r r' K u) (scaledFamily u K)).potential q =
        D * (c.re • P + c.im • T + ContactIndependence.frameStructure r' (scaledFamily u K) p *
          (c.re • T - c.im • P) + W) := by
    intro u hu
    set A := ContactIndependence.frameStructure r' (scaledFamily u K) p with hA
    have hsq : A * A = -1 := (hK.scaled hu).frameStructure_mul_self hr' hp
    have hAD : scaleBy (starRingEnd ℂ c)
        (ContactIndependence.frameStructure r (scaledFamily u K) p) *
        D = D * scaleBy (starRingEnd ℂ c) A := by
      have e := frameStructure_mul_frameChange (K := scaledFamily u K) (r := r') (r' := r)
        (hm p hp).symm (hr'.2.1 p hp).1 (hr.2.1 p hp).1
      have e1 : ContinuousLinearMap.id ℝ (Fin d → ℂ) = 1 := rfl
      refine ContinuousLinearMap.ext fun w => ?_
      have e' : ∀ z, ContactIndependence.frameStructure r (scaledFamily u K) p (D z) = D (A z) :=
        DFunLike.congr_fun e
      show scaleBy _ _ (D w) = D (scaleBy _ A w)
      simp only [scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
        e']
    have hcorner : scaleBy (starRingEnd ℂ c) A * (scaledTriangleRep r' K u).potential p =
        (cornerRep r' K).potential q :=
      cornerRep_scaledTriangleRep_potential hq h2 hsq
    have hpot : D * (P + movedTerm r r' K u p) = (movedTriangleRep r r' K u).potential p := by
      rw [movedTriangleRep_potential_spec hK hr hr' hm hop u hp, ← mul_assoc, hDC, one_mul]
    show scaleBy (starRingEnd ℂ c) (ContactIndependence.frameStructure r (scaledFamily u K) p) *
      (movedTriangleRep r r' K u).potential p = _
    rw [← hpot, ← mul_assoc, hAD, mul_assoc, movedTerm, ← hA, scaleBy_conj_mul_derivative hsq, hW,
      ← hcorner]
  have hone := key 1 (right_mem_Icc.2 zero_le_one)
  rw [movedTriangleRep_one, hK.frameStructure_scaled_one r' hp,
    show (cornerRep r (scaledFamily 1 K)).potential q = (cornerRep r K).potential q by
      show scaleBy _ (ContactIndependence.frameStructure r (scaledFamily 1 K) p) * _ = _
      rw [hK.frameStructure_scaled_one r hp]
      rfl] at hone
  have hder : fderivWithin ℝ (fun a => frameChange r r' 0 (cornerPoint a)) strip q (0, 1) =
      c.re • T - c.im • P := by
    refine (fderivWithin_comp_cornerPoint hq hq0
      (differentiableWithinAt_frameChange hr hr' hm hp) (0, 1)).trans ?_
    simp only [c, mul_zero, mul_one, add_zero, zero_sub, neg_smul]
    abel
  rw [key t ht, hone, hder]
  exact mul_add_change _ _ _ _ _ _

/-- **The moved representative lies over the class.** -/
theorem isOverTriangle_movedTriangleRep (ht : t ∈ Icc (0 : ℝ) 1) :
    IsOverTriangle (movedTriangleRep r r' K t) (scaledFamily t K) ψ := by
  set A := ContactIndependence.frameStructure r' (scaledFamily t K)
  set A₁ := ContactIndependence.frameStructure r' K
  have hm' : ∀ p ∈ triangleStrip, r.map p = r'.map p := fun p hp => (hm p hp).symm
  have hC := contDiffOn_frameChange_zero (isFramedOn_triangle hr) (isFramedOn_triangle hr') hm
  have hD := contDiffOn_frameChange_zero (isFramedOn_triangle hr') (isFramedOn_triangle hr) hm'
  have hB₁ := (hK.scaled (right_mem_Icc.2 zero_le_one)).contDiffOn_frameStructure hr'
  have hpot : ∀ {u}, u ∈ Icc (0 : ℝ) 1 →
      ContDiffOn ℝ ∞ (fun p => movedTerm r r' K u p) triangleStrip := fun {u} hu =>
    (((hK.scaled hu).contDiffOn_frameStructure hr').clm_comp
      (contDiffOn_fderivWithin_frameChange hr hr' hm _)).add
      ((hK.isOverTriangle_scaled hr' hu).2.2.2.1.clm_comp hC)
  have hs : ContDiffOn ℝ ∞ (movedTriangleRep r r' K t).potential triangleStrip :=
    hr.2.2.2.1.add (hD.clm_comp ((hpot ht).sub (hpot (right_mem_Icc.2 zero_le_one))))
  obtain ⟨hA, hAc⟩ := (hK.scaled ht).exists_endLimit_frameStructure
    (hK.isOverTriangle_scaled hr' ht)
  obtain ⟨hA₁, hA₁c⟩ := hK.exists_endLimit_frameStructure hr'
  -- the correction at an end
  have hcorr : ∀ {σ : ℤˣ} {e : ℝ × ℝ → ℝ × ℝ} {a a₁ l l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      FloerAnalysis.Orientation.EndLimit (fun q => A (e q)) a σ →
      FloerAnalysis.Orientation.EndLimit (fun q => A₁ (e q)) a₁ σ →
      FloerAnalysis.Orientation.EndLimit (fun q => frameChange r r' 0 (e q)) l σ →
      FloerAnalysis.Orientation.EndLimit (fun q => frameChange r' r 0 (e q)) l' σ →
      FloerAnalysis.Orientation.EndLimit (fun q => frameChange r' r 0 (e q) *
        ((A (e q) - A₁ (e q)) *
        fderivWithin ℝ (fun a => frameChange r r' 0 (e a)) strip q (0, 1))) (fun _ => 0) σ :=
    fun {σ e a a₁ l l'} ha ha₁ hl hl' =>
      (hl'.mul ((ha.sub ha₁).mul (hl.fderivWithin_apply (0, 1)))).congr_limit fun s _ => by
        simp
  have hout : ∀ {σ : ℤˣ} {z : X}, r.HasEnd z σ → r'.HasEnd z σ →
      (movedTriangleRep r r' K t).HasEnd z σ := fun {σ z} he he' => by
    obtain ⟨a, ha⟩ := hA σ
    obtain ⟨a₁, ha₁⟩ := hA₁ σ
    have hS := endRegion_subset_triangleStrip σ
    obtain ⟨l, hl⟩ := exists_endLimit_frameChange hS
      (⟨fun p hp => hr.2.1 p hp, hr.2.2.1⟩ : IsFramedOn r triangleStrip)
      (isFramedOn_triangle hr') hm he he'
    obtain ⟨l', hl'⟩ := exists_endLimit_frameChange hS (isFramedOn_triangle hr')
      (isFramedOn_triangle hr) hm' he' he
    refine hasEnd_add_potential (T := 1) he rfl rfl (hr.2.2.2.1.mono hS)
      (hcorr (e := id) ha ha₁ hl hl') fun q hq hT => ?_
    refine movedTriangleRep_potential_outer hK t ?_ ?_
    · exact hS ⟨hq, show (0 : ℝ) < _ by linarith⟩
    · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hT <;>
        first | exact hT.le.trans (le_abs_self _) | exact le_abs.2 (Or.inr (by linarith))
  obtain ⟨hu, hf, hsm, -, hedge, hx, hv, hy⟩ := id hr
  refine ⟨hu, hf, hsm, hs, hedge, hout hx hr'.2.2.2.2.2.1, hout hv hr'.2.2.2.2.2.2.1, ?_⟩
  obtain ⟨a, ha⟩ := hAc
  obtain ⟨a₁, ha₁⟩ := hA₁c
  have hfr := isFramedOn_cornerRep hr
  have hfr' := isFramedOn_cornerRep hr'
  have hmc : ∀ q ∈ FloerAnalysis.Orientation.endRegion (-1) 1,
      (cornerRep r' K).map q = (cornerRep r K).map q := fun q hq =>
    hm _ (cornerPoint_mem_of_endRegion hq).1
  obtain ⟨l, hl⟩ := exists_endLimit_frameChange Subset.rfl hfr hfr' hmc hy hr'.2.2.2.2.2.2.2
  obtain ⟨l', hl'⟩ := exists_endLimit_frameChange Subset.rfl hfr' hfr
    (fun q hq => (hmc q hq).symm) hr'.2.2.2.2.2.2.2 hy
  have e : ∀ (r r' : StripRep d X), frameChange (cornerRep r K) (cornerRep r' K) 0 =
      fun q => frameChange r r' 0 (cornerPoint q) := fun r r' => by
    simp only [frameChange_zero_eq]
    rfl
  rw [e] at hl hl'
  refine hasEnd_add_potential (T := 2) hy
    (by unfold cornerRep movedTriangleRep StripRep.map; rfl)
    (by unfold cornerRep movedTriangleRep StripRep.frame; rfl)
    (contDiffOn_cornerRep_potential hr (hK.contDiffOn_frameStructure hr))
    (hcorr (e := cornerPoint) ha ha₁ hl hl') fun q hq hT => ?_
  simp at hT
  exact cornerRep_movedTriangleRep_potential hK hr hr' hm hop hq (by linarith) ht

end FarFloer.Signs

end
