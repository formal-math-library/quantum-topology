import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Clasper.TubeRegluing
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.OrientedSurgeryLink.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Oriented Dehn surgery as framed surgery

* `Manifold3.SurgeryData.det_fderiv_shear`: the Jacobian determinant of the shear is `1`.
* `Manifold3.SurgeryData.preservesAt_shear`: the shear preserves the standard orientation of `ℝ ×
  ℂ`.
* `Clasper.tubeCores_tube`: the cores of the solid tori of a tube of a link are the components of
  the link.
* `Clasper.exists_isFramedSurgery_of_isOrientedDehnSurgery`: a result of the oriented Dehn surgery
  along a tube of a link with coefficient `0 / 1` on every component is presented as the result of
  the surgery along the solid tori of the tube.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.SurgeryData

/-- The Jacobian determinant of the shear is `1`. -/
theorem det_fderiv_shear (k : ℤ) (p : ℝ × ℂ) : (fderiv ℝ (shear k) p).det = 1 := by
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have hk := Complex.ofRealCLM.hasFDerivAt.comp p (h1.const_mul (k : ℝ))
  have hexp := (hk.neg.mul_const Complex.I).cexp
  have h := h1.prodMk (hexp.mul h2)
  have hst : HasFDerivAt (shear k) _ p := h
  rw [hst.fderiv]
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  simp

/-- The shear preserves the standard orientation of `ℝ × ℂ`. -/
theorem preservesAt_shear (k : ℤ) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (shear k) p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [det_fderiv_shear]
  exact one_pos

end Manifold3.SurgeryData

namespace Clasper

open Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oY : Manifold.Orientation (𝓡 3) Y}
  {oN : Manifold.Orientation (𝓡 3) N} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The cores of the solid tori of a tube of a link are the components of the link. -/
theorem tubeCores_tube (T : Knot.Tube L) :
    GraphClasper.tubeCores (fun i => T i) = L.carrier := by
  unfold GraphClasper.tubeCores Knot.Link.carrier
  simp only [T.core]

/-- A result of the oriented Dehn surgery along a tube of a link with coefficient `0 / 1` on
every component is presented as the result of the surgery along the solid tori of the tube: by
a map which on the complement of the link is the embedding of the complement, and by the new
solid tori, sheared so that the parallels of the tube become their meridians. -/
theorem exists_isFramedSurgery_of_isOrientedDehnSurgery
    (h : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) oN) :
    ∃ (f : Y → N) (ν : Fin n → ℝ × ℂ → N), IsFramedSurgery oY (fun i => T i) oN f ν := by
  classical
  obtain ⟨hN2, hTo, e, g, r, s, he, hes, ⟨oU, hoU1, hoU2⟩, hgs, hgo, hcov, hdet, hglue⟩ := h
  have := hN2
  have hr : ∀ i, r i = -1 := fun i => by
    have := hdet i
    linarith
  have hgb : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)
  have hgc : ∀ i, Continuous (g i) := fun i => (hgs i).continuous
  have hpt : ∀ p : Y, p ∉ L.complement → Nonempty N := by
    intro p hp
    rw [Knot.Link.mem_complement] at hp
    push Not at hp
    obtain ⟨i, -⟩ := hp
    exact ⟨g i (0, 0)⟩
  let f : Y → N := fun p => if hp : p ∈ L.complement then e ⟨p, hp⟩ else (hpt p hp).some
  let ν : Fin n → ℝ × ℂ → N := fun i => g i ∘ SurgeryData.shear (s i)
  have hf : ∀ y : L.complement, f y = e y := fun y => dif_pos y.2
  have hfe : (fun y : L.complement => f y) = e := funext hf
  have hfAt : ∀ p (hp : p ∈ L.complement), ContMDiffAt (𝓡 3) (𝓡 3) ∞ f p := by
    intro p hp
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y : L.complement => f y) ⟨p, hp⟩ := by
      rw [hfe]
      exact hes _
    exact contMDiffAt_subtype_iff.1 h1
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : L.complement → Y) := contMDiff_subtype_val
  refine ⟨f, ν, T.isFramedTubes hTo, isTubeRegluing_of_t2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals try rw [tubeCores_tube]
  · intro p hp
    exact (hfAt p hp).contMDiffWithinAt
  · intro p hp q hq hpq
    have h1 : e ⟨p, hp⟩ = e ⟨q, hq⟩ := by
      rw [← hf ⟨p, hp⟩, ← hf ⟨q, hq⟩]
      exact hpq
    exact congrArg Subtype.val (he.injective h1)
  · intro p hp
    have h1 : oU.PreservesAt oN (f ∘ (Subtype.val : L.complement → Y)) ⟨p, hp⟩ := by
      have h2 : f ∘ (Subtype.val : L.complement → Y) = e := hfe
      rw [h2]
      exact hoU2 _
    exact Manifold.Orientation.PreservesAt.of_comp_right (hoU1 ⟨p, hp⟩) h1
      ((hfAt p hp).mdifferentiableAt (by simp))
      ((hval ⟨p, hp⟩).mdifferentiableAt (by simp))
  · intro i
    exact ((hgs i).comp (SurgeryData.contDiff_shear (s i)).contMDiff).contMDiffOn
  · intro i q _
    exact Manifold.Orientation.PreservesAt.comp (hgo i _) (SurgeryData.preservesAt_shear (s i) q)
      ((hgs i _).mdifferentiableAt (by simp))
      ((SurgeryData.contDiff_shear (s i)).contMDiff.mdifferentiableAt (by simp))
  · intro i j q _ q' _ hqq
    have hqq' : g i (q.1, Complex.exp (-((((s i : ℝ) * q.1 : ℝ)) : ℂ) * Complex.I) * q.2) =
        g j (q'.1, Complex.exp (-((((s j : ℝ) * q'.1 : ℝ)) : ℂ) * Complex.I) * q'.2) := hqq
    obtain ⟨hij, hw, k, hk⟩ := SurgeryData.eq_of_apply_eq he.isEmbedding hgs hgb hdet hglue hqq'
    subst hij
    have h1 : Complex.exp (-((((s i : ℝ) * q.1 : ℝ)) : ℂ) * Complex.I) =
        Complex.exp (-((((s i : ℝ) * q'.1 : ℝ)) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_neg]
      refine exp_mul_I_eq_of_sub_eq (k := -(s i * k)) ?_
      push_cast
      linear_combination (-(s i : ℝ)) * hk
    rw [h1] at hw
    exact ⟨rfl, mul_left_cancel₀ (Complex.exp_ne_zero _) hw, exp_mul_I_eq_of_sub_eq hk⟩
  · rintro i a ⟨p, hp, hpa⟩
    refine SurgeryData.core_notMem_range he.isInducing hgc hglue i a ⟨⟨p, hp⟩, ?_⟩
    rw [← hf ⟨p, hp⟩]
    refine hpa.trans ?_
    simp [ν, SurgeryData.shear]
  · refine eq_univ_of_forall fun z => ?_
    have hz : z ∈ range e ∪ ⋃ i, range (g i) := hcov ▸ mem_univ z
    rcases hz with ⟨y, rfl⟩ | hz
    · exact Or.inl ⟨y, y.2, hf y⟩
    · obtain ⟨i, ⟨a, w⟩, rfl⟩ := mem_iUnion.1 hz
      by_cases hw : ‖w‖ < 1
      · refine Or.inr (mem_iUnion.2 ⟨i, (a, Complex.exp ((((s i : ℝ) * a : ℝ) : ℂ) *
          Complex.I) * w), ⟨mem_univ _, ?_⟩, ?_⟩)
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact hw
        · simp only [ν, Function.comp_apply, SurgeryData.shear]
          rw [← mul_assoc, ← Complex.exp_add]
          simp
      · have hw0 : w ≠ 0 := by
          rintro rfl
          exact hw (by simp)
        obtain ⟨y, hy⟩ := SurgeryData.apply_mem_range hglue i a hw0
        exact Or.inl ⟨y, y.2, (hf y).trans hy⟩
  · intro i t φ ρ hρ
    have hne : (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.1.ne') (Complex.exp_ne_zero _)
    have hx : T i (t, (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
        T i (((1 : ℤ) : ℝ) * (t + (s i : ℝ) * φ) + (s i : ℝ) * (-φ),
          Complex.exp (((Real.log ρ : ℝ) : ℂ) +
            ((((0 : ℤ) : ℝ) * (t + (s i : ℝ) * φ) + (r i : ℝ) * (-φ) : ℝ) : ℂ) * Complex.I)) := by
      rw [hr]
      congr 2
      · push_cast
        ring
      · rw [Complex.exp_add, Complex.ofReal_log hρ.1.le,
          Complex.exp_log (by exact_mod_cast hρ.1.ne')]
        congr 2
        push_cast
        ring
    have h1 := hglue i ⟨_, T.mem_complement i t hne⟩ (-φ) (Real.log ρ) (t + (s i : ℝ) * φ) hx
    have h2 : f (T i (t, (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        e ⟨_, T.mem_complement i t hne⟩ := hf ⟨_, T.mem_complement i t hne⟩
    rw [h2, h1]
    change _ = g i (SurgeryData.shear (s i) _)
    congr 1
    simp only [SurgeryData.shear]
    refine Prod.ext rfl ?_
    simp only
    rw [Complex.exp_add, Complex.ofReal_log hρ.1.le, Complex.exp_log (by exact_mod_cast hρ.1.ne'),
      mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

end Clasper
