/-
Framed solid tori: periodicity, their cores, the link of the cores, and the tubes of a link.
-/
import Canon.Clasper.FramedSurgery
import Canon.Knot.Basic
import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Framed solid tori

A family of framed solid tori (`Clasper.IsFramedTubes`) presents a framed link with a tubular
neighbourhood of each component.

## Main results

* `Clasper.IsFramedTubes.apply_eq_iff`, `Clasper.IsFramedTubes.periodic`: two points of the solid
  tori have the same image exactly when they agree up to the period of the angle.
* `Clasper.IsFramedTubes.notMem_tubeCores`: the punctured solid tori do not meet the cores.
* `Clasper.IsFramedTubes.isCompact_tubeCores`: the cores form a compact set.
* `Clasper.IsFramedTubes.exists_link`: the cores are the components of a link.
* `Knot.Tube.isFramedTubes`: the solid tori of a tube of a link in an oriented 3-manifold which
  preserves orientation are framed solid tori.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- Two real angles which differ by a multiple of `2π` have the same exponential. -/
theorem exp_mul_I_eq_of_sub_eq {s t : ℝ} {k : ℤ} (h : s - t = k * (2 * Real.pi)) :
    Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  have h1 : (s : ℂ) = t + k * (2 * Real.pi) := by
    have h2 := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at h2
    linear_combination h2
  rw [h1]
  ring

/-- Two real angles with the same exponential differ by a multiple of `2π`. -/
theorem exists_int_of_exp_mul_I_eq {s t : ℝ}
    (h : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I)) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have h1 : ((s - t - k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    linear_combination hk
  have h2 := (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
  have h3 : s - t - k * (2 * Real.pi) = 0 := by exact_mod_cast h2
  linarith

section Curve

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']

/-- A map which preserves orientation at a point carries a curve with non-zero velocity through
that point to a curve with non-zero velocity. -/
theorem mfderiv_comp_ne_zero_of_preservesAt {o₁ : Manifold.Orientation I₁ M₁}
    {o₂ : Manifold.Orientation I₂ M₂} {f : M₁ → M₂} {g : N' → M₁} {t : N'}
    (hpres : o₁.PreservesAt o₂ f (g t)) (hf : MDifferentiableAt I₁ I₂ f (g t))
    (hg : MDifferentiableAt J I₁ g t) (h0 : mfderiv J I₁ g t ≠ 0) :
    mfderiv J I₂ (fun s => f (g s)) t ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, mfderiv J I₁ g t v ≠ 0 := by
    by_contra hall
    exact h0 (ContinuousLinearMap.ext fun v => not_not.1 fun hv => hall ⟨v, hv⟩)
  intro h
  have hcomp : mfderiv J I₂ (f ∘ g) t = (mfderiv I₁ I₂ f (g t)).comp (mfderiv J I₁ g t) :=
    mfderiv_comp t hf hg
  obtain ⟨A, hA, -⟩ := hpres
  have h1 : mfderiv I₁ I₂ f (g t) (mfderiv J I₁ g t v) = 0 := by
    have := DFunLike.congr_fun hcomp v
    rw [show (f ∘ g) = fun s => f (g s) from rfl, h] at this
    exact this.symm
  rw [← hA] at h1
  exact hv (A.injective (h1.trans (map_zero A).symm))

end Curve

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι : Type*} {κ : ι → ℝ × ℂ → M}

namespace IsFramedTubes

/-- Two points of framed solid tori have the same image exactly when they lie in the same solid
torus, have the same disc coordinate, and their angles agree modulo `2π`. -/
theorem apply_eq_iff (h : IsFramedTubes o κ) {x x' : ι} {t t' : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 1)
    (hw' : ‖w'‖ ≤ 1) :
    κ x (t, w) = κ x' (t', w') ↔ x = x' ∧ w = w' ∧
      Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((t' : ℂ) * Complex.I) :=
  h.2.2.2 x x' (t, w) ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩ (t', w')
    ⟨mem_univ _, mem_closedBall_zero_iff.2 hw'⟩

/-- Framed solid tori have period `2π` in the angle. -/
theorem periodic (h : IsFramedTubes o κ) (x : ι) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    κ x (t + 2 * Real.pi, w) = κ x (t, w) :=
  (h.apply_eq_iff hw hw).2
    ⟨rfl, rfl, exp_mul_I_eq_of_sub_eq (k := 1) (by push_cast; ring)⟩

/-- The punctured solid tori of a family of framed solid tori do not meet the cores. -/
theorem notMem_tubeCores (h : IsFramedTubes o κ) (x : ι) (t : ℝ) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ ≤ 1) : κ x (t, w) ∉ GraphClasper.tubeCores κ := by
  intro hmem
  obtain ⟨x', t', ht'⟩ : ∃ x' t', κ x' (t', 0) = κ x (t, w) := by
    simpa [GraphClasper.tubeCores] using hmem
  exact hw0 ((h.apply_eq_iff (by simp) hw).1 ht').2.1.symm

/-- The cores of framed solid tori are smooth curves. -/
theorem contMDiff_core (h : IsFramedTubes o κ) (x : ι) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => κ x (t, 0) := by
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ fun t : ℝ => (t, (0 : ℂ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  exact (h.2.1 x).comp_contMDiff hg fun t => ⟨mem_univ _, by simp⟩

/-- The cores of framed solid tori form a compact set. -/
theorem isCompact_tubeCores (h : IsFramedTubes o κ) : IsCompact (GraphClasper.tubeCores κ) := by
  have := h.1
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hrange : ∀ x, range (fun t : ℝ => κ x (t, 0)) =
      (fun t : ℝ => κ x (t, 0)) '' Icc 0 (2 * Real.pi) := by
    intro x
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    have hmem := toIcoMod_mem_Ico hpi 0 t
    rw [zero_add] at hmem
    refine ⟨toIcoMod hpi 0 t, ⟨hmem.1, hmem.2.le⟩, ?_⟩
    refine (h.apply_eq_iff (by simp) (by simp)).2
      ⟨rfl, rfl, exp_mul_I_eq_of_sub_eq (k := -toIcoDiv hpi 0 t) ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  unfold GraphClasper.tubeCores
  refine isCompact_iUnion fun x => ?_
  rw [hrange x]
  exact isCompact_Icc.image (h.contMDiff_core x).continuous

/-- The cores of framed solid tori are the components of a link. -/
theorem exists_link [IsManifold I ∞ M] [T2Space M] (h : IsFramedTubes o κ) :
    ∃ (c : ℕ) (e : Fin c ≃ ι) (L : Knot.Link I M c), ∀ j t, L j t = κ (e j) (t, 0) := by
  have := h.1
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨c, e.symm,
    { toFun := fun j t => κ (e.symm j) (t, 0)
      contMDiff' := fun j => h.contMDiff_core (e.symm j)
      periodic' := fun j t => h.periodic (e.symm j) t (by simp)
      mfderiv_ne_zero' := fun j t => ?_
      injective' := fun i j s t hst => ?_ }, fun j t => rfl⟩
  · have hball : (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 ((t, 0) : ℝ × ℂ) :=
      prod_mem_nhds Filter.univ_mem (Metric.closedBall_mem_nhds _ one_pos)
    have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I (κ (e.symm j)) (t, 0) :=
      ((h.2.1 (e.symm j)).contMDiffAt hball).mdifferentiableAt (by simp)
    have hgd : HasFDerivAt (fun s : ℝ => (s, (0 : ℂ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t)
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun s : ℝ => (s, (0 : ℂ))) t :=
      hgd.differentiableAt.mdifferentiableAt
    refine mfderiv_comp_ne_zero_of_preservesAt (g := fun s : ℝ => (s, (0 : ℂ)))
      (h.2.2.1 (e.symm j) (t, 0) ⟨mem_univ _, by simp⟩) hf hg ?_
    rw [mfderiv_eq_fderiv, hgd.fderiv]
    intro h0
    have h1 : ((1 : ℝ), (0 : ℂ)) = 0 := DFunLike.congr_fun h0 (1 : ℝ)
    exact one_ne_zero (congrArg Prod.fst h1)
  · obtain ⟨h1, -, h3⟩ := (h.apply_eq_iff (by simp) (by simp)).1 hst
    exact ⟨e.symm.injective h1, exists_int_of_exp_mul_I_eq h3⟩

end IsFramedTubes

end General

end Clasper

namespace Knot.Tube

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Knot.Link (𝓡 3) M n}

/-- The solid tori of a tube of a link in an oriented 3-manifold, when the tube preserves
orientation, are framed solid tori: a link with a tubular neighbourhood is a framed link, the
framing being that of the parallels of the tube. -/
theorem isFramedTubes (T : Knot.Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) : Clasper.IsFramedTubes o fun i => T i := by
  refine ⟨inferInstance, fun i => ?_, fun i q _ => hT i q, fun i j q _ q' _ => ?_⟩
  · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (T.contMDiff i).contMDiffOn
  · constructor
    · intro h
      obtain ⟨h1, h2, k, hk⟩ := T.injective (s := q.1) (t := q'.1) (w := q.2) (w' := q'.2) h
      exact ⟨h1, h2, Clasper.exp_mul_I_eq_of_sub_eq hk⟩
    · rintro ⟨rfl, h2, h3⟩
      obtain ⟨k, hk⟩ := Clasper.exists_int_of_exp_mul_I_eq h3
      have hper : Function.Periodic (fun t : ℝ => T i (t, q'.2)) (2 * Real.pi) :=
        fun t => T.periodic i t q'.2
      have h4 := hper.int_mul k q'.1
      have h5 : q = (q'.1 + k * (2 * Real.pi), q'.2) := Prod.ext (by simp; linarith) h2
      rw [h5]
      exact h4

end Knot.Tube
