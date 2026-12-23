/-
Every smooth projective variety is a smooth variety in a product of two Grassmannians.
-/
import Canon.Lemmas.Checks.SmoothPoints
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.Variety
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Smooth subschemes of projective space

Homogeneous polynomials in `n` variables define a closed subscheme of the projective space of
dimension `n - 1`.  Its charts are the affine schemes on which one of the coordinates is `1`.  If
these are smooth over `ℂ`, then the points of the scheme form a smooth projective variety in
`G(1, ℂ^n) × G(0, ℂ^n)`.

## Main definitions

* `Checks.SmoothPoints.ofEquations`: the variety that the polynomials define.

## Main results

* `Checks.SmoothPoints.exists_equiv_ofEquations`: its points are the common zeros in the projective
  space.
-/

open Module Module.Grassmannian MvPolynomial FurtherNotions.WeightFiltration Topology
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace Checks.SmoothPoints

/-- The value of a polynomial at the classes of the variables is its class. -/
theorem aeval_mk_X {ι : Type*} {I : Ideal (MvPolynomial ι ℂ)} (F : MvPolynomial ι ℂ) :
    aeval (fun i => Ideal.Quotient.mk I (X i)) F = Ideal.Quotient.mk I F :=
  DFunLike.congr_fun (algHom_ext (f := aeval _) (g := Ideal.Quotient.mkₐ ℂ I) fun i => by simp) F

/-- The points of the zero scheme of a set of polynomials are the common zeros. -/
theorem mem_points_quotient_iff {ι : Type*} (P : Set (MvPolynomial ι ℂ)) (x : ι → ℂ) :
    x ∈ points (fun i => Ideal.Quotient.mk (Ideal.span P) (X i)) ↔ ∀ F ∈ P, eval x F = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩ F hF
    rw [eval_comp, aeval_mk_X, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hF), map_zero]
  · intro hx
    refine ⟨Ideal.Quotient.liftₐ _ (aeval x) fun F hF => ?_, _root_.funext fun i => ?_⟩
    · have h₁ : Ideal.span P ≤ RingHom.ker (aeval x : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) :=
        Ideal.span_le.2 fun F hF => by
          rw [SetLike.mem_coe, RingHom.mem_ker, ← hx F hF, ← coe_aeval_eq_eval]
          rfl
      exact h₁ hF
    · exact aeval_X x i

variable {n : ℕ} {P : Set (MvPolynomial (Fin n) ℂ)}

/-- The common zeros outside the origin of a set of polynomials. -/
def zeroCone (P : Set (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ≠ 0 ∧ ∀ F ∈ P, eval x F = 0}

/-- The zeros of homogeneous polynomials form a cone. -/
theorem isPuncturedCone_zeroCone (hP : ∀ F ∈ P, ∃ d, F.IsHomogeneous d) :
    IsPuncturedCone (zeroCone P) where
  zero_notMem h := h.1 rfl
  smul_mem hc x hx := ⟨smul_ne_zero hc hx.1, fun F hF => by
    obtain ⟨d, hd⟩ := hP F hF
    rw [eval_smul_of_isHomogeneous hd, hx.2 F hF, mul_zero]⟩

/-- The zeros outside the origin form with the origin a Zariski closed set. -/
theorem isZariskiClosed_insert_zeroCone : IsZariskiClosed (insert 0 (zeroCone P)) := by
  refine ⟨{G | ∃ F ∈ P, ∃ i, G = X i * F}, fun x => ⟨?_, fun h => or_iff_not_imp_left.2 fun hx =>
    ⟨hx, fun F hF => ?_⟩⟩⟩
  · rintro hx _ ⟨F, hF, i, rfl⟩
    rw [eval_mul, eval_X]
    obtain rfl | hx := hx
    · rw [Pi.zero_apply, zero_mul]
    · rw [hx.2 F hF, mul_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h₁ := h _ ⟨F, hF, i, rfl⟩
    rw [eval_mul, eval_X] at h₁
    exact (mul_eq_zero.1 h₁).resolve_left hi

/-- The zeros outside the origin form a submanifold if the charts of the projective scheme that
the polynomials define are smooth. -/
theorem isSubmanifoldAt_zeroCone (hP : ∀ F ∈ P, ∃ d, F.IsHomogeneous d)
    (h : ∀ i, Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (insert (X i - 1) P)))
    {x : Fin n → ℂ} (hx : x ∈ zeroCone P) : IsSubmanifoldAt (zeroCone P) x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
  have hC := isPuncturedCone_zeroCone hP
  set V : Set (Fin n → ℂ) :=
    points fun j => Ideal.Quotient.mk (Ideal.span (insert (X i - 1) P)) (X j)
  have hV (y : Fin n → ℂ) : y ∈ V ↔ y i = 1 ∧ y ∈ zeroCone P := by
    rw [mem_points_quotient_iff, Set.forall_mem_insert, eval_sub, eval_X, map_one, sub_eq_zero]
    refine and_congr_right fun hy => (and_iff_right ?_).symm
    rintro rfl
    exact zero_ne_one hy
  have hV' {y : Fin n → ℂ} (hy : y i ≠ 0) (hyC : y ∈ zeroCone P) : (y i)⁻¹ • y ∈ V :=
    (hV _).2 ⟨inv_mul_cancel₀ hy, hC.smul_mem (inv_ne_zero hy) hyC⟩
  obtain ⟨φ, hφ⟩ := hV' hi hx
  have hs : IsSubmanifoldAt V ((x i)⁻¹ • x) := by
    rw [← hφ]
    have := h i
    refine isSubmanifoldAt_of_mem_smoothLocus ?_ ?_
    · rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
      intro a
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨F, aeval_mk_X F⟩
    · rw [Algebra.smoothLocus_eq_univ]
      trivial
  obtain ⟨r, hr, hr₁, hr₂⟩ := hs.exists_retract (hV' hi hx)
  have hc : ContDiffAt ℂ 1 (fun y : Fin n → ℂ => (y i)⁻¹ • y) x :=
    ((contDiff_apply ℂ ℂ i).contDiffAt.inv hi).smul contDiffAt_id
  have hne : ∀ᶠ y in 𝓝 x, y i ≠ 0 := (continuous_apply i).continuousAt.eventually_ne hi
  refine isSubmanifoldAt_of_retract (r := fun y => y i • r ((y i)⁻¹ • y)) hx ?_ ?_ ?_
  · exact (contDiff_apply ℂ ℂ i).contDiffAt.smul (ContDiffAt.comp x hr hc)
  · filter_upwards [hc.continuousAt.eventually hr₁, hne] with y hy hyi
    exact hC.smul_mem hyi ((hV _).1 hy).2
  · filter_upwards [hc.continuousAt.eventually hr₂, hne] with y hy hyi hyC
    rw [hy (hV' hyi hyC), smul_inv_smul₀ hyi]

/-- The homogeneous coordinates identify the points of a cone with lines. -/
theorem exists_equiv_conePoints {C : Set (Fin n → ℂ)} (hC : IsPuncturedCone C) :
    ∃ e : conePoints C ≃ {l : ℙ ℂ (Fin n → ℂ) // l.rep ∈ C},
      ∀ s φ (hφ : s.1.1.IsCoframe φ), (e s).1 =
        Projectivization.mk ℂ (FurtherTheory.homogeneousCoord φ) (homogeneousCoord_ne_zero hφ) := by
  choose φ hφ using fun s : conePoints C => exists_isCoframe s.1.1
  let f (s : conePoints C) : ℙ ℂ (Fin n → ℂ) :=
    Projectivization.mk ℂ (FurtherTheory.homogeneousCoord (φ s)) (homogeneousCoord_ne_zero (hφ s))
  have hf (s : conePoints C) (ψ : Fin 1 → Dual ℂ (Fin n → ℂ)) (hψ : s.1.1.IsCoframe ψ) :
      f s = Projectivization.mk ℂ (FurtherTheory.homogeneousCoord ψ)
        (homogeneousCoord_ne_zero hψ) := by
    obtain ⟨c, hc⟩ := FurtherTheory.exists_homogeneousCoord_eq_smul hψ (hφ s)
    exact (Projectivization.mk_eq_mk_iff' ..).2 ⟨c, hc.symm⟩
  have hmem (s : conePoints C) : (f s).rep ∈ C := by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _ (homogeneousCoord_ne_zero (hφ s))
    exact hc ▸ hC.smul_mem c.ne_zero (s.2 _ (hφ s))
  refine ⟨Equiv.ofBijective (fun s => ⟨f s, hmem s⟩) ⟨fun s t hst => ?_, fun l => ?_⟩, hf⟩
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ..).1 (congrArg Subtype.val hst)
    have h₁ : φ s 0 = (c : ℂ) • φ t 0 := (Pi.basisFun ℂ (Fin n)).ext fun j => by
      rw [Pi.basisFun_apply]
      exact (congrFun hc j).symm
    refine Subtype.ext (Prod.ext (Grassmannian.ext ?_) (Grassmannian.ext ?_))
    · rw [← hφ s, ← hφ t, iInf_unique, iInf_unique]
      exact (congrArg LinearMap.ker h₁).trans (LinearMap.ker_smul _ _ c.ne_zero)
    · exact (isCoframe_fin_zero _ Fin.elim0).symm.trans (isCoframe_fin_zero _ Fin.elim0)
  · obtain ⟨s, ψ, hψ, hs⟩ := exists_mem_conePoints hC l.2
    refine ⟨s, Subtype.ext ((hf s ψ hψ).trans ?_)⟩
    simp only [hs, Projectivization.mk_rep]

variable (hP : ∀ F ∈ P, ∃ d, F.IsHomogeneous d)
  (h : ∀ i, Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (insert (X i - 1) P)))

/-- The smooth projective variety that homogeneous polynomials define, if the charts of the
projective scheme that they define are smooth. -/
def ofEquations : SmoothProjectiveVariety where
  dim := n
  codimFst := 1
  codimSnd := 0
  points := conePoints (zeroCone P)
  isZariskiClosed :=
    isZariskiClosedPair_conePoints (isPuncturedCone_zeroCone hP) isZariskiClosed_insert_zeroCone
  isNonsingular := isNonsingularPair_conePoints (isPuncturedCone_zeroCone hP) fun _ =>
    isSubmanifoldAt_zeroCone hP h

/-- **Every smooth projective variety is one in a product of two Grassmannians**: if homogeneous
polynomials define a smooth closed subscheme of a projective space, then the homogeneous
coordinates identify the points of their variety with the common zeros in the projective space. -/
theorem exists_equiv_ofEquations :
    ∃ e : (ofEquations hP h).points ≃ {l : ℙ ℂ (Fin n → ℂ) // ∀ F ∈ P, eval l.rep F = 0},
      ∀ s φ (hφ : s.1.1.IsCoframe φ), (e s).1 =
        Projectivization.mk ℂ (FurtherTheory.homogeneousCoord φ) (homogeneousCoord_ne_zero hφ) := by
  obtain ⟨e, he⟩ := exists_equiv_conePoints (isPuncturedCone_zeroCone hP)
  exact ⟨e.trans (Equiv.subtypeEquivRight fun l => and_iff_right l.rep_nonzero), he⟩

end Checks.SmoothPoints
