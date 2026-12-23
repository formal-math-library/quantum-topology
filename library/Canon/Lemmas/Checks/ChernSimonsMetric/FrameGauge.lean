/-
Invariant orthonormal frames of hyperbolic 3-space and equivariant maps to `SL(2, ℂ)`.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Lemmas.Checks.ChernSimonsMetric.FrameLift

/-!
# Invariant frames and equivariant maps

A smooth orthonormal frame of hyperbolic 3-space that the group of a hyperbolic manifold preserves
has one orientation, so it is the image of the standard frame of the base point, or of its
opposite, under a smooth map to `SL(2, ℂ)`, which is equivariant up to sign.

## Main results

* `Checks.ChernSimonsMetric.exists_equivariant_mapsFrame`
-/

open Filter Topology ComplexConjugate Module Hyperbolic
open scoped MatrixGroups ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

open UpperHalfSpace

/-- Orthonormal tuples of three vectors are bases. -/
theorem det_ne_zero_of_isHyperbolicOrthonormal (B : Basis (Fin 3) ℝ (ℂ × ℝ)) {p : UpperHalfSpace}
    {w : Fin 3 → ℂ × ℝ} (hw : IsHyperbolicOrthonormal p w) : B.det w ≠ 0 := by
  have hli : LinearIndependent ℝ w := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have h : ∑ j, c j * (((w j).1 * conj (w i).1).re + (w j).2 * (w i).2) = 0 := by
      have h1 := congrArg (fun v : ℂ × ℝ => (v.1 * conj (w i).1).re + v.2 * (w i).2) hc
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_mul,
        Complex.re_sum] at h1
      rw [← Finset.sum_add_distrib] at h1
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h1.trans (by simp))
      simp
      ring
    simp only [hw _ i, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero 2 p.t_pos.ne')
  have h := (B.is_basis_iff_det (v := w)).1 ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp)⟩
  exact h.ne_zero

/-- Linear maps that agree on the standard frame are equal. -/
theorem ext_baseFrame {ε : ℝ} (hε : ε ^ 2 = 1) {L M : ℂ × ℝ →L[ℝ] ℂ × ℝ}
    (h : ∀ k, L (baseFrame ε k) = M (baseFrame ε k)) : L = M := by
  have hv : ∀ v : ℂ × ℝ, v = ∑ k, (ε * ![v.1.re, v.1.im, v.2] k) • baseFrame ε k := fun v => by
    have hε' : ∀ r : ℝ, ε * r * ε = r := fun r => by linear_combination r * hε
    simp only [baseFrame, smul_smul, hε']
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [Fin.sum_univ_three, verticalTuple]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [hv v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, h]

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {G : Fin 3 → ℂ × ℝ → ℂ × ℝ}

/-- **An invariant smooth orthonormal frame gives an equivariant map.** -/
theorem exists_equivariant_mapsFrame (hG : ∀ k, ContDiffOn ℝ ∞ (G k) {x | 0 < x.2})
    (horth : ∀ p, IsHyperbolicOrthonormal p fun k => G k (coords p))
    (hinv : ∀ γ ∈ S.Γ, ∀ p k,
      fderiv ℝ (coordinateMap γ) (coords p) (G k (coords p)) = G k (coords (γ p))) :
    ∃ (ε : ℝ) (g : UpperHalfSpace → SL(2, ℂ)), ε ^ 2 = 1 ∧
      ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2} ∧
      (∀ γ ∈ S.Γ, ∀ p, moebius (g (γ p)) = γ * moebius (g p)) ∧
      ∀ p, MapsFrame (g p) basePoint (baseFrame ε) p fun k => G k (coords p) := by
  let B : Basis (Fin 3) ℝ (ℂ × ℝ) := finBasisOfFinrankEq ℝ (ℂ × ℝ) (by simp)
  let f : UpperHalfSpace → ℝ := fun p => B.det fun k => G k (coords p)
  have hf0 : ∀ p, f p ≠ 0 := fun p => det_ne_zero_of_isHyperbolicOrthonormal B (horth p)
  have hGc : ∀ k, Continuous fun p : UpperHalfSpace => G k (coords p) := fun k =>
    (hG k).continuousOn.comp_continuous continuous_coords fun p => p.t_pos
  have hf : Continuous f := by
    have h : f = fun p => (Matrix.of fun i j => B.repr (G j (coords p)) i).det := funext fun p =>
      B.det_apply _
    rw [h]
    exact Continuous.matrix_det (continuous_matrix fun i j =>
      (B.coord i).continuous_of_finiteDimensional.comp (hGc j))
  have hpos : ∀ p q, 0 < f p * f q := fun p q => by
    by_contra hn
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge (hf.const_mul (f p)) (c := 0)
      ⟨q, not_lt.1 hn⟩ ⟨p, mul_self_nonneg _⟩
    exact mul_ne_zero (hf0 p) (hf0 r) hr
  have hbase : ∀ ε : ℝ, ε ^ 2 = 1 → IsHyperbolicOrthonormal basePoint (baseFrame ε) :=
    fun ε hε i j => by
      have h : ε * ε = 1 := by rw [← sq, hε]
      fin_cases i <;> fin_cases j <;> simp [baseFrame, verticalTuple, basePoint_t, h]
  -- the sign of the frame
  obtain ⟨ε, hε, hdet⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 < B.det (baseFrame ε) * f basePoint := by
    have h1 : B.det (baseFrame (-1)) = -B.det (baseFrame 1) := by
      have h : baseFrame (-1) = fun k => (-1 : ℝ) • baseFrame 1 k := by
        funext k
        simp [baseFrame]
      rw [h]
      refine (B.det.toMultilinearMap.map_smul_univ (fun _ => (-1 : ℝ)) (baseFrame 1)).trans ?_
      simp
      ring
    have h2 := mul_ne_zero (det_ne_zero_of_isHyperbolicOrthonormal B (hbase 1 (by norm_num)))
      (hf0 basePoint)
    rcases lt_or_gt_of_ne h2 with h | h
    · exact ⟨-1, by norm_num, by rw [h1, neg_mul]; exact neg_pos.2 h⟩
    · exact ⟨1, by norm_num, h⟩
  have hdet' : ∀ p, 0 < B.det (baseFrame ε) * f p := fun p => by
    have h := mul_pos hdet (hpos basePoint p)
    have h2 : 0 < f basePoint ^ 2 := by
      rw [sq]
      exact hpos _ _
    refine pos_of_mul_pos_left (b := f basePoint ^ 2) ?_ h2.le
    linarith [show B.det (baseFrame ε) * f basePoint * (f basePoint * f p) =
      B.det (baseFrame ε) * f p * f basePoint ^ 2 by ring]
  obtain ⟨g, hg, hgm⟩ := exists_contDiffOn_mapsFrame hG hε fun p =>
    exists_moebius_mapsFrame rfl B (hbase ε hε) (horth p) (hdet' p)
  refine ⟨ε, g, hε, hg, fun γ hγ p => ?_, hgm⟩
  have hdetγ : f (γ p) = (fderiv ℝ (coordinateMap γ) (coords p)).det * f p := by
    have h : (fun k => G k (coords (γ p))) =
        (fderiv ℝ (coordinateMap γ) (coords p)).toLinearMap ∘ fun k => G k (coords p) :=
      funext fun k => (hinv γ hγ p k).symm
    show B.det (fun k => G k (coords (γ p))) = _
    rw [h, Basis.det_comp]
  obtain ⟨A, rfl⟩ := (mem_range_moebius_iff_det_fderiv_pos γ p).2 (by
    have h := hpos (γ p) p
    rw [hdetγ, mul_assoc] at h
    exact pos_of_mul_pos_left h (hpos p p).le)
  have h1 : moebius (A * g p) basePoint = moebius A p := by
    rw [map_mul, IsometryEquiv.mul_apply, (hgm p).1]
  have h2 := eq_or_eq_neg_of_fderiv_moebius_eq (A := g (moebius A p)) (B := A * g p)
    ((hgm _).1.trans h1.symm) (ext_baseFrame hε fun k => by
      rw [(hgm _).2 k, map_mul, fderiv_coordinateMap_mul, ContinuousLinearMap.comp_apply,
        (hgm p).1, (hgm p).2 k, hinv _ hγ])
  rcases h2 with h2 | h2
  · rw [h2, map_mul]
  · rw [h2, moebius_neg, map_mul]

end Checks.ChernSimonsMetric

end
