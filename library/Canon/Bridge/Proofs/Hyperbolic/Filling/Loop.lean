import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.CuspEnds
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Stabiliser
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TorusLift
import Canon.Other.Proofs.Lemmas.Manifold.Torus.SelfMap
import Canon.Other.Proofs.Manifold.Slope
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The class of a loop in a cusp of a truncation

A loop on a torus of a truncation is, up to homotopy on the torus, a curve with integer
coefficients, and these are recovered from its free homotopy class in the orbit space: two
non-trivial translations at cusps are conjugate only when they are the same translation at the
same cusp.

## Main results

* `Canon.IsUniformizingGroup.exists_mul_eq_mul_of_homotopy`
* `Canon.IsHoroballTruncationBy.eq_of_mul_translation_eq`
* `Canon.IsHoroballTruncationBy.homotopic_torusCurve_of_freeHomotopy`
-/

noncomputable section

open Set Topology Function
open scoped unitInterval MatrixGroups

namespace Canon

open UpperHalfSpace3

/-- A closed curve on the torus is homotopic to one with integer coefficients. -/
private theorem exists_homotopic_torusCurve (c : C(Circle, Torus)) :
    ∃ p q : ℤ, c.Homotopic (torusCurve p q) := by
  obtain ⟨a₁, a₂, a₃, a₄, H⟩ := exists_homotopic_torusMatrixMap (c.comp ContinuousMap.fst)
  refine ⟨a₃, a₁, ?_⟩
  have := H.comp (ContinuousMap.Homotopic.refl (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Torus)))
  convert this using 1
  · ext z : 1; rfl
  · ext z : 1; simp [torusMatrixMap, torusCharacter, torusCurve]

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- Two closed curves of an orbit space that are freely homotopic, and lift to curves equivariant
under two elements, have these elements conjugate. -/
theorem IsUniformizingGroup.exists_mul_eq_mul_of_homotopy {X : Type*} [TopologicalSpace X]
    (hΓ : IsUniformizingGroup Γ X) {ρ ρ' : C(ℝ, UpperHalfSpace3)} {γ γ' : Γ}
    (hρ : ∀ s, ρ (s + 1) = γ • ρ s) (hρ' : ∀ s, ρ' (s + 1) = γ' • ρ' s)
    {l l' : C(Circle, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)} (hl : l.Homotopic l')
    (h : ∀ s : ℝ, l (Circle.exp (2 * Real.pi * s)) =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (ρ s))
    (h' : ∀ s : ℝ, l' (Circle.exp (2 * Real.pi * s)) =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (ρ' s)) :
    ∃ δ : Γ, δ * γ = γ' * δ := by
  obtain ⟨F⟩ := hl
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  have cov : IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap
  let K : C(I × ℝ, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun x => F (x.1, Circle.exp (2 * Real.pi * x.2)), by fun_prop⟩
  have hK0 : ∀ s, K (0, s) = Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (ρ s) := fun s =>
    (F.apply_zero _).trans (h s)
  let L := cov.liftHomotopy K ρ hK0
  have hL : ∀ x, Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (L x) = K x := fun x =>
    congrFun (cov.liftHomotopy_lifts K ρ hK0) x
  have hL0 : ∀ s, L (0, s) = ρ s := fun s => cov.liftHomotopy_zero K ρ hK0 s
  have hsmul : ∀ (δ : Γ) p, Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (δ • p) =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) p := fun δ p =>
    Quotient.sound' (MulAction.orbitRel_apply.2 ⟨δ, rfl⟩)
  have hLγ : (fun x : I × ℝ => L (x.1, x.2 + 1)) = fun x => γ • L x := by
    refine cov.eq_of_comp_eq (L.continuous.comp (by fun_prop))
      ((continuous_const_smul γ).comp L.continuous) ?_ (0, 0) ?_
    · funext x
      simp only [comp_apply, hsmul, hL]
      show F (x.1, Circle.exp (2 * Real.pi * (x.2 + 1))) = F (x.1, Circle.exp (2 * Real.pi * x.2))
      rw [mul_add, mul_one, Circle.periodic_exp]
    · show L (0, 0 + 1) = γ • L (0, 0)
      rw [hL0, hL0, hρ]
  have h1 : ∀ s, Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (L (1, s)) =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (ρ' s) := fun s =>
    (hL _).trans ((F.apply_one _).trans (h' s))
  obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' (h1 0).symm)
  replace hδ : δ • L (1, 0) = ρ' 0 := hδ
  have heq : (fun s : ℝ => δ • L (1, s)) = ρ' :=
    cov.eq_of_comp_eq ((continuous_const_smul δ).comp (L.continuous.comp (by fun_prop)))
      ρ'.continuous (funext fun s => by simp only [comp_apply, hsmul, h1]) 0 hδ
  refine ⟨δ, inv_mul_eq_one.1 (hΓ.eq_one_of_smul_eq _ (L (1, 0)) ?_)⟩
  rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, hδ, ← hρ', ← congrFun heq (0 + 1)]
  exact congrArg (δ • ·) (congrFun hLγ (1, 0))

variable {ι M : Type*} [TopologicalSpace M] {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  (H : IsHoroballTruncationBy Γ g h a b j e)

namespace IsHoroballTruncationBy

/-- The displacement of a translation at a cusp falls with the height there. -/
theorem sinh_half_dist_translation (i : ι) (m n : ℤ) (p : UpperHalfSpace3) :
    Real.sinh (dist (H.translation i m n • p) p / 2) =
      ‖(m : ℂ) * a i + (n : ℂ) * b i‖ / (2 * ((g i)⁻¹ • p).height) := by
  obtain ⟨q, rfl⟩ : ∃ q, g i • q = p := ⟨(g i)⁻¹ • p, smul_inv_smul _ _⟩
  rw [H.translation_smul, inv_smul_smul, dist_smul, sinh_half_dist, translationMatrix_smul_height,
    Real.sqrt_mul_self q.height_pos.le]
  congr 1
  rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg _), sq_dist_toEuclidean, Complex.sq_norm,
    Complex.normSq_apply]
  simp [translationMatrix_smul_base, translationMatrix_smul_height]
  ring

include H in
/-- A translation at a cusp is non-trivial exactly when its vector is non-zero, and determines
its coefficients. -/
theorem translation_inj {i : ι} {m n m' n' : ℤ}
    (heq : H.translation i m n = H.translation i m' n') : m = m' ∧ n = n' := by
  have h1 := H.translation_spherePoint i m n 0
  rw [heq, H.translation_spherePoint, zero_add, zero_add] at h1
  have h2 := congrArg UpperHalfSpace3.base (MulAction.injective (g i) h1)
  have := (H.existsUnique_coordinates i _).unique
    (y₁ := ((m' : ℝ), (n' : ℝ))) (y₂ := ((m : ℝ), (n : ℝ))) rfl h2
  obtain ⟨hm, hn⟩ := Prod.ext_iff.1 this
  exact ⟨Int.cast_inj.1 hm.symm, Int.cast_inj.1 hn.symm⟩

include H in
/-- A translation by a non-zero pair has non-zero vector. -/
theorem vector_ne_zero {i : ι} {m n : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0) :
    (m : ℂ) * a i + (n : ℂ) * b i ≠ 0 := fun h0 => by
  obtain ⟨hm, hn⟩ := LinearIndependent.pair_iff.1 (H.linearIndependent i) m n
    (by simpa [Complex.real_smul] using h0)
  simp only [Int.cast_eq_zero] at hm hn
  exact hmn.elim (· hm) (· hn)

include H in
/-- Non-trivial translations at cusps are conjugate only if they are equal, at one cusp. -/
theorem eq_of_mul_translation_eq {i k : ι} {m n m' n' : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0) {δ : Γ}
    (hδ : δ * H.translation i m n = H.translation k m' n' * δ) :
    i = k ∧ m = m' ∧ n = n' := by
  set u : ℂ := (m : ℂ) * a i + (n : ℂ) * b i
  set w : ℂ := (m' : ℂ) * a k + (n' : ℂ) * b k
  have hu : 0 < ‖u‖ := norm_pos_iff.2 (H.vector_ne_zero hmn)
  -- translations move points less the higher they are
  have key : ∀ p : UpperHalfSpace3, ‖w‖ * ((g i)⁻¹ • p).height =
      ‖u‖ * ((g k)⁻¹ • δ • p).height := fun p => by
    have h1 : dist (H.translation k m' n' • δ • p) (δ • p) = dist (H.translation i m n • p) p := by
      rw [← mul_smul, ← hδ, mul_smul]
      exact δ.1.isometry.dist_eq _ _
    have h2 := congrArg (fun t => Real.sinh (t / 2)) h1
    simp only [sinh_half_dist_translation] at h2
    have := ((g i)⁻¹ • p).height_pos
    have := ((g k)⁻¹ • δ • p).height_pos
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    linarith
  have hw : 0 < ‖w‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    have := key (default : UpperHalfSpace3)
    rw [← h0, zero_mul] at this
    exact (mul_pos hu ((g k)⁻¹ • δ • (default : UpperHalfSpace3)).height_pos).ne this
  -- a point high at both cusps
  set p := g i • (⟨0, max (h i) (h k * ‖u‖ / ‖w‖) + 1, by
    have := H.height_pos i
    linarith [le_max_left (h i) (h k * ‖u‖ / ‖w‖)]⟩ : UpperHalfSpace3) with hp
  have hpi : (1 : Γ) • p ∈ horoball g h i := by
    rw [one_smul, mem_horoball, hp, inv_smul_smul]
    linarith [le_max_left (h i) (h k * ‖u‖ / ‖w‖)]
  have hpk : δ • p ∈ horoball g h k := by
    rw [mem_horoball]
    refine lt_of_mul_lt_mul_left (?_ : ‖u‖ * h k < _) hu.le
    rw [← key p, hp, inv_smul_smul]
    show ‖u‖ * h k < ‖w‖ * (max (h i) (h k * ‖u‖ / ‖w‖) + 1)
    have := mul_le_mul_of_nonneg_left (le_max_right (h i) (h k * ‖u‖ / ‖w‖)) hw.le
    rw [mul_div_cancel₀ _ hw.ne'] at this
    nlinarith
  obtain ⟨rfl, himg⟩ := H.eq_of_mem hpi hpk
  rw [inv_one, mul_one] at himg
  obtain ⟨x, y, rfl⟩ := H.exists_eq_translation himg
  refine ⟨rfl, H.translation_inj (i := i) ?_⟩
  have hcomm : H.translation i x y * H.translation i m n =
      H.translation i m n * H.translation i x y := by
    refine H.isUniformizingGroup.eq_of_smul_eq (p := g i • (default : UpperHalfSpace3)) ?_
    simp only [mul_smul, H.translation_smul, inv_smul_smul]
    exact congrArg (g i • ·) (UpperHalfSpace3.ext
      (by simp only [translationMatrix_smul_base]; ring) (by simp))
  exact mul_right_cancel (hcomm.symm.trans hδ)

include H in
/-- A curve on a torus of the truncation that is freely homotopic in the quotient to the loop of
the translation with coprime coefficients at a cusp is on the torus of that cusp, and homotopic
there to the curve of these coefficients. -/
theorem homotopic_torusCurve_of_freeHomotopy {i k : ι} {p q : ℤ} (hpq : IsCoprime p q)
    (c : C(Circle, Torus)) {l : C(Circle, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)}
    {ρ : C(ℝ, UpperHalfSpace3)} (hρ : ∀ s, ρ (s + 1) = H.translation k q p • ρ s)
    (hl : ∀ s : ℝ, l (Circle.exp (2 * Real.pi * s)) =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (ρ s))
    {l' : C(Circle, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)}
    (hl' : ∀ z, l' z = j (e i (c z))) (hhom : l'.Homotopic l) :
    i = k ∧ c.Homotopic (torusCurve p q) := by
  obtain ⟨p', q', hc⟩ := exists_homotopic_torusCurve c
  let T : C(Torus, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun z => j (e i z), H.isEmbedding.continuous.comp
      ((H.isEmbedding_torus.comp IsEmbedding.sigmaMk).continuous)⟩
  have hTc : (T.comp (torusCurve p' q')).Homotopic l :=
    (((ContinuousMap.Homotopic.refl T).comp hc).symm).trans
      ((show T.comp c = l' from ContinuousMap.ext fun z => (hl' z).symm) ▸ hhom)
  let ρ' : C(ℝ, UpperHalfSpace3) := ⟨fun s => H.spherePoint i (s * q', s * p'),
    (H.continuous_spherePoint i).comp (by fun_prop)⟩
  have hρ' : ∀ s, ρ' (s + 1) = H.translation i q' p' • ρ' s := fun s => by
    show H.spherePoint i ((s + 1) * q', (s + 1) * p') = _ • H.spherePoint i (s * q', s * p')
    rw [H.translation_spherePoint]
    congr 1
    ext <;> simp <;> ring
  obtain ⟨δ, hδ⟩ := H.isUniformizingGroup.exists_mul_eq_mul_of_homotopy hρ hρ' hTc.symm hl
    fun s => by
      show j (e i (_ ^ q', _ ^ p')) = _
      rw [← Circle.exp_zsmul, ← Circle.exp_zsmul]
      refine (congrArg (j ∘ e i) (Prod.ext ?_ ?_)).trans (H.apply_spherePoint i (s * q', s * p'))
      all_goals simp only [zsmul_eq_mul]; congr 1; ring
  have hne : q ≠ 0 ∨ p ≠ 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨rfl, rfl⟩ := h0
    exact not_isCoprime_zero_zero hpq
  obtain ⟨rfl, rfl, rfl⟩ := H.eq_of_mul_translation_eq hne hδ
  exact ⟨rfl, hc⟩

end IsHoroballTruncationBy

end Canon

end
