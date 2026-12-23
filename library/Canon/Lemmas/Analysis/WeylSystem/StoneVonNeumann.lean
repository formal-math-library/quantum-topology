import Canon.Lemmas.Analysis.StoneVonNeumann.Uniqueness
import Canon.Lemmas.Analysis.WeylSystem.Continuity
import Canon.Lemmas.Analysis.WeylSystem.Schrodinger
import Canon.Lemmas.LinearAlgebra.SymplecticBasis
import Mathlib.LinearAlgebra.Projection

/-!
# Existence and uniqueness of irreducible Weyl systems

On a finite-dimensional space with an alternating form, possibly degenerate, an irreducible Weyl
system is determined up to unitary equivalence by the scalars with which the radical of the form
acts, and every linear functional gives such a system. A linear automorphism that preserves the
form and these scalars is implemented by a unitary, unique up to a phase.

## Main results

* `WeylSystem.exists_stdForm`: symplectic coordinates modulo the radical.
* `WeylSystem.exists_central_smul`: the radical acts by scalars.
* `WeylSystem.exists_intertwiner`: the Stone–von Neumann theorem.
* `WeylSystem.exists_eq_smul_of_intertwiners`: uniqueness up to a phase.
* `WeylSystem.exists_implementer`: linear symmetries are implemented.
* `WeylSystem.exists_irreducible`: existence.
-/

open Module MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace WeylSystem

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {ω : LinearMap.BilinForm ℝ E}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {W : E → H →L[ℂ] H} {W' : E → H' →L[ℂ] H'}

/-- A nondegenerate alternating form is the standard one in suitable coordinates. -/
theorem exists_stdForm_of_nondegenerate (halt : ∀ v, ω v v = 0)
    (hnd : ∀ v, (∀ w, ω v w = 0) → v = 0) :
    ∃ (m : ℕ) (L : E ≃ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ)),
      ∀ u v, ω u v = stdForm (Fin m) (L u) (L v) := by
  obtain ⟨hev, b, hb⟩ := LinearMap.exists_symplectic_family ω halt hnd
  obtain ⟨m, hm⟩ := hev
  let g : Fin m ⊕ Fin m → Fin (finrank ℝ E) :=
    Sum.elim (fun k => ⟨2 * k, by omega⟩) fun k => ⟨2 * k + 1, by omega⟩
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2
      ⟨?_, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
    rintro (k | k) (l | l) h <;> simp only [g, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] at h <;>
      first | (congr 1; exact Fin.ext (by omega)) | omega
  let b' := b.reindex (Equiv.ofBijective g hg).symm
  have hb' : ∀ i j, ω (b' i) (b' j) = Matrix.pairsMatrix ℝ _ (g i) (g j) := fun i j => by
    simp only [b', Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply, hb]
  have hll : ∀ k l : Fin m, ω (b' (.inl k)) (b' (.inl l)) = 0 := fun k l => by
    simp only [hb', g, Sum.elim_inl, Matrix.pairsMatrix_apply]
    split_ifs <;> first | rfl | omega
  have hlr : ∀ k l : Fin m, ω (b' (.inl k)) (b' (.inr l)) = if k = l then 1 else 0 := fun k l => by
    simp only [hb', g, Sum.elim_inl, Sum.elim_inr, Matrix.pairsMatrix_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  have hrl : ∀ k l : Fin m, ω (b' (.inr k)) (b' (.inl l)) = if k = l then -1 else 0 := fun k l => by
    simp only [hb', g, Sum.elim_inl, Sum.elim_inr, Matrix.pairsMatrix_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  have hrr : ∀ k l : Fin m, ω (b' (.inr k)) (b' (.inr l)) = 0 := fun k l => by
    simp only [hb', g, Sum.elim_inr, Matrix.pairsMatrix_apply]
    split_ifs <;> first | rfl | omega
  refine ⟨m, b'.equivFun.trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ), fun u v => ?_⟩
  have key : ∀ cu cv : Fin m ⊕ Fin m → ℝ, ω (∑ i, cu i • b' i) (∑ i, cv i • b' i) =
      ∑ k, cu (.inl k) * cv (.inr k) - ∑ k, cu (.inr k) * cv (.inl k) := fun cu cv => by
    simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    simp only [Fintype.sum_sum_type, hll, hlr, hrl, hrr, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_const_zero, zero_add, add_zero, mul_one, mul_neg]
    rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => by ring)
      (Finset.sum_congr rfl fun k _ => by ring)
  conv_lhs => rw [← b'.sum_equivFun u, ← b'.sum_equivFun v]
  rw [key]
  simp [stdForm, dotProduct, LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow,
    mul_comm]

/-- Symplectic coordinates modulo the radical, with a section. -/
theorem exists_stdForm (halt : ∀ v, ω v v = 0) :
    ∃ (m : ℕ) (L : E →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ))
      (j : (Fin m → ℝ) × (Fin m → ℝ) →ₗ[ℝ] E),
      (∀ c, L (j c) = c) ∧ (∀ u v, ω u v = stdForm (Fin m) (L u) (L v)) ∧
      ∀ v w, ω (v - j (L v)) w = 0 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker ω)
  have hanti : ∀ x y, ω x y = -ω y x := fun x y => by
    have h := halt (x + y)
    simp only [_root_.map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  set P := C.projectionOnto (LinearMap.ker ω) hC.symm
  have hP : ∀ v, v - (P v : E) ∈ LinearMap.ker ω := fun v => by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hC.symm, _root_.map_sub,
      Submodule.projectionOnto_apply_left, sub_self]
  have hred : ∀ u v, ω u v = ω (P u : E) (P v : E) := fun u v => by
    have h1 := LinearMap.mem_ker.1 (hP u)
    have h2 := LinearMap.mem_ker.1 (hP v)
    have e1 : ω u v = ω (P u : E) v := by
      have := LinearMap.congr_fun h1 v
      rw [_root_.map_sub, LinearMap.sub_apply] at this
      exact sub_eq_zero.1 this
    have e2 : ω (P u : E) v = ω (P u : E) (P v : E) := by
      have := LinearMap.congr_fun h2 (P u : E)
      rw [LinearMap.zero_apply, hanti, neg_eq_zero, _root_.map_sub, sub_eq_zero] at this
      exact this
    rw [e1, e2]
  have hnd : ∀ c : C, (∀ d, (ω.restrict C) c d = 0) → c = 0 := fun c hc => by
    refine Subtype.ext (Submodule.disjoint_def.1 hC.disjoint c ?_ c.2)
    refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
    rw [hred, Submodule.projectionOnto_apply_left]
    exact hc (P w)
  obtain ⟨m, L₀, hL₀⟩ := exists_stdForm_of_nondegenerate (ω := ω.restrict C)
    (fun v => halt v) hnd
  refine ⟨m, L₀.toLinearMap.comp P, C.subtype.comp L₀.symm.toLinearMap, fun c => ?_,
    fun u v => (hred u v).trans (hL₀ _ _), fun v w => ?_⟩
  · simp [P, Submodule.projectionOnto_apply_left]
  · have := LinearMap.congr_fun (LinearMap.mem_ker.1 (hP v)) w
    simpa using this

omit [FiniteDimensional ℝ E] in
/-- A vector of the radical acts by a scalar in an irreducible system. -/
theorem exists_central_smul [CompleteSpace H] (hW : WeylSystem ω W) (hirr : Irreducible W)
    {r : E} (hr : ∀ w, ω r w = 0) : ∃ c : ℂ, W r = c • 1 :=
  exists_eq_smul_one_of_commute hW hirr fun v => hW.commute_of_form_eq_zero (hr v)

/-- The orthogonal complex structure `(a, s) ↦ (-s, a)`. -/
def rotation (m : ℕ) : EuclideanSpace ℝ (Fin m ⊕ Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
  LinearMap.isometryOfInner
    { toFun := fun x => WithLp.toLp 2 (Sum.elim (fun k => -x (.inr k)) fun k => x (.inl k))
      map_add' := fun x y => by ext (k | k) <;> simp [add_comm]
      map_smul' := fun c x => by ext (k | k) <;> simp }
    fun x y => by simp [PiLp.inner_apply, Fintype.sum_sum_type, add_comm]

/-- The symplectic coordinates on a Euclidean space. -/
def pairCoords (m : ℕ) : EuclideanSpace ℝ (Fin m ⊕ Fin m) ≃ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Fin m → ℝ)).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)

/-- The standard form is `⟪J u, v⟫` for the rotation `J`. -/
theorem stdForm_pairCoords (m : ℕ) (u v : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    stdForm (Fin m) (pairCoords m u) (pairCoords m v) = ⟪rotation m u, v⟫_ℝ := by
  simp [stdForm, pairCoords, rotation, PiLp.inner_apply, Fintype.sum_sum_type, dotProduct,
    mul_comm, sub_eq_neg_add, LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow]

variable [CompleteSpace H] [CompleteSpace H']

omit [FiniteDimensional ℝ E] [CompleteSpace H] [CompleteSpace H'] in
/-- Along symplectic coordinates an irreducible system becomes a nondegenerate one. -/
theorem reduce (hW : WeylSystem ω W) (hirr : Irreducible W)
    (hscal : ∀ r, (∀ w, ω r w = 0) → ∃ c : ℂ, W r = c • 1) {m : ℕ}
    {L : E →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ)} {j : (Fin m → ℝ) × (Fin m → ℝ) →ₗ[ℝ] E}
    (hLj : ∀ c, L (j c) = c) (hform : ∀ u v, ω u v = stdForm (Fin m) (L u) (L v))
    (hker : ∀ v w, ω (v - j (L v)) w = 0) :
    IsWeylSystem (rotation m) (fun c => W (j (pairCoords m c))) ∧
      IsIrreducible (fun c => W (j (pairCoords m c))) := by
  have hφ : ∀ u v, ω (j (pairCoords m u)) (j (pairCoords m v)) = ⟪rotation m u, v⟫_ℝ := fun u v => by
    rw [hform, hLj, hLj, stdForm_pairCoords]
  let φ := j.comp (pairCoords m).toLinearMap
  refine ⟨⟨fun u v x => ?_, fun u x => hW.norm_map _ x, fun x => ?_⟩, fun x hx => ?_⟩
  · have h := DFunLike.congr_fun (hW.map_mul (j (pairCoords m u)) (j (pairCoords m v))) x
    simp only [mul_apply_eq_comp, smul_apply, hφ, ← _root_.map_add] at h
    rw [h, phase]
    congr 2
    push_cast
    ring
  · have h := (continuous_apply_sum hW Finset.univ
      (fun i => φ (EuclideanSpace.basisFun (Fin m ⊕ Fin m) ℝ i)) x).comp
      (PiLp.continuous_ofLp 2 fun _ : Fin m ⊕ Fin m => ℝ)
    refine h.congr fun c => ?_
    show W (∑ i, c i • φ (EuclideanSpace.basisFun (Fin m ⊕ Fin m) ℝ i)) x = W (φ c) x
    congr 2
    simp_rw [← map_smul, ← _root_.map_sum]
    congr 1
    simpa using (EuclideanSpace.basisFun (Fin m ⊕ Fin m) ℝ).sum_repr c
  · refine ((hirr.dense_span hW hx)).mono (Submodule.span_le.2 ?_)
    rintro _ ⟨v, rfl⟩
    obtain ⟨z, hz⟩ := hscal (v - j (L v)) (hker v)
    have h := DFunLike.congr_fun (hW.map_mul (v - j (L v)) (j (L v))) x
    simp only [mul_apply_eq_comp, smul_apply, hker, sub_add_cancel, hz, neg_zero, zero_div,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, one_apply_eq_self] at h
    show W v x ∈ Submodule.span ℂ (Set.range fun c => W (j (pairCoords m c)) x)
    rw [← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(pairCoords m).symm (L v), by simp⟩)

/-- **Stone–von Neumann.** Two irreducible Weyl systems with the same form and the same
scalars on its radical are unitarily equivalent. -/
theorem exists_intertwiner [Nontrivial H] [Nontrivial H'] (hW : WeylSystem ω W)
    (hW' : WeylSystem ω W') (hirr : Irreducible W) (hirr' : Irreducible W')
    (hχ : ∀ r, (∀ w, ω r w = 0) → ∃ c : ℂ, W r = c • 1 ∧ W' r = c • 1) :
    ∃ T : H ≃ₗᵢ[ℂ] H', ∀ u x, T (W u x) = W' u (T x) := by
  obtain ⟨m, L, j, hLj, hform, hker⟩ := exists_stdForm hW.alt
  obtain ⟨h1, h2⟩ := reduce hW hirr (fun r hr => (hχ r hr).imp fun c h => h.1) hLj hform hker
  obtain ⟨h1', h2'⟩ := reduce hW' hirr' (fun r hr => (hχ r hr).imp fun c h => h.2) hLj hform hker
  have hJ : ∀ v, rotation m (rotation m v) = -v := fun v => by
    ext (k | k) <;> simp [rotation]
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv h1 h1' hJ h2 h2'
  refine ⟨T, fun u x => ?_⟩
  obtain ⟨z, hz, hz'⟩ := hχ (u - j (L u)) (hker u)
  have e1 := DFunLike.congr_fun (hW.map_mul (u - j (L u)) (j (L u))) x
  have e2 := DFunLike.congr_fun (hW'.map_mul (u - j (L u)) (j (L u))) (T x)
  simp only [mul_apply_eq_comp, smul_apply, hker, sub_add_cancel, hz, hz', neg_zero, zero_div,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, one_apply_eq_self] at e1 e2
  have := hT ((pairCoords m).symm (L u)) x
  rw [LinearEquiv.apply_symm_apply] at this
  rw [← e1, ← e2, map_smul, this]

omit [FiniteDimensional ℝ E] [CompleteSpace H'] in
/-- Two intertwiners out of an irreducible system differ by a phase. -/
theorem exists_eq_smul_of_intertwiners [Nontrivial H] (hW : WeylSystem ω W)
    (hirr : Irreducible W) (T₁ T₂ : H ≃ₗᵢ[ℂ] H') (h₁ : ∀ u x, T₁ (W u x) = W' u (T₁ x))
    (h₂ : ∀ u x, T₂ (W u x) = W' u (T₂ x)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, T₂ x = z • T₁ x := by
  set S := T₁.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    T₂.toContinuousLinearEquiv.toContinuousLinearMap
  have hS : ∀ v, Commute S (W v) := fun v => ContinuousLinearMap.ext fun x => by
    show T₁.symm (T₂ (W v x)) = W v (T₁.symm (T₂ x))
    refine T₁.injective ?_
    rw [h₁, T₁.apply_symm_apply, T₁.apply_symm_apply, h₂]
  obtain ⟨z, hz⟩ := exists_eq_smul_one_of_commute hW hirr hS
  have hz' : ∀ x, T₂ x = z • T₁ x := fun x => by
    have h : T₁.symm (T₂ x) = z • x := DFunLike.congr_fun hz x
    rw [← map_smul, ← h, T₁.apply_symm_apply]
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨z, ?_, hz'⟩
  have h := congrArg norm (hz' x)
  rw [norm_smul, T₁.norm_map, T₂.norm_map] at h
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 hx)).1 h.symm

omit [FiniteDimensional ℝ E] [CompleteSpace H] in
/-- A system precomposed with a symmetry of the form is a system. -/
theorem comp_linearMap (hW : WeylSystem ω W) (L : E →ₗ[ℝ] E)
    (hL : ∀ u v, ω (L u) (L v) = ω u v) : WeylSystem ω fun v => W (L v) where
  alt := hW.alt
  map_zero := by rw [_root_.map_zero, hW.map_zero]
  map_mul u v := by rw [hW.map_mul, hL, _root_.map_add]
  norm_map u x := hW.norm_map _ x
  continuous u x := by simpa only [map_smul] using hW.continuous (L u) x

/-- A linear automorphism preserving the form and the central scalars is implemented by a
unitary. -/
theorem exists_implementer [Nontrivial H] (hW : WeylSystem ω W) (hirr : Irreducible W)
    (L : E ≃ₗ[ℝ] E) (hL : ∀ u v, ω (L u) (L v) = ω u v)
    (hχ : ∀ r, (∀ w, ω r w = 0) → W (L r) = W r) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ v x, U (W v x) = W (L v) (U x) := by
  refine exists_intertwiner hW (comp_linearMap hW L.toLinearMap hL) hirr
    (fun K hK hinv => hirr K hK fun v x hx => ?_) fun r hr => ?_
  · simpa using hinv (L.symm v) x hx
  · obtain ⟨c, hc⟩ := exists_central_smul hW hirr hr
    exact ⟨c, hc, (hχ r hr).trans hc⟩

/-- An irreducible Weyl system exists for every alternating form, with any exponential of a
linear functional on the radical; it acts on square-integrable functions of half the rank of the
form. -/
theorem exists_irreducible (halt : ∀ v, ω v v = 0) (θ : E →ₗ[ℝ] ℝ) :
    ∃ (m : ℕ) (V : E → Lp ℂ 2 (volume : Measure (Fin m → ℝ)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Fin m → ℝ))),
      2 * m + finrank ℝ (LinearMap.ker ω) = finrank ℝ E ∧ WeylSystem ω V ∧ Irreducible V ∧
        ∀ r, (∀ w, ω r w = 0) → V r = Complex.exp ((θ r : ℝ) * Complex.I) • 1 := by
  obtain ⟨m, L, j, hLj, hform, hker⟩ := exists_stdForm halt
  have hL0 : ∀ r, (∀ w, ω r w = 0) → L r = 0 := fun r hr => by
    have h : ∀ c, stdForm (Fin m) (L r) c = 0 := fun c => by rw [← hLj c, ← hform, hr]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simpa [stdForm] using h (0, Pi.single k 1)
    · simpa [stdForm] using h (Pi.single k 1, 0)
  have hdim : 2 * m + finrank ℝ (LinearMap.ker ω) = finrank ℝ E := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun c => ⟨j c, hLj c⟩, finrank_top,
      show LinearMap.ker L = LinearMap.ker ω from le_antisymm
        (fun v hv => LinearMap.mem_ker.2 (LinearMap.ext fun w => by
          simpa [LinearMap.mem_ker.1 hv] using hker v w))
        fun v hv => hL0 v fun w => by simp [LinearMap.mem_ker.1 hv]] at h
    simpa [two_mul, Module.finrank_prod] using h
  set θ' := θ.comp (LinearMap.id - j.comp L) with hθ'
  have hS := weylSystem_schrodinger (ι := Fin m)
  refine ⟨m, fun v => Complex.exp ((θ' v : ℝ) * Complex.I) • schrodinger (L v),
    hdim, ⟨halt, ?_, fun u v => ?_, fun u f => ?_, fun u f => ?_⟩, fun K hK hinv => ?_,
    fun r hr => ?_⟩
  · simp [hS.map_zero]
  · rw [smul_mul_smul_comm, hS.map_mul, ← hform, smul_smul, smul_smul, _root_.map_add L,
      _root_.map_add θ', ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    ring_nf
  · rw [smul_apply, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hS.norm_map]
  · simp only [smul_apply, map_smul, smul_eq_mul]
    exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp ((t * θ' u : ℝ) * Complex.I)).smul (hS.continuous (L u) f)
  · refine irreducible_schrodinger K hK fun c x hx => ?_
    have h := hinv (j c) x hx
    simp only [smul_apply, hLj] at h
    exact (Submodule.smul_mem_iff _ (Complex.exp_ne_zero _)).1 h
  · simp [hL0 r hr, hS.map_zero, hθ']

end WeylSystem
