/-
The spin-c structure of a field of unit vectors on a three-manifold with a frame.
-/
import Canon.Lemmas.Checks.SeibergWitten.PauliSpinor
import Canon.Lemmas.Checks.SeibergWitten.SpincFrame
import Canon.Lemmas.Manifold.FrameCoeff

/-!
# The spin-c structure of a vector field

A field of unit vectors of a framed three-manifold is a map `n` to the two-sphere.  The spinors of
`ℝ³` on which `n x` acts as `-i` form complex lines, which need not be trivial, and `ℂ²` times
their dual is the spinor bundle of a spin-c structure with a section on which `n` acts as `-i`.

The bundle is glued from the two open sets on which `n` avoids a pole.  Its transition function is
the factor between the two unit spinors of `n x`.

## Main definitions and results

* `Checks.SeibergWitten.FieldBundle.core hn h1`: the gluing of the bundle.
* `Checks.SeibergWitten.FieldBundle.spincStructure`: the spin-c structure of `n`.
* `Checks.SeibergWitten.FieldBundle.clifford_unitSection`: `n` acts on a section as `-i`.
-/

open Bundle Set Module Manifold
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten.FieldBundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : M → Fin 3 → ℝ}

/-- The unit spinors of a smooth map to the sphere are smooth. -/
theorem contMDiffOn_eigenSpinor (hn : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => n x k)
    (h1 : ∀ x, n x ⬝ᵥ n x = 1) (i : Bool) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ (fun x => eigenSpinor i (n x))
      {x | n x 2 ≠ poleHeight i} := by
  have hc : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (n x k : ℂ) := fun k =>
    Complex.ofRealCLM.contMDiff.comp (hn k)
  have hp : ∀ {a b : M → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ a → ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ b →
      ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ fun x => !₂[a x, b x] := fun ha hb => by
    refine ((((ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))).restrictScalars ℝ).contMDiff.comp
        ha).add (((ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2))).restrictScalars ℝ).contMDiff.comp
        hb)).congr fun x => ?_
    ext k
    fin_cases k <;> simp
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (n x 1 : ℂ) * Complex.I :=
    ((ContinuousLinearMap.toSpanSingleton ℂ Complex.I).restrictScalars ℝ).contMDiff.comp (hc 1)
  have hsqrt : ∀ {r : M → ℝ} {S : Set M}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ r → (∀ x ∈ S, 0 < r x) →
      ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => (√(r x))⁻¹) S := fun {r S} hr h0 x hx =>
    (ContDiffAt.comp_contMDiffAt (g := fun a => (√a)⁻¹) (f := r)
      ((Real.contDiffAt_sqrt (h0 x hx).ne').inv (Real.sqrt_ne_zero'.2 (h0 x hx)))
      (hr x)).contMDiffWithinAt
  cases i
  · refine (hsqrt (contMDiff_const.mul (contMDiff_const.sub (hn 2))) fun x hx => ?_).smul
      (hp ((hc 0).sub hI) (contMDiff_const.sub (hc 2))).contMDiffOn
    have := lt_of_le_of_ne (height_mem_Icc (h1 x)).2 hx
    show 0 < 2 * (1 - n x 2)
    linarith
  · refine (hsqrt (contMDiff_const.mul (contMDiff_const.add (hn 2))) fun x hx => ?_).smul
      (hp (contMDiff_const.add (hc 2)) ((hc 0).add hI)).contMDiffOn
    have := lt_of_le_of_ne (height_mem_Icc (h1 x)).1 (Ne.symm hx)
    show 0 < 2 * (1 + n x 2)
    linarith

/-- The bundle with fibre `ℂ²` over the two open sets on which the field avoids a pole, glued by
the factor between the two unit spinors. -/
def core (hn : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => n x k) (h1 : ∀ x, n x ⬝ᵥ n x = 1) :
    VectorBundleCore ℝ M (EuclideanSpace ℂ (Fin 2)) Bool where
  baseSet i := {x | n x 2 ≠ poleHeight i}
  isOpen_baseSet i := isOpen_ne_fun (hn 2).continuous continuous_const
  indexAt x := decide (n x 2 ≠ -1)
  mem_baseSet_at x := by
    by_cases h : n x 2 = -1
    · norm_num [h, poleHeight]
    · simp [h, poleHeight]
  coordChange i j x :=
    ContinuousLinearMap.lsmul ℝ ℂ ⟪eigenSpinor i (n x), eigenSpinor j (n x)⟫_ℂ
  coordChange_self i x hx v := by
    simp [norm_eigenSpinor (h1 x) hx]
  continuousOn_coordChange i j := by
    refine (ContinuousLinearMap.lsmul ℝ ℂ
      (E := EuclideanSpace ℂ (Fin 2))).continuous.comp_continuousOn ?_
    exact ((contMDiffOn_eigenSpinor hn h1 i).continuousOn.mono inter_subset_left).inner
      ((contMDiffOn_eigenSpinor hn h1 j).continuousOn.mono inter_subset_right)
  coordChange_comp i j k x hx v := by
    rw [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.lsmul_apply,
      ContinuousLinearMap.lsmul_apply, smul_smul]
    congr 1
    have h := inner_smul_eq_of_sum_pauli (norm_eigenSpinor (h1 x) hx.1.2)
      (sum_pauli_eigenSpinor (i := j) (h1 x)) (sum_pauli_eigenSpinor (i := k) (h1 x))
    conv_rhs => rw [← h, inner_smul_right]

variable (hn : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => n x k) (h1 : ∀ x, n x ⬝ᵥ n x = 1)

include hn h1 in
/-- The transition functions are smooth. -/
theorem contMDiffOn_inner_eigenSpinor (i j : Bool) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => ⟪eigenSpinor i (n x), eigenSpinor j (n x)⟫_ℂ)
      ({x | n x 2 ≠ poleHeight i} ∩ {x | n x 2 ≠ poleHeight j}) :=
  (contDiff_inner (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2))).contMDiff.comp_contMDiffOn
    (((contMDiffOn_eigenSpinor hn h1 i).mono inter_subset_left).prodMk_space
      ((contMDiffOn_eigenSpinor hn h1 j).mono inter_subset_right))

/-- The bundle is smooth. -/
theorem isContMDiff_core : (core hn h1).IsContMDiff (𝓡 3) ∞ where
  contMDiffOn_coordChange i j :=
    (ContinuousLinearMap.lsmul ℝ ℂ (E := EuclideanSpace ℂ (Fin 2))).contMDiff.comp_contMDiffOn
      (contMDiffOn_inner_eigenSpinor hn h1 i j)

/-- The norm of `ℂ²` on the fibres. -/
local instance (x : M) : NormedAddCommGroup ((core hn h1).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 2)))

/-- The Hermitian product of `ℂ²` on the fibres. -/
local instance (x : M) : InnerProductSpace ℂ ((core hn h1).Fiber x) :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 2)))

/-- The trivialisations are complex linear. -/
theorem isLinear_localTriv (i : Bool) : ((core hn h1).localTriv i).IsLinear ℂ where
  linear x _ :=
    { map_add := fun v w => smul_add
        ⟪eigenSpinor (decide (n x 2 ≠ -1)) (n x), eigenSpinor i (n x)⟫_ℂ v w
      map_smul := fun z v => smul_comm
        ⟪eigenSpinor (decide (n x 2 ≠ -1)) (n x), eigenSpinor i (n x)⟫_ℂ z v }

/-- The bundle is a complex vector bundle. -/
theorem vectorBundle_core : VectorBundle ℂ (EuclideanSpace ℂ (Fin 2)) (core hn h1).Fiber where
  trivialization_linear' := by
    rintro _ ⟨i, rfl⟩
    exact isLinear_localTriv hn h1 i
  continuousOn_coordChange' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    have := isLinear_localTriv hn h1 i
    have := isLinear_localTriv hn h1 j
    refine ((ContinuousLinearMap.lsmul ℂ ℂ
      (E := EuclideanSpace ℂ (Fin 2))).continuous.comp_continuousOn
        (contMDiffOn_inner_eigenSpinor hn h1 i j).continuousOn).congr fun b hb => ?_
    ext1 v
    exact (Trivialization.coordChangeL_apply (R := ℂ) ((core hn h1).localTriv i)
      ((core hn h1).localTriv j) hb v).trans ((Trivialization.coordChangeL_apply (R := ℝ)
        ((core hn h1).localTriv i) ((core hn h1).localTriv j) hb v).symm.trans
          ((core hn h1).localTriv_coordChange_eq i j hb v))

/-- The coordinates of a vector at `x` in the trivialisation `i`. -/
theorem localTriv_apply_snd (i : Bool) (x : M) (v : (core hn h1).Fiber x) :
    ((core hn h1).localTriv i ⟨x, v⟩).2 =
      (⟪eigenSpinor (decide (n x 2 ≠ -1)) (n x), eigenSpinor i (n x)⟫_ℂ •
        (v : EuclideanSpace ℂ (Fin 2))) := rfl

/-- A section is smooth when its coordinates are. -/
theorem contMDiff_section_iff {s : (x : M) → (core hn h1).Fiber x} :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))) ∞
      (fun x => TotalSpace.mk' (EuclideanSpace ℂ (Fin 2)) x (s x)) ↔
    ∀ i, ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
      (fun x => ((core hn h1).localTriv i ⟨x, s x⟩).2) {x | n x 2 ≠ poleHeight i} := by
  have := isContMDiff_core hn h1
  have hm : ∀ i, MemTrivializationAtlas ((core hn h1).localTriv i) := fun i => ⟨⟨i, rfl⟩⟩
  refine ⟨fun h i => ?_, fun h x => ?_⟩
  · exact (((core hn h1).localTriv i).contMDiffOn_section_baseSet_iff).1 h.contMDiffOn
  · have hx := (core hn h1).mem_baseSet_at x
    exact (((core hn h1).localTriv _).contMDiffOn_section_baseSet_iff.2 (h _)).contMDiffAt
      (((core hn h1).isOpen_baseSet _).mem_nhds hx)

/-- The trivialisations preserve the Hermitian product. -/
theorem inner_localTriv (i : Bool) (x : M) (s t : (core hn h1).Fiber x)
    (hx : n x 2 ≠ poleHeight i) :
    ⟪((core hn h1).localTriv i ⟨x, s⟩).2, ((core hn h1).localTriv i ⟨x, t⟩).2⟫_ℂ = ⟪s, t⟫_ℂ := by
  have hj := (core hn h1).mem_baseSet_at x
  have h : ‖⟪eigenSpinor (decide (n x 2 ≠ -1)) (n x), eigenSpinor i (n x)⟫_ℂ‖ = 1 := by
    have h := congrArg norm (inner_smul_eq_of_sum_pauli (norm_eigenSpinor (h1 x) hj)
      (sum_pauli_eigenSpinor (i := decide (n x 2 ≠ -1)) (h1 x))
      (sum_pauli_eigenSpinor (i := i) (h1 x)))
    rwa [norm_smul, norm_eigenSpinor (h1 x) hj, mul_one, norm_eigenSpinor (h1 x) hx] at h
  have hs : ∀ {z : ℂ} (a b : EuclideanSpace ℂ (Fin 2)), ‖z‖ = 1 → ⟪z • a, z • b⟫_ℂ = ⟪a, b⟫_ℂ :=
    fun a b hz => by
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hz]
      simp
  exact hs s t h

/-- Clifford multiples of smooth functions are smooth. -/
theorem contMDiffOn_sum_pauli {a : Fin 3 → M → ℝ} {f : M → EuclideanSpace ℂ (Fin 2)} {U : Set M}
    (ha : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a k))
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ f U) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ (fun x => ∑ k, a k x • pauli k (f x)) U :=
  contMDiffOn_finsetSum fun k _ => (ha k).contMDiffOn.smul
    (((LinearMap.toContinuousLinearMap (pauli k)).restrictScalars ℝ).contMDiff.comp_contMDiffOn hf)

variable [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- Clifford multiplication with the vectors at `x`. -/
def clifford (x : M) : TangentSpace (𝓡 3) x →ₗ[ℝ] (core hn h1).Fiber x →ₗ[ℂ] (core hn h1).Fiber x :=
  ∑ k, (he.coeff k x).smulRight (pauli k)

/-- Clifford multiplication in the coordinates of the frame. -/
theorem clifford_apply (x : M) (v : TangentSpace (𝓡 3) x) (s : (core hn h1).Fiber x) :
    clifford hn h1 he x v s = ∑ k, he.coeff k x v • pauli k s := by
  rw [clifford, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

/-- The trivialisations preserve Clifford multiplication. -/
theorem localTriv_clifford (i : Bool) (x : M) (v : TangentSpace (𝓡 3) x)
    (s : (core hn h1).Fiber x) :
    ((core hn h1).localTriv i ⟨x, clifford hn h1 he x v s⟩).2 =
      ∑ k, he.coeff k x v • pauli k ((core hn h1).localTriv i ⟨x, s⟩).2 := by
  have h : ∀ (z : ℂ) (a : Fin 3 → ℝ) (t : EuclideanSpace ℂ (Fin 2)),
      z • ∑ k, a k • pauli k t = ∑ k, a k • pauli k (z • t) := fun z a t => by
    simp only [map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  rw [localTriv_apply_snd, localTriv_apply_snd, clifford_apply]
  exact h _ _ s

variable {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {o : Manifold.Orientation (𝓡 3) M}

/-- In a positive orthonormal frame the last vector of a positive orthonormal basis is the cross
product of the other two. -/
theorem coeff_eq_crossProduct
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (x : M) (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hbo : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    (fun k => he.coeff k x (b 2)) =
      crossProduct (fun k => he.coeff k x (b 0)) (fun k => he.coeff k x (b 1)) := by
  have hi : ∀ i j, (fun k => he.coeff k x (b i)) ⬝ᵥ (fun k => he.coeff k x (b j)) =
      if i = j then 1 else 0 := fun i j => by rw [← SpincStructure.inner_eq_dotProduct he hg, hb]
  have hpos : 0 < (he.toBasisAt (mem_univ x)).det b := by
    have h := hbo.trans (ho x).symm
    rwa [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex, Basis.coe_reindex,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => he.coeff k x (b i) with hA
  have hdet : (he.toBasisAt (mem_univ x)).det b = A.det := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i k
    simp [hA, Basis.toMatrix_apply, IsLocalFrameOn.coeff]
  have hsq : A.det * A.det = 1 := by
    have h : A * A.transpose = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hi i j
    have h := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hdet1 : A.det = 1 := by
    rcases mul_self_eq_one_iff.1 hsq with h | h
    · exact h
    · rw [hdet, h] at hpos
      norm_num at hpos
  have h2 : (fun k => he.coeff k x (b 2)) ⬝ᵥ
      crossProduct (fun k => he.coeff k x (b 0)) (fun k => he.coeff k x (b 1)) = 1 := by
    rw [← hdet1, Matrix.det_fin_three, Matrix.vec3_dotProduct, cross_apply]
    simp only [hA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [← sub_eq_zero, ← dotProduct_self_eq_zero, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    cross_dot_cross, h2, (dotProduct_comm _ _).trans h2]
  simp [hi]

/-- **The spin-c structure of a field of unit vectors.** -/
def spincStructure (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    SpincStructure g o where
  Spinor := (core hn h1).Fiber
  vectorBundle := vectorBundle_core hn h1
  realVectorBundle := (core hn h1).vectorBundle
  contMDiffVectorBundle :=
    have := isContMDiff_core hn h1
    VectorBundleCore.instContMDiffVectorBundle (core hn h1)
  clifford := clifford hn h1 he
  contMDiff_inner s t hs ht x := by
    have hU := ((core hn h1).isOpen_baseSet _).mem_nhds ((core hn h1).mem_baseSet_at x)
    refine (((contDiff_inner (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2))).contMDiff.comp_contMDiffOn
      (((contMDiff_section_iff hn h1).1 hs ((core hn h1).indexAt x)).prodMk_space
        ((contMDiff_section_iff hn h1).1 ht ((core hn h1).indexAt x)))).contMDiffAt
          hU).congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    exact (inner_localTriv hn h1 _ y (s y) (t y) hy).symm
  contMDiff_clifford X s hX hs :=
    (contMDiff_section_iff hn h1).2 fun i => (contMDiffOn_sum_pauli (fun k =>
      Manifold.contMDiff_frame_coeff_apply he hX k)
      ((contMDiff_section_iff hn h1).1 hs i)).congr fun x _ => localTriv_clifford hn h1 he i x _ _
  clifford_clifford x v s := by
    rw [SpincStructure.inner_eq_dotProduct he hg, clifford_apply, clifford_apply]
    exact sum_pauli_sum_pauli_self _ s
  inner_clifford x v s t := by
    rw [clifford_apply, clifford_apply]
    exact inner_sum_pauli _ s t
  clifford_volume x b hb hbo s := by
    rw [clifford_apply, clifford_apply, clifford_apply]
    refine sum_pauli_volume ?_ (coeff_eq_crossProduct he hg ho x b hb hbo) ?_ s <;>
      rw [← SpincStructure.inner_eq_dotProduct he hg, hb] <;> simp

/-- The spinor field of length one on which the field acts as `-i`. -/
def unitSection (x : M) : (core hn h1).Fiber x := eigenSpinor (decide (n x 2 ≠ -1)) (n x)

omit [IsManifold (𝓡 3) ∞ M] in
/-- This spinor field is smooth. -/
theorem contMDiff_unitSection :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))) ∞ fun x =>
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 2)) x (unitSection hn h1 x) :=
  (contMDiff_section_iff hn h1).2 fun i => (contMDiffOn_eigenSpinor hn h1 i).congr fun x _ =>
    inner_smul_eq_of_sum_pauli (norm_eigenSpinor (h1 x) ((core hn h1).mem_baseSet_at x))
      (sum_pauli_eigenSpinor (h1 x)) (sum_pauli_eigenSpinor (h1 x))

/-- The field acts on this spinor field as `-i`. -/
theorem clifford_unitSection (x : M) :
    clifford hn h1 he x (∑ k, n x k • e k x) (unitSection hn h1 x) =
      -Complex.I • unitSection hn h1 x := by
  rw [clifford_apply]
  simp only [he.coeff_sum_smul (mem_univ x) (n x)]
  exact sum_pauli_eigenSpinor (h1 x)

omit [IsManifold (𝓡 3) ∞ M] in
/-- This spinor field has no zeros. -/
theorem unitSection_ne_zero (x : M) : unitSection hn h1 x ≠ 0 := fun h0 => by
  have h := norm_eigenSpinor (h1 x) ((core hn h1).mem_baseSet_at x)
  have h2 : ‖(0 : EuclideanSpace ℂ (Fin 2))‖ = 1 := (congrArg norm h0.symm).trans h
  simp at h2

end Checks.SeibergWitten.FieldBundle
