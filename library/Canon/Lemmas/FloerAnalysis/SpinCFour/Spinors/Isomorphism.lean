/-
Isomorphisms of `Spin^c` structures of four-manifolds from spinor fields without zeros.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.LocalSpinor
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.SpinCMap

/-!
# Isomorphisms from spinor fields

Two `Spin^c` structures that have spinor fields without zeros with the same almost complex structure
are isomorphic, by the isomorphism that carries one field of length one to the other.  An
isomorphism carries spinor fields to spinor fields with the same almost complex structure.

## Main results

* `FloerAnalysis.SpinCLift.IsSpinorOn.exists_isIsoOn`: the isomorphism of two spinor fields.
* `FloerAnalysis.SpinCLift.exists_isIsoOn_nhds`: isomorphisms exist near every point.
* `FloerAnalysis.SpinCLift.IsIsoOn.exists_smul`: two isomorphisms differ by complex numbers.
* `FloerAnalysis.SpinCLift.HasPair.of_isEquivalent`: equivalent structures have the same pairs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis

private theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ[ℝ])‖ = ‖z‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.normSq_apply]
  simp [sq]

namespace IsSpinCMap

variable {V : Type*} {A B : ℍ[ℝ] → V} {P Q : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- A lift carries a spinor that gives a complex structure to one that gives the same. -/
private theorem mul_eq (hP : IsSpinCMap A B P) (hB : Function.Surjective B) {J : V → V} {ψ : ℍ[ℝ]}
    (hψ : ∀ v w, J (B v) = B w → ψ * w = (Complex.I : ℍ[ℝ]) * (ψ * v)) {v w : ℍ[ℝ]}
    (h : J (A v) = A w) : P ψ * w = (Complex.I : ℍ[ℝ]) * (P ψ * v) := by
  obtain ⟨M, hM, hMP⟩ := hP.exists_minus
  obtain ⟨v', hv⟩ := hB (A v)
  obtain ⟨w', hw⟩ := hB (A w)
  rw [← hMP w w' hw.symm, ← hMP v v' hv.symm, hψ v' w' (by rw [hv, hw, h]), hM]

/-- Two lifts differ by a complex number of length one. -/
private theorem exists_smul (hP : IsSpinCMap A B P) (hQ : IsSpinCMap A B Q)
    (hA : Function.Surjective A) (hB : Function.Injective B) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ q, P q = (z : ℍ[ℝ]) * Q q := by
  obtain ⟨M, -, hM⟩ := hP.exists_minus
  obtain ⟨N, -, hN⟩ := hQ.exists_minus
  choose R hR using fun w => hA (B w)
  have hP1 : P 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hP.norm_apply, norm_one]; exact one_ne_zero)
  have hQ1 : Q 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hQ.norm_apply, norm_one]; exact one_ne_zero)
  have h1 (q : ℍ[ℝ]) : P q * R 1 = P 1 * R q := by
    rw [← hM _ _ (hR 1) q, ← hM _ _ (hR q) 1, mul_one, one_mul]
  have h2 (q : ℍ[ℝ]) : Q q * R 1 = Q 1 * R q := by
    rw [← hN _ _ (hR 1) q, ← hN _ _ (hR q) 1, mul_one, one_mul]
  have hR1 : R 1 ≠ 0 := fun h => one_ne_zero (hB ((hR 1).symm.trans (((congrArg A (h.trans
    ((mul_eq_zero.1 ((h1 0).symm.trans (by rw [h, mul_zero]))).resolve_left hP1).symm)).trans
      (hR 0)))))
  have h3 (q : ℍ[ℝ]) : P q = P 1 * (Q 1)⁻¹ * Q q := mul_right_cancel₀ hR1 <| by
    rw [h1, mul_assoc, h2, mul_assoc, inv_mul_cancel_left₀ hQ1]
  have h4 : P 1 * (Q 1)⁻¹ * (Complex.I : ℍ[ℝ]) = (Complex.I : ℍ[ℝ]) * (P 1 * (Q 1)⁻¹) :=
    mul_right_cancel₀ hQ1 <| by
      rw [mul_assoc, ← hQ.map_mul, ← h3, hP.map_mul, mul_assoc, ← h3]
  set c := P 1 * (Q 1)⁻¹ with hc
  have h5 : ((⟨c.re, c.imI⟩ : ℂ) : ℍ[ℝ]) = c := by
    have hJ := congrArg (·.imJ) h4
    have hK := congrArg (·.imK) h4
    simp only [Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_coeComplex,
      Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex,
      Complex.I_re, Complex.I_im] at hJ hK
    ext
    · rfl
    · rfl
    · change 0 = c.imJ
      linarith
    · change 0 = c.imK
      linarith
  refine ⟨⟨c.re, c.imI⟩, ?_, fun q => by rw [h5]; exact h3 q⟩
  rw [← norm_coeComplex, h5, hc, norm_mul, norm_inv, hP.norm_apply, hQ.norm_apply, norm_one,
    inv_one, one_mul]

end IsSpinCMap

namespace SpinCLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {T T' : SpinCLift g oX} {U V : Set X}
  {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}

theorem IsIsoOn.mono {P : T'.Index → T.Index → X → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h : IsIsoOn T T' V P)
    (hU : U ⊆ V) : IsIsoOn T T' U P where
  continuousOn k i := (h.continuousOn k i).mono (inter_subset_inter_right _ hU)
  isSpinCMap k i x hx := h.isSpinCMap k i x ⟨hx.1, hU hx.2⟩
  apply_plus k i j x hx := h.apply_plus k i j x ⟨hx.1, hU hx.2⟩
  plus_apply k l i x hx := h.plus_apply k l i x ⟨hx.1, hU hx.2⟩

/-- A spinor field without zeros has one of length one. -/
private theorem IsSpinorOn.exists_unit {ψ : T.Index → X → ℍ[ℝ]} (h : T.IsSpinorOn U J ψ) :
    ∃ φ, T.IsSpinorOn U J φ ∧ ∀ i, ∀ x ∈ T.baseSet i ∩ U, ‖φ i x‖ = 1 := by
  refine ⟨fun i x => ‖ψ i x‖⁻¹ • ψ i x, ⟨⟨fun i => ((h.continuousOn i).norm.inv₀ fun x hx =>
    norm_ne_zero_iff.2 (h.ne_zero i x hx)).smul (h.continuousOn i), fun i j x hx => ?_,
      fun i x hx => smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (h.ne_zero i x hx)))
        (h.ne_zero i x hx)⟩, fun i x hx v w e => ?_⟩,
    fun i x hx => norm_smul_inv_norm (𝕜 := ℝ) (h.ne_zero i x hx)⟩
  · rw [map_smul, h.plus_apply i j x hx, ← h.plus_apply i j x hx,
      (T.isSpinCMap i j x hx.1).norm_apply]
  · rw [smul_mul_assoc, smul_mul_assoc, h.mul_eq i x hx v w e, mul_smul_comm]

/-- **The isomorphism of two spinor fields** with the same almost complex structure. -/
theorem IsSpinorOn.exists_isIsoOn {ψ : T.Index → X → ℍ[ℝ]} {ψ' : T'.Index → X → ℍ[ℝ]}
    (h : T.IsSpinorOn U J ψ) (h' : T'.IsSpinorOn U J ψ') : ∃ P, IsIsoOn T T' U P := by
  have hT i (x : X) (hx : x ∈ T.baseSet i) := (T.isQuaternionFrame i).bijective hx
  have hT' k (x : X) (hx : x ∈ T'.baseSet k) := (T'.isQuaternionFrame k).bijective hx
  obtain ⟨φ, hφ, hn⟩ := h.exists_unit
  obtain ⟨φ', hφ', hn'⟩ := h'.exists_unit
  have key k i (x : X) (hx : x ∈ T'.baseSet k ∩ T.baseSet i ∩ U) :
      ∃ P, IsSpinCMap (T'.frame k x) (T.frame i x) P ∧ P (φ i x) = φ' k x :=
    (T'.isQuaternionFrame k).exists_isSpinCMap (T.isQuaternionFrame i) hx.1
      (hφ.ne_zero i x ⟨hx.1.2, hx.2⟩)
      ((hn' k x ⟨hx.1.1, hx.2⟩).trans (hn i x ⟨hx.1.2, hx.2⟩).symm)
      (hφ'.mul_eq k x ⟨hx.1.1, hx.2⟩) (hφ.mul_eq i x ⟨hx.1.2, hx.2⟩)
  choose! P hP using key
  refine ⟨P, fun k i => ?_, fun k i x hx => (hP k i x hx).1, fun k i j x hx hj => ?_,
    fun k l i x hx hk => ?_⟩
  · exact (T'.isQuaternionFrame k).continuousOn_isSpinCMap (T.isQuaternionFrame i)
      inter_subset_left ((hφ'.continuousOn k).mono fun x hx => ⟨hx.1.1, hx.2⟩)
      ((hφ.continuousOn i).mono fun x hx => ⟨hx.1.2, hx.2⟩)
      (fun x hx => hφ.ne_zero i x ⟨hx.1.2, hx.2⟩) (hP k i)
  · have hx' : x ∈ T'.baseSet k ∩ T.baseSet j ∩ U := ⟨⟨hx.1.1, hj⟩, hx.2⟩
    refine DFunLike.congr_fun (((hP k i x hx).1.comp (T.isSpinCMap i j x ⟨hx.1.2, hj⟩)
      (hT i x hx.1.2).surjective).eq_of_apply_eq (hP k j x hx').1 (hT' k x hx.1.1).surjective
        (hT j x hj).surjective (hφ.ne_zero j x ⟨hj, hx.2⟩) ?_)
    change P k i x (T.plus i j x (φ j x)) = _
    rw [hφ.plus_apply i j x ⟨⟨hx.1.2, hj⟩, hx.2⟩, (hP k i x hx).2, (hP k j x hx').2]
  · have hx' : x ∈ T'.baseSet k ∩ T.baseSet i ∩ U := ⟨⟨hk, hx.1.2⟩, hx.2⟩
    refine DFunLike.congr_fun (((T'.isSpinCMap k l x ⟨hk, hx.1.1⟩).comp (hP l i x hx).1
      (hT' l x hx.1.1).surjective).eq_of_apply_eq (hP k i x hx').1 (hT' k x hk).surjective
        (hT i x hx.1.2).surjective (hφ.ne_zero i x ⟨hx.1.2, hx.2⟩) ?_)
    change T'.plus k l x (P l i x (φ i x)) = _
    rw [(hP l i x hx).2, hφ'.plus_apply k l x ⟨⟨hk, hx.1.1⟩, hx.2⟩, (hP k i x hx').2]

/-- A spinor field in one frame that gives the almost complex structure `J`. -/
private theorem exists_isSpinorOn (i : T.Index) (hU : U ⊆ T.baseSet i) {q : X → ℍ[ℝ]}
    (hq : ContinuousOn q U) (h0 : ∀ x ∈ U, q x ≠ 0)
    (hJ : ∀ x ∈ U, ∀ v w, J x (T.frame i x v) = T.frame i x w →
      q x * w = (Complex.I : ℍ[ℝ]) * (q x * v)) : ∃ ψ, T.IsSpinorOn U J ψ := by
  refine ⟨fun j x => T.plus j i x (q x), ⟨fun j => ?_, fun j l x hx => ?_, fun j x hx => ?_⟩,
    fun j x hx v w => (T.isSpinCMap j i x ⟨hx.1, hU hx.2⟩).mul_eq
      ((T.isQuaternionFrame i).bijective (hU hx.2)).surjective (hJ x hx.2)⟩
  · exact ((T.continuousOn_plus j i).mono fun x hx => ⟨hx.1, hU hx.2⟩).clm_apply
      (hq.mono inter_subset_right)
  · exact T.plus_plus j l i x ⟨hx.1, hU hx.2⟩ _
  · refine norm_ne_zero_iff.1 ?_
    rw [(T.isSpinCMap j i x ⟨hx.1, hU hx.2⟩).norm_apply]
    exact norm_ne_zero_iff.2 (h0 x hx.2)

variable (T T') in
/-- **Isomorphisms exist near every point.** -/
theorem exists_isIsoOn_nhds (x₀ : X) : ∃ U P, IsOpen U ∧ x₀ ∈ U ∧ IsIsoOn T T' U P := by
  obtain ⟨i, hi⟩ := T.exists_mem_baseSet x₀
  obtain ⟨k, hk⟩ := T'.exists_mem_baseSet x₀
  have hT i (x : X) (hx : x ∈ T.baseSet i) := (T.isQuaternionFrame i).bijective hx
  have hT' k (x : X) (hx : x ∈ T'.baseSet k) := (T'.isQuaternionFrame k).bijective hx
  have hI : (Complex.I : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) = -1 := by
    rw [← Quaternion.coeComplex_mul, Complex.I_mul_I]
    ext <;> simp
  have hJ (x : X) (hx : x ∈ T.baseSet i) :
      ∃ J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
        ∀ v, J (T.frame i x v) = T.frame i x ((Complex.I : ℍ[ℝ]) * v) := by
    have : T2Space (TangentSpace (𝓡∂ 4) x) := inferInstanceAs (T2Space (EuclideanSpace ℝ _))
    have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ _))
    let e := LinearEquiv.ofBijective (T.frame i x).toLinearMap (hT i x hx)
    refine ⟨LinearMap.toContinuousLinearMap ((T.frame i x).toLinearMap ∘ₗ
      LinearMap.mulLeft ℝ (Complex.I : ℍ[ℝ]) ∘ₗ e.symm.toLinearMap), fun v => ?_⟩
    exact congrArg (fun v => T.frame i x ((Complex.I : ℍ[ℝ]) * v)) (e.symm_apply_apply v)
  choose! J hJ using hJ
  have hV : IsOpen (T'.baseSet k ∩ T.baseSet i) := (T'.isOpen_baseSet k).inter (T.isOpen_baseSet i)
  obtain ⟨h1, h2⟩ := (T.isQuaternionFrame i).isAlmostComplexFamilyOn
    (inter_subset_right (s := T'.baseSet k)) (u := fun _ => (Complex.I : ℍ[ℝ])) (H := fun _ => J)
    continuousOn_const (fun _ _ _ _ => hI) fun _ _ x hx => hJ x hx.2
  obtain ⟨u, hu, h3⟩ := (T'.isQuaternionFrame k).exists_reading inter_subset_left h1 h2
  obtain ⟨W, hW, hWo, hx₀, ψ, hψ, h4⟩ := exists_spinor_nhds hV ⟨hk, hi⟩ (u := fun x => u (0, x))
    (hu.comp (by fun_prop) fun x hx => ⟨by simp, hx⟩) fun x hx => (h3 0 (by simp) x hx).1
  obtain ⟨φ, hφ⟩ := exists_isSpinorOn (T := T) (J := J) i (fun x hx => (hW hx).2)
    (continuousOn_const (c := (1 : ℍ[ℝ]))) (fun _ _ => one_ne_zero) fun x hx v w h => by
      rw [one_mul, one_mul, ← (hT i x (hW hx).2).injective ((hJ x (hW hx).2 v).symm.trans h)]
  obtain ⟨φ', hφ'⟩ := exists_isSpinorOn (T := T') (J := J) k (fun x hx => (hW hx).1) hψ
    (fun x hx => (h4 x hx).1) fun x hx v w h => by
      rw [← (hT' k x (hW hx).1).injective (((h3 0 (by simp) x (hW hx)).2 v).symm.trans h),
        ← mul_assoc, (h4 x hx).2, mul_assoc]
  obtain ⟨P, hP⟩ := hφ.exists_isIsoOn hφ'
  exact ⟨W, P, hWo, hx₀, hP⟩

/-- **Two isomorphisms differ by complex numbers** of length one. -/
theorem IsIsoOn.exists_smul {P Q : T'.Index → T.Index → X → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hP : IsIsoOn T T' U P) (hQ : IsIsoOn T T' U Q) :
    ∃ z : X → ℂ, ContinuousOn z U ∧ (∀ x ∈ U, ‖z x‖ = 1) ∧
      ∀ k i, ∀ x ∈ T'.baseSet k ∩ T.baseSet i ∩ U, ∀ q, P k i x q = (z x : ℍ[ℝ]) * Q k i x q := by
  choose ι hι using T.exists_mem_baseSet
  choose κ hκ using T'.exists_mem_baseSet
  have key (x : X) (hx : x ∈ U) : ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ q, P (κ x) (ι x) x q = (z : ℍ[ℝ]) * Q (κ x) (ι x) x q :=
    (hP.isSpinCMap _ _ x ⟨⟨hκ x, hι x⟩, hx⟩).exists_smul (hQ.isSpinCMap _ _ x ⟨⟨hκ x, hι x⟩, hx⟩)
      ((T'.isQuaternionFrame _).bijective (hκ x)).surjective
        ((T.isQuaternionFrame _).bijective (hι x)).injective
  choose! z hz using key
  have hPQ k i (x : X) (hx : x ∈ T'.baseSet k ∩ T.baseSet i ∩ U) (q : ℍ[ℝ]) :
      P k i x q = (z x : ℍ[ℝ]) * Q k i x q := by
    rw [← hP.plus_apply k (κ x) i x ⟨⟨hκ x, hx.1.2⟩, hx.2⟩ hx.1.1,
      ← hQ.plus_apply k (κ x) i x ⟨⟨hκ x, hx.1.2⟩, hx.2⟩ hx.1.1,
      ← hP.apply_plus (κ x) (ι x) i x ⟨⟨hκ x, hι x⟩, hx.2⟩ hx.1.2,
      ← hQ.apply_plus (κ x) (ι x) i x ⟨⟨hκ x, hι x⟩, hx.2⟩ hx.1.2, (hz x hx.2).2,
      (T'.isSpinCMap k (κ x) x ⟨hx.1.1, hκ x⟩).map_mul]
  refine ⟨z, continuousOn_of_locally_continuousOn fun x₀ hx₀ => ?_, fun x hx => (hz x hx).1, hPQ⟩
  refine ⟨T'.baseSet (κ x₀) ∩ T.baseSet (ι x₀), (T'.isOpen_baseSet _).inter (T.isOpen_baseSet _),
    ⟨hκ x₀, hι x₀⟩, ?_⟩
  rw [inter_comm]
  have hQ1 (x : X) (hx : x ∈ T'.baseSet (κ x₀) ∩ T.baseSet (ι x₀) ∩ U) :
      Q (κ x₀) (ι x₀) x 1 ≠ 0 := norm_ne_zero_iff.1 <| by
    rw [(hQ.isSpinCMap _ _ x hx).norm_apply, norm_one]
    exact one_ne_zero
  have hc : ContinuousOn (fun x => P (κ x₀) (ι x₀) x 1 * (Q (κ x₀) (ι x₀) x 1)⁻¹)
      (T'.baseSet (κ x₀) ∩ T.baseSet (ι x₀) ∩ U) :=
    ((hP.continuousOn _ _).clm_apply continuousOn_const).mul
      (((hQ.continuousOn _ _).clm_apply continuousOn_const).inv₀ hQ1)
  refine (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    ((Quaternion.continuous_re.comp_continuousOn hc).prodMk
      (Quaternion.continuous_imI.comp_continuousOn hc))).congr fun x hx => ?_
  have h : P (κ x₀) (ι x₀) x 1 * (Q (κ x₀) (ι x₀) x 1)⁻¹ = z x := by
    rw [hPQ _ _ x hx, mul_inv_cancel_right₀ (hQ1 x hx)]
  exact Complex.ext (congrArg (·.re) h).symm (congrArg (·.imI) h).symm

/-- An isomorphism times complex numbers of length one. -/
theorem IsIsoOn.smul {P Q : T'.Index → T.Index → X → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hQ : IsIsoOn T T' U Q)
    {z : X → ℂ} (hz : ContinuousOn z U) (hz1 : ∀ x ∈ U, ‖z x‖ = 1)
    (hP : ∀ k i, ∀ x ∈ T'.baseSet k ∩ T.baseSet i ∩ U, ∀ q,
      P k i x q = (z x : ℍ[ℝ]) * Q k i x q) : IsIsoOn T T' U P where
  continuousOn k i := (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp_continuousOn
    (Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
      (hz.mono inter_subset_right))).clm_comp (hQ.continuousOn k i)).congr fun x hx =>
        ContinuousLinearMap.ext (hP k i x hx)
  isSpinCMap k i x hx := (hQ.isSpinCMap k i x hx).mul_left (hz1 x hx.2) (hP k i x hx)
  apply_plus k i j x hx hj q := by
    rw [hP k i x hx, hP k j x ⟨⟨hx.1.1, hj⟩, hx.2⟩, hQ.apply_plus k i j x hx hj]
  plus_apply k l i x hx hk q := by
    rw [hP l i x hx, hP k i x ⟨⟨hk, hx.1.2⟩, hx.2⟩, (T'.isSpinCMap k l x ⟨hk, hx.1.1⟩).map_mul,
      hQ.plus_apply k l i x hx hk]

/-- **Equivalent structures have the same pairs.** -/
theorem HasPair.of_isEquivalent {S : AlmostComplexPair oX} (h : T.HasPair S)
    (hT : T.IsEquivalent T') : T'.HasPair S := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨P, hP⟩ := hT
  choose ι hι using T.exists_mem_baseSet
  have h1 k i (x : X) (hx : x ∈ T'.baseSet k ∩ (S.punctures : Set X)ᶜ ∩ T.baseSet i) :
      P k (ι x) x (ψ (ι x) x) = P k i x (ψ i x) := by
    rw [← hψ.plus_apply i (ι x) x ⟨⟨hx.2, hι x⟩, hx.1.2⟩,
      hP.apply_plus k i (ι x) x ⟨⟨hx.1.1, hx.2⟩, mem_univ x⟩ (hι x)]
  refine ⟨fun k x => P k (ι x) x (ψ (ι x) x), ⟨fun k => continuousOn_of_locally_continuousOn
    fun x₀ _ => ⟨T.baseSet (ι x₀), T.isOpen_baseSet _, hι x₀, ?_⟩, fun k l x hx =>
      hP.plus_apply k l (ι x) x ⟨⟨hx.1.2, hι x⟩, mem_univ x⟩ hx.1.1 _, fun k x hx => ?_⟩,
    fun k x hx v w => (hP.isSpinCMap k (ι x) x ⟨⟨hx.1, hι x⟩, mem_univ x⟩).mul_eq
      ((T.isQuaternionFrame _).bijective (hι x)).surjective (hψ.mul_eq _ x ⟨hι x, hx.2⟩)⟩
  · exact (((hP.continuousOn k (ι x₀)).mono fun x hx => ⟨⟨hx.1.1, hx.2⟩, mem_univ x⟩).clm_apply
      ((hψ.continuousOn (ι x₀)).mono fun x hx => ⟨hx.2, hx.1.2⟩)).congr (h1 k (ι x₀))
  · refine norm_ne_zero_iff.1 ?_
    rw [(hP.isSpinCMap k (ι x) x ⟨⟨hx.1, hι x⟩, mem_univ x⟩).norm_apply]
    exact norm_ne_zero_iff.2 (hψ.ne_zero _ x ⟨hι x, hx.2⟩)

end SpinCLift

end FloerAnalysis
