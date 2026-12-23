/-
Orthonormal frames of the metric of a compatible structure.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.FloerApplications.Taubes.Frames.ComplexLines
import Canon.Lemmas.EmbeddedContact.Index.GenericZeros
import Canon.Lemmas.Manifold.FormAlongMap
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.Chambers.OrthonormalFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Orthonormal frames of compatible structures

A contact form `α` and a compatible structure `J` give the metric `α ⊗ α + dα (·, J ·)`.  In a
positive orthonormal frame the structure is the multiplication from the left by the Reeb field.

## Main results

* `EmbeddedContact.Flat.isReebFrame_of_orthonormal`: positive orthonormal frames of the metric.
* `EmbeddedContact.Flat.exists_isReebFrame`: every positive frame can be made orthonormal.
-/

open FarFloer.Taubes Manifold3 Module Set
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace EmbeddedContact.Flat

section Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] ℝ}
  {η : E [⋀^Fin 2]→L[ℝ] ℝ} {L : E →L[ℝ] E} {R : E}

/-- **An orthonormal basis** of the metric of a complex plane in three-space. -/
theorem _root_.EmbeddedContact.IsComplexPlane.apply_orthonormal (h : IsComplexPlane A η L R)
    (hR : L R = 0) (b : Basis (Fin 3) ℝ E)
    (hb : ∀ i j, A (b i) * A (b j) + η ![b i, L (b j)] = if i = j then 1 else 0)
    (hpos : 0 < A (b 0) * η ![b 1, b 2] + A (b 1) * η ![b 2, b 0] + A (b 2) * η ![b 0, b 1]) :
    let v (i : Fin 3) : ℝ := A (b i)
    v ⬝ᵥ v = 1 ∧ ∑ k, v k • b k = R ∧
      (∀ a c : Fin 3 → ℝ, η ![∑ k, a k • b k, ∑ k, c k • b k] = v ⬝ᵥ (a ⨯₃ c)) ∧
        ∀ c : Fin 3 → ℝ, L (∑ k, c k • b k) = ∑ k, (v ⨯₃ c) k • b k := by
  intro v
  obtain ⟨B, hB⟩ := exists_pairing (E := E)
  set β : E →L[ℝ] E →L[ℝ] ℝ := B η with hβ
  have hs (u u' : E) : β u u' = -β u' u := by rw [hβ, hB, hB, form_swap]
  have hRr (u : E) : β u R = 0 := by rw [hs, hβ, hB, h.form_reeb, neg_zero]
  simp only [← hB, ← hβ] at hb hpos ⊢
  let w : Fin 3 → ℝ := ![β (b 1) (b 2), β (b 2) (b 0), β (b 0) (b 1)]
  have hη (a c : Fin 3 → ℝ) : β (∑ k, a k • b k) (∑ k, c k • b k) = w ⬝ᵥ (a ⨯₃ c) := by
    have h0 (u : E) : β u u = 0 := self_eq_neg.1 (hs u u)
    simp only [Fin.sum_univ_three, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h0,
      hs (b 1) (b 0), hs (b 2) (b 1), hs (b 0) (b 2), w, cross_apply, Matrix.vec3_dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hc (u : E) (i : Fin 3) : b.repr u i = v i * A u + β (b i) (L u) := by
    have h1 : v i * A u + β (b i) (L u) =
        ∑ j, b.repr u j * (A (b i) * A (b j) + β (b i) (L (b j))) := by
      conv_lhs => rw [← b.sum_repr u]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp [h1, hb]
  have hLL (u : E) : L (L u) = A u • R - u := by
    have h1 := h.structure_structure (u - A u • R) (by
      rw [map_sub, map_smul, h.apply_reeb, smul_eq_mul, mul_one, sub_self])
    rwa [map_sub, map_smul, hR, smul_zero, sub_zero, neg_sub] at h1
  have hv : ∑ k, v k • b k = R := b.ext_elem fun i => by
    rw [b.repr_sum_self, hc, h.apply_reeb, hR, map_zero, mul_one, add_zero]
  have hvv : v ⬝ᵥ v = 1 := by
    rw [← h.apply_reeb, ← hv, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  have hA (c : Fin 3 → ℝ) : A (∑ k, c k • b k) = v ⬝ᵥ c := by
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, v, mul_comm]
  have hL (c : Fin 3 → ℝ) : L (∑ k, c k • b k) = ∑ k, (w ⨯₃ c) k • b k := b.ext_elem fun i => by
    have h1 : β (b i) (∑ k, c k • b k) = -(w ⨯₃ c) i := by
      have h2 := hη (Pi.single i 1) c
      rwa [triple_product_permutation, single_one_dotProduct, ← cross_anticomm, Pi.neg_apply,
        Fintype.sum_eq_single i fun k hk => by rw [Pi.single_eq_of_ne hk, zero_smul],
        Pi.single_eq_same, one_smul] at h2
    rw [b.repr_sum_self, hc, h.apply_structure, hLL, map_sub, map_smul, hRr, smul_zero, h1]
    ring
  have hx (c : Fin 3 → ℝ) (i : Fin 3) : (w ⨯₃ (w ⨯₃ c)) i = (v ⬝ᵥ c) * v i - c i := by
    have h1 := congrArg (fun u => b.repr u i) (hLL (∑ k, c k • b k))
    rw [hL, hL, hA, ← hv] at h1
    simpa only [map_sub, map_smul, b.repr_sum_self, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul] using h1
  have hw : w = v := by
    obtain ⟨l, hl⟩ : ∃ l, l = v ⬝ᵥ w := ⟨_, rfl⟩
    have h0 : 0 < l := hl ▸ hpos.trans_eq (by rw [Matrix.vec3_dotProduct]; rfl)
    have h1 (i : Fin 3) : w i = l * v i := by
      have h2 := hx w i
      rw [cross_self, map_zero, ← hl, Pi.zero_apply] at h2
      exact le_antisymm (sub_nonneg.1 h2.le) (sub_nonpos.1 h2.ge)
    have h2 (i : Fin 3) : w i * w i - w ⬝ᵥ w = v i * v i - 1 := by
      have h3 := hx (Pi.single i 1) i
      rw [cross_cross_eq_smul_sub_smul'] at h3
      simpa using h3
    have h3 : w ⬝ᵥ w = l * l := by
      rw [show w = l • v from funext h1, smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul,
        smul_eq_mul, mul_one]
    have h4 : l * l = 1 := by
      have h5 := hvv
      have h6 := h3
      rw [Matrix.vec3_dotProduct] at h5 h6
      linarith [h2 0, h2 1, h2 2]
    ext i
    rw [h1, (mul_self_eq_one_iff.1 h4).resolve_right (by linarith), one_mul]
  exact ⟨hvv, hv, fun a c => by rw [hη, hw], fun c => by rw [hL, hw]⟩

end Plane

/-- A smooth frame with a smooth positive Gram matrix can be made orthonormal. -/
private theorem exists_mul_mul_transpose_eq_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {G : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hG : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => G x i j) (h : ∀ x, (G x).PosDef) :
    ∃ P : M → Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => P x i j) ∧
      ∀ x, 0 < (P x).det ∧ P x * G x * (P x)ᵀ = 1 := by
  obtain ⟨P, hP, hPG⟩ := Matrix.exists_contMDiffOn_sqrt (fun i j => (hG i j).contMDiffOn)
    fun x (_ : x ∈ univ) => h x
  have hdet (x : M) : 0 < (P x).det := (hPG x (mem_univ x)).1.det_pos
  refine ⟨fun x => (P x)⁻¹, contMDiff_inv_apply (fun i j => contMDiffOn_univ.1 (hP i j))
    fun x => (hdet x).ne', fun x => ⟨?_, ?_⟩⟩
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (hdet x)
  · have hu : IsUnit (P x).det := (hdet x).ne'.isUnit
    have hsym : ((P x)⁻¹)ᵀ = (P x)⁻¹ := by simpa using (hPG x (mem_univ x)).1.inv.isHermitian.eq
    rw [hsym, ← (hPG x (mem_univ x)).2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **A positive orthonormal frame** of the metric of a compatible structure. -/
theorem isReebFrame_of_orthonormal (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (h : ∀ x i j, metricForm α J x (0, e i x) (0, e j x) = if i = j then 1 else 0) :
    IsReebFrame o he α (fun x i => contactCovector α x (e i x)) ∧
      leftMul he (fun x i => contactCovector α x (e i x)) = complexStructure α J := by
  have hα1 : Manifold.IsSmoothForm (𝓡 3) α := hα.1
  let b (x : M) : Basis (Fin 3) ℝ Space := he.toBasisAt (mem_univ x)
  have hb (x : M) : ⇑(b x) = fun i => e i x := funext fun i => he.toBasisAt_coe (mem_univ x) i
  let η (x : M) : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  have hpos (x : M) : 0 < contactCovector α x (b x 0) * η x ![b x 1, b x 2] +
      contactCovector α x (b x 1) * η x ![b x 2, b x 0] +
        contactCovector α x (b x 2) * η x ![b x 0, b x 1] := by
    have h2 := hα.2 x _ (ho x)
    have h3 : (fun i => (he.toBasisAt (mem_univ x)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm i)) = ![b x 0, b x 1, b x 2] := by
      funext i
      rw [Basis.reindex_apply, Equiv.symm_apply_apply]
      fin_cases i <;> rfl
    have h5 (i : Fin 3) : contactCovector α x (b x i) = α x ![b x i] :=
      (contactCovector_apply x _).trans (congrArg (α x) (Matrix.vec_single_eq_const _).symm)
    rw [h3] at h2
    refine (h2.trans_eq (Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := M)
      (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) x _ _ _)).trans_eq ?_
    rw [h5, h5, h5, form_swap (η x) (b x 0), mul_neg, ← sub_eq_add_neg]
    rfl
  have h1 (x : M) := (isComplexPlane hα hJ x).apply_orthonormal
    ((isStableStructure_of_isContactForm hα hJ).complex_field x) (b x) (fun i j => by
      rw [hb, ← h x i j]
      refine ((metricForm_apply x _ _).trans ?_).symm
      rw [zero_mul, zero_add]) (hpos x)
  simp only [hb] at h1
  refine ⟨⟨ho, hα1, contMDiff_pi_space.2 fun i => ?_, fun x => (h1 x).1, fun x => ?_,
    fun x a c => (h1 x).2.2.1 a c⟩, ?_⟩
  · refine fun x => (hα1.contMDiffAt_along (f := id) contMDiffAt_id fun _ =>
      contMDiffOn_univ.1 (he.contMDiffOn i) x).congr_of_eventuallyEq (.of_forall fun x => ?_)
    exact contactCovector_apply x _
  · exact (congrArg (fun u => α x fun _ => u) (h1 x).2.1).trans
      ((contactCovector_apply x _).symm.trans (isComplexPlane hα hJ x).apply_reeb)
  · funext x
    refine ContinuousLinearMap.ext fun w => ?_
    let c : Fin 3 → ℝ := (b x).repr w.2
    have hc : ∑ k, c k • e k x = w.2 := by
      have h3 := (b x).sum_repr w.2
      rwa [hb] at h3
    rw [leftMul_apply]
    refine Prod.ext (congrArg Neg.neg ?_) ?_
    · exact (Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans
        (map_smul (contactCovector α x) (c k) _).symm).trans ((map_sum (contactCovector α x)
          (fun k => c k • (show Space from e k x)) _).symm.trans (congrArg _ hc))
    · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      refine congrArg₂ (· + ·) (congrArg (w.1 • ·) (h1 x).2.1) (((h1 x).2.2.2 c).symm.trans ?_)
      exact congrArg (J x) hc

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- **A positive frame can be made orthonormal** for the metric of a compatible structure. -/
theorem exists_isReebFrame (f : InstantonFloer.Closed.OrientedFrame o) (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (v : M → Fin 3 → ℝ),
      IsReebFrame o he α v ∧ leftMul he v = complexStructure α J := by
  have hα1 : Manifold.IsSmoothForm (𝓡 3) α := hα.1
  let g (x : M) (u : Space) : Space →L[ℝ] ℝ :=
    (metricForm α J x (0, u)).comp (ContinuousLinearMap.inr ℝ ℝ Space)
  have hg (x : M) (u u' : Space) : g x u u' = α x (fun _ => u) * α x (fun _ => u') +
      Manifold.extDeriv (𝓡 3) α x ![u, J x u'] := by
    refine (metricForm_apply x _ _).trans ?_
    rw [zero_mul, zero_add, contactCovector_apply, contactCovector_apply]
    rfl
  have hgc (x : M) (u u' : Space) : g x u u' = g x u' u := metricForm_comm hα hJ x _ _
  have hgs (x : M) (b : Fin 3 → Space) (c c' : Fin 3 → ℝ) :
      g x (∑ i, c i • b i) (∑ i, c' i • b i) = ∑ i, ∑ j, c i * c' j * g x (b i) (b j) := by
    rw [hgc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hgc, map_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_assoc]
  have hf (i : Fin 3) (x : M) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, f.toFun i x⟩ : TangentBundle (𝓡 3) M)) x :=
    contMDiffOn_univ.1 (f.isFrame.contMDiffOn i) x
  let b (x : M) (i : Fin 3) : Space := f.toFun i x
  let G (x : M) : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j => g x (b x i) (b x j)
  have hG (i j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => G x i j := fun x => by
    have h1 (i : Fin 3) := hα1.contMDiffAt_along (f := id) contMDiffAt_id fun _ => hf i x
    have h2 := hα1.extDeriv.contMDiffAt_along (f := id)
      (v := fun x => ![f.toFun i x, J x (f.toFun j x)]) (x₀ := x) contMDiffAt_id fun k => by
        fin_cases k
        exacts [hf i x, IsSmoothEndomorphism.contMDiffAt_along hJ.1 (hf j x)]
    exact (((h1 i).mul (h1 j)).add h2).congr_of_eventuallyEq (.of_forall fun x => hg x _ _)
  have hpos (x : M) : (G x).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => hgc x _ _)
      fun c hc => ?_
    have h1 : c ⬝ᵥ G x *ᵥ c = g x (∑ i, c i • b x i) (∑ i, c i • b x i) := by
      rw [hgs]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, G, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [star_trivial, h1]
    refine metricForm_self_pos hα hJ x fun h0 => hc ?_
    exact funext (Fintype.linearIndependent_iff.1 (f.isFrame.linearIndependent (mem_univ x)) c
      (congrArg Prod.snd h0))
  obtain ⟨P, hP, hPG⟩ := exists_mul_mul_transpose_eq_one hG hpos
  refine ⟨_, isLocalFrameOn_sum_smul f.isFrame hP fun x => (hPG x).1.ne'.isUnit, _,
    isReebFrame_of_orthonormal hα hJ _ (fun x => ?_) fun x i j => ?_⟩
  · refine (Manifold.orientation_eq_of_det_frameMatrix_pos _ f.isFrame _ ?_).trans (f.positive x)
    rw [frameMatrix_eq_of_forall_eq_sum_smul f.isFrame fun i => rfl]
    exact (hPG x).1
  · rw [← Matrix.one_apply, ← (hPG x).2]
    refine (hgs x (b x) (P x i) (P x j)).trans ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

end EmbeddedContact.Flat
