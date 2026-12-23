import Canon.Bridge.Proofs.HigherBord.Smoothing.Equation
import Canon.CobordismSingularities.Proofs.Excision.Product.Retraction

/-!
# The smoothing equation of a product

When the fibre space is split into pieces and a map is the sum of maps of the pieces, as the
equation of a stratum times a link times the radial line is, its second order jet is the sum of
the jets, and so are the projected equation, its completed derivative and the projection onto the
tangent space: the zero set of the equation of a product is the product of the zero sets.

## Main definitions

* `CobordismSingularities.Product.IsSplitting i π`: a split of the fibre space.
* `CobordismSingularities.Product.blockMap`, `productMap`, `blockJet`.

## Main results

* `CobordismSingularities.Product.IsSplitting.fibreJet_productMap`.
* `CobordismSingularities.Product.IsSplitting.eqMap_productMap`, `eqFrame_productMap`,
  `eqProj_productMap`, `isUnit_blockMap_iff`.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.Product

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ι → Type} [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]

/-- Inclusions and projections, of norm at most one, which split a space into pieces. -/
structure IsSplitting (i : ∀ a, F a →L[ℝ] E) (π : ∀ a, E →L[ℝ] F a) : Prop where
  sum_eq : ∀ x, ∑ a, i a (π a x) = x
  proj_incl : ∀ a y, π a (i a y) = y
  proj_incl_of_ne : ∀ a b, a ≠ b → ∀ y, π a (i b y) = 0
  norm_incl_le : ∀ a, ‖i a‖ ≤ 1
  norm_proj_le : ∀ a, ‖π a‖ ≤ 1

/-- Conjugation of the operators of one piece into the space. -/
noncomputable def conjMap (i : ∀ a, F a →L[ℝ] E) (π : ∀ a, E →L[ℝ] F a) (a : ι) :
    (F a →L[ℝ] F a) →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (F a) E (i a)).comp
    ((ContinuousLinearMap.compL ℝ E (F a) (F a)).flip (π a))

/-- The operator which is `L a` on each piece. -/
noncomputable def blockMap (i : ∀ a, F a →L[ℝ] E) (π : ∀ a, E →L[ℝ] F a)
    (L : ∀ a, F a →L[ℝ] F a) : E →L[ℝ] E :=
  ∑ a, conjMap i π a (L a)

/-- The map which is `g a` on each piece. -/
noncomputable def productMap {P : Type*} (i : ∀ a, F a →L[ℝ] E) (π : ∀ a, E →L[ℝ] F a)
    (g : ∀ a, F a × P → F a) (z : E × P) : E :=
  ∑ a, i a (g a (π a z.1, z.2))

/-- The jet of the map which has the jet `J a` on each piece. -/
noncomputable def blockJet (i : ∀ a, F a →L[ℝ] E) (π : ∀ a, E →L[ℝ] F a)
    (J : ∀ a, F a × (F a →L[ℝ] F a) × (F a →L[ℝ] F a →L[ℝ] F a)) :
    E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) :=
  (∑ a, i a (J a).1, blockMap i π fun a ↦ (J a).2.1,
    ∑ a, (conjMap i π a).comp ((J a).2.2.comp (π a)))

variable {i : ∀ a, F a →L[ℝ] E} {π : ∀ a, E →L[ℝ] F a}

/-- The value of a block operator. -/
theorem blockMap_apply (L : ∀ a, F a →L[ℝ] F a) (x : E) :
    blockMap i π L x = ∑ a, i a (L a (π a x)) := by
  simp [blockMap, conjMap]

namespace IsSplitting

variable (h : IsSplitting i π)
include h

/-- The component of a block operator. -/
theorem proj_blockMap (L : ∀ a, F a →L[ℝ] F a) (a : ι) (x : E) :
    π a (blockMap i π L x) = L a (π a x) := by
  rw [blockMap_apply, map_sum, Finset.sum_eq_single a, h.proj_incl]
  · exact fun b _ hb ↦ h.proj_incl_of_ne a b (Ne.symm hb) _
  · simp

/-- A block operator on one piece. -/
theorem blockMap_incl (L : ∀ a, F a →L[ℝ] F a) (a : ι) (y : F a) :
    blockMap i π L (i a y) = i a (L a y) := by
  rw [blockMap_apply, Finset.sum_eq_single a, h.proj_incl]
  · exact fun b _ hb ↦ by simp [h.proj_incl_of_ne b a hb]
  · simp

/-- Operators with equal components are equal. -/
theorem ext_proj {A B : E →L[ℝ] E} (he : ∀ a x, π a (A x) = π a (B x)) : A = B :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [← h.sum_eq (A x), ← h.sum_eq (B x)]
    simp [he]

/-- Block operators compose piece by piece. -/
theorem blockMap_mul (L M : ∀ a, F a →L[ℝ] F a) :
    blockMap i π L * blockMap i π M = blockMap i π fun a ↦ L a * M a :=
  h.ext_proj fun a x ↦ by
    show π a (blockMap i π L (blockMap i π M x)) = _
    rw [h.proj_blockMap, h.proj_blockMap, h.proj_blockMap]
    rfl

/-- The identity is a block operator. -/
theorem blockMap_one : (blockMap i π fun _ ↦ 1) = 1 :=
  h.ext_proj fun a x ↦ by
    rw [h.proj_blockMap]
    rfl

/-- A block operator is invertible exactly when all its pieces are. -/
theorem isUnit_blockMap_iff (L : ∀ a, F a →L[ℝ] F a) :
    IsUnit (blockMap i π L) ↔ ∀ a, IsUnit (L a) := by
  constructor
  · rintro ⟨u, hu⟩ a
    refine ⟨⟨L a, (π a).comp ((↑u⁻¹ : E →L[ℝ] E).comp (i a)), ?_, ?_⟩, rfl⟩
    · ext y
      show L a (π a ((↑u⁻¹ : E →L[ℝ] E) (i a y))) = y
      rw [← h.proj_blockMap, ← hu]
      exact (congrArg (π a) (DFunLike.congr_fun u.mul_inv (i a y))).trans (h.proj_incl a y)
    · ext y
      show π a ((↑u⁻¹ : E →L[ℝ] E) (i a (L a y))) = y
      rw [← h.blockMap_incl, ← hu]
      exact (congrArg (π a) (DFunLike.congr_fun u.inv_mul (i a y))).trans (h.proj_incl a y)
  · intro hL
    refine ⟨⟨blockMap i π L, blockMap i π fun a ↦ Ring.inverse (L a), ?_, ?_⟩, rfl⟩
    · rw [h.blockMap_mul]
      simp only [Ring.mul_inverse_cancel _ (hL _)]
      exact h.blockMap_one
    · rw [h.blockMap_mul]
      simp only [Ring.inverse_mul_cancel _ (hL _)]
      exact h.blockMap_one

/-- The inverse of a block operator is the block operator of the inverses. -/
theorem inverse_blockMap {L : ∀ a, F a →L[ℝ] F a} (hL : ∀ a, IsUnit (L a)) :
    Ring.inverse (blockMap i π L) = blockMap i π fun a ↦ Ring.inverse (L a) := by
  have hu := (h.isUnit_blockMap_iff L).2 hL
  refine hu.mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ hu, h.blockMap_mul]
  simp only [Ring.mul_inverse_cancel _ (hL _)]
  exact h.blockMap_one.symm

section Retraction

variable {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}
  {O' : ∀ a, Set (F a →L[ℝ] F a)} {Q' : ∀ a, (F a →L[ℝ] F a) → F a →L[ℝ] F a}

/-- A spectral retraction of a block operator is taken piece by piece. -/
theorem retraction_blockMap (hQ : IsSpectralRetraction O Q)
    (hQ' : ∀ a, IsSpectralRetraction (O' a) (Q' a)) {L : ∀ a, F a →L[ℝ] F a}
    (hL : blockMap i π L ∈ O) (hL' : ∀ a, L a ∈ O' a) :
    Q (blockMap i π L) = blockMap i π fun a ↦ Q' a (L a) :=
  h.ext_proj fun a x ↦ by
    rw [h.proj_blockMap]
    exact DFunLike.congr_fun (hQ.comp_intertwining (hQ' a) (ContinuousLinearMap.ext (h.proj_incl a))
      (h.norm_incl_le a) (h.norm_proj_le a) hL (hL' a)
      (ContinuousLinearMap.ext (h.blockMap_incl L a))
      (ContinuousLinearMap.ext (h.proj_blockMap L a))).2 x

variable {P : Type*} [TopologicalSpace P] {g : ∀ a, F a × P → F a} {U : ∀ a, Set (F a × P)}

omit h in
/-- The points whose components lie in open sets form an open set. -/
theorem isOpen_setOf_proj_mem (hU : ∀ a, IsOpen (U a)) :
    IsOpen {z : E × P | ∀ a, (π a z.1, z.2) ∈ U a} := by
  rw [show {z : E × P | ∀ a, (π a z.1, z.2) ∈ U a} =
    ⋂ a, (fun z : E × P ↦ (π a z.1, z.2)) ⁻¹' U a by ext; simp]
  exact isOpen_iInter_of_finite fun a ↦
    (hU a).preimage (((π a).continuous.comp continuous_fst).prodMk continuous_snd)

omit h in
/-- A product of maps smooth along fibres is smooth along fibres. -/
theorem isSmoothAlongFibres_productMap (hU : ∀ a, IsOpen (U a))
    (hg : ∀ a, IsSmoothAlongFibres (g a) (U a)) :
    IsSmoothAlongFibres (productMap i π g) {z : E × P | ∀ a, (π a z.1, z.2) ∈ U a} := by
  have hW : IsOpen {z : E × P | ∀ a, (π a z.1, z.2) ∈ U a} := isOpen_setOf_proj_mem hU
  have hcomp : ∀ a, IsSmoothAlongFibres (fun z : E × P ↦ i a (g a (π a z.1, z.2)))
      {z : E × P | ∀ a, (π a z.1, z.2) ∈ U a} := fun a ↦
    (((hg a).comp_right (hU a) (π a)).comp_left (i a)).mono fun z hz ↦ hz a
  refine isSmoothAlongFibres_iff_forall.2 fun k ↦ ⟨fun q hq ↦ ?_, fun j hj ↦ ?_⟩
  · exact ContDiffAt.sum fun a _ ↦ ((hcomp a).contDiffAlongFibres k).1 q hq
  · refine (continuousOn_finsetSum Finset.univ fun a _ ↦ ((hcomp a).contDiffAlongFibres k).2 j
      hj).congr
      fun q hq ↦ ?_
    show iteratedFDeriv ℝ j (fun e ↦ ∑ a, i a (g a (π a e, q.2))) q.1 = _
    rw [show (fun e ↦ ∑ a, i a (g a (π a e, q.2))) = ∑ a, fun e ↦ i a (g a (π a e, q.2)) from
      funext fun e ↦ by simp]
    exact iteratedFDeriv_sum_apply fun a _ ↦
      (((hcomp a).contDiffAlongFibres k).1 q hq).of_le (mod_cast hj)

omit h in
/-- The derivative of a product along the fibre. -/
theorem fibreDeriv_productMap (hg : ∀ a, IsSmoothAlongFibres (g a) (U a)) {q : E × P}
    (hq : ∀ a, (π a q.1, q.2) ∈ U a) :
    fibreDeriv (productMap i π g) q =
      blockMap i π fun a ↦ fibreDeriv (g a) (π a q.1, q.2) := by
  refine (HasFDerivAt.fun_sum fun a _ ↦ (i a).hasFDerivAt.comp q.1
    (((hg a).hasFDerivAt (hq a)).comp (f := π a) q.1 (π a).hasFDerivAt)).fderiv.trans ?_
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ext x
  simp [conjMap]

omit h in
/-- The jet of a product is the product of the jets. -/
theorem fibreJet_productMap (hU : ∀ a, IsOpen (U a))
    (hg : ∀ a, IsSmoothAlongFibres (g a) (U a)) {q : E × P} (hq : ∀ a, (π a q.1, q.2) ∈ U a) :
    fibreJet (productMap i π g) q = blockJet i π fun a ↦ fibreJet (g a) (π a q.1, q.2) := by
  refine Prod.ext rfl (Prod.ext (fibreDeriv_productMap hg hq) ?_)
  refine (eventuallyEq_slice_of_eqOn (isOpen_setOf_proj_mem hU)
    (fun z hz ↦ fibreDeriv_productMap hg hz) hq).fderiv_eq.trans ?_
  refine (HasFDerivAt.fun_sum fun a _ ↦ (conjMap i π a).hasFDerivAt.comp q.1
    ((((hg a).fibreDeriv (hU a)).hasFDerivAt (hq a)).comp (f := π a) q.1
      (π a).hasFDerivAt)).fderiv.trans ?_
  exact Finset.sum_congr rfl fun a _ ↦ rfl

/-- The projected equation of a product jet is taken piece by piece. -/
theorem eqMap_blockJet (hQ : IsSpectralRetraction O Q)
    (hQ' : ∀ a, IsSpectralRetraction (O' a) (Q' a))
    {J : ∀ a, F a × (F a →L[ℝ] F a) × (F a →L[ℝ] F a →L[ℝ] F a)}
    (hJ : (blockJet i π J).2.1 ∈ O) (hJ' : ∀ a, (J a).2.1 ∈ O' a) :
    eqMap Q (blockJet i π J) = ∑ a, i a (eqMap (Q' a) (J a)) := by
  show Q (blockMap i π fun a ↦ (J a).2.1) (∑ a, i a (J a).1) = _
  rw [h.retraction_blockMap hQ hQ' hJ hJ', map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ h.blockMap_incl _ a _

/-- The equation of a product vanishes exactly when the equations of the pieces do. -/
theorem sum_incl_eq_zero_iff (y : ∀ a, F a) : ∑ a, i a (y a) = 0 ↔ ∀ a, y a = 0 := by
  refine ⟨fun he a ↦ ?_, fun hy ↦ by simp [hy]⟩
  have := congrArg (π a) he
  rwa [map_sum, map_zero, Finset.sum_eq_single a, h.proj_incl] at this
  · exact fun b _ hb ↦ h.proj_incl_of_ne a b (Ne.symm hb) _
  · simp

/-- The projected equation of a product is taken piece by piece. -/
theorem eqMap_productMap (hQ : IsSpectralRetraction O Q)
    (hQ' : ∀ a, IsSpectralRetraction (O' a) (Q' a)) (hU : ∀ a, IsOpen (U a))
    (hg : ∀ a, IsSmoothAlongFibres (g a) (U a)) {q : E × P} (hq : ∀ a, (π a q.1, q.2) ∈ U a)
    (hqO : fibreDeriv (productMap i π g) q ∈ O)
    (hqO' : ∀ a, fibreDeriv (g a) (π a q.1, q.2) ∈ O' a) :
    eqMap Q (fibreJet (productMap i π g) q) =
      ∑ a, i a (eqMap (Q' a) (fibreJet (g a) (π a q.1, q.2))) := by
  rw [fibreJet_productMap hU hg hq]
  refine h.eqMap_blockJet hQ hQ' ?_ hqO'
  rw [fibreDeriv_productMap hg hq] at hqO
  exact hqO

/-- The completed derivative of the equation of a product is taken piece by piece. -/
theorem eqFrame_productMap (hQ : IsSpectralRetraction O Q)
    (hQ' : ∀ a, IsSpectralRetraction (O' a) (Q' a)) (hU : ∀ a, IsOpen (U a))
    (hg : ∀ a, IsSmoothAlongFibres (g a) (U a)) {q : E × P} (hq : ∀ a, (π a q.1, q.2) ∈ U a)
    (hqO : fibreDeriv (productMap i π g) q ∈ O)
    (hqO' : ∀ a, fibreDeriv (g a) (π a q.1, q.2) ∈ O' a) :
    eqFrame Q (fibreJet (productMap i π g) q) =
      blockMap i π fun a ↦ eqFrame (Q' a) (fibreJet (g a) (π a q.1, q.2)) := by
  have hs : IsSmoothAlongFibres (productMap i π g) {z : E × P | ∀ a, (π a z.1, z.2) ∈ U a} :=
    isSmoothAlongFibres_productMap hU hg
  have hW : IsOpen {z : E × P | ∀ a, (π a z.1, z.2) ∈ U a} := isOpen_setOf_proj_mem hU
  -- the neighbourhood on which all pieces stay in the domains
  let W : Set (E × P) := ({z : E × P | ∀ a, (π a z.1, z.2) ∈ U a} ∩
    fibreDeriv (productMap i π g) ⁻¹' O) ∩
      {z : E × P | ∀ a, (π a z.1, z.2) ∈ U a ∩ fibreDeriv (g a) ⁻¹' O' a}
  have hWo : IsOpen W := ((hs.fibreDeriv hW).continuousOn.isOpen_inter_preimage hW hQ.isOpen).inter
    (isOpen_setOf_proj_mem fun a ↦
      ((hg a).fibreDeriv (hU a)).continuousOn.isOpen_inter_preimage (hU a) (hQ' a).isOpen)
  have hqW : q ∈ W := ⟨⟨hq, hqO⟩, fun a ↦ ⟨hq a, hqO' a⟩⟩
  have heq : EqOn (fun z ↦ eqMap Q (fibreJet (productMap i π g) z))
      (productMap i π fun a z ↦ eqMap (Q' a) (fibreJet (g a) z)) W := fun z hz ↦
    h.eqMap_productMap hQ hQ' hU hg hz.1.1 hz.1.2 fun a ↦ (hz.2 a).2
  have hd₁ := hasFDerivAt_eqMap hQ.isOpen hQ.contDiffOn hW hs hq hqO
  have hd₂ : HasFDerivAt (fun e ↦ productMap i π (fun a z ↦ eqMap (Q' a) (fibreJet (g a) z))
      (e, q.2)) (blockMap i π fun a ↦ eqDeriv (Q' a) (fibreJet (g a) (π a q.1, q.2))) q.1 := by
    refine (HasFDerivAt.fun_sum fun a _ ↦ (i a).hasFDerivAt.comp q.1
      ((hasFDerivAt_eqMap (hQ' a).isOpen (hQ' a).contDiffOn (hU a) (hg a) (hq a)
        (hqO' a)).comp (f := π a) q.1 (π a).hasFDerivAt)).congr_fderiv ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ext x
    simp [conjMap]
  have hD : eqDeriv Q (fibreJet (productMap i π g) q) =
      blockMap i π fun a ↦ eqDeriv (Q' a) (fibreJet (g a) (π a q.1, q.2)) :=
    hd₁.unique ((eventuallyEq_slice_of_eqOn hWo heq hqW).hasFDerivAt_iff.2 hd₂)
  show eqDeriv Q _ + (1 - Q (fibreDeriv (productMap i π g) q)) = _
  rw [hD, fibreDeriv_productMap hg hq, h.retraction_blockMap hQ hQ'
    (fibreDeriv_productMap hg hq ▸ hqO) hqO']
  refine h.ext_proj fun a x ↦ ?_
  simp only [add_apply, sub_apply, one_apply_eq_self, map_add, map_sub, h.proj_blockMap]
  rfl

/-- The projection onto the tangent space of a product is taken piece by piece. -/
theorem eqProj_productMap (hQ : IsSpectralRetraction O Q)
    (hQ' : ∀ a, IsSpectralRetraction (O' a) (Q' a)) (hU : ∀ a, IsOpen (U a))
    (hg : ∀ a, IsSmoothAlongFibres (g a) (U a)) {q : E × P} (hq : ∀ a, (π a q.1, q.2) ∈ U a)
    (hqO : fibreDeriv (productMap i π g) q ∈ O)
    (hqO' : ∀ a, fibreDeriv (g a) (π a q.1, q.2) ∈ O' a)
    (hu : ∀ a, IsUnit (eqFrame (Q' a) (fibreJet (g a) (π a q.1, q.2)))) :
    eqProj Q (fibreJet (productMap i π g) q) =
      blockMap i π fun a ↦ eqProj (Q' a) (fibreJet (g a) (π a q.1, q.2)) := by
  have hQd : Q (fibreDeriv (productMap i π g) q) =
      blockMap i π fun a ↦ Q' a (fibreDeriv (g a) (π a q.1, q.2)) := by
    rw [fibreDeriv_productMap hg hq]
    exact h.retraction_blockMap hQ hQ' (fibreDeriv_productMap hg hq ▸ hqO) hqO'
  show Ring.inverse _ * (1 - Q (fibreDeriv (productMap i π g) q)) = _
  rw [h.eqFrame_productMap hQ hQ' hU hg hq hqO hqO', h.inverse_blockMap hu, hQd]
  refine h.ext_proj fun a x ↦ ?_
  show π a (blockMap i π (fun a ↦ Ring.inverse (eqFrame (Q' a) (fibreJet (g a) (π a q.1, q.2))))
    (x - blockMap i π (fun a ↦ Q' a (fibreDeriv (g a) (π a q.1, q.2))) x)) = _
  rw [h.proj_blockMap, map_sub, h.proj_blockMap, h.proj_blockMap]
  rfl

end Retraction

end IsSplitting

end CobordismSingularities.Product
