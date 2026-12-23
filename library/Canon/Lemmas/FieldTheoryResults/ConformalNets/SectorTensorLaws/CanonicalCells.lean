/-
Canonical unitaries over exchanges, reassociations and removals of scalars.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.TensorStandard
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Exchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.RightUnit

/-!
# Canonical unitaries over the constraints of tensor products

A unitary of standard spaces over an isomorphism of algebras is the canonical one as soon as it
carries a total set of cone vectors into the cone. Since tensor products of cone vectors are cone
vectors, the canonical unitary over an exchange, a reassociation or a removal of scalars is the
exchange, the reassociation or the removal of the tensor products of vectors.

## Main results

* `FieldTheoryResults.ConformalNets.IsCanonicalUnitary.eq_of_mapsTo`: a total set of the cone suffices.
* `FieldTheoryResults.ConformalNets.IsTensorStandard.canonicalUnitary_exchange`,
  `FieldTheoryResults.ConformalNets.IsTensorStandard.canonicalUnitary_reassociation`,
  `FieldTheoryResults.ConformalNets.IsTensorStandard.canonicalUnitary_rightUnit`: the three unitaries.
* `FieldTheoryResults.ConformalNets.exists_coneVector_of_isScalar`: the unit vector of a line.
-/

open TopologicalSpace VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor
  VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {M M' : VonNeumannAlgCat.{0}}

/-- **A unitary over an isomorphism of algebras that carries a total set of the cone into the cone
is the canonical one.** -/
theorem IsCanonicalUnitary.eq_of_mapsTo {S : StandardForm M.alg} {S' : StandardForm M'.alg}
    {σ : NormalStarAlgHom M.alg M'.alg} {W : S.space ≃ₗᵢ[ℂ] S'.space}
    (h : IsCanonicalUnitary S S' σ W) (u : S.space ≃ₗᵢ[ℂ] S'.space)
    (hu : ∀ x v, u (S.rep x v) = S'.rep (σ x) (u v)) {C : Set S.space} (hC : C ⊆ S.cone)
    (hd : Dense (Submodule.span ℂ C : Set S.space)) (huC : ∀ p ∈ C, u p ∈ S'.cone)
    (v : S.space) : u v = W v := by
  have hJ : ∀ w, u (S.J w) = S'.J (u w) := fun w =>
    hd.induction (P := fun w => u (S.J w) = S'.J (u w))
      (fun x hx => Submodule.span_induction (p := fun x _ => u (S.J x) = S'.J (u x))
        (fun p hp => by rw [S.J_of_mem_cone p (hC hp), S'.J_of_mem_cone _ (huC p hp)])
        (by simp only [map_zero]) (fun a b _ _ ha hb => by simp only [map_add, ha, hb])
        (fun c a _ ha => by simp only [map_smulₛₗ, RingHom.id_apply, ha]) hx)
      (isClosed_eq (u.continuous.comp S.J.continuous) (S'.J.continuous.comp u.continuous)) w
  have hr : ∀ x w, u ((S.right x).unop w) = (S'.right (σ x)).unop (u w) := fun x w => by
    rw [S.right_apply, hJ, hu, hJ, S'.right_apply, StarHomClass.map_star σ.toStarAlgHom]
  refine W.symm.injective (Eq.trans ?_ (W.symm_apply_apply v).symm)
  refine standardForm_eq_self_of_mapsTo S (u.trans W.symm) (fun x w => W.injective ?_)
    (fun x w => W.injective ?_) hC hd (fun p hp => (h.2 _).2 ?_) v
  · show W (W.symm (u (S.rep x w))) = W (S.rep x (W.symm (u w)))
    rw [W.apply_symm_apply, h.1, W.apply_symm_apply, hu]
  · show W (W.symm (u ((S.right x).unop w))) = W ((S.right x).unop (W.symm (u w)))
    rw [W.apply_symm_apply, h.right, W.apply_symm_apply, hr]
  · show W (W.symm (u p)) ∈ S'.cone
    rw [W.apply_symm_apply]
    exact huC p hp

/-- Products of the vectors of two total sets are total. -/
theorem dense_span_image_tensorVector {P H K : Type} [NormedAddCommGroup P]
    [InnerProductSpace ℂ P] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (w : P ≃ₗᵢ[ℂ] HilbertTensor H K) {A : Set H} {B : Set K}
    (hA : Dense (Submodule.span ℂ A : Set H)) (hB : Dense (Submodule.span ℂ B : Set K)) :
    Dense (Submodule.span ℂ (w.symm '' Set.image2 tensorVector A B) : Set P) := by
  rw [show Submodule.span ℂ (w.symm '' Set.image2 tensorVector A B) =
    (Submodule.span ℂ (Set.image2 tensorVector A B)).map
      (w.symm.toLinearEquiv : HilbertTensor H K →ₗ[ℂ] P) from (Submodule.map_span _ _).symm]
  exact w.symm.surjective.denseRange.dense_image w.symm.continuous (dense_span_of_dense hA hB)

section Exchange

variable {M₁ M₂ : VonNeumannAlgCat.{0}}
  {e : NormalStarAlgHom M.alg (spatialTensor M₁.alg M₂.alg)}
  {e' : NormalStarAlgHom M'.alg (spatialTensor M₂.alg M₁.alg)}
  {S₁ : StandardForm M₁.alg} {S₂ : StandardForm M₂.alg} {S : StandardForm M.alg}
  {S' : StandardForm M'.alg} {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {w' : S'.space ≃ₗᵢ[ℂ] HilbertTensor S₂.space S₁.space}

/-- **The canonical unitary over an exchange exchanges the vectors.** -/
theorem IsTensorStandard.canonicalUnitary_exchange (he : Function.Bijective e.toStarAlgHom)
    (hw : IsTensorStandard e w) (hw' : IsTensorStandard e' w')
    {Φ : NormalStarAlgHom M.alg M'.alg} (hΦ : IsExchangeMap e e' Φ)
    {W : S.space ≃ₗᵢ[ℂ] S'.space} (hW : IsCanonicalUnitary S S' Φ W) (a : S₁.space)
    (b : S₂.space) : W (w.symm (tensorVector a b)) = w'.symm (tensorVector b a) := by
  obtain ⟨c, hc⟩ := exists_isExchangeOperator (U := w) (U' := w')
  have hc' : ∀ a b, c (w.symm (tensorVector a b)) = w'.symm (tensorVector b a) := fun a b =>
    w'.injective ((hc a b).trans (w'.apply_symm_apply _).symm)
  rw [← hc' a b]
  refine (hW.eq_of_mapsTo c (fun x v => DFunLike.congr_fun (IsExchangeOperator.intertwines
      (π := fun x => S₁.rep x) (θ := fun y => S₂.rep y) he hΦ S.rep S.rep_normal S'.rep
      S'.rep_normal hc
      (fun z v => ⟨fun x h => (hw.1 z x h).1 v, fun y h => (hw.2.1 z y h).1 v⟩)
      (fun z v => ⟨fun y h => (hw'.1 z y h).1 v, fun x h => (hw'.2.1 z x h).1 v⟩) x) v)
    (C := w.symm '' Set.image2 tensorVector S₁.cone S₂.cone) ?_
    (dense_span_image_tensorVector w S₁.dense_span_cone S₂.dense_span_cone) ?_ _).symm
  · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact hw.2.2 x hx y hy
  · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    rw [hc']
    exact hw'.2.2 y hy x hx

end Exchange

section Reassociation

variable {M₁ M₂ M₃ M₁₂ M₂₃ : VonNeumannAlgCat.{0}}
  {e₁₂ : NormalStarAlgHom M₁₂.alg (spatialTensor M₁.alg M₂.alg)}
  {e : NormalStarAlgHom M.alg (spatialTensor M₁₂.alg M₃.alg)}
  {e₂₃ : NormalStarAlgHom M₂₃.alg (spatialTensor M₂.alg M₃.alg)}
  {e' : NormalStarAlgHom M'.alg (spatialTensor M₁.alg M₂₃.alg)}
  {S₁ : StandardForm M₁.alg} {S₂ : StandardForm M₂.alg} {S₃ : StandardForm M₃.alg}
  {S₁₂ : StandardForm M₁₂.alg} {S₂₃ : StandardForm M₂₃.alg} {S : StandardForm M.alg}
  {S' : StandardForm M'.alg} {w₁₂ : S₁₂.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁₂.space S₃.space}
  {w₂₃ : S₂₃.space ≃ₗᵢ[ℂ] HilbertTensor S₂.space S₃.space}
  {w' : S'.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂₃.space}

/-- **The canonical unitary over a reassociation moves the brackets.** -/
theorem IsTensorStandard.canonicalUnitary_reassociation
    (he₁₂ : Function.Bijective e₁₂.toStarAlgHom) (he : Function.Bijective e.toStarAlgHom)
    (he₂₃ : Function.Bijective e₂₃.toStarAlgHom) (hw₁₂ : IsTensorStandard e₁₂ w₁₂)
    (hw : IsTensorStandard e w) (hw₂₃ : IsTensorStandard e₂₃ w₂₃)
    (hw' : IsTensorStandard e' w') {Φ : NormalStarAlgHom M.alg M'.alg}
    (hΦ : IsReassociationMap e₁₂ e e₂₃ e' Φ) {W : S.space ≃ₗᵢ[ℂ] S'.space}
    (hW : IsCanonicalUnitary S S' Φ W) (a : S₁.space) (b : S₂.space) (d : S₃.space) :
    W (w.symm (tensorVector (w₁₂.symm (tensorVector a b)) d)) =
      w'.symm (tensorVector a (w₂₃.symm (tensorVector b d))) := by
  obtain ⟨c, hc⟩ := exists_isReassociationOperator (u := w₁₂) (v := w) (u' := w₂₃) (v' := w')
  have hc' : ∀ a b d, c (w.symm (tensorVector (w₁₂.symm (tensorVector a b)) d)) =
      w'.symm (tensorVector a (w₂₃.symm (tensorVector b d))) := fun a b d =>
    w'.injective ((hc a b d).trans (w'.apply_symm_apply _).symm)
  rw [← hc' a b d]
  refine (hW.eq_of_mapsTo c (fun x v => DFunLike.congr_fun (IsReassociationOperator.intertwines
      (r := fun x => S₁.rep x) (s := fun y => S₂.rep y) (t := fun z => S₃.rep z)
      (fT := fun a => S₁₂.rep a) (fU := fun b => S₂₃.rep b) he₁₂ he he₂₃ hΦ S.rep S.rep_normal
      S'.rep S'.rep_normal hc
      (fun z v => ⟨fun x h => (hw₁₂.1 z x h).1 v, fun y h => (hw₁₂.2.1 z y h).1 v⟩)
      (fun z v => ⟨fun x h => (hw.1 z x h).1 v, fun y h => (hw.2.1 z y h).1 v⟩)
      (fun z v => ⟨fun x h => (hw₂₃.1 z x h).1 v, fun y h => (hw₂₃.2.1 z y h).1 v⟩)
      (fun z v => ⟨fun x h => (hw'.1 z x h).1 v, fun y h => (hw'.2.1 z y h).1 v⟩) x) v)
    (C := w.symm '' Set.image2 tensorVector
      (w₁₂.symm '' Set.image2 tensorVector S₁.cone S₂.cone) S₃.cone) ?_
    (dense_span_image_tensorVector w
      (dense_span_image_tensorVector w₁₂ S₁.dense_span_cone S₂.dense_span_cone)
      S₃.dense_span_cone) ?_ _).symm
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, z, hz, rfl⟩, rfl⟩
    exact hw.2.2 _ (hw₁₂.2.2 x hx y hy) z hz
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, z, hz, rfl⟩, rfl⟩
    rw [hc']
    exact hw'.2.2 x hx _ (hw₂₃.2.2 y hy z hz)

end Reassociation

section Unit

variable {N : VonNeumannAlgCat.{0}} {e : NormalStarAlgHom M.alg (spatialTensor M'.alg N.alg)}
  {S₁ : StandardForm M'.alg} {S₂ : StandardForm N.alg} {S : StandardForm M.alg}
  {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}

/-- **The canonical unitary over a removal of scalars removes the unit vector.** -/
theorem IsTensorStandard.canonicalUnitary_rightUnit
    (hw : IsTensorStandard e w) {o : S₂.space} (ho : o ∈ S₂.cone) (ho' : ‖o‖ = 1)
    (hspan : ∀ v : S₂.space, ∃ a : ℂ, v = a • o) {Φ : NormalStarAlgHom M.alg M'.alg}
    (hΦ : IsRightUnitMap e Φ) {W : S.space ≃ₗᵢ[ℂ] S₁.space}
    (hW : IsCanonicalUnitary S S₁ Φ W) (a : S₁.space) :
    W (w.symm (tensorVector a o)) = a := by
  obtain ⟨c, hc⟩ := exists_isRightUnitOperator (u := w) ho' hspan
  have hline : Dense (Submodule.span ℂ ({o} : Set S₂.space) : Set S₂.space) :=
    dense_univ.mono fun v _ => by
      obtain ⟨r, rfl⟩ := hspan v
      exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  refine (hW.eq_of_mapsTo c (fun x v => DFunLike.congr_fun (IsRightUnitOperator.intertwines
      (π := fun x => S₁.rep x) (θ := fun y => S₂.rep y) (f := fun z => S.rep z) hΦ hspan hc
      (fun z v => ⟨fun x h => (hw.1 z x h).1 v, fun y h => (hw.2.1 z y h).1 v⟩) x) v)
    (C := w.symm '' Set.image2 tensorVector S₁.cone {o}) ?_
    (dense_span_image_tensorVector w S₁.dense_span_cone hline) ?_ _).symm.trans (hc a)
  · rintro _ ⟨_, ⟨x, hx, y, rfl, rfl⟩, rfl⟩
    exact hw.2.2 x hx _ ho
  · rintro _ ⟨_, ⟨x, hx, y, rfl, rfl⟩, rfl⟩
    rw [show c (w.symm (tensorVector x y)) = x from hc x]
    exact hx

/-- **The standard form of an algebra of scalars is a line** spanned by a unit vector of the
cone. -/
theorem exists_coneVector_of_isScalar [SeparableSpace N.space] [Nontrivial N.space]
    (hN : IsScalar N.alg) (S : StandardForm N.alg) :
    ∃ o ∈ S.cone, ‖o‖ = 1 ∧ ∀ v : S.space, ∃ a : ℂ, v = a • o := by
  obtain ⟨ξ, hξ, hξs⟩ := S.exists_isCyclicSeparating
  have hspan : ∀ v : S.space, v ∈ Submodule.span ℂ ({ξ} : Set S.space) := fun v =>
    (Submodule.closed_of_finiteDimensional
      (Submodule.span ℂ ({ξ} : Set S.space))).closure_subset_iff.2
      (by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
        obtain ⟨r, rfl⟩ := hN x
        exact Submodule.mem_span_singleton.2 ⟨r, by simp⟩)
      (hξs.dense v)
  have hne : ξ ≠ 0 := fun h0 => by
    have hz : ∀ v : S.space, v = 0 := fun v => by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hspan v)
      rw [← hr, h0, smul_zero]
    obtain ⟨v, hv⟩ := exists_ne (0 : N.space)
    refine hv ?_
    have h : (1 : N.alg.toStarSubalgebra) = 0 :=
      S.rep_injective (ContinuousLinearMap.ext fun u => (hz _).trans (hz _).symm)
    exact congrArg (fun T : N.alg.toStarSubalgebra => (T : N.space →L[ℂ] N.space) v) h
  refine ⟨((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ, S.smul_mem_cone (inv_nonneg.2 (norm_nonneg _)) hξ, ?_,
    fun v => ?_⟩
  · simp [norm_smul, hne]
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hspan v)
    refine ⟨r * (‖ξ‖ : ℂ), ?_⟩
    rw [smul_smul, mul_assoc, Complex.ofReal_inv,
      mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hne), mul_one]

end Unit

end FieldTheoryResults.ConformalNets
