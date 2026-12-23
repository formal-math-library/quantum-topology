/-
Standard forms and Connes fusions over tensor products of algebras.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Reassociation
import Canon.Lemmas.VonNeumann.ConnesFusion.PullMiddle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.StandardCone
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.CanonicalUnitary

/-!
# Fusion over a tensor product of algebras

Let an algebra be identified with the spatial tensor product of two others. A standard form of it
can be taken to be the tensor product of standard forms of the two, with the tensor products of
vectors of the cones in its cone; canonical unitaries over tensor products of isomorphisms are
then tensor products of canonical unitaries. Tensor products of bounded
vectors are then bounded vectors, and their fusions with tensor vectors have dense span, which is
how operators out of such a fusion are compared.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isTensorStandard`,
  `FieldTheoryResults.ConformalNets.exists_isTensorStandard_on`: tensor products of standard forms.
* `FieldTheoryResults.ConformalNets.IsTensorStandard.canonicalUnitary_apply`: canonical unitaries.
* `FieldTheoryResults.ConformalNets.IsTensorSplit`: splittings compatible with both actions, with which
  bounded vectors and fusions over tensor products are compared.
* `FieldTheoryResults.ConformalNets.exists_tensor_boundedVector`: tensor products of bounded vectors.
* `FieldTheoryResults.ConformalNets.ext_tmul_tensor`: operators out of such a fusion.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor VonNeumannAlgebra.StandardForm

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- The tensor product of two unitaries is a unitary. -/
theorem exists_unitary_eq_map {H K H' K' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] (a : H ≃ₗᵢ[ℂ] H') (b : K ≃ₗᵢ[ℂ] K') :
    ∃ m : HilbertTensor H K ≃ₗᵢ[ℂ] HilbertTensor H' K', ∀ t,
      m t = map (a.toContinuousLinearEquiv : H →L[ℂ] H')
        (b.toContinuousLinearEquiv : K →L[ℂ] K') t := by
  obtain ⟨m, hm⟩ := exists_tensorUnitary a b
  have h : m.toLinearIsometry.toContinuousLinearMap =
      map (a.toContinuousLinearEquiv : H →L[ℂ] H') (b.toContinuousLinearEquiv : K →L[ℂ] K') := by
    refine HilbertTensor.ext fun x y => ?_
    rw [map_tensorVector]
    exact hm x y
  refine ⟨m, fun t => ?_⟩
  rw [← h]
  rfl

variable {M M' M₁ M₂ N N' N₁ N₁' N₂ N₂' P P₁ P₂ : VonNeumannAlgCat.{0}}
  {e : NormalStarAlgHom N.alg (spatialTensor N₁.alg N₂.alg)}
  {S₁ : StandardForm N₁.alg} {S₂ : StandardForm N₂.alg} {S : StandardForm N.alg}
  {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}

/-- `w` reads the standard form `S` of an algebra identified by `e` with a tensor product as the
tensor product of `S₁` and `S₂`, compatibly with both actions and with the cones. -/
def IsTensorStandard (e : NormalStarAlgHom N.alg (spatialTensor N₁.alg N₂.alg))
    (w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space) : Prop :=
  (∀ z x, e z = leftFactor _ x →
    (∀ v, w (S.rep z v) = leftAmp (S₁.rep x) (w v)) ∧
      ∀ v, w ((S.right z).unop v) = leftAmp (S₁.right x).unop (w v)) ∧
  (∀ z y, e z = rightFactor _ y →
    (∀ v, w (S.rep z v) = rightAmp (S₂.rep y) (w v)) ∧
      ∀ v, w ((S.right z).unop v) = rightAmp (S₂.right y).unop (w v)) ∧
  ∀ v ∈ S₁.cone, ∀ u ∈ S₂.cone, w.symm (tensorVector v u) ∈ S.cone

/-- `w` splits the standard form `S` of an algebra identified by `e` with a tensor product into
`S₁` and `S₂`, compatibly with both actions; the cones play no part. -/
def IsTensorSplit (e : NormalStarAlgHom N.alg (spatialTensor N₁.alg N₂.alg))
    (w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space) : Prop :=
  (∀ z x, e z = leftFactor _ x →
    (∀ v, w (S.rep z v) = leftAmp (S₁.rep x) (w v)) ∧
      ∀ v, w ((S.right z).unop v) = leftAmp (S₁.right x).unop (w v)) ∧
  ∀ z y, e z = rightFactor _ y →
    (∀ v, w (S.rep z v) = rightAmp (S₂.rep y) (w v)) ∧
      ∀ v, w ((S.right z).unop v) = rightAmp (S₂.right y).unop (w v)

/-- A tensor product of standard forms splits compatibly with both actions. -/
theorem IsTensorStandard.isTensorSplit (hw : IsTensorStandard e w) : IsTensorSplit e w :=
  ⟨hw.1, hw.2.1⟩

/-- Standard forms of algebras on separable spaces give one of an algebra identified with their
tensor product that is their tensor product. -/
theorem exists_isTensorStandard [TopologicalSpace.SeparableSpace N₁.space]
    [TopologicalSpace.SeparableSpace N₂.space]
    (e : NormalStarAlgHom N.alg (spatialTensor N₁.alg N₂.alg))
    (he : Function.Bijective e.toStarAlgHom) (S₁ : StandardForm N₁.alg)
    (S₂ : StandardForm N₂.alg) :
    ∃ (S : StandardForm N.alg) (w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space),
      IsTensorStandard e w := by
  obtain ⟨T, q, hl, hr, hl', hr', hc⟩ := exists_standardForm_tensor_cone S₁ S₂
  refine ⟨T.pullback e he, q, fun z x hz => ⟨fun v => ?_, fun v => ?_⟩,
    fun z y hz => ⟨fun v => ?_, fun v => ?_⟩, hc⟩
  · exact (congrArg (fun t => q (T.rep t v)) hz).trans (hl x v)
  · exact (congrArg (fun t => q ((T.right t).unop v)) hz).trans (hl' x v)
  · exact (congrArg (fun t => q (T.rep t v)) hz).trans (hr y v)
  · exact (congrArg (fun t => q ((T.right t).unop v)) hz).trans (hr' y v)

variable {e' : NormalStarAlgHom N'.alg (spatialTensor N₁'.alg N₂'.alg)}
  {S₁' : StandardForm N₁'.alg} {S₂' : StandardForm N₂'.alg} {S' : StandardForm N'.alg}
  {w' : S'.space ≃ₗᵢ[ℂ] HilbertTensor S₁'.space S₂'.space}

/-- A unitary that is the tensor product of two canonical unitaries intertwines both actions
over the tensor product of the two isomorphisms. -/
theorem IsTensorStandard.map_rep_right (he : Function.Bijective e.toStarAlgHom)
    (hw : IsTensorStandard e w) (hw' : IsTensorStandard e' w')
    {σ₁ : NormalStarAlgHom N₁.alg N₁'.alg} {σ₂ : NormalStarAlgHom N₂.alg N₂'.alg}
    {Φ : NormalStarAlgHom N.alg N'.alg} (hΦ : IsTensorMap e e' σ₁ σ₂ Φ)
    {W₁ : S₁.space ≃ₗᵢ[ℂ] S₁'.space} (h₁ : IsCanonicalUnitary S₁ S₁' σ₁ W₁)
    {W₂ : S₂.space ≃ₗᵢ[ℂ] S₂'.space} (h₂ : IsCanonicalUnitary S₂ S₂' σ₂ W₂)
    (u : S.space ≃ₗᵢ[ℂ] S'.space)
    (hu : ∀ v, w' (u v) = map (W₁.toContinuousLinearEquiv : S₁.space →L[ℂ] S₁'.space)
      (W₂.toContinuousLinearEquiv : S₂.space →L[ℂ] S₂'.space) (w v)) :
    (∀ x v, u (S.rep x v) = S'.rep (Φ x) (u v)) ∧
      ∀ x v, u ((S.right x).unop v) = (S'.right (Φ x)).unop (u v) := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hforth : ∀ z, e (ι z) = z := fun z => congrArg (fun f => f z) hι'
  have hback : ∀ z, ι (e z) = z := fun z => congrArg (fun f => f z) hι
  -- both unitaries intertwine both actions of the two factors
  have hl₁ : ∀ x v, u (S.rep (ι (leftFactor _ x)) v) =
      S'.rep (Φ (ι (leftFactor _ x))) (u v) := fun x v => w'.injective <| by
    rw [hu, (hw.1 _ x (hforth _)).1, (hw'.1 _ _ (hΦ.1 _ x (hforth _))).1, hu]
    exact DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (h₁.1 x))) (w v)
  have hl₂ : ∀ y v, u (S.rep (ι (rightFactor _ y)) v) =
      S'.rep (Φ (ι (rightFactor _ y))) (u v) := fun y v => w'.injective <| by
    rw [hu, (hw.2.1 _ y (hforth _)).1, (hw'.2.1 _ _ (hΦ.2 _ y (hforth _))).1, hu]
    exact DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (h₂.1 y))) (w v)
  have hr₁ : ∀ x v, u ((S.right (ι (leftFactor _ x))).unop v) =
      (S'.right (Φ (ι (leftFactor _ x)))).unop (u v) := fun x v => w'.injective <| by
    rw [hu, (hw.1 _ x (hforth _)).2, (hw'.1 _ _ (hΦ.1 _ x (hforth _))).2, hu]
    exact DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (h₁.right x))) (w v)
  have hr₂ : ∀ y v, u ((S.right (ι (rightFactor _ y))).unop v) =
      (S'.right (Φ (ι (rightFactor _ y)))).unop (u v) := fun y v => w'.injective <| by
    rw [hu, (hw.2.1 _ y (hforth _)).2, (hw'.2.1 _ _ (hΦ.2 _ y (hforth _))).2, hu]
    exact DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (h₂.right y))) (w v)
  obtain ⟨hul, hur⟩ := (S.toBimodule.restrict ι ι).intertwines_of_factors
    (S'.toBimodule.restrict (Φ.comp ι) (Φ.comp ι)) u hl₁ hl₂ hr₁ hr₂
  refine ⟨fun x v => ?_, fun x v => ?_⟩
  · have h' := hul (e x) v
    change u (S.rep (ι (e x)) v) = S'.rep (Φ (ι (e x))) (u v) at h'
    rwa [hback] at h'
  · have h' := hur (e x) v
    change u ((S.right (ι (e x))).unop v) = (S'.right (Φ (ι (e x)))).unop (u v) at h'
    rwa [hback] at h'

/-- **The canonical unitary over a tensor product of isomorphisms is the tensor product of the
canonical unitaries.** -/
theorem IsTensorStandard.canonicalUnitary_apply (he : Function.Bijective e.toStarAlgHom)
    (hw : IsTensorStandard e w) (hw' : IsTensorStandard e' w')
    {σ₁ : NormalStarAlgHom N₁.alg N₁'.alg} {σ₂ : NormalStarAlgHom N₂.alg N₂'.alg}
    {Φ : NormalStarAlgHom N.alg N'.alg} (hΦ : IsTensorMap e e' σ₁ σ₂ Φ)
    {W₁ : S₁.space ≃ₗᵢ[ℂ] S₁'.space} (h₁ : IsCanonicalUnitary S₁ S₁' σ₁ W₁)
    {W₂ : S₂.space ≃ₗᵢ[ℂ] S₂'.space} (h₂ : IsCanonicalUnitary S₂ S₂' σ₂ W₂)
    {W : S.space ≃ₗᵢ[ℂ] S'.space} (h : IsCanonicalUnitary S S' Φ W) (v : S.space) :
    w' (W v) = map (W₁.toContinuousLinearEquiv : S₁.space →L[ℂ] S₁'.space)
      (W₂.toContinuousLinearEquiv : S₂.space →L[ℂ] S₂'.space) (w v) := by
  obtain ⟨m, hm⟩ := exists_unitary_eq_map W₁ W₂
  let u : S.space ≃ₗᵢ[ℂ] S'.space := (w.trans m).trans w'.symm
  have hu : ∀ v, w' (u v) = map (W₁.toContinuousLinearEquiv : S₁.space →L[ℂ] S₁'.space)
      (W₂.toContinuousLinearEquiv : S₂.space →L[ℂ] S₂'.space) (w v) :=
    fun v => (w'.apply_symm_apply _).trans (hm _)
  obtain ⟨hul, hur⟩ := hw.map_rep_right he hw' hΦ h₁ h₂ u hu
  have hl : ∀ x v, W.symm (u (S.rep x v)) = S.rep x (W.symm (u v)) := fun x v => W.injective <| by
    rw [W.apply_symm_apply, hul, h.1, W.apply_symm_apply]
  have hr : ∀ x v, W.symm (u ((S.right x).unop v)) = (S.right x).unop (W.symm (u v)) :=
    fun x v => W.injective <| by
      rw [W.apply_symm_apply, hur, h.right, W.apply_symm_apply]
  have hd : Dense (Submodule.span ℂ (w.symm '' Set.image2 tensorVector S₁.cone S₂.cone) :
      Set S.space) := by
    rw [show Submodule.span ℂ (w.symm '' Set.image2 tensorVector S₁.cone S₂.cone) =
      (Submodule.span ℂ (Set.image2 tensorVector S₁.cone S₂.cone)).map
        (w.symm.toLinearEquiv : HilbertTensor S₁.space S₂.space →ₗ[ℂ] S.space) from
      (Submodule.map_span _ _).symm]
    exact w.symm.surjective.denseRange.dense_image w.symm.continuous
      (dense_span_of_dense S₁.dense_span_cone S₂.dense_span_cone)
  have hfix : u v = W v := W.symm.injective <| by
    rw [W.symm_apply_apply]
    refine standardForm_eq_self_of_mapsTo S (u.trans W.symm) hl hr (Set.image_subset_iff.2 ?_) hd
      ?_ v
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hw.2.2 a ha b hb
    · rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      refine (h.2 _).2 ?_
      show W (W.symm (u (w.symm (tensorVector a b)))) ∈ S'.cone
      rw [W.apply_symm_apply]
      show w'.symm (m (w (w.symm (tensorVector a b)))) ∈ S'.cone
      rw [w.apply_symm_apply, hm, map_tensorVector]
      exact hw'.2.2 _ ((h₁.2 a).1 ha) _ ((h₂.2 b).1 hb)
  rw [← hfix, hu]

/-- Every standard form of an algebra identified with a tensor product of two on separable
spaces is the tensor product of standard forms of the two. -/
theorem exists_isTensorStandard_on [TopologicalSpace.SeparableSpace N₁.space]
    [TopologicalSpace.SeparableSpace N₂.space] (he : Function.Bijective e.toStarAlgHom)
    (S₁ : StandardForm N₁.alg) (S₂ : StandardForm N₂.alg) (S : StandardForm N.alg) :
    ∃ w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space, IsTensorStandard e w := by
  obtain ⟨T, q, hq⟩ := exists_isTensorStandard e he S₁ S₂
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary S T (NormalStarAlgHom.id N.alg) Function.bijective_id
  refine ⟨W.trans q, fun z x hz => ⟨fun v => ?_, fun v => ?_⟩,
    fun z y hz => ⟨fun v => ?_, fun v => ?_⟩, fun v hv u hu => (hW.2 _).2 ?_⟩
  · exact (congrArg q (hW.1 z v)).trans ((hq.1 z x hz).1 _)
  · exact (congrArg q (hW.right z v)).trans ((hq.1 z x hz).2 _)
  · exact (congrArg q (hW.1 z v)).trans ((hq.2.1 z y hz).1 _)
  · exact (congrArg q (hW.right z v)).trans ((hq.2.1 z y hz).2 _)
  · show W (W.symm (q.symm (tensorVector v u))) ∈ T.cone
    rw [W.apply_symm_apply]
    exact hq.2.2 v hv u hu

variable {X₁ : Bimodule M₁.alg N₁.alg} {X₂ : Bimodule M₂.alg N₂.alg} {X : Bimodule M.alg N.alg}
  {U : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space}

/-- The tensor product of two bounded vectors, as a bounded vector. -/
theorem exists_tensor_boundedVector (he : Function.Bijective e.toStarAlgHom)
    (hw : IsTensorSplit e w)
    (hU₁ : ∀ z x, e z = leftFactor _ x → ∀ v,
      U ((X.right z).unop v) = leftAmp (X₁.right x).unop (U v))
    (hU₂ : ∀ z y, e z = rightFactor _ y → ∀ v,
      U ((X.right z).unop v) = rightAmp (X₂.right y).unop (U v))
    (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂) :
    ∃ ξ : S.boundedVectors X, ∀ v, U (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v) := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hforth : ∀ z, e (ι z) = z := fun z => congrArg (fun f => f z) hι'
  have hιb : Function.Bijective ι.toStarAlgHom := Function.bijective_iff_has_inverse.2
    ⟨e, hforth, fun z => congrArg (fun f => f z) hι⟩
  have hmem := RelativeTensorProduct.tensor_mem_boundedVectors (S₁ := S₁) (S₂ := S₂)
    (S := S.pullback ι hιb) (X₁ := X₁) (X₂ := X₂)
    (X := X.restrict (NormalStarAlgHom.id _) ι) w
    (fun y v => (hw.1 _ y (hforth _)).2 v) (fun y v => (hw.2 _ y (hforth _)).2 v) U
    (fun y v => hU₁ _ y (hforth _) v) (fun y v => hU₂ _ y (hforth _) v) ξ₁ ξ₂
  let q : S.space →L[ℂ] X.space := tensorConj w U ξ₁.1 ξ₂.1
  refine ⟨⟨q, mem_boundedVectors.2 fun z => ?_⟩, fun v => apply_tensorConj w U ξ₁.1 ξ₂.1 v⟩
  have h := mem_boundedVectors.1 hmem (e z)
  change _ ∘L (S.right (ι (e z))).unop = (X.right (ι (e z))).unop ∘L _ at h
  rwa [show ι (e z) = z from congrArg (fun f => f z) hι] at h

variable {Y₁ : Bimodule N₁.alg P₁.alg} {Y₂ : Bimodule N₂.alg P₂.alg} {Y : Bimodule N.alg P.alg}
  {V : Y.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space}

/-- Two operators out of a fusion over a tensor product of algebras are equal when they agree on
the vectors `(ξ₁ ⊗ ξ₂) ⊠ (η₁ ⊗ η₂)`. -/
theorem ext_tmul_tensor (he : Function.Bijective e.toStarAlgHom) (hw : IsTensorSplit e w)
    (hU₁ : ∀ z x, e z = leftFactor _ x → ∀ v,
      U ((X.right z).unop v) = leftAmp (X₁.right x).unop (U v))
    (hU₂ : ∀ z y, e z = rightFactor _ y → ∀ v,
      U ((X.right z).unop v) = rightAmp (X₂.right y).unop (U v))
    (R : RelativeTensorProduct S X Y) {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {T T' : R.toBimodule.space →L[ℂ] Z}
    (h : ∀ (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂) (ξ : S.boundedVectors X) η₁ η₂,
      (∀ v, U (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
        T (R.tmul ξ (V.symm (tensorVector η₁ η₂))) =
          T' (R.tmul ξ (V.symm (tensorVector η₁ η₂)))) : T = T' := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hιb : Function.Bijective ι.toStarAlgHom := Function.bijective_iff_has_inverse.2
    ⟨e, fun z => congrArg (fun f => f z) hι', fun z => congrArg (fun f => f z) hι⟩
  let X₀ := X.restrict (NormalStarAlgHom.id _) ι
  let Y₀ := Y.restrict ι (NormalStarAlgHom.id _)
  let F := R.pullMiddle (X' := X₀) (Y' := Y₀) ι hιb (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
    (fun _ _ => rfl)
  choose tb htb using fun p : S₁.boundedVectors X₁ × S₂.boundedVectors X₂ =>
    exists_tensor_boundedVector he hw hU₁ hU₂ p.1 p.2
  let tb' : S₁.boundedVectors X₁ → S₂.boundedVectors X₂ → (S.pullback ι hιb).boundedVectors X₀ :=
    fun ξ₁ ξ₂ => ⟨(tb (ξ₁, ξ₂)).1, mem_boundedVectors.2 fun y =>
      mem_boundedVectors.1 (tb (ξ₁, ξ₂)).2 (ι y)⟩
  have hd := RelativeTensorProduct.dense_span_tensor (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂)
    F w U V tb' (fun ξ₁ ξ₂ v => htb (ξ₁, ξ₂) v)
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨⟨⟨ξ₁, η₁⟩, ⟨ξ₂, η₂⟩⟩, rfl⟩
  exact h ξ₁ ξ₂ (tb (ξ₁, ξ₂)) η₁ η₂ (htb (ξ₁, ξ₂))

end FieldTheoryResults.ConformalNets
