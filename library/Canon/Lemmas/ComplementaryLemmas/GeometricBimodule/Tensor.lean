import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Balanced

/-!
# The tensor product of bimodules over the arc rings

The tensor product `M ⊗ N` over the middle arc ring of two graded bimodules is a graded bimodule,
and a bifunctor.
-/

open CategoryTheory MulOpposite RightGradedModuleCat
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

open Khovanov

variable {k m n : ℕ}

/-- A decomposition into homogeneous parts, carried along a bijection. -/
theorem isInternal_map_equiv {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (e : X ≃ₗ[ℤ] Y)
    {A : ℤ → Submodule ℤ X} (h : DirectSum.IsInternal A) :
    DirectSum.IsInternal fun j => (A j).map e.toLinearMap := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨(iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap e)).2 h.1, ?_⟩
  rw [← Submodule.map_iSup, h.2, Submodule.map_top, LinearEquiv.range]

variable (M : ArcBimodule k m) (N : ArcBimodule m n)

/-- The part of degree `j` of `M ⊗ N`: the sums of tensors of homogeneous elements whose degrees add
up to `j`. -/
def tensorPart (j : ℤ) : Submodule ℤ (BalancedTensor M.actRight N.actLeft) :=
  Submodule.span ℤ {x | ∃ a b, ∃ v ∈ M.grading a, ∃ w ∈ N.grading b, a + b = j ∧
    x = balancedMk M.actRight N.actLeft v w}

variable {M N} in
/-- A tensor of homogeneous elements is homogeneous. -/
theorem balancedMk_mem {a b : ℤ} {v : M.carrier} {w : N.carrier} (hv : v ∈ M.grading a)
    (hw : w ∈ N.grading b) : balancedMk M.actRight N.actLeft v w ∈ tensorPart M N (a + b) :=
  Submodule.subset_span ⟨a, b, v, hv, w, hw, rfl, rfl⟩

/-- The tensor product over the ring of labellings. -/
def labelTensorEquiv : BalancedTensor M.actRight N.actLeft ≃ₗ[ℤ]
    BalancedTensorProduct (KhovanovArc.ArcAlgebra m) (toGraded M).carrier (toGraded N).carrier :=
  balancedEquiv M.actRight N.actLeft (N' := (toGraded N).carrier) (M' := (toGraded M).carrier)
    (LinearEquiv.refl ℤ M.carrier) (LinearEquiv.refl ℤ N.carrier) (fun _ _ => rfl) fun _ _ => rfl

/-- **`M ⊗ N` is the direct sum of its homogeneous parts.** -/
theorem isInternal_tensorPart : DirectSum.IsInternal (tensorPart M N) := by
  have h : DirectSum.IsInternal fun j => AddSubgroup.toIntSubmodule
      (GradedBimodule.tensorDeg (toGraded N) (toGraded M).toRight j) :=
    GradedBimodule.isInternal_tensorDeg (toGraded N) (toGraded M).toRight
  have h' := isInternal_map_equiv (labelTensorEquiv M N).symm h
  refine Eq.mp (congrArg _ (funext fun j => ?_)) h'
  rw [GradedBimodule.tensorDeg, AddSubgroup.toIntSubmodule_closure, Submodule.map_span, tensorPart]
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨a, b, v, hv, w, hw, hab, rfl⟩, rfl⟩
    exact ⟨a, b, v, hv, w, hw, hab, (labelTensorEquiv M N).symm_apply_eq.2 rfl⟩
  · rintro ⟨a, b, v, hv, w, hw, hab, rfl⟩
    exact ⟨_, ⟨a, b, v, hv, w, hw, hab, rfl⟩, (labelTensorEquiv M N).symm_apply_eq.2 rfl⟩

/-- The left action on `M ⊗ N`, through `M`. -/
def tensorActLeft : ArcRing k →ₗ[ℤ] BalancedTensor M.actRight N.actLeft →ₗ[ℤ]
    BalancedTensor M.actRight N.actLeft :=
  (AddMonoidHom.mk' (fun x => balancedLift ((balancedMk M.actRight N.actLeft).comp (M.actLeft x))
    fun v y w => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, M.act_comm, balancedMk_act])
    fun x y => balancedTensor_ext fun v w => by
      simp only [balancedLift_mk, LinearMap.add_apply, LinearMap.comp_apply,
        map_add]).toIntLinearMap

/-- The left action on elementary tensors. -/
theorem tensorActLeft_mk (x : ArcRing k) (v : M.carrier) (w : N.carrier) :
    tensorActLeft M N x (balancedMk M.actRight N.actLeft v w) =
      balancedMk M.actRight N.actLeft (M.actLeft x v) w :=
  rfl

/-- The right action on `M ⊗ N`, through `N`. -/
def tensorActRight : BalancedTensor M.actRight N.actLeft →ₗ[ℤ] ArcRing n →ₗ[ℤ]
    BalancedTensor M.actRight N.actLeft :=
  (AddMonoidHom.mk' (fun y => balancedLift
    ((balancedMk M.actRight N.actLeft).compl₂ (N.actRight.flip y))
    fun v x w => by
      simp only [LinearMap.compl₂_apply, LinearMap.flip_apply]
      rw [balancedMk_act, N.act_comm])
    fun x y => balancedTensor_ext fun v w => by
      simp only [balancedLift_mk, LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.flip_apply,
        map_add]).toIntLinearMap.flip

/-- The right action on elementary tensors. -/
theorem tensorActRight_mk (v : M.carrier) (w : N.carrier) (y : ArcRing n) :
    tensorActRight M N (balancedMk M.actRight N.actLeft v w) y =
      balancedMk M.actRight N.actLeft v (N.actRight w y) :=
  rfl

/-- **The tensor product of two bimodules** over the middle arc ring. -/
def tensor : ArcBimodule k n where
  carrier := BalancedTensor M.actRight N.actLeft
  grading := tensorPart M N
  isInternal := isInternal_tensorPart M N
  actLeft := tensorActLeft M N
  actRight := tensorActRight M N
  actLeft_mul x y := balancedTensor_congr (f := tensorActLeft M N _)
    (g := (tensorActLeft M N x).comp (tensorActLeft M N y)) fun v w => by
      rw [LinearMap.comp_apply]
      simp only [tensorActLeft_mk, M.actLeft_mul]
  actLeft_one := balancedTensor_congr (f := tensorActLeft M N _) (g := LinearMap.id) fun v w => by
    simp only [tensorActLeft_mk, M.actLeft_one, LinearMap.id_apply]
  actRight_mul v x y := balancedTensor_congr (f := (tensorActRight M N).flip _)
    (g := ((tensorActRight M N).flip y).comp ((tensorActRight M N).flip x)) (fun v w => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, tensorActRight_mk, N.actRight_mul]) v
  actRight_one := balancedTensor_congr (f := (tensorActRight M N).flip _) (g := LinearMap.id)
    fun v w => by
      simp only [LinearMap.flip_apply, tensorActRight_mk, N.actRight_one, LinearMap.id_apply]
  act_comm x v y := balancedTensor_congr
    (f := (tensorActLeft M N x).comp ((tensorActRight M N).flip y))
    (g := ((tensorActRight M N).flip y).comp (tensorActLeft M N x)) (fun v w => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, tensorActRight_mk, tensorActLeft_mk]) v
  actLeft_mem i j x v hx hv := by
    refine (Submodule.span_le (p := (tensorPart M N (i + j)).comap (tensorActLeft M N x))).2 ?_ hv
    rintro _ ⟨a, b, v', hv', w', hw', rfl, rfl⟩
    rw [← add_assoc]
    exact balancedMk_mem (M.actLeft_mem i a x v' hx hv') hw'
  actRight_mem i j v y hv hy := by
    refine (Submodule.span_le (p := (tensorPart M N (i + j)).comap
      ((tensorActRight M N).flip y))).2 ?_ hv
    rintro _ ⟨a, b, v', hv', w', hw', rfl, rfl⟩
    rw [add_assoc]
    exact balancedMk_mem hv' (N.actRight_mem b j w' y hw' hy)

/-- The elementary tensors of `M ⊗ N`. -/
def tmul : M.carrier →ₗ[ℤ] N.carrier →ₗ[ℤ] (tensor M N).carrier :=
  balancedMk M.actRight N.actLeft

variable {M N}

/-- An element of the middle ring moves across an elementary tensor. -/
theorem tmul_act (v : M.carrier) (x : ArcRing m) (w : N.carrier) :
    tmul M N (M.actRight v x) w = tmul M N v (N.actLeft x w) :=
  balancedMk_act _ _ v x w

/-- The left action on elementary tensors. -/
theorem actLeft_tmul (x : ArcRing k) (v : M.carrier) (w : N.carrier) :
    (tensor M N).actLeft x (tmul M N v w) = tmul M N (M.actLeft x v) w :=
  rfl

/-- The right action on elementary tensors. -/
theorem actRight_tmul (v : M.carrier) (w : N.carrier) (y : ArcRing n) :
    (tensor M N).actRight (tmul M N v w) y = tmul M N v (N.actRight w y) :=
  rfl

/-- The degrees of a tensor add. -/
theorem tmul_mem {a b : ℤ} {v : M.carrier} {w : N.carrier} (hv : v ∈ M.grading a)
    (hw : w ∈ N.grading b) : tmul M N v w ∈ (tensor M N).grading (a + b) :=
  balancedMk_mem hv hw

/-- Linear maps out of `M ⊗ N` that agree on elementary tensors are equal. -/
theorem tensor_ext {X : Type} [AddCommGroup X] {f g : (tensor M N).carrier →ₗ[ℤ] X}
    (h : ∀ v w, f (tmul M N v w) = g (tmul M N v w)) : f = g :=
  balancedTensor_ext h

/-- Values of linear maps out of `M ⊗ N` that agree on elementary tensors. -/
theorem tensor_congr {X : Type} [AddCommGroup X] {f g : (tensor M N).carrier →ₗ[ℤ] X}
    (h : ∀ v w, f (tmul M N v w) = g (tmul M N v w)) (x : (tensor M N).carrier) : f x = g x :=
  DFunLike.congr_fun (tensor_ext h) x

/-- A map of bimodules out of the tensor product, from a balanced bilinear map that respects the
actions and the degrees. -/
def tensorLift {P : ArcBimodule k n} (f : M.carrier →ₗ[ℤ] N.carrier →ₗ[ℤ] P.carrier)
    (hf : ∀ v x w, f (M.actRight v x) w = f v (N.actLeft x w))
    (hl : ∀ x v w, f (M.actLeft x v) w = P.actLeft x (f v w))
    (hr : ∀ v w y, f v (N.actRight w y) = P.actRight (f v w) y)
    (hg : ∀ a b, ∀ v ∈ M.grading a, ∀ w ∈ N.grading b, f v w ∈ P.grading (a + b)) :
    tensor M N ⟶ P :=
  ⟨balancedLift f hf,
    fun x => balancedTensor_congr (f := (balancedLift f hf).comp (tensorActLeft M N x))
      (g := (P.actLeft x).comp (balancedLift f hf)) fun v w => hl x v w,
    fun v y => balancedTensor_congr
      (f := (balancedLift f hf).comp ((tensorActRight M N).flip y))
      (g := (P.actRight.flip y).comp (balancedLift f hf)) (fun v w => hr v w y) v,
    fun j v hv => by
      refine (Submodule.span_le (p := (P.grading j).comap (balancedLift f hf))).2 ?_ hv
      rintro _ ⟨a, b, v', hv', w', hw', rfl, rfl⟩
      exact hg a b v' hv' w' hw'⟩

/-- Its values on elementary tensors. -/
@[simp]
theorem tensorLift_tmul {P : ArcBimodule k n} (f : M.carrier →ₗ[ℤ] N.carrier →ₗ[ℤ] P.carrier)
    (hf hl hr hg) (v : M.carrier) (w : N.carrier) :
    (tensorLift (P := P) f hf hl hr hg).1 (tmul M N v w) = f v w :=
  rfl

/-- Maps out of the tensor product that agree on elementary tensors are equal. -/
theorem tensor_hom_ext {P : ArcBimodule k n} {f g : tensor M N ⟶ P}
    (h : ∀ v w, f.1 (tmul M N v w) = g.1 (tmul M N v w)) : f = g :=
  Subtype.ext (tensor_ext h)

/-- The tensor product of two maps. -/
def tensorMap {M' : ArcBimodule k m} {N' : ArcBimodule m n} (f : M ⟶ M') (g : N ⟶ N') :
    tensor M N ⟶ tensor M' N' :=
  tensorLift ((tmul M' N').compl₁₂ f.1 g.1)
    (fun v x w => by
      rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, f.2.2.1, g.2.1, tmul_act])
    (fun x v w => by
      rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, f.2.1, actLeft_tmul])
    (fun v w y => by
      rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, g.2.2.1, actRight_tmul])
    fun a b v hv w hw => tmul_mem (f.2.2.2 a v hv) (g.2.2.2 b w hw)

/-- The tensor product of two maps on elementary tensors. -/
@[simp]
theorem tensorMap_tmul {M' : ArcBimodule k m} {N' : ArcBimodule m n} (f : M ⟶ M') (g : N ⟶ N')
    (v : M.carrier) (w : N.carrier) :
    (tensorMap f g).1 (tmul M N v w) = tmul M' N' (f.1 v) (g.1 w) :=
  rfl

/-- The tensor product of two identities. -/
theorem tensorMap_id : tensorMap (𝟙 M) (𝟙 N) = 𝟙 (tensor M N) :=
  tensor_hom_ext fun _ _ => rfl

/-- The tensor product of two composites. -/
theorem tensorMap_comp {M' M'' : ArcBimodule k m} {N' N'' : ArcBimodule m n} (f : M ⟶ M')
    (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    tensorMap (f ≫ f') (g ≫ g') = tensorMap f g ≫ tensorMap f' g' :=
  tensor_hom_ext fun _ _ => rfl

/-- The tensor product of two isomorphisms. -/
def tensorIso {M' : ArcBimodule k m} {N' : ArcBimodule m n} (e : M ≅ M') (f : N ≅ N') :
    tensor M N ≅ tensor M' N' where
  hom := tensorMap e.hom f.hom
  inv := tensorMap e.inv f.inv
  hom_inv_id := by rw [← tensorMap_comp, e.hom_inv_id, f.hom_inv_id, tensorMap_id]
  inv_hom_id := by rw [← tensorMap_comp, e.inv_hom_id, f.inv_hom_id, tensorMap_id]

end ComplementaryLemmas.GeometricBimodule
