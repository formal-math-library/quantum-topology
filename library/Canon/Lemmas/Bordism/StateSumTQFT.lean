import Canon.Lemmas.Bordism.OfBraided
import Canon.Lemmas.Bordism.StateSumFunctor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The state sum theory of a commutative Frobenius algebra

Let `A` be a commutative Frobenius algebra over `k`, and let a genus be given for the components
of the two-dimensional bordisms (`BordismB.GenusData`).  The functor `BordismB.stateSumFunctor`
sends a closed one-dimensional manifold to the tensor power of `A` over its components, and a
bordism to the state sum of its cospan of components.  This file makes it a symmetric monoidal
functor, that is a two-dimensional topological quantum field theory: the tensor power over the
components of a disjoint union is the tensor product of the tensor powers, and the tensor power
over the components of the empty manifold is `k`.  The value of the theory on the circle is
`A`, and the pair of pants, the disc and their reverses induce the product, the unit, the
coproduct and the counit of `A`.

## Main definitions

* `BordismB.stateSumCore G k A`: the monoidal structure of the functor `BordismB.stateSumFunctor`.
* `BordismB.stateSumTQFT G k A`: the two-dimensional theory of `A`.
* `BordismB.stateSumCircleEquiv k A`: the identification of the value on the circle with `A`.

## Main results

* `BordismB.reindex_sumAssoc_comp_stateSumTensorEquiv` and the three lemmas after it: the
  comparison maps are compatible with the associativity, commutativity and unit diffeomorphisms
  of the disjoint union.
* `BordismB.stateSumCircleEquiv_comp_stateSumMap_pants` and the three lemmas after it: the state
  sums of the pair of pants, the disc and their reverses are the product, the unit, the
  coproduct and the counit of `A`.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory

noncomputable section

universe u

/-- Two linear maps on the tensor product of two tensor powers are equal if they agree on the
tensor products of two pure tensors. -/
theorem PiTensorProduct.ext_tmul {R : Type*} [CommSemiring R] {ι ι' : Type*} {s : ι → Type*}
    {s' : ι' → Type*} [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)]
    [∀ i, AddCommMonoid (s' i)] [∀ i, Module R (s' i)] {V : Type*} [AddCommMonoid V]
    [Module R V] {f g : (⨂[R] i, s i) ⊗[R] (⨂[R] i, s' i) →ₗ[R] V}
    (h : ∀ a b, f (PiTensorProduct.tprod R a ⊗ₜ[R] PiTensorProduct.tprod R b) =
      g (PiTensorProduct.tprod R a ⊗ₜ[R] PiTensorProduct.tprod R b)) : f = g := by
  ext a b
  exact h a b

namespace BordismB

section Comparison

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  (M N P : ClosedOrientedManifold 1)

/-- The components of a disjoint union of two closed manifolds are the components of the two
summands. -/
def ClosedOrientedManifold.componentsSumEquiv :
    ConnectedComponents (M.sum N).carrier ≃
      ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier :=
  ConnectedComponents.equivSum M.carrier N.carrier

variable {M N} in
/-- The tensor comparison of the state sum theory on pure tensors: the factor at a component of
the disjoint union is the factor at the corresponding component of `M` or of `N`. -/
theorem stateSumTensorEquiv_tmul_tprod (a : ConnectedComponents M.carrier → A)
    (b : ConnectedComponents N.carrier → A) :
    stateSumTensorEquiv k A M N (PiTensorProduct.tprod k a ⊗ₜ[k] PiTensorProduct.tprod k b) =
      PiTensorProduct.tprod k fun c : ConnectedComponents (M.sum N).carrier =>
        Sum.elim a b (ClosedOrientedManifold.componentsSumEquiv M N c) :=
  stateSumTensorEquiv_tprod a b

/-- The inverse of the tensor comparison of the state sum theory: reindex along the bijection
of the components of a disjoint union, then split the tensor power. -/
theorem stateSumTensorEquiv_symm_apply
    (x : ⨂[k] _ : ConnectedComponents (M.sum N).carrier, A) :
    (stateSumTensorEquiv k A M N).symm x =
      (PiTensorProduct.tmulEquiv k A).symm (PiTensorProduct.reindex k (fun _ => A)
        (ClosedOrientedManifold.componentsSumEquiv M N) x) := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  have h : stateSumTensorEquiv k A M N ((PiTensorProduct.tmulEquiv k A).symm
      (PiTensorProduct.reindex k (fun _ => A)
        (ClosedOrientedManifold.componentsSumEquiv M N) x)) =
      PiTensorProduct.reindex k (fun _ => A)
        (ClosedOrientedManifold.componentsSumEquiv M N).symm
        (PiTensorProduct.reindex k (fun _ => A)
          (ClosedOrientedManifold.componentsSumEquiv M N) x) :=
    congrArg _ (LinearEquiv.apply_symm_apply (PiTensorProduct.tmulEquiv k A) _)
  rw [h, ← PiTensorProduct.reindex_symm, LinearEquiv.symm_apply_apply]

/-- The tensor comparisons of the state sum theory are compatible with the associativity
diffeomorphism `(M ⊔ N) ⊔ P ≃ M ⊔ (N ⊔ P)`. -/
theorem reindex_sumAssoc_comp_stateSumTensorEquiv :
    (PiTensorProduct.reindex k (fun _ => A)
          (ClosedOrientedManifold.sumAssoc M N P).toHomeomorph.connectedComponentsEquiv
        ).toLinearMap ∘ₗ
      (stateSumTensorEquiv k A (M.sum N) P).toLinearMap ∘ₗ
        (stateSumTensorEquiv k A M N).toLinearMap.rTensor _ =
    (stateSumTensorEquiv k A M (N.sum P)).toLinearMap ∘ₗ
      (stateSumTensorEquiv k A N P).toLinearMap.lTensor _ ∘ₗ
        (TensorProduct.assoc k _ _ _).toLinearMap := by
  ext a b c
  have h1 : stateSumTensorEquiv k A M N (PiTensorProduct.tprod k a ⊗ₜ[k]
      PiTensorProduct.tprod k b) = PiTensorProduct.tprod k
        fun i : ConnectedComponents (M.sum N).carrier =>
          Sum.elim a b (ConnectedComponents.equivSum M.carrier N.carrier i) :=
    stateSumTensorEquiv_tprod a b
  have h2 : stateSumTensorEquiv k A N P (PiTensorProduct.tprod k b ⊗ₜ[k]
      PiTensorProduct.tprod k c) = PiTensorProduct.tprod k
        fun i : ConnectedComponents (N.sum P).carrier =>
          Sum.elim b c (ConnectedComponents.equivSum N.carrier P.carrier i) :=
    stateSumTensorEquiv_tprod b c
  simp only [LinearMap.compMultilinearMap_apply, TensorProduct.AlgebraTensorModule.curry_apply,
    LinearMap.restrictScalars_self, TensorProduct.curry_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    TensorProduct.assoc_tmul]
  rw [h1, h2, stateSumTensorEquiv_tprod, stateSumTensorEquiv_tprod]
  refine (PiTensorProduct.reindex_tprod _ _).trans ?_
  refine congrArg (PiTensorProduct.tprod k) (funext fun i => ?_)
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe i
  rcases z with x | y | z <;> rfl

/-- The tensor comparisons of the state sum theory are compatible with the commutativity
diffeomorphism `M ⊔ N ≃ N ⊔ M`. -/
theorem reindex_sumComm_comp_stateSumTensorEquiv :
    (PiTensorProduct.reindex k (fun _ => A)
        (ClosedOrientedManifold.sumComm M N).toHomeomorph.connectedComponentsEquiv).toLinearMap ∘ₗ
      (stateSumTensorEquiv k A M N).toLinearMap =
    (stateSumTensorEquiv k A N M).toLinearMap ∘ₗ (TensorProduct.comm k _ _).toLinearMap := by
  ext a b
  simp only [LinearMap.compMultilinearMap_apply, TensorProduct.AlgebraTensorModule.curry_apply,
    LinearMap.restrictScalars_self, TensorProduct.curry_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.comm_tmul]
  rw [stateSumTensorEquiv_tprod, stateSumTensorEquiv_tprod]
  refine (PiTensorProduct.reindex_tprod _ _).trans ?_
  refine congrArg (PiTensorProduct.tprod k) (funext fun i => ?_)
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe i
  rcases z with x | y <;> rfl

/-- The tensor and unit comparisons of the state sum theory are compatible with the left unit
diffeomorphism `∅ ⊔ M ≃ M`. -/
theorem reindex_emptySum_comp_stateSumTensorEquiv :
    (PiTensorProduct.reindex k (fun _ => A)
        (ClosedOrientedManifold.emptySum M).toHomeomorph.connectedComponentsEquiv).toLinearMap ∘ₗ
      (stateSumTensorEquiv k A (ClosedOrientedManifold.empty 1) M).toLinearMap ∘ₗ
        (stateSumUnitEquiv k A).toLinearMap.rTensor _ =
    (TensorProduct.lid k (⨂[k] _ : ConnectedComponents M.carrier, A)).toLinearMap := by
  ext a
  simp only [LinearMap.compMultilinearMap_apply, TensorProduct.AlgebraTensorModule.curry_apply,
    LinearMap.restrictScalars_self, TensorProduct.curry_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    stateSumUnitEquiv_apply, one_smul]
  rw [stateSumTensorEquiv_tprod]
  refine (PiTensorProduct.reindex_tprod _ _).trans ?_
  refine congrArg (PiTensorProduct.tprod k) (funext fun i => ?_)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
  rfl

/-- The tensor and unit comparisons of the state sum theory are compatible with the right unit
diffeomorphism `M ⊔ ∅ ≃ M`. -/
theorem reindex_sumEmpty_comp_stateSumTensorEquiv :
    (PiTensorProduct.reindex k (fun _ => A)
        (ClosedOrientedManifold.sumEmpty M).toHomeomorph.connectedComponentsEquiv).toLinearMap ∘ₗ
      (stateSumTensorEquiv k A M (ClosedOrientedManifold.empty 1)).toLinearMap ∘ₗ
        (stateSumUnitEquiv k A).toLinearMap.lTensor _ =
    (TensorProduct.rid k (⨂[k] _ : ConnectedComponents M.carrier, A)).toLinearMap := by
  ext a
  simp only [LinearMap.compMultilinearMap_apply, TensorProduct.AlgebraTensorModule.curry_apply,
    LinearMap.restrictScalars_self, TensorProduct.curry_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    stateSumUnitEquiv_apply, one_smul]
  rw [stateSumTensorEquiv_tprod]
  refine (PiTensorProduct.reindex_tprod _ _).trans ?_
  refine congrArg (PiTensorProduct.tprod k) (funext fun i => ?_)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
  rfl

end Comparison

section Monoidal

variable (G : GenusData) (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
  [Coalgebra k A] [FrobeniusAlgebra k A]

/-- The unit comparison of the state sum theory: the scalars are the tensor power of `A` over
the components of the empty manifold, which has none. -/
def stateSumUnitIso :
    𝟙_ (ModuleCat.{u} k) ≅ (stateSumFunctor G k A).obj (𝟙_ (ClosedOrientedManifold 1)) :=
  (stateSumUnitEquiv k A).toModuleIso

/-- The tensor comparison of the state sum theory: the tensor product of the tensor powers of
`A` over the components of `M` and of `N` is the tensor power over the components of their
disjoint union. -/
def stateSumTensorIso (M N : ClosedOrientedManifold 1) :
    (stateSumFunctor G k A).obj M ⊗ (stateSumFunctor G k A).obj N ≅
      (stateSumFunctor G k A).obj (M ⊗ N) :=
  (stateSumTensorEquiv k A M N).toModuleIso

/-- The unit comparison of the state sum theory is the map `stateSumUnitEquiv`. -/
theorem stateSumUnitIso_hom :
    (stateSumUnitIso G k A).hom = ModuleCat.ofHom (stateSumUnitEquiv k A).toLinearMap :=
  rfl

/-- The tensor comparison of the state sum theory is the map `stateSumTensorEquiv`. -/
theorem stateSumTensorIso_hom (M N : ClosedOrientedManifold 1) :
    (stateSumTensorIso G k A M N).hom =
      ModuleCat.ofHom (stateSumTensorEquiv k A M N).toLinearMap :=
  rfl

/-- The monoidal structure of the state sum theory. -/
def stateSumCore : (stateSumFunctor G k A).CoreMonoidal where
  εIso := stateSumUnitIso G k A
  μIso M N := stateSumTensorIso G k A M N
  μIso_hom_natural_left {M N} f X := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    change (stateSumFunctor G k A).map (Hom.mk W) ▷ _ ≫ _ =
      _ ≫ (stateSumFunctor G k A).map (Hom.mk (W.sum (cylinder X)))
    rw [stateSumFunctor_map_mk, stateSumFunctor_map_mk, stateSumTensorIso_hom,
      stateSumTensorIso_hom]
    refine ModuleCat.hom_ext ?_
    have h := stateSumMap_sum G k A W (cylinder X)
    rw [stateSumMap_cylinder] at h
    exact h.symm
  μIso_hom_natural_right {M N} X f := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    change _ ◁ (stateSumFunctor G k A).map (Hom.mk W) ≫ _ =
      _ ≫ (stateSumFunctor G k A).map (Hom.mk ((cylinder X).sum W))
    rw [stateSumFunctor_map_mk, stateSumFunctor_map_mk, stateSumTensorIso_hom,
      stateSumTensorIso_hom]
    refine ModuleCat.hom_ext ?_
    have h := stateSumMap_sum G k A (cylinder X) W
    rw [stateSumMap_cylinder] at h
    exact h.symm
  associativity M N P := by
    change _ ≫ _ ≫ (stateSumFunctor G k A).map (Hom.mk (ofDiffeo
      (ClosedOrientedManifold.sumAssoc M N P)
      (ClosedOrientedManifold.preserves_sumAssoc M N P))) = _
    rw [stateSumFunctor_map_mk, stateSumMap_ofDiffeo, stateSumTensorIso_hom,
      stateSumTensorIso_hom, stateSumTensorIso_hom, stateSumTensorIso_hom]
    refine ModuleCat.hom_ext ?_
    exact reindex_sumAssoc_comp_stateSumTensorEquiv M N P
  left_unitality M := by
    change _ = _ ≫ _ ≫ (stateSumFunctor G k A).map (Hom.mk (ofDiffeo
      (ClosedOrientedManifold.emptySum M) (ClosedOrientedManifold.preserves_emptySum M)))
    rw [stateSumFunctor_map_mk, stateSumMap_ofDiffeo, stateSumTensorIso_hom,
      stateSumUnitIso_hom]
    refine ModuleCat.hom_ext ?_
    exact (reindex_emptySum_comp_stateSumTensorEquiv M).symm
  right_unitality M := by
    change _ = _ ≫ _ ≫ (stateSumFunctor G k A).map (Hom.mk (ofDiffeo
      (ClosedOrientedManifold.sumEmpty M) (ClosedOrientedManifold.preserves_sumEmpty M)))
    rw [stateSumFunctor_map_mk, stateSumMap_ofDiffeo, stateSumTensorIso_hom,
      stateSumUnitIso_hom]
    refine ModuleCat.hom_ext ?_
    exact (reindex_sumEmpty_comp_stateSumTensorEquiv M).symm

end Monoidal

/-- The two-dimensional theory of a commutative Frobenius algebra `A`, for a given genus of the
components of the bordisms: it sends a closed one-dimensional manifold `M` to the tensor power
of `A` over the components of `M`, and a bordism `W` to the state sum of its cospan of
components, decorated by the genera. -/
def stateSumTQFT (G : GenusData) (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] : TQFT 1 (ModuleCat.{u} k) :=
  .ofBraided (stateSumFunctor G k A)
    { (stateSumCore G k A).toMonoidal with
      braided := fun M N => by
        change (stateSumTensorIso G k A M N).hom ≫ (stateSumFunctor G k A).map (Hom.mk (ofDiffeo
          (ClosedOrientedManifold.sumComm M N) (ClosedOrientedManifold.preserves_sumComm M N))) =
            _ ≫ (stateSumTensorIso G k A N M).hom
        rw [stateSumFunctor_map_mk, stateSumMap_ofDiffeo, stateSumTensorIso_hom,
          stateSumTensorIso_hom]
        refine ModuleCat.hom_ext ?_
        exact reindex_sumComm_comp_stateSumTensorEquiv M N }

/-- The comparison of the state sum theory from its value on the empty manifold to the ground
ring is the inverse of its unit isomorphism. -/
theorem η_stateSumTQFT (G : GenusData) (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] :
    Functor.OplaxMonoidal.η (stateSumTQFT G k A).toFunctor = (stateSumUnitIso G k A).inv :=
  TQFT.η_ofBraided _ _

/-- The comparison of the state sum theory from its value on a disjoint union to the tensor
product of its values is the inverse of its tensor isomorphism. -/
theorem δ_stateSumTQFT (G : GenusData) (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] (M N : ClosedOrientedManifold 1) :
    Functor.OplaxMonoidal.δ (stateSumTQFT G k A).toFunctor M N =
      (stateSumTensorIso G k A M N).inv :=
  TQFT.δ_ofBraided _ _ _ _

section Circle

variable (G : GenusData) (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- The value of the state sum theory on the circle is `A`: the tensor power of `A` over the
one component of the circle. -/
def stateSumCircleEquiv : (⨂[k] _ : ConnectedComponents circle.carrier, A) ≃ₗ[k] A :=
  haveI := connectedSpace_circle
  PiTensorProduct.subsingletonEquiv (ConnectedComponents.mk (1 : Circle))

variable {k A}

/-- The identification of the value on the circle with `A` sends a pure tensor to its one
factor. -/
theorem stateSumCircleEquiv_tprod (a : ConnectedComponents circle.carrier → A)
    (c : ConnectedComponents circle.carrier) :
    stateSumCircleEquiv k A (PiTensorProduct.tprod k a) = a c := by
  have := connectedSpace_circle
  rw [Subsingleton.elim c (ConnectedComponents.mk (1 : Circle))]
  exact PiTensorProduct.subsingletonEquiv_apply_tprod _ a

variable (k A) [Coalgebra k A] [FrobeniusAlgebra k A]

/-- The state sum of the pair of pants is the product of `A`. -/
theorem stateSumCircleEquiv_comp_stateSumMap_pants :
    (stateSumCircleEquiv k A).toLinearMap ∘ₗ stateSumMap G k A pants ∘ₗ
        (stateSumTensorEquiv k A circle circle).toLinearMap =
      LinearMap.mul' k A ∘ₗ TensorProduct.map (stateSumCircleEquiv k A).toLinearMap
        (stateSumCircleEquiv k A).toLinearMap := by
  have := connectedSpace_circle
  have := connectedSpace_pants
  let _ : Unique (ConnectedComponents circle.carrier) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (1 : Circle))
  let _ : Unique (ConnectedComponents pants.carrier) := Classical.choice (nonempty_unique _)
  refine PiTensorProduct.ext_tmul fun a b => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply]
  rw [stateSumTensorEquiv_tmul_tprod, stateSumCircleEquiv_tprod a default,
    stateSumCircleEquiv_tprod b default]
  unfold stateSumMap
  rw [FrobeniusAlgebra.stateSum_tprod_of_unique, stateSumCircleEquiv_tprod _ default,
    G.genus_pants, pow_zero, one_mul]
  rw [Fintype.prod_equiv (ClosedOrientedManifold.componentsSumEquiv circle circle) _
    (Sum.elim a b) (fun _ => rfl), Fintype.prod_sum_type]
  simp

/-- The state sum of the disc is the unit of `A`. -/
theorem stateSumCircleEquiv_comp_stateSumMap_disc :
    (stateSumCircleEquiv k A).toLinearMap ∘ₗ stateSumMap G k A disc ∘ₗ
        (stateSumUnitEquiv k A).toLinearMap = Algebra.linearMap k A := by
  have := connectedSpace_circle
  have := connectedSpace_disc
  let _ : Unique (ConnectedComponents circle.carrier) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (1 : Circle))
  let _ : Unique (ConnectedComponents disc.carrier) := Classical.choice (nonempty_unique _)
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    stateSumUnitEquiv_apply, one_smul, Algebra.linearMap_apply, map_one]
  unfold stateSumMap
  rw [FrobeniusAlgebra.stateSum_tprod_of_unique, stateSumCircleEquiv_tprod _ default,
    G.genus_disc, pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty]

/-- The state sum of the reversed pair of pants is the coproduct of `A`. -/
theorem comul_comp_stateSumCircleEquiv :
    Coalgebra.comul ∘ₗ (stateSumCircleEquiv k A).toLinearMap =
      TensorProduct.map (stateSumCircleEquiv k A).toLinearMap
          (stateSumCircleEquiv k A).toLinearMap ∘ₗ
        (stateSumTensorEquiv k A circle circle).symm.toLinearMap ∘ₗ
          stateSumMap G k A copants := by
  have := connectedSpace_circle
  have := connectedSpace_copants
  let _ : Unique (ConnectedComponents circle.carrier) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (1 : Circle))
  let _ : Unique (ConnectedComponents copants.carrier) := Classical.choice (nonempty_unique _)
  have hg : G.genus copants = 0 :=
    funext fun c => (G.genus_reverse pants c).trans (G.genus_pants c)
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply]
  rw [stateSumCircleEquiv_tprod a default, stateSumTensorEquiv_symm_apply]
  unfold stateSumMap
  rw [hg]
  have h1 := LinearMap.congr_fun (FrobeniusAlgebra.reindex_comp_stateSum k A copants.compIn
    copants.compOut 0 (ClosedOrientedManifold.componentsSumEquiv circle circle))
    (PiTensorProduct.tprod k a)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h1
  have h2 : (PiTensorProduct.tmulEquiv k A).symm (FrobeniusAlgebra.stateSum k A copants.compIn
      (fun o => copants.compOut ((ClosedOrientedManifold.componentsSumEquiv circle circle).symm o))
      0 (PiTensorProduct.tprod k a)) =
      TensorProduct.map (PiTensorProduct.subsingletonEquiv (R := k)
          (s := fun _ : ConnectedComponents circle.carrier => A) default).symm.toLinearMap
        (PiTensorProduct.subsingletonEquiv (R := k)
          (s := fun _ : ConnectedComponents circle.carrier => A) default).symm.toLinearMap
        (Coalgebra.comul (a default)) := by
    convert FrobeniusAlgebra.stateSum_comul k A copants.compIn
      (fun o => copants.compOut ((ClosedOrientedManifold.componentsSumEquiv circle circle).symm o))
      a
  have h3 : (stateSumCircleEquiv k A).toLinearMap ∘ₗ (PiTensorProduct.subsingletonEquiv (R := k)
      (s := fun _ : ConnectedComponents circle.carrier => A) default).symm.toLinearMap =
      LinearMap.id :=
    LinearMap.ext fun x => LinearEquiv.apply_symm_apply (stateSumCircleEquiv k A) x
  rw [h1, h2, ← LinearMap.comp_apply, ← TensorProduct.map_comp, h3, TensorProduct.map_id,
    LinearMap.id_apply]

/-- The state sum of the reversed disc is the counit of `A`. -/
theorem counit_comp_stateSumCircleEquiv :
    Coalgebra.counit ∘ₗ (stateSumCircleEquiv k A).toLinearMap =
      (stateSumUnitEquiv k A).symm.toLinearMap ∘ₗ stateSumMap G k A cap := by
  have := connectedSpace_circle
  have := connectedSpace_cap
  let _ : Unique (ConnectedComponents circle.carrier) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (1 : Circle))
  let _ : Unique (ConnectedComponents cap.carrier) := Classical.choice (nonempty_unique _)
  have hg : G.genus cap = 0 :=
    funext fun c => (G.genus_reverse disc c).trans (G.genus_disc c)
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply]
  rw [stateSumCircleEquiv_tprod a default]
  unfold stateSumMap
  rw [hg]
  refine Eq.trans ?_ (FrobeniusAlgebra.stateSum_of_isEmpty k A cap.compIn cap.compOut 0 a).symm
  rw [Pi.zero_apply, pow_zero, one_mul, Fintype.prod_unique]

end Circle

end BordismB
