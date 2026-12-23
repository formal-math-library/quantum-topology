import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.EmptyComponents
import Canon.Lemmas.Frobenius.StateSumMaps

/-!
# The state sum of a two-dimensional bordism

Let `A` be a commutative Frobenius algebra over `k`, and let a genus be given for the components
of the two-dimensional bordisms (`BordismB.GenusData`).  A bordism `W : M → N` then determines a
linear map from the tensor power of `A` over the components of `M` to the tensor power over the
components of `N`: the state sum of the cospan of components of `W`, decorated by the genera.
This file proves that these maps are invariant under equivalence of bordisms, send mapping
cylinders to reindexings, gluings to composites and disjoint unions to tensor products, and
assembles them into a functor on the bordism category.

## Main definitions

* `BordismB.stateSumMap G k A W`: the linear map of a bordism.
* `BordismB.stateSumTensorEquiv k A M N`, `BordismB.stateSumUnitEquiv k A`: the tensor power over
  the components of a disjoint union is the tensor product of the tensor powers; the tensor
  power over the components of the empty manifold is `k`.
* `BordismB.stateSumFunctor G k A`: the functor from the two-dimensional bordism category to
  `k`-modules.

## Main results

* `BordismB.stateSumMap_eq_of_equiv`, `BordismB.stateSumMap_ofDiffeo`, `BordismB.stateSumMap_comp`,
  `BordismB.stateSumMap_sum`: the behaviour of the linear map under the operations on bordisms.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory

noncomputable section

universe u

namespace BordismB

variable (G : GenusData) (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

variable {M N L M' N' : ClosedOrientedManifold 1}

section Comparison

/-- The tensor power of `A` over the components of the empty manifold is `k`. -/
def stateSumUnitEquiv :
    k ≃ₗ[k] ⨂[k] _ : ConnectedComponents (ClosedOrientedManifold.empty 1).carrier, A :=
  (PiTensorProduct.isEmptyEquiv _).symm

/-- The tensor product of the tensor powers of `A` over the components of `M` and of `N` is the
tensor power over the components of their disjoint union. -/
def stateSumTensorEquiv (M N : ClosedOrientedManifold 1) :
    (⨂[k] _ : ConnectedComponents M.carrier, A) ⊗[k]
        (⨂[k] _ : ConnectedComponents N.carrier, A) ≃ₗ[k]
      ⨂[k] _ : ConnectedComponents (M.sum N).carrier, A :=
  (PiTensorProduct.tmulEquiv k A).trans
    (PiTensorProduct.reindex k (fun _ => A)
      (ConnectedComponents.equivSum M.carrier N.carrier).symm)

variable {k A}

/-- The tensor comparison on pure tensors. -/
theorem stateSumTensorEquiv_tprod (a : ConnectedComponents M.carrier → A)
    (b : ConnectedComponents N.carrier → A) :
    stateSumTensorEquiv k A M N (PiTensorProduct.tprod k a ⊗ₜ[k] PiTensorProduct.tprod k b) =
      PiTensorProduct.tprod k fun c =>
        Sum.elim a b (ConnectedComponents.equivSum M.carrier N.carrier c) := by
  refine (congrArg (PiTensorProduct.reindex k (fun _ => A)
    (ConnectedComponents.equivSum M.carrier N.carrier).symm)
    (PiTensorProduct.tmulEquiv_apply (R := k) (M := A) a b)).trans ?_
  rw [PiTensorProduct.reindex_tprod]
  rfl

/-- The unit comparison sends a scalar to its multiple of the empty pure tensor. -/
theorem stateSumUnitEquiv_apply (r : k) :
    stateSumUnitEquiv k A r = r • PiTensorProduct.tprod k fun c => isEmptyElim c :=
  rfl

end Comparison

variable [Coalgebra k A] [FrobeniusAlgebra k A]

/-- The state sum of a decorated cospan which is identified with a disjoint union of two
decorated cospans is the tensor product of their state sums. -/
theorem _root_.FrobeniusAlgebra.stateSum_sumMap_of_equiv {I O P I' O' P' J K Q : Type*}
    [Fintype I] [Fintype O] [Fintype P] [Fintype I'] [Fintype O'] [Fintype P'] [Fintype J]
    [Fintype K] [Fintype Q] [DecidableEq P] [DecidableEq P'] [DecidableEq Q] [DecidableEq O]
    [DecidableEq O'] [DecidableEq K] (s : I → P) (t : O → P) (g : P → ℕ) (s' : I' → P')
    (t' : O' → P') (g' : P' → ℕ) (eI : J ≃ I ⊕ I') (eO : K ≃ O ⊕ O') (e : P ⊕ P' ≃ Q)
    (sQ : J → Q) (tQ : K → Q) (gQ : Q → ℕ) (hs : ∀ a, sQ a = e (Sum.map s s' (eI a)))
    (ht : ∀ b, tQ b = e (Sum.map t t' (eO b))) (hg : ∀ p, gQ (e p) = Sum.elim g g' p) :
    FrobeniusAlgebra.stateSum k A sQ tQ gQ ∘ₗ
        ((PiTensorProduct.tmulEquiv k A).trans
          (PiTensorProduct.reindex k (fun _ => A) eI.symm)).toLinearMap =
      ((PiTensorProduct.tmulEquiv k A).trans
          (PiTensorProduct.reindex k (fun _ => A) eO.symm)).toLinearMap ∘ₗ
        TensorProduct.map (FrobeniusAlgebra.stateSum k A s t g)
          (FrobeniusAlgebra.stateSum k A s' t' g') := by
  have k3 := FrobeniusAlgebra.stateSum_comp_reindex k A (Sum.map s s')
    (fun b => Sum.map t t' (eO b)) (Sum.elim g g') eI
  have k4 := FrobeniusAlgebra.reindex_comp_stateSum k A (Sum.map s s') (Sum.map t t')
    (Sum.elim g g') eO.symm
  have key : FrobeniusAlgebra.stateSum k A sQ tQ gQ =
      ((PiTensorProduct.reindex k (fun _ => A) eO.symm).toLinearMap ∘ₗ
        FrobeniusAlgebra.stateSum k A (Sum.map s s') (Sum.map t t') (Sum.elim g g')) ∘ₗ
        (PiTensorProduct.reindex k (fun _ => A) eI).toLinearMap := by
    rw [funext hs, funext ht, FrobeniusAlgebra.stateSum_congr k A _ _ (Sum.elim g g') e gQ hg, k4]
    exact k3.symm
  have hI : ∀ y, PiTensorProduct.reindex k (fun _ => A) eI
      (PiTensorProduct.reindex k (fun _ => A) eI.symm y) = y := fun y => by
    rw [← PiTensorProduct.reindex_symm]
    exact LinearEquiv.apply_symm_apply _ _
  rw [key]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  rw [hI]
  exact congrArg _ (LinearMap.congr_fun
    (FrobeniusAlgebra.stateSum_sumMap k A s t g s' t' g') x)

/-- The linear map which the state sum construction for the commutative Frobenius algebra `A`
attaches to a two-dimensional bordism: the state sum of its cospan of components, decorated by
the genera. -/
def stateSumMap (W : BordismB M N) :
    (⨂[k] _ : ConnectedComponents M.carrier, A) →ₗ[k]
      ⨂[k] _ : ConnectedComponents N.carrier, A :=
  FrobeniusAlgebra.stateSum k A W.compIn W.compOut (G.genus W)

/-- Equivalent bordisms have the same linear map. -/
theorem stateSumMap_eq_of_equiv {W W' : BordismB M N} (h : W.Equiv W') :
    stateSumMap G k A W = stateSumMap G k A W' := by
  obtain ⟨ψ, hin, hout⟩ := h.exists_homeomorph
  have h1 : W'.compIn = fun a => ψ.connectedComponentsEquiv (W.compIn a) := by
    funext a
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    exact congrArg ConnectedComponents.mk (hin x).symm
  have h2 : W'.compOut = fun b => ψ.connectedComponentsEquiv (W.compOut b) := by
    funext b
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact congrArg ConnectedComponents.mk (hout y).symm
  unfold stateSumMap
  rw [h1, h2]
  exact (FrobeniusAlgebra.stateSum_congr k A W.compIn W.compOut (G.genus W)
    ψ.connectedComponentsEquiv (G.genus W') (G.genus_homeomorph ψ hin hout)).symm

/-- The linear map of a mapping cylinder is the reindexing of the tensor factors along the
bijection of components. -/
theorem stateSumMap_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    stateSumMap G k A (ofDiffeo f hf) =
      (PiTensorProduct.reindex k (fun _ : ConnectedComponents M.carrier => A)
        f.toHomeomorph.connectedComponentsEquiv).toLinearMap := by
  have hg : G.genus (ofDiffeo f hf) = 0 := funext fun c => G.genus_ofDiffeo f hf c
  have he : ∀ a, (ofDiffeo f hf).compOut (f.toHomeomorph.connectedComponentsEquiv a) =
      (ofDiffeo f hf).compIn a := fun a => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    exact compOut_ofDiffeo f hf x
  have hb : Function.Bijective (ofDiffeo f hf).compOut := by
    have h1 : (ofDiffeo f hf).compOut ∘ f.toHomeomorph.connectedComponentsEquiv =
        (ofDiffeo f hf).compIn := funext he
    exact (Function.Bijective.of_comp_iff _ f.toHomeomorph.connectedComponentsEquiv.bijective).1
      (h1 ▸ bijective_compIn_ofDiffeo f hf)
  unfold stateSumMap
  rw [hg]
  exact FrobeniusAlgebra.stateSum_of_bijective k A _ _ f.toHomeomorph.connectedComponentsEquiv hb
    he

/-- The linear map of a cylinder is the identity. -/
theorem stateSumMap_cylinder (M : ClosedOrientedManifold 1) :
    stateSumMap G k A (cylinder M) = LinearMap.id := by
  have h := stateSumMap_ofDiffeo G k A (Diffeomorph.refl (𝓡 1) M.carrier ∞)
    (Manifold.Orientation.Preserves.id _)
  have he : (Diffeomorph.refl (𝓡 1) M.carrier ∞).toHomeomorph.connectedComponentsEquiv =
      _root_.Equiv.refl (ConnectedComponents M.carrier) := by
    ext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  rw [he, PiTensorProduct.reindex_refl] at h
  exact h

/-- The linear map of a gluing is the composite of the linear maps of the two pieces. -/
theorem stateSumMap_comp {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    stateSumMap G k A W₂ ∘ₗ stateSumMap G k A W₁ = stateSumMap G k A X := by
  unfold stateSumMap
  rw [FrobeniusAlgebra.stateSum_comp k A W₁.compIn W₁.compOut (G.genus W₁) W₂.compIn W₂.compOut
    (G.genus W₂) h.compMap (G.genus X) h.compMap_edge h.compMap_surjective h.eqvGen_of_compMap_eq
    (G.genus_glue h)]
  congr 1
  · exact funext fun a => h.compMap_compIn a
  · exact funext fun c => h.compMap_compOut c

/-- The linear map of a disjoint union is the tensor product of the linear maps of the
summands. -/
theorem stateSumMap_sum (W : BordismB M N) (W' : BordismB M' N') :
    stateSumMap G k A (W.sum W') ∘ₗ (stateSumTensorEquiv k A M M').toLinearMap =
      (stateSumTensorEquiv k A N N').toLinearMap ∘ₗ
        TensorProduct.map (stateSumMap G k A W) (stateSumMap G k A W') := by
  refine FrobeniusAlgebra.stateSum_sumMap_of_equiv k A
    (J := ConnectedComponents (M.sum M').carrier) (K := ConnectedComponents (N.sum N').carrier)
    (Q := ConnectedComponents (W.sum W').carrier) W.compIn W.compOut (G.genus W) W'.compIn
    W'.compOut (G.genus W') (ConnectedComponents.equivSum M.carrier M'.carrier)
    (ConnectedComponents.equivSum N.carrier N'.carrier)
    (ConnectedComponents.equivSum W.carrier W'.carrier).symm (W.sum W').compIn
    (W.sum W').compOut (G.genus (W.sum W'))
    (fun a => (_root_.Equiv.eq_symm_apply _).2 (compIn_sum W W' a))
    (fun b => (_root_.Equiv.eq_symm_apply _).2 (compOut_sum W W' b)) ?_
  rintro (c | c)
  · obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    exact G.genus_sum_inl W W' w
  · obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    exact G.genus_sum_inr W W' w

/-- The functor of the state sum construction: a closed one-dimensional manifold goes to the
tensor power of `A` over its components, and the class of a bordism to its state sum. -/
def stateSumFunctor : ClosedOrientedManifold 1 ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k (⨂[k] _ : ConnectedComponents M.carrier, A)
  map {M N} f := Quotient.lift (fun W : BordismB M N => ModuleCat.ofHom (stateSumMap G k A W))
    (fun _ _ h => congrArg ModuleCat.ofHom (stateSumMap_eq_of_equiv G k A h)) f
  map_id M := by
    change ModuleCat.ofHom (stateSumMap G k A (cylinder M)) = _
    rw [stateSumMap_cylinder]
    rfl
  map_comp {M N P} f g := by
    obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
    obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
    obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W₁ W₂
    have hX : ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P) : M ⟶ P) = (Hom.mk X : M ⟶ P) :=
      Hom.mk_comp_mk_eq_of_isGluing h
    rw [hX]
    change ModuleCat.ofHom (stateSumMap G k A X) =
      ModuleCat.ofHom (stateSumMap G k A W₁) ≫ ModuleCat.ofHom (stateSumMap G k A W₂)
    rw [← stateSumMap_comp G k A h]
    rfl

/-- The functor of the state sum construction sends the class of a bordism to its state
sum. -/
theorem stateSumFunctor_map_mk (W : BordismB M N) :
    (stateSumFunctor G k A).map (Hom.mk W) = ModuleCat.ofHom (stateSumMap G k A W) :=
  rfl

end BordismB
