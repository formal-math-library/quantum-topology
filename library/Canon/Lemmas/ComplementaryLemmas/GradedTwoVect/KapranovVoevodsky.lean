import Canon.Lemmas.ComplementaryLemmas.GradedTwoVect.Matrices
import Canon.Lemmas.TwoVectorSpace.Classification

/-!
# The 2-vector spaces of Kapranov and Voevodsky by matrices

The 1-morphisms and 2-morphisms between two 2-vector spaces are the matrices of finite-dimensional
vector spaces and of linear maps.

## Main result

* `ComplementaryLemmas.GradedTwoVect.isEquivalence_kvMatrixFunctor`: the functor that takes a 1-morphism
  to its matrix is an equivalence of categories.
-/

universe u

open CategoryTheory KV2Vect ModuleCat

noncomputable section

namespace ComplementaryLemmas.GradedTwoVect

variable {k : Type u} [Field k] {A B : KV2Vect k}

/-- The matrix of vector spaces of a 1-morphism and the matrix of linear maps of a 2-morphism. -/
def kvMatrixFunctor (A B : KV2Vect k) :
    (A ⟶ B) ⥤ (Fin A.rank → Fin B.rank → FGModuleCat.{u} k) where
  obj F := F.matrix
  map {F G} η := fun i j => Hom.matrixMap (F := F) (G := G) η i j
  map_id F := funext fun i => funext fun j => (component B j).map_id (F.functor.obj (simple A i))
  map_comp {F G H} η θ := funext fun i => funext fun j => (component B j).map_comp
    (NatTrans.app (F := F.functor) (G := G.functor) η (simple A i))
    (NatTrans.app (F := G.functor) (G := H.functor) θ (simple A i))

/-- A map of modules over `kⁿ` is determined by its components. -/
theorem hom_ext_component {V W : B.Carrier} {f g : V ⟶ W}
    (h : ∀ j, (component B j).map f = (component B j).map g) : f = g := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  have hone : (∑ j : Fin B.rank, (Pi.single j (1 : k) : Fin B.rank → k)) = 1 :=
    Finset.univ_sum_single (1 : Fin B.rank → k)
  have hv : v = ∑ j : Fin B.rank, (Pi.single j (1 : k) : Fin B.rank → k) • v := by
    rw [← Finset.sum_smul, hone, one_smul]
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun φ : (component B j).obj V ⟶ (component B j).obj W =>
    (φ.hom.hom (⟨_, ⟨v, rfl⟩⟩ : LinearMap.range (coordIdem B j V))).1) (h j)

instance faithful_kvMatrixFunctor : (kvMatrixFunctor A B).Faithful where
  map_injective {F G} η θ h := by
    have hs : ∀ i, NatTrans.app (F := F.functor) (G := G.functor) η (simple A i) =
        NatTrans.app (F := F.functor) (G := G.functor) θ (simple A i) := fun i =>
      hom_ext_component fun j => congrFun (congrFun h i) j
    refine NatTrans.ext (F := F.functor) (G := G.functor) (funext fun V => ?_)
    have := finite_carrier A V
    let b : ∀ i, Module.Basis (Fin (Module.finrank k (LinearMap.range (coordIdem A i V)))) k
        (LinearMap.range (coordIdem A i V)) := fun i => Module.finBasis k _
    have key : ∀ σ : F.functor ⟶ G.functor, σ.app V = ∑ i, ∑ a,
        F.functor.map (toSimple V i ((b i).coord a)) ≫ σ.app (simple A i) ≫
          G.functor.map (ofSimple V i (b i a)) := fun σ => by
      calc σ.app V = F.functor.map (𝟙 V) ≫ σ.app V := by
            rw [F.functor.map_id, Category.id_comp]
        _ = _ := by
            rw [← sum_toSimple_comp_ofSimple V b, Functor.map_sum, Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Functor.map_sum, Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [F.functor.map_comp, Category.assoc, σ.naturality]
    refine (key η).trans (Eq.trans ?_ (key θ).symm)
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by rw [hs i]

/-- The generator of a simple module, in its own component. -/
def unitVector (i : Fin A.rank) : LinearMap.range (coordIdem A i (simple A i)) :=
  ⟨(1 : k), (1 : k), by
    change (Pi.single i (1 : k) : Fin A.rank → k) i * (1 : k) = 1
    rw [Pi.single_eq_same, one_mul]⟩

theorem ofSimple_unitVector (i : Fin A.rank) :
    ofSimple (simple A i) i (unitVector i) = 𝟙 (simple A i) :=
  FGModuleCat.hom_ext (LinearMap.ext fun c => mul_one (show k from c))

/-- The entry of the matrix of a 1-morphism, as a subspace. -/
abbrev entrySpace (F : A ⟶ B) (i : Fin A.rank) (j : Fin B.rank) :
    Submodule k (F.functor.obj (simple A i)) :=
  LinearMap.range (coordIdem B j (F.functor.obj (simple A i)))

/-- The family of tensors with one entry, the generator of a simple module times a vector. -/
def singleTensor (F : A ⟶ B) (i : Fin A.rank) (j : Fin B.rank) (y : entrySpace F i j) :
    ∀ j' i', TensorProduct k (LinearMap.range (coordIdem A i' (simple A i))) (entrySpace F i' j') :=
  Pi.single j (Pi.single i (unitVector i ⊗ₜ[k] y))

/-- Its sum is the vector. -/
theorem entrySum_singleTensor (F : A ⟶ B) (i : Fin A.rank) (j : Fin B.rank)
    (y : entrySpace F i j) : entrySum F (simple A i) (singleTensor F i j y) = y.1 := by
  rw [entrySum_apply, Finset.sum_eq_single j, Finset.sum_eq_single i]
  · rw [singleTensor, Pi.single_eq_same, Pi.single_eq_same, entryMap_tmul, ofSimple_unitVector,
      F.functor.map_id]
    rfl
  · intro i' _ hi
    rw [singleTensor, Pi.single_eq_same, Pi.single_eq_of_ne hi, map_zero]
  · simp
  · intro j' _ hj
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [singleTensor, Pi.single_eq_of_ne hj]
    exact map_zero _
  · simp

/-- A matrix of linear maps acts on the one entry. -/
theorem lTensor_singleTensor {F G : A ⟶ B} (φ : ∀ i j, entrySpace F i j →ₗ[k] entrySpace G i j)
    (i : Fin A.rank) (j : Fin B.rank) (y : entrySpace F i j) (j' : Fin B.rank) (i' : Fin A.rank) :
    LinearMap.lTensor _ (φ i' j') (singleTensor F i j y j' i') =
      singleTensor G i j (φ i j y) j' i' := by
  by_cases hj : j' = j
  · subst hj
    by_cases hi : i' = i
    · subst hi
      simp [singleTensor]
    · simp [singleTensor, Pi.single_eq_of_ne hi]
  · simp [singleTensor, Pi.single_eq_of_ne hj]

/-- Every matrix of linear maps comes from a natural transformation. -/
theorem exists_natTrans {F G : A ⟶ B} (φ : ∀ i j, F.matrix i j ⟶ G.matrix i j) :
    ∃ τ : F.functor ⟶ G.functor, ∀ i j (y : entrySpace F i j),
      (τ.app (simple A i)).hom.hom y.1 =
        ((show entrySpace F i j →ₗ[k] entrySpace G i j from (φ i j).hom.hom) y).1 := by
  let ψ : ofMatrixFunctor F.matrix ⟶ ofMatrixFunctor G.matrix := ofMatrixMap φ
  refine ⟨(ofMatrixIso F).inv ≫ ψ ≫ (ofMatrixIso G).hom, fun i j y => ?_⟩
  let φ' (i : Fin A.rank) (j : Fin B.rank) : entrySpace F i j →ₗ[k] entrySpace G i j :=
    (φ i j).hom.hom
  have h : (ofMatrixIso F).hom ≫ (ofMatrixIso F).inv ≫ ψ ≫ (ofMatrixIso G).hom =
      ψ ≫ (ofMatrixIso G).hom := (ofMatrixIso F).hom_inv_id_assoc _
  have h' := congrArg (fun t : ofMatrixFunctor F.matrix ⟶ G.functor =>
    (t.app (simple A i)).hom.hom (singleTensor F i j y)) h
  have e : (fun j' i' => LinearMap.lTensor _ (φ' i' j') (singleTensor F i j y j' i')) =
      singleTensor G i j (φ' i j y) := funext fun j' => funext fun i' =>
    lTensor_singleTensor φ' i j y j' i'
  refine Eq.trans ?_ (h'.trans ((congrArg (entrySum G (simple A i)) e).trans
    (entrySum_singleTensor G i j _)))
  exact congrArg (((ofMatrixIso F).inv ≫ ψ ≫ (ofMatrixIso G).hom).app (simple A i)).hom.hom
    (entrySum_singleTensor F i j y).symm

instance full_kvMatrixFunctor : (kvMatrixFunctor A B).Full where
  map_surjective {F G} φ := by
    obtain ⟨τ, hτ⟩ := exists_natTrans (F := F) (G := G) φ
    exact ⟨τ, funext fun i => funext fun j => FGModuleCat.hom_ext (LinearMap.ext fun y =>
      Subtype.ext (hτ i j y))⟩

/-- The matrix of a 1-morphism can have any entries. -/
instance essSurj_kvMatrixFunctor : (kvMatrixFunctor A B).EssSurj where
  mem_essImage M := ⟨ofMatrix M, ⟨Pi.isoMk fun i => Pi.isoMk fun j =>
    isoOfFinrankEq _ _ (finrank_matrix_ofMatrix M i j)⟩⟩

/-- The 1-morphisms and 2-morphisms between two 2-vector spaces are the matrices of vector spaces
and of linear maps. -/
theorem isEquivalence_kvMatrixFunctor : (kvMatrixFunctor A B).IsEquivalence where

end ComplementaryLemmas.GradedTwoVect

end
