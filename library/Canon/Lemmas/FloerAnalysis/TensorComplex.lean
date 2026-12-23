/-
The differential of a tensor product over the field with two elements, for graded complexes.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# Tensor products of graded complexes

The tensor product of two graded complexes has the differential `d ⊗ 1 + (-1)^i 1 ⊗ d` on elements
of degree `i` in the first one.  Over the field with two elements it is `d ⊗ 1 + 1 ⊗ d` on the sums
of all degrees.

## Main definitions and results

* `FloerAnalysis.sumDifferential`: the differential on the sum of all degrees.
* `FloerAnalysis.tensorSumEquiv`: the tensor product of complexes on the sums.
* `FloerAnalysis.tensorSumEquiv_differential`: the two differentials agree.
-/

open CategoryTheory MonoidalCategory HomologicalComplex DirectSum
open scoped TensorProduct

noncomputable section

namespace FloerAnalysis

section Sum

variable {I : Type} [DecidableEq I] {c : ComplexShape I}

/-- The differential of a complex on the sum of all degrees. -/
def sumDifferential (K : HomologicalComplex (ModuleCat.{0} (ZMod 2)) c) :
    (⨁ i, K.X i) →ₗ[ZMod 2] ⨁ i, K.X i :=
  toModule (ZMod 2) I _ fun i => lof (ZMod 2) I _ (c.next i) ∘ₗ (K.d i (c.next i)).hom

/-- The differential of an element of one degree. -/
theorem sumDifferential_lof (K : HomologicalComplex (ModuleCat.{0} (ZMod 2)) c) (i : I)
    (m : K.X i) : sumDifferential K (lof (ZMod 2) I (fun i => K.X i) i m) =
      lof (ZMod 2) I (fun i => K.X i) (c.next i) (K.d i (c.next i) m) :=
  toModule_lof ..

end Sum

variable {I : Type} [AddMonoid I] [DecidableEq I] {c : ComplexShape I} [c.TensorSigns]
  (K L : HomologicalComplex (ModuleCat.{0} (ZMod 2)) c)

/-- The tensor product of the sums of all degrees, mapped to the tensor product of complexes. -/
def tensorSum : (⨁ i, K.X i) ⊗[ZMod 2] (⨁ j, L.X j) →ₗ[ZMod 2] ⨁ n, (tensorObj K L).X n :=
  (toModule (ZMod 2) (I × I) _ fun p => lof (ZMod 2) I (fun n => (tensorObj K L).X n)
      (p.1 + p.2) ∘ₗ (ιTensorObj K L p.1 p.2 _ rfl).hom) ∘ₗ
    (TensorProduct.directSum (ZMod 2) (ZMod 2) (fun i => K.X i) fun j => L.X j).toLinearMap

variable {K L} in
/-- The tensor of two elements of one degree. -/
theorem tensorSum_lof {i j n : I} (h : i + j = n) (x : K.X i) (y : L.X j) :
    tensorSum K L (lof (ZMod 2) I (fun i => K.X i) i x ⊗ₜ lof (ZMod 2) I (fun j => L.X j) j y) =
      lof (ZMod 2) I (fun n => (tensorObj K L).X n) n
        (ιTensorObj K L i j n h (x ⊗ₜ[ZMod 2] y)) := by
  subst h
  rw [tensorSum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.directSum_lof_tmul_lof]
  exact toModule_lof ..

/-- The tensor product of complexes in one degree, mapped to the tensor product of the sums. -/
def splitDegree (n : I) : (tensorObj K L).X n ⟶
    ModuleCat.of (ZMod 2) ((⨁ i, K.X i) ⊗[ZMod 2] ⨁ j, L.X j) :=
  mapBifunctorDesc fun i j _ => ModuleCat.ofHom (TensorProduct.map
    (lof (ZMod 2) I (fun i => K.X i) i) (lof (ZMod 2) I (fun j => L.X j) j))

variable {K L} in
/-- The tensor of two elements of one degree, split. -/
theorem splitDegree_ι {i j n : I} (h : i + j = n) (x : K.X i) (y : L.X j) :
    splitDegree K L n (ιTensorObj K L i j n h (x ⊗ₜ[ZMod 2] y)) =
      lof (ZMod 2) I (fun i => K.X i) i x ⊗ₜ lof (ZMod 2) I (fun j => L.X j) j y := by
  have e : ιTensorObj K L i j n h ≫ splitDegree K L n = ModuleCat.ofHom (TensorProduct.map
      (lof (ZMod 2) I (fun i => K.X i) i) (lof (ZMod 2) I (fun j => L.X j) j)) :=
    ι_mapBifunctorDesc _ i j h
  exact ConcreteCategory.congr_hom e (x ⊗ₜ[ZMod 2] y)

/-- Splitting an element of one degree loses nothing. -/
theorem tensorSum_splitDegree (n : I) (z : (tensorObj K L).X n) :
    tensorSum K L (splitDegree K L n z) = lof (ZMod 2) I (fun n => (tensorObj K L).X n) n z := by
  have e : splitDegree K L n ≫ ModuleCat.ofHom (tensorSum K L) =
      ModuleCat.ofHom (lof (ZMod 2) I (fun n => (tensorObj K L).X n) n) :=
    mapBifunctor.hom_ext fun i j h => ModuleCat.hom_ext (TensorProduct.ext' fun x y =>
      (congrArg (tensorSum K L) (splitDegree_ι h x y)).trans (tensorSum_lof h x y))
  exact ConcreteCategory.congr_hom e z

/-- The sum of all degrees of a tensor product of complexes is the tensor product of the sums. -/
def tensorSumEquiv : (⨁ i, K.X i) ⊗[ZMod 2] (⨁ j, L.X j) ≃ₗ[ZMod 2] ⨁ n, (tensorObj K L).X n :=
  LinearEquiv.ofLinearMap (tensorSum K L)
    (toModule (ZMod 2) I _ fun n => (splitDegree K L n).hom)
    (DirectSum.linearMap_ext _ fun n => LinearMap.ext fun z => by
      simp only [LinearMap.comp_apply, toModule_lof, LinearMap.id_apply]
      exact tensorSum_splitDegree K L n z)
    (TensorProduct.ext (DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x =>
      DirectSum.linearMap_ext _ fun j => LinearMap.ext fun y => by
        have e : (toModule (ZMod 2) I _ fun n => (splitDegree K L n).hom) (tensorSum K L
            (lof (ZMod 2) I (fun i => K.X i) i x ⊗ₜ lof (ZMod 2) I (fun j => L.X j) j y)) =
              lof (ZMod 2) I (fun i => K.X i) i x ⊗ₜ lof (ZMod 2) I (fun j => L.X j) j y := by
          rw [tensorSum_lof rfl, toModule_lof]
          exact splitDegree_ι rfl x y
        exact e))

/-- Signs do not matter over the field with two elements. -/
theorem units_smul_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (ε : ℤˣ) (x : M) :
    ε • x = x := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact one_smul _ x
  · exact (neg_one_smul ℤ x).trans (ZModModule.neg_eq_self x)

variable {K L} in
/-- The part of the differential in the first factor. -/
theorem tensorSum_d₁ {i j : I} (x : K.X i) (y : L.X j) :
    tensorSum K L (lof (ZMod 2) I (fun i => K.X i) (c.next i) (K.d i (c.next i) x) ⊗ₜ
        lof (ZMod 2) I (fun j => L.X j) j y) =
      lof (ZMod 2) I (fun n => (tensorObj K L).X n) (c.next (i + j))
        (mapBifunctor.d₁ K L (curriedTensor _) c i j (c.next (i + j)) (x ⊗ₜ[ZMod 2] y)) := by
  by_cases h : c.Rel i (c.next i)
  · have h' := (c.next_add i j h).symm
    rw [tensorSum_lof h', mapBifunctor.d₁_eq _ _ _ _ h _ _ h']
    refine congrArg _ (Eq.trans ?_ (units_smul_eq _ _).symm)
    rfl
  · rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ h, K.shape _ _ h]
    simp

variable {K L} in
/-- The part of the differential in the second factor. -/
theorem tensorSum_d₂ {i j : I} (x : K.X i) (y : L.X j) :
    tensorSum K L (lof (ZMod 2) I (fun i => K.X i) i x ⊗ₜ
        lof (ZMod 2) I (fun j => L.X j) (c.next j) (L.d j (c.next j) y)) =
      lof (ZMod 2) I (fun n => (tensorObj K L).X n) (c.next (i + j))
        (mapBifunctor.d₂ K L (curriedTensor _) c i j (c.next (i + j)) (x ⊗ₜ[ZMod 2] y)) := by
  by_cases h : c.Rel j (c.next j)
  · have h' := (c.next_add' i j h).symm
    rw [tensorSum_lof h', mapBifunctor.d₂_eq _ _ _ _ _ h _ h']
    refine congrArg _ (Eq.trans ?_ (units_smul_eq _ _).symm)
    rfl
  · rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h, L.shape _ _ h]
    simp

/-- **The signed differential** of a tensor product of complexes is that of the two sums. -/
theorem tensorSumEquiv_differential (z : (⨁ i, K.X i) ⊗[ZMod 2] (⨁ j, L.X j)) :
    tensorSumEquiv K L
        (((sumDifferential K).rTensor (⨁ j, L.X j) + (sumDifferential L).lTensor (⨁ i, K.X i)) z) =
      sumDifferential (tensorObj K L) (tensorSumEquiv K L z) := by
  have e : tensorSum K L ∘ₗ ((sumDifferential K).rTensor _ + (sumDifferential L).lTensor _) =
      sumDifferential (tensorObj K L) ∘ₗ tensorSum K L :=
    TensorProduct.ext (DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x =>
      DirectSum.linearMap_ext _ fun j => LinearMap.ext fun y => by
        have h : tensorSum K L (sumDifferential K (lof (ZMod 2) I (fun i => K.X i) i x) ⊗ₜ
              lof (ZMod 2) I (fun j => L.X j) j y + lof (ZMod 2) I (fun i => K.X i) i x ⊗ₜ
                sumDifferential L (lof (ZMod 2) I (fun j => L.X j) j y)) =
            sumDifferential (tensorObj K L) (tensorSum K L
              (lof (ZMod 2) I (fun i => K.X i) i x ⊗ₜ lof (ZMod 2) I (fun j => L.X j) j y)) := by
          rw [map_add, sumDifferential_lof, sumDifferential_lof, tensorSum_d₁, tensorSum_d₂,
            tensorSum_lof rfl, sumDifferential_lof, ← map_add]
          refine congrArg _ ?_
          have hd : ιTensorObj K L i j (i + j) rfl ≫ (tensorObj K L).d (i + j) (c.next (i + j)) =
              mapBifunctor.d₁ K L (curriedTensor _) c i j (c.next (i + j)) +
                mapBifunctor.d₂ K L (curriedTensor _) c i j (c.next (i + j)) := by
            rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
          exact (ConcreteCategory.congr_hom hd (x ⊗ₜ[ZMod 2] y)).symm
        exact h)
  exact LinearMap.congr_fun e z

end FloerAnalysis

end
