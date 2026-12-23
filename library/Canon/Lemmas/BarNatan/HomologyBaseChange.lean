/-
Khovanov homology over a flat ring of coefficients is the integral one with coefficients
extended.
-/
import Canon.BarNatan.GradedHomology
import Canon.Lemmas.BarNatan.HomologyPartDegreeOver
import Canon.Lemmas.Homology.FlatBaseChange
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Khovanov homology and flat change of coefficients

For a commutative ring `k` that is flat over the integers, the homology over `k` of a formal
complex `Ω` over `Cob³/l(∅)` is `k ⊗ Hⁱ(Ω)`, naturally in `Ω`, and the classes of the homogeneous
cycles of degree `q` over `k` are spanned by those over the integers.

## Main definitions and results

* `BarNatan.formalSumBaseChange`: the chains of a formal direct sum, with coefficients extended.
* `BarNatan.tqftChainsBaseChange`: the chains of a formal complex, with coefficients extended.
* `BarNatan.tqftHomologyBaseChange`: the isomorphism on homology.
* `BarNatan.tqftHomologyBaseChange_tmul`: its value on classes.
* `BarNatan.tqftHomologyBaseChange_naturality`: its naturality.
* `BarNatan.map_tqftHomologyBaseChange_homologyPart`: it carries parts onto parts.
-/

open CategoryTheory TensorProduct

namespace BarNatan

/-- The coordinates of the chains of a formal direct sum over the integers. -/
noncomputable def formalSumCoords (M : Mat_ (Cob3l 0)) :
    (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj M ≃ₗ[ℤ]
      ∀ p, Finset (M.X p).smoothing.Loop → ℤ :=
  (ModuleCat.biproductIsoPi
    fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (M.X p)).toLinearEquiv

/-- The coordinates are the components. -/
theorem formalSumCoords_apply (M : Mat_ (Cob3l 0))
    (x : (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj M) (p : M.ι) :
    formalSumCoords M x p =
      (Limits.biproduct.π
        (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (M.X p)) p).hom x := by
  conv_rhs => rw [← (formalSumCoords M).symm_apply_apply x]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ModuleCat.biproductIsoPi_inv_comp_π
      (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (M.X p)) p))
    (formalSumCoords M x)).symm

/-- The coordinates of the image of a chain under a morphism of formal direct sums. -/
theorem formalSumCoords_map {M N : Mat_ (Cob3l 0)} (f : M ⟶ N)
    (x : (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj M) (b : N.ι)
    (T : Finset (N.X b).smoothing.Loop) :
    formalSumCoords N (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map f).hom x) b T =
      ∑ a, ∑ S, formalSumCoords M x a S * Cob3l.khovanovCoeff (f a b) S T := by
  have h : (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map f ≫
      Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (N.X p)) b =
      ∑ a : M.ι, Limits.biproduct.π
        (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (M.X p)) a ≫
          (khovanovTQFT ⋙ GradedModuleCatB.forget).map (f a b) := by
    change Limits.biproduct.matrix
      (fun a b => (khovanovTQFT ⋙ GradedModuleCatB.forget).map (f a b)) ≫ _ = _
    rw [Limits.biproduct.matrix_π, Limits.biproduct.desc_eq]
  rw [formalSumCoords_apply]
  refine (congrFun ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x).trans
    ((LinearMap.congr_fun (ModuleCat.hom_sum _ _) x).trans (LinearMap.sum_apply _ _ _))) T).trans ?_
  refine (Finset.sum_apply T _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (Cob3l.apply_eq_sum_single
    ((khovanovTQFT ⋙ GradedModuleCatB.forget).map (f a b)).hom _ T).trans ?_
  exact Finset.sum_congr rfl fun S _ =>
    congrArg (fun v => v * Cob3l.khovanovCoeff (f a b) S T)
      (congrFun (formalSumCoords_apply M x a).symm S)

variable (k : Type) [CommRing k]

/-- The coordinates of the chains of a formal direct sum over `k`. -/
noncomputable def formalSumCoordsOver (M : Mat_ (Cob3l 0)) :
    (Mat_.lift (khovanovTQFTOver k ⋙ GradedModuleCatB.forget)).obj M ≃ₗ[k]
      ∀ p, Finset (M.X p).smoothing.Loop → k :=
  (ModuleCat.biproductIsoPi
    fun p => (khovanovTQFTOver k ⋙ GradedModuleCatB.forget).obj (M.X p)).toLinearEquiv

/-- The coordinates over `k` are the components. -/
theorem formalSumCoordsOver_apply (M : Mat_ (Cob3l 0))
    (x : (Mat_.lift (khovanovTQFTOver k ⋙ GradedModuleCatB.forget)).obj M) (p : M.ι) :
    formalSumCoordsOver k M x p =
      (Limits.biproduct.π
        (fun p => (khovanovTQFTOver k ⋙ GradedModuleCatB.forget).obj (M.X p)) p).hom x := by
  conv_rhs => rw [← (formalSumCoordsOver k M).symm_apply_apply x]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ModuleCat.biproductIsoPi_inv_comp_π
      (fun p => (khovanovTQFTOver k ⋙ GradedModuleCatB.forget).obj (M.X p)) p))
    (formalSumCoordsOver k M x)).symm

/-- The chains of a formal direct sum over `k` are those over the integers with coefficients
extended. -/
noncomputable def formalSumBaseChange (M : Mat_ (Cob3l 0)) :
    k ⊗[ℤ] (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj M ≃ₗ[k]
      (Mat_.lift (khovanovTQFTOver k ⋙ GradedModuleCatB.forget)).obj M :=
  letI := Classical.decEq M.ι
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl k k) (formalSumCoords M) ≪≫ₗ
    TensorProduct.piRight ℤ k k _ ≪≫ₗ
      LinearEquiv.piCongrRight (fun p : M.ι =>
        TensorProduct.piScalarRight ℤ k k (Finset (M.X p).smoothing.Loop)) ≪≫ₗ
        (formalSumCoordsOver k M).symm

/-- In coordinates, extending the coefficients is multiplication. -/
theorem formalSumBaseChange_tmul (M : Mat_ (Cob3l 0)) (r : k)
    (x : (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj M) (p : M.ι)
    (S : Finset (M.X p).smoothing.Loop) :
    formalSumCoordsOver k M (formalSumBaseChange k M (r ⊗ₜ[ℤ] x)) p S =
      r * (formalSumCoords M x p S : k) := by
  rw [formalSumBaseChange]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, zsmul_eq_mul]
  exact mul_comm _ _

/-- Extending the coefficients commutes with the morphisms of formal direct sums. -/
theorem formalSumBaseChange_map {M N : Mat_ (Cob3l 0)} (f : M ⟶ N)
    (t : k ⊗[ℤ] (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj M) :
    formalSumBaseChange k N
        (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map f).hom.baseChange k t) =
      ((Mat_.lift (khovanovTQFTOver k ⋙ GradedModuleCatB.forget)).map f).hom
        (formalSumBaseChange k M t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r x =>
    refine (formalSumCoordsOver k N).injective (funext fun b => funext fun T => ?_)
    rw [LinearMap.baseChange_tmul, formalSumBaseChange_tmul, formalSumCoords_map,
      formalSumCoordsOver_apply, π_lift_map_over, Int.cast_sum, Finset.mul_sum]
    refine Eq.symm ?_
    refine (Finset.sum_apply T _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [Int.cast_sum, Finset.mul_sum]
    refine (Cob3l.khovanovTQFTOver_map_apply k (f a b) _ T).trans
      (Finset.sum_congr rfl fun S _ => ?_)
    rw [← formalSumCoordsOver_apply, Int.cast_mul, ← mul_assoc]
    exact congrArg (· * _) (formalSumBaseChange_tmul k M r x a S)

/-- The chains over `k` of a formal complex are the integral ones with coefficients extended. -/
noncomputable def tqftChainsBaseChange (Ω : Kom (Mat_ (Cob3l 0))) (i : ℤ) :
    k ⊗[ℤ] (tqftComplex Ω).X i ≃ₗ[k] (tqftComplexOver k Ω).X i :=
  formalSumBaseChange k (Ω.obj.X i)

/-- Extending the coefficients commutes with the differentials of the complexes. -/
theorem tqftChainsBaseChange_d (Ω : Kom (Mat_ (Cob3l 0))) (i j : ℤ)
    (t : k ⊗[ℤ] (tqftComplex Ω).X i) :
    tqftChainsBaseChange k Ω j (((tqftComplex Ω).d i j).hom.baseChange k t) =
      ((tqftComplexOver k Ω).d i j).hom (tqftChainsBaseChange k Ω i t) :=
  formalSumBaseChange_map k (Ω.obj.d i j) t

/-- The homogeneous chains over `k` are the combinations of the integral ones. -/
theorem map_tqftChainsBaseChange_homogeneousChains (Ω : Kom (Mat_ (Cob3l 0))) (i q : ℤ) :
    ((homogeneousChains Ω i q).baseChange k).map (tqftChainsBaseChange k Ω i).toLinearMap =
      homogeneousChainsOver k Ω i q := by
  classical
  apply le_antisymm
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    induction u using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ha hb
    | tmul r z =>
      refine (mem_iInf_comap_π_iff_over k _ _ _).2 fun p S hS => ?_
      refine (Submodule.mem_iInf _).1 z.2 p S fun h0 => hS ?_
      refine (congrFun (formalSumCoordsOver_apply k (Ω.obj.X i) _ p) S).symm.trans ?_
      refine (formalSumBaseChange_tmul k (Ω.obj.X i) r z.1 p S).trans ?_
      exact (congrArg (fun v : ℤ => r * (v : k))
        ((congrFun (formalSumCoords_apply (Ω.obj.X i) z.1 p) S).trans h0)).trans (by simp)
  · intro y hy
    let C := formalSumCoords (Ω.obj.X i)
    let e : ∀ p : (Ω.obj.X i).ι, Finset ((Ω.obj.X i).X p).smoothing.Loop →
        (tqftComplex Ω).X i := fun p S => C.symm (Pi.single p (Pi.single S 1))
    refine ⟨∑ p, ∑ S, formalSumCoordsOver k (Ω.obj.X i) y p S ⊗ₜ[ℤ] e p S,
      Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun S _ => ?_, ?_⟩
    · by_cases hS : formalSumCoordsOver k (Ω.obj.X i) y p S = 0
      · rw [hS, TensorProduct.zero_tmul]
        exact Submodule.zero_mem _
      · refine Submodule.tmul_mem_baseChange_of_mem _ ((Submodule.mem_iInf _).2 fun p' T hT => ?_)
        have hq : ((Ω.obj.X i).X p).smoothing.stateDegree S = q :=
          (mem_iInf_comap_π_iff_over k _ _ _).1 hy p S fun h => hS
            ((congrFun (formalSumCoordsOver_apply k (Ω.obj.X i) y p) S).trans h)
        have hT' : (Pi.single p (Pi.single S 1) :
            ∀ p, Finset ((Ω.obj.X i).X p).smoothing.Loop → ℤ) p' T ≠ 0 := fun h => hT
          ((congrFun (formalSumCoords_apply (Ω.obj.X i) (e p S) p') T).symm.trans
            ((congrFun (congrFun (C.apply_symm_apply _) p') T).trans h))
        rcases eq_or_ne p' p with rfl | hp
        · rw [Pi.single_eq_same] at hT'
          rcases eq_or_ne T S with rfl | hTS
          · exact hq
          · exact absurd (Pi.single_eq_of_ne hTS _) hT'
        · exact absurd (by rw [Pi.single_eq_of_ne hp]; rfl) hT'
    · refine (formalSumCoordsOver k (Ω.obj.X i)).injective
        (funext fun p' => funext fun T => ?_)
      have h1 : ∀ p S, formalSumCoordsOver k (Ω.obj.X i)
          (tqftChainsBaseChange k Ω i (formalSumCoordsOver k (Ω.obj.X i) y p S ⊗ₜ[ℤ] e p S))
            p' T =
          formalSumCoordsOver k (Ω.obj.X i) y p S *
            (((Pi.single p (Pi.single S 1) :
              ∀ p, Finset ((Ω.obj.X i).X p).smoothing.Loop → ℤ) p' T : ℤ) : k) := fun p S =>
        (formalSumBaseChange_tmul k (Ω.obj.X i) _ (e p S) p' T).trans
          (congrArg (fun v : ℤ => _ * (v : k))
            (congrFun (congrFun (C.apply_symm_apply _) p') T))
      change formalSumCoordsOver k (Ω.obj.X i) (tqftChainsBaseChange k Ω i _) p' T = _
      simp only [map_sum]
      refine (congrFun (congrFun (map_sum (formalSumCoordsOver k (Ω.obj.X i)) _ _) p') T).trans ?_
      refine (congrFun (Finset.sum_apply p' _ _) T).trans ((Finset.sum_apply T _ _).trans ?_)
      refine (Finset.sum_congr rfl fun p _ =>
        (congrFun (congrFun (map_sum (formalSumCoordsOver k (Ω.obj.X i)) _ _) p') T).trans
          ((congrFun (Finset.sum_apply p' _ _) T).trans ((Finset.sum_apply T _ _).trans
            (Finset.sum_congr rfl fun S _ => h1 p S)))).trans ?_
      rw [Finset.sum_eq_single p' (fun p _ hp => Finset.sum_eq_zero fun S _ => by
          rw [Pi.single_eq_of_ne hp.symm]; simp) fun h => absurd (Finset.mem_univ _) h,
        Finset.sum_eq_single T (fun S _ hS => by
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hS.symm]; simp)
          fun h => absurd (Finset.mem_univ _) h]
      simp

variable [Module.Flat ℤ k]

/-- **Khovanov homology over a flat ring of coefficients**: the homology over `k` of a formal
complex over `Cob³/l(∅)` is the integral one with coefficients extended. -/
noncomputable def tqftHomologyBaseChange (X : KomH (Mat_ (Cob3l 0))) (i : ℤ) :
    k ⊗[ℤ] ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj X) ≃ₗ[k]
      (homology (khovanovTQFTOver k ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj X :=
  HomologicalComplex.homologyBaseChange (tqftComplex X.as) (tqftComplexOver k X.as)
    (tqftChainsBaseChange k X.as) (tqftChainsBaseChange_d k X.as) i

/-- The class of a cycle with coefficients in `k` goes to the class of its image. -/
theorem tqftHomologyBaseChange_π (Ω : Kom (Mat_ (Cob3l 0))) (i : ℤ)
    (x : k ⊗[ℤ] (tqftComplex Ω).cycles i) :
    tqftHomologyBaseChange k ⟨Ω⟩ i (((tqftComplex Ω).homologyπ i).hom.baseChange k x) =
      ((tqftComplexOver k Ω).homologyπ i).hom
        (HomologicalComplex.cyclesBaseChange (tqftComplex Ω) (tqftComplexOver k Ω)
          (tqftChainsBaseChange k Ω) (tqftChainsBaseChange_d k Ω) i x) :=
  HomologicalComplex.homologyBaseChange_π (tqftComplex Ω) (tqftComplexOver k Ω)
    (tqftChainsBaseChange k Ω) (tqftChainsBaseChange_d k Ω) i x

/-- The class of an integral cycle with a coefficient goes to the class of the cycle over `k`
whose chain is the chain of the integral one with that coefficient. -/
theorem tqftHomologyBaseChange_tmul (Ω : Kom (Mat_ (Cob3l 0))) (i : ℤ) (r : k)
    (z : (tqftComplex Ω).cycles i) (w : (tqftComplexOver k Ω).cycles i)
    (hw : ((tqftComplexOver k Ω).iCycles i).hom w =
      tqftChainsBaseChange k Ω i (r ⊗ₜ[ℤ] ((tqftComplex Ω).iCycles i).hom z)) :
    tqftHomologyBaseChange k ⟨Ω⟩ i (r ⊗ₜ[ℤ] ((tqftComplex Ω).homologyπ i).hom z) =
      ((tqftComplexOver k Ω).homologyπ i).hom w :=
  (tqftHomologyBaseChange_π k Ω i (r ⊗ₜ[ℤ] z)).trans (congrArg _
    ((ModuleCat.mono_iff_injective ((tqftComplexOver k Ω).iCycles i)).1 inferInstance
      ((HomologicalComplex.iCycles_cyclesBaseChange (tqftComplex Ω) (tqftComplexOver k Ω)
        (tqftChainsBaseChange k Ω) (tqftChainsBaseChange_d k Ω) i (r ⊗ₜ[ℤ] z)).trans hw.symm)))

/-- The isomorphism is natural in the formal complexes up to homotopy. -/
theorem tqftHomologyBaseChange_naturality {X Y : KomH (Mat_ (Cob3l 0))} (f : X ⟶ Y) (i : ℤ)
    (y : k ⊗[ℤ] ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj X)) :
    tqftHomologyBaseChange k Y i
        (((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
          f).hom.baseChange k y) =
      ((homology (khovanovTQFTOver k ⋙ inducedFunctor GradedModuleCatB.carrier) i).map f).hom
        (tqftHomologyBaseChange k X i y) := by
  obtain ⟨φ, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
  exact HomologicalComplex.homologyBaseChange_naturality (tqftComplex X.as)
    (tqftComplexOver k X.as) (tqftChainsBaseChange k X.as) (tqftChainsBaseChange_d k X.as)
    (tqftChainsBaseChange k Y.as) (tqftChainsBaseChange_d k Y.as)
    (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ.hom)
    (((Mat_.lift (khovanovTQFTOver k ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ.hom)
    (fun j => formalSumBaseChange_map k (φ.hom.f j)) i y

/-- **Parts onto parts**: the classes of the homogeneous cycles of degree `q` over `k` are the
combinations of those over the integers. -/
theorem map_tqftHomologyBaseChange_homologyPart (Ω : Kom (Mat_ (Cob3l 0))) (i q : ℤ) :
    ((homologyPart Ω i q).baseChange k).map (tqftHomologyBaseChange k ⟨Ω⟩ i).toLinearMap =
      homologyPartOver k Ω i q :=
  HomologicalComplex.map_homologyBaseChange_part (tqftComplex Ω) (tqftComplexOver k Ω)
    (tqftChainsBaseChange k Ω) (tqftChainsBaseChange_d k Ω) i _ _
    (map_tqftChainsBaseChange_homogeneousChains k Ω i q)

end BarNatan
