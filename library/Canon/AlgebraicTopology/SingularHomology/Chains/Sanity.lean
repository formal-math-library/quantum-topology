import Canon.AlgebraicTopology.SingularHomology.Chains
import Canon.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Finsupp

section

open CategoryTheory Simplicial Opposite

universe u

namespace TopCat

theorem singularBoundary_single (X : TopCat.{u}) (n : ℕ) (σ : (toSSet.obj X) _⦋n + 1⦌) :
    X.singularBoundary n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2),
        ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single ((toSSet.obj X).δ i σ) 1 := by
  simp only [singularBoundary, Finsupp.linearCombination_single, one_smul]

theorem pushChain_id {X : TopCat.{u}} (k : ℕ) (c : X.SingularChain k) :
    pushChain (𝟙 X) k c = c := by
  simp only [pushChain, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_id

theorem pushChain_comp {X Y Z : TopCat.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (k : ℕ)
    (c : X.SingularChain k) : pushChain ψ k (pushChain φ k c) = pushChain (φ ≫ ψ) k c := by
  simp only [pushChain, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, Functor.map_comp]
  rfl

theorem singularBoundary_pushChain {X Y : TopCat.{u}} (φ : X ⟶ Y) (k : ℕ)
    (c : X.SingularChain (k + 1)) :
    Y.singularBoundary k (pushChain φ (k + 1) c) = pushChain φ k (X.singularBoundary k c) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
  congr 1
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [singularBoundary, pushChain, LinearMap.comp_apply, Finsupp.lsingle_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearCombination_single,
    one_smul, map_sum, map_zsmul]
  rfl

noncomputable def chainsFreeZ : Type u ⥤ ModuleCat.{u} ℤ where
  obj S := ModuleCat.of ℤ (S →₀ ℤ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ f)
  map_id S := by ext : 1; exact Finsupp.lmapDomain_id ℤ ℤ
  map_comp f g := by ext : 1; exact Finsupp.lmapDomain_comp ℤ ℤ f g

abbrev chainsPt : TopCat.{u} := TopCat.of PUnit.{u + 1}

abbrev ChainsPtSimplex (k : ℕ) : Type u :=
  (toSSet.obj chainsPt.{u}) _⦋k⦌

noncomputable instance chainsPtSimplexUnique (k : ℕ) : Unique (ChainsPtSimplex.{u} k) where
  default := ⟨TopCat.ofHom (ContinuousMap.const _ PUnit.unit)⟩
  uniq σ := by
    rcases σ with ⟨σ⟩
    congr 1

theorem singularBoundary_apply_eq_objD (X : TopCat.{u}) (n : ℕ) (c : X.SingularChain (n + 1)) :
    X.singularBoundary n c = (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (toSSet.obj X ⋙ chainsFreeZ) n).hom c := by
  let S := fun k : ℕ => (toSSet.obj X).obj (op (SimplexCategory.mk k))
  let F : (S (n + 1) →₀ ℤ) →+ (S n →₀ ℤ) := (X.singularBoundary n).toAddMonoidHom
  let G : (S (n + 1) →₀ ℤ) →+ (S n →₀ ℤ) :=
    (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (toSSet.obj X ⋙ chainsFreeZ) n).hom.toAddMonoidHom
  have hFG : F = G := by
    apply Finsupp.addHom_ext
    intro σ m
    change X.singularBoundary n (Finsupp.single σ m) =
      (AlgebraicTopology.AlternatingFaceMapComplex.objD
        (toSSet.obj X ⋙ chainsFreeZ) n).hom (Finsupp.single σ m)
    rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, ModuleCat.hom_sum]
    erw [LinearMap.sum_apply]
    unfold singularBoundary
    simp only [SimplicialObject.δ, Finsupp.linearCombination_single, Finset.smul_sum,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [ModuleCat.hom_zsmul]
    change _ = (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain ℤ ℤ _ (Finsupp.single σ m)
    simp [Finsupp.smul_single, mul_comm]
  exact DFunLike.congr_fun hFG c

theorem singularBoundary_comp_singularBoundary (X : TopCat.{u}) (n : ℕ) :
    (X.singularBoundary n).comp (X.singularBoundary (n + 1)) = 0 := by
  refine LinearMap.ext fun c => ?_
  rw [LinearMap.comp_apply, singularBoundary_apply_eq_objD, singularBoundary_apply_eq_objD]
  have h := congrArg (fun φ => φ.hom c)
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (toSSet.obj X ⋙ chainsFreeZ) n)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
  exact h

theorem subsingleton_singularChain_empty (n : ℕ) :
    Subsingleton ((TopCat.of PEmpty.{u + 1}).SingularChain n) := by
  unfold SingularChain
  have : IsEmpty ((toSSet.obj (TopCat.of PEmpty.{u + 1})).obj (op ⟨n⟩)) := by
    constructor
    intro σ
    dsimp [toSSet] at σ
    obtain ⟨p⟩ : Nonempty (SimplexCategory.toTop.{u}.obj (SimplexCategory.mk n)) :=
      inferInstance
    exact (σ.down.hom p).elim
  infer_instance

theorem singularChain_pt_eval_bijective (n : ℕ) :
    Function.Bijective fun c : chainsPt.{u}.SingularChain n => c default :=
  (Finsupp.uniqueLinearEquiv ℤ ℤ (default : ChainsPtSimplex.{u} n)).bijective

theorem singularBoundary_pt_zero : chainsPt.{u}.singularBoundary 0 = 0 := by
  unfold singularBoundary
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp [Fin.sum_univ_two]
  rw [add_neg_eq_zero]
  exact congrArg (Finsupp.single · (1 : ℤ)) (Subsingleton.elim _ _)

theorem singularBoundary_pt_single :
    chainsPt.{u}.singularBoundary 1 (Finsupp.single (default : ChainsPtSimplex.{u} 2) 1) =
      Finsupp.single (default : ChainsPtSimplex.{u} 1) 1 := by
  unfold singularBoundary
  have e : ∀ x : ChainsPtSimplex.{u} 1, Finsupp.single x (1 : ℤ) = Finsupp.single default 1 :=
    fun x => by rw [Subsingleton.elim x default]
  simp [Fin.sum_univ_three]
  simp only [e]
  simp

theorem singularBoundary_pt_one_bijective :
    Function.Bijective (chainsPt.{u}.singularBoundary 1) := by
  have hcomp : (fun c : chainsPt.{u}.SingularChain 1 => c default) ∘
      chainsPt.{u}.singularBoundary 1 = fun c : chainsPt.{u}.SingularChain 2 => c default := by
    funext c
    change chainsPt.{u}.singularBoundary 1 c default = c default
    conv_lhs => rw [Finsupp.unique_single c]
    rw [← Finsupp.smul_single_one, map_zsmul, singularBoundary_pt_single,
      Finsupp.smul_single_one, Finsupp.single_eq_same]
  refine (Function.Bijective.of_comp_iff' (singularChain_pt_eval_bijective.{u} 1) _).mp ?_
  rw [hcomp]
  exact singularChain_pt_eval_bijective.{u} 2

theorem singularBoundary_pt_one_ne_zero : chainsPt.{u}.singularBoundary 1 ≠ 0 := by
  intro h
  have := singularBoundary_pt_single.{u}
  rw [h, LinearMap.zero_apply] at this
  exact one_ne_zero (Finsupp.single_eq_zero.mp this.symm)

theorem pushChain_toPt_single (X : TopCat.{u}) (n : ℕ) (σ : (toSSet.obj X) _⦋n⦌) :
    pushChain (TopCat.ofHom (ContinuousMap.const X PUnit.unit) : X ⟶ chainsPt.{u}) n
        (Finsupp.single σ 1) =
      Finsupp.single (default : ChainsPtSimplex.{u} n) 1 := by
  simp only [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg (Finsupp.single · (1 : ℤ)) (Subsingleton.elim _ _)

theorem pushChain_not_vertex :
    pushChain (TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩ :
        TopCat.of Bool ⟶ TopCat.of Bool) 0
        (Finsupp.single (⟨TopCat.ofHom (ContinuousMap.const _ true)⟩ :
          (toSSet.obj (TopCat.of Bool)) _⦋0⦌) 1)
        ⟨TopCat.ofHom (ContinuousMap.const _ false)⟩ = 1 ∧
    pushChain (TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩ :
        TopCat.of Bool ⟶ TopCat.of Bool) 0
        (Finsupp.single (⟨TopCat.ofHom (ContinuousMap.const _ true)⟩ :
          (toSSet.obj (TopCat.of Bool)) _⦋0⦌) 1)
        ⟨TopCat.ofHom (ContinuousMap.const _ true)⟩ = 0 := by
  have hmap : (toSSet.map (TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩ :
      TopCat.of Bool ⟶ TopCat.of Bool)).app (op ⦋0⦌)
        ⟨TopCat.ofHom (ContinuousMap.const _ true)⟩ =
      ⟨TopCat.ofHom (ContinuousMap.const _ false)⟩ := rfl
  obtain ⟨p⟩ : Nonempty (SimplexCategory.toTop.{0}.obj ⦋0⦌) := inferInstance
  have hne : (⟨TopCat.ofHom (ContinuousMap.const _ false)⟩ :
      (toSSet.obj (TopCat.of Bool)) _⦋0⦌) ≠ ⟨TopCat.ofHom (ContinuousMap.const _ true)⟩ :=
    fun h => Bool.false_ne_true (congrArg (fun σ => σ.down.hom p) h)
  simp only [pushChain, Finsupp.lmapDomain_apply]
  erw [Finsupp.mapDomain_single, hmap]
  exact ⟨Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm⟩

noncomputable def toSingularChainComplex (X : TopCat.{0}) (n : ℕ) :
    X.SingularChain n ≃ₗ[ℤ] ((singularChainComplex ℤ).obj X).X n :=
  letI := Classical.decEq ((toSSet.obj X) _⦋n⦌)
  (finsuppLEquivDirectSum ℤ ℤ _).trans
    (ModuleCat.coprodIsoDirectSum
      (fun _ : (toSSet.obj X) _⦋n⦌ ↦ ModuleCat.of ℤ ℤ)).symm.toLinearEquiv

theorem toSingularChainComplex_single (X : TopCat.{0}) (n : ℕ) (σ : (toSSet.obj X) _⦋n⦌)
    (m : ℤ) :
    toSingularChainComplex X n (Finsupp.single σ m : X.SingularChain n) =
      ((toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom m := by
  let _ := Classical.decEq ((toSSet.obj X) _⦋n⦌)
  have h1 := ModuleCat.lof_coprodIsoDirectSum_inv_apply
    (fun _ : (toSSet.obj X) _⦋n⦌ ↦ ModuleCat.of ℤ ℤ) σ m
  have h2 := finsuppLEquivDirectSum_single ℤ ℤ ((toSSet.obj X) _⦋n⦌) σ m
  change (ModuleCat.coprodIsoDirectSum
      (fun _ : (toSSet.obj X) _⦋n⦌ ↦ ModuleCat.of ℤ ℤ)).inv.hom
    (finsuppLEquivDirectSum ℤ ℤ ((toSSet.obj X) _⦋n⦌) (Finsupp.single σ m)) = _
  rw [h2]
  exact h1

theorem singularBoundary_toSingularChainComplex (X : TopCat.{0}) (n : ℕ)
    (c : X.SingularChain (n + 1)) :
    (((singularChainComplex ℤ).obj X).d (n + 1) n).hom (toSingularChainComplex X (n + 1) c) =
      toSingularChainComplex X n (X.singularBoundary n c) := by
  have key : ∀ σ : (toSSet.obj X) _⦋n + 1⦌,
      (((singularChainComplex ℤ).obj X).d (n + 1) n).hom
        (toSingularChainComplex X (n + 1) (Finsupp.single σ 1)) =
      toSingularChainComplex X n (X.singularBoundary n (Finsupp.single σ 1)) := by
    intro σ
    have h := congrArg (fun f ↦ f.hom (1 : ℤ))
      (SSet.ιChainComplex_d (toSSet.obj X) (ModuleCat.of ℤ ℤ) σ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
      LinearMap.sum_apply, ModuleCat.hom_zsmul] at h
    refine (congrArg _ (toSingularChainComplex_single X (n + 1) σ 1)).trans (h.trans ?_)
    simp only [singularBoundary, Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul,
      toSingularChainComplex_single]
    rfl
  have hlin : (((singularChainComplex ℤ).obj X).d (n + 1) n).hom.comp
      (toSingularChainComplex X (n + 1)).toLinearMap =
      (toSingularChainComplex X n).toLinearMap.comp (X.singularBoundary n) :=
    Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring (key σ)
  exact DFunLike.congr_fun hlin c

theorem pushChain_toSingularChainComplex {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : X.SingularChain n) :
    (((singularChainComplex ℤ).map f).f n).hom (toSingularChainComplex X n c) =
      toSingularChainComplex Y n (pushChain f n c) := by
  have key : ∀ σ : (toSSet.obj X) _⦋n⦌,
      (((singularChainComplex ℤ).map f).f n).hom
        (toSingularChainComplex X n (Finsupp.single σ 1)) =
      toSingularChainComplex Y n (pushChain f n (Finsupp.single σ 1)) := by
    intro σ
    have h := congrArg (fun f ↦ f.hom (1 : ℤ))
      (SSet.ι_chainComplexMap_f (toSSet.obj X) (toSSet.obj Y) (toSSet.map f)
        (ModuleCat.of ℤ ℤ) σ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    refine (congrArg _ (toSingularChainComplex_single X n σ 1)).trans (h.trans ?_)
    simp only [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      toSingularChainComplex_single]
  have hlin : (((singularChainComplex ℤ).map f).f n).hom.comp
      (toSingularChainComplex X n).toLinearMap =
      (toSingularChainComplex Y n).toLinearMap.comp (pushChain f n) :=
    Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring (key σ)
  exact DFunLike.congr_fun hlin c

end TopCat

end
