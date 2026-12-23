import Canon.Export.Higher.ReedyFibrant
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.DiscreteWeightedLimit
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Examples of Reedy fibrant and non-fibrant simplicial spaces

A simplicial space with discrete levels is Reedy fibrant.  A constant simplicial space at a
connected Kan complex with two vertices is a Segal space and is not Reedy fibrant, as its
matching map at level `1` is a diagonal.

## Main results

* `Export.isReedyFibrant_comp_const`
* `Export.exists_isSegalSpace_and_not_isReedyFibrant`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Export

/-- A simplicial space with discrete levels is Reedy fibrant. -/
theorem isReedyFibrant_comp_const (K : SSet.{0}) :
    IsReedyFibrant (K ⋙ SimplicialObject.const Type) :=
  fun _ _ i _ ↦ ⟨inferInstance, inferInstance,
    SSet.DiscreteBisimplicial.rlp_J_weightedLimFlipObjMap K i⟩

/-- A constant simplicial space at a Kan complex with an edge between two different vertices is
not Reedy fibrant: the pair of that edge and a degenerate one does not lift along the diagonal. -/
theorem not_isReedyFibrant_const {K : SSet.{0}} (e : K _⦋1⦌) (he : K.δ 0 e ≠ K.δ 1 e) :
    ¬ IsReedyFibrant ((Functor.const SimplexCategoryᵒᵖ).obj K) := by
  intro h
  obtain ⟨_, _, h⟩ := h _ (boundary_ι_mem_I.{0} 1)
  replace h := (SSet.DiscreteBisimplicial.weightedLimFlipObjMap_stdSimplex_iff _ _ _).1 h
  let v := K.δ 1 e
  let t : ((Λ[1, 0] : SSet.{0}) : SSet.{0}) ⟶ K := SSet.const v
  -- at the vertex `0` of the weight the degenerate edge, at the vertex `1` the edge `e`
  let π : ∀ j, (∂Δ[1] : SSet.{0}).obj j → ((Δ[1] : SSet.{0}) ⟶ K) := fun j x ↦
    if SSet.stdSimplex.asOrderHom x.1 0 = 0 then SSet.const v else SSet.yonedaEquiv.symm e
  let b : (Δ[1] : SSet.{0}) ⟶
      (∂Δ[1] : SSet.{0}).weightedLimObjObj ((Functor.const SimplexCategoryᵒᵖ).obj K) :=
    ((∂Δ[1] : SSet.{0}).isLimitWeightedLimCone _).lift π fun j j' x f ↦ by
      refine Eq.trans (Category.comp_id _) ?_
      simp only [π]
      exact if_congr (by
        rw [SSet.DiscreteBisimplicial.boundary_one_apply_eq x 0 (f.unop.toOrderHom 0)]
        rfl) rfl rfl
  have hb : ∀ {j} (x : (∂Δ[1] : SSet.{0}).obj j), b ≫ (∂Δ[1] : SSet.{0}).weightedLimObjObjπ
      ((Functor.const SimplexCategoryᵒᵖ).obj K) x = π j x :=
    fun x ↦ Functor.isLimitWeightedLimCone_fac _ _ _ _ x
  let r := SSet.DiscreteBisimplicial.stdSimplexRestriction
    ((Functor.const SimplexCategoryᵒᵖ).obj K) (SSet.boundary.{0} 1).ι
  have hr : ∀ {j} (x : (∂Δ[1] : SSet.{0}).obj j), r ≫ (∂Δ[1] : SSet.{0}).weightedLimObjObjπ
      ((Functor.const SimplexCategoryᵒᵖ).obj K) x = 𝟙 K :=
    fun x ↦ Functor.isLimitWeightedLimCone_fac _ _ _ _ x
  have hι : ∀ f : (Δ[1] : SSet.{0}) ⟶ K, K.δ 1 (SSet.yonedaEquiv f) = v → Λ[1, 0].ι ≫ f = t := by
    intro f hf
    refine SSet.horn.hom_ext _ _ fun j hj ↦ ?_
    obtain rfl : j = 1 := by revert hj; fin_cases j <;> simp
    refine Eq.trans ?_ (hf.trans ((ConcreteCategory.congr_hom (K.map_id _) v).symm.trans
      (congrArg (fun g ↦ K.map g v) (Subsingleton.elim (α := op ⦋0⦌ ⟶ op ⦋0⦌) _ _))))
    obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
    rw [Equiv.apply_symm_apply]
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm a (SimplexCategory.δ 1)
  have sq : CommSq t Λ[1, 0].ι r b := ⟨Functor.weightedLimObjObj.hom_ext fun {j} x ↦ by
    rw [Category.assoc, Category.assoc, hr, hb]
    refine (Category.comp_id t).trans (Eq.symm ?_)
    simp only [π]
    split_ifs
    · exact SSet.comp_const _ v
    · exact hι _ (by rw [Equiv.apply_symm_apply])⟩
  have := h _ (horn_ι_mem_J.{0} 1 0)
  have hl : ∀ {j} (x : (∂Δ[1] : SSet.{0}).obj j), sq.lift = π j x := fun x ↦
    (Category.comp_id _).symm.trans ((congrArg (sq.lift ≫ ·) (hr x)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.fac_right).trans (hb x))))
  have hv : ∀ a : Fin 2, SSet.stdSimplex.obj₀Equiv.symm a ∈
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := fun a hs ↦ by
    have := Fintype.card_le_of_surjective _ hs
    simp at this
  have h0 := hl ⟨_, hv 0⟩
  have h1 := hl ⟨_, hv 1⟩
  simp only [π] at h0 h1
  rw [if_pos (by rfl)] at h0
  rw [if_neg (by decide)] at h1
  have h01 := congrArg SSet.yonedaEquiv (h1.symm.trans h0)
  rw [Equiv.apply_symm_apply] at h01
  refine he ?_
  rw [h01]
  change (K.map _) ((K.map _) v) = (K.map _) ((K.map _) v)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact congrArg (fun g ↦ K.map g v) (Subsingleton.elim (α := op ⦋0⦌ ⟶ op ⦋0⦌) _ _)

/-- The nerve of the codiscrete category on two points, as a constant simplicial space, is a
Segal space and is not Reedy fibrant, though its levels are Kan complexes. -/
theorem exists_isSegalSpace_and_not_isReedyFibrant :
    ∃ X : SimplicialObject SSet.{0}, HigherCat.IsSegalSpace X ∧ ¬ IsReedyFibrant X := by
  refine ⟨(Functor.const SimplexCategoryᵒᵖ).obj (nerve (Codiscrete Bool)), ⟨fun _ ↦
    HigherCat.kanComplex_nerve_codiscrete _, fun m n ↦ ?_⟩, ?_⟩
  · have hK : ∀ k, SSet.KanComplex
        (((Functor.const SimplexCategoryᵒᵖ).obj (nerve (Codiscrete Bool)) :
          SimplicialObject SSet.{0}) _⦋k⦌) := fun _ ↦ HigherCat.kanComplex_nerve_codiscrete _
    have := hK m
    have := hK n
    have := hK 0
    exact .of_isWeakEquivalence_lift rfl
      (HigherCat.isWeakEquivalence_hoPullback_lift_of_isWeakEquivalence _
        (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _))
  · refine not_isReedyFibrant_const
      (ComposableArrows.mk₁ (X₀ := Codiscrete.mk false) (X₁ := Codiscrete.mk true) ⟨⟩) fun h ↦ ?_
    exact Bool.false_ne_true
      (congrArg (fun F : ComposableArrows (Codiscrete Bool) 0 ↦ (F.obj 0).as) h).symm

end Export
