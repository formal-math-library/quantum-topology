import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableCompact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.TestingEdges
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaEvaluation
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.Lemmas.InfinityCat.LocalObjects.LocalSubcategory
import Canon.Lemmas.InfinityCat.SmallClosure

/-!
# Limit conditions of finite shape pass to filtered colimits of presheaves

The presheaves that carry a cocone of finite shape to a limit cone of spaces are the local objects
of one edge, from a finite colimit of representable presheaves to a representable one.  Both ends
are compact, so these presheaves are closed under small filtered colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.3.3.3.

## Main results

* `InfinityFoundations.isColimitCocone_opMap_of_filtered`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open scoped Cardinal

noncomputable section

namespace InfinityFoundations

open InfinityCat

/-- **Filtered colimits of presheaves keep limit cones of finite shape.**  If every value of a
filtered diagram of presheaves carries a cocone of finite shape to a colimit cocone in the
opposite of spaces, then so does its colimit. -/
theorem isColimitCocone_opMap_of_filtered {C : SSet.{w + 1}} [Quasicategory C]
    [∀ n, Small.{w} (C.obj n)] {U : SSet.{w + 1}} [U.Finite] (h : U ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hx : ι₁ ≫ h = SSet.const x) {K : SSet.{w + 1}} [∀ n, Small.{w} (K.obj n)]
    (hK : SSet.IsCardinalFiltered.{w} ℵ₀ K) {d : K ⊗ Δ[1] ⟶ presheaves.{w} C}
    {X : (presheaves.{w} C) _⦋0⦌} (hd : IsColimitCocone d X)
    (hk : ∀ k : K _⦋0⦌,
      IsColimitCocone (h ≫ LeftExactCone.opMap (homOfVertex ((ι₀ ≫ d).app _ k)))
        ((LeftExactCone.opMap (homOfVertex ((ι₀ ≫ d).app _ k))).app _ x)) :
    IsColimitCocone (h ≫ LeftExactCone.opMap (homOfVertex X))
      ((LeftExactCone.opMap (homOfVertex X)).app _ x) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  obtain ⟨j, hj⟩ := exists_isYonedaEmbedding C
  obtain ⟨χ, hχ⟩ := id hj.2
  obtain ⟨φ, -, hφ⟩ := exists_isYonedaEvaluation hj hχ
  have hU : ∀ n, Small.{w} (U.obj n) := small_obj_of_hasCardinalLT
    (hasCardinalLT_nonDegenerate_of_finite Cardinal.isRegular_aleph0)
  obtain ⟨s, hs, -, hedge⟩ := exists_edges_testing_cocones j hφ (ι := PUnit.{w + 2})
    (fun _ => U) (fun _ => hU) (fun _ => h) (fun _ => x) (fun _ => hx)
  have hends : ∀ t ∈ Set.range s, ∀ v : (Δ[1] : SSet.{w + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{w} ℵ₀ ((SSet.yonedaEquiv.symm t).app (op ⦋0⦌) v) := by
    rintro _ ⟨i, rfl⟩ v
    obtain ⟨hc, c, hcx, hp, hb, e, hhc, hse⟩ := hedge i
    rw [hse]
    obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    revert r
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [yonedaEquiv_symm_app_zero, (e.map (altSlice.forget _)).src_eq]
      rw [show (altSlice.forget _).app _ (altSlice.coconeVertex hc c hcx) = c from
        yonedaEquiv_const c]
      refine hhc.isCardinalCompact Cardinal.isRegular_aleph0
        (hasCardinalLT_nonDegenerate_of_finite Cardinal.isRegular_aleph0) fun t => ?_
      rw [← hp, ← Category.assoc]
      exact isCardinalCompact_app_of_isYonedaEmbedding hj le_rfl _
    · rw [yonedaEquiv_symm_app_one, (e.map (altSlice.forget _)).tgt_eq]
      rw [show (altSlice.forget _).app _ (altSlice.coconeVertexOf (h ≫ j) (j.app _ x) hp hb) =
        j.app _ x from yonedaEquiv_const _]
      exact isCardinalCompact_app_of_isYonedaEmbedding hj le_rfl _
  exact (hs X).1 (isLocalObject_of_isColimitCocone Cardinal.isRegular_aleph0 hends hK hd
    fun k => (hs _).2 fun _ => hk k) PUnit.unit

end InfinityFoundations
