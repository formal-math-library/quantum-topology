import Canon.Lemmas.CobordismLow.Equivariant.ExtendedRetraction
import Canon.Lemmas.HigherCat.ExtendedSingular

/-!
# Restriction from extended to standard simplices lifts against boundaries

A simplex on the standard simplex, given on each face as the restriction of a simplex on the
extended face, comes from a simplex on the extended simplex with these faces: so the restriction
map from the extended singular complex to the singular simplicial set is a trivial fibration.

## Main results

* `CobordismLurie.SpaceModel.hasLiftingProperty_boundary_toSing`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace CobordismLurie.SpaceModel

/-- The faces of a map from the boundary of a simplex agree where two coordinates vanish. -/
theorem faceProj_eq_of_boundary {Z : Type w} [TopologicalSpace Z] {l : ℕ}
    (f : (∂Δ[l + 1] : SSet.{w}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Z)
    (σ : Fin (l + 2) → C(ExtSimplex l, Z))
    (hσ : ∀ j, σ j = SSet.yonedaEquiv (SSet.boundary.ι j ≫ f))
    (j k : Fin (l + 2)) (y : ExtSimplex (l + 1)) (hyj : y.1 j = 0) (hyk : y.1 k = 0) :
    σ j (ExtSimplex.faceProj j y) = σ k (ExtSimplex.faceProj k y) := by
  wlog hjk : j < k generalizing j k
  · rcases (not_lt.1 hjk).eq_or_lt with rfl | h
    · rfl
    · exact (this k j hyk hyj h).symm
  obtain _ | n := l
  · exfalso
    have h2 := y.2
    fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_two]
  · have hδ : SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ SSet.boundary.ι j =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ SSet.boundary.ι.{w} k := by
      rw [← cancel_mono (∂Δ[n + 2] : (Δ[n + 2] : SSet.{w}).Subcomplex).ι]
      simp only [Category.assoc, SSet.boundary.ι_ι]
      exact (Eq.symm (SSet.stdSimplex.δ_comp_δ' (i := j.castPred (Fin.ne_last_of_lt hjk))
        (j := k) (by simpa using hjk)))
    have hc := congrArg (fun d => SSet.yonedaEquiv (d ≫ f)) hδ
    simp only [Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp, ← hσ] at hc
    have hu := ExtSimplex.map_faceProj j y hyj
    have hu0 : (ExtSimplex.faceProj j y).1 (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
      have := ExtSimplex.map_succAbove_val_succAbove j (ExtSimplex.faceProj j y)
        (k.pred (Fin.ne_zero_of_lt hjk))
      rw [hu, Fin.succAbove_pred_of_lt j k hjk] at this
      rw [← this, hyk]
    have hw := ExtSimplex.map_faceProj _ _ hu0
    set v := ExtSimplex.faceProj (k.pred (Fin.ne_zero_of_lt hjk)) (ExtSimplex.faceProj j y)
    have hk' : ExtSimplex.faceProj k y =
        ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove v := by
      rw [← ExtSimplex.faceProj_map k
        (ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove v),
        map_succAbove_map_succAbove j k hjk v, hw, hu]
    rw [hk', ← hw]
    exact congrArg (fun τ : C(ExtSimplex n, Z) => τ v) hc

/-- **Restriction to standard simplices lifts against the boundaries of simplices.** -/
theorem hasLiftingProperty_boundary_toSing (Z : Type w) [TopologicalSpace Z] (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).ι (extSing.toSing Z) := by
  refine ⟨fun {f b} sq => ?_⟩
  let g : C(stdSimplex ℝ (Fin (n + 1)), Z) :=
    (TopCat.of Z).toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv b)
  obtain _ | l := n
  · let σ : (ContinuousMap.yonedaPresheaf extSimplexTop Z) _⦋0⦌ :=
      g.comp ⟨ExtSimplex.toStdSimplex, ExtSimplex.continuous_toStdSimplex⟩
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm σ, SSet.boundary.hom_ext₀, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply ((TopCat.of Z).toSSetObjEquiv (op ⦋0⦌)).injective
    ext x
    exact (extSing.toSing_app_apply (op ⦋0⦌) σ x).trans
      (congrArg g (ExtSimplex.toStdSimplex_ofStdSimplex x))
  · let a : Fin (l + 2) → C(ExtSimplex l, Z) := fun j =>
      SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
    have hga : ∀ (j : Fin (l + 2)) (z : stdSimplex ℝ (Fin (l + 1))),
        g (stdSimplex.map j.succAbove z) = a j (ExtSimplex.ofStdSimplex z) := by
      intro j z
      have h : SSet.stdSimplex.δ j ≫ b = SSet.boundary.ι j ≫ f ≫ extSing.toSing Z := by
        rw [sq.w, ← Category.assoc, SSet.boundary.ι_ι]
      have h2 := congrArg SSet.yonedaEquiv h
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h2
      refine (toSSet_map_apply (TopCat.of Z) (SimplexCategory.δ j).op _ z).symm.trans ?_
      exact (congrArg (fun t => (TopCat.of Z).toSSetObjEquiv (op ⦋l⦌) t z) h2).trans
        (extSing.toSing_app_apply (op ⦋l⦌) _ z)
    have hg : ∀ (j : Fin (l + 2)) (y : stdSimplex ℝ (Fin (l + 2))), y.1 j = 0 →
        g y = a j (ExtSimplex.faceProj j (ExtSimplex.ofStdSimplex y)) := by
      intro j y hy
      let u := ExtSimplex.faceProj j (ExtSimplex.ofStdSimplex y)
      have hu : ExtSimplex.map j.succAbove u = ExtSimplex.ofStdSimplex y :=
        ExtSimplex.map_faceProj j _ hy
      have hpos : ∀ i, 0 ≤ u.1 i := fun i => by
        rw [← ExtSimplex.map_succAbove_val_succAbove j u i, hu]
        exact y.2.1 _
      let z : stdSimplex ℝ (Fin (l + 1)) := ⟨u.1, hpos, u.2⟩
      have hz : stdSimplex.map j.succAbove z = y :=
        Subtype.ext ((congrArg Subtype.val (ExtSimplex.map_ofStdSimplex j.succAbove z)).symm.trans
          (congrArg Subtype.val hu))
      conv_lhs => rw [← hz]
      exact hga j z
    obtain ⟨τ, hτg, hτa, -⟩ := CobordismLow.exists_extSimplex_extension g a
      (faceProj_eq_of_boundary f a fun _ => rfl) hg
    let τ' : (ContinuousMap.yonedaPresheaf extSimplexTop Z) _⦋l + 1⦌ := τ
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm τ'
        fac_left := SSet.boundary.hom_ext fun j => ?_
        fac_right := ?_ }
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
      exact ContinuousMap.ext fun z => hτa j z
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      apply ((TopCat.of Z).toSSetObjEquiv (op ⦋l + 1⦌)).injective
      ext x
      exact (extSing.toSing_app_apply (op ⦋l + 1⦌) τ x).trans (hτg x)

end CobordismLurie.SpaceModel
