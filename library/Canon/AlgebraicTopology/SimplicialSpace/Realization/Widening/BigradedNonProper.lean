import Canon.AlgebraicTopology.SimplicialSpace.Realization
import Mathlib.Topology.Order

namespace SimplicialSpaceWidening

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

def cechSierpinski : SimplicialObject TopCat.{0} where
  obj n := TopCat.of (Fin (n.unop.len + 1) → Prop)
  map θ := TopCat.ofHom ⟨fun x ↦ x ∘ θ.unop.toOrderHom, by fun_prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem not_isClosed_singleton_true : ¬ IsClosed ({True} : Set Prop) := by
  intro h
  have hmem : ({True} : Set Prop)ᶜ ∈ nhds False :=
    h.isOpen_compl.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at hmem
  have : True ∈ ({True} : Set Prop)ᶜ := hmem ▸ Set.mem_univ True
  exact this rfl

theorem not_isProper_cechSierpinski : ¬ cechSierpinski.IsProper := by
  intro hX
  obtain ⟨R, -⟩ := hX 0
  have hclosed : IsClosed (cechSierpinski.degenerateSubspace 0) := by
    rw [← R.preimage_u_zero]
    exact isClosed_singleton.preimage R.u.continuous
  let ψ : C(Prop, cechSierpinski _⦋0 + 1⦌) :=
    ⟨fun t k ↦ if k = 0 then True else t, continuous_pi fun k ↦ by
      by_cases hk : k = 0
      · simp only [hk, if_true]
        exact continuous_const
      · simp only [hk, if_false]
        exact continuous_id⟩
  have hpre : ψ ⁻¹' cechSierpinski.degenerateSubspace 0 = {True} := by
    ext t
    rw [SimplicialObject.degenerateSubspace, SSet.degenerate_eq_iUnion_range_σ]
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, x, hx⟩
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      change x _ = _ at h0 h1
      simp only [ψ] at h0 h1
      have e := Subsingleton.elim (α := Fin 1) ((SimplexCategory.σ i).op.unop.toOrderHom 1)
        ((SimplexCategory.σ i).op.unop.toOrderHom 0)
      have hx01 := congrArg (fun a : Fin 1 ↦ (x : Fin 1 → Prop) a) e
      exact (h1.symm.trans hx01).trans h0
    · rintro rfl
      refine ⟨0, fun _ ↦ True, funext fun k ↦ ?_⟩
      change True = if k = 0 then True else True
      rw [ite_self]
  exact not_isClosed_singleton_true (hpre ▸ hclosed.preimage ψ.continuous)

theorem bigradedHomology_cechSierpinski (k : ℤ → TopCat.{0} ⥤ AddCommGrpCat.{0}) (p : ℕ)
    (q : ℤ) :
    (SimplicialObject.bigradedHomology k p q).obj cechSierpinski =
      (AlgebraicTopology.AlternatingFaceMapComplex.obj
        (((SimplicialObject.whiskering _ _).obj (k q)).obj cechSierpinski)).homology p :=
  rfl

theorem nonempty_bigradedHomology_cechSierpinski_zero_iso (q : ℤ) :
    Nonempty ((SimplicialObject.bigradedHomology
      (fun _ ↦ (Functor.const TopCat.{0}).obj (AddCommGrpCat.of ℤ)) 0 q).obj cechSierpinski ≅
        AddCommGrpCat.of ℤ) := by
  let K : SimplicialObject AddCommGrpCat.{0} :=
    ((SimplicialObject.whiskering _ _).obj
      ((Functor.const TopCat.{0}).obj (AddCommGrpCat.of ℤ))).obj cechSierpinski
  let C := AlgebraicTopology.AlternatingFaceMapComplex.obj K
  have hδ : ∀ i : Fin 2, K.δ i = 𝟙 (AddCommGrpCat.of ℤ) := fun _ ↦ rfl
  have hd : C.d 1 0 = 0 := by
    change C.d (0 + 1) 0 = 0
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
    simp [Fin.sum_univ_two, hδ]
    abel
  change Nonempty (C.homology 0 ≅ C.X 0)
  exact ⟨(C.isoHomologyπ 1 0 (by simp) hd).symm ≪≫
    C.iCyclesIso 0 0 (by simp) (C.shape _ _ (by simp))⟩

end SimplicialSpaceWidening
