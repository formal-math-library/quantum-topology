import Canon.CobordismLurie.FirstHoCat
import Canon.HigherCat.CompleteSegalSpace
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Isomorphic objects of a complete first direction

When the levels `Y_{m, 0, …, 0}` form a complete Segal space, two objects are isomorphic in
`FirstHoCat Y` exactly when they lie in one path component of the space of objects.

## Main results

* `CobordismLurie.FirstHoCat.π₀_eq_of_iso`, `nonempty_iso_iff_of_complete`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie.FirstHoCat

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 1)} {h : IsSegalSpace Y.zeroSlice}

/-- In a complete Segal space isomorphic objects have the same component as points of level
`0`. -/
theorem π₀_objZero_eq_of_iso (hc : IsCompleteSegalSpace Y.zeroSlice) {a b : FirstHoCat Y h}
    (i : a ≅ b) : SSet.π₀.mk (Y.objZero a.obj) = SSet.π₀.mk (Y.objZero b.obj) := by
  obtain ⟨k, hk⟩ := SSet.π₀.mk_surjective (i.hom : a.Hom b)
  obtain ⟨e, P, Q, hP₀, hP₁, hQ₀, hQ₁, hkP⟩ :=
    mapSpace.exists_eq_pathPoint Y.zeroSlice (SSet.yonedaEquiv.symm k)
  have he : IsInvertible Y.zeroSlice e := by
    refine (isInvertible_iff_pathPoint Y.zeroSlice h.1 e P Q hP₀ hP₁ hQ₀ hQ₁).2 ?_
    rw [← hkP, Equiv.apply_symm_apply, hk]
    exact ⟨⟨_, (congrArg (IsComposite Y.zeroSlice i.hom i.inv) i.hom_inv_id).mp
        (isComposite_comp i.hom i.inv)⟩,
      _, (congrArg (IsComposite Y.zeroSlice i.inv i.hom) i.inv_hom_id).mp
        (isComposite_comp i.inv i.hom)⟩
  have hmem : e ∈ (invSpace Y.zeroSlice).obj (op ⦋0⦌) := fun j => by
    rwa [show SimplexCategory.const ⦋0⦌ ⦋0⦌ j = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id_apply]
  obtain ⟨c, hz⟩ := hc.2.bijective_mapπ₀.2 (SSet.π₀.mk (X := invSpace Y.zeroSlice) ⟨e, hmem⟩)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hz
  have he' : SSet.π₀.mk e = SSet.π₀.mk ((Y.zeroSlice.σ 0).app (op ⦋0⦌) z) :=
    (SSet.mapπ₀_mk (invSpace Y.zeroSlice).ι _).symm.trans
      ((congrArg (SSet.mapπ₀ (invSpace Y.zeroSlice).ι) hz.symm).trans
        (SSet.mapπ₀_mk (invSpace Y.zeroSlice).ι _))
  have hv : ∀ j, SSet.π₀.mk
      ((Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) e) =
        SSet.π₀.mk z := fun j => by
    refine ((SSet.mapπ₀_mk (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) _).symm.trans
      ((congrArg (SSet.mapπ₀ _) he').trans (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk ?_)
    show (Y.zeroSlice.map (SimplexCategory.σ 0).op ≫ Y.zeroSlice.map _).app (op ⦋0⦌) z = z
    rw [← Functor.map_comp, ← op_comp,
      show SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 _ from Subsingleton.elim _ _,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  have hP := edgeOfEndpoints P hP₀ hP₁
  have hQ := edgeOfEndpoints Q hQ₀ hQ₁
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hP hQ
  exact ((SSet.π₀.sound hP).symm.trans (hv 0)).trans ((hv 1).symm.trans (SSet.π₀.sound hQ))

/-- In a complete Segal space isomorphic objects lie in one component. -/
theorem π₀_eq_of_iso (hc : IsCompleteSegalSpace Y.zeroSlice) {a b : FirstHoCat Y h} (i : a ≅ b) :
    SSet.π₀.mk a.obj = SSet.π₀.mk b.obj := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun j => Fin.cases (𝟙 _) (fun _ => 𝟙 _) j
  let t := toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  have hg : ∀ x : Y.Obj, (Y.map g.op).app (op ⦋0⦌) (Y.objZero x) = x := fun x => by
    show (Y.map t.op ≫ Y.map g.op).app (op ⦋0⦌) x = x
    rw [← Y.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ t) (𝟙 _), op_id, Y.map_id]
    rfl
  have e := ((SSet.mapπ₀_mk (Y.map g.op) _).symm.trans
    (congrArg (SSet.mapπ₀ (Y.map g.op)) (π₀_objZero_eq_of_iso hc i))).trans
      (SSet.mapπ₀_mk (Y.map g.op) _)
  rwa [hg, hg] at e

/-- When the first direction is complete and the space of objects is a Kan complex, the
isomorphism classes of objects are its path components. -/
theorem nonempty_iso_iff_of_complete (hc : IsCompleteSegalSpace Y.zeroSlice)
    [SSet.KanComplex (Y.obj (op (zeroIndex (n + 1))))] (a b : FirstHoCat Y h) :
    Nonempty (a ≅ b) ↔ SSet.π₀.mk a.obj = SSet.π₀.mk b.obj := by
  refine ⟨fun ⟨i⟩ => π₀_eq_of_iso hc i, fun e => ?_⟩
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ e
  obtain ⟨f, g, t, t', h₁, h₂, h₃, h₄, h₅, ⟨e'⟩⟩ := exists_inverse_arrows_of_edge Y.zeroSlice
    (γ.map (Y.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))
  exact ⟨⟨SSet.π₀.mk f, SSet.π₀.mk g,
    comp_eq (a := a) (b := b) (c := a)
      ⟨t, congrArg SSet.π₀.mk h₁, congrArg SSet.π₀.mk h₂, congrArg SSet.π₀.mk h₃⟩,
    comp_eq (a := b) (b := a) (c := b)
      ⟨t', congrArg SSet.π₀.mk h₄, congrArg SSet.π₀.mk h₅, SSet.π₀.sound e'⟩⟩⟩

end CobordismLurie.FirstHoCat
