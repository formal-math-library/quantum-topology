import Canon.Lemmas.ComplementaryLemmas.StableBridge.Cubes

/-!
# Pushouts as strongly cocartesian cubes

In a quasicategory with pushouts two edges with the same source are sides of a pushout square, and
this square is a strongly cocartesian cube of dimension two.

## Main result

* `ComplementaryLemmas.exists_isStronglyCocartesianCube`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace ComplementaryLemmas

/-- **Pushouts as strongly cocartesian cubes.**  In a quasicategory with pushouts two edges with
the same source are sides of a strongly cocartesian cube of dimension two. -/
theorem exists_isStronglyCocartesianCube {X : SSet.{u}} [Quasicategory X]
    (hX : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) X) {x a b : X _⦋0⦌} (g : Edge x a)
    (h : Edge x b) :
    ∃ q : cube.{u} 2 ⟶ X, IsStronglyCocartesianCube q ∧
      q.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩) = x ∧ q.app (op ⦋0⦌) (nerveEquiv.symm ⟨{0}⟩) = a ∧
        q.app (op ⦋0⦌) (nerveEquiv.symm ⟨{1}⟩) = b := by
  obtain ⟨k, y, h₀, hh⟩ := hX (hornSpan g h)
  obtain ⟨z, hzs, -, hpo⟩ := exists_pushoutSquare
    ((isColimitCocone_whiskerRight_iff squareSpanIsoHorn k y hh.1).2 hh)
  rw [ι₀_comp_assoc, h₀] at hzs
  have hg : z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge := by
    refine (congrArg (fun φ ↦ φ.app _ spanUpperEdge) hzs).trans
      ((congrArg ((hornSpan g h).app _) spanToHorn_spanUpperEdge).trans ?_)
    rw [hornSpan, ← NatTrans.comp_app_apply, horn₂₀.isPushout.inl_desc]
    exact SSet.yonedaEquiv_symm_app_id _
  have hc : z.app _ (unitSquareVertex 0 1) = b := by
    refine (congrArg (fun φ ↦ φ.app _ spanLowerVertex) hzs).trans
      ((congrArg ((hornSpan g h).app _) spanToHorn_spanLowerVertex).trans ?_)
    rw [hornSpan, ← NatTrans.comp_app_apply, horn₂₀.isPushout.inr_desc]
    refine Eq.trans ?_ h.tgt_eq
    generalize h.edge = e
    obtain ⟨φ, rfl⟩ := SSet.yonedaEquiv.surjective e
    rw [Equiv.symm_apply_apply, δ_zero_yonedaEquiv]
  obtain ⟨q, rfl⟩ : ∃ q, squareCube ≫ q = z :=
    ⟨cubeSquare ≫ z, by rw [← Category.assoc, squareCube_cubeSquare, Category.id_comp]⟩
  refine ⟨q, (isStronglyCocartesianCube_iff_isPushoutSquare q).2 hpo, ?_, ?_, hc⟩
  · exact ((unitSquareEdge 0 0 1 0).map (squareCube ≫ q)).src_eq.symm.trans
      ((congrArg (X.δ 1) hg).trans g.src_eq)
  · exact ((unitSquareEdge 0 0 1 0).map (squareCube ≫ q)).tgt_eq.symm.trans
      ((congrArg (X.δ 0) hg).trans g.tgt_eq)

end ComplementaryLemmas
