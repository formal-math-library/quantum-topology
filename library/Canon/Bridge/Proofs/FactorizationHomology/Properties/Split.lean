import Canon.Lemmas.FactorizationHomology.Properties.UnionsOfCubes

/-!
# Splitting unions of cubes in single cubes

Every family of unions of cubes receives the rectilinear morphism from the family of all its
cubes, one to a member, that puts them back in their unions.  Composition with it is bijective
on the rectilinear morphisms out of families of single cubes, continuously in a parameter.  So
the replacement of each family by that of its cubes is a map of the families of unions of cubes
to themselves, with a homotopy to the identity whose edges are coCartesian.

## Main results

* `FactorizationHomology.exists_split`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite Topology MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The families of unions of cubes are split in families of single cubes: a map to themselves
with all members single cubes and a homotopy from it to the identity whose edges are
coCartesian. -/
theorem exists_split (n : ℕ) :
    ∃ H : (cubeFamilies.{w} n : SSet.{w}) ⊗ Δ[1] ⟶ (cubeFamilies.{w} n : SSet.{w}),
      ι₁ ≫ H = 𝟙 _ ∧
      (∀ (v : (cubeFamilies.{w} n : SSet.{w}) _⦋0⦌)
          (p : Fin (FrOp.family ((ι₀ ≫ H).app _ v).1).card),
        (FrOp.family ((ι₀ ≫ H).app _ v).1).piece p = Sum.inl 1) ∧
      ∀ v : (cubeFamilies.{w} n : SSet.{w}) _⦋0⦌,
        IsCoCartesianEdge (cubeFamilies.proj.{w} n)
          (H.app (op ⦋1⦌) ((cubeFamilies.{w} n : SSet.{w}).σ 0 v, stdSimplex.objMk₁ 1)) := by
  choose O u hO hne hu hstr hr using RectFam.exists_singles.{w} (n := n)
  have h : ∀ (a b : RectFam.{w} n) (d : SimplexCategoryᵒᵖ)
      (z : (SimplicialCategory.sHom (O a) b).obj d),
      ∃! y : (SimplicialCategory.sHom (O a) (O b)).obj d,
        CoherentNerve.sComp y (CoherentNerve.constSimplex (u b) d) = z := fun a b _ z =>
    RectFam.existsUnique_sComp_of_isExact (hO a) (hne b) (hu b) (hr b (O a)) z
  refine ⟨RectFam.nerveIso.inv ▷ Δ[1] ≫ CoherentNerve.replacement h ≫ RectFam.nerveIso.hom,
    ?_, fun v p => ?_, fun v => ?_⟩
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, CoherentNerve.ι₁_comp_replacement,
      Category.id_comp, Iso.inv_hom_id]
  · exact hO _ p
  · obtain ⟨S, rfl⟩ : ∃ S, RectFam.nerveIso.hom.app _ S = v :=
      ⟨RectFam.nerveIso.inv.app _ v, congrArg (fun f => f.app _ v) RectFam.nerveIso.inv_hom_id⟩
    let T : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 1))) (RectFam.{w} n) := S
    have hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (u (T.obj ⟨⟨0⟩⟩)).1) ∈
        (cubeFamilies.{w} n).obj (op ⦋1⦌) := by
      rw [← RectFam.nerveMap_app_edge]
      exact RectFam.nerveMap_app_mem _ _
    refine (congrArg (IsCoCartesianEdge _) (Subtype.ext ?_)).mpr
      (RectFam.isCoCartesianEdge_of_isStrictlyCoCartesian _ (hstr (T.obj ⟨⟨0⟩⟩)) hm)
    have he : RectFam.nerveIso.inv.app (op ⦋1⦌)
        ((cubeFamilies.{w} n : SSet.{w}).σ 0 (RectFam.nerveIso.hom.app _ S)) =
        (SimplicialNerve (RectFam.{w} n)).σ 0 S :=
      (SSet.σ_naturality_apply RectFam.nerveIso.inv 0 _).trans (congrArg _
        (congrArg (fun f => f.app _ S) RectFam.nerveIso.hom_inv_id))
    refine (congrArg (fun e => RectFam.nerveMap.app _ ((CoherentNerve.replacement h).app (op ⦋1⦌)
      (e, stdSimplex.objMk₁ 1))) he).trans ?_
    exact (congrArg _ (CoherentNerve.replacement_app_edge h T)).trans
      (RectFam.nerveMap_app_edge _)

end FactorizationHomology
