import Canon.Lemmas.Export.Higher.TwoPointFunctorComplex

/-!
# The interval is not categorically contractible

Restriction along the map from the nerve of `Fin 2` to the point does not reach the identity of
that nerve up to isomorphism in the homotopy category of maps: the identity takes two values
which are not isomorphic.

## Main results

* `Export.not_essSurj_restriction_interval`
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Simplicial Opposite

namespace Export

/-- Restriction along the collapse of the interval is not essentially surjective on homotopy
categories of maps into the interval. -/
theorem not_essSurj_restriction_interval :
    ¬ (restriction (toUnit (nerve (Fin 2))) (nerve (Fin 2))).EssSurj := fun h ↦ by
  let N : SSet.{0} := nerve (Fin 2)
  let pt : Fin 2 → (𝟙_ SSet.{0} ⟶ N) := fun b ↦ SSet.const (nerveEquiv.symm b)
  let o : Fin 2 → SSet.hoFunctor.obj ((ihom (𝟙_ SSet.{0})).obj N) :=
    fun b ↦ (SSet.hoFunctor.obj.equiv _).symm (nameVertex (pt b))
  let i : SSet.hoFunctor.obj ((ihom N).obj N) :=
    (SSet.hoFunctor.obj.equiv _).symm (nameVertex (𝟙 N))
  let e := (restriction (toUnit N) N).objObjPreimageIso i
  let z := (restriction (toUnit N) N).objPreimage i
  have hF : ∀ b, restriction (toUnit N) N ⋙ restriction (pt b) N = 𝟭 _ := fun b ↦ by
    rw [← restriction_comp, toUnit_unique (pt b ≫ toUnit N) (𝟙 _), restriction_id]
  have hi : ∀ b, (restriction (pt b) N).obj i = o b := fun b ↦ by
    rw [restriction_obj, pre_nameVertex, Category.comp_id]
  have hz : ∀ b, Nonempty (z ≅ o b) := fun b ↦
    ⟨eqToIso (Functor.congr_obj (hF b) z).symm ≪≫ (restriction (pt b) N).mapIso e ≪≫
      eqToIso (hi b)⟩
  obtain ⟨a⟩ := hz 0
  obtain ⟨c⟩ := hz 1
  let G := (SSet.hoFunctor.map (pointEval (Q := N))).toFunctor ⋙ SSet.hoNerveTo (Fin 2)
  have hG : ∀ b, G.obj (o b) = b := fun b ↦ by
    refine (congrArg (fun w ↦ (SSet.hoNerveTo (Fin 2)).obj
      ((SSet.hoFunctor.obj.equiv N).symm w)) (?_ : pointEval.app (op ⦋0⦌) (nameVertex (pt b)) =
        nerveEquiv.symm b)).trans (SSet.hoNerveTo_obj b)
    rw [pointEval_nameVertex]
    exact (congrArg (fun w : ⦋0⦌ ⟶ ⦋0⦌ ↦ N.map w.op (nerveEquiv.symm b))
      (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))).trans
        (Functor.map_id_apply N _ _)
  have m := eqToHom (hG 1).symm ≫ G.map (c.inv ≫ a.hom) ≫ eqToHom (hG 0)
  exact absurd (leOfHom m) (by decide)

end Export
