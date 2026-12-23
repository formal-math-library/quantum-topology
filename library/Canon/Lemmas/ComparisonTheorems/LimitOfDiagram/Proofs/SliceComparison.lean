import Canon.Bridge.Proofs.Export.Higher.CofinalBaseChange
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ValueInvariance
import Canon.InfinityFoundations.MappingSpace
import Canon.Lemmas.ComparisonTheorems.LimitOfDiagram.FatSlicePullback
import Canon.Lemmas.ComparisonTheorems.LimitOfDiagram.Proofs.FinalTransfer
import Canon.Lemmas.ComparisonTheorems.LimitOfDiagram.Proofs.PulledBackInverse
import Canon.Lemmas.Links2.Proofs.Quasicategory.OverVertex

/-!
# The slice over a diagram and the cone space

For a diagram `p : K ⟶ X` the pullback of the slice of `Fun(K, X)` over the vertex `p`, along the
constant-diagram map, maps to the simplicial set of cones over `p`.  On objects this map is the
identity: it keeps the apex and the natural transformation.  If `X` is a quasicategory, it has an
inverse up to homotopies over `X`, so it preserves and reflects final objects.

## Main definitions and results

* `ComparisonTheorems.LimitOfDiagram.toConeSpace`: the map.
* `ComparisonTheorems.LimitOfDiagram.coneCylinder_toConeSpace`: it keeps the natural transformation.
* `ComparisonTheorems.LimitOfDiagram.exists_inverse_toConeSpace`: its inverse.
* `ComparisonTheorems.LimitOfDiagram.isStronglyFinal_iff_isLimitCone_toConeSpace`: the final objects of
  the slice are the limits.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SSet InfinityCat Published2.Links.Quasicategory

namespace ComparisonTheorems.LimitOfDiagram

variable {K X : SSet.{u}}

/-- The pullback of the slice over `p` is also one of the slice whose simplices are those of one
dimension more that end at `p`. -/
theorem isPullback_overVertex (p : K ⟶ X) :
    IsPullback (pullback.fst (Export.sliceOverVertexForget (diagramVertex p)) (constDiagram K X) ≫
        (overVertexIso (diagramVertex p)).inv) (pullback.snd _ _)
      (overVertex.forget (diagramVertex p)) (constDiagram K X) :=
  (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) (overVertexIso _).symm (Iso.refl _)
    (Iso.refl _) (by simp) (by simp)
    ((Category.comp_id _).trans ((Iso.eq_inv_comp _).2 (overVertexIso_hom_forget _))) (by simp)

/-- The map from the pullback of the slice of `Fun(K, X)` over `p` to the cones over `p`. -/
noncomputable def toConeSpace (p : K ⟶ X) :
    pullback (Export.sliceOverVertexForget (diagramVertex p)) (constDiagram K X) ⟶ coneSpace p :=
  (isPullback_toFatSlice p).lift
    ((pullback.fst _ _ ≫ (overVertexIso _).inv) ≫ altSliceOver.ofSlim (diagramVertex p))
    (pullback.snd _ _) (by
      rw [Category.assoc, altSliceOver.ofSlim_forget, (isPullback_overVertex p).w])

/-- The map to the cones keeps the apex. -/
theorem toConeSpace_snd (p : K ⟶ X) : toConeSpace p ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (isPullback_toFatSlice p).lift_snd _ _ _

/-- On the fat slices the map to the cones is the comparison from the slice to the fat slice. -/
theorem toConeSpace_toFatSlice (p : K ⟶ X) : toConeSpace p ≫ toFatSlice p =
    (pullback.fst _ _ ≫ (overVertexIso _).inv) ≫ altSliceOver.ofSlim (diagramVertex p) :=
  (isPullback_toFatSlice p).lift_fst _ _ _

/-- The cylinder that collapses the slice over a vertex is at each object the edge that the object
is. -/
theorem whiskerRight_slimCocone {W : SSet.{u}} {x : W _⦋0⦌} (s : (overVertex x) _⦋0⦌) :
    SSet.yonedaEquiv.symm s ▷ Δ[1] ≫ altSliceOver.slimCocone x =
      snd _ _ ≫ SSet.yonedaEquiv.symm s.1 := by
  ext m ⟨z, t⟩
  change W.map _ (W.map _ (W.map _ s.1)) = W.map _ s.1
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  refine congrArg (fun f => W.map (Quiver.Hom.op f) s.1) ?_
  ext i : 3
  show (overVertex.extendLast _).toOrderHom ((overVertex.collapseExtend _).toOrderHom i.castSucc) =
    (stdSimplex.objEquiv t).toOrderHom i
  rw [overVertex.collapseExtend_castSucc]
  show (overVertex.extendLast _).toOrderHom
    (if (stdSimplex.objEquiv t).toOrderHom i = 0 then i.castSucc else Fin.last _) = _
  split
  next h =>
    rw [overVertex.extendLast_castSucc, h]
    exact congrArg Fin.castSucc (Subsingleton.elim (α := Fin 1) _ 0)
  next h =>
    rw [overVertex.extendLast_last]
    exact (Fin.eq_one_of_ne_zero _ h).symm

/-- The arrows of the cones given by a family of objects of the slice. -/
theorem arrowCylinder_comp_toConeSpace {p : K ⟶ X} {Z : SSet.{u}}
    (f : Z ⟶ pullback (Export.sliceOverVertexForget (diagramVertex p)) (constDiagram K X)) :
    arrowCylinder (f ≫ toConeSpace p) = (f ≫ pullback.fst _ _ ≫ (overVertexIso _).inv) ▷ Δ[1] ≫
      altSliceOver.slimCocone (diagramVertex p) := by
  rw [← comp_toFatSlice_cocone, Category.assoc, toConeSpace_toFatSlice, ← Category.assoc f,
    comp_whiskerRight_assoc, altSliceOver.ofSlim_cocone]

/-- The cylinder of a cone, from its arrow of `Fun(K, X)`. -/
theorem coneCylinder_eq_of_arrowCylinder {p : K ⟶ X} {c : (coneSpace p) _⦋0⦌}
    {e : Δ[1] ⟶ (ihom K).obj X} (h : arrowCylinder (SSet.yonedaEquiv.symm c) = snd _ _ ≫ e) :
    coneCylinder c = uncurry e := by
  have e₁ : lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫ (α_ K Δ[0] Δ[1]).hom ≫
      K ◁ snd _ _ = 𝟙 (K ⊗ Δ[1]) := by
    ext n x <;> rfl
  rw [coneCylinder, ← Iso.hom_inv_id_assoc (α_ K Δ[0] Δ[1]) (coneSpaceCylinder _),
    (curry_eq_iff _ _).1 h, uncurry_natural_left, reassoc_of% e₁]

/-- **On objects the map to the cones is the identity**: the cone of an object of the slice has the
same natural transformation. -/
theorem coneCylinder_toConeSpace {p : K ⟶ X}
    (c : (pullback (Export.sliceOverVertexForget (diagramVertex p)) (constDiagram K X)) _⦋0⦌) :
    coneCylinder ((toConeSpace p).app _ c) = uncurry (SSet.yonedaEquiv.symm
      (InfinityFoundations.coneOver ((pullback.fst _ _ : pullback (Export.sliceOverVertexForget
        (diagramVertex p)) (constDiagram K X) ⟶ _).app _ c))) := by
  refine coneCylinder_eq_of_arrowCylinder ?_
  have h : SSet.yonedaEquiv.symm ((toConeSpace p).app _ c) =
      SSet.yonedaEquiv.symm c ≫ toConeSpace p :=
    SSet.yonedaEquiv.injective (by simp)
  have h' : SSet.yonedaEquiv.symm c ≫ pullback.fst _ _ ≫ (overVertexIso (diagramVertex p)).inv =
      SSet.yonedaEquiv.symm ((pullback.fst (Export.sliceOverVertexForget (diagramVertex p))
        (constDiagram K X) ≫ (overVertexIso (diagramVertex p)).inv).app _ c) :=
    SSet.yonedaEquiv.injective (by simp)
  rw [h, arrowCylinder_comp_toConeSpace, h', whiskerRight_slimCocone]
  rfl

/-- **Over a quasicategory the map from the slice to the cones has an inverse up to homotopies over
the quasicategory.** -/
theorem exists_inverse_toConeSpace [Quasicategory X] (p : K ⟶ X) :
    ∃ (v : coneSpace p ⟶ pullback (Export.sliceOverVertexForget (diagramVertex p))
        (constDiagram K X)) (e : coneSpace p ⟶ coneSpace p),
      v ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        altSliceOver.IsHomotopicOver (pullback.snd _ _) (toConeSpace p ≫ v) (𝟙 _) ∧
        altSliceOver.IsHomotopicOver (pullback.snd _ _) (v ≫ toConeSpace p) e ∧
        altSliceOver.IsHomotopicOver (pullback.snd _ _) (𝟙 _) e :=
  exists_inverse_of_isPullback (isPullback_overVertex p) (isPullback_toFatSlice p)
    (toConeSpace_toFatSlice p) (toConeSpace_snd p) (altSliceOver.exists_inverse_ofSlim _)

/-- The slice over a diagram in a quasicategory is a right fibration over the quasicategory. -/
theorem isRightFibration_slice [Quasicategory X] (p : K ⟶ X) : InfinityCat.IsRightFibration
    (pullback.snd (Export.sliceOverVertexForget (diagramVertex p)) (constDiagram K X)) :=
  Export.isRightFibration_of_isPullback (isPullback_overVertex p)
    (altSliceOver.isRightFibration_overVertex _)

/-- The slice over a diagram in a quasicategory is a quasicategory. -/
theorem quasicategory_slice [Quasicategory X] (p : K ⟶ X) : Quasicategory
    (pullback (Export.sliceOverVertexForget (diagramVertex p)) (constDiagram K X)) :=
  have := (isRightFibration_slice p).innerFibration
  quasicategory_of_innerFibration (pullback.snd _ _)

/-- **An object of the slice over a diagram in a quasicategory is strongly final exactly when it is
a limit as a cone.** -/
theorem isStronglyFinal_iff_isLimitCone_toConeSpace [Quasicategory X] {p : K ⟶ X}
    (c : (pullback (Export.sliceOverVertexForget (diagramVertex p)) (constDiagram K X)) _⦋0⦌) :
    IsStronglyFinal c ↔ IsLimitCone ((toConeSpace p).app _ c) := by
  have := quasicategory_coneSpace p
  have := quasicategory_slice p
  obtain ⟨v, e, -, h₀, h₁, h₂⟩ := exists_inverse_toConeSpace p
  rw [← isStronglyFinal_app_iff_of_isEquivalence (isEquivalence_of_inverse_over
    (isRightFibration_slice p).isConservative (isConservative_coneSpace_apex p) h₀ h₁ h₂),
    isStronglyFinal_iff_isHomTerminal]
  rfl

end ComparisonTheorems.LimitOfDiagram
