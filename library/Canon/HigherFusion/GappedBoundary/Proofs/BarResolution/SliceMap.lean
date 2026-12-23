import Canon.HigherFusion.Condensation.Proofs.Fibration.SliceFibration

/-!
# Maps of slices from simplices of the slice

By the Yoneda lemma for right fibrations, a simplex of the slice over `r` whose projection is
the object `p` is the value at the point of a map over the base from the slice over `p` to the
slice over `r`. It moves a simplex ending at `p` to one ending at `r` with the same front.

## Main results

* `HigherFusion.BarResolution.exists_sliceMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HigherFusion.Condensation

universe u

namespace HigherFusion.BarResolution

open Canon

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)}
  {p r : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌}

/-- A point of the slice over `r` above the object `p` extends to a map over the base from the
slice over `p` to the slice over `r`. -/
theorem exists_sliceMap (hB : IsInjectivelyFibrant B)
    (hS : HigherCat.IsNUpleSegal (n := n + 1) B) (e : basePoint ⟶ slice B r)
    (he : e ≫ sliceProj B r = slicePoint B p ≫ sliceProj B p) :
    ∃ Q : slice B p ⟶ slice B r, Q ≫ sliceProj B r = sliceProj B p ∧ slicePoint B p ≫ Q = e := by
  have : Mono (slicePoint B p) := ⟨fun f g _ => basePoint_hom_ext f g⟩
  have hQ := (isRightFibration_sliceProj B r hB hS).restrictsTrivially_of_deformation hB _
    (sliceRetraction B p) (basePoint_hom_ext _ _) (sliceDeformation B p)
    (cylinderEnd_zero_sliceDeformation B p) (cylinderEnd_one_sliceDeformation B p)
    (cylinderMap_sliceDeformation B p)
  let v : (Δ[0] : SSet.{u}) ⟶ pullback (mapSpace.precomp (slicePoint B p) B)
      (mapSpace.postcomp basePoint (sliceProj B r)) :=
    pullback.lift (mapPoint (sliceProj B p)) (mapPoint e) (by
      rw [mapPoint_precomp, mapPoint, SSet.yonedaEquiv_symm_comp, mapSpace.postcomp_ofHom, he])
  have sq : CommSq (initial.to (mapSpace (slice B p) (slice B r))) (initial.to (Δ[0] : SSet.{u}))
      (relativeRestriction (sliceProj B r) (slicePoint B p)) v := ⟨initial.hom_ext _ _⟩
  have := hQ (initial.to (Δ[0] : SSet.{u})) inferInstance
  obtain ⟨Q, hQ'⟩ := mapSpace.ofHom_surjective (SSet.yonedaEquiv sq.lift)
  have hl : sq.lift = mapPoint Q := by
    refine SSet.yonedaEquiv.injective ?_
    rw [mapPoint, Equiv.apply_symm_apply, hQ']
  have h := hl ▸ sq.fac_right
  refine ⟨Q, mapSpace.ofHom_injective ?_, mapSpace.ofHom_injective ?_⟩
  · have h₁ := congrArg (fun t => SSet.yonedaEquiv (t ≫ pullback.fst _ _)) h
    simp only [v, Category.assoc, relativeRestriction_fst, pullback.lift_fst] at h₁
    rwa [mapPoint, mapPoint, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, mapSpace.postcomp_ofHom] at h₁
  · have h₂ := congrArg (fun t => SSet.yonedaEquiv (t ≫ pullback.snd _ _)) h
    simp only [v, Category.assoc, relativeRestriction_snd, pullback.lift_snd] at h₂
    rwa [mapPoint_precomp, mapPoint, mapPoint, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h₂

end HigherFusion.BarResolution
