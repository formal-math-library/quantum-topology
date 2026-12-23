import Canon.Bridge.Proofs.InfinityCat.Presheaves.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.DensityExtension
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Representing
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalInitial
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs

/-!
# Density of a corepresenting family of functors to spaces

Let `j : C ⟶ Fun(X, S)`, with `S` the spaces, and suppose that for each vertex `x` of the small
`X` some `c` has a point of `j c` at `x` that is universal both for the functor `j c` and for
the functor `c' ↦ (j c')(x)`.  Then `j` is dense.

See more: Lurie, *Higher topos theory*, Lemmas 5.1.5.2 and 5.1.5.3.

## Main results

* `InfinityCat.exists_isStronglyInitial_of_isUniversalArrow`
* `InfinityCat.isExtendedAt_proj_of_universal_points`
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
  Limits SSet

universe u

noncomputable section

namespace InfinityCat

/-- A universal arrow is a strongly initial vertex of the elements of the functor. -/
theorem exists_isStronglyInitial_of_isUniversalArrow {D S : SSet.{u}} [Quasicategory D]
    [Quasicategory S] {G : D ⟶ S} {s : S _⦋0⦌} {d : D _⦋0⦌} (η : Edge s (G.app _ d))
    (hη : IsUniversalArrow G η) :
    ∃ (w : (altSliceUnder s) _⦋0⦌)
      (hw : (d, w) ∈ (baseChange.complex (altSlice.forget (SSet.const s : Δ[0] ⟶ S)) G).obj
        (op ⦋0⦌)),
      IsStronglyInitial (X := baseChange.complex (altSlice.forget _) G) ⟨(d, w), hw⟩ ∧
        altSliceUnder.edge w = SSet.yonedaEquiv.symm η.edge := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g : (Δ[0] : SSet.{u}) ⟶ altSliceUnder s :=
    altSliceUnder.mk (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm η.edge) (ι₀_snd_edge η _)
  let w := g.app _ pt
  have he : altSliceUnder.edge w = SSet.yonedaEquiv.symm η.edge := by
    rw [altSliceUnder.edge_mk, lift_snd_assoc, Category.id_comp]
  have hw : (d, w) ∈ (baseChange.complex (altSlice.forget (SSet.const s : Δ[0] ⟶ S)) G).obj
      (op ⦋0⦌) := by
    refine Eq.symm ?_
    show (altSlice.forget _).app _ (g.app _ pt) = G.app _ d
    rw [← NatTrans.comp_app_apply, altSliceUnder.mk_forget, ι₁_snd_edge, const_app_vertex]
  refine ⟨w, hw, ?_, he⟩
  let π : altSliceUnder s ⟶ S := altSlice.forget _
  let E : SSet.{u} := baseChange.complex π G
  let x : E _⦋0⦌ := ⟨(d, w), hw⟩
  have hx : η.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      altSlice.family ((baseChange.complex π G).ι ≫ snd _ _)) :=
    ((SSet.yonedaEquiv.apply_symm_apply _).symm.trans (congrArg _ he.symm)).trans
      (altSliceUnder.yonedaEquiv_edge_snd G x)
  exact isStronglyInitial_of_isUniversalArrow (D := D) (S := S)
    (q := (baseChange.complex π G).ι ≫ fst _ _) (t := (baseChange.complex π G).ι ≫ snd _ _)
    (baseChange.isPullback π G) (x := x) (η := η) hx hη

/-- If each evaluation has, at a value of `j`, a point universal both for that value and for the
functor of values at it, then `j` is dense. -/
theorem isExtendedAt_proj_of_universal_points {C X : SSet.{u + 1}} [Quasicategory C]
    [Quasicategory X] [∀ n, Small.{u} (X.obj n)]
    [Quasicategory ((ihom X).obj kanComplexNerve.{u})]
    (j : C ⟶ (ihom X).obj kanComplexNerve.{u})
    (hu : ∀ x : X _⦋0⦌, ∃ (c : C _⦋0⦌)
      (η₁ : Edge kanComplexNerve.point.{u} ((homOfVertex (j.app _ c)).app _ x))
      (η₂ : Edge kanComplexNerve.point.{u} ((j ≫ evalAt kanComplexNerve.{u} x).app _ c)),
      η₁.edge = η₂.edge ∧ IsUniversalArrow (homOfVertex (j.app _ c)) η₁ ∧
        IsUniversalArrow (j ≫ evalAt kanComplexNerve.{u} x) η₂)
    (F : ((ihom X).obj kanComplexNerve.{u}) _⦋0⦌) :
    KanExtensions.IsExtendedAt (mapCollage.IsSource j) (mapCollage.proj j)
      ((mapCollage.inclBase j).app _ F) := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_kanComplexNerve
  have : ∀ n, Small.{u} ((Δ[0] : SSet.{u + 1}).obj n) := fun n ↦
    small_map stdSimplex.objEquiv
  refine isExtendedAt_proj_of_corepresented
    (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ) j (fun x ↦ ?_) F
  obtain ⟨c, η₁, η₂, he, h₁, h₂⟩ := hu x
  obtain ⟨w, hw, hi, hwe⟩ := exists_isStronglyInitial_of_isUniversalArrow η₂ h₂
  obtain ⟨ψ, hψ, hψu⟩ := exists_universalArrow_evalAt_of_isUniversalArrow x _ η₁ h₁
    (fun G ↦ hasColimitsAlong_of_hasColimitsOfShape _ hasSmallSimplices_of_small
      (fun _ hK ↦ hasColimitsOfShape_kanComplexNerve hK) G)
    (fun d χ hχ ↦ isColimitCylinder_of_isWeakEquivalence_points _ _ χ rfl
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hχ))
  have key : ∀ (d d' : ((ihom X).obj kanComplexNerve.{u}) _⦋0⦌), d = d' →
      ∀ e : Edge kanComplexNerve.point.{u} ((evalAt kanComplexNerve.{u} x).app _ d),
        IsUniversalArrow (evalAt kanComplexNerve.{u} x) e →
          ∃ e' : Edge kanComplexNerve.point.{u} ((evalAt kanComplexNerve.{u} x).app _ d'),
            e'.edge = e.edge ∧ IsUniversalArrow (evalAt kanComplexNerve.{u} x) e' := by
    rintro d _ rfl e h
    exact ⟨e, rfl, h⟩
  obtain ⟨η, hη, hηu⟩ := key _ _ (diagramVertex_homOfVertex_eq (j.app _ c)) ψ hψu
  exact ⟨c, w, hw, hi, η, hwe.trans (congrArg _ (he.symm.trans (hψ.symm.trans hη.symm))), hηu⟩

end InfinityCat

end
