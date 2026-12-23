import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Duals

/-!
# Duals ascend from the parts that cover the countable pieces

A cell of a construction with countable support comes from a countable diagram. So when every
countable diagram over a target factors through one in which the cells have adjoints, the cells of
the target have adjoints, and a `Γ`-object covered in this sense by `Γ`-objects with duals has
duals itself.

## Main results

* `CobordismLurie.DualizablePart.admitsAdjoints_of_cover`
* `CobordismLurie.DualizablePart.hasDuals_of_cover`
-/

universe u

open CategoryTheory Opposite Simplicial HigherCat HigherCat.AdmitsAdjoints
open CobordismLurie.AnyUniverse

noncomputable section

namespace CobordismLurie.DualizablePart

/-- **Adjoints ascend**: if every countable diagram over `X` factors through one whose cells of
dimension `j` have adjoints, then so do those of `X`. -/
theorem admitsAdjoints_of_cover {D : Type} [SmallCategory D] {N j : ℕ}
    {Φ : (D ⥤ SSet.{u}) ⥤ NUpleSimplicialSpace.{u} N} (hΦ : HasSupportedLevels Φ)
    {X : D ⥤ SSet.{u}}
    (hcov : ∀ (W : D ⥤ SSet.{u}) (f : W ⟶ X), IsCountableDiagram W →
      ∃ (U : D ⥤ SSet.{u}) (g : W ⟶ U) (h : U ⟶ X),
        AdmitsAdjoints j (Φ.obj U) ∧ g ≫ h = f) :
    AdmitsAdjoints j (Φ.obj X) := fun c ↦ by
  obtain ⟨W, f, b, hW, rfl⟩ := (isCountablySupported_cellsPoints hΦ j 1).exists_preimage X c
  obtain ⟨U, g, h, hU, rfl⟩ := hcov W f hW
  rw [Functor.map_comp_apply]
  let c := (cellsPoints Φ j 1).map g b
  obtain ⟨⟨l, hl⟩, r, hr⟩ := hU c
  exact ⟨⟨(cellsPoints Φ j 1).map h l,
      (isSupportedPred_isAdjointPair hΦ (F := FunctorToTypes.prod (cellsPoints Φ j 1)
        (cellsPoints Φ j 1)) (fun _ p ↦ p.1) (fun _ p ↦ p.2) (fun _ _ _ _ ↦ rfl)
        fun _ _ _ _ ↦ rfl).map h (a := (l, c)) hl⟩,
    (cellsPoints Φ j 1).map h r,
      (isSupportedPred_isAdjointPair hΦ (F := FunctorToTypes.prod (cellsPoints Φ j 1)
        (cellsPoints Φ j 1)) (fun _ p ↦ p.1) (fun _ p ↦ p.2) (fun _ _ _ _ ↦ rfl)
        fun _ _ _ _ ↦ rfl).map h (a := (c, r)) hr⟩

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- **Duals ascend**: a `Γ`-object through parts with duals of which every countable diagram over
it factors has duals. -/
theorem hasDuals_of_cover
    (hcov : ∀ (W : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
      (f : W ⟶ Functor.uncurry.obj C), IsCountableDiagram W →
        ∃ (U : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (h : U ⟶ C)
          (g : W ⟶ Functor.uncurry.obj U), HasDuals U ∧ g ≫ Functor.uncurry.map h = f) :
    HasDuals C := by
  refine ⟨?_, fun j hj hjn ↦ ?_⟩
  · rw [← Functor.curry_obj_uncurry_obj C]
    refine admitsAdjoints_of_cover hasSupportedLevels_barAt fun W f hW ↦ ?_
    obtain ⟨U, h, g, hU, hg⟩ := hcov W f hW
    refine ⟨_, g, _, ?_, hg⟩
    show AdmitsAdjoints 1 (deloopingSpace (Functor.curry.obj (Functor.uncurry.obj U)))
    rw [Functor.curry_obj_uncurry_obj]
    exact hU.1
  · rw [← Functor.curry_obj_uncurry_obj C]
    refine admitsAdjoints_of_cover (hasSupportedLevels_valueAt (1 : ℕ)) fun W f hW ↦ ?_
    obtain ⟨U, h, g, hU, hg⟩ := hcov W f hW
    refine ⟨_, g, _, ?_, hg⟩
    show AdmitsAdjoints j ((Functor.curry.obj (Functor.uncurry.obj U)).obj (1 : ℕ))
    rw [Functor.curry_obj_uncurry_obj]
    exact hU.2 j hj hjn

end CobordismLurie.DualizablePart

end
