/-
Loops of caps over loops of theories of curves.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.PlaneFamily
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscPairs
import Canon.FusionFieldTheory.Proofs.FixedPoints.FibreTriangles
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeLifts

/-!
# Loops of caps over loops of theories of curves

A loop of theories of curves lifts to a loop at a cap as soon as the correspondence of components
along the values of the theories on the boundary of the disc fixes the value of the cap on the
disc.

## Main results

* `FusionFieldTheory.Colour.exists_edge_capFamily`: **the lift of an edge.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (unitIndex part boundary)
open CobordismLow.Slices (Directions forgetLast colouredFields)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.Colour

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- A map whose homotopy fibres fill the boundaries of positive dimension is injective on path
components. -/
theorem injective_mapπ₀_of_liftsFrom {W P : SSet.{0}} [SSet.KanComplex W] [SSet.KanComplex P]
    (m : W ⟶ P) (hm : LiftsFrom (hoPullback.snd m (𝟙 P)) 1) :
    Function.Injective (SSet.mapπ₀ m) := by
  intro a b h
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq P h
  let l : W ⟶ hoPullback m (𝟙 P) := hoPullback.lift (a := 𝟙 W) (b := m) (by simp)
  have hl : l ≫ hoPullback.snd m (𝟙 P) = m := hoPullback.lift_snd _
  obtain ⟨φ, hφ⟩ := SSet.boundary.exists_desc₁
    ![SSet.const (l.app (op ⦋0⦌) b), SSet.const (l.app (op ⦋0⦌) a)]
  have := hm 1 le_rfl
  have sq : CommSq φ ∂Δ[1].ι (hoPullback.snd m (𝟙 P)) (SSet.yonedaEquiv.symm γ.edge) :=
    ⟨SSet.boundary.hom_ext fun j => by
      rw [reassoc_of% (hφ j), SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero]
      fin_cases j
      · exact (SSet.const_comp _ _).trans (congrArg SSet.const
          ((congrArg (fun f => f.app (op ⦋0⦌) b) hl).trans γ.tgt_eq.symm))
      · exact (SSet.const_comp _ _).trans (congrArg SSet.const
          ((congrArg (fun f => f.app (op ⦋0⦌) a) hl).trans γ.src_eq.symm))⟩
  have hj : ∀ j : Fin 2, (hoPullback m (𝟙 P)).δ j (SSet.yonedaEquiv sq.lift) =
      SSet.yonedaEquiv (SSet.boundary.ι j ≫ φ) := fun j =>
    (InfinityCat.boundary_ι_comp_eq_iff φ _).1 sq.fac_left j
  refine (isWeakEquivalence_hoPullback_lift_id m).bijective_mapπ₀.1 ?_
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv sq.lift) ?_ ?_)
  · rw [hj, hφ]
    exact SSet.yonedaEquiv_const _
  · rw [hj, hφ]
    exact SSet.yonedaEquiv_const _

/-- **The lift of an edge.** An edge of theories of curves lifts to a loop at a cap as soon as
the correspondence of components along the values of its theories on the boundary of the disc
fixes the value of the cap on the disc. -/
theorem exists_edge_capFamily (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    [SSet.KanComplex (coherentNat (part (boundary 1 unitIndex)).toDiagram (Functor.uncurry.obj C))]
    [SSet.KanComplex (hoPullback (coherentNat.precomp (part (boundary 1 unitIndex)).ι
      (Functor.uncurry.obj C)) (𝟙 _))]
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
    (e : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋1⦌)
    (hu : ∀ i, SimplicialObject.δ (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj C)) i e = u)
    (v : (fieldsFibre C u) _⦋0⦌)
    (h₀ : (SSet.const ((boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _)).app (op ⦋0⦌)
          standardDiscVertex) : Δ[0] ⟶ _) ≫ 𝟙 _ = intervalVertex 0 ≫ SSet.yonedaEquiv.symm e ≫
        forgetColourTheory C ≫ baseBoundary discRim standardDiscVertex)
    (h₁ : (SSet.const ((boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _)).app (op ⦋0⦌)
          standardDiscVertex) : Δ[0] ⟶ _) ≫ 𝟙 _ = intervalVertex 1 ≫ SSet.yonedaEquiv.symm e ≫
        forgetColourTheory C ≫ baseBoundary discRim standardDiscVertex)
    (hv : hoPullback.pathEquiv (hoPullback.snd (coherentNat.precomp
          (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C)) (𝟙 _))
        (SSet.yonedaEquiv.symm e ≫ forgetColourTheory C ≫ baseBoundary discRim standardDiscVertex)
        h₀ h₁ (SSet.π₀.mk ((discFibreEvaluation C u).app (op ⦋0⦌) v)) =
      SSet.π₀.mk ((discFibreEvaluation C u).app (op ⦋0⦌) v)) :
    ∃ a : (hoPullback (restrictFields C) (forgetColourTheory C)) _⦋1⦌,
      (∀ i, SimplicialObject.δ (hoPullback (restrictFields C) (forgetColourTheory C)) i a =
        (fibreInclusion C u).app (op ⦋0⦌) v) ∧
      (hoPullback.snd (restrictFields C) (forgetColourTheory C)).app (op ⦋1⦌) a = e := by
  have hKan : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hKan
  have := Bridge.kanComplex_coherentNat (colouredFields Directions) hKan
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (fieldsFibre C u) := kanComplex_hoPullback _ _
  have k₀ : (SSet.const ((forgetColourTheory C).app (op ⦋0⦌) u) : Δ[0] ⟶ _) ≫ 𝟙 _ =
      intervalVertex 0 ≫ SSet.yonedaEquiv.symm e ≫ forgetColourTheory C := by
    rw [Category.comp_id, intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
      ← Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hu, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp]
  have k₁ : (SSet.const ((forgetColourTheory C).app (op ⦋0⦌) u) : Δ[0] ⟶ _) ≫ 𝟙 _ =
      intervalVertex 1 ≫ SSet.yonedaEquiv.symm e ≫ forgetColourTheory C := by
    rw [Category.comp_id, intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      ← Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hu, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp]
  refine exists_edge_of_pathEquiv (restrictFields C) (forgetColourTheory C) e hu v k₀ k₁ ?_
  -- the evaluation on the disc detects components
  have : SSet.KanComplex (hoPullback (hoPullback.snd (coherentNat.precomp
      (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C)) (𝟙 _))
      (SSet.const ((boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _)).app (op ⦋0⦌)
          standardDiscVertex) : Δ[0] ⟶ _)) := kanComplex_hoPullback _ _
  refine injective_mapπ₀_of_liftsFrom _ (liftsFrom_discFibreEvaluation hC hD u) ?_
  refine Eq.trans ?_ hv
  have he : discFibreEvaluation C u = _ := (rfl : discFibreEvaluation C u = _).trans
    (fixedEndEvaluation_eq_map _ _ _ _ _ _ _)
  simp only [he]
  exact (hoPullback.pathEquiv_mapπ₀ _ _ k₀ k₁ _ _ h₀ h₁ _ _ _
    (by simp [baseBoundary]) _ _ (SSet.π₀.mk v)).symm

end FusionFieldTheory.Colour

end
