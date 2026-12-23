/-
Loops of caps from loops of squares.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CapRim
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedDisc
import Canon.Lemmas.FusionFieldTheory.FixedPoints.PullbackFibre

/-!
# Loops of caps from loops of squares

A square whose boundary is that of a theory of curves on the standard disc is a square over the
boundary values, naturally in the target, and squares restrict to their boundaries by a
fibration. So in the homotopy fibres of a map of targets a loop of theories of curves lifts to a
loop at a cap whose value is a square as soon as that square has a loop of squares whose boundaries
are homotopic relative to the ends to those of the theories of curves.

## Main definitions

* `FusionFieldTheory.Colour.curveBoundary`: the boundaries of squares of theories of curves.
* `FusionFieldTheory.Colour.squaresRim`: squares over these boundaries as rim squares.

## Main results

* `FusionFieldTheory.Colour.exists_curveSquare_of_strictDiscValue`: caps with strict values on
  the disc.
* `FusionFieldTheory.Colour.exists_loop_of_squares`: **the loop of caps from squares.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  HigherBord Canon.Bordism HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (unitIndex part boundary model)
open CobordismLow.Slices (Directions forgetLast colouredFields)
open CobordismLow.DimensionTwo.DualPart (diagramCells diagramCellsMap squareBoundary unitValue)
open FusionFieldTheory.RotationSphere
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Colour

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable (C) in
/-- The boundaries of squares of theories of curves on the standard disc. -/
def curveBoundary : coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C) ⟶
    mapSpace (part (boundary 1 unitIndex)).toDiagram (model C) :=
  forgetColourTheory C ≫ rimBoundary C ≫ (Bridge.coherentNatIso _ _).hom

/-- At a theory it is the boundary of the standard circle. -/
theorem curveBoundary_app
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    (curveBoundary C).app (op ⦋0⦌) u = (circleBoundaries C u).app (op ⦋0⦌) standardCircle := by
  refine Eq.trans ?_ (coherentNatIso_standardBoundary C u)
  refine congrArg ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌)) ?_
  refine (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv ?_).trans
    (SSet.yonedaEquiv_const _))
  exact (SSet.const_comp (X := (Δ[0] : SSet.{0})) ((forgetColourTheory C).app (op ⦋0⦌) u)
    (rimBoundary C)).symm.trans (const_lift_const _ _ _)

variable (C) in
/-- Squares whose boundaries are those of theories of curves. -/
abbrev CurveSquares : SSet.{0} := pullback (squareBoundary (model C)) (curveBoundary C)

variable (C) in
/-- Their boundaries, as values of theories of coloured curves. -/
theorem discSquareIso_inv_boundary :
    pullback.fst (squareBoundary (model C)) (curveBoundary C) ≫ (discSquareIso C).inv ≫
        coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C) =
      pullback.snd (squareBoundary (model C)) (curveBoundary C) ≫ forgetColourTheory C ≫
        rimBoundary C := by
  refine (cancel_mono (Bridge.coherentNatIso (part (boundary 1 unitIndex)).toDiagram
    (Functor.uncurry.obj C)).hom).1 ?_
  rw [Category.assoc, Category.assoc, ← discSquareIso_squareBoundary, Iso.inv_hom_id_assoc,
    pullback.condition, curveBoundary]
  simp only [Category.assoc]

variable (C) in
/-- **Squares over boundary values**, with constant paths. -/
def squaresRim : CurveSquares C ⟶ RimSquares C :=
  hoPullback.lift
    (a := pullback.fst _ _ ≫ (discSquareIso C).inv ≫
      hoPullback.lift (a := 𝟙 _)
        (b := coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C))
        (f := coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C))
        (g := 𝟙 _) (by simp))
    (b := pullback.snd _ _)
    (by rw [Category.assoc, Category.assoc, hoPullback.lift_snd, discSquareIso_inv_boundary])

/-- Their theories of curves. -/
theorem squaresRim_snd : squaresRim C ≫ hoPullback.snd _ _ = pullback.snd _ _ :=
  hoPullback.lift_snd _

variable (Ψ : C ⟶ C')

/-- A map of targets on the squares. -/
abbrev squaresMap : ((diagramCells (model C)) _⦋1⦌) _⦋1⦌ ⟶ ((diagramCells (model C')) _⦋1⦌) _⦋1⦌ :=
  ((diagramCellsMap (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))).app
    (op ⦋1⦌)).app (op ⦋1⦌)

/-- A map of targets on the boundaries of squares. -/
abbrev boundariesMap : mapSpace (part (boundary 1 unitIndex)).toDiagram (model C) ⟶
    mapSpace (part (boundary 1 unitIndex)).toDiagram (model C') :=
  mapSpace.postcomp _ (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))

/-- A map of targets on the values out of the square. -/
theorem unitValue_squaresMap :
    mapSpace.postcomp _ (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ)) ≫
        (unitValue (model C')).hom =
      (unitValue (model C)).hom ≫ squaresMap Ψ := rfl

/-- The boundaries of squares are natural in the target. -/
theorem squareBoundary_squaresMap :
    squareBoundary (model C) ≫ boundariesMap Ψ = squaresMap Ψ ≫ squareBoundary (model C') := by
  rw [← cancel_epi (unitValue (model C)).hom, squareBoundary, squareBoundary,
    ← reassoc_of% (unitValue_squaresMap Ψ), Iso.hom_inv_id_assoc, Category.assoc,
    Iso.hom_inv_id_assoc]
  rfl

/-- So are the boundaries of squares of theories of curves. -/
theorem curveBoundary_boundariesMap :
    curveBoundary C ≫ boundariesMap Ψ = curveTheoriesMap Ψ ≫ curveBoundary C' := by
  rw [curveBoundary, curveBoundary, Category.assoc, Category.assoc,
    ← Bridge.postcomp_coherentNatIso, ← reassoc_of% (postcomp_rimBoundary Ψ)]
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (coherentNat.precomp_postcomp forgetColour (Functor.uncurry.map Ψ)).symm).trans
      (Category.assoc _ _ _)))

/-- A map of targets on squares with the boundaries of theories of curves. -/
abbrev curveSquaresMap : CurveSquares C ⟶ CurveSquares C' :=
  pullback.map _ _ _ _ (squaresMap Ψ) (curveTheoriesMap Ψ) (boundariesMap Ψ)
    (squareBoundary_squaresMap Ψ) (curveBoundary_boundariesMap Ψ)

/-- Squares over boundary values are natural in the target. -/
theorem squaresRim_rimSquaresMap :
    curveSquaresMap Ψ ≫ squaresRim C' = squaresRim C ≫ rimSquaresMap Ψ := by
  have hs : squaresMap Ψ ≫ (discSquareIso C').inv =
      (discSquareIso C).inv ≫ coherentNat.postcomp _ (Functor.uncurry.map Ψ) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, discSquareIso, discSquareIso,
      Iso.trans_hom, Iso.trans_hom, Category.assoc, ← unitValue_squaresMap,
      ← Category.assoc, ← Bridge.postcomp_coherentNatIso, Category.assoc]
  rw [squaresRim, squaresRim, rimSquaresMap, hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ (pullback.lift_snd _ _ _)
  rw [pullback.lift_fst_assoc, Category.assoc, reassoc_of% hs, Category.assoc, Category.assoc,
    hoPullback.lift_map, hoPullback.comp_lift]
  simp [coherentNat.precomp_postcomp]

/-- **A cap with strict value on the disc.** A point of the fibre whose value on the disc is a
square with the standard boundary has that square as square over its boundary values. -/
theorem exists_curveSquare_of_strictDiscValue
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
    (v : (fieldsFibre C u) _⦋0⦌)
    (z : (pullback (squareBoundary (model C))
      (SSet.const ((circleBoundaries C u).app (op ⦋0⦌) standardCircle) : Δ[0] ⟶ _)) _⦋0⦌)
    (hz : (discFibreEvaluation C u).app (op ⦋0⦌) v = (strictDiscValue C u).app (op ⦋0⦌) z) :
    ∃ q : (CurveSquares C) _⦋0⦌,
      (pullback.fst (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q =
          (pullback.fst (squareBoundary (model C)) _).app (op ⦋0⦌) z ∧
        (capRimValue C).app (op ⦋0⦌) ((fibreInclusion C u).app (op ⦋0⦌) v) =
          (squaresRim C).app (op ⦋0⦌) q := by
  let ι₁ : pullback (squareBoundary (model C))
      (SSet.const ((circleBoundaries C u).app (op ⦋0⦌) standardCircle) : Δ[0] ⟶ _) ⟶
        CurveSquares C :=
    pullback.map _ _ _ _ (𝟙 _) (SSet.const u) (𝟙 _) (by simp)
      (by rw [Category.comp_id, SSet.const_comp, curveBoundary_app])
  let κ : hoPullback (hoPullback.snd (coherentNat.precomp (part (boundary 1 unitIndex)).ι
      (Functor.uncurry.obj C)) (𝟙 _))
        (SSet.const ((boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _)).app (op ⦋0⦌)
          standardDiscVertex) : Δ[0] ⟶ _) ⟶ RimSquares C :=
    hoPullback.map (𝟙 _) (SSet.const u) (𝟙 _) (by simp) (by
      rw [Category.comp_id, ← const_lift_const, ← Category.assoc (SSet.const _),
        ← SSet.const_comp, Category.assoc, Category.assoc]
      rfl)
  have h₁ : strictDiscValue C u ≫ κ = ι₁ ≫ squaresRim C := by
    unfold strictDiscValue squaresRim
    refine (hoPullback.lift_map _ _ _ _ _ _).trans
      (Eq.trans ?_ (hoPullback.comp_lift _ _).symm)
    refine hoPullback.lift_congr _ ?_ ?_
    · exact (Category.comp_id _).trans ((congrArg (· ≫ _) (Category.comp_id _)).symm.trans
        (pullback.lift_fst_assoc _ _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).symm
  have h₂ : fibreInclusion C u ≫ capRimValue C = discFibreEvaluation C u ≫ κ := by
    dsimp only [discFibreEvaluation, baseEvaluation]
    rw [fixedEndEvaluation_eq_map]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [fibreInclusion, capRimValue, κ]
      exact congrArg (_ ≫ ·) (lift_const_rimEvaluation discRim standardDiscVertex rfl).symm
    · simp [fibreInclusion, capRimValue, κ]
    · simp [fibreInclusion, capRimValue, κ]
      rfl
  refine ⟨ι₁.app (op ⦋0⦌) z, ?_, ?_⟩
  · rw [← NatTrans.comp_app_apply, pullback.lift_fst, Category.comp_id]
  · rw [← NatTrans.comp_app_apply, h₂, NatTrans.comp_app_apply, hz, ← NatTrans.comp_app_apply,
      h₁, NatTrans.comp_app_apply]

/-- A map of targets takes the square with the boundary of a theory of curves to one with the
boundary of the image. -/
theorem squareBoundary_squaresMap_app {q : (CurveSquares C) _⦋0⦌} :
    (squareBoundary (model C')).app (op ⦋0⦌) ((squaresMap Ψ).app (op ⦋0⦌)
        ((pullback.fst (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q)) =
      (curveBoundary C').app (op ⦋0⦌) ((curveTheoriesMap Ψ).app (op ⦋0⦌)
        ((pullback.snd (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q)) := by
  simp only [← NatTrans.comp_app_apply, Category.assoc]
  rw [← squareBoundary_squaresMap, ← curveBoundary_boundariesMap, pullback.condition_assoc]

/-- **The loop of caps from squares.** Let the square of a cap `x` be the square `q` with the
boundary of its theory of curves. In the homotopy fibres over the images, a loop `e` of theories
of curves lifts to a loop at `x` when `q` has a loop `a` of squares whose boundaries are joined to
those of `e` by a triangle `τ` with degenerate last side. -/
theorem exists_loop_of_squares (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hC' : IsSymmetricMonoidalComplete C') (hD' : HasDuals C')
    (x : (hoPullback (restrictFields C) (forgetColourTheory C)) _⦋0⦌)
    (x₁ : (hoPullback (restrictFields C') (forgetColourTheory C')) _⦋0⦌)
    (hx₁ : (capFamiliesMap Ψ).app (op ⦋0⦌) x = x₁)
    (q : (CurveSquares C) _⦋0⦌)
    (hq : (capRimValue C).app (op ⦋0⦌) x = (squaresRim C).app (op ⦋0⦌) q)
    {s₁ : (((diagramCells (model C')) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hs₁ : (squaresMap Ψ).app (op ⦋0⦌)
      ((pullback.fst (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q) = s₁)
    {b₁ : (mapSpace (part (boundary 1 unitIndex)).toDiagram (model C')) _⦋0⦌}
    (hb₁ : (squareBoundary (model C')).app (op ⦋0⦌) s₁ = b₁)
    (hu₁ : (curveBoundary C').app (op ⦋0⦌)
      ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) = b₁)
    (e : (hoPullback (curveTheoriesMap Ψ) (SSet.const
      ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) :
        Δ[0] ⟶ _)) _⦋1⦌)
    (he : ∀ i, (hoPullback (curveTheoriesMap Ψ) (SSet.const
      ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) :
        Δ[0] ⟶ _)).δ i e =
      (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋0⦌) (strictVertex (capFamiliesMap Ψ) x hx₁))
    (a : (hoPullback (squaresMap Ψ) (SSet.const s₁ : Δ[0] ⟶ _)) _⦋1⦌)
    (ha : ∀ i, (hoPullback (squaresMap Ψ) (SSet.const s₁ : Δ[0] ⟶ _)).δ i a =
      strictVertex (squaresMap Ψ) _ hs₁)
    (τ : (hoPullback (boundariesMap Ψ) (SSet.const b₁ : Δ[0] ⟶ _)) _⦋2⦌)
    (hτ₂ : (hoPullback (boundariesMap Ψ) (SSet.const b₁ : Δ[0] ⟶ _)).δ 2 τ =
      (hoFibreMapTo (squareBoundary_squaresMap Ψ) hb₁).app (op ⦋1⦌) a)
    (hτ₁ : (hoPullback (boundariesMap Ψ) (SSet.const b₁ : Δ[0] ⟶ _)).δ 1 τ =
      (hoFibreMapTo (curveBoundary_boundariesMap Ψ) hu₁).app (op ⦋1⦌) e)
    (hτ₀ : (hoPullback (boundariesMap Ψ) (SSet.const b₁ : Δ[0] ⟶ _)).δ 0 τ =
      (hoPullback (boundariesMap Ψ) (SSet.const b₁ : Δ[0] ⟶ _)).σ 0
        ((hoPullback (boundariesMap Ψ) (SSet.const b₁ : Δ[0] ⟶ _)).δ 0
          ((hoFibreMapTo (squareBoundary_squaresMap Ψ) hb₁).app (op ⦋1⦌) a))) :
    ∃ l : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
      (∀ i, (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).δ i l =
        strictVertex (capFamiliesMap Ψ) x hx₁) ∧
        (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋1⦌) l = e := by
  have hF := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hF' := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC')
  have := CobordismLow.DimensionTwo.DualPart.fibration_squareBoundary hF
  have := CobordismLow.DimensionTwo.DualPart.fibration_squareBoundary hF'
  let fS := hoFibreMapTo (squareBoundary_squaresMap Ψ) hb₁
  have : Fibration fS := fibration_hoPullback_map _ _ _ _ _
  obtain ⟨a', ha', hp⟩ := exists_edge_of_triangle fS a τ hτ₂ hτ₀
  -- the theory of curves of the square
  have hqu : (pullback.snd (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q =
      (hoPullback.snd (restrictFields C) (forgetColourTheory C)).app (op ⦋0⦌) x := by
    have h := congrArg ((hoPullback.snd _ _).app (op ⦋0⦌)) hq
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, capRimValue_snd, squaresRim_snd] at h
    exact h.symm
  let q₁ := (curveSquaresMap Ψ).app (op ⦋0⦌) q
  have hq₁s :
      (pullback.fst (squareBoundary (model C')) (curveBoundary C')).app (op ⦋0⦌) q₁ = s₁ := by
    rw [← NatTrans.comp_app_apply, pullback.lift_fst, NatTrans.comp_app_apply, hs₁]
  have hq₁u : (pullback.snd (squareBoundary (model C')) (curveBoundary C')).app (op ⦋0⦌) q₁ =
      (hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁ := by
    rw [← hx₁, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_snd,
      capFamiliesMap_snd, NatTrans.comp_app_apply, NatTrans.comp_app_apply, hqu]
  have hq₁ : (squaresRim C').app (op ⦋0⦌) q₁ = (capRimValue C').app (op ⦋0⦌) x₁ := by
    rw [← hx₁, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, squaresRim_rimSquaresMap,
      capFamiliesMap_capRimValue, NatTrans.comp_app_apply, NatTrans.comp_app_apply, hq]
  -- the loop of squares over the curves
  obtain ⟨r, hr₁, hr₂⟩ := exists_lift_hoFibre_pullback (squareBoundary_squaresMap Ψ)
    (curveBoundary_boundariesMap Ψ) q₁ hq₁s hq₁u hb₁ hu₁ (SSet.yonedaEquiv.symm a')
    (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hp.trans hτ₁))
  let J := hoFibreMapTo (squaresRim_rimSquaresMap Ψ).symm hq₁
  have hend : ∀ i, SSet.stdSimplex.δ i ≫ r =
      SSet.const (strictVertex (curveSquaresMap Ψ) q rfl) := fun i =>
    hom_ext_hoFibre_pullback _ _ hq₁s hq₁u
      (by
        rw [Category.assoc, hr₁, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, ha', ha,
          SSet.yonedaEquiv_symm_zero, SSet.const_comp]
        exact congrArg SSet.const (hoFibreMapTo_strictVertex _ _ _ _).symm)
      (by
        rw [Category.assoc, hr₂, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, he,
          SSet.yonedaEquiv_symm_zero, SSet.const_comp]
        refine congrArg SSet.const ?_
        exact (hoFibreMapTo_strictVertex (capFamiliesMap_snd Ψ).symm rfl x hx₁).trans
          ((strictVertex_congr hqu.symm).trans (hoFibreMapTo_strictVertex _ _ _ _).symm))
  refine exists_loop_of_rimSquares Ψ hC hD hC' hD' x₁ (strictVertex (capFamiliesMap Ψ) x hx₁) e
    (SSet.yonedaEquiv (r ≫ J)) (fun i => ?_) ?_
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hend, SSet.const_comp,
      SSet.yonedaEquiv_const]
    exact (hoFibreMapTo_strictVertex (squaresRim_rimSquaresMap Ψ).symm hq₁ q rfl).trans
      ((strictVertex_congr hq.symm).trans
        (hoFibreMapTo_strictVertex (capFamiliesMap_capRimValue Ψ).symm rfl x hx₁).symm)
  · rw [← SSet.yonedaEquiv_comp, Category.assoc]
    refine Eq.trans (congrArg (fun t => SSet.yonedaEquiv (r ≫ t))
      (hoFibreMapTo_comp _ (rimSquaresMap_snd Ψ).symm (pullback.lift_snd _ _ _).symm
        squaresRim_snd squaresRim_snd hq₁
        (by rw [← NatTrans.comp_app_apply, capRimValue_snd]) hq₁u)) ?_
    rw [hr₂, Equiv.apply_symm_apply]

end FusionFieldTheory.Colour
