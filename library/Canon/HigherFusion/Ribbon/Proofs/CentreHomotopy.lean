/-
Forgetting the tangle of a framed spread tube is a homotopy equivalence over the parameters.
-/
import Canon.HigherFusion.Ribbon.Proofs.CentreTangle
import Canon.Lemmas.HigherFusion.Ribbon.Clock
import Canon.Lemmas.HigherFusion.Ribbon.SectionFamilies

/-!
# Framed spread tubes with and without tangles

The aligned trivialisations of a curve form a convex set, so a framed spread tube with a tangle
moves along straight paths of trivialisations to the one with the tangle on its centre.

## Main definitions

* `HigherFusion.framedCentre J`: framed spread tubes with the tangles on their centres.

## Main results

* `HigherFusion.isFibreHomotopyEquivalence_framedCentre`
-/

open CategoryTheory Simplicial Opposite HigherBord Set MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherFusion

variable {J : Cell} {p q : ℕ}

/-- A framed spread tube with the tangle on its centre. -/
def FramedSpreadSimplex.centre (a : FramedSpreadSimplex J p) : FramedAlignedSimplex J p :=
  ⟨a.toSpreadSimplex.centre, a.rot, a.frame, a.isFrame⟩

/-- The trivialisation on the way to the centre. -/
def FramedAlignedSimplex.pathNormal (a : FramedAlignedSimplex J p)
    (β : (Δ[1] : SSet.{0}) _⦋p⦌) (x : Total 0 3 p) : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  (1 - clock β x.2.2) • a.tangle.normal x + clock β x.2.2 • sliceDeriv a.φ x.2

/-- The framed spread tube with the tangle trivialised on the way to the centre. -/
def FramedAlignedSimplex.path (a : FramedAlignedSimplex J p) (β : (Δ[1] : SSet.{0}) _⦋p⦌) :
    FramedAlignedSimplex J p where
  toSpreadSimplex := a.toSpreadSimplex
  tangle := a.tangle.withNormal (a.pathNormal β)
    (((continuous_const.sub ((continuous_clock β).comp'
      (continuous_snd.comp' continuous_snd))).continuousOn.smul a.tangle.continuousOn_normal).add
      (((continuous_clock β).comp' (continuous_snd.comp' continuous_snd)).continuousOn.smul
        ((continuousOn_sliceDeriv a.isSpreadTube.isOpen a.isSpreadTube.smooth).comp
          continuous_snd.continuousOn fun x hx => ((a.mem_iff x).1 hx).1)))
    fun x hx => ((a.aligned x hx).combination (clock_nonneg _ _) (clock_le_one _ _)).1
  tangle_I := a.tangle_I
  mem_iff := a.mem_iff
  aligned x hx := (congrArg (AreAligned _)
    (indicator_of_mem (s := a.tangle.M) hx (a.pathNormal β))).mpr
      ((a.aligned x hx).combination (clock_nonneg _ _) (clock_le_one _ _)).2
  rot := a.rot
  frame := a.frame
  isFrame := a.isFrame

/-- The trivialisation of a path. -/
theorem FramedAlignedSimplex.path_normal (a : FramedAlignedSimplex J p)
    (β : (Δ[1] : SSet.{0}) _⦋p⦌) {x : Total 0 3 p} (hx : x ∈ a.tangle.M) :
    (a.path β).tangle.normal x = a.pathNormal β x :=
  indicator_of_mem (s := a.tangle.M) hx _

/-- The paths restrict. -/
theorem FramedAlignedSimplex.path_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : FramedAlignedSimplex J p) (β : (Δ[1] : SSet.{0}) _⦋p⦌) :
    (a.restrict α).path ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) =
      (a.path β).restrict α := by
  refine FramedAlignedSimplex.ext' (AlignedSimplex.ext_normal rfl fun x hx => ?_) rfl rfl
  have hx' : Total.map α x ∈ a.tangle.M := hx
  refine ((a.restrict α).path_normal _ hx').trans (Eq.trans ?_
    (OrientedTangSimplex.spatial_normal _ _
      (show Total.map α x ∈ (a.path β).tangle.M from hx')).symm)
  refine Eq.trans ?_ (a.path_normal β hx').symm
  have h₁ : (a.restrict α).tangle.normal x = a.tangle.normal (Total.map α x) :=
    OrientedTangSimplex.spatial_normal _ _ hx'
  change (1 - clock _ x.2.2) • (a.restrict α).tangle.normal x + _ =
    (1 - clock β (ExtSimplex.map α x.2.2)) • a.tangle.normal (Total.map α x) + _
  rw [h₁, clock_map]
  rfl

/-- At the start the trivialisation is unchanged. -/
theorem FramedAlignedSimplex.path_const_zero (a : FramedAlignedSimplex J p) :
    a.path (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) = a := by
  refine FramedAlignedSimplex.ext' (AlignedSimplex.ext_normal rfl fun x hx => ?_) rfl rfl
  refine (a.path_normal _ hx).trans ?_
  rw [FramedAlignedSimplex.pathNormal, clock_const_zero]
  simp

/-- At the end the tangle is on the centre. -/
theorem FramedAlignedSimplex.path_const_one (a : FramedAlignedSimplex J p) :
    a.path (SSet.stdSimplex.const 1 1 (op ⦋p⦌)) = a.toFramedSpread.centre := by
  refine FramedAlignedSimplex.ext' (AlignedSimplex.ext_normal rfl fun x hx => ?_) rfl rfl
  refine (a.path_normal _ hx).trans ?_
  refine Eq.trans ?_ (a.toSpreadSimplex.centre_normal
    ((a.toSpreadSimplex.centre.mem_iff x).2 ((a.mem_iff x).1 hx))).symm
  rw [FramedAlignedSimplex.pathNormal, clock_const_one]
  simp

variable (J)

/-- Framed spread tubes with the tangles on their centres, as a map. -/
def framedCentre : framedSpreadSSet J ⟶ framedAlignedSSet J where
  app _ := TypeCat.ofHom FramedSpreadSimplex.centre
  naturality _ _ f := by
    ext a : 3
    exact FramedAlignedSimplex.ext'
      (SpreadSimplex.centre_restrict a.toSpreadSimplex f.unop.toOrderHom) rfl rfl

/-- The homotopy to the centre. -/
def centreHomotopy : framedAlignedSSet J ⊗ Δ[1] ⟶ framedAlignedSSet J where
  app _ := TypeCat.ofHom fun z => FramedAlignedSimplex.path z.1 z.2
  naturality _ _ f := by
    ext z : 3
    exact FramedAlignedSimplex.path_restrict f.unop.toOrderHom z.1 z.2

/-- **Framed spread tubes are homotopy equivalent over the parameters to those with tangles.** -/
theorem isFibreHomotopyEquivalence_framedCentre :
    IsFibreHomotopyEquivalence (framedSpreadProj J)
      (framedAlignedToSpread J ≫ framedSpreadProj J) (framedCentre J) := by
  refine ⟨rfl, framedAlignedToSpread J, rfl, .refl _, .symm _ _ (.rel _ _
    ⟨centreHomotopy J, rfl, ?_, ?_⟩)⟩
  · ext L a : 4
    exact FramedAlignedSimplex.path_const_zero a
  · ext L a : 4
    exact FramedAlignedSimplex.path_const_one a

end HigherFusion

end
