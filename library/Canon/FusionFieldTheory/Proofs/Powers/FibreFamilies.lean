/-
Families over homotopy fibres and families moved at one parameter.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ComponentEquivalence
import Canon.FusionFieldTheory.Proofs.Powers.FamilyTheory
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# Families over homotopy fibres

The points of a homotopy fibre have images joined to the base point along their own paths. So a
map of homotopy fibres given on the fibre by values with constant paths is, up to homotopy, the
induced map as soon as those values are joined to the images along these paths.

## Main definitions

* `FusionFieldTheory.fibreTrack`: the paths of the points of a homotopy fibre.

## Main results

* `FusionFieldTheory.exists_isHomotopic_app_eq`: moving a map at one point.
* `FusionFieldTheory.isHomotopic_hoFiberMap_of_track`: values with constant paths.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow.DualLink

noncomputable section

namespace FusionFieldTheory

/-- **Moving a map at a point.** A map into a Kan complex is homotopic to one with any value at
a given point in the component of its value there. -/
theorem exists_isHomotopic_app_eq {A P : SSet.{u}} [SSet.KanComplex P] (f : A ⟶ P) (a : A _⦋0⦌)
    {y : P _⦋0⦌} (h : SSet.π₀.mk (f.app (op ⦋0⦌) a) = SSet.π₀.mk y) :
    ∃ g : A ⟶ P, Canon.IsHomotopic f g ∧ g.app (op ⦋0⦌) a = y := by
  obtain ⟨E⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq (K := P) h
  let i : Δ[0] ⟶ A := SSet.const a
  let l : Δ[1] ⟶ P := SSet.yonedaEquiv.symm E.edge
  have : IsSplitMono i :=
    ⟨⟨⟨SSet.stdSimplex.isTerminalObj₀.from A, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  have hl₀ : (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ ≫ l = i ≫ f := by
    rw [SSet.ι₀_snd_assoc, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.const_comp]
    exact (congrArg SSet.yonedaEquiv.symm E.src_eq).trans (SSet.yonedaEquiv_symm_zero _)
  have hl₁ : (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ ≫ l = SSet.const y := by
    rw [SSet.ι₁_snd_assoc, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact (congrArg SSet.yonedaEquiv.symm E.tgt_eq).trans (SSet.yonedaEquiv_symm_zero _)
  obtain ⟨T, hT₀, hT⟩ := Canon.exists_homotopy_extension i f (snd _ _ ≫ l) hl₀
  refine ⟨SSet.ι₁ ≫ T, Canon.IsHomotopic.of_homotopy T hT₀ rfl, ?_⟩
  have e : i ≫ SSet.ι₁ ≫ T = SSet.const y := by
    rw [← SSet.ι₁_comp_assoc, hT, hl₁]
  exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv
    ((SSet.const_comp _ _).symm.trans e)).trans (SSet.yonedaEquiv_const _))

variable {X Y : SSet.{0}} (f : X ⟶ Y) (y : Y _⦋0⦌)

/-- The paths of the points of a homotopy fibre, as a homotopy. -/
def fibreTrack : hoFiber f y ⊗ Δ[1] ⟶ Y :=
  (hoPullback.path f (SSet.const y : Δ[0] ⟶ Y) ▷ Δ[1]) ≫ pathSpace.contractionEnd Y ≫
    pathSpace.ev Y 0

theorem ι₀_fibreTrack : SSet.ι₀ ≫ fibreTrack f y = hoFiber.ι f y ≫ f := by
  unfold fibreTrack hoFiber hoFiber.ι
  rw [SSet.ι₀_comp_assoc, reassoc_of% (pathSpace.ι₀_contractionEnd Y)]
  exact (hoPullback.condition₀ _ _).symm

theorem ι₁_fibreTrack : SSet.ι₁ ≫ fibreTrack f y = SSet.const y := by
  unfold fibreTrack hoFiber
  rw [SSet.ι₁_comp_assoc, reassoc_of% (pathSpace.ι₁_contractionEnd Y),
    pathSpace.const_ev, Category.comp_id]
  exact (hoPullback.condition₁ _ _).symm.trans (SSet.comp_const _ _)

variable {X' Y' : SSet.{0}} {f' : X' ⟶ Y'} (α : X ⟶ X') (γ : Y ⟶ Y') (e : f ≫ γ = α ≫ f')

/-- **Values with constant paths.** Values over a homotopy fibre which lie over the image of the
base point and are joined to the images of the points along their paths give, with constant paths,
the map of homotopy fibres up to homotopy. -/
theorem isHomotopic_hoFiberMap_of_track (H : hoFiber f y ⊗ Δ[1] ⟶ X')
    (hH : H ≫ f' = fibreTrack f y ≫ γ) (h₀ : SSet.ι₀ ≫ H = hoFiber.ι f y ≫ α)
    (h₁ : (SSet.ι₁ ≫ H) ≫ f' = SSet.const (γ.app (op ⦋0⦌) y)) :
    Canon.IsHomotopic (hoFiber.map α γ e y)
      (hoPullback.lift (a := SSet.ι₁ ≫ H)
        (b := SSet.stdSimplex.isTerminalObj₀.from (hoFiber f y))
        (g := (SSet.const (γ.app (op ⦋0⦌) y) : Δ[0] ⟶ Y'))
        (h₁.trans (SSet.comp_const _ _).symm) : _ ⟶ hoFiber f' (γ.app (op ⦋0⦌) y)) := by
  unfold hoFiber hoFiber.map hoFiber.ι at *
  let P := hoPullback.path f (SSet.const y : Δ[0] ⟶ Y)
  let T : hoPullback f (SSet.const y : Δ[0] ⟶ Y) ⊗ Δ[1] ⟶ pathSpace Y' :=
    (P ▷ Δ[1]) ≫ pathSpace.contractionEnd Y ≫ (ihom Δ[1]).map γ
  have hT₀ : H ≫ f' = T ≫ pathSpace.ev Y' 0 := by
    simp only [T, P, hH, fibreTrack, Category.assoc, pathSpace.map_ev]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  have hT₁ : SSet.stdSimplex.isTerminalObj₀.from _ ≫
      (SSet.const (γ.app (op ⦋0⦌) y) : Δ[0] ⟶ Y') = T ≫ pathSpace.ev Y' 1 := by
    simp only [T, P, Category.assoc, pathSpace.map_ev]
    rw [reassoc_of% (pathSpace.contractionEnd_ev_one Y), whiskerRight_fst_assoc,
      ← hoPullback.condition₁_assoc]
    simp [SSet.comp_const, SSet.const_comp]
  refine Canon.IsHomotopic.of_homotopy (hoPullback.mk H _ T hT₀ hT₁) ?_ ?_
  · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hoPullback.mk_fst, h₀]
      exact (hoPullback.map_fst _ _ _ _ _).symm
    · rw [Category.assoc, hoPullback.mk_path]
      simp only [T]
      rw [SSet.ι₀_comp_assoc, reassoc_of% (pathSpace.ι₀_contractionEnd Y)]
      exact (hoPullback.map_path _ _ _ _ _).symm
  · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hoPullback.mk_fst, hoPullback.lift_fst]
    · rw [Category.assoc, hoPullback.mk_path, hoPullback.lift_path]
      simp only [T]
      rw [SSet.ι₁_comp_assoc, reassoc_of% (pathSpace.ι₁_contractionEnd Y),
        pathSpace.const_map, ← hoPullback.condition₁_assoc, Category.assoc, reassoc_of% h₁]
      simp [SSet.comp_const, SSet.const_comp]

end FusionFieldTheory
