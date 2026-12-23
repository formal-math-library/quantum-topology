import Canon.Lemmas.ComplementaryLemmas.FilteredSpectrum.PageImage
import Canon.Lemmas.ComplementaryLemmas.TotTower.PathComplexFilling
import Canon.Lemmas.ComplementaryLemmas.TotTower.SpectrumFirstPage
import Canon.Lemmas.StableHomotopy.LoopShift
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# A cosimplicial spectrum with a second differential that is not zero

The second differential of the spectral sequence of the cosimplicial spectrum of loops, paths and
points of a spectrum `Z` is not zero as soon as `Z` has a homotopy group that is not zero.
-/

universe u

open CategoryTheory SequentialSpectrum Opposite
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas.PathComplex

open SequentialTower TotStage

variable (Z : SequentialSpectrum.{u})

/-- The terms of negative index of a tower of total spectra have no homotopy. -/
theorem eq_zero_of_neg (Y : CosimplicialObject SequentialSpectrum.{u}) (n : ℤ) (hn : n < 0) (k : ℤ)
    (x : (group k).obj ((totSpectrumTower Y).obj (op n))) : x = 0 := by
  have e : 𝟙 (totSpectrum Y (0 : ℕ)) = 0 :=
    hom_ext fun m f => Subtype.ext (funext fun k => absurd k.2 (by simp))
  have h : 𝟙 ((totSpectrumTower Y).obj (op n)) = 0 := by
    rw [← (termIso Y n 0 (by omega)).hom_inv_id, ← Category.id_comp (termIso Y n 0 _).inv, e,
      Limits.zero_comp, Limits.comp_zero]
  refine (ConcreteCategory.congr_hom ((group k).map_id _) x).symm.trans ?_
  rw [h, group_map_zero]
  rfl

/-- The stage of index `0` is the loop spectrum. -/
def zeroStageIso : totSpectrum (object Z) (1 : ℕ) ≅ Z.loop where
  hom := toLoop Z 1 one_pos
  inv := ofLoop Z ≫ totSpectrumMap (object Z) one_le_two
  hom_inv_id := toLoop_ofLoop Z
  inv_hom_id := ofLoop_toLoop Z

/-- A map of the tower to its term of index `0` induces zero on homotopy groups if and only if the
map to the loop spectrum does. -/
theorem map_towerMap_eq_zero_iff (n : ℕ) (k : ℤ) :
    (group k).map (Tower.towerMap (totSpectrumTower (object Z)) n 0 (by omega)) = 0 ↔
      (group k).map (toLoop Z (n + 1 : ℕ) (by simp)) = 0 := by
  have h : (termIso (object Z) n (n + 1) (by omega)).hom ≫ toLoop Z (n + 1 : ℕ) (by simp) =
      Tower.towerMap (totSpectrumTower (object Z)) n 0 (by omega) ≫
        (termIso (object Z) 0 1 (by omega) ≪≫ zeroStageIso Z).hom :=
    (reassoc_of% termIso_hom_comp (object Z) (show (0 : ℤ) ≤ n by omega)
      (N := n + 1) (M := 1) (by omega) (by omega) (by simp)) (zeroStageIso Z).hom
  have h' := congrArg (group k).map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, Limits.zero_comp] at h'
    exact Limits.zero_of_epi_comp _ h'
  · rw [e, Limits.comp_zero] at h'
    exact Limits.zero_of_comp_mono _ h'.symm

/-- The group at `(0, q)` of the third page vanishes. -/
theorem isZero_thirdPage (q : ℤ) : Limits.IsZero
    (((spectralSequence (totSpectrumTower (object Z))).page 3).X (0, q)) :=
  (Tower.isZero_page_iff fibers _ (eq_zero_of_neg _) 3 2 q (by omega) (by omega)).2
    ((map_towerMap_eq_zero_iff Z 2 _).2 (group_map_toLoop Z _))

/-- The group at `(0, q)` of the second page vanishes only where the homotopy of the loop spectrum
does. -/
theorem isZero_of_secondPage (q : ℤ) (h : Limits.IsZero
    (((spectralSequence (totSpectrumTower (object Z))).page 2).X (0, q))) :
    Limits.IsZero ((group (-q)).obj Z.loop) := by
  have h := (map_towerMap_eq_zero_iff Z 1 _).1
    ((Tower.isZero_page_iff fibers _ (eq_zero_of_neg _) 2 1 q (by omega) (by omega)).1 h)
  have e := congrArg (group (-q)).map (ofLoop_toLoop Z)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at e
  refine (Limits.IsZero.iff_id_eq_zero _).2 (e.symm.trans ?_)
  exact (congrArg ((group (-q)).map (ofLoop Z) ≫ ·) h).trans Limits.comp_zero

/-- The second differential `d₂ : E₂^{0,t} → E₂^{2,t+1}` is not zero if the homotopy group
`π_t ΩZ = π_{t+1} Z` is not trivial. -/
theorem secondPage_d_ne_zero (t : ℤ) [Nontrivial (Z.homotopyGroup (t + 1))] :
    ((spectralSequence (totSpectrumTower (object Z))).page 2).d (0, -t) (2, -(t + 1)) ≠ 0 := by
  intro hd
  let E := spectralSequence (totSpectrumTower (object Z))
  have ex : (E.page 2).ExactAt (0, -t) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (isZero_thirdPage Z (-t)).of_iso (E.iso 2 3 (0, -t))
  rw [(E.page 2).exactAt_iff' (-2, -t + 1) (0, -t) (2, -(t + 1))
    (ComplexShape.prev_eq' _ (Prod.ext rfl (show -t + 1 + (1 - 2) = -t by omega)))
    (ComplexShape.next_eq' _ (Prod.ext rfl (show -t + (1 - 2) = -(t + 1) by omega)))] at ex
  have h₂ : Limits.IsZero ((E.page 2).X (0, -t)) := by
    refine ex.isZero_of_both_zeros (Limits.IsZero.eq_of_src ?_ _ _) hd
    refine Limits.IsZero.of_iso ?_ (E.iso 1 2 (-2, -t + 1)).symm
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_firstPage (object Z) _ _ (by omega))
  have h := isZero_of_secondPage Z (-t) h₂
  rw [neg_neg] at h
  have h' : Subsingleton (Z.loop.homotopyGroup t) := AddCommGrpCat.subsingleton_of_isZero h
  exact not_subsingleton _ (Z.loopHomotopyGroupEquiv t).symm.toEquiv.subsingleton

/-- For the sphere spectrum `S` the differential `d₂ : E₂^{0,-1} → E₂^{2,0}` is not zero. -/
theorem sphere_secondPage_d_ne_zero :
    ((spectralSequence (totSpectrumTower (object sphereSpectrum.{u}))).page 2).d (0, 1) (2, 0) ≠
      0 :=
  have : Nontrivial (sphereSpectrum.{u}.homotopyGroup (-1 + 1)) :=
    inferInstanceAs (Nontrivial (sphereSpectrum.{u}.homotopyGroup 0))
  secondPage_d_ne_zero sphereSpectrum.{u} (-1)

end ComplementaryLemmas.PathComplex
