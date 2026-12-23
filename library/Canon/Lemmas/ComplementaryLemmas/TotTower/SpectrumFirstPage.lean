import Canon.Lemmas.ComplementaryLemmas.SequentialTower.FirstPage
import Canon.Lemmas.ComplementaryLemmas.TotTower.Stage
import Mathlib.Algebra.Category.Grp.Zero

/-!
# The first page of the spectral sequence of a cosimplicial spectrum

The spectral sequence of the tower of total spectra of a cosimplicial spectrum `Y` has the first
page `E₁^{s,t} = π_t Yˢ` for `s ≥ 0` and `E₁^{s,t} = 0` for `s < 0`. The first differential is the
alternating sum of the cofaces.
-/

universe u

open CategoryTheory SequentialSpectrum Opposite
open scoped Simplicial

noncomputable section

namespace ComplementaryLemmas.TotStage

open SimplexMaps SequentialTower

variable (Y : CosimplicialObject SequentialSpectrum.{u}) (m : ℕ)

/-- On maps `Δᵐ → Yᵐ` that are constant on the boundary the first differential is the alternating
sum of the cofaces. -/
theorem cellToStageFiber_connecting (k k' : ℤ) (hk : 1 + k' = k) :
    (group k).map (cellToStageFiber Y m) ≫ (group k).map (fiberProj _) ≫
      connecting (stageMap Y (m + 1)) k k' hk =
    (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (group k).map (cellMap m (Y.δ i))) ≫
      (cellShiftIso m (Y.obj ⦋m + 1⦌) k k' hk).hom ≫
        (group k').map (cellToStageFiber Y (m + 1)) := by
  have i := isIso_group_map k' ((stagePullback Y m).weakEquivalences_fiberMap
    (boundaryLifting m (Y.obj ⦋m + 1⦌)))
  rw [← cancel_mono ((group k').map (fiberMap (lastMap Y (m + 1)) (toBoundary Y m)
    (stagePullback Y m).w)), Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    ← map_connecting, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp,
    cellToStageFiber_fiberMap, cellShiftIso_hom_comp, Preadditive.sum_comp]
  have e : (cellToStageFiber Y m ≫ fiberProj _) ≫ toBoundary Y m =
    piLift (fun i => cellMap m (Y.δ i)) ≫ gather m (Y.obj ⦋m + 1⦌) := ofCell_toBoundary Y m
  rw [e]
  refine (map_gather_edge m _ k k' hk _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [faceEdge_eq m _ k k' hk i, Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- The homotopy group of degree `t - m` of the homotopy fibre of the map from the `m`-th stage to
the stage before it is `π_t Yᵐ`. -/
def stageFiberIso (k t : ℤ) (hk : k + m = t) :
    (group t).obj (Y.obj ⦋m⦌) ≅ (group k).obj (fiber (stageMap Y m)) :=
  cellIso (Y.obj ⦋m⦌) m k t hk ≪≫
    @asIso _ _ _ _ ((group k).map (cellToStageFiber Y m))
      (isIso_group_map k (weakEquivalences_cellToStageFiber Y m))

/-- The connecting homomorphism between the homotopy fibres of neighbouring stages is the
alternating sum of the cofaces. -/
theorem stageFiberIso_connecting (k k' t : ℤ) (hk : k + m = t) (hk' : k' + (m + 1 : ℕ) = t)
    (hkk' : 1 + k' = k) : (stageFiberIso Y m k t hk).hom ≫ (group k).map (fiberProj _) ≫
      connecting (stageMap Y (m + 1)) k k' hkk' =
    (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (group t).map (Y.δ i)) ≫
      (stageFiberIso Y (m + 1) k' t hk').hom := by
  subst hkk'
  have e : (cellIso (Y.obj ⦋m⦌) m (1 + k') t hk).hom ≫
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (group (1 + k')).map (cellMap m (Y.δ i))) =
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (group t).map (Y.δ i)) ≫
        (cellIso (Y.obj ⦋m + 1⦌) m (1 + k') t hk).hom := by
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, cellIso_naturality]
  rw [stageFiberIso, Iso.trans_hom, asIso_hom, Category.assoc, cellToStageFiber_connecting,
    ← Category.assoc, e, stageFiberIso, Iso.trans_hom, asIso_hom, cellIso, Iso.trans_hom,
    Category.assoc, Category.assoc]

/-- A term of the tower as a stage. -/
def termIso (n : ℤ) (N : ℕ) (h : (n + 1).toNat = N) :
    (totSpectrumTower Y).obj (op n) ≅ totSpectrum Y N :=
  eqToIso (congrArg (fun N : ℕ => totSpectrum Y N) h)

/-- The maps between the terms of the tower are the maps between the stages. -/
theorem termIso_hom_comp {n r : ℤ} {N M : ℕ} (h : r ≤ n) (hN : (n + 1).toNat = N)
    (hM : (r + 1).toNat = M) (hMN : (M : ℕ∞) ≤ N) :
    (termIso Y n N hN).hom ≫ totSpectrumMap Y hMN =
      Tower.towerMap (totSpectrumTower Y) n r h ≫ (termIso Y r M hM).hom := by
  subst hN hM
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The map between two terms of the tower with the indices `s` and `s - 1` as a map between two
stages. -/
def stageArrowIso {s : ℕ} {n r : ℤ} (hn : n = s) (hr : r + 1 = n) :
    Arrow.mk (Tower.towerMap (totSpectrumTower Y) n r (by omega)) ≅ Arrow.mk (stageMap Y s) :=
  Arrow.isoMk (termIso Y n (s + 1) (by omega)) (termIso Y r s (by omega))
    (termIso_hom_comp Y (show r ≤ n by omega) _ _ _)

/-- The isomorphism `E₁^{s,t} = π_t Yˢ`, where `s - 1` may be written as any expression `r`. -/
def firstPageIsoOfPred (s : ℕ) (r t : ℤ) (h : r + 1 = s) :
    ((spectralSequence (totSpectrumTower Y)).page 1).X ((s : ℤ), -t) ≅
      (group t).obj (Y.obj ⦋s⦌) :=
  SequentialTower.firstPageIso (totSpectrumTower Y) s r (-t) (t - s) h (by omega)
    (stageArrowIso Y rfl h) ≪≫ (stageFiberIso Y s (t - s) t (by omega)).symm

/-- The first page of the spectral sequence of the tower: `E₁^{s,t} = π_t Yˢ` for `s ≥ 0`. -/
def firstPageIso (s : ℕ) (t : ℤ) :
    ((spectralSequence (totSpectrumTower Y)).page 1).X ((s : ℤ), -t) ≅
      (group t).obj (Y.obj ⦋s⦌) :=
  firstPageIsoOfPred Y s (s - 1) t (by omega)

/-- The isomorphism does not depend on the way in which `s - 1` is written. -/
theorem firstPageIso_eq (s : ℕ) (r t : ℤ) (h : r + 1 = s) :
    firstPageIso Y s t = firstPageIsoOfPred Y s r t h := by
  obtain rfl : r = s - 1 := by omega
  rfl

/-- The first differential is the alternating sum of the cofaces. -/
theorem firstPageIso_d (s : ℕ) (t : ℤ) :
    ((spectralSequence (totSpectrumTower Y)).page 1).d ((s : ℤ), -t) (((s + 1 : ℕ) : ℤ), -t) ≫
      (firstPageIso Y (s + 1) t).hom =
    (firstPageIso Y s t).hom ≫
      ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) • (group t).map (Y.δ i) := by
  have e := SequentialTower.firstPageIso_d (totSpectrumTower Y) ((s + 1 : ℕ) : ℤ) s (s - 1) (-t)
    (t - s) (t - (s + 1 : ℕ)) (by omega) (by omega) (by omega) (by omega)
    (stageArrowIso Y (s := s + 1) rfl (by omega)) (stageArrowIso Y (s := s) rfl (by omega)) rfl
  have e' := stageFiberIso_connecting Y s (t - s) (t - (s + 1 : ℕ)) t (by omega) (by omega)
    (by omega)
  have j {X X' P P' Q Q' : AddCommGrpCat.{u}} {A : X ≅ P} {A' : X' ≅ P'} {B : Q ≅ P} {B' : Q' ≅ P'}
      {d : X ⟶ X'} {c : P ⟶ P'} {q : Q ⟶ Q'} (h₁ : d ≫ A'.hom = A.hom ≫ c)
      (h₂ : B.hom ≫ c = q ≫ B'.hom) : d ≫ (A' ≪≫ B'.symm).hom = (A ≪≫ B.symm).hom ≫ q := by
    rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% h₁, Category.assoc, Iso.symm_hom, Iso.symm_hom]
    refine congrArg _ ((Iso.eq_inv_comp _).2 ?_)
    rw [← Category.assoc, h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [firstPageIso_eq Y (s + 1) s t (by omega), firstPageIsoOfPred, firstPageIso,
    firstPageIsoOfPred, j e e']

/-- The first page vanishes at `E₁^{s,t}` for `s < 0`. -/
theorem isZero_firstPage (s q : ℤ) (hs : s < 0) :
    Limits.IsZero (((spectralSequence (totSpectrumTower Y)).page 1).X (s, q)) := by
  let β : Arrow.mk (Tower.towerMap (totSpectrumTower Y) s (s - 1) (by omega)) ≅
      Arrow.mk (𝟙 (totSpectrum Y (0 : ℕ))) :=
    Arrow.isoMk (termIso Y s 0 (by omega)) (termIso Y (s - 1) 0 (by omega))
      (termIso_hom_comp Y (show s - 1 ≤ s by omega) _ _ le_rfl)
  have i : IsIso (Arrow.mk (𝟙 (totSpectrum Y (0 : ℕ)))).hom :=
    inferInstanceAs (IsIso (𝟙 (totSpectrum Y (0 : ℕ))))
  have h := Tower.group_fiber_eq_zero fibers (-(s + q)) (Arrow.mk (𝟙 (totSpectrum Y (0 : ℕ))))
  have h' : Subsingleton ((group (-(s + q))).obj (fiber (𝟙 (totSpectrum Y (0 : ℕ))))) :=
    ⟨fun x y => (h x).trans (h y).symm⟩
  exact (AddCommGrpCat.isZero_of_subsingleton _).of_iso
    (SequentialTower.firstPageIso (totSpectrumTower Y) s (s - 1) q (-(s + q)) (by omega) rfl β)

end ComplementaryLemmas.TotStage
