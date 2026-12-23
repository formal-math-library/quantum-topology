import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightBirthModel
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StarStages

/-!
# Families of straight births

Straight births with a family of framings give labelled families: the rows and the form of the
framing, the fold as profile, the standard frame and the framing as label.  Their last time is
critical exactly on the axis at the critical points of the fold between the two times, so they
have no critical point exactly when the fold rises there.

## Main definitions

* `CobordismGeneral.Generation.StraightData`: intervals, fold, framings and colour.
* `CobordismGeneral.Generation.StraightData.family`: the labelled families.

## Main results

* `CobordismGeneral.Generation.StraightData.family_congr`, `family_comap`: equal and pulled back
  data give equal families.
* `CobordismGeneral.Generation.StraightData.isRegular_family_iff`: when there is no critical point.
* `CobordismGeneral.Generation.StraightData.mem_filtration_zero_iff`: the first class.
-/

open CategoryTheory Simplicial Opposite Set Matrix Function Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.Sites
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (IsRegular)

noncomputable section

namespace CobordismGeneral.Generation

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {j i m : ℕ}

/-- Straight births of upper index `i` in `j + 2` dimensions with framings and a colour. -/
structure StraightData (P : Type) [TopologicalSpace P] {j : ℕ} (k : Fin (j + 2) → ℕ)
    (m i : ℕ) where
  /-- The intervals. -/
  grid : MovingGrid P k
  /-- The fold. -/
  profile : ℝ × P → ℝ
  /-- The time before the fold. -/
  left : C(P, ℝ)
  /-- The time after the fold. -/
  right : C(P, ℝ)
  /-- The framings. -/
  framing : C(P, FramingSpace i (j + 2))
  /-- The colour. -/
  colour : Fin m
  /-- There is a vector for the axis. -/
  one_le : 1 ≤ i
  /-- There are at most as many vectors as dimensions. -/
  le_top : i ≤ j + 2
  /-- The intervals and the fold are straight. -/
  straight : IsStraightBirth i grid profile left right

namespace StraightData

variable {k : Fin (j + 2) → ℕ} (X : StraightData P k m i)

/-- The model of straight data. -/
theorem isProfileModel : IsProfileModel X.grid (timedRows X.framing) (foldProfile j X.profile)
    (modelForm X.framing (i - 1)) (standardFrame (j + 1) P) (some X.colour) :=
  (X.straight.isBirthModel _).isProfileModel X.framing X.one_le X.le_top (map_continuous _)
    linearIndependent_standardFrame

variable [T2Space P] {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The labelled families of straight data. -/
def family : StructuredFamily (fieldStructure (labelType (j + 2))) m k a :=
  X.isProfileModel.family (framingLabel X.framing).continuous.continuousOn g

/-- Straight data with the same colour, intervals, fold and framings along two simplices of
parameters give the same family. -/
theorem family_congr [T2Space P'] (Y : StraightData P' k m i)
    (g' : C(Canon.TopologicalSimplex a.len, P')) (hc : X.colour = Y.colour)
    (hI : X.grid.grid g = Y.grid.grid g') (hμ : ∀ x s, Y.profile (x, g' s) = X.profile (x, g s))
    (hB : ∀ s, Y.framing (g' s) = X.framing (g s)) : X.family g = Y.family g' := by
  refine X.isProfileModel.family_congr _ g Y.isProfileModel _ g' (congrArg some hc) hI
    (fun u s ↦ ?_) fun u s _ ↦ ⟨rfl, funext fun l ↦ ?_⟩
  · refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last => simp [foldProfile, hμ, hB]
    | cast r => simp [hB]
  · simp [framingLabel, hB]

/-- The families are natural in the simplices of parameters. -/
theorem family_comp_map {b : SimplexCategory} (f : b ⟶ a) :
    X.family (g.comp (Canon.TopologicalSimplex.map f)) =
      (X.family g).reindex some (fun _ ↦ OrderHom.id) f :=
  Sites.labelled_comp_map X.isProfileModel.isPlaced (tag := fun _ ↦ framingLabel X.framing)
    (fun _ ↦ (framingLabel X.framing).continuous.continuousOn) g f

/-- Straight data pulled back along a map of parameters. -/
def comap (φ : C(P', P)) : StraightData P' k m i where
  grid := X.grid.comap φ
  profile z := X.profile (z.1, φ z.2)
  left := X.left.comp φ
  right := X.right.comp φ
  framing := X.framing.comp φ
  colour := X.colour
  one_le := X.one_le
  le_top := X.le_top
  straight :=
    { fold := X.straight.fold.comap φ
      centre := fun r hr s ↦ X.straight.centre r hr (φ s)
      untimed := fun r hr c s ↦ X.straight.untimed r hr c (φ s)
      row := fun r hr hr' c s ↦ X.straight.row r hr hr' c (φ s) }

/-- The families of pulled back data. -/
theorem family_comap [T2Space P'] (φ : C(P', P))
    (g' : C(Canon.TopologicalSimplex a.len, P')) :
    (X.comap φ).family g' = X.family (φ.comp g') :=
  (X.comap φ).family_congr g' X (φ.comp g') rfl rfl (fun _ _ ↦ rfl) fun _ ↦ rfl

/-- Equal pullbacks give equal families. -/
theorem family_eq_of_comap [T2Space P'] {Y : StraightData P' k m i} (φ : C(P', P))
    (hc : Y.colour = X.colour) (hI : Y.grid = X.grid.comap φ)
    (hμ : ∀ x s, Y.profile (x, s) = X.profile (x, φ s))
    (hB : ∀ s, Y.framing s = X.framing (φ s)) (g' : C(Canon.TopologicalSimplex a.len, P')) :
    Y.family g' = X.family (φ.comp g') :=
  Y.family_congr g' X (φ.comp g') hc (by rw [hI]; rfl) (fun x s ↦ (hμ x (g' s)).symm)
    fun s ↦ (hB (g' s)).symm

/-- **No critical point means a rising fold.** -/
theorem isRegular_family_iff :
    IsRegular (X.family g).family ↔
      ∀ s, ∀ x ∈ Icc (X.left (g s)) (X.right (g s)),
        0 < deriv (fun x ↦ X.profile (x, g s)) x := by
  set A := profilePatches (timedRows X.framing) (foldProfile j X.profile)
    (modelForm X.framing (i - 1)) X.grid (standardFrame (j + 1) P) (some X.colour)
  have hμ := X.straight.fold.smooth
  have hP : Sites.IsPatchOf (X.family g).family.total univ
      {q | (q.1, g q.2) ∈ A.dom ⟨0, Nat.one_pos⟩}
      (fun q ↦ A.param ⟨0, Nat.one_pos⟩ (q.1, g q.2)) :=
    Sites.isPatchOf_labelled X.isProfileModel.isPlaced _ g _ fun l ↦
      Fin.ext (Nat.lt_one_iff.1 l.2)
  have hcrit : ∀ u s, profileTimes (timedRows X.framing) (foldProfile j X.profile)
        (modelForm X.framing (i - 1)) (u, g s) ∈ X.grid.span (g s) →
      (¬ SurjectsOntoTimesFrom (verticalTangent (X.family g).family.total
          (inclPoint A.coords (A.param ⟨0, Nat.one_pos⟩ (u, g s), s))) (Fin.last (j + 1)) ↔
        ∀ v, profileDeriv (timedRows X.framing) (foldProfile j X.profile)
          (modelForm X.framing (i - 1)) (u, g s) v (Fin.last (j + 1)) = 0) := fun u s hu ↦ by
    let last : (Fin (j + 2 + 1) → ℝ) × Coord (j + 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) (Fin.last (j + 1))).comp
        (ContinuousLinearMap.snd ℝ _ _)
    refine (hP.not_surjects_last_iff (q := (u, s)) hu (fun _ _ ↦ rfl)
      (last.hasFDerivAt.comp u (hasFDerivAt_profileParam
        (isSmoothAlongFibres_foldProfile hμ) (u, g s)))).trans ?_
    rw [ContinuousLinearMap.ext_iff]
    rfl
  constructor
  · intro hreg s x hx
    refine X.straight.fold.deriv_pos_of_ne_zero (fun y hy hd ↦ ?_) hx
    obtain ⟨u, hu, hv⟩ := exists_axis_point X.framing X.one_le X.straight (g s)
      (Ioo_subset_Icc_self (X.straight.fold.mem_Ioo_of_mem_span hy)) hd
    exact (hcrit u s hu).2 hv (hreg _ (hP.mem_inter (q := (u, s)) hu).2)
  · intro hpos p hp
    have hp' : p ∈ univ ∩ (X.family g).family.total := ⟨trivial, hp⟩
    rw [← hP.image_eq] at hp'
    obtain ⟨⟨u, s⟩, hu, rfl⟩ := hp'
    by_contra hns
    have hv := (hcrit u s hu).1 hns
    let z : Fin i := ⟨i - 1, by have := X.one_le; omega⟩
    obtain ⟨hw, hl⟩ := (exists_moving_vector hμ X.framing X.one_le (u, g s) i).resolve_left
      fun ⟨v, _, h⟩ ↦ h (hv v)
    have hz : timedRow (X.framing (g s)).1 u (Fin.last j) = (X.framing (g s)).1 z ⬝ᵥ u :=
      timedRow_apply_row _ u (by have := X.one_le; simp [z]; omega)
    have haxis : ∀ a : Fin i, (a : ℕ) < i - 1 → (X.framing (g s)).1 a ⬝ᵥ u = 0 :=
      fun a ha ↦ hl a a.2 ha
    have hspan : ![(X.framing (g s)).1 z ⬝ᵥ u, X.profile ((X.framing (g s)).1 z ⬝ᵥ u, g s)] ∈
        (lastTwoGrid X.grid).span (g s) := fun r ↦ by
      have hT := hu (lastDirections j r)
      match r with
      | 0 =>
        change profileTimes _ _ _ (u, g s) (Fin.last j).castSucc ∈ _ at hT
        rw [profileTimes_castSucc, timedRows_apply, hz] at hT
        exact hT
      | 1 =>
        change profileTimes _ _ _ (u, g s) (Fin.last (j + 1)) ∈ _ at hT
        rw [profileTimes_last_of_fixed X.framing X.one_le hw, Finset.sum_eq_zero, sub_zero] at hT
        · exact hT
        · intro a _
          split_ifs with ha
          · rw [haxis a ha, zero_pow two_ne_zero]
          · rfl
    obtain ⟨v, -, hv'⟩ := exists_framing_values (X.framing (g s)) (Pi.single z 1)
    have hd := hv v
    rw [foldModel_deriv_last hμ X.framing X.one_le, hv', Pi.single_eq_same, one_mul,
      modelBilin_apply, hw, sub_self, zero_dotProduct, Finset.sum_eq_zero fun a _ ↦ by
        split_ifs with ha
        · rw [haxis a ha, zero_mul]
        · rfl,
      sub_zero, mul_zero, add_zero] at hd
    exact (hpos s _ (Ioo_subset_Icc_self (X.straight.fold.mem_Ioo_of_mem_span hspan))).ne' hd

end StraightData

section Index

variable {d : Local.Index (j + 2)} [T2Space P] {a : SimplexCategory}
  (X : StraightData P (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card i)
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- **The first class of the filtration** holds the families of straight data whose fold rises
between the two times. -/
theorem StraightData.mem_filtration_zero_iff :
    X.family g ∈ ((filtration (j + 1) 0).set d).obj (op a) ↔
      ∀ s, ∀ x ∈ Icc (X.left (g s)) (X.right (g s)),
        0 < deriv (fun x ↦ X.profile (x, g s)) x := by
  rw [filtration_zero_eq]
  exact X.isRegular_family_iff g

end Index

end CobordismGeneral.Generation
