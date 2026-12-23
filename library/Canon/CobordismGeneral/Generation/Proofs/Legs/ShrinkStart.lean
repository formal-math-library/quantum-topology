import Canon.CobordismGeneral.Generation.Proofs.Analysis.InclDeriv
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkFamily
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Regrid

/-!
# The start of the shrink

At shift zero, scale one and factor one the patches of the stages have the points of the chart
over the squeezed intervals, with their frames, labels and colours.  So the family of that stage
is the given family cut to these intervals.

## Main results

* `CobordismGeneral.Generation.inclLinear_blowParam_start`: the points at the start.
* `CobordismGeneral.Generation.BirthChart.shrinkFamily_eq_regrid`: the start is the cut family.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.DimensionOne (keepCoords)
open CobordismLow.Patches (padCoords padCoords_apply_of_lt padCoords_apply_of_le)
open CobordismLow.Sites (IsRegridding regrid mem_total_regridFamily_iff)
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (gridOf IsPatchOf coordinateFrame coordinateValue inclLinear_fst)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.Generation

variable {j N : ℕ} {P R : Type} [TopologicalSpace P] [TopologicalSpace R] {k : Fin (j + 2) → ℕ}
  {p : Fin (j + 2)} {φ : Coord (j + 2) × P → (Fin N → ℝ) × Coord (j + 2)}
  {F : Coord (j + 2) × P → ℝ} {B : MovingGrid P k} {dom : Set (Coord (j + 2) × P)}
  {S : BlowStage P R} {w : R} {u : Coord (j + 2)}

/-- **At the start the stage has the points of the patch.** -/
theorem inclLinear_blowParam_start (h : IsAxisPatch p B dom (fun q ↦ (φ q).2) F)
    (h₀ : S.shift w = 0) (h₁ : S.scale w = 1) (h₂ : S.factor w = 1)
    (hu : (u, S.base w) ∈ dom) :
    inclLinear (j + 2) (blowCoords j N) (blowParam p φ F S (u, w)) =
      inclLinear (j + 2) N (φ (u, S.base w)) := by
  have ht : (blowParam p φ F S (u, w)).2 = (φ (u, S.base w)).2 := by
    simp only [blowParam, BlowStage.lift, h₁, h₂, h.scaledTimes_one hu]
  have hx : (blowParam p φ F S (u, w)).1 =
      padCoords (2 * N + 3) _ (keepCoords N (φ (u, S.base w)).1) := by
    simp only [blowParam, h₀, h₁, axisBlow_one, blowPosition_zero, Prod.fst_sub, sub_add_cancel]
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · generalize blowParam p φ F S (u, w) = z at ht hx
    obtain ⟨x, t⟩ := z
    obtain rfl : x = padCoords (2 * N + 3) _ (keepCoords N (φ (u, S.base w)).1) := hx
    rw [inclLinear_fst, show φ (u, S.base w) = ((φ (u, S.base w)).1, (φ (u, S.base w)).2) from rfl,
      inclLinear_fst]
    by_cases hi : i < blowCoords j N
    · rw [dif_pos hi]
      by_cases hi' : i < 2 * N + 3
      · rw [padCoords_apply_of_lt _ _ hi']
        by_cases hN : i < N <;> simp [keepCoords, hN]
      · rw [padCoords_apply_of_le _ _ (not_lt.1 hi'), dif_neg (show ¬i < N by omega)]
    · have : 2 * N + 3 + 2 * (j + 2) ≤ i := not_lt.1 hi
      rw [dif_neg hi, dif_neg (show ¬i < N by omega)]
  · exact ht

variable {a b : SimplexCategory} {m : ℕ} {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}

namespace BirthChart

variable (C : BirthChart p Q σ) {T : Type} [TopologicalSpace T] [T2Space T]
  {S : BlowStage (Canon.TopologicalSimplex a.len) T}
  {D : MovingGrid (Canon.TopologicalSimplex a.len) k}
  (hS : (C.shrinkPatches S D).IsPlaced (D.comap S.base))
  (g : C(Canon.TopologicalSimplex b.len, T))

/-- **The start of the shrink is the family cut to the squeezed intervals.** -/
theorem shrinkFamily_eq_regrid (hD : IsAxisSqueeze p (gridOf σ.family.intervals) D C.dom C.func)
    (h₀ : ∀ t, S.shift (g t) = 0) (h₁ : ∀ t, S.scale (g t) = 1) (h₂ : ∀ t, S.factor (g t) = 1)
    {J : IntervalGrid k b.len} (hJ : IsRegridding σ (S.base.comp g) J)
    (hgrid : J = (D.comap S.base).grid g) :
    C.shrinkFamily hS g = regrid hJ := by
  subst hgrid
  have hpoint : ∀ u t, (u, S.base (g t)) ∈ C.dom →
      inclLinear (j + 2) (blowCoords j C.size) (blowParam p C.map C.func S (u, g t)) =
        inclLinear (j + 2) C.size (C.map (u, S.base (g t))) := fun u t hu ↦
    inclLinear_blowParam_start C.isAxisPatch (h₀ t) (h₁ t) (h₂ t) hu
  refine (Sites.eq_labelled hS (C.continuousOn_shrinkTag S D) g rfl
    (fun β ↦ Set.ext fun x ↦ ?_) fun β u x hu he ↦ ?_).symm
  · change (timeParam x ∈ ((D.comap S.base).grid g).box ∧
        ((x.1, S.base (g x.2)) : Point (j + 2) a.len) ∈ σ.family.part β) ↔ _
    refine Iff.trans ?_ ((C.shrinkPatches S D).mem_piece_iff g _ x).symm
    constructor
    · rintro ⟨hbox, hpart⟩
      obtain ⟨⟨u, s⟩, hu, he⟩ : ((x.1, S.base (g x.2)) : Point (j + 2) a.len) ∈
          (fun q ↦ inclPoint C.size (C.map q, q.2)) '' C.dom := by
        rw [C.isPatch.image_eq]
        exact ⟨trivial, mem_iUnion.2 ⟨β, hpart⟩⟩
      have hpart' : inclPoint C.size (C.map (u, s), s) ∈ σ.family.part β := by
        dsimp only at he
        rw [he]
        exact hpart
      simp only [inclPoint_eq, Prod.mk.injEq] at he
      obtain ⟨he, rfl⟩ := he
      have hT : (C.map (u, S.base (g x.2))).2 ∈ D.span (S.base (g x.2)) := by
        have h' : x.1.2 ∈ D.span (S.base (g x.2)) := (MovingGrid.mem_box_grid _ _).1 hbox
        rw [← he] at h'
        exact h'
      have hax : (Pi.single p (u p), S.base (g x.2)) ∈ C.dom := by
        refine hD.axis_mem _ _ ?_
        have e : (C.map (u, S.base (g x.2))).2 (Fin.last j).castSucc = u p := C.time_axis _ hu
        exact ⟨(hT _).1.le.trans_eq e, e.symm.trans_le (hT _).2.le⟩
      refine ⟨β, u, rfl, ⟨⟨⟨hax, ?_⟩, ?_⟩, ?_⟩, (hpoint u x.2 hu).trans he⟩
      · simpa only [BlowStage.lift, h₁ x.2, axisScale_one] using hu
      · simp only [BlowStage.lift, h₁ x.2, h₂ x.2, C.isAxisPatch.scaledTimes_one hu]
        exact hT
      · simp only [mem_ofPred_eq, h₁ x.2, axisScale_one]
        exact ⟨hu, hpart'⟩
    · rintro ⟨γ, u, rfl, hu, he⟩
      have hc : (u, S.base (g x.2)) ∈ C.colourSet γ := by
        simpa only [mem_ofPred_eq, h₁ x.2, axisScale_one] using hu.2
      refine ⟨(MovingGrid.mem_box_grid _ _).2 ?_, ?_⟩
      · change x.1.2 ∈ D.span (S.base (g x.2))
        rw [← he]
        exact hu.1.2
      · have hp := hc.2
        rw [inclPoint_eq] at hp
        rwa [← (hpoint u x.2 hc.1).symm.trans he]
  · have hc : (u, S.base (g x.1.2)) ∈ C.colourSet β := by
      simpa only [mem_ofPred_eq, h₁ x.1.2, axisScale_one] using hu.2
    have he' : inclPoint C.size (C.map (u, S.base (g x.1.2)), S.base (g x.1.2)) =
        ((x.1.1, S.base (g x.1.2)) : Point (j + 2) a.len) := by
      rw [inclPoint_eq]
      exact Prod.ext ((hpoint u x.1.2 hc.1).symm.trans he) rfl
    have hval : value (regrid hJ) x = coordinateValue σ C.map (u, S.base (g x.1.2)) := by
      rw [C.isPatch.coordinateValue_eq hc.1]
      exact congrArg (value σ) (Subtype.ext he'.symm)
    rw [hval]
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · change _ = inclLinear (j + 2) (blowCoords j C.size)
        (fibreDeriv (blowParam p C.map C.func S) (u, g x.1.2) (C.shrinkFrame S (u, g x.1.2) i))
      have hf : C.shrinkFrame S (u, g x.1.2) i =
          coordinateFrame σ C.map (u, S.base (g x.1.2)) i := by
        simp [shrinkFrame, h₁ x.1.2]
      rw [hf, C.isPatch.coordinateValue_eq hc.1, ← C.isPatch.fibreDeriv_frame hc.1 i]
      exact inclLinear_congr_of_hasFDerivAt
        (C.isPatch.smooth.hasFDerivAt (q := (u, S.base (g x.1.2))) hc.1)
        ((isSmoothAlongFibres_blowParam C.isAxisPatch C.isPatch.smooth).hasFDerivAt
          (q := (u, g x.1.2)) hu.1.1)
        (eventually_of_mem
          ((C.isPatch.isOpen.preimage (Continuous.prodMk_left (S.base (g x.1.2)))).mem_nhds hc.1)
          fun e he ↦ (hpoint e x.1.2 he).symm) _
    · simp [shrinkTag, h₁ x.1.2]

end BirthChart

end CobordismGeneral.Generation
