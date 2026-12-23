/-
The first move in a hole read on the codes with its chain map.
-/
import Canon.Bridge.Proofs.BarNatan.BigonStep
import Canon.Bridge.Proofs.BarNatan.KinkSurface
import Canon.Bridge.Proofs.BarNatan.MovingLast
import Canon.Bridge.Proofs.BarNatan.StepReading

/-!
# The first Reidemeister move in a hole

The chain map of a first move of records is, read on the codes, the map of the first move between
renumbered codes, with the sign of moving the crossing of the curl last.

## Main results

* `BarNatan.OrientedPlanarArcCode.codeEntry_actEntry_r1Inv`, `codeEntry_actEntry_r1`: the entries;
* `BarNatan.MovieStep.hasReading_act_r1Inv`, `hasReading_act_r1`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkHomology

open CategoryTheory _root_.Canon.BarNatan

variable {D D₁ D₂ D₃ : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (h₁ : (VirtualTangleDiagram.ofLinkDiagram D₁).IsPlanar)
  (h₂ : (VirtualTangleDiagram.ofLinkDiagram D₂).IsPlanar)
  (h₃ : (VirtualTangleDiagram.ofLinkDiagram D₃).IsPlanar)

/-- Renaming cylinders on both sides are the renamings with their signs. -/
theorem relabelEntry_comp_comp_relabelEntry (M : D.Relabelling D₁)
    (M' : D₂.Relabelling D₃) (B : Finset (Fin D.numCrossings)) (B₂ : Finset (Fin D₂.numCrossings))
    {B₁ : Finset (Fin D₁.numCrossings)} {B₃ : Finset (Fin D₃.numCrossings)}
    (hB₁ : B₁ = B.image M.crossing) (hB₃ : B₃ = B₂.image M'.crossing)
    (f : StateHom ℤ h₁ h₂ B₁ B₂) :
    MovieStep.relabelEntry ℤ hD h₁ M B B₁ ≫ f ≫
        MovieStep.relabelEntry ℤ h₂ h₃ M' B₂ B₃ =
      ((-1 : ℤ) ^ (inversionsOn M.crossing B + inversionsOn M'.crossing B₂)) •
        (pointSurface ℤ hD h₁ B B₁ (fun p q => q = M.point p) ≫ f ≫
          pointSurface ℤ h₂ h₃ B₂ B₃ (fun p q => q = M'.point p)) := by
  subst hB₁ hB₃
  rw [MovieStep.relabelEntry_image, MovieStep.relabelEntry_image, Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul, smul_smul, pow_add]

/-- Renaming cylinders on both sides of a surface of links. -/
theorem relabelEntry_comp_pointSurface_comp_relabelEntry (M : D.Relabelling D₁)
    (M' : D₂.Relabelling D₃) (B : Finset (Fin D.numCrossings)) (B₂ : Finset (Fin D₂.numCrossings))
    {B₁ : Finset (Fin D₁.numCrossings)} {B₃ : Finset (Fin D₃.numCrossings)}
    (hB₁ : B₁ = B.image M.crossing) (hB₃ : B₃ = B₂.image M'.crossing)
    (R : MarkedPoint D₁.toUnorientedDiagram → MarkedPoint D₂.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D₂.toUnorientedDiagram)) :
    MovieStep.relabelEntry ℤ hD h₁ M B B₁ ≫ pointSurface ℤ h₁ h₂ B₁ B₂ R H ≫
        MovieStep.relabelEntry ℤ h₂ h₃ M' B₂ B₃ =
      ((-1 : ℤ) ^ (inversionsOn M.crossing B + inversionsOn M'.crossing B₂)) •
        pointSurface ℤ hD h₃ B B₃ (fun p q => ∃ q₀, R (M.point p) q₀ ∧ q = M'.point q₀)
          (H.image M'.point) := by
  rw [relabelEntry_comp_comp_relabelEntry hD h₁ h₂ h₃ M M' B B₂ hB₁ hB₃]
  subst hB₁ hB₃
  rw [pointSurface_comp_relabel ℤ h₁ h₂ h₃, relabel_comp_pointSurface]

/-- A surface on the cylinders of a state moves through renaming cylinders. -/
theorem relabel_comp_pointSurface_self (M : D.Relabelling D₁) (B : Finset (Fin D.numCrossings))
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop)
    (R' : MarkedPoint D₁.toUnorientedDiagram → MarkedPoint D₁.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D.toUnorientedDiagram))
    (hR : ∀ p q, R' (M.point p) (M.point q) ↔ R p q) :
    pointSurface ℤ hD h₁ B (B.image M.crossing) (fun p q => q = M.point p) ≫
        pointSurface ℤ h₁ h₁ (B.image M.crossing) (B.image M.crossing) R' (H.image M.point) =
      pointSurface ℤ hD hD B B R H ≫
        pointSurface ℤ hD h₁ B (B.image M.crossing) (fun p q => q = M.point p) := by
  rw [relabel_comp_pointSurface, pointSurface_comp_relabel ℤ hD hD h₁]
  refine congrArg (fun X => pointSurface ℤ hD h₁ B (B.image M.crossing) X (H.image M.point)) ?_
  funext p q
  refine propext ⟨fun h => ?_, ?_⟩
  · obtain ⟨q₀, rfl⟩ : ∃ q₀, M.point q₀ = q :=
      (slotMatch_point M) ▸ M.slotMatch.point.surjective q
    exact ⟨q₀, (hR p q₀).1 h, rfl⟩
  · rintro ⟨q₀, h, rfl⟩
    exact (hR p q₀).2 h

end Canon.LinkHomology

namespace BarNatan.OrientedPlanarArcCode

open CategoryTheory ArcDiagram
open OrientedTangleDiagram (kink strand codeEntry codeEntry_zero codeEntry_zsmul codeEntry_sub)
open Canon.LinkHomology (MarkedPoint pointSurface inversionsOn markedCircle
  closedCircleOf_eq_iff_markedCircle)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')
  (s : (D.composite (withActive (strand a) T) J ν hJ).State)
  (t : (D.composite (withActive (kink b a) T) J' ν' hJ').State)

/-- The state of the renumbered code with the curl over a state of the code without it. -/
def curlState (B : Finset (Fin (D.composite (withActive (strand a) T) J ν hJ).numCrossings)) :
    Finset (Fin (D.kinkCode T J ν hJ J' ν' hJ').numCrossings) :=
  if b then insert (D.kinkData T J ν hJ J' ν' hJ').crossing
    (B.image (D.kinkData T J ν hJ J' ν' hJ').old)
  else B.image (D.kinkData T J ν hJ J' ν' hJ').old

theorem image_stateSet_eq_curlState_iff :
    ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν hJ J'
        ν' hJ').symm =
        D.curlState T J ν hJ J' ν' hJ' ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) ↔
      D.KinkAgree T J ν hJ J' ν' hJ' s t := by
  classical
  set ρ := D.kinkOrder T J ν hJ J' ν' hJ'
  set M := D.kinkData T J ν hJ J' ν' hJ'
  have hmem : ∀ c, c ∈ ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image ρ.symm
      ↔ t (ρ c) = true := fun c => by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Equiv.apply_symm_apply]
      exact (OrientedTangleDiagram.mem_stateSet _).1 hk
    · exact fun h => ⟨_, (OrientedTangleDiagram.mem_stateSet _).2 h, Equiv.symm_apply_apply _ _⟩
  have hold : ∀ c k, M.old k = c ↔ k.castSucc = c := fun _ _ => Iff.rfl
  have hcur : ∀ c, c ∈ D.curlState T J ν hJ J' ν' hJ' ((D.composite (withActive (strand a) T) J ν
      hJ).stateSet s) ↔
      (b = true ∧ c = M.crossing) ∨ ∃ k, s k = true ∧ k.castSucc = c := fun c => by
    unfold curlState
    split_ifs with hb
    · simp only [Finset.mem_insert, Finset.mem_image, hb, true_and]
      exact or_congr Iff.rfl (exists_congr fun k =>
        and_congr (OrientedTangleDiagram.mem_stateSet _) Iff.rfl)
    · refine Finset.mem_image.trans (Iff.trans ?_ (or_iff_right fun e => hb e.1).symm)
      exact exists_congr fun k => and_congr (OrientedTangleDiagram.mem_stateSet _) Iff.rfl
  have hlast : ρ (Fin.last _) = D.kinkCrossing T J' ν' hJ' := D.kinkOrder_last T J ν hJ J' ν' hJ'
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · have h1 := (hmem k.castSucc).symm.trans (h ▸ hcur k.castSucc)
      rw [show ρ k.castSucc = _ from D.kinkOrder_castSucc T J ν hJ J' ν' hJ' k] at h1
      refine Bool.eq_iff_iff.2 (h1.trans ⟨?_, fun hk => .inr ⟨k, hk, rfl⟩⟩)
      rintro (⟨-, e⟩ | ⟨k', hk', e⟩)
      · exact absurd e (Fin.castSucc_lt_last k).ne
      · rwa [← Fin.castSucc_injective _ e]
    · have h1 := (hmem (Fin.last _)).symm.trans (h ▸ hcur (Fin.last _))
      rw [hlast] at h1
      refine Bool.eq_iff_iff.2 (h1.trans ⟨?_, fun hb => .inl ⟨hb, rfl⟩⟩)
      rintro (⟨hb, -⟩ | ⟨k', -, e⟩)
      · exact hb
      · exact absurd e (Fin.castSucc_lt_last k').ne
  · intro h
    refine Finset.ext fun c => (hmem c).trans (Iff.trans ?_ (hcur c).symm)
    induction c using Fin.lastCases with
    | last =>
      rw [hlast, h.2]
      refine ⟨fun hb => .inl ⟨hb, rfl⟩, ?_⟩
      rintro (⟨hb, -⟩ | ⟨k', -, e⟩)
      · exact hb
      · exact absurd e (Fin.castSucc_lt_last k').ne
    | cast k =>
      rw [show ρ k.castSucc = _ from D.kinkOrder_castSucc T J ν hJ J' ν' hJ' k, h.1 k]
      refine ⟨fun hk => .inr ⟨k, hk, rfl⟩, ?_⟩
      rintro (⟨-, e⟩ | ⟨k', hk', e⟩)
      · exact absurd e (Fin.castSucc_lt_last k).ne
      · rwa [← Fin.castSucc_injective _ e]

variable {s t}

/-- States that agree outside the hole and disagree somehow disagree at the curl. -/
theorem kinkCrossing_ne_of_not_kinkAgree (h : ¬D.KinkAgree T J ν hJ J' ν' hJ' s t)
    (hag : ∀ j : Fin d, pieceState (withActive (strand a) T) s j.succ =
      pieceState (withActive (kink b a) T) t j.succ) :
    pieceState (withActive (kink b a) T) t 0 ≠ (![b] : Fin 1 → Bool) := by
  intro hb
  refine h ⟨fun k => ?_, congrFun hb (0 : Fin 1)⟩
  obtain ⟨j, c, rfl⟩ := D.exists_succ_eq (kinkRetraction b a) T J ν hJ k
  unfold keptKinkCrossing
  erw [crossIncl_succ]
  exact (congrFun (hag j) c).symm

omit hJ' J' ν' in
theorem card_stateSet_strand :
    ((D.composite (withActive (strand a) T) J ν hJ).stateSet s).card =
      ∑ j : Fin d, cubeHeight (pieceState (withActive (strand a) T) s j.succ) := by
  unfold cubeHeight OrientedTangleDiagram.stateSet
  simp only [Finset.card_filter]
  refine (Equiv.sum_comp (finSigmaFinEquiv (n := fun i =>
    (withActive (strand a) T i).numCrossings)) _).symm.trans ?_
  rw [Fintype.sum_sigma, Fin.sum_univ_succ]
  exact (congrArg (· + _) (Finset.sum_eq_zero fun e _ => e.elim0)).trans (zero_add _)

variable (h : D.KinkAgree T J ν hJ J' ν' hJ' s t)
include h

/-- The sign in the hole is that of moving the crossing of the curl last. -/
theorem numNegative_mul_eq_inversionsOn :
    ((strand a).numNegative + (kink b a).numNegative) *
        ∑ j : Fin d, cubeHeight (pieceState (withActive (strand a) T) s j.succ) =
      inversionsOn (D.kinkOrder T J ν hJ J' ν' hJ').symm ((D.composite (withActive (kink b a) T) J'
          ν' hJ').stateSet t) := by
  classical
  set ρ := D.kinkOrder T J ν hJ J' ν' hJ'
  set c₀ := D.kinkCrossing T J' ν' hJ'
  set kc := D.keptKinkCrossing T J ν hJ J' ν' hJ'
  have hn : (strand a).numNegative + (kink b a).numNegative = if b then 1 else 0 :=
    (show ∀ b a : Bool, (strand a).numNegative + (kink b a).numNegative = if b then 1 else 0 by
      decide +kernel) b a
  have hc₀ : (c₀ : ℕ) = 0 := by
    show (finSigmaFinEquiv (⟨0, (0 : Fin 1)⟩ :
      Σ i, Fin (withActive (kink b a) T i).numCrossings) : ℕ) = 0
    simp [finSigmaFinEquiv_apply]
  have hkc : ∀ k, ρ.symm (kc k) = k.castSucc := fun k =>
    (Equiv.symm_apply_eq _).2 (D.kinkOrder_castSucc T J ν hJ J' ν' hJ' k).symm
  have hlt : ∀ k, c₀ < kc k ∧ ρ.symm (kc k) < ρ.symm c₀ := fun k => by
    refine ⟨?_, ?_⟩
    · have hk : (kc k : ℕ) = (kink b a).numCrossings + k :=
        D.val_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ' k
      rw [Fin.lt_def, hc₀, hk]
      exact Nat.add_pos_left Nat.one_pos _
    · rw [hkc, show ρ.symm c₀ = Fin.last _ from
        (Equiv.symm_apply_eq _).2 (D.kinkOrder_last T J ν hJ J' ν' hJ').symm]
      exact Fin.castSucc_lt_last k
  have hset : (D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t =
      (if b then {c₀} else ∅) ∪ ((D.composite (withActive (strand a) T) J ν hJ).stateSet s).image
          kc := by
    ext x
    rw [OrientedTangleDiagram.mem_stateSet, Finset.mem_union, Finset.mem_image]
    by_cases hx : x = c₀
    · subst hx
      rw [h.2]
      refine ⟨fun hb => .inl (by simp [hb]), ?_⟩
      rintro (hb | ⟨k, -, e⟩)
      · by_contra hb'
        simp [hb'] at hb
      · exact absurd e (ne_of_gt (hlt k).1)
    · obtain ⟨k, rfl⟩ := (D.mem_range_keptKinkCrossing_iff T J ν hJ J' ν' hJ' x).2 hx
      rw [h.1]
      refine ⟨fun hk => .inr ⟨k, (OrientedTangleDiagram.mem_stateSet _).2 hk, rfl⟩, ?_⟩
      rintro (hb | ⟨k', hk', e⟩)
      · split_ifs at hb with hb'
        · exact absurd (Finset.mem_singleton.1 hb) hx
        · exact absurd hb (Finset.notMem_empty _)
      · rw [← (D.strictMono_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ').injective e]
        exact (OrientedTangleDiagram.mem_stateSet _).1 hk'
  have hO : inversionsOn ρ.symm (((D.composite (withActive (strand a) T) J ν hJ).stateSet s).image
      kc) = 0 := by
    refine (Canon.LinkHomology.inversionsOn_image_of_strictMono
      (D.strictMono_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ') Fin.strictMono_castSucc
      (κ := id) hkc _).trans ?_
    exact Canon.LinkHomology.inversionsOn_of_strictMono strictMono_id _
  rw [hn, hset]
  by_cases hb : b = true
  swap
  · rw [if_neg hb, if_neg hb, Finset.empty_union, zero_mul, hO]
  · rw [if_pos hb, if_pos hb, Canon.LinkHomology.inversionsOn_union_of_crossing
      (fun x hx o ho => ?_)
      (fun x hx o ho => ?_), hO, Finset.card_singleton, one_mul, one_mul, add_zero,
      Finset.card_image_of_injective _
        (D.strictMono_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ').injective,
      ← D.card_stateSet_strand T J ν hJ]
    · simp [inversionsOn]
    all_goals
      obtain rfl := Finset.mem_singleton.1 hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ho
    exacts [(hlt k).1, (hlt k).2]

omit h

variable (hX : (D.composite (withActive (strand a) T) J ν hJ).linkTangle.IsPlanar)
  (hY : (D.composite (withActive (kink b a) T) J' ν' hJ').linkTangle.IsPlanar)

theorem point_orderBack_pre (q : MarkedPoint (D.composite (withActive (kink b a) T) J' ν'
    hJ').linkCode.toUnorientedDiagram) :
    (D.orderBack T J ν hJ J' ν' hJ').point
      (((D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.renumberRelabelling
        (D.kinkOrder T J ν hJ J' ν' hJ').symm).point q) = q := by
  rcases q with ⟨c, v⟩ | k
  · exact congrArg Sum.inl (Prod.ext (Equiv.apply_symm_apply _ c) rfl)
  · rfl

theorem point_pre_orderBack
    (q : MarkedPoint (D.kinkCode T J ν hJ J' ν' hJ').toUnorientedDiagram) :
    ((D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.renumberRelabelling (D.kinkOrder T
        J ν hJ J' ν' hJ').symm).point
      ((D.orderBack T J ν hJ J' ν' hJ').point q) = q := by
  rcases q with ⟨c, v⟩ | k
  · exact congrArg Sum.inl (Prod.ext (Equiv.symm_apply_apply _ c) rfl)
  · rfl

theorem markedCircle_curlPoint_eq_strand_iff {p : MarkedPoint (D.composite (withActive (strand a)
    T) J ν hJ).linkCode.toUnorientedDiagram}
    (B₂ : Finset (Fin (D.kinkCode T J ν hJ J' ν' hJ').numCrossings))
    (hB₂ : B₂.image (D.orderBack T J ν hJ J' ν' hJ').crossing = (D.composite (withActive (kink b a)
        T) J' ν' hJ').stateSet t) :
    markedCircle ((D.kinkData T J ν hJ J' ν' hJ').curlPoint
        ((D.circleRelabelling T J ν hJ J' ν' hJ').point p)) B₂ =
        markedCircle (D.kinkData T J ν hJ J' ν' hJ').strandPoint B₂ ↔
      closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (D.kinkImage
          T J ν hJ J' ν' hJ' p) =
        closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
          (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
              ν' hJ') 3)) := by
  have hC := D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY
  rw [← D.point_strandPoint T J ν hJ J' ν' hJ', ← hB₂, kinkImage]
  exact ((Canon.LinkHomology.closedCircleOf_relabel_iff hC hY _ B₂ _ _).trans
    (closedCircleOf_eq_iff_markedCircle hC _ _)).symm

/-- The curl put in, read on the renumbered code, has the entries of the step. -/
theorem codeEntry_actEntry_r1Inv (s : (D.composite (withActive (strand a) T) J ν hJ).State)
    (t : (D.composite (withActive (kink b a) T) J' ν' hJ').State) :
    Canon.LinkHomology.MovieStep.relabelEntry ℤ (D := (D.composite (withActive (strand a) T) J ν
        hJ).linkCode) hX hX
        (D.circleRelabelling T J ν hJ J' ν' hJ') ((D.composite (withActive (strand a) T) J ν
            hJ).stateSet s)
        ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) ≫
      (D.kinkData T J ν hJ J' ν' hJ').formalEntry ℤ hX
          (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) ((D.composite (withActive (strand a) T) J ν
              hJ).stateSet s)
          (((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν
              hJ J' ν' hJ').symm) ≫
        Canon.LinkHomology.MovieStep.relabelEntry ℤ (D' := (D.composite (withActive (kink b a) T)
            J' ν' hJ').linkCode)
          (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) hY (D.orderBack T J ν hJ J' ν' hJ')
          (((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν
              hJ J' ν' hJ').symm)
          ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) =
      codeEntry hX hY
        (D.actEntry (LocalStep.r1Inv b a).entry T J ν hJ J' ν' hJ' s t) := by
  classical
  set M := D.kinkData T J ν hJ J' ν' hJ'
  set B := (D.composite (withActive (strand a) T) J ν hJ).stateSet s
  set B₂ := ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν
      hJ J' ν' hJ').symm
  have hpar : (M.s : ℕ) % 2 = 0 ↔ b = false := D.kinkSlot_parity T J' ν' hJ'
  have hB₂ : B₂.image (D.orderBack T J ν hJ J' ν' hJ').crossing = (D.composite (withActive (kink b
      a) T) J' ν' hJ').stateSet t := by
    refine (Finset.image_image ..).trans ((Finset.image_congr fun x _ => ?_).trans Finset.image_id)
    exact Equiv.apply_symm_apply _ x
  rw [D.actEntry_eq_headEntry T J ν hJ J' ν' hJ' s t, codeEntry_zsmul]
  by_cases hag : D.KinkAgree T J ν hJ J' ν' hJ' s t
  swap
  · have hne : B₂ ≠ D.curlState T J ν hJ J' ν' hJ' B := fun e =>
      hag ((D.image_stateSet_eq_curlState_iff T J ν hJ J' ν' hJ' s t).1 e)
    have hzero : M.formalEntry ℤ hX (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) B B₂ = 0 := by
      unfold curlState at hne
      by_cases hs : (M.s : ℕ) % 2 = 0
      · rw [if_neg (by simp [hpar.1 hs])] at hne
        exact M.formalEntry_of_even_ne ℤ _ _ hs B hne
      · rw [if_pos (by simpa using fun e => hs (hpar.2 e))] at hne
        exact M.formalEntry_of_odd_ne ℤ _ _ hs B hne
    rw [hzero, Limits.zero_comp, Limits.comp_zero]
    symm
    by_cases hpieces : ∀ j : Fin d, pieceState (withActive (strand a) T) s j.succ =
        pieceState (withActive (kink b a) T) t j.succ
    · have he : (LocalStep.r1Inv b a).entry (pieceState (withActive (strand a) T) s 0)
          (pieceState (withActive (kink b a) T) t 0) = 0 :=
        if_neg (D.kinkCrossing_ne_of_not_kinkAgree T J ν hJ J' ν' hJ' hag hpieces)
      erw [he, ← sub_self (0 : Cob3l.of ((strand a).smoothing
          (pieceState (withActive (strand a) T) s 0)) ⟶
        Cob3l.of ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0))),
        D.headEntry_sub, sub_self, codeEntry_zero, smul_zero]
    · obtain ⟨j, hj⟩ := not_forall.1 hpieces
      rw [← codeEntry_zsmul, ← D.actEntry_eq_headEntry T J ν hJ J' ν' hJ' s t,
        D.actEntry_eq_zero_of_ne _ T J ν hJ J' ν' hJ' s t hj, codeEntry_zero]
  have himg : B₂ = D.curlState T J ν hJ J' ν' hJ' B :=
    (D.image_stateSet_eq_curlState_iff T J ν hJ J' ν' hJ' s t).2 hag
  have hinv : inversionsOn (D.circleRelabelling T J ν hJ J' ν' hJ').crossing B +
      inversionsOn (D.orderBack T J ν hJ J' ν' hJ').crossing B₂ =
      ((strand a).numNegative + (kink b a).numNegative) *
        ∑ j : Fin d, cubeHeight (pieceState (withActive (strand a) T) s j.succ) := by
    rw [D.numNegative_mul_eq_inversionsOn T J ν hJ J' ν' hJ' hag,
      show inversionsOn (D.circleRelabelling T J ν hJ J' ν' hJ').crossing B = 0 from
        Canon.LinkHomology.inversionsOn_of_strictMono strictMono_id _, zero_add]
    exact Canon.LinkHomology.inversionsOn_symm_image
      (D.kinkOrder T J ν hJ J' ν' hJ').symm ((D.composite (withActive (kink b a) T) J' ν'
          hJ').stateSet t)
  have hentry : (LocalStep.r1Inv b a).entry (pieceState (withActive (strand a) T) s 0)
      (pieceState (withActive (kink b a) T) t 0) =
      if b then Cob3l.homMk (Cobordism.disks _ _) else Cob3l.handleSubTube _ _ :=
    if_pos (D.pieceState_zero_of_kinkAgree T J ν hJ J' ν' hJ' hag)
  have hB₁ : B = B.image (D.circleRelabelling T J ν hJ J' ν' hJ').crossing :=
    Finset.image_id.symm
  have key := Canon.LinkHomology.relabelEntry_comp_pointSurface_comp_relabelEntry hX hX
    (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) hY (D.circleRelabelling T J ν hJ J' ν' hJ')
    (D.orderBack T J ν hJ J' ν' hJ') B B₂ hB₁ hB₂.symm
  erw [hentry]
  by_cases hs : (M.s : ℕ) % 2 = 0
  · have hb : b = false := hpar.1 hs
    have himg' : B₂ = B.image M.old := himg.trans (if_neg (by simp [hb]))
    rw [M.formalEntry_of_even ℤ _ _ hs B himg', Preadditive.sub_comp, Preadditive.comp_sub]
    erw [key, key]
    rw [hinv, if_neg (by simp [hb]), Cob3l.handleSubTube, D.headEntry_sub, codeEntry_sub,
      D.headEntry_kinkHandle T J ν hJ J' ν' hJ' hX hY hag,
      D.headEntry_kinkTube T J ν hJ J' ν' hJ' hX hY hag, smul_sub, Finset.image_singleton,
      Finset.image_empty, D.point_loopPoint T J ν hJ J' ν' hJ']
    refine congrArg₂ (· - ·) (congrArg (_ • ·) ?_) (congrArg (_ • ·) ?_) <;>
      refine congrArg (fun R => pointSurface ℤ hX hY _ _ R _) (funext fun p => funext fun q =>
        propext ?_)
    · exact ⟨by rintro ⟨q₀, rfl, rfl⟩; rfl, fun e => ⟨_, rfl, e⟩⟩
    · constructor
      · rintro ⟨q₀, rfl | ⟨rfl, e⟩, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨D.point_loopPoint T J ν hJ J' ν' hJ',
            (D.markedCircle_curlPoint_eq_strand_iff T J ν hJ J' ν' hJ' hY B₂ hB₂).1 e⟩
      · rintro (rfl | ⟨rfl, e⟩)
        · exact ⟨_, .inl rfl, rfl⟩
        · exact ⟨_, .inr ⟨rfl,
            (D.markedCircle_curlPoint_eq_strand_iff T J ν hJ J' ν' hJ' hY B₂ hB₂).2 e⟩,
            (D.point_loopPoint T J ν hJ J' ν' hJ').symm⟩
  · have hb : b = true := by simpa using fun e => hs (hpar.2 e)
    have himg' : B₂ = insert M.crossing (B.image M.old) := himg.trans (if_pos hb)
    rw [M.formalEntry_of_odd ℤ _ _ hs B himg']
    erw [key]
    rw [hinv, if_pos hb, D.headEntry_kinkDisks T J ν hJ J' ν' hJ' hX hY hag,
      Finset.image_empty]
    refine congrArg (_ • ·) (congrArg (fun R => pointSurface ℤ hX hY _ _ R _)
      (funext fun p => funext fun q => propext ?_))
    exact ⟨by rintro ⟨q₀, rfl, rfl⟩; rfl, fun e => ⟨_, rfl, e⟩⟩

/-- The curl taken out, read on the renumbered code, has the entries of the step. -/
theorem codeEntry_actEntry_r1 (t : (D.composite (withActive (kink b a) T) J' ν' hJ').State)
    (s : (D.composite (withActive (strand a) T) J ν hJ).State) :
    Canon.LinkHomology.MovieStep.relabelEntry ℤ (D := (D.composite (withActive (kink b a) T) J' ν'
        hJ').linkCode) hY
        (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY)
        ((D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.renumberRelabelling
            (D.kinkOrder T J ν hJ J' ν' hJ').symm)
        ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        (((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν hJ
            J' ν' hJ').symm) ≫
      (D.kinkData T J ν hJ J' ν' hJ').retractEntry ℤ hX
          (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY)
          (((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν
              hJ J' ν' hJ').symm)
          ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) ≫
        Canon.LinkHomology.MovieStep.relabelEntry ℤ (D := (D.composite (withActive (strand a) T) J
            ν hJ).linkCode) hX hX
          (D.circleRelabellingBack T J ν hJ J' ν' hJ') ((D.composite (withActive (strand a) T) J ν
              hJ).stateSet s)
          ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) =
      codeEntry hY hX
        (D.actEntry (LocalStep.r1 b a).entry T J' ν' hJ' J ν hJ t s) := by
  classical
  set M := D.kinkData T J ν hJ J' ν' hJ'
  set B := (D.composite (withActive (strand a) T) J ν hJ).stateSet s
  set B₂ := ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν
      hJ J' ν' hJ').symm with hB₂def
  set pre := (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.renumberRelabelling
      (D.kinkOrder T J ν hJ J' ν' hJ').symm
  have hpar : (M.s : ℕ) % 2 = 0 ↔ b = false := D.kinkSlot_parity T J' ν' hJ'
  rw [D.actEntry_eq_headEntry T J' ν' hJ' J ν hJ t s, codeEntry_zsmul]
  by_cases hag : D.KinkAgree T J ν hJ J' ν' hJ' s t
  swap
  · have hne : B₂ ≠ D.curlState T J ν hJ J' ν' hJ' B := fun e =>
      hag ((D.image_stateSet_eq_curlState_iff T J ν hJ J' ν' hJ' s t).1 e)
    have hzero : M.retractEntry ℤ hX (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) B₂ B = 0 := by
      unfold curlState at hne
      by_cases hs : (M.s : ℕ) % 2 = 0
      · rw [if_neg (by simp [hpar.1 hs])] at hne
        exact (if_pos hs).trans (if_neg hne)
      · rw [if_pos (by simpa using fun e => hs (hpar.2 e))] at hne
        exact (if_neg hs).trans (if_neg hne)
    rw [hzero, Limits.zero_comp, Limits.comp_zero]
    symm
    by_cases hpieces : ∀ j : Fin d, pieceState (withActive (strand a) T) s j.succ =
        pieceState (withActive (kink b a) T) t j.succ
    · have he : (LocalStep.r1 b a).entry (pieceState (withActive (kink b a) T) t 0)
          (pieceState (withActive (strand a) T) s 0) = 0 :=
        if_neg (D.kinkCrossing_ne_of_not_kinkAgree T J ν hJ J' ν' hJ' hag hpieces)
      erw [he, ← sub_self (0 : Cob3l.of ((kink b a).smoothing
          (pieceState (withActive (kink b a) T) t 0)) ⟶
        Cob3l.of ((strand a).smoothing (pieceState (withActive (strand a) T) s 0))),
        D.headEntry_sub, sub_self, codeEntry_zero, smul_zero]
    · obtain ⟨j, hj⟩ := not_forall.1 hpieces
      rw [← codeEntry_zsmul, ← D.actEntry_eq_headEntry T J' ν' hJ' J ν hJ t s,
        D.actEntry_eq_zero_of_ne _ T J' ν' hJ' J ν hJ t s (Ne.symm hj), codeEntry_zero]
  have himg : B₂ = D.curlState T J ν hJ J' ν' hJ' B :=
    (D.image_stateSet_eq_curlState_iff T J ν hJ J' ν' hJ' s t).2 hag
  have hsum : ∑ j : Fin d, cubeHeight (pieceState (withActive (kink b a) T) t j.succ) =
      ∑ j : Fin d, cubeHeight (pieceState (withActive (strand a) T) s j.succ) :=
    Finset.sum_congr rfl fun j _ => congrArg cubeHeight
      (D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' hag j).symm
  have hinv : inversionsOn pre.crossing ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet
      t) +
      inversionsOn (D.circleRelabellingBack T J ν hJ J' ν' hJ').crossing B =
      ((kink b a).numNegative + (strand a).numNegative) *
        ∑ j : Fin d, cubeHeight (pieceState (withActive (kink b a) T) t j.succ) := by
    rw [hsum, Nat.add_comm (kink b a).numNegative,
      D.numNegative_mul_eq_inversionsOn T J ν hJ J' ν' hJ' hag,
      show inversionsOn (D.circleRelabellingBack T J ν hJ J' ν' hJ').crossing B = 0 from
        Canon.LinkHomology.inversionsOn_of_strictMono strictMono_id _, add_zero]
    rfl
  have hentry : (LocalStep.r1 b a).entry (pieceState (withActive (kink b a) T) t 0)
      (pieceState (withActive (strand a) T) s 0) =
      if b then Cob3l.handleSubTube _ _ else Cob3l.homMk (Cobordism.disks _ _) :=
    if_pos (D.pieceState_zero_of_kinkAgree T J ν hJ J' ν' hJ' hag)
  have hB₁ : B = B.image (D.circleRelabellingBack T J ν hJ J' ν' hJ').crossing :=
    Finset.image_id.symm
  have hcirc : ∀ p, (D.circleRelabelling T J ν hJ J' ν' hJ').point
      ((D.circleRelabellingBack T J ν hJ J' ν' hJ').point p) = p := by
    rintro (x | k)
    · rfl
    · exact congrArg Sum.inr (Equiv.apply_symm_apply _ k)
  have hcirc' : ∀ p, (D.circleRelabellingBack T J ν hJ J' ν' hJ').point
      ((D.circleRelabelling T J ν hJ J' ν' hJ').point p) = p := by
    rintro (x | k)
    · rfl
    · exact congrArg Sum.inr (Equiv.symm_apply_apply _ k)
  have hcap : (fun q p => ∃ q₀, pre.point q = M.curlPoint q₀ ∧
      p = (D.circleRelabellingBack T J ν hJ J' ν' hJ').point q₀) =
      fun q p => q = D.kinkImage T J ν hJ J' ν' hJ' p := by
    funext q p
    refine propext ⟨?_, fun e => ?_⟩
    · rintro ⟨q₀, e, rfl⟩
      rw [kinkImage, hcirc, ← e]
      exact (D.point_orderBack_pre T J ν hJ J' ν' hJ' q).symm
    · subst e
      exact ⟨_, D.point_pre_orderBack T J ν hJ J' ν' hJ' _, (hcirc' p).symm⟩
  have key := Canon.LinkHomology.relabelEntry_comp_pointSurface_comp_relabelEntry hY
    (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) hX hX pre
    (D.circleRelabellingBack T J ν hJ J' ν' hJ') ((D.composite (withActive (kink b a) T) J' ν'
        hJ').stateSet t) B hB₂def hB₁
  have key' := Canon.LinkHomology.relabelEntry_comp_comp_relabelEntry hY
    (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) hX hX pre
    (D.circleRelabellingBack T J ν hJ J' ν' hJ') ((D.composite (withActive (kink b a) T) J' ν'
        hJ').stateSet t) B hB₂def hB₁
  erw [hentry]
  by_cases hs : (M.s : ℕ) % 2 = 0
  · have hb : b = false := hpar.1 hs
    have himg' : B₂ = B.image M.old := himg.trans (if_neg (by simp [hb]))
    rw [show M.retractEntry ℤ hX (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) B₂ B = _ from
        (if_pos hs).trans (if_pos himg')]
    erw [key]
    rw [hinv, if_neg (by simp [hb]),
      D.headEntry_unkinkDisks T J ν hJ J' ν' hJ' hX hY hag, Finset.image_empty]
    exact congrArg (_ • ·) (congrArg (fun R => pointSurface ℤ hY hX _ _ R _) hcap)
  · have hb : b = true := by simpa using fun e => hs (hpar.2 e)
    have himg' : B₂ = insert M.crossing (B.image M.old) := himg.trans (if_pos hb)
    rw [show M.retractEntry ℤ hX (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) B₂ B = _ from
        (if_neg hs).trans (if_pos himg'),
      if_pos hb, Cob3l.handleSubTube, D.headEntry_sub, codeEntry_sub,
      D.headEntry_unkinkHandle T J ν hJ J' ν' hJ' hX hY hag,
      D.headEntry_unkinkTube T J ν hJ J' ν' hJ' hX hY hag]
    erw [key']
    rw [hinv, smul_sub, Preadditive.sub_comp, Preadditive.sub_comp, Preadditive.comp_sub, smul_sub]
    simp only [Category.assoc]
    have hend : ∀ (R : MarkedPoint (D.composite (withActive (kink b a) T) J' ν'
        hJ').linkCode.toUnorientedDiagram →
          MarkedPoint (D.composite (withActive (kink b a) T) J' ν'
              hJ').linkCode.toUnorientedDiagram → Prop)
        (R' : MarkedPoint (D.kinkCode T J ν hJ J' ν' hJ').toUnorientedDiagram →
          MarkedPoint (D.kinkCode T J ν hJ J' ν' hJ').toUnorientedDiagram → Prop)
        (H : Finset (MarkedPoint (D.composite (withActive (kink b a) T) J' ν'
            hJ').linkCode.toUnorientedDiagram)),
        (∀ p q, R' (pre.point p) (pre.point q) ↔ R p q) →
        pointSurface ℤ hY (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) ((D.composite (withActive
            (kink b a) T) J' ν' hJ').stateSet t) B₂
            (fun p q => q = pre.point p) ≫
          pointSurface ℤ (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY)
              (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) B₂ B₂ R' (H.image pre.point) ≫
            pointSurface ℤ (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) hX B₂ B
                (fun q p => q = M.curlPoint p) ≫
              pointSurface ℤ (D := (D.composite (withActive (strand a) T) J ν hJ).linkCode) hX hX B
                  B
                  (fun p q => q = (D.circleRelabellingBack T J ν hJ J' ν' hJ').point p) =
          pointSurface ℤ hY hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
              ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) R H ≫
            labelledSurface (Sum.elim id (D.kinkCircle T J ν hJ J' ν' hJ' hX hY (s := s) (t := t)))
              fun _ => 0 := by
      intro R R' H hR
      have e : pointSurface ℤ (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) hX B₂ B
              (fun q p => q = M.curlPoint p) ≫
            pointSurface ℤ (D := (D.composite (withActive (strand a) T) J ν hJ).linkCode) hX hX B B
              (fun p q => q = (D.circleRelabellingBack T J ν hJ J' ν' hJ').point p) =
          pointSurface ℤ (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) hX B₂ B
            (fun q p => ∃ q₀, q = M.curlPoint q₀ ∧
              p = (D.circleRelabellingBack T J ν hJ J' ν' hJ').point q₀) := by
        have e' := Canon.LinkHomology.pointSurface_comp_relabel ℤ
          (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) hX hX
          (D.circleRelabellingBack T J ν hJ J' ν' hJ') B₂ B (fun q p => q = M.curlPoint p) ∅
        rw [← hB₁, Finset.image_empty] at e'
        exact e'
      refine (congrArg (fun g => _ ≫ _ ≫ g) e).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Canon.LinkHomology.relabel_comp_pointSurface_self hY
          (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) pre ((D.composite (withActive (kink b a) T)
              J' ν' hJ').stateSet t) R R' H
            hR)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
      refine (Canon.LinkHomology.relabel_comp_pointSurface ℤ hY
        (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY) hX pre ((D.composite (withActive (kink b a) T)
            J' ν' hJ').stateSet t) B _ ∅).trans ?_
      exact (congrArg (fun R => pointSurface ℤ hY hX _ _ R _) hcap).trans
        (pointSurface_eq_capCylinders hX hY _
          (D.kinkCircle_closedCircleOf T J ν hJ J' ν' hJ' hX hY hag))
    have hloop : ({M.loopPoint} : Finset _) = ({Sum.inl ((D.composite (withActive (kink b a) T) J'
        ν' hJ').dartSlot
        (D.kinkCrossing T J' ν' hJ') 1)} : Finset _).image pre.point := by
      rw [Finset.image_singleton, ← D.point_loopPoint T J ν hJ J' ν' hJ',
        D.point_pre_orderBack T J ν hJ J' ν' hJ']
    have hinj : Function.Injective pre.point := fun p q e => by
      rw [← D.point_orderBack_pre T J ν hJ J' ν' hJ' p, e, D.point_orderBack_pre]
    refine congrArg₂ (· - ·) (congrArg (_ • ·) ?_) (congrArg (_ • ·) ?_)
    · rw [hloop]
      refine (hend Eq Eq _ fun p q => hinj.eq_iff).trans ?_
      rw [pointSurface_handle_eq_labelledSurface]
      refine (comp_capCylinders _ _ _ fun y => ⟨Sum.inl y, rfl⟩).trans ?_
      exact congrArg (fun f => labelledSurface f _) (funext fun x => by cases x <;> rfl)
    · refine Eq.trans ?_ ((hend (fun p q => p = q ∨ (p = Sum.inl ((D.composite (withActive (kink b
        a) T) J' ν' hJ').dartSlot
        (D.kinkCrossing T J' ν' hJ') 1) ∧ q = Sum.inl ((D.composite (withActive (kink b a) T) J' ν'
            hJ').dartSlot
          (D.kinkCrossing T J' ν' hJ') 3)))
        (fun q q' => q = q' ∨ (q = M.loopPoint ∧ q' = M.strandPoint)) ∅ fun p q => ?_).trans ?_)
      · rw [Finset.image_empty]
      · rw [← D.point_loopPoint T J ν hJ J' ν' hJ', ← D.point_strandPoint T J ν hJ J' ν' hJ']
        refine or_congr hinj.eq_iff (and_congr ?_ ?_) <;>
          exact ⟨fun e => by rw [← e, D.point_orderBack_pre], fun e => by
            rw [e, D.point_pre_orderBack]⟩
      · rw [pointSurface_tube_eq_labelledSurface]
        refine comp_capCylinders _ _ _ fun y => ⟨Sum.inl y, rfl⟩

end BarNatan.OrientedPlanarArcCode

namespace BarNatan.MovieStep

open CategoryTheory
open Canon.BarNatan (toKobUpToSign)
open OrientedTangleDiagram (codeMap chainEntry_codeMap kink strand)
open Canon.LinkHomology (DressedStep layerState)

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')

/-- The formal map of the reading `kinkStep` is that of the step. -/
theorem isKobMap_kinkStep
    (hX : (D.composite (withActive (strand a) T) J ν hJ).linkTangle.IsPlanar)
    (hY : (D.composite (withActive (kink b a) T) J' ν' hJ').linkTangle.IsPlanar)
    (so : LinearOrder (D.composite (withActive (strand a) T) J ν hJ).State)
    (so' : LinearOrder (D.composite (withActive (kink b a) T) J' ν' hJ').State) :
    (D.kinkStep T J ν hJ J' ν' hJ').IsKobMap hX hY ((toKobUpToSign ℤ).map
      (codeMap hX hY so so'
        ((MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ').map so so'))) := by
  classical
  have hS := D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY
  let μ := D.kinkStep T J ν hJ J' ν' hJ'
  obtain ⟨χ, hχ, -⟩ := ((D.kinkData T J ν hJ J' ν' hJ').exists_isFormalMoveMap ℤ hX hS).1
  refine DressedStep.isKobMap_of_entries μ (h₁ := hX) (h₂ := hS) hχ
    (E := fun B₁ B₂ => (D.kinkData T J ν hJ J' ν' hJ').formalEntry ℤ hX hS B₁ B₂)
    (fun r B B' => hχ r B B') fun r B B₁ B₂ B' h₁ h₂ => ?_
  let ρ := D.kinkOrder T J ν hJ J' ν' hJ'
  refine (chainEntry_codeMap hX hY _ _
    (E := fun S S' => Canon.LinkHomology.MovieStep.relabelEntry ℤ hX hX μ.pre S S ≫
      (D.kinkData T J ν hJ J' ν' hJ').formalEntry ℤ hX hS S (S'.image ρ.symm) ≫
        Canon.LinkHomology.MovieStep.relabelEntry ℤ hS hY μ.post (S'.image ρ.symm) S')
    (fun s t => D.codeEntry_actEntry_r1Inv T J ν hJ J' ν' hJ' hX hY s t) r B B').trans ?_
  obtain rfl : B₁ = layerState B := h₁.trans Finset.image_id
  obtain rfl : B₂ = (layerState B').image ρ.symm := by
    rw [h₂, Finset.image_image]
    exact (Finset.image_id.symm.trans
      (Finset.image_congr fun x _ => (ρ.symm_apply_apply x).symm))
  rfl

/-- **Putting a curl in is read as the first move between renumbered codes.** -/
theorem hasReading_act_r1Inv :
    (MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ').HasReading := fun hX hY so so' =>
  ⟨_, D.underlies_kinkStep T J ν hJ J' ν' hJ', D.compat_kinkStep T J ν hJ J' ν' hJ',
    isKobMap_kinkStep D T J ν hJ J' ν' hJ' hX hY so so'⟩

/-- The formal map of the reading `unkinkStep` is that of the step. -/
theorem isKobMap_unkinkStep
    (hY : (D.composite (withActive (kink b a) T) J' ν' hJ').linkTangle.IsPlanar)
    (hX : (D.composite (withActive (strand a) T) J ν hJ).linkTangle.IsPlanar)
    (so' : LinearOrder (D.composite (withActive (kink b a) T) J' ν' hJ').State)
    (so : LinearOrder (D.composite (withActive (strand a) T) J ν hJ).State) :
    (D.unkinkStep T J ν hJ J' ν' hJ').IsKobMap hY hX ((toKobUpToSign ℤ).map
      (codeMap hY hX so' so
        ((MovieStep.act D (.r1 b a) T J' ν' hJ' J ν hJ).map so' so))) := by
  classical
  have hS := D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY
  let μ := D.unkinkStep T J ν hJ J' ν' hJ'
  obtain ⟨χ, hχ, -⟩ := ((D.kinkData T J ν hJ J' ν' hJ').exists_isFormalMoveMap ℤ hX hS).2
  refine DressedStep.isKobMap_of_entries μ (h₁ := hS) (h₂ := hX) hχ
    (E := fun B₁ B₂ => (D.kinkData T J ν hJ J' ν' hJ').retractEntry ℤ hX hS B₁ B₂)
    (fun r B' B => hχ r B' B) fun r B B₁ B₂ B' h₁ h₂ => ?_
  refine (chainEntry_codeMap hY hX _ _
    (E := fun S S' => Canon.LinkHomology.MovieStep.relabelEntry ℤ hY hS μ.pre S
        (S.image μ.pre.crossing) ≫
      (D.kinkData T J ν hJ J' ν' hJ').retractEntry ℤ hX hS (S.image μ.pre.crossing) S' ≫
        Canon.LinkHomology.MovieStep.relabelEntry ℤ hX hX μ.post S' S')
    (fun t s => D.codeEntry_actEntry_r1 T J ν hJ J' ν' hJ' hX hY t s) r B B').trans ?_
  obtain rfl : B₂ = layerState B' := (h₂.trans Finset.image_id).symm
  subst h₁
  rfl

/-- **Taking a curl out is read as the first move between renumbered codes.** -/
theorem hasReading_act_r1 :
    (MovieStep.act D (.r1 b a) T J' ν' hJ' J ν hJ).HasReading := fun hY hX so' so =>
  ⟨_, D.underlies_unkinkStep T J ν hJ J' ν' hJ', D.compat_unkinkStep T J ν hJ J' ν' hJ',
    isKobMap_unkinkStep D T J ν hJ J' ν' hJ' hY hX so' so⟩

end BarNatan.MovieStep
