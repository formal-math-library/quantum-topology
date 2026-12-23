import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Collar
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassPairing
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedFrames
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowStrata

/-!
# Collar families have shadows

The family of classes under a collar family with compressed deepest stratum is a class
configuration when the frames of the deepest stratum are linked: near the wall its points over a
frame are exactly the rays over the wall, because a collar family records there the class of the
deepest stratum below and the link is not empty.

## Main results

* `CobordismSingularities.Collar.collar_shadowFamily`: the collar of the family of classes.
* `CobordismSingularities.Collar.exists_isShadow`: a collar family has a shadow.
-/

open Set Filter Function Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (IsStandIn backFrame collarCoords coordPart
  coordPart_placeCoord dropPoint fold isStandIn_placeCoord liftVector moveWall placeCoord placePoint
  standInPoints wallBack oddCollarCoords moveFrame_backFrame configValue_pointShape_ext
  collarBack_eq_zero_of_compressed collarMove_collarBack_of_support mem_verticalTangent_wallBack)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep StratumValue IsLinkData
  IsCollarFamily IsConfig IsCollarRep collarType doublePart forgetCollar mkValue
  foldedCoord_eq_coordPart foldedPoint withRadial wallPoint collarPoint_apply
  notMem_range_linkCoord_of_collar zero_notMem_stratumCoords)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ}

/-- The radial vector put in is read back as that of a cone. -/
theorem backFrame_withRadial {v : Fin n → Ambient n}
    (hv : ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) → v d = 0) :
    backFrame k (withRadial (k + 1) (k + 1) v) = coneFrame k (backFrame k v) := by
  funext d
  unfold backFrame withRadial coneFrame
  rcases lt_trichotomy (d : ℕ) (n - (k + 1)) with hd | hd | hd
  · simp only [if_neg hd.ne, if_pos hd]
  · simp only [if_pos hd, if_neg hd.not_lt]
    refine Prod.ext (funext fun p ↦ ?_) rfl
    rw [show radialCoord (k + 1) (k + 1 - 1) = wallCoord k 0 from Nat.sub_self _]
    show push (bulkCoord k) ((Pi.single (wallCoord k 0) (1 : ℝ)) ∘ wallCoord k) p =
      (Pi.single 0 1 : ℕ → ℝ) p
    by_cases hp : p ∈ range (bulkCoord k)
    · obtain ⟨q, rfl⟩ := hp
      rw [push_apply (bulkCoord_injective k), Function.comp_apply, Pi.single_apply, Pi.single_apply]
      exact if_congr ((wallCoord_injective k).eq_iff.trans
        ((bulkCoord_injective k).eq_iff' (bulkCoord_zero k)).symm) rfl rfl
    · rw [push_apply_of_notMem hp, Pi.single_eq_of_ne (M := fun _ ↦ ℝ)
        fun h : p = 0 ↦ hp ⟨0, (bulkCoord_zero k).trans h.symm⟩]
  · rw [if_neg hd.ne', if_neg hd.not_gt, if_neg hd.ne', hv d hd.le]
    exact Prod.ext (push_zero (bulkCoord_injective k)) rfl

/-- A sequence with the top radial read back. -/
theorem collarBack_single_add (b : ℝ) (x : ℕ → ℝ) :
    collarBack k (Pi.single 0 b + x) = Pi.single 0 b + collarBack k x := by
  refine (push_add (bulkCoord_injective k) ((Pi.single 0 b : ℕ → ℝ) ∘ wallCoord k)
    (x ∘ wallCoord k)).trans (congrArg (· + _) (funext fun p ↦ ?_))
  by_cases hp : p ∈ range (bulkCoord k)
  · obtain ⟨q, rfl⟩ := hp
    rw [push_apply (bulkCoord_injective k), Function.comp_apply, Pi.single_apply, Pi.single_apply]
    exact if_congr (((wallCoord_injective k).eq_iff' rfl).trans
      ((bulkCoord_injective k).eq_iff' (bulkCoord_zero k)).symm) rfl rfl
  · rw [push_apply_of_notMem hp, Pi.single_eq_of_ne (M := fun _ ↦ ℝ)
        fun h : p = 0 ↦ hp ⟨0, (bulkCoord_zero k).trans h.symm⟩]

variable {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a} {β : Fin m}
  (hk : k < n) (hX : IsLinkData X) (hσ : IsConfig (forgetCollar τ)) (hτ : IsCollarFamily τ)
  (hodd : IsTopCompressed (forgetCollar τ))
  (hne : ∀ (p : τ.family.total) (r : StratumRep X (Fin.last k).succ),
    value (forgetCollar τ) p = mkValue (Fin.last k).succ r → IsLinked X r.frame)

include hk hX hσ hτ hodd hne

/-- **The collar.** Near the wall the family of classes is exactly the rays over its wall. -/
theorem collar_shadowFamily {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ τ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ z : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ),
      timeParam z.1 ∈ O → Excision.codim z.2.1 ≤ k →
        z.1.1.1 (radialCoord (k + 1) (Fin.last k)) < c →
        (z ∈ liftStrata (shadowFamily hk hX hσ hτ hodd) β ↔ (z.1, z.2.1) ∈
          Excision.coneSet (Fin.last k)
            (classSlice (shadowFamily hk hX hσ hτ hodd) β z.2.2)) := by
  obtain ⟨O₁, hO₁, hq₁, c₁, hc₁, hcol⟩ := (hσ β).collar (Fin.last k) q₀ hq₀
  obtain ⟨O₂, hO₂, hq₂, c₂, hc₂, hwall⟩ := hτ.wall q₀ hq₀
  refine ⟨O₁ ∩ O₂, hO₁.inter hO₂, ⟨hq₁, hq₂⟩, min c₁ c₂, lt_min hc₁ hc₂,
    fun z hzO hzk hzc ↦ ?_⟩
  have hrad : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 := Nat.sub_self _
  rw [hrad] at hzc
  have hcz : Excision.codim z.2.1 = k := by
    rcases codim_pointShape z.2.1 with h | h <;> omega
  rw [mem_coneSet_pointShape_iff hk]
  constructor
  · intro hz
    obtain ⟨q, r, hq, hget, rfl⟩ :=
      (mem_liftStrata_shadowFamily_lower hk hX hσ hτ hodd).1 ⟨hz, hcz⟩
    have hcq := codim_le_of_get hτ hget
    have hf0 : Structured.Excision.foldedCoord q.1.1.1 (value (forgetCollar τ) q) 0 =
        |coordPart n q.1.1.1 0| := if_pos (show 0 < k + 1 - Structured.Excision.codim
          (value (forgetCollar τ) q) by omega)
    have hread : (readCollar k (Excision.collarPoint k q.1)).1.1 0 =
        |coordPart n q.1.1.1 0| := by
      rw [← hf0]
      exact (push_apply (bulkCoord_injective k) _ 0).trans
        (collarPoint_apply hcq (mem_insert 0 _))
    replace hzc : |coordPart n q.1.1.1 0| < min c₁ c₂ := lt_of_eq_of_lt hread.symm hzc
    obtain ⟨w, ⟨zS, hS, rS, hrS, b, hb, rfl⟩, j, e, rE, hE, pt, r', hover, h₁, h₂⟩ :=
      (hcol (foldedPoint q.1 (value (forgetCollar τ) q)) hzO.1 hcq (by
        rw [hrad]
        exact hf0.trans_lt (hzc.trans_le (min_le_left _ _)))).1 ⟨q.1, hq, rfl⟩
    obtain ⟨qS, hqS, rfl⟩ := hS
    set qS' : τ.family.total := ⟨qS, τ.family.mem_total_of_mem_part hqS⟩
    have hvS : value (forgetCollar τ) qS' = mkValue (Fin.last k).succ rS := hrS
    have hcS : Structured.Excision.codim (value (forgetCollar τ) qS') = k + 1 := by rw [hvS]; rfl
    simp only [Prod.ext_iff, foldedPoint] at h₁
    obtain ⟨⟨hx, ht⟩, hs⟩ := h₁
    change Structured.Excision.foldedCoord q.1.1.1 (value (forgetCollar τ) q) = pt +
      (Pi.single (radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ)) b +
        Structured.Excision.foldedCoord qS.1.1 (value (forgetCollar τ) qS')) at hx
    rw [hrad, foldedCoord_eq_coordPart hcS] at hx
    have hsupp : ∀ p ∉ collarCoords k, coordPart n qS.1.1 p = 0 := fun p hp ↦
      (hσ β).support qS' hqS p (by rw [hcS]; exact fun h ↦ hp (mem_insert_of_mem _ h))
    have hS0 : coordPart n qS.1.1 0 = 0 :=
      (hσ β).support qS' hqS 0 (by rw [hcS]; exact zero_notMem_stratumCoords k)
    have hcp : (Excision.collarPoint k q.1).1.1 = Pi.single 0 b + coordPart n qS.1.1 := by
      funext p
      by_cases hp : p ∈ collarCoords k
      · rw [collarPoint_apply hcq hp, hx]
        simp only [Pi.add_apply]
        rw [show pt p = 0 from (((hσ β).walls qS' hqS _ rS hvS).1.support _ _ hover.offset p
          (notMem_range_linkCoord_of_collar hp)).1, zero_add]
      · rw [Pi.add_apply, hsupp p hp, add_zero, Pi.single_eq_of_ne (M := fun _ ↦ ℝ)
          (fun h : p = 0 ↦ hp (h.symm ▸ mem_insert 0 _))]
        exact indicator_of_notMem hp _
    have hqS0 : Excision.collarPoint k qS = wallPoint k q.1 := by
      refine Prod.ext (Prod.ext (funext fun p ↦ ?_) ht.symm) hs.symm
      show (collarCoords k).indicator (fold 1 (coordPart n qS.1.1)) p =
        Function.update (Excision.collarPoint k q.1).1.1 0 0 p
      rw [hcp]
      rcases eq_or_ne p 0 with rfl | hp0
      · rw [Function.update_self,
          indicator_of_mem (show (0 : ℕ) ∈ collarCoords k from mem_insert 0 _)]
        simp [fold, hS0]
      · rw [Function.update_of_ne hp0, Pi.add_apply, Pi.single_eq_of_ne hp0, zero_add]
        by_cases hp : p ∈ collarCoords k
        · rw [indicator_of_mem hp, fold, if_neg (by omega)]
        · rw [indicator_of_notMem hp, hsupp p hp]
    have hδ := hwall q qS' hzO.2 hcq (hzc.trans_le (min_le_right _ _)) hqS0 rS hvS
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact (Option.some.inj (hget.symm.trans hδ)))
    obtain rfl : (g • rS).addRadial (k + 1) = r :=
      (Structured.Excision.Rep.addRadial_smul (k + 1) g rS).trans hg
    have hvS' : value (forgetCollar τ) qS' = mkValue (Fin.last k).succ (g • rS) :=
      hvS.trans (Structured.Excision.mkValue_eq_iff.2 ⟨g⁻¹, inv_smul_smul g rS⟩)
    have hW := ((mem_liftStrata_shadowFamily_top hk hX hσ hτ hodd (β := β)).2
      ⟨qS', g • rS, hqS, hvS', rfl⟩).1
    refine ⟨rfl, (readCollar k (dropPoint qS),
      (shadowLabel n (Fin.last k).succ k.le_succ, backFrame k (g • rS).vec)), hW, rfl, b, hb,
      ?_, ?_⟩
    · refine Prod.ext (Prod.ext ?_ ht) hs
      show collarBack k (Excision.collarPoint k q.1).1.1 =
        Pi.single 0 b + collarBack k (coordPart n qS.1.1)
      rw [hcp, collarBack_single_add]
    · show backFrame k (withRadial (k + 1) (k + 1) (g • rS).vec) = _
      refine backFrame_withRadial fun d hd ↦ ?_
      obtain ⟨-, hv, -⟩ := (hσ β).frame qS' hqS
        (fun p hp ↦ absurd hp (by rw [hcS]; omega)) _ (g • rS) hvS'
      exact (hv d).2 hd
  · rintro ⟨-, ⟨pW, vW⟩, hW, hcW, b, hb, h₁, h₂⟩
    obtain ⟨qS, r, hqS, hvS, he⟩ :=
      (mem_liftStrata_shadowFamily_top hk hX hσ hτ hodd).1 ⟨hW, hcW⟩
    obtain ⟨⟨hpW, hvW⟩, hu⟩ : (pW = readCollar k (dropPoint qS.1) ∧
        vW = (shadowLabel n (Fin.last k).succ k.le_succ, backFrame k r.vec)) ∧
          z.2.2 = r.frame := by
      simp only [Prod.ext_iff] at he
      exact ⟨⟨Prod.ext (Prod.ext he.1.1.1 he.1.1.2) he.1.2, Prod.ext he.2.1.1 he.2.1.2⟩, he.2.2⟩
    have hcS : Structured.Excision.codim (value (forgetCollar τ) qS) = k + 1 := by rw [hvS]; rfl
    obtain ⟨-, hv, -⟩ := (hσ β).frame qS hqS (fun p hp ↦ absurd hp (by rw [hcS]; omega)) _ r hvS
    obtain ⟨-, hwalls⟩ := hσ.isCollarRep hk hvS
    obtain ⟨j, ⟨e, rE⟩, hE⟩ := hne qS r hvS
    obtain ⟨pt, r', hover⟩ := hwalls.exists_offset_isOver (j := j) hE
    have hpt : ∀ p ∈ collarCoords k, pt p = 0 := fun p hp ↦
      (hwalls.support _ _ hover.offset p (notMem_range_linkCoord_of_collar hp)).1
    have hsupp : ∀ p ∉ collarCoords k, coordPart n qS.1.1.1 p = 0 := fun p hp ↦
      (hσ β).support qS hqS p (by rw [hcS]; exact fun h ↦ hp (mem_insert_of_mem _ h))
    have hS0 : coordPart n qS.1.1.1 0 = 0 :=
      (hσ β).support qS hqS 0 (by rw [hcS]; exact zero_notMem_stratumCoords k)
    have hz0 : z.1.1.1 0 = b := by
      rw [h₁, hpW]
      show (Pi.single 0 b + collarBack k (coordPart n qS.1.1.1) : ℕ → ℝ) 0 = b
      rw [Pi.add_apply, Pi.single_eq_same, show collarBack k (coordPart n qS.1.1.1) 0 = 0 from
        (push_apply (bulkCoord_injective k) _ 0).trans hS0, add_zero]
    rw [hz0] at hzc
    let zc : Point n a.len × Structured.Excision.ConfigValue X :=
      ((((pt + (Pi.single 0 b + coordPart n qS.1.1.1)), qS.1.1.2), qS.1.2),
        mkValue (j.castLE (Nat.succ_le_succ k.le_succ)) r')
    have hzcone : zc ∈ Structured.Excision.coneSet (Fin.last k)
        (Structured.Excision.strata (forgetCollar τ) β) := by
      refine ⟨_, ⟨_, ⟨qS.1, hqS, rfl⟩, r, hvS, b, hb, rfl⟩, j, e, rE, hE, pt, r', hover, ?_, rfl⟩
      show zc.1 = ((pt + (Pi.single (radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ)) b +
        Structured.Excision.foldedCoord qS.1.1.1 (value (forgetCollar τ) qS)), qS.1.1.2), qS.1.2)
      rw [hrad, foldedCoord_eq_coordPart hcS]
    have htime : timeParam z.1 = timeParam qS.1 := by
      rw [h₁, hpW]
      rfl
    have hzcO : timeParam zc.1 ∈ O₁ ∩ O₂ := by
      show timeParam qS.1 ∈ _
      exact htime ▸ hzO
    have hzc0 : zc.1.1.1 0 = b := by
      show (pt + (Pi.single 0 b + coordPart n qS.1.1.1) : ℕ → ℝ) 0 = b
      simp only [Pi.add_apply]
      rw [hpt 0 (mem_insert 0 _), Pi.single_eq_same, hS0]
      ring
    obtain ⟨p, hp, hpe⟩ := (hcol zc hzcO.1 (Structured.Excision.codim_le_of_mem_productSet hzcone)
      (by rw [hrad, hzc0]; exact hzc.trans_le (min_le_left _ _))).2 hzcone
    set p' : τ.family.total := ⟨p, τ.family.mem_total_of_mem_part hp⟩
    have hpx := (congrArg (fun w : Point n a.len × Structured.Excision.ConfigValue X ↦ w.1.1.1)
      hpe :)
    have hpt' := (congrArg (fun w : Point n a.len × Structured.Excision.ConfigValue X ↦ w.1.1.2)
      hpe :)
    have hps := (congrArg (fun w : Point n a.len × Structured.Excision.ConfigValue X ↦ w.1.2) hpe :)
    have hpv := (congrArg Prod.snd hpe :)
    change pt + (Pi.single 0 b + coordPart n qS.1.1.1) =
      Structured.Excision.foldedCoord p.1.1 (value (forgetCollar τ) p') at hpx
    have hcp : Structured.Excision.codim (value (forgetCollar τ) p') ≤ k :=
      (congrArg Structured.Excision.codim hpv).symm.trans_le (Nat.lt_succ_iff.1 j.isLt)
    have hcolp : (Excision.collarPoint k p).1.1 = Pi.single 0 b + coordPart n qS.1.1.1 := by
      funext r'
      by_cases hr : r' ∈ collarCoords k
      · rw [collarPoint_apply (v := value (forgetCollar τ) p') hcp hr, ← hpx, Pi.add_apply,
          hpt r' hr, zero_add]
      · rw [Pi.add_apply, hsupp r' hr, add_zero, Pi.single_eq_of_ne (M := fun _ ↦ ℝ)
          (fun h : r' = 0 ↦ hr (h.symm ▸ mem_insert 0 _))]
        exact indicator_of_notMem hr _
    have hp0 : |coordPart n p.1.1 0| = b := by
      rw [show |coordPart n p.1.1 0| = (Excision.collarPoint k p).1.1 0 from
        ((indicator_of_mem (show (0 : ℕ) ∈ collarCoords k from mem_insert 0 _)
          (fold 1 (coordPart n p.1.1))).trans (if_pos one_pos)).symm, hcolp, Pi.add_apply,
        Pi.single_eq_same, hS0, add_zero]
    have hqS0 : Excision.collarPoint k qS.1 = wallPoint k p := by
      refine Prod.ext (Prod.ext (funext fun r' ↦ ?_) hpt') hps
      show (collarCoords k).indicator (fold 1 (coordPart n qS.1.1.1)) r' =
        Function.update (Excision.collarPoint k p).1.1 0 0 r'
      rw [hcolp]
      rcases eq_or_ne r' 0 with rfl | hr0
      · rw [Function.update_self,
          indicator_of_mem (show (0 : ℕ) ∈ collarCoords k from mem_insert 0 _)]
        simp [fold, hS0]
      · rw [Function.update_of_ne hr0, Pi.add_apply, Pi.single_eq_of_ne hr0, zero_add]
        by_cases hr : r' ∈ collarCoords k
        · rw [indicator_of_mem hr, fold, if_neg (by omega)]
        · rw [indicator_of_notMem hr, hsupp r' hr]
    have hδ := hwall p' qS (by
        show timeParam p ∈ O₂
        rw [show timeParam p = timeParam qS.1 from Prod.ext hpt'.symm hps.symm]
        exact hzcO.2)
      hcp (hp0.trans_lt (hzc.trans_le (min_le_right _ _))) hqS0 r hvS
    have hlift := ((mem_liftStrata_shadowFamily_lower hk hX hσ hτ hodd (β := β)).2
      ⟨p', r.addRadial (k + 1), hp, hδ, rfl⟩).1
    convert hlift using 1
    refine Prod.ext ?_ (Prod.ext (configValue_pointShape_ext hcz ?_) hu)
    · rw [h₁, hpW]
      refine Prod.ext (Prod.ext ?_ hpt') hps
      show Pi.single 0 b + collarBack k (coordPart n qS.1.1.1) =
        collarBack k (Excision.collarPoint k p).1.1
      rw [hcolp, collarBack_single_add]
    · rw [h₂, hvW]
      exact (backFrame_withRadial fun d hd ↦ (hv d).2 hd).symm

omit hne

/-- The vectors of the family of classes. -/
theorem frame_shadowFamily {p : (shadowFamily hk hX hσ hτ hodd).family.total}
    (hp : p.1 ∈ (shadowFamily hk hX hσ hτ hodd).family.part β)
    {v : Excision.ConfigValue (pointShape n k)} {u : X.Frame (Fin.last k).succ}
    (hv : value (shadowFamily hk hX hσ hτ hodd) p = classMk v u)
    (hpos : ∀ q < k + 1 - Excision.codim v, 0 ≤ coordPart n p.1.1.1 q) :
    LinearIndependent ℝ (fun d : Fin (n - Excision.codim v) ↦ v.2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n,
        liftVector (v.2 d) ∈ verticalTangent (shadowFamily hk hX hσ hτ hodd).family.total p.1 ∧
          (n - Excision.codim v ≤ d → v.2 d = 0) := by
  have hp' : p.1 ∈ shadowPart τ β := hp
  -- one representative is enough
  suffices H : ∃ v₀ u₀, value (shadowFamily hk hX hσ hτ hodd) p = classMk v₀ u₀ ∧
      LinearIndependent ℝ
        (fun d : Fin (n - Excision.codim v₀) ↦ v₀.2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n,
        liftVector (v₀.2 d) ∈ verticalTangent (shadowFamily hk hX hσ hτ hodd).family.total p.1 ∧
          (n - Excision.codim v₀ ≤ d → v₀.2 d = 0) by
    obtain ⟨v₀, u₀, h₀, hli, hd⟩ := H
    obtain ⟨g, rfl, -⟩ := classMk_eq_classMk_iff.1 (h₀.symm.trans hv)
    refine ⟨linearIndependent_pointRotate g v₀ hli,
      fun d ↦ ⟨liftVector_pointRotate_mem g v₀ (fun q ↦ (hd q).1) d, fun hdn ↦ ?_⟩⟩
    rw [codim_pointRotate] at hdn
    rw [pointRotate_snd_apply, dif_neg]
    · exact (hd d).2 hdn
    · have := Excision.codim_le v₀
      omega
  rw [← (shadowFamily hk hX hσ hτ hodd).family.verticalTangent_part hp]
  rcases mem_shadowPart_iff.1 hp' with ⟨hs, hd⟩ | ⟨hs, hu⟩
  · obtain ⟨i, x, hx, hxu⟩ := mem_iUnion.1 hd
    obtain ⟨r, hr, -, hget⟩ := exists_collarRep hτ
      ⟨placePoint i x, τ.family.mem_total_of_mem_part hx⟩
      (((hσ β).codim_place hx).trans_le (Nat.lt_succ_iff.1 i.isLt))
    have hval := shadowFamily_value_eq hk hX hσ hτ hodd (p := p) (Or.inl ⟨hs, ⟨_,
      τ.family.mem_total_of_mem_part hx⟩, Quotient.mk _ r, hx, hget,
      (collarPoint_placePoint k i x).trans (congrArg (shadowPoint k) hxu), rfl⟩)
    refine ⟨_, _, hval, ?_, fun d ↦ ⟨?_, fun hdn ↦ ?_⟩⟩
    · show LinearIndependent ℝ fun d : Fin (n - k) ↦
        readVector n k (r.vec (d.castLE (Nat.sub_le n k)))
      refine LinearIndependent.of_comp (moveVector n k) ?_
      convert hr.1 using 1
      exact funext fun d ↦ Prod.ext (collarMove_collarBack_of_support (hr.2.1 _).1) rfl
    · refine liftVector_mem_verticalTangent_shadowPart hk hX hσ hτ hodd (i := 0) ⟨hs, hd⟩ ?_
      rcases lt_or_ge (d : ℕ) (n - k) with hdk | hdk
      · have h0 : 0 ≤ x.1.1 0 := by
          rw [hval.symm.trans hv |> codim_eq_of_classMk_eq |>.symm] at hpos
          have h := hpos 0 (show 0 < k + 1 - k by omega)
          rw [show coordPart n p.1.1.1 = (dropPoint p.1).1.1 from rfl, ← hxu] at h
          exact h.trans_eq (push_apply (bulkCoord_injective k) (x.1.1 ∘ wallCoord k) 0)
        have hmap := map_readVector_verticalTangent hk hX hσ hτ hx h0 hget fun d ↦ (hr.2.1 d).2
        refine map_verticalTangent_projPoint_le (bulkCoord_injective k)
          (D := doublePart (forgetCollar τ) β i) (G := shadowDouble τ β)
          (fun y hy ↦ mem_iUnion.2 ⟨i, y, hy, rfl⟩) x |>.trans_eq
            (congrArg (verticalTangent (shadowDouble τ β)) hxu) ?_
        rw [hmap]
        exact Submodule.subset_span ⟨⟨d, hdk⟩, rfl⟩
      · show readVector n k (r.vec d) ∈ _
        rw [(hr.2.1 d).2 hdk, map_zero]
        exact Submodule.zero_mem _
    · show readVector n k (r.vec d) = 0
      rw [(hr.2.1 d).2 hdn, map_zero]
  · obtain ⟨j, r, hr⟩ := Structured.Excision.exists_mkValue (Structured.Excision.doubleValue
      (forgetCollar τ) (k + 1) ⟨_, τ.family.mem_total_of_mem_part hu.2⟩)
    obtain rfl : j = (Fin.last k).succ :=
      Fin.ext ((congrArg Structured.Excision.codim hr).trans ((hσ β).codim_place hu.2))
    have hval := shadowFamily_value_eq hk hX hσ hτ hodd (p := p)
      (Or.inr ⟨hs, hu.2, Quotient.mk _ r, hr.symm, rfl⟩)
    obtain ⟨hli, hspan⟩ := (hσ β).span_vec (j := (Fin.last k).succ) hk hu.2
      (fun q hq ↦ absurd hq (by simp)) hr.symm
    have hsupp : ∀ d, ∀ q, (q ∉ stratumCoords (k + 1) (k + 1) ∨ q ∈ oddCollarCoords k) →
        (r.vec d).1 q = 0 := fun d q hq ↦ vec_top_eq_zero hσ hodd hk
      (q := ⟨_, τ.family.mem_total_of_mem_part hu.2⟩) hu.2 hr.symm d hq
    have hmove : ∀ d, moveVector n k (backFrame k r.vec d) = r.vec d := fun d ↦
      Prod.ext (collarMove_collarBack_of_support fun q hq ↦
        hsupp d q (Or.inl fun h ↦ hq (mem_insert_of_mem _ h))) rfl
    have hzero : ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) → r.vec d = 0 := fun d hd ↦
      ((((hσ β).frame ⟨_, τ.family.mem_total_of_mem_part hu.2⟩ hu.2 (fun q hq ↦ absurd hq
        (not_lt.2 ((Nat.sub_eq_zero_of_le ((hσ β).codim_place hu.2).ge).trans_le (Nat.zero_le q))))
        _ r hr.symm).2.1) d).2 hd
    refine ⟨_, _, hval, ?_, fun d ↦ ⟨?_, fun hdn ↦ ?_⟩⟩
    · show LinearIndependent ℝ fun d : Fin (n - (k + 1)) ↦
        backFrame k r.vec (d.castLE (Nat.sub_le n (k + 1)))
      refine LinearIndependent.of_comp (moveVector n k) ?_
      rw [show (moveVector n k) ∘ (fun d : Fin (n - (k + 1)) ↦
          backFrame k r.vec (d.castLE (Nat.sub_le n (k + 1)))) =
          fun d ↦ r.vec (d.castLE (Nat.sub_le n (k + 1))) from funext fun d ↦ hmove _]
      exact hli
    · refine liftVector_mem_verticalTangent_shadowPart hk hX hσ hτ hodd (i := 1) ⟨hs, hu⟩ ?_
      refine mem_verticalTangent_wallBack (fun y hy q hq ↦ doublePart_top_eq_zero hσ hodd hy hq)
        hu (fun q hq ↦ collarBack_eq_zero_of_compressed (fun p hp ↦ hsupp d p hp) hq) ?_
      show moveVector n k (backFrame k r.vec d) ∈ _
      rw [hmove]
      rcases lt_or_ge (d : ℕ) (n - (k + 1)) with hd | hd
      · exact hspan ▸ Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
      · rw [hzero d hd]
        exact Submodule.zero_mem _
    · show readVector n k (r.vec d) = 0
      rw [hzero d hdn, map_zero]

include hne

/-- **The family of classes is a class configuration.** -/
theorem isClassConfig_shadowFamily : IsClassConfig (shadowFamily hk hX hσ hτ hodd) := by
  intro β
  have hcod : ∀ (c : Fin (k + 1 + 1)) (hc : k ≤ (c : ℕ)) (y : StratumValue X (Fin.last k).succ),
      classCodim (shadowClass c hc y) = (c : ℕ) := fun c hc y ↦ by
    obtain ⟨r, rfl⟩ := Quotient.exists_rep y
    rfl
  have hcases : ∀ p : (shadowFamily hk hX hσ hτ hodd).family.total, p.1 ∈ shadowPart τ β →
      (IsStandIn n k p.1.1.1 ∧ classCodim (value (shadowFamily hk hX hσ hτ hodd) p) = k) ∨
      (IsStandIn n (k + 1) p.1.1.1 ∧
        classCodim (value (shadowFamily hk hX hσ hτ hodd) p) = k + 1) := fun p hp ↦ by
    obtain ⟨v, hv⟩ := exists_isShadowValue hσ hτ hp
    rw [shadowFamily_value_eq hk hX hσ hτ hodd hv]
    rcases hv with ⟨hs, q, c, -, -, -, rfl⟩ | ⟨hs, hd, c, -, rfl⟩
    exacts [Or.inl ⟨hs, hcod _ _ c⟩, Or.inr ⟨hs, hcod _ _ c⟩]
  refine ⟨fun p hp ↦ ?_, fun p hp v u he y hy hfold ↦ ?_, fun p hp q hq ↦ ?_,
    fun p hp v u he hpos ↦ frame_shadowFamily hk hX hσ hτ hodd hp he hpos, fun i q₀ hq₀ ↦ ?_⟩
  · rcases hcases p hp with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> rwa [hc]
  · have hcv : classCodim (value (shadowFamily hk hX hσ hτ hodd) p) = Excision.codim v :=
      (congrArg classCodim he).trans (classCodim_classMk v u)
    unfold Excision.foldedCoord at hfold
    rcases hcases p hp with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> rw [hcv] at hc <;> rw [hc] at hy hfold
    · rw [Nat.add_sub_cancel_left] at hfold
      obtain ⟨w, hw⟩ := exists_isShadowValue hσ hτ (show p.1 ∈ shadowPart τ β from hp)
      rcases hw with ⟨-, q, c, hq, hget, hcol, rfl⟩ | ⟨hs', -⟩
      swap
      · exact absurd hs' (not_isStandIn_succ hs)
      rcases mem_shadowPart_iff.1 hp with ⟨-, hd⟩ | ⟨hs', -⟩
      swap
      · exact absurd hs' (not_isStandIn_succ hs)
      obtain ⟨i, x, hx, hxu⟩ := mem_iUnion.1 hd
      set u' : Point n a.len := dropPoint ((y, p.1.1.2), p.1.2) with hu'
      have hu'd : u' ∈ shadowDouble τ β := by
        have h0 : ∀ r, r ≠ 0 → coordPart n y r = coordPart n p.1.1.1 r := fun r hr ↦ by
          simpa [fold, hr] using congrFun hfold r
        rcases abs_eq_abs.1 (show |coordPart n y 0| = |coordPart n p.1.1.1 0| by
          simpa [fold] using congrFun hfold 0) with h | h
        · rw [show u' = dropPoint p.1 from Prod.ext (Prod.ext (funext fun r ↦ by
            rcases eq_or_ne r 0 with rfl | hr
            exacts [h, h0 r hr]) rfl) rfl]
          exact hd
        · refine mem_iUnion.2 ⟨i, (flipCoords n {0} x.1, x.2),
            flipCoords_mem_doublePart ((Nat.lt_succ_iff.1 i.isLt).trans hk.le) hσ
              (fun r hr ↦ by rw [Finset.mem_singleton.1 hr]; omega) hx, ?_⟩
          refine Prod.ext ((readVector_flipCoords_zero x.1).trans ?_)
            (congrArg (fun z : Point n a.len ↦ z.2) hxu :)
          rw [show readVector n k x.1 = (dropPoint p.1).1 from congrArg Prod.fst hxu]
          refine Prod.ext (funext fun r ↦ ?_) rfl
          show (if r ∈ ({0} : Finset ℕ) then -coordPart n p.1.1.1 r else coordPart n p.1.1.1 r) =
            coordPart n y r
          rcases eq_or_ne r 0 with rfl | hr
          · simpa using h.symm
          · simp [hr, h0 r hr]
      have hp' : ((y, p.1.1.2), p.1.2) ∈ shadowPart τ β :=
        mem_shadowPart_iff.2 (Or.inl ⟨hy, hu'd⟩)
      refine ⟨hp', ?_⟩
      rw [shadowFamily_value_eq hk hX hσ hτ hodd (p := p) (Or.inl ⟨hs, q, c, hq, hget, hcol, rfl⟩)]
      refine
        shadowFamily_value_eq hk hX hσ hτ hodd (Or.inl ⟨hy, q, c, hq, hget, hcol.trans ?_, rfl⟩)
      exact Prod.ext (Prod.ext (congrArg (collarMove k) hfold.symm) rfl) rfl
    · rw [Nat.sub_self] at hfold
      have heq : dropPoint ((y, p.1.1.2), p.1.2) = dropPoint p.1 :=
        Prod.ext (Prod.ext (funext fun r ↦ by simpa [fold, dropPoint] using congrFun hfold r) rfl)
          rfl
      rcases mem_shadowPart_iff.1 hp with ⟨hs', -⟩ | ⟨-, hd⟩
      · exact absurd hs (not_isStandIn_succ hs')
      have hp' : ((y, p.1.1.2), p.1.2) ∈ shadowPart τ β :=
        mem_shadowPart_iff.2 (Or.inr ⟨hy, heq ▸ hd⟩)
      refine ⟨hp', ?_⟩
      obtain ⟨w, hw⟩ := exists_isShadowValue hσ hτ (show p.1 ∈ shadowPart τ β from hp)
      rw [shadowFamily_value_eq hk hX hσ hτ hodd (p := p) hw]
      refine shadowFamily_value_eq hk hX hσ hτ hodd (β := β) ?_
      rcases hw with ⟨hs', -⟩ | ⟨-, hd', c, hc', rfl⟩
      · exact absurd hs (not_isStandIn_succ hs')
      have hd'' : moveWall k (dropPoint ((y, p.1.1.2), p.1.2)) ∈
          doublePart (forgetCollar τ) β (k + 1) := heq ▸ hd'
      exact Or.inr ⟨hy, hd'', c,
        (congrArg (Structured.Excision.doubleValue (forgetCollar τ) (k + 1))
        (Subtype.ext (congrArg (moveWall k) heq))).trans hc', rfl⟩
  · rcases mem_shadowPart_iff.1 (show p.1 ∈ shadowPart τ β from hp) with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
      rcases hcases p hp with ⟨hs', hc⟩ | ⟨hs', hc⟩
    · obtain ⟨i, x, -, hxu⟩ := mem_iUnion.1 hd
      rw [hc] at hq
      rw [show coordPart n p.1.1.1 = (dropPoint p.1).1.1 from rfl, ← hxu]
      exact collarBack_eq_zero _ hq
    · exact absurd hs' (not_isStandIn_succ hs)
    · exact absurd hs (not_isStandIn_succ hs')
    · rw [hc] at hq
      exact hd.1 q hq
  · rcases eq_or_ne i (Fin.last k) with rfl | hi
    · exact collar_shadowFamily hk hX hσ hτ hodd hne hq₀
    · have hik : (i : ℕ) < k := Fin.val_lt_last hi
      refine ⟨univ, isOpen_univ, trivial, 1, one_pos, fun z _ hz _ ↦ ?_⟩
      rcases codim_pointShape z.2.1 with h | h <;> omega

/-- **A collar family with compressed deepest stratum over linked frames has a
shadow.** -/
theorem exists_isShadow : ∃ σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a,
    IsClassConfig σ ∧ IsShadow σ τ :=
  ⟨shadowFamily hk hX hσ hτ hodd, isClassConfig_shadowFamily hk hX hσ hτ hodd hne,
    isShadow_shadowFamily hk hX hσ hτ hodd⟩

end CobordismSingularities.Collar
