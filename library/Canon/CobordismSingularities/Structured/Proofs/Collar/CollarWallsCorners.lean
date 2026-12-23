import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarWallsClauses

/-!
# The walls of a collar family keep corners and are constant along rays

A point of a link at a corner is a point of the link of the stratum there moved by its walls, so
its offset lies on the corner; conversely an offset on a corner is one of a product with the links
over a point of that stratum, whose point of the link lies on the corner.  Near the wall the class
recorded at a point of the collar is that of the value below, so the walls are constant along
the rays.

## Main results

* `CobordismSingularities.Collar.corner_collarWalls`: corners are kept.
* `CobordismSingularities.Collar.const_collarWalls`: constancy along the rays.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (collarCoords coordPart fold)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep StratumValue
  Walls IsWalls IsConfig IsConfigPart IsCollarFamily IsLinkData IsLinkFamily IsOver rotBox rotBoxₗ
  boxComb boxCombₗ compWalls mkValue mkValue_eq_iff forgetCollar collarType codim foldedPoint
  productSet wallPoint strata)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  (hk : k < n) (hX : IsLinkData X) (hF : IsLinkFamily X) (hc : IsConfig (forgetCollar τ))
  (hτ : IsCollarFamily τ) (hs : IsShadow σ τ) {β : Fin m} {c : ℕ}
  {z : Point n a.len × StratumRep X (Fin.last k).succ}

/-- A radial coordinate of lower codimension is none of the collar. -/
theorem radialCoord_notMem_collarCoords {i : ℕ} (hi : i < k) :
    radialCoord (k + 1) i ∉ collarCoords k := by
  rintro (h | (h | ⟨h, -⟩))
  · simp only [radialCoord] at h; omega
  · omega
  · simp only [radialCoord] at h; omega

include hk hX hF hc hτ hs

/-- **Corners.** A point of the link lies on a corner exactly when its offset does. -/
theorem corner_collarWalls (hz : z ∈ identifiedReps σ (collarWalls τ) β c) (i : Fin k) (j : ℕ)
    (hj : j ≤ (i : ℕ)) {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))} (hw : w ∈ z.2.walls j) :
    w.1.1 (radialCoord k i) = 0 ↔ w.2.1 (radialCoord (k + 1) i) = 0 := by
  obtain ⟨⟨e, U⟩, pt, V⟩ := w
  have hik := i.isLt
  let j' : Fin (k + 1) := ⟨j, by omega⟩
  obtain ⟨rE, hE, -⟩ := ((isWalls_collarWalls hk hX hc hτ hs hz).domain j' e U).1 ⟨_, hw⟩
  obtain ⟨hbox, hz0, r, hf, hrw, -, hr, -, hprod, hover_of_strata⟩ :=
    exists_product_collarWalls hk hX hc hτ hs hz
  have hE' : (e, rE) ∈ X.link (Fin.last k) r.frame j' := hf.symm ▸ hE
  obtain ⟨pt', r₁, hover⟩ := hr.exists_offset_isOver hE'
  have hw' : ((e, U), (pt, V)) ∈ r.walls (j' : ℕ) := hrw.symm ▸ hw
  obtain rfl := hr.point_eq _ _ _ _ _ _ _ _ hw' hover.offset
  have hmem := hprod ((((pt + z.1.1.1, z.1.1.2), z.1.2) : Point n a.len), mkValue _ r₁)
    ⟨_, rfl, j', e, rE, hE', pt, r₁, hover, rfl, rfl⟩
  have hzI : z.1.1.1 (radialCoord (k + 1) i) = 0 := hz0 _ (radialCoord_notMem_collarCoords hik)
  have hnot : radialCoord (k + 1) i ∉ stratumCoords (k + 1) ((i : ℕ) + 1) :=
    CobordismSingularities.Excision.radialCoord_notMem i.castSucc
  dsimp only
  constructor
  · intro he
    obtain ⟨O, -, hO, b, hb, hcol⟩ := hF.collar (Fin.last k) z.2.frame
    obtain ⟨e₀, r₀, h₀, e', r', -, a₀, p, -, hover', heq⟩ :=
      (hcol z.2.frame hO i ⟨j, Nat.lt_succ_of_le hj⟩ e rE (lt_of_eq_of_lt he hb)).1 hE
    have hW₀ := hF.walls (Fin.last k) z.2.frame i e₀ r₀ h₀
    have hp : p (radialCoord k i) = 0 := (hW₀.support j _ hover'.offset _ fun ⟨q, hq⟩ ↦
      linkCoord_ne_radialCoord hik q hq).1
    have ha : a₀ = 0 := by
      have h := congrFun heq (radialCoord k i)
      simp only [Pi.add_apply] at h
      have he₀ : e₀ (radialCoord k i) = 0 := hF.wall_zero (Fin.last k) z.2.frame i e₀ r₀ h₀
      rw [he, hp, he₀] at h
      simpa using h.symm
    subst ha
    obtain ⟨r₂, pt₀, r₃, hrw₂, -, hover₀, -, hmem₀⟩ :=
      exists_mem_strata_collarWalls hk hX hc hτ hs hz h₀
    have hpt₀ : pt₀ (radialCoord (k + 1) i) = 0 := by
      have h := (apply_of_mem_strata (hc β) hmem₀ (q := radialCoord (k + 1) i)).1 hnot
      simpa [hzI] using h
    have h0 : ∀ v : Fin n → Ambient n, ∀ c' : ℕ, boxComb c' v (0 : Fin n → ℝ) = 0 :=
      fun v c' ↦ map_zero (boxCombₗ c' v)
    have hcomp : (((e', 0), (pt - pt₀, 0 - 0)) : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))) ∈
        compWalls z.2.walls e₀ r₀ j := by
      refine ⟨p, 0, pt₀, 0, pt, 0, hover'.offset, ?_, ?_, rfl⟩
      · rw [show ((0 : Ambient n)).2 = 0 from rfl, h0, ← hrw₂]
        exact hover₀.offset
      · rw [show ((0 : Ambient n)).2 = 0 from rfl, h0, ← hrw,
          show e₀ + p = e by rw [heq]; simp [add_comm],
          show (((0 : ℕ → ℝ), (0 : Fin n → ℝ)) : Ambient n) + 0 = 0 from add_zero _]
        exact hover.offset
    have := (nested_collarWalls hk hX hc hτ hs hz i e₀ r₀ h₀ j hcomp (radialCoord (k + 1) i)
      fun ⟨q, hq⟩ ↦ linkCoord_ne_radialCoord (k := k + 1) (by omega) q hq).1
    simpa [hpt₀] using this
  · intro hpt
    obtain ⟨O, -, hO, ε, hε, hcone⟩ := (hc β).collar i.castSucc _ hbox
    obtain ⟨_, ⟨zS, hS, rS, hrS, a₀, ha₀, rfl⟩, j₂, e₂, rE₂, -, pt₂, r₂', hover₂, h₁, h₂⟩ :=
      (hcone ((((pt + z.1.1.1, z.1.1.2), z.1.2) : Point n a.len), mkValue _ r₁) hO hj
        (by simpa [hpt, hzI] using hε)).1 hmem
    have hj₂ : (j₂ : ℕ) = j := (congrArg codim h₂).symm
    have hS' : (zS.1, mkValue i.castSucc.succ rS) ∈ strata (forgetCollar τ) β := hrS ▸ hS
    have hW : IsWalls i.castSucc rS := by
      obtain ⟨q, hq, he⟩ := hS'
      exact ((hc β).walls ⟨q, τ.family.mem_total_of_mem_part hq⟩ hq i.castSucc rS
        (congrArg Prod.snd he).symm).1
    have hpt₂ : ∀ q, (q ∈ collarCoords k ∨ q = radialCoord (k + 1) i) → pt₂ q = 0 := by
      intro q hq
      refine (hW.support j₂ _ hover₂.offset q ?_).1
      rcases hq with hq | rfl
      · exact Structured.Excision.notMem_range_linkCoord i.castSucc
          (mem_stratumCoords_of_mem_collarCoords hik hq)
      · exact fun ⟨q, hq⟩ ↦ linkCoord_ne_radialCoord (k := k + 1) (by omega) q hq
    have hpt0 : ∀ q ∈ collarCoords k, pt q = 0 := fun q hq ↦ (hr.support j _ hover.offset q
      (Structured.Excision.notMem_range_linkCoord_of_collar hq)).1
    have hx : ∀ q, pt q + z.1.1.1 q = pt₂ q +
        ((Pi.single (radialCoord (k + 1) i) a₀ : ℕ → ℝ) q + zS.1.1.1 q) := fun q ↦
      congrFun (congrArg (fun w : Point n a.len ↦ w.1.1) h₁ :) q
    have ha : a₀ = 0 := by
      have h := hx (radialCoord (k + 1) i)
      rw [hpt, hzI, hpt₂ _ (Or.inr rfl), (apply_of_mem_strata (hc β) hS').1 hnot,
        Pi.single_eq_same] at h
      linarith
    subst ha
    have hzS : zS ∈ productSet (Fin.last k) {(z.1, r)} := by
      refine hover_of_strata zS hS ?_ (fun q hq ↦ ?_)
        (congrArg timeParam h₁ :).symm
      · rw [hrS]
        exact hik
      · have h := hx q
        rw [hpt0 q hq, hpt₂ q (Or.inl hq)] at h
        simpa using h.symm
    obtain ⟨_, rfl, j₃, e₀, r₀, hE₀, pt₀, r₁', hover₀, hp₀, hv₀⟩ := hzS
    have hv : mkValue i.castSucc.succ rS = _ := hrS.symm.trans hv₀
    obtain rfl : j₃ = i.succ := Fin.ext (congrArg codim hv).symm
    let rT : StratumRep X i.castSucc.succ := r₁'
    obtain ⟨g, hg⟩ := (mkValue_eq_iff (r := rS) (r' := rT)).1 hv
    have hoff₂ : ((e₂, 0), (pt₂, 0)) ∈ r₁'.walls (j₂ : ℕ) := by
      have h : ((e₂, 0), (pt₂, 0)) ∈ (g • rT).walls (j₂ : ℕ) := hg.symm ▸ hover₂.offset
      have h' : ((e₂, ((0 : ℕ → ℝ), rotBox g⁻¹ (0 : Fin n → ℝ))), (pt₂, (0 : ℕ → ℝ))) ∈
          r₁'.walls (j₂ : ℕ) := h
      rwa [show rotBox g⁻¹ (0 : Fin n → ℝ) = 0 from map_zero (rotBoxₗ g⁻¹)] at h'
    rw [hover₀.walls] at hoff₂
    obtain ⟨p, u, pt₀', V₀, pt₁, V₁, hA, hB, hC, hD⟩ := hoff₂
    have hW₀ := hF.walls (Fin.last k) r.frame i e₀ r₀ hE₀
    obtain rfl : u = 0 := hW₀.snd_eq_zero hA
    have h0 : boxComb ((i.succ : Fin (k + 1)) : ℕ) r₀.vec (0 : Fin n → ℝ) = 0 :=
      map_zero (boxCombₗ _ _)
    have hB' : ((e₀, (0 : Ambient n)), (pt₀', V₀)) ∈ r.walls ((i.succ : Fin (k + 1)) : ℕ) :=
      h0 ▸ hB
    obtain rfl := hr.point_eq _ _ _ _ _ _ _ _ hB' hover₀.offset
    have hC' : ((e₀ + p, (0 : Ambient n)), (pt₁, V₁)) ∈ r.walls (j₂ : ℕ) := by
      have h := hC
      erw [h0] at h
      rwa [show (((0 : ℕ → ℝ), (0 : Fin n → ℝ)) : Ambient n) + 0 = 0 from add_zero _] at h
    obtain rfl : V₁ = 0 := hr.snd_eq_zero hC'
    have hpt₁ : pt₁ = pt := funext fun q ↦ by
      have h := hx q
      have h₀ : zS.1.1.1 q = pt₀' q + z.1.1.1 q :=
        congrFun (congrArg (fun w : Point n a.len ↦ w.1.1) hp₀ :) q
      have hd : pt₂ q = pt₁ q - pt₀' q := congrFun (congrArg Prod.fst hD :) q
      rw [h₀, hd, Pi.single_zero, Pi.zero_apply] at h
      linarith
    subst hpt₁
    rw [hj₂] at hC' hA
    have he : (e₀ + p, (0 : Ambient n)) = (e, (0 : Ambient n)) :=
      hr.injective j _ hC' _ hover.offset rfl rfl
    rw [show e = e₀ + p from (congrArg Prod.fst he).symm, Pi.add_apply,
      show e₀ (radialCoord k i) = 0 from hF.wall_zero (Fin.last k) r.frame i e₀ r₀ hE₀,
      show p (radialCoord k i) = 0 from
        (hW₀.support j _ hA _ fun ⟨q, hq⟩ ↦ linkCoord_ne_radialCoord hik q hq).1, add_zero]

omit hF in
/-- **Constant along the rays.** Near the wall the walls are those of the point of the wall. -/
theorem const_collarWalls {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ β, ∀ z ∈ movedLift σ β (k + 1),
      timeParam z.1 ∈ O → ∀ r : ℝ, 0 ≤ r → r < c →
        collarWalls τ ((Pi.single 0 r + z.1.1.1, z.1.1.2), z.1.2) z.2.2 =
          collarWalls τ z.1 z.2.2 := by
  rw [← hs.intervals_eq] at hq₀
  obtain ⟨Ow, hOw, hqw, cw, hcw, hwall⟩ := hτ.wall q₀ hq₀
  choose O hO hmem ε hε hcone using fun β ↦ (hc β).collar (Fin.last k) q₀ hq₀
  refine ⟨Ow ∩ ⋂ β, O β, hOw.inter (isOpen_iInter_of_finite hO), ⟨hqw, mem_iInter.2 hmem⟩,
    Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim cw ε),
    (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec hcw hε, fun β w hw hwO t ht htc ↦ ?_⟩
  have htw : t < cw := htc.trans_le (Finset.inf'_le
    (fun o : Option (Fin m) ↦ o.elim cw ε) (Finset.mem_univ none))
  have htε : t < ε β := htc.trans_le (Finset.inf'_le
    (fun o : Option (Fin m) ↦ o.elim cw ε) (Finset.mem_univ (some β)))
  let r₀ : StratumRep X (Fin.last k).succ := ⟨w.2.2, w.2.1, collarWalls τ w.1 w.2.2⟩
  have hz : (w.1, r₀) ∈ identifiedReps σ (collarWalls τ) β (k + 1) := ⟨w, hw, rfl⟩
  have hmem₀ : (w.1, mkValue (Fin.last k).succ r₀) ∈ strata (forgetCollar τ) β :=
    (mem_identifiedReps_collarWalls_top hX hc hτ hs).1 hz
  have hrad : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 := Nat.sub_self _
  set y : Point n a.len := ((Pi.single 0 t + w.1.1.1, w.1.1.2), w.1.2)
  obtain ⟨hbox, hz0, -⟩ := exists_product_collarWalls hk hX hc hτ hs hz
  have hW : IsWalls (Fin.last k) r₀ := isWalls_collarWalls hk hX hc hτ hs hz
  by_cases hlink : ∃ (j : Fin (k + 1)) (e : ℕ → ℝ)
      (rE : StratumRep X (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))),
      (e, rE) ∈ X.link (Fin.last k) r₀.frame j
  · obtain ⟨j, e, rE, hE⟩ := hlink
    obtain ⟨p, hp, he⟩ := hmem₀
    have hrep : IsWalls (Fin.last k) (r₀.addRadial (k + 1)) :=
      (hc.isCollarRep (by omega) (q := ⟨p, τ.family.mem_total_of_mem_part hp⟩)
        (congrArg Prod.snd he).symm).2
    obtain ⟨pt, r₁, hover⟩ := hrep.exists_offset_isOver (j := j) hE
    have hpt : ∀ q ∈ collarCoords k, pt q = 0 := fun q hq ↦ (hrep.support j _ hover.offset q
      (Structured.Excision.notMem_range_linkCoord_of_collar hq)).1
    obtain ⟨-, hsupp, hwp⟩ := collarPoint_eq_of_foldedPoint hc
      (p := ⟨p, τ.family.mem_total_of_mem_part hp⟩) hp he.symm
    have hw00 : w.1.1.1 0 = 0 := hsupp 0 (Structured.Excision.zero_notMem_stratumCoords k)
    have hstrata : ((((pt + y.1.1, y.1.2), y.2) : Point n a.len), mkValue _ r₁) ∈
        strata (forgetCollar τ) β := by
      refine (hcone β _ (mem_iInter.1 hwO.2 β) ?_ ?_).2
        ⟨_, ⟨(w.1, mkValue (Fin.last k).succ r₀), ⟨p, hp, he⟩, r₀, rfl, t, ht, rfl⟩,
          j, e, rE, hE, pt, r₁, hover,
          by simp [y, show radialCoord (k + 1) k = 0 from Nat.sub_self _], rfl⟩
      · simpa [codim, mkValue] using Nat.lt_succ_iff.1 j.isLt
      · rw [hrad]
        simpa [y, hpt 0 (Or.inl rfl), hw00] using htε
    obtain ⟨q, hq, he'⟩ := hstrata
    let q' : τ.family.total := ⟨q, τ.family.mem_total_of_mem_part hq⟩
    have hle : codim (value (forgetCollar τ) q') ≤ k := by
      rw [show value (forgetCollar τ) q' = mkValue _ r₁ from (congrArg Prod.snd he').symm]
      exact Nat.lt_succ_iff.1 j.isLt
    have htime : timeParam q = timeParam w.1 :=
      (congrArg (fun z : Point n a.len × ConfigValue X ↦ timeParam z.1) he').symm
    have hqy : Excision.collarPoint k q = y := by
      refine Prod.ext (Prod.ext (funext fun x ↦ ?_) (congrArg Prod.fst htime :))
        (congrArg Prod.snd htime :)
      by_cases hx : x ∈ collarCoords k
      · rw [Structured.Excision.collarPoint_apply hle hx]
        refine (congrArg (fun z : Point n a.len × ConfigValue X ↦ z.1.1.1 x) he').symm.trans ?_
        simp [y, hpt x hx]
      · show (collarCoords k).indicator _ x = _
        rw [indicator_of_notMem hx]
        have hne : x ≠ 0 := fun h ↦ hx (Or.inl h)
        simp [y, hne, (show w.1.1.1 x = 0 from hz0 x hx)]
    have habs : |coordPart n q.1.1 0| = t := by
      have h := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) hqy :) 0
      simpa [Excision.collarPoint, fold, y, hw00,
        show (0 : ℕ) ∈ collarCoords k from Or.inl rfl] using h
    have hget := hwall q' ⟨p, τ.family.mem_total_of_mem_part hp⟩
      (show timeParam q ∈ Ow by rw [htime]; exact hwO.1) hle (habs.trans_lt htw) (by
        show Excision.collarPoint k p = wallPoint k q
        rw [(collarPoint_eq_of_foldedPoint hc (p := ⟨p, τ.family.mem_total_of_mem_part hp⟩) hp
          he.symm).1]
        refine Prod.ext (Prod.ext (funext fun x ↦ ?_) (congrArg Prod.fst htime).symm)
          (congrArg Prod.snd htime).symm
        show w.1.1.1 x = Function.update (Excision.collarPoint k q).1.1 0 0 x
        rw [hqy, Function.update_apply]
        split_ifs with hx
        · rw [hx, hw00]
        · simp [y, hx]) r₀ (congrArg Prod.snd he).symm
    exact collarWalls_eq (r := r₀.addRadial (k + 1)) hX hc hτ (Or.inr ⟨q', hqy, hget⟩)
  · -- without points of the link there are no walls
    push Not at hlink
    have hempty : ∀ r' : StratumRep X (Fin.last k).succ, IsWalls (Fin.last k) r' →
        r'.frame = r₀.frame → r'.walls = fun _ ↦ ∅ := fun r' hr' hf ↦ funext fun j ↦ by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      rcases lt_or_ge k j with hjk | hjk
      · rw [hr'.empty j (by simpa using hjk)] at hx
        exact hx
      · obtain ⟨rE, hE, -⟩ := (hr'.domain ⟨j, by simpa using Nat.lt_succ_of_le hjk⟩ x.1.1 x.1.2).1
          ⟨_, hx⟩
        rw [hf] at hE
        exact hlink _ _ _ hE
    rw [show collarWalls τ w.1 w.2.2 = fun _ ↦ ∅ from hempty r₀ hW rfl]
    unfold collarWalls
    split_ifs with h
    · refine hempty _ ?_ h.choose_spec.2
      rcases h.choose_spec.1 with ⟨β', p, hp, he⟩ | ⟨p, -, hget⟩
      · exact ((hc β').walls ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp (Fin.last k) _
          (congrArg Prod.snd he).symm).1
      · have hle := codim_le_of_get hτ hget
        obtain ⟨β₀, -, hw₀, hall, -⟩ := hτ.product p hle (mem_univ _)
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact
          (Option.some_injective _ (hget.symm.trans ((hall p rfl hle).2 (mem_univ _)))))
        rw [← hg]
        exact hw₀.smul g
    · rfl

end CobordismSingularities.Collar
