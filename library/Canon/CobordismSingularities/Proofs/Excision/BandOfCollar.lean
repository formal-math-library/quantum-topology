import Canon.CobordismProgram.Wall.Proofs.Collar.Cover
import Canon.CobordismSingularities.Proofs.Excision.BandPush
import Canon.CobordismSingularities.Proofs.Excision.CollarBelow
import Canon.CobordismSingularities.Proofs.Excision.CollarSegment
import Canon.CobordismSingularities.Proofs.Excision.UniformCollar

/-!
# A full push gives configurations their band

A move of the top radial which takes everything beyond the width of the top collar out of the
band leaves over `r ≤ 1` only points of that collar, so the pushed configuration has the fixed
band of the labels below.  In a banded configuration the weights within the collar are already
those of the labels below: along the segment to the wall they are continuous and at the wall their
label is that of the point below.  So pushing a band gives that band.

## Main definitions

* `CobordismSingularities.Excision.IsFullPush σ h`: a move pushes out everything beyond a width.
* `CobordismSingularities.Excision.pushLift σ h`: the pushed configuration with its band.

## Main results

* `CobordismSingularities.Excision.isBand_pushLift`: the band.
* `CobordismSingularities.Excision.pullField_pushLift`: it commutes with pullbacks.
* `CobordismSingularities.Excision.IsBand.weight_eq_bandWeight`: bands within a collar.
* `CobordismSingularities.Excision.pushBand_eq_pushLift`, `pushBand_eq_pushLift_of_members`:
  pushed bands are this band.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Generic (atParam)
open CobordismLow.DimensionOne (pullField pullPoint)
open CobordismSingularities.Generic (InLevel)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k m : ℕ} {X : SingularityShape n (k + 1)} {K : Fin n → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}
  {h : RadialMove (TopologicalSimplex a.len)}

/-- A move of the top radial brings no point nearer to the wall and takes every point beyond some
width of the top collar out of the band. -/
structure IsFullPush (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (h : RadialMove (TopologicalSimplex a.len)) : Prop where
  exists_width : ∃ c, (∀ s r, c ≤ r → 1 < h.toFun s r) ∧
    ∀ q ∈ σ.family.intervals.box, collarBand (Fin.last k) (atParam σ q.2) q.1 c
  le_toFun : ∀ s r, 0 ≤ r → r ≤ h.toFun s r

/-- Pullbacks keep full pushes. -/
theorem IsFullPush.pull (hh : IsFullPush σ h)
    (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) :
    IsFullPush (pullField u σ) (h.pull u) where
  exists_width :=
    let ⟨c, hfull, hc⟩ := hh.exists_width
    ⟨c, fun s r hr ↦ hfull (u s) r hr, fun q hq ↦ hc (q.1, u q.2) hq⟩
  le_toFun s r hr := hh.le_toFun (u s) r hr

/-- The width, read in the family. -/
theorem IsFullPush.width (hh : IsFullPush σ h) :
    ∃ c, (∀ s r, c ≤ r → 1 < h.toFun s r) ∧
      ∀ (β : Fin m) (z : Point n a.len × ConfigValue X),
        timeParam z.1 ∈ σ.family.intervals.box → codim z.2 ≤ k →
          z.1.1.1 (radialCoord (k + 1) k) < c →
            (z ∈ strata σ β ↔ z ∈ coneSet (Fin.last k) (strata σ β)) := by
  obtain ⟨c, hfull, hband⟩ := hh.exists_width
  refine ⟨c, hfull, fun β z hz hzi hzc ↦ ?_⟩
  have h := hband _ hz β (z.1.1.1, z.2) hzi hzc
  rwa [mem_strata_atParam, mem_coneSet_atParam] at h

/-- Every point of a pushed configuration is a pushed point. -/
theorem exists_of_mem_pushField (p : (pushField σ h).family.total) :
    ∃ q : σ.family.total, p.1 = pushPoint h q.1 ∧
      value (pushField σ h) p =
        pushValue (h.speed q.1.2 (q.1.1.1 (n + 2))) (value σ q) ∧
      coordPart n p.1.1.1 0 = h.toFun q.1.2 (coordPart n q.1.1.1 0) ∧
      belowPoint k p.1 = belowPoint k q.1 := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq, rfl⟩ := (total_pushField σ h).subset hp
  refine ⟨⟨q, hq⟩, rfl, value_pushField σ h ⟨q, hq⟩ hp, by simp [coordPart, pushPoint],
    Prod.ext (Prod.ext (funext fun r ↦ ?_) rfl) rfl⟩
  show belowCoord n k _ (pushPoint h q).1.1 r = belowCoord n k _ q.1.1 r
  unfold belowCoord
  split_ifs with h₁ h₂
  · rfl
  · exact pushPoint_apply_of_ne (by rcases h₂ with ⟨_, h⟩ | ⟨h, -⟩ <;> omega)
  · rfl

/-- The point below a point is not moved. -/
theorem pushPoint_belowPoint (h : RadialMove (TopologicalSimplex a.len)) (p : Point n a.len) :
    pushPoint h (belowPoint k p) = belowPoint k p := by
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_) rfl) rfl
  by_cases hr : r = n + 2
  · subst hr
    have h0 : (belowPoint k p).1.1 (n + 2) = 0 := by
      show belowCoord n k _ p.1.1 (n + 2) = 0
      unfold belowCoord
      rw [if_neg (by omega), Nat.sub_self,
        if_neg fun h ↦ by rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> omega]
    simp [pushPoint, h0, h.toFun_zero]
  · exact pushPoint_apply_of_ne hr

/-- Below a pushed point within the band there is a point of the deepest stratum. -/
theorem IsFullPush.exists_below (hh : IsFullPush σ h) (hσ : IsConfig σ) (hk : k + 1 ≤ n)
    (p : (pushField σ h).family.total) (hp : codim (value (pushField σ h) p) ≤ k)
    (hr : |coordPart n p.1.1.1 0| ≤ 1) :
    ∀ᶠ p' in 𝓝 p, ∃ (h' : belowPoint k p'.1 ∈ (pushField σ h).family.total) (x : _),
      (value (pushField σ h) ⟨_, h'⟩).1.ofTopology =
        (⟨(Fin.last k).succ, x⟩ : Σ j, X.Label j) := by
  obtain ⟨c, hfull, hc⟩ := hh.width
  have hold : Continuous fun p' : (pushField σ h).family.total ↦
      |coordPart n ((fits_move σ h).oldPoint p').1.1.1 0| :=
    ((continuous_apply (n + 2 + 0)).comp (continuous_fst.comp (continuous_fst.comp
      ((h.move (pushCoord σ)).homeo.symm.continuous.comp continuous_subtype_val)))).abs
  have hcod : ∀ᶠ p' in 𝓝 p, codim (value (pushField σ h) p') ≤ k :=
    ((isOpen_discrete {v : WithDiscreteTopology (Σ j, X.Label j) |
      (v.ofTopology.1 : ℕ) ≤ k}).preimage (continuous_fst.comp
        ((pushField σ h).str : TangentField (configType X)
          (pushField σ h).family.total).continuous_value)).mem_nhds hp
  have hlt : |coordPart n ((fits_move σ h).oldPoint p).1.1.1 0| < c := by
    refine lt_of_not_ge fun hge ↦ ?_
    obtain ⟨q, hq, -, hq0, -⟩ := exists_of_mem_pushField p
    have e : (fits_move σ h).oldPoint p = q := Subtype.ext
      ((h.move (pushCoord σ)).homeo.symm_apply_eq.2 (hq.trans (apply_move_pushCoord σ h q.1).symm))
    rw [e] at hge
    rw [hq0, ← h.toFun_abs] at hr
    exact absurd (hfull q.1.2 _ hge) (not_lt.2 hr)
  filter_upwards [hcod, hold.continuousAt.eventually_lt continuousAt_const hlt] with p' hp' hr'
  obtain ⟨q, hq, hv, -, hb⟩ := exists_of_mem_pushField p'
  have e : (fits_move σ h).oldPoint p' = q := Subtype.ext
    ((h.move (pushCoord σ)).homeo.symm_apply_eq.2 (hq.trans (apply_move_pushCoord σ h q.1).symm))
  rw [e] at hr'
  rw [hv] at hp'
  replace hp' : codim (value σ q) ≤ k := hp'
  obtain ⟨hT, x, hx, -⟩ := hσ.exists_collarProduct hk hc q hp' hr'
  have hT' : belowPoint k p'.1 ∈ (pushField σ h).family.total := by
    rw [hb, total_pushField]
    exact ⟨_, hT, pushPoint_belowPoint h q.1⟩
  refine ⟨hT', x, ?_⟩
  obtain ⟨T, hT₁, hT₂, -, -⟩ := exists_of_mem_pushField (⟨_, hT'⟩ : (pushField σ h).family.total)
  have eT : T = ⟨_, hT⟩ := Subtype.ext <| (h.move (n := n) (pushCoord σ)).homeo.injective <| by
    show (h.move (pushCoord σ)).apply T.1 = (h.move (pushCoord σ)).apply (belowPoint k q.1)
    rw [apply_move_pushCoord, apply_move_pushCoord, pushPoint_belowPoint]
    exact hT₁.symm.trans hb
  rw [hT₂, eT]
  exact hx

variable (σ h) in
/-- A fully pushed configuration with the band of the labels below. -/
def pushLift (hk : k + 1 ≤ n) (hσ : IsConfig σ) (hh : IsFullPush σ h) :
    StructuredFamily (fieldStructure (bandType X)) m K a :=
  ⟨(pushField σ h).family, ({
    value := fun p ↦ (value (pushField σ h) p, belowWeight (pushField σ h) p)
    continuous_value :=
      ((pushField σ h).str : TangentField (configType X)
        (pushField σ h).family.total).continuous_value.prodMk
          (continuous_belowWeight fun p hp hr ↦ hh.exists_below hσ hk p hp hr)
    isAdmissible := fun _ ↦ ⟨trivial, trivial⟩ } :
    TangentField (bandType X) (pushField σ h).family.total)⟩

/-- Equal families have equal weights at their points. -/
theorem belowWeight_congr {τ τ' : StructuredFamily (fieldStructure (configType X)) m K a}
    (e : τ = τ') {p : Point n a.len} (hp : p ∈ τ.family.total) (hp' : p ∈ τ'.family.total) :
    belowWeight τ ⟨p, hp⟩ = belowWeight τ' ⟨p, hp'⟩ := by
  subst e
  rfl

/-- **The lift commutes with pullbacks.** -/
theorem pullField_pushLift (hk : k + 1 ≤ n) (hσ : IsConfig σ) (hh : IsFullPush σ h)
    (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) (hσu : IsConfig (pullField u σ)) :
    pullField u (pushLift σ h hk hσ hh) =
      pushLift (pullField u σ) (h.pull u) hk hσu (hh.pull u) := by
  have e := pullField_pushField σ h u
  exact StructuredFamily.eq_of_value_eq (congrArg Sigma.fst e :) fun p hp hp' ↦
    Prod.ext (StructuredFamily.value_congr e hp hp') <|
      (belowWeight_pullField u (σ := pushField σ h) ⟨p, hp⟩).symm.trans
        (belowWeight_congr e hp hp')

/-- **The band.** A fully pushed configuration has the fixed band. -/
theorem isBand_pushLift (hk : k + 1 ≤ n) (hσ : IsConfig σ) (hh : IsFullPush σ h) :
    IsBand (pushLift σ h hk hσ hh) := by
  obtain ⟨c, hfull, hc⟩ := hh.width
  have hpt : ∀ p' : (pushLift σ h hk hσ hh).family.total, ∃ q : σ.family.total,
      p'.1 = pushPoint h q.1 ∧
      (value (pushLift σ h hk hσ hh) p').1 =
        pushValue (h.speed q.1.2 (q.1.1.1 (n + 2))) (value σ q) ∧
      coordPart n p'.1.1.1 0 = h.toFun q.1.2 (coordPart n q.1.1.1 0) ∧
      belowPoint k p'.1 = belowPoint k q.1 :=
    exists_of_mem_pushField
  have hin : ∀ {q : σ.family.total}, |h.toFun q.1.2 (coordPart n q.1.1.1 0)| ≤ 1 →
      |coordPart n q.1.1.1 0| < c := fun {q} hr ↦ lt_of_not_ge fun hge ↦ by
    rw [← h.toFun_abs] at hr
    exact absurd (hfull q.1.2 _ hge) (not_lt.2 hr)
  have hweight : ∀ (p' : (pushLift σ h hk hσ hh).family.total) (q : σ.family.total),
      belowPoint k p'.1 = belowPoint k q.1 → codim (value (pushLift σ h hk hσ hh) p').1 ≤ k →
      ∀ (hT : belowPoint k q.1 ∈ σ.family.total) (x : X.Label (Fin.last k).succ),
        (value σ ⟨_, hT⟩).1.ofTopology = ⟨(Fin.last k).succ, x⟩ →
          (value (pushLift σ h hk hσ hh) p').2 = bandWeight x |coordPart n p'.1.1.1 0| := by
    intro p' q hb hp' hT x hx
    have hT' : belowPoint k p'.1 ∈ (pushField σ h).family.total := by
      rw [hb, total_pushField]
      exact ⟨_, hT, pushPoint_belowPoint h q.1⟩
    refine belowWeight_eq (σ := pushField σ h) (p := p') hp' (h := hT') ?_
    have hm : pushPoint h (belowPoint k q.1) ∈ (pushField σ h).family.total := by
      rw [pushPoint_belowPoint, ← hb]
      exact hT'
    rw [show (⟨_, hT'⟩ : (pushField σ h).family.total) = ⟨_, hm⟩ from
      Subtype.ext (hb.trans (pushPoint_belowPoint h q.1).symm),
      value_pushField σ h ⟨_, hT⟩ hm]
    exact hx
  refine ⟨fun p' hp' hr' ↦ ?_, fun p' q' hp' hq' hr' e β hβ ↦ ?_,
    fun p' q' hp' hr' e y hy ↦ ?_, fun p' hp' ↦ belowWeight_eq_zero hp'⟩
  · obtain ⟨p, hp, hv, hr, hb⟩ := hpt p'
    rw [hr] at hr'
    rw [hv] at hp'
    replace hp' : codim (value σ p) ≤ k := hp'
    obtain ⟨hT, x, hx, hf, hall, hex, -⟩ := hσ.exists_collarProduct hk hc p hp' (hin hr')
    let f := Collar.coneFrame k (value σ ⟨_, hT⟩).2
    let r₀ : ℝ := (collarPoint k p.1).1.1 0
    let sp := h.speed p.1.2 r₀
    refine ⟨x, fun q ↦ pushVector sp (f q), fun q ↦ ⟨fun t ht ↦ ?_, fun hq ↦ ?_⟩,
      fun q' e hq' ↦ ?_, fun z' hz' ↦ ?_⟩
    · have ht0 : t ≠ 0 := fun e ↦ ht (e ▸ mem_insert _ _)
      simpa [pushVector, ht0] using (hf q).1 t ht
    · show pushVector sp (f q) = 0
      rw [show f q = 0 from (hf q).2 hq]
      simp [pushVector]
    · obtain ⟨q, hq, hvq, hrq, hbq⟩ := hpt q'
      have e₀ : collarPoint k q.1 = collarPoint k p.1 := by
        rw [hp, hq] at e
        exact collarPoint_eq_of_pushPoint e
      obtain ⟨eb, er⟩ := belowPoint_eq_of_collarPoint_eq e₀
      have hs : q.1.2 = p.1.2 := (timeParam_eq_of_collarPoint_eq e₀).2
      have hq'' : codim (value σ q) ≤ k := by
        rw [hvq] at hq'
        exact hq'
      refine ⟨?_, ?_⟩
      · have hu := update_mem_productSet (hall q e₀ hq'').1 (h.toFun p.1.2 r₀) sp
        have hq0 : foldedCoord q.1.1.1 (value σ q) 0 = r₀ := by
          rw [show r₀ = (collarPoint k q.1).1.1 0 from
            (congrArg (fun z : Point n a.len ↦ z.1.1 0) e₀ :).symm]
          simp only [collarPoint,
            indicator_of_mem (show (0 : ℕ) ∈ collarCoords k from mem_insert _ _)]
          show fold _ _ 0 = fold _ _ 0
          rw [fold, fold, if_pos (by omega), if_pos one_pos]
        rw [hvq, hq, hp, collarPoint_pushPoint]
        refine Set.mem_of_eq_of_mem ((pushEntry_foldedCoord h q.1 _).symm.trans ?_) hu
        simp only [pushEntry, foldedPoint, hq0, hs, sp]
      · have habs : |coordPart n q'.1.1.1 0| = |coordPart n p'.1.1.1 0| := by
          rw [hrq, hr, ← h.toFun_abs, ← h.toFun_abs, hs, er]
        rw [hweight q' p (hbq.trans eb) hq' hT x hx, habs]
    · rw [hp, collarPoint_pushPoint] at hz'
      have hu := update_mem_productSet hz' r₀ sp⁻¹
      have hw : ((((Function.update (Function.update (collarPoint k p.1).1.1 0
          (h.toFun p.1.2 r₀)) 0 r₀, p.1.1.2), p.1.2) : Point n a.len),
            fun q ↦ pushVector sp⁻¹ (pushVector sp (f q))) = (collarPoint k p.1, f) := by
        refine Prod.ext (by simp [r₀, collarPoint])
          (funext fun q ↦ Prod.ext (funext fun t ↦ ?_) rfl)
        have hc0 : sp ≠ 0 := (h.speed_pos _ _).ne'
        by_cases ht : t = 0
        · subst ht; simp [pushVector, hc0]
        · simp [pushVector, ht]
      rw [hw] at hu
      obtain ⟨q, hqc, hqz⟩ := hex _ hu
      have hmem : pushPoint h q.1 ∈ (pushField σ h).family.total :=
        (total_pushField σ h).symm ▸ mem_image_of_mem _ q.2
      refine ⟨⟨_, hmem⟩, ?_, ?_⟩
      · show collarPoint k (pushPoint h q.1) = _
        rw [hp, collarPoint_pushPoint, collarPoint_pushPoint, hqc]
        simp [show q.1.2 = p.1.2 from (timeParam_eq_of_collarPoint_eq hqc).2,
          show q.1.1.2 = p.1.1.2 from (timeParam_eq_of_collarPoint_eq hqc).1]
      · show foldedPoint (pushPoint h q.1) (value (pushField σ h) ⟨_, hmem⟩) = z'
        rw [value_pushField σ h q hmem, foldedPoint]
        refine (pushEntry_foldedCoord h q.1 (value σ q)).symm.trans ?_
        rw [show ((((foldedCoord q.1.1.1 (value σ q), q.1.1.2), q.1.2), value σ q) :
          Point n a.len × ConfigValue X) = _ from hqz]
        obtain ⟨_, rfl, j, zE, -, h₁, -⟩ := hz'
        have h0 : linkEmb (k + 1) k zE.1.1.1 0 = 0 :=
          linkEmb_apply_of_mem_collarCoords _ (mem_insert _ _)
        simp only [pushEntry, Function.update_self, Function.update_idem, pushValue_pushValue]
        have hz0 : z'.1.1.1 0 = h.toFun p.1.2 r₀ := by simp [h₁, h0, r₀]
        have hs : z'.1.2 = p.1.2 := by simp [h₁]
        rw [hs, show h.speed p.1.2 r₀ * sp⁻¹ = 1 from mul_inv_cancel₀ (h.speed_pos _ _).ne',
          pushValue_one, ← hz0, Function.update_eq_self, ← hs]
  · obtain ⟨p, hp, hv, hr, -⟩ := hpt p'
    obtain ⟨q, hq, hvq, -, -⟩ := hpt q'
    rw [hr] at hr'
    rw [hv] at hp'
    replace hp' : codim (value σ p) ≤ k := hp'
    rw [hvq] at hq'
    replace hq' : codim (value σ q) ≤ k := hq'
    rw [hp, hq] at e
    obtain ⟨_, _, _, _, hall, _, _⟩ := hσ.exists_collarProduct hk hc p hp' (hin hr')
    rw [show (pushLift σ h hk hσ hh).family.part β = _ from part_pushField σ h β, hp] at hβ
    rw [show (pushLift σ h hk hσ hh).family.part β = _ from part_pushField σ h β, hq]
    obtain ⟨p₀, hp₀, he⟩ := hβ
    have hinj : p₀ = p.1 := (h.move (n := n) (pushCoord σ)).homeo.injective
      ((apply_move_pushCoord σ h p₀).trans (he.trans (apply_move_pushCoord σ h p.1).symm))
    rw [hinj] at hp₀
    exact ⟨q.1, (hall q (collarPoint_eq_of_pushPoint e) hq').2 β hp₀, rfl⟩
  · obtain ⟨p, hp, hv, hr, hb⟩ := hpt p'
    obtain ⟨q, hq, hvq, -, -⟩ := hpt q'
    have hp'' : codim (value σ p) ≤ k := by
      rw [hv] at hp'
      exact hp'
    have hr₀ : |coordPart n p.1.1.1 0| < c := hin (by rw [← hr, hr']; simp)
    obtain ⟨hT, x, hx, -, -, -, huniq⟩ := hσ.exists_collarProduct hk hc p hp'' hr₀
    rw [hp, hq] at e
    rw [hvq] at hy
    obtain rfl := huniq q (collarPoint_eq_of_pushPoint e) y hy
    rw [hweight p' p hb hp' hT y hx, hr']
    simp [bandWeight]

/-- **Bands within a collar.** In a banded configuration the weight at a point within a top collar
and the band is that of the label below. -/
theorem IsBand.weight_eq_bandWeight {τ : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hτ : IsBand τ) (hσ : IsConfig (forgetBand τ)) (hk : k + 1 ≤ n) {c : ℝ}
    (hc : ∀ (β : Fin m) (z : Point n a.len × ConfigValue X),
      timeParam z.1 ∈ τ.family.intervals.box → codim z.2 ≤ k →
        z.1.1.1 (radialCoord (k + 1) k) < c →
          (z ∈ strata (forgetBand τ) β ↔ z ∈ coneSet (Fin.last k) (strata (forgetBand τ) β)))
    (p : τ.family.total) (hcod : codim (value τ p).1 ≤ k) (hr : |coordPart n p.1.1.1 0| < 1)
    (hrc : |coordPart n p.1.1.1 0| < c) {hT : belowPoint k p.1 ∈ τ.family.total}
    {x : X.Label (Fin.last k).succ}
    (hx : (value τ ⟨_, hT⟩).1.1.ofTopology = ⟨(Fin.last k).succ, x⟩) :
    (value τ p).2 = bandWeight x |coordPart n p.1.1.1 0| := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  let r := coordPart n p.1.1.1 0
  let P : Icc (0 : ℝ) 1 → Point n a.len := fun ρ ↦
    ((setRadial n (k + 1) k p.1.1.1 (ρ.1 * r), p.1.1.2), p.1.2)
  have habs : ∀ ρ : Icc (0 : ℝ) 1, |ρ.1 * r| ≤ |r| := fun ρ ↦ by
    rw [abs_mul, abs_of_nonneg ρ.2.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ρ.2.2
  have hP0 : ∀ ρ : Icc (0 : ℝ) 1, coordPart n (P ρ).1.1 0 = ρ.1 * r := fun ρ ↦ by
    simp [P, coordPart, setRadial, radialCoord]
  have hseg : ∀ ρ, ∃ h : P ρ ∈ τ.family.total,
      (value τ ⟨P ρ, h⟩).1 = (value τ p).1 := fun ρ ↦ by
    obtain ⟨h, hv'⟩ := (hσ β).exists_segment hk (i := Fin.last k) (p := p) hβ hcod
      (fun z hz hzi hzc ↦
        hc β z (hz.symm ▸ (τ.family.isBordismFamily β).mem_box _ hβ) hzi hzc)
      (show |coordPart n p.1.1.1 (radialCoord (k + 1) k)| < c by
        rw [show radialCoord (k + 1) k = 0 from Nat.sub_self _]; exact hrc)
      ((habs ρ).trans_lt hrc)
    exact ⟨τ.family.mem_total_of_mem_part h, hv'⟩
  choose hmem hvalue using hseg
  have hweight : ∀ ρ, ∃ x', (value τ ⟨P ρ, hmem ρ⟩).2 = bandWeight x' |ρ.1 * r| := fun ρ ↦ by
    obtain ⟨x', _, -, hall, -⟩ := hτ.product ⟨P ρ, hmem ρ⟩
      ((congrArg codim (hvalue ρ)).trans_le hcod)
      (by rw [hP0]; exact ((habs ρ).trans_lt hr).le)
    exact ⟨x', ((hall _ rfl ((congrArg codim (hvalue ρ)).trans_le hcod)).2).trans
      (by rw [hP0])⟩
  have hpos : ∀ ρ : Icc (0 : ℝ) 1, 0 < 1 - |ρ.1 * r| :=
    fun ρ ↦ sub_pos.2 ((habs ρ).trans_lt hr)
  let g : Icc (0 : ℝ) 1 → ℝ := fun ρ ↦ (value τ ⟨P ρ, hmem ρ⟩).2 x / (1 - |ρ.1 * r|)
  have hg01 : ∀ ρ, g ρ = 0 ∨ g ρ = 1 := fun ρ ↦ by
    obtain ⟨x', hx'⟩ := hweight ρ
    simp only [g, hx', bandWeight]
    by_cases he : x = x'
    · right
      subst he
      rw [indicator_of_mem (mem_singleton _), max_eq_left (hpos ρ).le, div_self (hpos ρ).ne']
    · left
      rw [indicator_of_notMem (show x ∉ ({x'} : Set _) by simpa using he), zero_div]
  have hgc : Continuous g := by
    have hP : Continuous P :=
      (((continuous_setRadial _ _).comp (continuous_subtype_val.mul continuous_const)).prodMk
        continuous_const).prodMk continuous_const
    exact (((continuous_apply x).comp (continuous_snd.comp
      ((τ.str : TangentField (bandType X) τ.family.total).continuous_value.comp
        (hP.subtype_mk hmem))))).div
      (continuous_const.sub (continuous_subtype_val.mul continuous_const).abs)
      fun ρ ↦ (hpos ρ).ne'
  have hbelow : ∀ ρ, collarPoint k (P ρ) = ((Pi.single 0 |ρ.1 * r| +
      coordPart n (belowPoint k p.1).1.1, p.1.1.2), p.1.2) := fun ρ ↦ by
    rw [collarPoint_eq, hP0]
    refine Prod.ext (Prod.ext (congrArg (fun u : ℕ → ℝ ↦ (Pi.single 0 |ρ.1 * r| : ℕ → ℝ) + u)
      (funext fun q ↦ ?_)) rfl) rfl
    show coordPart n (belowCoord n k _ (P ρ).1.1) q = coordPart n (belowCoord n k _ p.1.1.1) q
    rw [coordPart_belowCoord, coordPart_belowCoord]
    split_ifs with hq
    · have hne : q ≠ 0 := by rintro rfl; rcases hq with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
      simp [P, coordPart, setRadial, radialCoord, hne]
    · rfl
  -- at the wall the label is that of the point below
  have hg0 : g ⟨0, left_mem_Icc.2 zero_le_one⟩ = 1 := by
    refine (hg01 _).resolve_left (div_ne_zero (ne_of_gt ?_) (hpos _).ne')
    refine hτ.wall ⟨P _, hmem _⟩ ⟨_, hT⟩
      ((congrArg codim (hvalue _)).trans_le hcod) ?_ ?_ x hx
    · rw [hP0, zero_mul]
    · rw [hbelow, collarPoint_eq]
      refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
      show (Pi.single 0 |coordPart n (belowCoord n k _ p.1.1.1) 0| : ℕ → ℝ) q +
          coordPart n (belowCoord n k _ (belowCoord n k _ p.1.1.1)) q =
        (Pi.single 0 |(0 : ℝ) * r| : ℕ → ℝ) q + coordPart n (belowCoord n k _ p.1.1.1) q
      rw [coordPart_belowCoord, coordPart_belowCoord, coordPart_belowCoord,
        if_neg fun h ↦ by rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> omega, zero_mul]
      split_ifs <;> rfl
  have hg1 : g ⟨1, right_mem_Icc.2 zero_le_one⟩ = 1 := by
    refine (hg01 _).resolve_left fun h0 ↦ ?_
    obtain ⟨ρ, hρ⟩ := intermediate_value_univ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ hgc (show (1 / 2 : ℝ) ∈ Icc (g _) (g _) by
        rw [h0, hg0]; constructor <;> norm_num)
    rcases hg01 ρ with h | h <;> rw [h] at hρ <;> norm_num at hρ
  have hP1 : (⟨P ⟨1, right_mem_Icc.2 zero_le_one⟩, hmem _⟩ : τ.family.total) = p := by
    refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl)
    show setRadial n (k + 1) k p.1.1.1 (1 * r) = p.1.1.1
    rw [one_mul]
    simp [setRadial, r, coordPart, radialCoord]
  obtain ⟨x', hx'⟩ := hweight ⟨1, right_mem_Icc.2 zero_le_one⟩
  simp only [g, hP1, one_mul] at hg1
  rw [hP1] at hx'
  simp only [one_mul] at hx'
  rw [hx'] at hg1 ⊢
  have he : x = x' := by
    by_contra he
    simp [bandWeight, he] at hg1
  rw [he]

/-- **Pushed bands are the band of the labels below.** -/
theorem pushBand_eq_pushLift (hk : k + 1 ≤ n)
    {τ : StructuredFamily (fieldStructure (bandType X)) m K a} (hτ : IsBand τ)
    (hσ : IsConfig (forgetBand τ)) (hh : IsFullPush (forgetBand τ) h) :
    pushBand τ h = pushLift (forgetBand τ) h hk hσ hh := by
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ Prod.ext rfl ?_
  obtain ⟨c, hfull, hc⟩ := hh.width
  obtain ⟨q, hq, rfl⟩ := (total_pushBand τ h).subset hp
  let q' : τ.family.total := ⟨q, hq⟩
  refine (congrArg Prod.snd (value_pushBand τ h q' hp)).trans (funext fun y ↦ ?_)
  show min ((value τ q').2 y) (max (1 - |h.toFun q.2 (q.1.1 (n + 2))|) 0) =
    belowWeight (pushField (forgetBand τ) h) ⟨_, hp'⟩ y
  have hr : coordPart n (pushPoint h q).1.1 0 = h.toFun q.2 (q.1.1 (n + 2)) := by
    simp [coordPart, pushPoint]
  by_cases hout : k < codim (value τ q').1 ∨ 1 ≤ |h.toFun q.2 (q.1.1 (n + 2))|
  · have hz : belowWeight (pushField (forgetBand τ) h) ⟨_, hp'⟩ = 0 := by
      refine belowWeight_eq_zero (hout.imp ?_ ?_)
      · intro h'
        rw [value_pushField (forgetBand τ) h q' hp']
        exact h'
      · intro h'
        rw [hr]
        exact h'
    rw [hz]
    rcases hout with hcod | hbig
    · rw [hτ.off q' (Or.inl hcod)]
      exact min_eq_left (le_max_right _ _)
    · rw [max_eq_right (by linarith)]
      exact min_eq_right (hτ.weight_nonneg q' y)
  simp only [not_or, not_lt, not_le] at hout
  have hle := abs_le_abs_toFun hh.le_toFun q.2 (q.1.1 (n + 2))
  have hrc : |coordPart n q.1.1 0| < c := lt_of_not_ge fun hge ↦ by
    have := hfull q.2 _ hge
    rw [h.toFun_abs] at this
    exact absurd (show 1 < |h.toFun q.2 (q.1.1 (n + 2))| from this) (not_lt.2 hout.2.le)
  obtain ⟨hT, x, hx, -⟩ :=
    hσ.exists_collarProduct hk hc q' hout.1 hrc
  rw [hτ.weight_eq_bandWeight hσ hk hc q' hout.1 (hle.trans_lt hout.2) hrc hx]
  obtain ⟨q₀, hq₀, -, -, hb⟩ :=
    exists_of_mem_pushField (⟨_, hp'⟩ : (pushField (forgetBand τ) h).family.total)
  have e₀ : q₀.1 = q := (h.move (n := n) (pushCoord (forgetBand τ))).homeo.injective
    ((apply_move_pushCoord (forgetBand τ) h q₀.1).trans
      (hq₀.symm.trans (apply_move_pushCoord (forgetBand τ) h q).symm))
  have hm : belowPoint k (pushPoint h q) ∈ (pushField (forgetBand τ) h).family.total := by
    rw [hb, e₀, total_pushField]
    exact ⟨_, hT, pushPoint_belowPoint h q⟩
  rw [belowWeight_eq (σ := pushField (forgetBand τ) h) (p := ⟨_, hp'⟩)
    (by rw [value_pushField (forgetBand τ) h q' hp']; exact hout.1) (h := hm)
    (x := x) ?_, hr]
  · by_cases hy : y = x
    · subst hy
      rw [bandWeight, bandWeight, indicator_of_mem (mem_singleton _),
        indicator_of_mem (mem_singleton _)]
      refine min_eq_right (max_le_max ?_ le_rfl)
      simp only [q', coordPart, Nat.add_zero]
      linarith
    · rw [bandWeight, bandWeight, indicator_of_notMem (mt mem_singleton_iff.1 hy),
        indicator_of_notMem (mt mem_singleton_iff.1 hy)]
      exact min_eq_left (le_max_right _ _)
  · have hm' : pushPoint h (belowPoint k q) ∈ (pushField (forgetBand τ) h).family.total := by
      rw [total_pushField]
      exact ⟨_, hT, rfl⟩
    rw [show (⟨_, hm⟩ : (pushField (forgetBand τ) h).family.total) = ⟨_, hm'⟩ from
      Subtype.ext ((hb.trans (congrArg (belowPoint k) e₀)).trans (pushPoint_belowPoint h q).symm),
      value_pushField (forgetBand τ) h ⟨_, hT⟩ hm']
    exact hx

/-- Pushed bands are the band of the labels below as soon as the members have the fixed band. -/
theorem pushBand_eq_pushLift_of_members (hk : k + 1 ≤ n)
    {τ : StructuredFamily (fieldStructure (bandType X)) m K a} (hτ : ∀ s, IsBand (atParam τ s))
    (hσ : IsConfig (forgetBand τ)) (hh : IsFullPush (forgetBand τ) h) :
    pushBand τ h = pushLift (forgetBand τ) h hk hσ hh :=
  CobordismProgram.Collar.eq_of_atParam_eq fun s ↦
    (pullField_pushBand τ h _).trans <|
      (pushBand_eq_pushLift hk (hτ s)
        (IsConfig.of_restriction (isPartRestriction_pullField (forgetBand τ) _) hσ)
        (hh.pull _)).trans
        (pullField_pushLift hk hσ hh _
          (IsConfig.of_restriction (isPartRestriction_pullField (forgetBand τ) _) hσ)).symm

end CobordismSingularities.Excision
