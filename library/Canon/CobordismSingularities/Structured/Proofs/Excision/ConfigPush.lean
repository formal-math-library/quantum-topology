import Canon.CobordismSingularities.Structured.Proofs.Excision.PushValue

/-!
# Moving the top radial coordinate of structured configurations

An odd move of the line which is the identity near `0` moves the top radial coordinate in all
doubles of a structured configuration, stretches the vectors of the representatives by its speed
and keeps their walls.  The result is a configuration: the products with the links of lower
codimensions commute with the move, and near the deepest stratum nothing is moved.

## Main definitions

* `CobordismSingularities.Structured.Excision.pushEntry h`: folded points with values, moved.
* `CobordismSingularities.Structured.Excision.pushField σ h`: the moved family.

## Main results

* `CobordismSingularities.Structured.Excision.strata_pushField`: the folded points are the moved
  ones.
* `CobordismSingularities.Structured.Excision.IsConfig.pushField`: configurations are kept.
* `CobordismSingularities.Structured.Excision.pullField_pushField`, `pushField_eq_self`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Generic (IsChartBound exists_isChartBound)
open CobordismLow.DimensionOne (pullField pullPoint pullFamily)
open CobordismSingularities.Excision (coordPart fold liftVector IsStandIn RadialMove pushPoint
  pushVector isStandIn_congr pushPoint_apply_of_ne)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k m : ℕ} {X : ConfigShape n (k + 1)} {K : Fin n → ℕ} {a b : SimplexCategory}

/-- A folded point with a value, its top radial coordinate moved. -/
def pushEntry {l : ℕ} (h : RadialMove (Canon.TopologicalSimplex l))
    (z : Point n l × ConfigValue X) : Point n l × ConfigValue X :=
  (((Function.update z.1.1.1 0 (h.toFun z.1.2 (z.1.1.1 0)), z.1.1.2), z.1.2),
    pushValue (h.speed z.1.2 (z.1.1.1 0)) z.2)

/-- Where the coordinate is fixed and the speed is `1`, an entry is not moved. -/
theorem pushEntry_eq_self {l : ℕ} {h : RadialMove (Canon.TopologicalSimplex l)}
    {z : Point n l × ConfigValue X} (h₁ : h.toFun z.1.2 (z.1.1.1 0) = z.1.1.1 0)
    (h₂ : h.speed z.1.2 (z.1.1.1 0) = 1) : pushEntry h z = z := by
  simp [pushEntry, h₁, h₂, pushValue_one]

section Family

variable (σ : StructuredFamily (fieldStructure (configType X)) m K a)
  (h : RadialMove (Canon.TopologicalSimplex a.len))

/-- Some number of coordinates beyond the top radial of the doubles suffices for a family. -/
theorem exists_chartBound : ∃ N, n + 2 < N ∧ IsChartBound σ.family N := by
  obtain ⟨N, hN⟩ := σ.family.isBordismFamily_total.exists_chart_le
  choose M hM using fun β ↦ (σ.family.isBordismFamily β).exists_chart_le
  have h₀ : N ≤ N + (n + 3) + Finset.univ.sup M := by omega
  exact ⟨N + (n + 3) + Finset.univ.sup M, by omega, (hN _ h₀).1,
    fun β ↦ ((hM β) _ ((Finset.le_sup (Finset.mem_univ β)).trans (Nat.le_add_left _ _))).2,
    (hN _ h₀).2⟩

/-- The coordinate moved, among the first ones. -/
def pushCoord : Fin (exists_chartBound σ).choose :=
  ⟨n + 2, (exists_chartBound σ).choose_spec.1⟩

/-- The move fits the family: no time changes. -/
theorem fits_move : (h.move (pushCoord σ)).Fits σ.family where
  exists_support := ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ Or.inl rfl⟩
  submersive β p hp i j hj := by
    intro w
    rw [h.apply_move] at hj
    obtain ⟨e, he, hw⟩ := (σ.family.isBordismFamily β).submersive p hp i j hj w
    refine ⟨_, Submodule.mem_map_of_mem he, fun q hq ↦ ?_⟩
    show ((h.move (pushCoord σ)).tangentMap p e).2 q = w q
    rw [h.tangentMap_move]
    exact hw q hq
  chart := (exists_chartBound σ).choose_spec.2

/-- The moved point by the move. -/
theorem apply_move_pushCoord (p : Point n a.len) :
    (h.move (pushCoord σ)).apply p = pushPoint h p :=
  h.apply_move _ p

/-- A configuration with the top radial moved and the frames stretched. -/
def pushField : StructuredFamily (fieldStructure (configType X)) m K a :=
  ⟨(fits_move σ h).moveFamily, ({
    value := fun p ↦
      let q := (fits_move σ h).oldPoint p
      pushValue (h.speed q.1.2 (q.1.1.1 (n + 2))) (value σ q)
    continuous_value := by
      have ho : Continuous (fits_move σ h).oldPoint :=
        ((h.move (pushCoord σ)).homeo.symm.continuous.comp continuous_subtype_val).subtype_mk _
      have hv := (σ.str : TangentField _ σ.family.total).continuous_value.comp ho
      have hs : Continuous fun p : (fits_move σ h).moveFamily.total ↦
          h.speed ((fits_move σ h).oldPoint p).1.2
            (((fits_move σ h).oldPoint p).1.1.1 (n + 2)) :=
        h.continuous_speed.comp
          ((((continuous_apply (n + 2)).comp continuous_fst).comp
            (continuous_fst.comp (continuous_subtype_val.comp ho))).prodMk
              (continuous_snd.comp (continuous_subtype_val.comp ho)))
      exact continuous_pushValue.comp (hs.prodMk hv)
    isAdmissible := fun _ ↦ trivial } : TangentField _ (fits_move σ h).moveFamily.total)⟩

/-- The parts are the moved parts. -/
theorem part_pushField (β : Fin m) :
    (pushField σ h).family.part β = pushPoint h '' σ.family.part β :=
  image_congr fun p _ ↦ apply_move_pushCoord σ h p

/-- The points are the moved points. -/
theorem total_pushField : (pushField σ h).family.total = pushPoint h '' σ.family.total := by
  rw [show (pushField σ h).family.total = _ from (fits_move σ h).total_moveFamily]
  exact image_congr fun p _ ↦ apply_move_pushCoord σ h p

/-- The value at a moved point. -/
theorem value_pushField (p : σ.family.total)
    (hp : pushPoint h p.1 ∈ (pushField σ h).family.total) :
    value (pushField σ h) ⟨pushPoint h p.1, hp⟩ =
      pushValue (h.speed p.1.2 (p.1.1.1 (n + 2))) (value σ p) := by
  have hq : (fits_move σ h).oldPoint ⟨pushPoint h p.1, hp⟩ = p :=
    Subtype.ext ((h.move (pushCoord σ)).homeo.symm_apply_eq.2 (apply_move_pushCoord σ h p.1).symm)
  exact congrArg (fun q : σ.family.total ↦
    pushValue (h.speed q.1.2 (q.1.1.1 (n + 2))) (value σ q)) hq

/-- Folding commutes with the move. -/
theorem foldedCoord_pushPoint (p : Point n a.len) (c : ℝ) (v : ConfigValue X) :
    foldedCoord (pushPoint h p).1.1 (pushValue c v) =
      Function.update (foldedCoord p.1.1 v) 0 (h.toFun p.2 (foldedCoord p.1.1 v 0)) := by
  funext q
  by_cases hq : q = 0
  · subst hq
    simp only [foldedCoord, fold, coordPart, pushPoint, codim_pushValue, Function.update_self,
      Nat.add_zero]
    split_ifs
    · exact (h.toFun_abs _ _).symm
    · rfl
  · simp [foldedCoord, fold, coordPart, pushPoint, codim_pushValue, hq]

/-- The speed at a folded point. -/
theorem speed_foldedCoord (p : Point n a.len) (v : ConfigValue X) :
    h.speed p.2 (foldedCoord p.1.1 v 0) = h.speed p.2 (p.1.1 (n + 2)) := by
  simp only [foldedCoord, fold, coordPart, Nat.add_zero]
  split_ifs
  exacts [h.speed_abs _ _, rfl]

/-- A moved folded point is the folded moved point. -/
theorem pushEntry_foldedCoord (p : Point n a.len) (v : ConfigValue X) :
    pushEntry h (((foldedCoord p.1.1 v, p.1.2), p.2), v) =
      (((foldedCoord (pushPoint h p).1.1 (pushValue (h.speed p.2 (p.1.1 (n + 2))) v), p.1.2), p.2),
        pushValue (h.speed p.2 (p.1.1 (n + 2))) v) := by
  rw [foldedCoord_pushPoint, pushEntry]
  dsimp only
  rw [speed_foldedCoord]

/-- **The folded points of the moved family are the moved ones.** -/
theorem strata_pushField (β : Fin m) :
    strata (pushField σ h) β = pushEntry h '' strata σ β := by
  ext z
  constructor
  · rintro ⟨p', hp', rfl⟩
    obtain ⟨p, hp, rfl⟩ := (part_pushField σ h β).subset hp'
    refine ⟨_, ⟨p, hp, rfl⟩, (pushEntry_foldedCoord h p _).trans ?_⟩
    exact congrArg (fun v : ConfigValue X ↦
        ((((foldedCoord (pushPoint h p).1.1 v, p.1.2), p.2), v) : Point n a.len × ConfigValue X))
      (value_pushField σ h ⟨p, σ.family.mem_total_of_mem_part hp⟩ _).symm
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp' : pushPoint h p ∈ (pushField σ h).family.part β :=
      (part_pushField σ h β).symm ▸ mem_image_of_mem _ hp
    refine ⟨_, hp', (pushEntry_foldedCoord h p _).trans ?_⟩
    exact congrArg (fun v : ConfigValue X ↦
        ((((foldedCoord (pushPoint h p).1.1 v, p.1.2), p.2), v) : Point n a.len × ConfigValue X))
      (value_pushField σ h ⟨p, σ.family.mem_total_of_mem_part hp⟩ _).symm

variable {σ h}

/-- **The top collar below a fixed width survives the move.** Over a time and parameter where
the move fixes the line up to `δ`, a top collar of width `c` gives one of width `min c δ`. -/
theorem IsConfig.collar_pushField (hσ : IsConfig σ) (β : Fin m) {c δ : ℝ} (hδ : 0 < δ)
    {z : Point n a.len × ConfigValue X} (hfix : ∀ r, |r| ≤ δ → h.shift (r, z.1.2) = 0)
    (hiff : ∀ z' : Point n a.len × ConfigValue X, timeParam z'.1 = timeParam z.1 →
      codim z'.2 ≤ k → z'.1.1.1 0 < c →
        (z' ∈ strata σ β ↔ z' ∈ coneSet (Fin.last k) (strata σ β)))
    (hzi : codim z.2 ≤ k) (hzc : z.1.1.1 0 < min c δ) :
    z ∈ strata (Excision.pushField σ h) β ↔
      z ∈ coneSet (Fin.last k) (strata (Excision.pushField σ h) β) := by
  have hfixed : ∀ z' : Point n a.len × ConfigValue X, z'.1.2 = z.1.2 → |z'.1.1.1 0| < δ →
      pushEntry h z' = z' := fun z' hs hz ↦ by
    rw [← hs] at hfix
    exact pushEntry_eq_self (by simp [RadialMove.toFun, hfix _ hz.le])
      (h.speed_eq_one_of_fixed _ hfix hz)
  have htop : ∀ zS ∈ strata σ β, codim zS.2 = k + 1 → zS.1.1.1 0 = 0 := by
    rintro _ ⟨p, hp, rfl⟩ hc
    have hs := (hσ β).support ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp 0
    replace hc : codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) = k + 1 := hc
    simp only [foldedCoord, fold]
    rw [if_neg (by omega)]
    refine hs fun hmem ↦ ?_
    rw [hc] at hmem
    rcases hmem with hmem | hmem <;> omega
  have hnonneg : ∀ z ∈ strata σ β, codim z.2 ≤ k → 0 ≤ z.1.1.1 0 := by
    rintro _ ⟨p, hp, rfl⟩ hc
    replace hc : codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) ≤ k := hc
    simp only [foldedCoord, fold]
    rw [if_pos (by omega)]
    exact abs_nonneg _
  rw [strata_pushField]
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    have h₀ := hnonneg z₀ hz₀ hzi
    have hlt : z₀.1.1.1 0 < δ := by
      by_contra hle
      have := (h.strictMono_toFun z₀.1.2).monotone (not_lt.1 hle)
      rw [show h.toFun z₀.1.2 δ = δ from
        (congrArg (δ + ·) (hfix δ (abs_of_pos hδ).le)).trans (add_zero δ)] at this
      simp [pushEntry] at hzc
      linarith [hzc.2]
    have he := hfixed z₀ rfl (by rwa [abs_of_nonneg h₀])
    rw [he] at hzc ⊢
    obtain ⟨_, ⟨zS, hS, R, hR, a', ha', rfl⟩, j, e, r, hE, pt, r', hover, h₁, h₂⟩ :=
      (hiff z₀ (by rw [he]) hzi (hzc.trans_le (min_le_left _ _))).1 hz₀
    have h0 := htop zS hS (by rw [hR]; rfl)
    refine ⟨_, ⟨zS, ⟨zS, hS, hfixed zS ?_ (by simpa [h0] using hδ)⟩, R, hR, a', ha', rfl⟩,
      j, e, r, hE, pt, r', hover, h₁, h₂⟩
    rw [he]
    exact (congrArg Prod.snd h₁).symm
  · rintro ⟨_, ⟨_, ⟨zS, hS, rfl⟩, R, hR, a', ha', rfl⟩, j, e, r, hE, pt, r', hover, h₁, h₂⟩
    have h0 := htop zS hS
      ((codim_pushValue _ _).symm.trans ((congrArg codim hR).trans rfl))
    have he : pushEntry h zS = zS :=
      hfixed zS (congrArg Prod.snd h₁).symm (by simpa [h0] using hδ)
    rw [he] at h₁ hR
    have hcone : z ∈ coneSet (Fin.last k) (strata σ β) :=
      ⟨_, ⟨zS, hS, R, hR, a', ha', rfl⟩, j, e, r, hE, pt, r', hover, h₁, h₂⟩
    have hz := (hiff z rfl hzi (hzc.trans_le (min_le_left _ _))).2 hcone
    exact ⟨z, hz, hfixed z rfl (by
      rw [abs_of_nonneg (hnonneg z hz hzi)]
      exact hzc.trans_le (min_le_right _ _))⟩

/-- The walls over the points of the strata avoid the top radial coordinate. -/
theorem IsConfig.offsetsVanish_of_mem_strata (hσ : IsConfig σ) (β : Fin m) {i : Fin (k + 1)} :
    ∀ z ∈ strata σ β, ∀ R : StratumRep X i.succ, z.2 = mkValue i.succ R → OffsetsVanish R := by
  rintro _ ⟨p, hp, rfl⟩ R hR
  exact ((hσ β).walls ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp i R hR).1.offsetsVanish

/-- **Configurations are kept by moves of the top radial.** -/
theorem IsConfig.pushField (hk : k + 1 ≤ n) (hσ : IsConfig σ) (h) :
    IsConfig (pushField σ h) := fun β ↦ by
  have hcodim : ∀ v : ConfigValue X, codim v ≤ n := fun v ↦
    (Nat.le_of_lt_succ v.1.isLt).trans hk
  have hpart : ∀ p : (Excision.pushField σ h).family.total,
      p.1 ∈ (Excision.pushField σ h).family.part β →
      ∃ q : σ.family.total, q.1 ∈ σ.family.part β ∧ p.1 = pushPoint h q.1 ∧
        value (Excision.pushField σ h) p =
          pushValue (h.speed q.1.2 (q.1.1.1 (n + 2))) (value σ q) := by
    rintro ⟨p', hp'⟩ hβ
    obtain ⟨q, hq, rfl⟩ := (part_pushField σ h β).subset hβ
    exact ⟨⟨q, σ.family.mem_total_of_mem_part hq⟩, hq, rfl,
      value_pushField σ h ⟨q, σ.family.mem_total_of_mem_part hq⟩ _⟩
  refine ⟨fun p hp ↦ ?_, fun p hp y hy hfold ↦ ?_, fun p hp q hq ↦ ?_,
    fun p hp hpos j r hr ↦ ?_, fun p hp i r hr ↦ ?_, fun i j ↦ ?_, fun i i' q₀ hq₀ ↦ ?_,
    fun i q₀ hq₀ ↦ ?_⟩
  · obtain ⟨q, hq, hpq, hv⟩ := hpart p hp
    rw [hv, hpq]
    exact isStandIn_congr (hcodim _) ((hσ β).standIn q hq) fun r hr ↦
      pushPoint_apply_of_ne hr.ne
  · obtain ⟨q, hq, hpq, hv⟩ := hpart p hp
    rw [hv] at hy hfold ⊢
    replace hy : IsStandIn n (codim (value σ q)) y := hy
    rw [hpq] at hfold ⊢
    replace hfold : foldedCoord y (value σ q) = foldedCoord (pushPoint h q.1).1.1 (value σ q) :=
      hfold
    obtain ⟨r₀, hr₀, hs₀, hg⟩ : ∃ r₀, h.toFun q.1.2 r₀ = y (n + 2) ∧
        h.speed q.1.2 r₀ = h.speed q.1.2 (q.1.1.1 (n + 2)) ∧
        (if 0 < k + 1 - codim (value σ q) then |r₀| else r₀) =
          if 0 < k + 1 - codim (value σ q) then |q.1.1.1 (n + 2)| else q.1.1.1 (n + 2) := by
      have e := congrFun hfold 0
      simp only [foldedCoord, fold, coordPart, pushPoint, Nat.add_zero,
        Function.update_self] at e
      split_ifs at e ⊢ with hc
      · rcases abs_eq_abs.1 e with e | e
        · exact ⟨_, e.symm, rfl, rfl⟩
        · exact ⟨-(q.1.1.1 (n + 2)), by rw [h.toFun_neg, e], h.speed_neg _ _, abs_neg _⟩
      · exact ⟨_, e.symm, rfl, rfl⟩
    obtain ⟨hmem, hval⟩ := (hσ β).invariant q hq (Function.update y (n + 2) r₀)
      (isStandIn_congr (hcodim _) hy fun r hr ↦ Function.update_of_ne hr.ne _ _) (by
        funext r
        by_cases hr : r = 0
        · subst hr
          simpa [foldedCoord, fold, coordPart] using hg
        · have e := congrFun hfold r
          simpa [foldedCoord, fold, coordPart, pushPoint, hr] using e)
    have hy' : pushPoint h (((Function.update y (n + 2) r₀), q.1.1.2), q.1.2) =
        (((y, q.1.1.2), q.1.2) : Point n a.len) := by
      simp only [pushPoint, Function.update_self, hr₀, Function.update_idem,
        Function.update_eq_self]
    have hp' : ((y, q.1.1.2), q.1.2) ∈ (Excision.pushField σ h).family.part β := by
      rw [part_pushField]
      exact ⟨_, hmem, hy'⟩
    let w : σ.family.total := ⟨_, σ.family.mem_total_of_mem_part hmem⟩
    have hw : pushPoint h w.1 ∈ (Excision.pushField σ h).family.total :=
      hy'.symm ▸ (Excision.pushField σ h).family.mem_total_of_mem_part hp'
    refine ⟨hp', (congrArg (value (Excision.pushField σ h))
      (Subtype.ext hy'.symm : _ = ⟨pushPoint h w.1, hw⟩)).trans
      ((value_pushField σ h w hw).trans ?_)⟩
    exact (congrArg (fun c ↦ pushValue c _) (by simp [w, hs₀])).trans
      (congrArg (pushValue _) hval)
  · obtain ⟨q', hq', hpq, hv⟩ := hpart p hp
    rw [hv] at hq
    rw [hpq]
    have h₀ := (hσ β).support q' hq' q hq
    by_cases hq0 : q = 0
    · subst hq0
      simp only [coordPart, Nat.add_zero] at h₀ ⊢
      simp [pushPoint, h₀, h.toFun_zero]
    · simp only [coordPart] at h₀ ⊢
      rw [pushPoint_apply_of_ne (by omega)]
      exact h₀
  · obtain ⟨q, hq, hpq, hv⟩ := hpart p hp
    rw [hv] at hpos
    rw [hpq] at hpos ⊢
    have hc : h.speed q.1.2 (q.1.1.1 (n + 2)) ≠ 0 := (h.speed_pos _ _).ne'
    rw [hv] at hr
    generalize hcdef : h.speed q.1.2 (q.1.1.1 (n + 2)) = c at hc hpos hr ⊢
    obtain ⟨hli, hd, hwalls⟩ := (hσ β).frame q hq (fun r hr ↦ by
      have h' := hpos r hr
      by_cases hr0 : r = 0
      · subst hr0
        simp only [coordPart, Nat.add_zero, pushPoint, Function.update_self] at h'
        rw [← h.toFun_zero q.1.2] at h'
        simpa [coordPart] using (h.strictMono_toFun _).le_iff_le.1 h'
      · simpa [coordPart, pushPoint, hr0] using h') j _ (exists_rep_of_pushValue hc hr)
    have hrec : ∀ d, r.vec d = pushVector c ((pushRep c⁻¹ r).vec d) := fun d ↦ by
      show _ = pushVector c (pushVector c⁻¹ (r.vec d))
      rw [pushVector_pushVector, mul_inv_cancel₀ hc, pushVector_one]
    refine ⟨?_, fun d ↦ ⟨?_, fun h' ↦ ?_⟩, hwalls⟩
    · simp only [hrec]
      exact hli.map' (pushVectorₗ c) (LinearMap.ker_eq_bot.2 (injective_pushVectorₗ hc))
    · have hT := (h.move (pushCoord σ)).map_verticalTangent (fits_move σ h).chart.zero
        (fits_move σ h).chart.total q.2
      rw [apply_move_pushCoord, ← (fits_move σ h).total_moveFamily] at hT
      refine hT.le ⟨_, (hd d).1, ?_⟩
      show (h.move (pushCoord σ)).tangentMap q.1 (liftVector _) = _
      rw [h.tangentMap_move, hrec d]
      refine Prod.ext (funext fun t ↦ ?_) rfl
      show Function.update (liftVector ((pushRep c⁻¹ r).vec d)).1 (n + 2)
        (h.speed q.1.2 (q.1.1.1 (n + 2)) *
          (liftVector ((pushRep c⁻¹ r).vec d)).1 (n + 2)) t = _
      by_cases ht : t = n + 2
      · subst ht
        simp [liftVector, pushVector, hcdef]
      · by_cases ht' : t < n + 2
        · simp [liftVector, ht, ht']
        · simp [liftVector, pushVector, ht, ht', show t - (n + 2) ≠ 0 by omega]
    · rw [hrec d, (hd d).2 h']
      simp [pushVector]
  · obtain ⟨q, hq, -, hv⟩ := hpart p hp
    have hw := (hσ β).walls q hq i _
      (exists_rep_of_pushValue (h.speed_pos _ _).ne' (hv.symm.trans hr))
    exact ⟨hw.1.congr rfl rfl, hw.2⟩
  · refine ((hσ β).regular_walls i j).comap (h.move (pushCoord σ)).homeo.symm.continuous ?_
    rintro w ⟨hp, r, hr, hf, hw⟩
    obtain ⟨q, hq, hpq, hv⟩ :=
      hpart ⟨_, (Excision.pushField σ h).family.mem_total_of_mem_part hp⟩ hp
    rw [(h.move (pushCoord σ)).homeo.symm_apply_eq.2
      (hpq.trans (apply_move_pushCoord σ h q.1).symm)]
    exact ⟨hq, _, exists_rep_of_pushValue (h.speed_pos _ _).ne' (hv.symm.trans hr), hf, hw⟩
  · obtain ⟨O, hO, hmemO, c, hc, htr⟩ := (hσ β).translated i i' q₀ hq₀
    refine ⟨O, hO, hmemO, c, hc, fun p hp hpO r hr ↦ ?_⟩
    obtain ⟨q, hq, hpq, hv⟩ := hpart p hp
    rw [hpq] at hpO
    have hw := htr q hq hpO _ (exists_rep_of_pushValue (h.speed_pos _ _).ne' (hv.symm.trans hr))
    exact hw
  · obtain ⟨O, hO, hmemO, c, hc, hiff⟩ := (hσ β).collar i q₀ hq₀
    rw [strata_pushField]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
    · have hne : radialCoord (k + 1) i ≠ 0 := by unfold radialCoord; omega
      have hoff := hσ.offsetsVanish_of_mem_strata β (i := i)
      refine ⟨O, hO, hmemO, c, hc, fun z hzO hzi hzc ↦ ⟨?_, fun hz ↦ ?_⟩⟩
      · rintro ⟨z₀, hz₀, rfl⟩
        have hcone : z₀ ∈ coneSet i (strata σ β) :=
          (hiff z₀ hzO hzi (by simpa [pushEntry, hne] using hzc)).1 hz₀
        exact push_mem_coneSet (S' := pushEntry h '' strata σ β) hi (fun r s ↦ h.toFun s r)
          (fun r s ↦ h.speed s r) hoff (fun zS hS ↦ ⟨zS, hS, rfl⟩) hcone
      · let f := fun (r : ℝ) (s : Canon.TopologicalSimplex a.len) ↦
          Function.invFun (h.toFun s) r
        let g := fun (r : ℝ) (s : Canon.TopologicalSimplex a.len) ↦ (h.speed s (f r s))⁻¹
        have hoff' : ∀ z₁ ∈ pushEntry h '' strata σ β, ∀ R : StratumRep X i.succ,
            z₁.2 = mkValue i.succ R → OffsetsVanish R := by
          rintro _ ⟨z₁, hz₁, rfl⟩ R hR
          have hoff₁ := hoff z₁ hz₁ _ (exists_rep_of_pushValue (h.speed_pos _ _).ne' hR)
          exact hoff₁
        have hcone := push_mem_coneSet (S' := strata σ β) hi f g hoff' (by
          rintro _ ⟨z₀, hz₀, rfl⟩
          have hinv : ∀ r s, f (h.toFun s r) s = r := fun r s ↦
            Function.leftInverse_invFun (h.strictMono_toFun s).injective r
          convert hz₀ using 1
          simp [pushEntry, g, hinv, pushValue_pushValue,
            inv_mul_cancel₀ (show h.speed z₀.1.2 (z₀.1.1.1 0) ≠ 0 from (h.speed_pos _ _).ne'),
            pushValue_one]) hz
        obtain ⟨_, ⟨_, ⟨zS₀, hS₀, rfl⟩, R, hR, a', -, rfl⟩, j, e, r, -, pt, r', hover, h₁, -⟩ := hz
        have hpt : pt 0 = 0 :=
          (hoff' _ ⟨zS₀, hS₀, rfl⟩ R hR _ _ hover.offset).1
        have h0 : z.1.1.1 0 = h.toFun z.1.2 (zS₀.1.1.1 0) := by
          rw [h₁]
          simp [pushEntry, hpt, hne.symm]
        have hf : h.toFun z.1.2 (f (z.1.1.1 0) z.1.2) = z.1.1.1 0 :=
          Function.invFun_eq ⟨_, h0.symm⟩
        let w : Point n a.len × ConfigValue X :=
          (((Function.update z.1.1.1 0 (f (z.1.1.1 0) z.1.2), z.1.1.2), z.1.2),
            pushValue (g (z.1.1.1 0) z.1.2) z.2)
        refine ⟨w, (hiff w hzO hzi (by simpa [w, hne] using hzc)).2 hcone, ?_⟩
        simp [w, pushEntry, g, hf, pushValue_pushValue,
          mul_inv_cancel₀ (show h.speed z.1.2 (f (z.1.1.1 0) z.1.2) ≠ 0 from (h.speed_pos _ _).ne'),
          pushValue_one]
    · obtain rfl : i = Fin.last k := Fin.ext hi
      have hrad : radialCoord (k + 1) k = 0 := Nat.sub_self _
      obtain ⟨δ, hδ, hev⟩ := h.exists_fixed q₀.2
      obtain ⟨V, hV, hVo, hVm⟩ := eventually_nhds_iff.1 hev
      refine ⟨O ∩ Prod.snd ⁻¹' V, hO.inter (hVo.preimage continuous_snd), ⟨hmemO, hVm⟩,
        min c δ, lt_min hc hδ, fun z hzO hzi hzc ↦ ?_⟩
      rw [← strata_pushField]
      refine hσ.collar_pushField (c := c) β hδ (hV _ hzO.2) (fun z' hz' hzi' hzc' ↦ ?_) hzi ?_
      · exact hiff z' (by rw [hz']; exact hzO.1) hzi' (by simpa [hrad] using hzc')
      · simpa [hrad] using hzc

variable (σ h)

/-- A pullback of a moved family is the moved pullback. -/
theorem pullField_pushField
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    pullField u (pushField σ h) = pushField (pullField u σ) (h.pull u) := by
  have hfam : (pullField u (pushField σ h)).1 = (pushField (pullField u σ) (h.pull u)).1 := by
    refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
    show (p.1, u p.2) ∈ (pushField σ h).family.part β ↔
      p ∈ (pushField (pullField u σ) (h.pull u)).family.part β
    rw [part_pushField, part_pushField]
    constructor
    · rintro ⟨q, hq, he⟩
      refine ⟨(q.1, p.2), ?_, ?_⟩
      · show (q.1, u p.2) ∈ σ.family.part β
        rwa [show (q.1, u p.2) = q from Prod.ext rfl (congrArg Prod.snd he).symm]
      · refine Prod.ext ?_ rfl
        rw [← congrArg Prod.fst he]
        have hs : q.2 = u p.2 := congrArg Prod.snd he
        simp [pushPoint, RadialMove.toFun, RadialMove.pull, hs]
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, u q.2), hq, rfl⟩
  refine StructuredFamily.eq_of_value_eq hfam fun p hp hp' ↦ ?_
  obtain ⟨q, hq, rfl⟩ := (total_pushField (pullField u σ) (h.pull u)).subset hp'
  have e := value_pushField (pullField u σ) (h.pull u) ⟨q, hq⟩ hp'
  have e' := value_pushField σ h (pullPoint u σ.1 ⟨q, hq⟩)
    (pullPoint u (pushField σ h).1 ⟨_, hp⟩).2
  exact e'.trans e.symm

/-- A move of the line without shift does nothing. -/
theorem pushField_eq_self (h₀ : ∀ q, h.shift q = 0) : pushField σ h = σ := by
  have hfix : ∀ p : Point n a.len, pushPoint h p = p := fun p ↦ by
    simp [pushPoint, RadialMove.toFun, h₀]
  have hfam : (pushField σ h).1 = σ.1 := BordismFamily.ext rfl (funext fun β ↦ by
    show (pushField σ h).family.part β = σ.family.part β
    rw [part_pushField, funext hfix, image_id'])
  refine StructuredFamily.eq_of_value_eq hfam fun p hp hp' ↦ ?_
  have hp'' : pushPoint h p ∈ (pushField σ h).family.total := (hfix p).symm ▸ hp
  have e := value_pushField σ h ⟨p, hp'⟩ hp''
  have hs : h.speed p.2 (p.1.1 (n + 2)) = 1 :=
    h.speed_eq_one_of_fixed _ (δ := |p.1.1 (n + 2)| + 1) (fun r _ ↦ h₀ _) (lt_add_one _)
  have e' := e.trans ((congrArg (fun c ↦ pushValue c _) hs).trans (pushValue_one _))
  refine Eq.trans ?_ e'
  exact congrArg (value (pushField σ h)) (Subtype.ext (hfix p).symm)

end Family

end CobordismSingularities.Structured.Excision
