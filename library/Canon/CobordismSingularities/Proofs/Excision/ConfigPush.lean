import Canon.CobordismSingularities.Proofs.Excision.Config
import Canon.CobordismSingularities.Proofs.Excision.RadialPush
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# Moving the top radial coordinate of configurations

An odd move of the line which is the identity near `0` moves the radial coordinate of the
greatest codimension in all doubles of a configuration and stretches the frames by its speed.
The result is a configuration: the cones on the links in lower codimensions commute with the
move, and near the top stratum nothing is moved.

## Main definitions

* `CobordismSingularities.Excision.pushPoint h`, `pushValue c`, `pushEntry h`: points, values and
  folded points with values.
* `CobordismSingularities.Excision.pushField σ h`: the moved family.

## Main results

* `CobordismSingularities.Excision.strata_pushField`: the folded points are the moved ones.
* `CobordismSingularities.Excision.IsConfig.pushField`: configurations are kept.
* `CobordismSingularities.Excision.pullField_pushField`, `pushField_eq_self`.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Generic (IsChartBound exists_isChartBound)
open CobordismLow.DimensionOne (pullField pullPoint pullFamily)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k m : ℕ} {X : SingularityShape n (k + 1)} {K : Fin n → ℕ} {a b : SimplexCategory}

/-- A point of the space of configurations with the top radial coordinate of its double moved. -/
def pushPoint {l : ℕ} (h : RadialMove (Canon.TopologicalSimplex l)) (p : Point n l) : Point n l :=
  ((Function.update p.1.1 (n + 2) (h.toFun p.2 (p.1.1 (n + 2))), p.1.2), p.2)

/-- A vector of the double with the top radial component stretched. -/
def pushVector (c : ℝ) (e : Ambient n) : Ambient n :=
  (Function.update e.1 0 (c * e.1 0), e.2)

/-- A value with the top radial components of the frame stretched. -/
def pushValue (c : ℝ) (v : ConfigValue X) : ConfigValue X :=
  (v.1, fun d ↦ pushVector c (v.2 d))

/-- A folded point with a value, its top radial coordinate moved. -/
def pushEntry {l : ℕ} (h : RadialMove (Canon.TopologicalSimplex l))
    (z : Point n l × ConfigValue X) : Point n l × ConfigValue X :=
  (((Function.update z.1.1.1 0 (h.toFun z.1.2 (z.1.1.1 0)), z.1.1.2), z.1.2),
    pushValue (h.speed z.1.2 (z.1.1.1 0)) z.2)

/-- Stretching keeps the codimension. -/
theorem codim_pushValue (c : ℝ) (v : ConfigValue X) : codim (pushValue c v) = codim v := rfl

/-- Stretching by `1` does nothing. -/
theorem pushValue_one (v : ConfigValue X) : pushValue 1 v = v :=
  Prod.ext rfl (funext fun d ↦ Prod.ext (by simp [pushValue, pushVector]) rfl)

/-- Successive stretchings multiply. -/
theorem pushValue_pushValue (c c' : ℝ) (v : ConfigValue X) :
    pushValue c (pushValue c' v) = pushValue (c * c') v :=
  Prod.ext rfl (funext fun d ↦ Prod.ext (by simp [pushValue, pushVector, mul_assoc]) rfl)

/-- Where the coordinate is fixed and the speed is `1`, an entry is not moved. -/
theorem pushEntry_eq_self {l : ℕ} {h : RadialMove (Canon.TopologicalSimplex l)}
    {z : Point n l × ConfigValue X} (h₁ : h.toFun z.1.2 (z.1.1.1 0) = z.1.1.1 0)
    (h₂ : h.speed z.1.2 (z.1.1.1 0) = 1) : pushEntry h z = z := by
  simp [pushEntry, h₁, h₂, pushValue_one]

/-- A linear vector sum with the stretched components. -/
theorem pushVector_sum {N : ℕ} (c : ℝ) (u : ℕ → ℝ) (hu : u 0 = 0) (w : Fin N → ℝ)
    (f : Fin N → Ambient n) :
    pushVector c (u + ∑ q, w q • (f q).1, ∑ q, w q • (f q).2) =
      (u + ∑ q, w q • (pushVector c (f q)).1, ∑ q, w q • (pushVector c (f q)).2) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : j = 0
  · subst hj
    simp [pushVector, hu, Finset.mul_sum, mul_left_comm]
  · simp [pushVector, hj]

/-- Below the greatest codimension a cone does not use the coordinate of the top radial. -/
theorem single_add_linkEmb_zero {i : Fin (k + 1)} (hi : (i : ℕ) < k) (r : ℝ) (v : ℕ → ℝ) :
    ((Pi.single (radialCoord (k + 1) i) r : ℕ → ℝ) + linkEmb (k + 1) i v) 0 = 0 := by
  have h₀ : ∀ q, linkCoord (k + 1) i q ≠ 0 := fun q ↦ by
    simp only [linkCoord]
    split_ifs <;> omega
  have h₁ : (0 : ℕ) ≠ radialCoord (k + 1) i := by unfold radialCoord; omega
  simp [Pi.single_eq_of_ne h₁, linkEmb_eq_zero h₀]

/-- **Cones below the greatest codimension commute with changes of the top radial.** -/
theorem update_mem_coneSet {l : ℕ} {i : Fin (k + 1)} (hi : (i : ℕ) < k)
    (f g : ℝ → Canon.TopologicalSimplex l → ℝ) {S S' : Set (Point n l × ConfigValue X)}
    (hS : ∀ z ∈ S, ((((Function.update z.1.1.1 0 (f (z.1.1.1 0) z.1.2), z.1.1.2), z.1.2),
      pushValue (g (z.1.1.1 0) z.1.2) z.2) : Point n l × ConfigValue X) ∈ S')
    {z : Point n l × ConfigValue X} (hz : z ∈ coneSet i S) :
    ((((Function.update z.1.1.1 0 (f (z.1.1.1 0) z.1.2), z.1.1.2), z.1.2),
      pushValue (g (z.1.1.1 0) z.1.2) z.2) : Point n l × ConfigValue X) ∈ coneSet i S' := by
  obtain ⟨zS, hzS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩ := hz
  have hu := single_add_linkEmb_zero hi r zE.1.1.1
  have h0 : z.1.1.1 0 = zS.1.1.1 0 := by rw [h₁]; simpa using hu
  have hs : z.1.2 = zS.1.2 := by rw [h₁]
  refine ⟨_, hS zS hzS, x, hx, j, zE, hE, r, hr, ?_, h₂, fun d ↦ ?_⟩
  · simp only [h0, hs]
    rw [h₁]
    refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    by_cases hq : q = 0
    · subst hq
      simpa using hu
    · simp [hq]
  · split_ifs with hd
    · obtain ⟨zE', hE', hxE, hsnd, c, w, hlink, he⟩ := (dif_pos hd).mp (h₃ d)
      refine ⟨zE', hE', hxE, hsnd, c, w, hlink, ?_⟩
      show pushVector _ (z.2.2 d) = _
      rw [he, h0, hs]
      exact pushVector_sum _ _ (single_add_linkEmb_zero hi c zE'.1.2.1) _ _
    · show pushVector _ (z.2.2 d) = 0
      rw [(dif_neg hd).mp (h₃ d)]
      simp [pushVector]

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
      refine hv.fst.prodMk (continuous_pi fun d ↦ ?_)
      have hd := (continuous_apply d).comp hv.snd
      exact (hd.fst.update 0 (hs.mul ((continuous_apply 0).comp hd.fst))).prodMk hd.snd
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

/-- A moved point keeps the coordinates other than the top radial. -/
theorem pushPoint_apply_of_ne {p : Point n a.len} {q : ℕ} (hq : q ≠ n + 2) :
    (pushPoint h p).1.1 q = p.1.1 q :=
  Function.update_of_ne hq _ _

/-- A stand-in depends only on the first coordinates. -/
theorem isStandIn_congr {j : ℕ} (hj : j ≤ n) {y y' : ℕ → ℝ} (hy : IsStandIn n j y)
    (he : ∀ q, q < n + 2 → y' q = y q) : IsStandIn n j y' := by
  refine ⟨(he 0 (by omega)).trans hy.tag, ?_, fun q h₁ h₂ ↦ (he q h₂).trans (hy.rest q h₁ h₂)⟩
  rw [← hy.sphere]
  exact Finset.sum_congr rfl fun q hq ↦ by
    rw [he (q + 1) (by have := Finset.mem_range.1 hq; omega)]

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
    obtain ⟨zS, hS, x, hx, rest⟩ :=
      (hiff z₀ (by rw [he]) hzi (hzc.trans_le (min_le_left _ _))).1 hz₀
    have h0 := htop zS hS (by simp [codim, hx])
    obtain ⟨j, zE, hE, r, hr, h₁, h₂⟩ := rest
    refine ⟨zS, ⟨zS, hS, hfixed zS ?_ (by simpa [h0] using hδ)⟩, x, hx, j, zE, hE, r, hr, h₁, h₂⟩
    rw [he]
    exact (congrArg Prod.snd h₁).symm
  · rintro ⟨_, ⟨zS, hS, rfl⟩, x, hx, j, zE, hE, r, hr, h₁, h₂⟩
    have h0 := htop zS hS (by simpa [pushEntry, pushValue, codim] using congrArg (·.1.1) hx)
    have he : pushEntry h zS = zS :=
      hfixed zS (congrArg Prod.snd h₁).symm (by simpa [h0] using hδ)
    rw [he] at h₁ h₂ hx
    have hcone : z ∈ coneSet (Fin.last k) (strata σ β) :=
      ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h₂⟩
    have hz := (hiff z rfl hzi (hzc.trans_le (min_le_left _ _))).2 hcone
    exact ⟨z, hz, hfixed z rfl (by
      rw [abs_of_nonneg (hnonneg z hz hzi)]
      exact hzc.trans_le (min_le_right _ _))⟩

/-- **Configurations are kept by moves of the top radial.** -/
theorem IsConfig.pushField (hk : k + 1 ≤ n) (hσ : IsConfig σ) (h) :
    IsConfig (pushField σ h) := fun β ↦ by
  have hcodim : ∀ v : ConfigValue X, codim v ≤ n := fun v ↦
    (Nat.le_of_lt_succ v.1.ofTopology.1.isLt).trans hk
  have hpart : ∀ p : (Excision.pushField σ h).family.total,
      p.1 ∈ (Excision.pushField σ h).family.part β →
      ∃ q : σ.family.total, q.1 ∈ σ.family.part β ∧ p.1 = pushPoint h q.1 ∧
        value (Excision.pushField σ h) p =
          pushValue (h.speed q.1.2 (q.1.1.1 (n + 2))) (value σ q) := by
    rintro ⟨p', hp'⟩ hβ
    obtain ⟨q, hq, rfl⟩ := (part_pushField σ h β).subset hβ
    exact ⟨⟨q, σ.family.mem_total_of_mem_part hq⟩, hq, rfl,
      value_pushField σ h ⟨q, σ.family.mem_total_of_mem_part hq⟩ _⟩
  refine ⟨⟨fun p hp ↦ ?_, fun p hp y hy hfold ↦ ?_, fun p hp q hq ↦ ?_⟩, fun p hp hpos ↦ ?_,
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
    rw [hv] at hpos ⊢
    rw [hpq] at hpos ⊢
    have hc : h.speed q.1.2 (q.1.1.1 (n + 2)) ≠ 0 := (h.speed_pos _ _).ne'
    generalize hcdef : h.speed q.1.2 (q.1.1.1 (n + 2)) = c at hc hpos ⊢
    obtain ⟨hli, hd⟩ := (hσ β).frame q hq fun r hr ↦ by
      have h' := hpos r hr
      by_cases hr0 : r = 0
      · subst hr0
        simp only [coordPart, Nat.add_zero, pushPoint, Function.update_self] at h'
        rw [← h.toFun_zero q.1.2] at h'
        simpa [coordPart] using (h.strictMono_toFun _).le_iff_le.1 h'
      · simpa [coordPart, pushPoint, hr0] using h'
    let L : Ambient n →ₗ[ℝ] Ambient n :=
      { toFun := pushVector c
        map_add' := fun e e' ↦ Prod.ext (funext fun j ↦ by
          by_cases hj : j = 0
          · subst hj; simp [pushVector, mul_add]
          · simp [pushVector, hj]) rfl
        map_smul' := fun r e ↦ Prod.ext (funext fun j ↦ by
          by_cases hj : j = 0
          · subst hj; simp [pushVector, mul_left_comm]
          · simp [pushVector, hj]) rfl }
    have hL : Function.Injective L := fun e e' he ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (show pushVector c e = pushVector c e' from he)
      refine Prod.ext (funext fun j ↦ ?_) h₂
      have := congrFun h₁ j
      by_cases hj : j = 0
      · subst hj
        simpa [pushVector, hc] using this
      · simpa [pushVector, hj] using this
    refine ⟨hli.map' L (LinearMap.ker_eq_bot.2 hL), fun d ↦ ⟨?_, fun h' ↦ ?_⟩⟩
    · have hT := (h.move (pushCoord σ)).map_verticalTangent (fits_move σ h).chart.zero
        (fits_move σ h).chart.total q.2
      rw [apply_move_pushCoord, ← (fits_move σ h).total_moveFamily] at hT
      refine hT.le ⟨_, (hd d).1, ?_⟩
      show (h.move (pushCoord σ)).tangentMap q.1 (liftVector _) = _
      rw [h.tangentMap_move]
      refine Prod.ext (funext fun j ↦ ?_) rfl
      show Function.update (liftVector ((value σ q).2 d)).1 (n + 2)
        (h.speed q.1.2 (q.1.1.1 (n + 2)) * (liftVector ((value σ q).2 d)).1 (n + 2)) j = _
      by_cases hj : j = n + 2
      · subst hj
        simp [liftVector, pushValue, pushVector, hcdef]
      · by_cases hj' : j < n + 2
        · simp [liftVector, hj, hj']
        · simp [liftVector, pushValue, pushVector, hj, hj', show j - (n + 2) ≠ 0 by omega]
    · show pushVector c _ = 0
      rw [(hd d).2 h']
      simp [pushVector]
  · obtain ⟨O, hO, hmemO, c, hc, hiff⟩ := (hσ β).collar i q₀ hq₀
    rw [strata_pushField]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
    · have hne : radialCoord (k + 1) i ≠ 0 := by unfold radialCoord; omega
      refine ⟨O, hO, hmemO, c, hc, fun z hzO hzi hzc ↦ ⟨?_, fun hz ↦ ?_⟩⟩
      · rintro ⟨z₀, hz₀, rfl⟩
        have hcone : z₀ ∈ coneSet i (strata σ β) :=
          (hiff z₀ hzO hzi (by simpa [pushEntry, hne] using hzc)).1 hz₀
        exact update_mem_coneSet (S' := pushEntry h '' strata σ β) hi (fun r s ↦ h.toFun s r)
          (fun r s ↦ h.speed s r)
          (fun zS hS ↦ ⟨zS, hS, rfl⟩) hcone
      · let f := fun (r : ℝ) (s : Canon.TopologicalSimplex a.len) ↦
          Function.invFun (h.toFun s) r
        let g := fun (r : ℝ) (s : Canon.TopologicalSimplex a.len) ↦ (h.speed s (f r s))⁻¹
        have hcone := update_mem_coneSet (S' := strata σ β) hi f g (by
          rintro _ ⟨z₀, hz₀, rfl⟩
          have hinv : ∀ r s, f (h.toFun s r) s = r := fun r s ↦
            Function.leftInverse_invFun (h.strictMono_toFun s).injective r
          convert hz₀ using 1
          simp [pushEntry, g, hinv, pushValue_pushValue,
            inv_mul_cancel₀ (show h.speed z₀.1.2 (z₀.1.1.1 0) ≠ 0 from (h.speed_pos _ _).ne'),
            pushValue_one]) hz
        obtain ⟨zS, ⟨zS₀, -, hzS⟩, x, -, j, zE, -, r, -, h₁, -⟩ := hz
        have h0 : z.1.1.1 0 = h.toFun z.1.2 (zS₀.1.1.1 0) := by
          rw [h₁, ← hzS]
          simpa [pushEntry] using single_add_linkEmb_zero hi r zE.1.1.1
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

end CobordismSingularities.Excision
