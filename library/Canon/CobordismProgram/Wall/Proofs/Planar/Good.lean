import Canon.CobordismProgram.Strata.Proofs.WallShear.Local
import Canon.CobordismProgram.Wall.Proofs.Planar.Conditions

/-!
# Good frames along the wall of a surface

Shears of the last time make it positive along the wall of a surface, and then a shear of the
first frame vector by the second makes the frame exact at the wall, where positivity says that it
is good.  So the good surfaces with a wall include locally in all surfaces with a wall.

## Main definitions

* `CobordismProgram.Walls.Planar.goodSide`: the framed surfaces with a wall with good frames.
* `CobordismProgram.Walls.Planar.exactShift`: the coefficient of the frame shear.

## Main results

* `CobordismProgram.Walls.Planar.isLocal_goodSide`.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.value Opens.fieldBord)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (Side IsAdmissible sideSub)
open CobordismProgram.Strata (SurjectsOntoWallTimesFrom positiveSide IsWallShear IsPositiveAt
  verticalTangent_total_pullFamily)

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow
open CobordismLow.Generic (Move atParam)
open CobordismLow.Tower (IsPointProperty)

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a}

/-- **The framed surfaces with a wall and good frames** at the points of the wall. -/
def goodSide : Side (frameType 2 2) where
  everywhere _ _ _ σ p := wallInward σ p ∧ wallGood σ p
  overCut := wallCrossing
  isPointProperty_everywhere :=
    { congr := fun h ↦
        and_congr (isPointProperty_wallInward.congr h) (isPointProperty_wallGood.congr h)
      isOpen := fun σ ↦ (isPointProperty_wallInward.isOpen σ).inter
        (isPointProperty_wallGood.isOpen σ) }
  isPointProperty_overCut := isPointProperty_wallCrossing

/-- The surfaces with a planar wall have good frames along it. -/
theorem sideSub_planarSide_le_goodSide : sideSub planarSide ≤ sideSub goodSide :=
  fun _ _ _ h ↦ ⟨fun p ↦ ⟨(h.1 p).1, fun h0 ↦ ((h.1 p).2 h0).2⟩, h.2⟩

/-- With a good frame the last time is positive along the wall. -/
theorem isPositiveAt_of_isGoodFrame (p : σ.family.total) (hd : 0 < wallDiff (frame σ p) 1)
    (hg : IsGoodFrame (frame σ p)) : IsPositiveAt σ.family 0 p.1 := by
  rcases hg with hb | hW
  · exact ⟨frame σ p 1, span_frame p ▸ Submodule.subset_span (mem_range_self 1), hd,
      by rw [zero_mul, add_zero]; exact hb⟩
  · obtain ⟨v, hv, hv₀, hv₁⟩ :=
      (surjectsOntoWallTimesFrom_one_iff p).2 (right_ne_zero_of_mul hW.ne') 1 1
    refine ⟨v, hv, hv₀ ▸ one_pos, ?_⟩
    rw [zero_mul, add_zero, show v.2 (Fin.last 1) = 1 from hv₁ 1 le_rfl]
    exact one_pos

/-- The surfaces with good frames are positive along the wall. -/
theorem sideSub_goodSide_le : sideSub goodSide ≤ sideSub (positiveSide planeWallSide) :=
  fun _ _ _ h ↦ ⟨fun p ↦ ⟨(h.1 p).1, fun h0 ↦
    isPositiveAt_of_isGoodFrame p ((h.1 p).1 h0) ((h.1 p).2 h0)⟩, h.2⟩

/-- Shears along the wall keep the framed surfaces with a wall. -/
theorem isAdmissible_moveField_planeWallSide
    (x : StructuredFamily (fieldStructure (frameType 2 2)) m k ⦋0⦌) {N : ℕ}
    {F : Move 2 N (TopologicalSimplex 0)} (hF : F.Fits x.1) (h : IsWallShear F x.1)
    (hx : IsAdmissible planeWallSide x) : IsAdmissible planeWallSide (Move.moveField x hF) := by
  have hold : ∀ p : (Move.moveField x hF).family.total, F.apply (hF.oldPoint p).1 = p.1 :=
    fun p ↦ F.homeo.apply_symm_apply p.1
  have h0 : ∀ p : (Move.moveField x hF).family.total,
      p.1.1.1 0 = (hF.oldPoint p).1.1.1 0 := fun p ↦ by
    rw [← congrFun (h.apply_fst (hF.oldPoint p).1) 0, hold]
  refine ⟨fun p hp ↦ ?_, fun i j p hp hz c w ↦ ?_⟩
  · change 0 < (F.tangentMap (hF.oldPoint p).1
      ((Opens.value x (hF.oldPoint p) : Fin 2 → Ambient 2) 1)).1 0
    rw [h.tangentMap_fst]
    exact hx.1 _ ((h0 p).symm.trans hp)
  · have he : (hF.oldPoint p).1 = p.1 :=
      (h.apply_eq _ ((h0 p).symm.trans hz)).symm.trans (hold p)
    obtain ⟨v, hv, hvw⟩ := hx.2 i j (hF.oldPoint p) (by rw [he]; exact hp)
      ((h0 p).symm.trans hz) c w
    rw [he] at hv
    refine ⟨_, (h.of_mem_wall hF p.2 hz).2 v hv, ?_⟩
    rwa [(h.tangentMap_eq p.1 i j (by rw [h.apply_eq p.1 hz]; exact hp)).2 v]

/-- The coefficient which makes a frame exact at the wall, with a denominator positive
everywhere. -/
def exactShift (e : Ambient 2) (w : Fin 2 → Ambient 2) : ℝ :=
  wallDiff w 0 * wallDiff w 1 / (wallDiff w 1 ^ 2 + e.1 0 ^ 2)

/-- A frame with the first vector sheared by a multiple of the exact shift. -/
def shearFrame (r : ℝ) (e : Ambient 2) (w : Fin 2 → Ambient 2) : Fin 2 → Ambient 2 :=
  ![w 0 - (r * exactShift e w) • w 1, w 1]

/-- The shear keeps a good frame good. -/
theorem isGoodFrame_shearFrame {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {e : Ambient 2}
    (he : e.1 0 = 0) {w : Fin 2 → Ambient 2} (hd : 0 < wallDiff w 1) (hg : IsGoodFrame w) :
    IsGoodFrame (shearFrame r e w) := by
  refine hg.imp id fun hW ↦ ?_
  have hs : exactShift e w = wallDiff w 0 / wallDiff w 1 := by
    rw [exactShift, he]
    field_simp
    ring
  have hb : lastTimes (shearFrame r e w) 0 =
      (1 - r) * lastTimes w 0 + r * (wallSlope w / wallDiff w 1) := by
    change (w 0).2 (Fin.last 1) - r * exactShift e w * (w 1).2 (Fin.last 1) = _
    rw [hs]
    simp only [wallSlope, lastTimes]
    field_simp
    ring
  have hS : wallSlope (shearFrame r e w) = wallSlope w := by
    simp [wallSlope, shearFrame, wallDiff, wallCoord, lastTimes]
    ring
  rw [hb, hS, add_mul, mul_assoc, mul_assoc, div_mul_eq_mul_div]
  have h₂ : 0 < wallSlope w * wallSlope w / wallDiff w 1 :=
    div_pos (mul_self_pos.2 (right_ne_zero_of_mul hW.ne')) hd
  rcases hr.2.lt_or_eq with h | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hW) (mul_nonneg hr.1 h₂.le)
  · simpa using h₂

/-- The whole shear makes the frame good where the last time is positive along the wall. -/
theorem isGoodFrame_shearFrame_one (p : σ.family.total) (h0 : p.1.1.1 0 = 0)
    (hd : 0 < wallDiff (frame σ p) 1) (hpos : IsPositiveAt σ.family 0 p.1) :
    IsGoodFrame (shearFrame 1 p.1.1 (frame σ p)) := by
  set w := frame σ p
  obtain ⟨v, hv, hv₀, hv₁⟩ := hpos
  obtain ⟨α, β, rfl⟩ := (mem_verticalTangent_iff p).1 hv
  have hs : exactShift p.1.1 w = (w 0).1 0 / (w 1).1 0 := by
    have hd' : (w 1).1 0 ≠ 0 := hd.ne'
    change (w 0).1 0 * (w 1).1 0 / ((w 1).1 0 ^ 2 + p.1.1.1 0 ^ 2) = _
    rw [h0]
    field_simp
    ring
  set c := (w 0).1 0 / (w 1).1 0
  have hc : c * (w 1).1 0 = (w 0).1 0 := div_mul_cancel₀ _ hd.ne'
  simp only [zero_mul, add_zero, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Prod.snd_add, Prod.smul_snd, show Fin.last 1 = 1 from rfl] at hv₀ hv₁
  change 0 < (w 1).1 0 at hd
  by_cases hb : 0 < (w 1).2 1
  · exact Or.inl hb
  refine Or.inr ?_
  have hne : (w 0).2 1 - c * (w 1).2 1 ≠ 0 := fun h ↦ by
    have h₁ : 0 < (α * c + β) * (w 1).1 0 := by
      rw [add_mul, mul_assoc, hc]
      exact hv₀
    have h₂ : 0 < (α * c + β) * (w 1).2 1 := by
      rw [show (α * c + β) * (w 1).2 1 = α * (w 0).2 1 + β * (w 1).2 1 by
        linear_combination -α * h]
      exact hv₁
    exact hb ((pos_iff_pos_of_mul_pos h₂).1 ((pos_iff_pos_of_mul_pos h₁).2 hd))
  simp only [wallSlope, lastTimes, wallDiff, wallCoord, shearFrame, hs, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, show Fin.last 1 = 1 from rfl, Prod.snd_sub,
    Prod.fst_sub, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hc, sub_self, zero_mul, sub_zero, mul_left_comm]
  exact mul_pos hd (mul_self_pos.2 hne)

/-- The sheared frame of a frame of a surface with a wall is one. -/
theorem isAdmissible_shearFrame (r : ℝ) (p : σ.family.total) :
    (frameType 2 2).IsAdmissible (verticalTangent σ.family.total p.1)
      (shearFrame r p.1.1 (frame σ p)) := by
  set w := frame σ p
  obtain ⟨hli, hmem⟩ : (frameType 2 2).IsAdmissible (verticalTangent σ.family.total p.1) w :=
    (σ.str : TangentField _ σ.family.total).isAdmissible p
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg ↦ ?_, fun i ↦ ?_⟩
  · have h := Fintype.linearIndependent_iff.1 hli
      ![g 0, g 1 - g 0 * (r * exactShift p.1.1 w)] (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [shearFrame, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hg
        rw [← hg]
        module)
    have h₀ : g 0 = 0 := h 0
    have h₁ : g 1 - g 0 * (r * exactShift p.1.1 w) = 0 := h 1
    intro i
    fin_cases i
    · exact h₀
    · simpa [h₀] using h₁
  · fin_cases i
    · exact Submodule.sub_mem _ (hmem 0) (Submodule.smul_mem _ _ (hmem 1))
    · exact hmem 1

/-- **Exact frames.** A surface with a wall which is positive along it deforms by shears of the
frame to one with good frames, keeping good frames. -/
theorem exists_exactDeformation (x : StructuredFamily (fieldStructure (frameType 2 2)) m k a)
    (hx : IsAdmissible (positiveSide planeWallSide) x) :
    ∃ (y : StructuredFamily (fieldStructure (frameType 2 2)) m k a) (G : Tower.Deformation x y),
      G.KeepsOver (IsAdmissible (positiveSide planeWallSide)) univ ∧
      (∀ s, IsAdmissible goodSide (atParam y s)) ∧
      ∀ S, (∀ s ∈ S, IsAdmissible goodSide (atParam x s)) →
        G.KeepsOver (IsAdmissible goodSide) S := by
  have hden : ∀ p : x.family.total, wallDiff (frame x p) 1 ^ 2 + p.1.1.1 0 ^ 2 ≠ 0 := fun p h ↦ by
    have h0 : p.1.1.1 0 = 0 := by nlinarith [sq_nonneg (p.1.1.1 0)]
    have := (hx.1 p).1 h0
    nlinarith [pow_pos this 2, sq_nonneg (p.1.1.1 0)]
  have hw : ∀ i, Continuous fun p : x.family.total ↦ frame x p i := fun i ↦
    (continuous_apply i).comp (continuous_frame x)
  have hsh : Continuous fun q : x.family.total ↦ exactShift q.1.1 (frame x q) :=
    (((continuous_wallDiff 0).comp (continuous_frame x)).mul
      ((continuous_wallDiff 1).comp (continuous_frame x))).div
      ((((continuous_wallDiff 1).comp (continuous_frame x)).pow 2).add
        (((continuous_apply 0).comp continuous_subtype_val.fst.fst).pow 2)) hden
  let v : C(x.family.total × unitInterval, (frameType 2 2).Value) :=
    ⟨fun q ↦ shearFrame q.2 q.1.1.1 (frame x q.1), continuous_pi (Fin.forall_fin_two.2
      ⟨((hw 0).comp continuous_fst).sub ((((continuous_subtype_val.comp continuous_snd).mul
        (hsh.comp continuous_fst))).smul ((hw 1).comp continuous_fst)),
        (hw 1).comp continuous_fst⟩)⟩
  obtain ⟨y, G, -, -, hfam⟩ := Tower.exists_valueDeformation v
    (fun p r ↦ isAdmissible_shearFrame r p)
    fun p ↦ funext (Fin.forall_fin_two.2 ⟨by
      change frame x p 0 - ((0 : ℝ) * _) • _ = _
      rw [zero_mul, zero_smul, sub_zero], rfl⟩)
  -- the tangent spaces of the members are those of the family
  have key : ∀ s (r : unitInterval) (p : (G.member s r).family.total),
      ∃ q : x.family.total, q.1.2 = s ∧
      q.1.1 = p.1.1 ∧ frame (G.member s r) p = shearFrame r q.1.1 (frame x q) ∧
      verticalTangent (G.member s r).family.total p.1 = verticalTangent x.family.total q.1 ∧
      ∀ i j, ((G.member s r).family.intervals i).lo j p.1.2 = (x.family.intervals i).lo j q.1.2 ∧
        ((G.member s r).family.intervals i).hi j p.1.2 = (x.family.intervals i).hi j q.1.2 := by
    intro s r p
    obtain ⟨h, hv⟩ := hfam (a := ⦋0⦌) (ContinuousMap.const _ s) (ContinuousMap.const _ r)
    let q := DimensionOne.pullPoint (a := ⦋0⦌) (b := a) (ContinuousMap.const _ s) x.family
      ⟨p.1, h ▸ p.2⟩
    exact ⟨q, rfl, rfl, hv p.1 p.2,
      (congrArg (fun τ : BordismFamily 2 m k 0 ↦ verticalTangent τ.total p.1) h).trans
        (verticalTangent_total_pullFamily _ _ _),
      fun i j ↦ ⟨congrArg (fun τ : BordismFamily 2 m k 0 ↦ (τ.intervals i).lo j p.1.2) h,
        congrArg (fun τ : BordismFamily 2 m k 0 ↦ (τ.intervals i).hi j p.1.2) h⟩⟩
  have hcut : ∀ s (r : unitInterval) i j (p : (G.member s r).family.total),
      p.1.1.2 i ∈ Icc (((G.member s r).family.intervals i).lo j p.1.2)
        (((G.member s r).family.intervals i).hi j p.1.2) → wallCrossing i (G.member s r) p := by
    intro s r i j p hp h0
    obtain ⟨q, -, hq, -, hT, hI⟩ := key s r p
    rw [hT]
    exact hx.2 i j q (by rw [← (hI i j).1, ← (hI i j).2, hq]; exact hp) (by rw [hq]; exact h0)
  have hin : ∀ s (r : unitInterval) (p : (G.member s r).family.total),
      wallInward (G.member s r) p :=
    fun s r p h0 ↦ by
      obtain ⟨q, -, hq, hf, -, -⟩ := key s r p
      rw [hf]
      exact (hx.1 q).1 (by rw [hq]; exact h0)
  refine ⟨y, G, fun s _ r ↦ ⟨fun p ↦ ⟨hin s r p, fun h0 ↦ ?_⟩, hcut s r⟩, fun s ↦ ?_,
    fun S hS s hs r ↦ ⟨fun p ↦ ⟨hin s r p, fun h0 ↦ ?_⟩, hcut s r⟩⟩
  · obtain ⟨q, -, hq, -, hT, -⟩ := key s r p
    obtain ⟨u, hu, hu'⟩ := (hx.1 q).2 (by rw [hq]; exact h0)
    exact ⟨u, hT ▸ hu, hu'⟩
  · rw [← G.member_one]
    refine ⟨fun p ↦ ⟨hin s 1 p, fun h0 ↦ ?_⟩, hcut s 1⟩
    obtain ⟨q, -, hq, hf, -, -⟩ := key s 1 p
    rw [hf]
    exact isGoodFrame_shearFrame_one q (by rw [hq]; exact h0) ((hx.1 q).1 (by rw [hq]; exact h0))
      ((hx.1 q).2 (by rw [hq]; exact h0))
  · obtain ⟨q, hqs, hq, hf, -, -⟩ := key s r p
    subst hqs
    have hmem : ((q.1.1, stdSimplex.vertex 0) : Point 2 0) ∈ (atParam x q.1.2).family.total := by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
      exact mem_iUnion.2 ⟨β, hβ⟩
    have h0' : q.1.1.1 0 = 0 := by rw [hq]; exact h0
    have hgq : IsGoodFrame (frame x q) :=
      (isPointProperty_wallGood.congr (Tower.isAlikeAt_of_isPiece
        (Stage.isPiece_pullField 0 x (ContinuousMap.const _ q.1.2)) ⟨_, hmem⟩)).1
          ((hS _ hs).1 ⟨_, hmem⟩).2 h0'
    rw [hf]
    exact isGoodFrame_shearFrame r.2 h0' ((hx.1 q).1 h0') hgq

/-- The good surfaces include by weak equivalences in those positive along the wall. -/
theorem isWeakEquivalence_goodSide (d : Local.Index 2) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE sideSub_goodSide_le).app d) := by
  have := Strata.kanComplex_sideSub goodSide d
  have := Strata.kanComplex_sideSub (positiveSide planeWallSide) d
  refine (Stage.fieldPullbacks (frameType 2 2)).isWeakEquivalence_homOfLE_of_deformations
    sideSub_goodSide_le (fun {_ _ _} u {_} h ↦ Excision.mem_pull_sideSub _ u h)
    fun {l} x hxS hx ↦ ?_
  obtain ⟨y, G, hall, hy, hkeep⟩ :=
    exists_exactDeformation (a := ⦋l⦌) (x : StructuredFamily _ _ _ _) hxS
  have hbd := hkeep {s | ∃ i, s i = 0} fun s hs ↦ Strata.atParam_mem_of_boundary
    (fun {_ _ _} u {_} h ↦ Excision.mem_pull_sideSub _ u h) x hx s hs
  refine ⟨fun {e} w ↦ G.family ⦋e⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w),
    fun {e e'} α w ↦ (DimensionOne.pullField_map α _).symm.trans
      (G.natural _ _ (TopologicalSimplex.map α)), fun u ↦ G.start _ _ fun _ ↦ rfl,
    fun w ↦ Strata.isAdmissible_of_atParam _ fun t ↦ ?_,
    fun w hw ↦ Strata.isAdmissible_of_atParam _ fun t ↦ ?_⟩
  · rw [G.atParam_family]
    exact hall _ (mem_univ _) _
  · rw [G.atParam_family]
    rcases hw t with h | h
    · rw [show ContinuousMap.fst.comp w t = 1 from h, G.member_one]
      exact hy _
    · exact hbd _ h _

/-- The good surfaces with a wall are among the surfaces with a wall. -/
theorem sideSub_goodSide_le_planeWallSide : sideSub goodSide ≤ sideSub planeWallSide :=
  fun _ _ _ h ↦ ⟨fun p ↦ (h.1 p).1, h.2⟩

/-- **Good frames cost nothing.** The surfaces with a wall and good frames include locally in
all surfaces with a wall. -/
theorem isLocal_goodSide :
    Local.IsLocal (Local.Sub.homOfLE sideSub_goodSide_le_planeWallSide) := by
  have h := (Local.isLocal_of_levelwise isWeakEquivalence_goodSide).comp
    (Strata.isLocal_positiveSide planeWallSide
      (fun _ h ↦ isWallTransverse_of_planeWallSide h)
      fun x _ _ hF h hx ↦ isAdmissible_moveField_planeWallSide x hF h hx)
  rwa [Local.Sub.homOfLE_comp] at h

end CobordismProgram.Walls.Planar
