/-
Stretches without events have as stable values the local morphisms of their own missed cuts.
-/
import Canon.FoamCategories.Ball.Proofs.ColumnRule
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.NearValue

/-!
# Stable values of stretches without events

Where no event takes place during a stretch of a surface, the motions of the missed columns of the
surfaces near it move the cuts as those of the surface itself do.  Local morphisms do not see the
motion but through that, so what is local for every missed pair of cuts of the surface itself is a
stable value.

## Main results

* `FloerLinks.ColumnRule.isStableValue_of_eventless`.
-/

noncomputable section

open CategoryTheory Set Filter Metric
open scoped Topology

namespace FloerLinks.ColumnRule

open Canon Canon.LinkCobordism

variable {C : Type*} [Category C] {obj : DrawnDiagram → C} {loc : CutMaps obj}
  {rel : RelabelMaps obj} {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ}
  {X Y : DrawnDiagram}

/-- **A stretch without events has as stable value what is the local morphism of each of its
missed pairs of cuts.** -/
theorem isStableValue_of_eventless (h : IsLawfulData obj loc rel) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) {φ : obj X ⟶ obj Y}
    (hφ : ∀ c r, T.IsColumn c r a b →
      (∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc c r) →
      ∀ K : T.ColumnCut c r a b X.drawing Y.drawing, loc K 0 φ) :
    (theory obj loc rel).IsStableValue T a X b Y φ := by
  obtain ⟨c, r, hcol, hout⟩ := exists_missed_column hab hsub hgen
  obtain ⟨K₀⟩ := hcol.exists_columnCut hX hY X.drawing Y.drawing
  obtain ⟨ε₁, hε₁, hcol'⟩ := hcol.exists_stable
  obtain ⟨ε₂, hε₂, hgen'⟩ := exists_stable_generic_Icc hgen
  obtain ⟨ε₃, hε₃, hplane⟩ := K₀.motion.exists_planeMap_eq_of_generic hab.le hX hY hgen X.drawing
  choose e he hcomp using K₀.motion.exists_image_range_eq_of_generic hab hX hY hgen
  obtain ⟨ε₄, hε₄, hmiss⟩ := exists_stable_missed (T := T) (a := a) (b := b) fun p hp _ => hout p hp
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ ε ≤ 1 / 2 ∧ ∀ i, ε ≤ e i :=
    have hle : ∀ {x : ℝ}, 0 < x → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ x := fun hx =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hx)
    (hle hε₁).and ((hle hε₂).and ((hle hε₃).and ((hle hε₄).and
      ((hle one_half_pos).and (eventually_all.2 fun i => hle (he i))))))
  obtain ⟨ε, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨{a, b}, ε, hε, fun t ht => ?_, fun w G hw hG hfix _ => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [⟨left_mem_Icc.2 hab.le, hgen _ (left_mem_Icc.2 hab.le)⟩,
      ⟨right_mem_Icc.2 hab.le, hgen _ (right_mem_Icc.2 hab.le)⟩]
  have hGa := hG.isSliceAt hw h₅ (hfix a (by simp)) hX
  have hGb := hG.isSliceAt hw h₅ (hfix b (by simp)) hY
  have hGgen := hgen' w (hw.mono h₂) G hG.carrier_eq
  have hGcol := hcol' w (hw.mono h₁) G hG.carrier_eq
  have hGout := hmiss w (hw.mono h₄) G hG.carrier_eq
  -- a pair of cuts in a disc that holds the unshifted surface
  obtain ⟨B, hB⟩ := ((T.isCompact.image (f := shadowPoint)
    (by unfold shadowPoint; fun_prop)).isBounded).subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨K, hK⟩ := hGcol.exists_columnCut_of_le hGa hGb X.drawing Y.drawing (2 * |B| + 1)
  obtain ⟨hproper, hlist, -, -, -, -, -, -, hrange⟩ := K.isPiece
  have hdiscHole : (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).hole
      (Fin.castAdd K.numOutside 0) = .disc c r := by simp [PictureRegion.ofDisc]
  have hcrossHole : ∀ x, (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).hole
      (Fin.natAdd 1 x) = .crossing (K.outside x) := fun x => by simp [PictureRegion.ofDisc]
  obtain ⟨M⟩ := hcol.exists_motion (c₀ := (0, 0)) (ρ := K.largeRadius) (fun p hp _ => by
    have h := mem_closedBall_zero_iff.1 (hB ⟨p, hp, rfl⟩)
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
    show ((shadowPoint p).1 - 0) ^ 2 + ((shadowPoint p).2 - 0) ^ 2 < K.largeRadius ^ 2
    nlinarith [sq_abs (shadowPoint p).1, sq_abs (shadowPoint p).2, abs_nonneg (shadowPoint p).1,
      abs_nonneg (shadowPoint p).2, le_abs_self B]) (by
    have h := hproper.subset (Fin.castAdd K.numOutside 0)
    rwa [hdiscHole] at h)
  -- the motions agree on the cuts
  have hpair : ∀ x, ∃ u v : EuclideanSpace ℝ (Fin 3), u ∈ X.link.image ∧ v ∈ X.link.image ∧
      v 2 < u 2 ∧ ((u 0, u 1) : ℝ × ℝ) = K.outside x ∧ ((v 0, v 1) : ℝ × ℝ) = K.outside x ∧
      ∀ j, (K.hole (Fin.natAdd 1 x) j).1 = u ∨ (K.hole (Fin.natAdd 1 x) j).1 = v := fun x => by
    have h := hlist (Fin.natAdd 1 x)
    rw [hcrossHole] at h
    obtain ⟨hk, u, v, pos, hu, hv, hlt, -, -, -, heq⟩ := h
    refine ⟨X.link.curve u.1 u.2, X.link.curve v.1 v.2, mem_iUnion.2 ⟨_, _, rfl⟩,
      mem_iUnion.2 ⟨_, _, rfl⟩, hlt, hu, hv, fun j => ?_⟩
    rw [heq j]
    generalize Fin.cast hk j = n
    fin_cases n <;> simp
  have hout' : ∀ x, M.planeMap (K.outside x) = K.motion.planeMap (K.outside x) := fun x => by
    obtain ⟨u, v, hu, hv, hlt, hux, hvx, -⟩ := hpair x
    obtain ⟨k, hk⟩ := X.drawing.exists_crossingPoint_eq hu hv
      (fun e => hlt.ne' (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) e))
      (hux.trans hvx.symm)
    rw [← hux, ← hk,
      hplane _ (isSmallShift_zero hε₃.le) T (by simp) hX hY hgen M k,
      hplane w (hw.mono h₃) G hG.carrier_eq hGa hGb hGgen K.motion k]
  have hspace : ∀ i j, M.spaceMap (K.hole i j).1 = K.motion.spaceMap (K.hole i j).1 := fun i j => by
    induction i using Fin.addCases with
    | left z =>
      obtain rfl : z = 0 := Subsingleton.elim _ _
      have h := hlist (Fin.castAdd K.numOutside 0)
      rw [hdiscHole] at h
      obtain ⟨i, s, hs, -⟩ := h.1 j
      refine absurd ?_ (hGout ((X.link.curve i s, a) : SpaceTime)
        (hGa.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)) (left_mem_Icc.2 hab.le))
      show shadowPoint ((X.link.curve i s, a) : SpaceTime) ∈ roundDisc c r
      rw [hs]
      exact (h.sq_add_sq j).le
    | right x =>
      obtain ⟨u, v, hu, hv, hlt, hux, hvx, hj⟩ := hpair x
      obtain ⟨hv', hu'⟩ := K.motion.spaceMap_eq_of_planeMap_eq M hab hGgen hgen hGa hX hGb hY
        hv hu (hvx.trans hux.symm) hlt (by rw [hvx]; exact hout' x)
      rcases hj j with e | e <;> rw [e]
      exacts [hu', hv']
  have hcircle : ∀ j, M.spaceMap '' K.circle j = K.motion.spaceMap '' K.circle j := fun j => by
    obtain ⟨i, hi, -⟩ := (hrange ▸ mem_range_self j : K.circle j ∈ _)
    rw [hi, hcomp i _ (isSmallShift_zero (he i).le) T (by simp) hX hY hgen M,
      hcomp i w (hw.mono (h₆ i)) G hG.carrier_eq hGa hGb hGgen K.motion]
  have hloc : loc K 0 φ :=
    (h.loc_withMotion M hout' hspace hcircle).1 (hφ c r hcol (fun p hp _ => hout p hp) _)
  have hval := (ColumnTheory.HasValueWithin.refl (Θ := theory obj loc rel) (T := G)
    (P := fun _ _ _ _ => True) hGa).step (isElementaryColumn_of_missed hGcol hGout) trivial hGb K
      ⟨hloc, fun ψ hψ => (h.exists_missed hGcol hGa hGb hGout hGgen K).unique hψ hloc⟩
  rw [Category.id_comp] at hval
  exact hval

end FloerLinks.ColumnRule

end
