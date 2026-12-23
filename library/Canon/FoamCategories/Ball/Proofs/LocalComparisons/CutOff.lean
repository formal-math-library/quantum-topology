/-
What moving only inside a disc asks of nearby positions.
-/
import Canon.Lemmas.FloerLinks.SameLink.Reposition
import Canon.Lemmas.FloerLinks.SmallMove.Pieces
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# A cut-off inside a disc

The distance to the outside of the interior of a disc is a cut-off for the pieces of a diagram
that fits it, and positions near one that agree with it outside keep all its points there.

## Main results

* `FloerLinks.InnerMoves.infDist_cutoff`: the cut-off.
* `FloerLinks.InnerMoves.exists_eq_outside`: nearby positions have the same segments outside.
* `FloerLinks.InnerMoves.keepsPoints_of_near`: they keep the points off the interior.
-/

open Set AffineMap Metric GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink SmallMove

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- From a point inside towards a point of a convex set the distance to the outside falls at most
linearly. -/
theorem one_sub_mul_infDist_le (hU : Convex ℝ U) (hne : (interior U)ᶜ.Nonempty) {p q : ℝ × ℝ}
    (hq : q ∈ U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) * infDist p (interior U)ᶜ ≤ infDist (lineMap p q s) (interior U)ᶜ := by
  rcases hs.2.lt_or_eq with hlt | rfl
  swap
  · rw [sub_self, zero_mul]
    exact infDist_nonneg
  refine (le_infDist hne).2 fun y hy => ?_
  by_contra hd
  have h1 : (0 : ℝ) < 1 - s := by linarith
  set a := p + (1 - s)⁻¹ • (y - lineMap p q s) with ha
  have hap : dist p a = (1 - s)⁻¹ * dist (lineMap p q s) y := by
    rw [dist_comm p, dist_comm (lineMap p q s), ha, dist_eq_norm, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1)]
  have haU : a ∈ interior U := by
    by_contra hout
    refine hd ?_
    have := infDist_le_dist_of_mem (x := p) (mem_compl hout)
    rw [hap, inv_mul_eq_div, le_div_iff₀ h1] at this
    linarith
  refine hy ?_
  have e : y = (1 - s) • a + s • q := by
    rw [ha, smul_add, smul_smul, mul_inv_cancel₀ h1.ne', one_smul, lineMap_apply_module]
    module
  rw [e]
  exact hU.combo_interior_self_mem_interior haU hq h1 hs.1 (by ring)

/-- The ends of a piece that may occur are in the disc if one of them is inside it. -/
theorem piece_mem_of_mem_interior (hU : Convex ℝ U) (hD : FitsDisc D U m) {x : D.Piece}
    (h : D.pieceTail x ∈ interior U ∨ D.pieceHead x ∈ interior U) :
    D.pieceTail x ∈ U ∧ D.pieceHead x ∈ U := by
  rcases x with e | ⟨c, k⟩
  · rcases hD.2.1 e with he | he
    · exact he
    · rcases h with h | h
      exacts [absurd ⟨left_mem_segment ℝ _ _, h⟩ (eq_empty_iff_forall_notMem.1 he _),
        absurd ⟨right_mem_segment ℝ _ _, h⟩ (eq_empty_iff_forall_notMem.1 he _)]
  · rcases le_or_gt m (c : ℕ) with hc | hc
    · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hD.2.2.2 c hc
      have hsub : convexHull ℝ (corners D c) ⊆ U := convexHull_min (by
        rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU
      exact ⟨hsub (D.node_mem_hull c _), hsub (D.node_mem_hull c _)⟩
    · rcases h with h | h <;>
        exact absurd ⟨D.node_mem_hull c _, h⟩ (eq_empty_iff_forall_notMem.1 (hD.2.2.1 c hc) _)

/-- **The cut-off.** -/
theorem infDist_cutoff (hU : Convex ℝ U) (hcpt : IsCompact U) (hD : FitsDisc D U m)
    (t : CarriedPiece D) :
    (carriedStart D t ∉ (interior U)ᶜ → 0 < infDist (carriedStart D t) (interior U)ᶜ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * infDist (carriedStart D t) (interior U)ᶜ ≤
        infDist (lineMap (carriedStart D t) (carriedStop D t) s) (interior U)ᶜ) ∧
    (carriedStop D t ∉ (interior U)ᶜ → 0 < infDist (carriedStop D t) (interior U)ᶜ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s * infDist (carriedStop D t) (interior U)ᶜ ≤
        infDist (lineMap (carriedStart D t) (carriedStop D t) s) (interior U)ᶜ) := by
  have hne : (interior U)ᶜ.Nonempty := by
    refine nonempty_compl.2 fun h => ?_
    have : U = univ := univ_subset_iff.1 (h ▸ interior_subset)
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace (ℝ × ℝ))
      (isCompact_univ_iff.1 (this ▸ hcpt))
  have hpos : ∀ {v}, v ∉ (interior U)ᶜ → 0 < infDist v (interior U)ᶜ := fun {v} hv =>
    (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hne).1 hv
  have hmem : carriedStart D t ∈ interior U ∨ carriedStop D t ∈ interior U →
      carriedStart D t ∈ U ∧ carriedStop D t ∈ U := by
    rcases t with x | c
    · exact piece_mem_of_mem_interior hU hD
    · intro h
      simp only [carriedStart, carriedStop, Sum.elim_inr, or_self] at h ⊢
      exact ⟨interior_subset h, interior_subset h⟩
  refine ⟨fun h => ⟨hpos h, fun s hs => one_sub_mul_infDist_le hU hne
    (hmem (.inl (notMem_compl_iff.1 h))).2 hs⟩, fun h => ⟨hpos h, fun s hs => ?_⟩⟩
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have := one_sub_mul_infDist_le hU hne (p := carriedStop D t)
    (hmem (.inr (notMem_compl_iff.1 h))).1 hs'
  rwa [sub_sub_cancel, lineMap_apply_one_sub] at this

variable {T₀ : Fin D.numEdges → ℝ × ℝ} {hT₀ : IsPosition D T₀}

/-- **Nearby positions agree segment by segment outside.** -/
theorem exists_eq_outside (hA : AgreeOutside (reposition D T₀ hT₀) (reposition D T₀ hT₀) U m) :
    ∃ η > 0, ∀ (T : Fin D.numEdges → ℝ × ℝ) (hT : IsPosition D T),
      (∀ e, ‖T e - T₀ e‖ < η) →
      AgreeOutside (reposition D T₀ hT₀) (reposition D T hT) U m →
      ∀ e, ¬InDisc (reposition D T₀ hT₀) U e →
        T e = T₀ e ∧ T (D.succEdge e) = T₀ (D.succEdge e) := by
  classical
  set P : Fin D.numEdges → (ℝ × ℝ) × ℝ × ℝ := fun e => (T₀ e, T₀ (D.succEdge e)) with hP
  have hclosed : IsClosed (U ×ˢ U) := hA.2.1.isClosed.prod hA.2.1.isClosed
  -- a radius round the pair of each segment outside free of the square and of all other pairs
  have hrad : ∀ e : Fin D.numEdges, ∃ r > 0, ¬InDisc (reposition D T₀ hT₀) U e →
      Disjoint (ball (P e) r) (U ×ˢ U ∪ P '' {f | P f ≠ P e}) := fun e => by
    by_cases he : InDisc (reposition D T₀ hT₀) U e
    · exact ⟨1, one_pos, fun h => absurd he h⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
      (hclosed.union ((toFinite {f | P f ≠ P e}).image P).isClosed).isOpen_compl (P e)
      (by
        rintro (h | ⟨f, hf, h⟩)
        exacts [he h, hf h])
    exact ⟨r, hr, fun _ => disjoint_left.2 fun x hx => hsub hx⟩
  choose r hr hdisj using hrad
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ e, η ≤ r e := by
    rcases isEmpty_or_nonempty (Fin D.numEdges) with hE | hE
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨e₀, he₀⟩ := Finite.exists_min r
      exact ⟨r e₀, hr e₀, he₀⟩
  refine ⟨η, hη, fun T hT hnear hAT e he => ?_⟩
  have hx : (T e, T (D.succEdge e)) ∈ ball (P e) (r e) := by
    rw [mem_ball, dist_eq_norm, hP, Prod.mk_sub_mk, Prod.norm_mk]
    exact max_lt ((hnear _).trans_le (hle e)) ((hnear _).trans_le (hle e))
  have hout := disjoint_left.1 (hdisj e he) hx
  obtain ⟨e', -, ht, hh⟩ := hAT.symm.exists_not_inDisc (e := e) fun h => hout (.inl h)
  have hval : (T e, T (D.succEdge e)) = P e' := Prod.ext ht hh
  rcases eq_or_ne (P e') (P e) with hPe | hPe
  · exact Prod.mk.inj (hval.trans hPe)
  · exact absurd (.inr ⟨e', hPe, hval.symm⟩) hout

/-- **Such positions keep the points off the interior.** -/
theorem keepsPoints_of_near (hA : AgreeOutside (reposition D T₀ hT₀) (reposition D T₀ hT₀) U m)
    (hrim : TouchesRimAtEnds (reposition D T₀ hT₀) U) {T : Fin D.numEdges → ℝ × ℝ}
    {hT : IsPosition D T} (hAT : AgreeOutside (reposition D T₀ hT₀) (reposition D T hT) U m)
    (hstill : ∀ e, ¬InDisc (reposition D T₀ hT₀) U e →
      T e = T₀ e ∧ T (D.succEdge e) = T₀ (D.succEdge e)) :
    (∀ e, T₀ e ∉ interior U → T e = T₀ e) ∧
      ((∀ c, (reposition D T hT).IsPositive c ↔ (reposition D T₀ hT₀).IsPositive c) →
        KeepsPoints (reposition D T₀ hT₀) (reposition D T hT) (interior U)ᶜ (Equiv.refl _)
          (Equiv.refl _)) := by
  classical
  have htail : ∀ e, T₀ e ∉ interior U → T e = T₀ e := fun e he => by
    by_cases hin : InDisc (reposition D T₀ hT₀) U e
    · obtain ⟨e', he', hee⟩ := ((hrim e hin).1).resolve_left he
      obtain rfl : D.succEdge e' = e := hT₀.injective hee
      exact (hstill e' he').2
    · exact (hstill e hin).1
  refine ⟨htail, fun hpos => ⟨fun e => ⟨htail e, htail _⟩, fun c k hk => ?_, fun c hc => ?_⟩⟩
  · by_cases hk4 : 4 ≤ k
    · rcases le_or_gt m (c : ℕ) with hc | hc
      · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hA.2.2.2.2.2.1.2.2.2 c hc
        refine absurd (interior_mono (convexHull_min (by
          rintro y (rfl | rfl | rfl | rfl) <;> assumption) hA.1.convex)
          (node_mem_interior c hk4)) hk
      · obtain ⟨a, b, p, q⟩ := hAT.2.2.2.2.2.2.2.2 c c rfl hc
        exact congrFun (node_congr a.symm b.symm p.symm q.symm).1 k
    · have hl : (reposition D T hT).leftStrand c = (reposition D T₀ hT₀).leftStrand c := by
        unfold DrawnDiagram.leftStrand
        exact ite_cond_congr (propext (hpos c))
      have hr : (reposition D T hT).rightStrand c = (reposition D T₀ hT₀).rightStrand c := by
        unfold DrawnDiagram.rightStrand
        exact ite_cond_congr (propext (hpos c))
      change ladderNode (T ((reposition D T hT).leftStrand c))
          (T ((reposition D T hT).rightStrand c))
          (T (D.succEdge ((reposition D T hT).leftStrand c)))
          (T (D.succEdge ((reposition D T hT).rightStrand c))) k =
        ladderNode (T₀ ((reposition D T₀ hT₀).leftStrand c))
          (T₀ ((reposition D T₀ hT₀).rightStrand c))
          (T₀ (D.succEdge ((reposition D T₀ hT₀).leftStrand c)))
          (T₀ (D.succEdge ((reposition D T₀ hT₀).rightStrand c))) k
      rw [hl, hr]
      fin_cases k <;> first
        | exact absurd (by decide) hk4
        | exact htail _ hk
  · rcases le_or_gt m (c : ℕ) with hcm | hcm
    · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hA.2.2.2.2.2.1.2.2.2 c hcm
      have hsub : convexHull ℝ (corners (reposition D T₀ hT₀) c) ⊆ U := convexHull_min (by
        rintro y (rfl | rfl | rfl | rfl) <;> assumption) hA.1.convex
      have h5 := interior_mono hsub (node_mem_interior c (k := 5) (by decide))
      have key : ∀ k : Fin 8, 4 ≤ k → (reposition D T₀ hT₀).node c k ∈ interior U := fun k hk =>
        interior_mono hsub (node_mem_interior c hk)
      refine absurd ?_ hc
      have hI := hA.1.convex.interior
      rw [← ((reposition D T₀ hT₀).quadCentre_inner c).1, quadCentre]
      have := hI (hI (key 5 (by decide)) (key 4 (by decide)) (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num))
        (hI (key 7 (by decide)) (key 6 (by decide)) (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)) (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
      convert this using 1
      simp only [Matrix.cons_val]
      module
    · obtain ⟨a, b, p, q⟩ := hAT.2.2.2.2.2.2.2.2 c c rfl hcm
      have := (node_congr a b p q).1
      unfold DrawnDiagram.ladderMid
      rw [this]
      rfl

end FloerLinks.InnerMoves

end
