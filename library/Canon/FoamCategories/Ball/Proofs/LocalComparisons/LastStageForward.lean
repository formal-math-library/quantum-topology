/-
The directions of the last stage of a motion inside a disc.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Inside
import Canon.Lemmas.FloerLinks.InnerMoves.Shrunk
import Canon.Lemmas.FloerLinks.InnerMoves.Slides
import Canon.Lemmas.FloerLinks.SameLink.TrackEnd

/-!
# The directions of the last stage

At the last stage of a straightening motion the moved pieces run forwards on their segments when
the homeomorphism carries the segments forwards, and crossings outside the disc keep their
numbers when it fixes the points there.

## Main results

* `FloerLinks.InnerMoves.exists_pos_smul_of_carriesForwards`: the moved pieces run forwards.
* `FloerLinks.InnerMoves.eq_of_crossing_outside`: crossings outside keep their numbers.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

variable {D D' : DrawnDiagram} {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {S : Fin D'.numEdges → Finset ℝ}
  {F : ℝ × ℝ → ℝ × ℝ} {r R ρ η : ℝ} {v p m : Fin D'.numCrossings → ℝ × ℝ}

/-- **Forwards.**  When the placement that followed the motion undoes the homeomorphism up to
sliding along the segments, and the homeomorphism carries the segments forwards, every moved
piece runs forwards on its segment. -/
theorem exists_pos_smul_of_carriesForwards (H : IsFinalStage D D' g σ S F r R ρ η v p m)
    (hfwd : CarriesForwards D D' g) {kn : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hf : IsFollowedBy (cutDiagram D' S H.repair.cuts.toIsCuts)
      (cutDiagram D' S H.repair.cuts.toIsCuts).tail
      (fun q => movedPoint D' F p m η (parent q) (start q)) (Homeomorph.refl _) kn)
    (hG : ∀ e, (g.trans kn.symm) (D.tail e) = D.tail e ∧
      (g.trans kn.symm) '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e))
    {a : Fin D.numEdges} (q : Fin (cutPieces D' S).card)
    (ha : segment ℝ (movedPoint D' F p m η (parent q) (start q))
      (movedPoint D' F p m η (parent q) (stop q)) ⊆ segment ℝ (D.tail a) (D.head a)) :
    ∃ t : ℝ, 0 < t ∧ movedPoint D' F p m η (parent q) (stop q) -
      movedPoint D' F p m η (parent q) (start q) = t • (D.head a - D.tail a) := by
  classical
  have hS := H.repair.cuts.toIsCuts
  set C := cutDiagram D' S hS with hC
  set T : Fin C.numEdges → ℝ × ℝ := fun i => movedPoint D' F p m η (parent i) (start i) with hT
  have hnext : T (C.succEdge q) = movedPoint D' F p m η (parent q) (stop q) :=
    H.repair.moved_head q
  obtain ⟨-, h0, -, -, hl, h1, -⟩ := hS.piece_spec q
  obtain ⟨φ, hc, hm, f₀, f₁, he⟩ := hf q
  obtain ⟨s₀, hs₀, es⟩ := mem_segment_iff.1 (ha (left_mem_segment ℝ _ _))
  obtain ⟨t₀, ht₀, et⟩ := mem_segment_iff.1 (ha (right_mem_segment ℝ _ _))
  have hne : t₀ ≠ s₀ := fun h => SameLink.succEdge_ne C q
    (H.repair.isPosition.injective (show T (C.succEdge q) = T q by rw [hnext, ← et, h, es]))
  have key : ∀ u ∈ Icc (0 : ℝ) 1, kn (point D a (lineMap s₀ t₀ u)) =
      point D' (parent q) (lineMap (start q) (stop q) (φ u)) := fun u hu => by
    have h := he u hu
    rw [C.tail_succEdge q] at h
    change kn (lineMap (T q) (T (C.succEdge q)) u) =
      lineMap (point D' (parent q) (start q)) (point D' (parent q) (stop q)) (φ u) at h
    rw [hnext, ← et, show T q = point D a s₀ from es.symm, lineMap_point, lineMap_point] at h
    exact h
  -- a free point inside the piece
  obtain ⟨z, hz, hzbad⟩ := (Ioo_infinite hl).exists_notMem_finset
    (Finset.univ.image (overParam D') ∪ Finset.univ.image (underParam D'))
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at hzbad
  have hzI : z ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hz.1, hz.2.trans_le h1⟩
  have hfree : point D' (parent q) z ∈ freeSupport D' := by
    refine point_mem_freeSupport (Ioo_subset_Icc_self hzI) fun c r' hr' hrc hzr => ?_
    subst hzr
    rcases eq_over_or_under (c := c) (a := parent q)
      (mem_segment_iff.2 ⟨z, Ioo_subset_Icc_self hzI, hrc⟩) with h | h <;> rw [h] at hrc
    · exact hzbad.1 c (point_injective _ hrc).symm
    · exact hzbad.2 c (point_injective _ (hrc.trans (point_overParam c))).symm
  have hline : ∀ y ∈ Icc (start q) (stop q), (y - start q) / (stop q - start q) ∈ Icc (0 : ℝ) 1 ∧
      lineMap (start q) (stop q) ((y - start q) / (stop q - start q)) = y := fun y hy =>
    ⟨⟨div_nonneg (sub_nonneg.2 hy.1) (sub_pos.2 hl).le,
      (div_le_one (sub_pos.2 hl)).2 (by linarith [hy.2])⟩, by
      rw [lineMap_apply_module', smul_eq_mul, div_mul_cancel₀ _ (sub_pos.2 hl).ne',
        sub_add_cancel]⟩
  obtain ⟨hvI, hv⟩ := hline z (Ioo_subset_Icc_self hz)
  obtain ⟨u, hu, hφu⟩ := intermediate_value_Icc zero_le_one hc
    (show _ ∈ Icc (φ 0) (φ 1) by rw [f₀, f₁]; exact hvI)
  have hu' : u ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hu.1.lt_of_ne fun h => ?_, hu.2.lt_of_ne fun h => ?_⟩
    · rw [← h, f₀, eq_comm, div_eq_zero_iff] at hφu
      rcases hφu with h | h <;> linarith [hz.1]
    · rw [h, f₁, eq_comm, div_eq_one_iff_eq (sub_pos.2 hl).ne'] at hφu
      linarith [hz.2]
  have hw : lineMap s₀ t₀ u ∈ Ioo (0 : ℝ) 1 := by
    simp only [lineMap_apply_module, smul_eq_mul]
    rcases hne.lt_or_gt with h | h <;> constructor <;>
      nlinarith [hu'.1, hu'.2, hs₀.1, hs₀.2, ht₀.1, ht₀.2]
  -- the point that goes there
  obtain ⟨θ, hθc, hθm, θ₀, θ₁, hθ⟩ := exists_segment_param hG a
  obtain ⟨x, hx, hxw⟩ := intermediate_value_Icc zero_le_one hθc.continuousOn
    (show lineMap s₀ t₀ u ∈ Icc (θ 0) (θ 1) by rw [θ₀, θ₁]; exact Ioo_subset_Icc_self hw)
  have hgk : ∀ y ∈ Icc (0 : ℝ) 1, g (point D a y) = kn (point D a (θ y)) := fun y hy =>
    (kn.apply_symm_apply _).symm.trans (congrArg kn (hθ y hy))
  have hgx : g (point D a x) = point D' (parent q) z := by
    rw [hgk x hx, hxw, key u hu, hφu, hv]
  have hx' : x ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hx.1.lt_of_ne fun h => ?_, hx.2.lt_of_ne fun h => ?_⟩
    · rw [← h, θ₀] at hxw; exact hw.1.ne hxw
    · rw [h, θ₁] at hxw; exact hw.2.ne hxw.symm
  obtain ⟨e', s, hs, hes, hev⟩ := hfwd a x hx' (hgx.symm ▸ hfree)
  have hsz : e' = parent q ∧ s = z := by
    have h : point D' e' s = point D' (parent q) z := hes.symm.trans hgx
    by_cases hee : e' = parent q
    · subst hee
      exact ⟨rfl, point_injective _ h⟩
    exfalso
    rcases point_eq_cases hee (Ico_subset_Icc_self hs) (Ioo_subset_Icc_self hzI) h with
      ⟨-, g' | g'⟩ | ⟨c, ⟨-, -, -, g'⟩ | ⟨-, -, -, g'⟩⟩
    · exact hzI.1.ne' g'
    · exact hzI.2.ne g'
    · exact hzbad.2 c g'.symm
    · exact hzbad.1 c g'.symm
  obtain ⟨rfl, rfl⟩ := hsz
  -- a later point that goes into the piece
  have hcont : Continuous fun y => g (point D a y) :=
    g.continuous.comp AffineMap.lineMap_continuous
  have hclosed : IsClosed (point D' (parent q) '' Icc (stop q) 1) :=
    (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hnot : g (point D a x) ∉ point D' (parent q) '' Icc (stop q) 1 := by
    rintro ⟨y, hy, hy'⟩
    linarith [point_injective _ (hy'.trans hgx), hy.1, hz.2]
  obtain ⟨x', ⟨⟨s', hs', hx's'⟩, hx'not⟩, hx'gt, hx'1⟩ := ((hev.and
    ((hcont.continuousAt.eventually_mem (hclosed.isOpen_compl.mem_nhds hnot)).filter_mono
      nhdsWithin_le_nhds)).and (Ioo_mem_nhdsGT hx'.2)).exists
  have hs'q : s' < stop q :=
    lt_of_not_ge fun h => hx'not ⟨s', ⟨h, hs'.2⟩, hx's'.symm⟩
  obtain ⟨hvI', hv'⟩ := hline s' ⟨(hz.1.trans hs'.1).le, hs'q.le⟩
  obtain ⟨u', hu₁, hφu'⟩ := intermediate_value_Icc zero_le_one hc
    (show _ ∈ Icc (φ 0) (φ 1) by rw [f₀, f₁]; exact hvI')
  have huu : u < u' := by
    by_contra h
    have := hm.monotoneOn hu₁ hu (not_lt.1 h)
    rw [hφu, hφu', div_le_div_iff_of_pos_right (sub_pos.2 hl)] at this
    linarith [hs'.1]
  have hx'I : x' ∈ Icc (0 : ℝ) 1 := ⟨(hx'.1.trans hx'gt).le, hx'1.le⟩
  have hw' : θ x' = lineMap s₀ t₀ u' := by
    refine point_injective a (kn.injective ?_)
    rw [← hgk x' hx'I, key u' hu₁, hφu', hv', hx's']
  have hlt := hθm hx hx'I hx'gt
  rw [hxw, hw', lineMap_apply_module', lineMap_apply_module', smul_eq_mul, smul_eq_mul] at hlt
  refine ⟨t₀ - s₀, by nlinarith, ?_⟩
  rw [← et, ← es, point_eq, point_eq, add_sub_add_left_eq_sub, ← sub_smul]

/-- The point of a crossing determines it. -/
theorem crossPt_injective : Function.Injective (crossPt D) := fun c c' h => by
  have h' : crossPt D c' ∈ segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) :=
    h ▸ (crossPt_mem c).1
  rcases eq_over_or_under h' with e | e
  · exact Sum.inl_injective (D.crossing_injective (a₁ := .inl c) (a₂ := .inl c') e)
  · exact absurd (D.crossing_injective (a₁ := .inl c) (a₂ := .inr c') e) Sum.inl_ne_inr

variable {U : Set (ℝ × ℝ)} {n : ℕ}

/-- **Crossings outside keep their numbers** under a homeomorphism that fixes the points outside
the disc. -/
theorem eq_of_crossing_outside (H : IsFinalStage D D' g σ S F r R ρ η v p m)
    (hagree : AgreeOutside D D' U n) (hg : ∀ x ∉ interior U, g x = x)
    (c : Fin D.numCrossings) : ((c : ℕ) < n → (σ c : ℕ) = c) ∧ (n ≤ (c : ℕ) → n ≤ (σ c : ℕ)) := by
  obtain ⟨-, -, -, -, -, hfit, hfit', -, hcor⟩ := hagree
  have key : ∀ c : Fin D.numCrossings, (c : ℕ) < n → (σ c : ℕ) = c := fun c hc => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hcor c ⟨c, hc.trans_le hfit'.1⟩ rfl hc
    obtain ⟨ho, hu⟩ := crossPt_mem c
    rw [h₁, h₂] at ho
    rw [h₃, h₄] at hu
    have hX : crossPt D c ∉ interior U := fun hi =>
      eq_empty_iff_forall_notMem.1 (hfit.2.2.1 c hc) _
        ⟨segment_subset_convexHull (by simp [FoamCat.corners]) (by simp [FoamCat.corners])
          (crossPt_mem c).1, hi⟩
    have h := (H.map_crossPt c).symm.trans ((hg _ hX).trans (eq_crossPt ho hu))
    rw [crossPt_injective h]
  refine ⟨key c, fun hc => not_lt.1 fun hlt => ?_⟩
  have h := key ⟨σ c, hlt.trans_le hfit.1⟩ hlt
  have hcc := congrArg Fin.val (σ.injective (Fin.ext h))
  simp only at hcc
  omega

end FloerLinks.InnerMoves
