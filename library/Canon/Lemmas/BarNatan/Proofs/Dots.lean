/-
Dots and handles on the strands of a smoothing.
-/
import Canon.Lemmas.BarNatan.DiskCob3.SmoothCurve
import Canon.Lemmas.BarNatan.DiskCob3l.Lift
import Canon.Lemmas.BarNatan.Proofs.StrandPotential
import Canon.Lemmas.BarNatan.Proofs.StrandSides

/-!
# Dots and handles

A circle that splits off a strand and merges with it again leaves a handle on the strand.  Dots
tell the strands of a smoothing apart: merging a circle with one strand and with another one differ
by the dots on the two strands, and the strand at a given point `b` of the boundary carries no dot.

## Main definitions

* `BarNatan.DiskCob3l.handleAt S z`: the handle on the strand at the point `z`.
* `BarNatan.DiskCob3l.handle hb S`: the handle on the strand at the end `b`.
* `BarNatan.DiskCob3l.dotAt hb S z`: the dot on the strand at the point `z`.

## Main results

* `BarNatan.DiskCob3l.handle_comm`: the handle at the end `b` commutes with all morphisms.
* `BarNatan.DiskCob3l.IsDot.comp`, `BarNatan.DiskCob3l.IsDot.comp_traceIso`: dots move along
  vertical lines, and homeomorphisms of a smaller disc carry them along.
-/

open Set Metric Topology CategoryTheory Filter

noncomputable section

namespace BarNatan.DiskCob3l

open DiskCob3

variable {B W : Set ℂ} {S S' T T' : DiskCob3 B} {C : Set (ℂ × ℝ)} {D D' : Set ℂ} {g g' : ℂ ≃ₜ ℂ}
  {b z : ℂ}

/-! ### The handle at a point -/

/-- The handle on a strand is the same in all windows. -/
theorem split_comp_merge_eq_of_mem (hg : IsStrand S g) (hg' : IsStrand S g') (hz : z ∈ S.curve)
    (hzg : z ∈ g '' ball 0 1) (hzg' : z ∈ g' '' ball 0 1) (h : AddsDisc S T D)
    (h' : AddsDisc S T' D') (hD : D ⊆ g '' ball 0 1) (hD' : D' ⊆ g' '' ball 0 1) :
    split g h ≫ merge g h = split g' h' ≫ merge g' h' := by
  obtain ⟨w, hw0, hw, -, hwS⟩ := exists_window S
    (hg.image_subset (image_mono ball_subset_closedBall hzg))
    (inter_mem (image_ball_mem_nhds g hzg) (image_ball_mem_nhds g' hzg'))
  have hw' : IsStrand S w := ⟨hw.trans inter_subset_right, hwS hz⟩
  obtain ⟨U, E, hE, hEw⟩ := hw'.exists_addsDisc
  have hwb := (image_mono ball_subset_closedBall).trans hw
  obtain ⟨h2, h3⟩ := merge_eq_merge hE hg hw' (fun x hx => (hwb hx).1.1) hEw
  obtain ⟨h4, h5⟩ := merge_eq_merge hE hg' hw' (fun x hx => (hwb hx).1.2) hEw
  rw [split_merge hg h hE hD fun x hx => (hwb (hEw hx)).1.1,
    split_merge hg' h' hE hD' fun x hx => (hwb (hEw hx)).1.2, ← h2, ← h3, h4, h5]

/-- The morphism `c` is the handle on the strand at the point `z`. -/
def IsHandleAt (S : DiskCob3 B) (z : ℂ) (c : (proj B).obj S ⟶ (proj B).obj S) : Prop :=
  ∀ g, IsStrand S g → z ∈ g '' ball 0 1 → ∀ (T : DiskCob3 B) (D : Set ℂ) (h : AddsDisc S T D),
    D ⊆ g '' ball 0 1 → split g h ≫ merge g h = c

theorem exists_isHandleAt (hz : z ∈ S.curve) : ∃ c, IsHandleAt S z c := by
  by_cases hex : ∃ (g : ℂ ≃ₜ ℂ) (T : DiskCob3 B) (D : Set ℂ) (_ : AddsDisc S T D), IsStrand S g ∧
      z ∈ g '' ball 0 1 ∧ D ⊆ g '' ball 0 1
  · obtain ⟨g, T, D, h, hg, hzg, hD⟩ := hex
    exact ⟨split g h ≫ merge g h, fun g' hg' hzg' T' D' h' hD' =>
      split_comp_merge_eq_of_mem hg' hg hz hzg' hzg h' h hD' hD⟩
  · exact ⟨0, fun g hg hzg T D h hD => absurd ⟨g, T, D, h, hg, hzg, hD⟩ hex⟩

open Classical in
/-- The handle on the strand at the point `z`. -/
def handleAt (S : DiskCob3 B) (z : ℂ) : (proj B).obj S ⟶ (proj B).obj S :=
  if hz : z ∈ S.curve then (exists_isHandleAt hz).choose else 0

theorem split_comp_merge_eq_handleAt (h : AddsDisc S T D) (hg : IsStrand S g)
    (hD : D ⊆ g '' ball 0 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w.im = 0) :
    split g h ≫ merge g h = handleAt S (g w) := by
  have hz : g w ∈ S.curve := (hg.mem_iff w (ball_subset_closedBall hw)).2 hw0
  rw [handleAt, dif_pos hz]
  exact (exists_isHandleAt hz).choose_spec g hg (mem_image_of_mem g hw) T D h hD

theorem handleAt_eq_of_isStrand (hg : IsStrand S g) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hw0 : w.im = 0) : handleAt S (g w) = handleAt S (g 0) := by
  obtain ⟨T, D, h, hD⟩ := hg.exists_addsDisc
  rw [← split_comp_merge_eq_handleAt h hg hD hw hw0,
    split_comp_merge_eq_handleAt h hg hD (mem_ball_self one_pos) rfl]

/-- Handles move along vertical lines. -/
theorem handleAt_comp (hC : IsCobordism S S' C) (hW : IsClosed W) (vC : IsVerticalOff W C)
    (hz : z ∈ S.curve) (hz1 : z ∈ ball (0 : ℂ) 1) (hzW : z ∉ W) :
    handleAt S z ≫ (proj B).map (DiskCob3.homMk C hC) =
      (proj B).map (DiskCob3.homMk C hC) ≫ handleAt S' z := by
  obtain ⟨g, rfl, hgW, -, hgS⟩ := exists_window S hz1 (hW.isOpen_compl.mem_nhds hzW)
  have hg : IsStrand S g := ⟨hgW.trans inter_subset_right, hgS hz⟩
  have hgW' : Disjoint W (g '' closedBall 0 1) := disjoint_right.2 fun x hx => (hgW hx).1
  have hg' := hg.of_isVerticalOff hgW' vC hC
  obtain ⟨T, D, h, hD⟩ := hg.exists_addsDisc
  obtain ⟨T', h', f, -, -, hf⟩ := exists_square h hC hW vC
    (hgW'.mono_right (hD.trans (image_mono ball_subset_closedBall)))
  obtain ⟨h1, h2⟩ := hf g hg hgW' hD
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [← split_comp_merge_eq_handleAt h hg hD h0 rfl,
    ← split_comp_merge_eq_handleAt h' hg' hD h0 rfl, Category.assoc, h1, ← Category.assoc, h2,
    Category.assoc]

/-! ### Dots -/

/-- The potential of the strands that vanishes at the point `b` of the boundary. -/
structure IsDot (b : ℂ) (S : DiskCob3 B) (e : ℂ → ((proj B).obj S ⟶ (proj B).obj S)) : Prop
    extends IsPotential S e where
  marked : e b = 0

theorem exists_isDot (hb : b ∈ B) (S : DiskCob3 B) : ∃ e, IsDot b S e := by
  obtain ⟨e, he⟩ := exists_isPotential ⟨b, mem_curve S hb⟩
  refine ⟨fun z => e z - e b, ⟨fun hA hAS _ _ hx hy => ?_, fun hg hg' _ _ h hD hD' => ?_⟩,
    sub_self _⟩
  · rw [he.eq_of_isPreconnected hA hAS hx hy]
  · rw [sub_sub_sub_cancel_right, he.merge_sub hg hg' h hD hD']

variable {e : ℂ → ((proj B).obj S ⟶ (proj B).obj S)}

theorem IsPotential.eq_of_isStrand (he : IsPotential S e) (hg : IsStrand S g) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w.im = 0) : e (g w) = e (g 0) := by
  obtain ⟨A, hA, hAc, h, h'⟩ := hg.exists_isPreconnected hw hw0
  exact he.eq_of_isPreconnected hAc hA h h'

/-- **Dots move along vertical lines.** -/
theorem IsDot.comp (hb : b ∈ B) {e' : ℂ → ((proj B).obj S' ⟶ (proj B).obj S')} (he : IsDot b S e)
    (he' : IsDot b S' e') (hC : IsCobordism S S' C) (hW : IsClosed W) (hW1 : W ⊆ ball 0 1)
    (vC : IsVerticalOff W C) (hO : IsPreconnected (ball 0 1 \ W)) (hz : z ∈ S.curve) (hzW : z ∉ W) :
    e z ≫ (proj B).map (DiskCob3.homMk C hC) = (proj B).map (DiskCob3.homMk C hC) ≫ e' z := by
  obtain ⟨ρ, -, hρ⟩ := exists_push S hW hW1
  have hρ' : ∀ z ∈ S.curve, z ∉ W → e z = e (ρ z) ∧ e' z = e' (ρ z) ∧ ρ z ∈ S.curve ∧
      ρ z ∈ ball 0 1 \ W := fun z hz hzW => by
    obtain ⟨h1, A, hA, hAc, h2, h3, -, h4⟩ := hρ z hz
    have hAW : ∀ x ∈ A, x ∉ W := fun x hx => disjoint_left.1 (h4 hzW) hx
    have hA' : A ⊆ S'.curve := fun x hx =>
      (hC.mem_curve_iff_of_isVerticalOff vC (hAW x hx)).1 (hA hx)
    exact ⟨he.eq_of_isPreconnected hAc hA h2 h3, he'.eq_of_isPreconnected hAc hA' h2 h3, hA h3, h1,
      hAW _ h3⟩
  have hbW : b ∉ W := fun h => (mem_ball_zero_iff.1 (hW1 h)).ne
    (mem_sphere_zero_iff_norm.1 (S.subset_sphere hb))
  obtain ⟨h1, h1', h2, h3⟩ := hρ' z hz hzW
  obtain ⟨h4, h4', h5, h6⟩ := hρ' b (mem_curve S hb) hbW
  have hgW : ∀ g : ℂ ≃ₜ ℂ, g '' closedBall 0 1 ⊆ ball 0 1 \ W →
      Disjoint W (g '' closedBall 0 1) := fun g hg => disjoint_right.2 fun x hx => (hg hx).2
  have key := eq_of_isStrand (S := S) (κ := fun z => e z ≫ (proj B).map (DiskCob3.homMk C hC) -
    (proj B).map (DiskCob3.homMk C hC) ≫ e' z) (isOpen_ball.sdiff hW) hO sdiff_subset
    (fun g hg hgO w hw hw0 => ?_) (fun g g' hg hg' hgO hgO' T D h hD hD' => ?_) h2 h3 h5 h6
  · rw [← h1, ← h1', ← h4, ← h4', he.marked, he'.marked, Limits.zero_comp, Limits.comp_zero,
      sub_zero, sub_eq_zero] at key
    exact key
  · simp only [he.eq_of_isStrand hg hw hw0,
      he'.eq_of_isStrand (hg.of_isVerticalOff (hgW g hgO) vC hC) hw hw0]
  · obtain ⟨T', h', f, hf1, -, hf⟩ := exists_square h hC hW vC
      ((hgW g hgO).mono_right (hD.trans (image_mono ball_subset_closedBall)))
    have e1 := he.merge_sub hg hg' h hD hD'
    have e2 := he'.merge_sub (hg.of_isVerticalOff (hgW g hgO) vC hC)
      (hg'.of_isVerticalOff (hgW g' hgO') vC hC) h' hD hD'
    have e3 : (merge g h - merge g' h) ≫ (proj B).map (DiskCob3.homMk C hC) =
        (proj B).map f ≫ (merge g h' - merge g' h') := by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, (hf g hg (hgW g hgO) hD).1,
        (hf g' hg' (hgW g' hgO') hD').1]
    rw [e1, e2, ← Category.assoc ((proj B).map f), ← Functor.map_comp, ← hf1, Functor.map_comp,
      Category.assoc, Category.assoc] at e3
    have e4 := death_cancel h hg hD e3
    rw [Preadditive.sub_comp, Preadditive.comp_sub] at e4
    exact sub_eq_sub_iff_sub_eq_sub.1 e4

/-- Only one potential vanishes at the point `b`. -/
theorem IsDot.unique (hb : b ∈ B) {e' : ℂ → ((proj B).obj S ⟶ (proj B).obj S)} (he : IsDot b S e)
    (he' : IsDot b S e') (hz : z ∈ S.curve) : e z = e' z := by
  have h := he.comp hb he' (isCobordism_curtain S) isClosed_empty (empty_subset _)
    (fun w _ s _ t ht hw => ⟨hw.1, ht⟩)
    (by rw [sdiff_empty]; exact (convex_ball 0 1).isPreconnected) hz (notMem_empty z)
  rwa [← id_eq_homMk, (proj B).map_id, Category.comp_id, Category.id_comp] at h

/-- **Dots are carried by homeomorphisms** of a smaller disc. -/
theorem IsDot.comp_traceIso {k : ℂ ≃ₜ ℂ} (hb : b ∈ B)
    {e' : ℂ → ((proj B).obj S' ⟶ (proj B).obj S')} (he : IsDot b S e) (he' : IsDot b S' e')
    (hS : Carries k S S') (hz : z ∈ S.curve) :
    e z ≫ (proj B).map (traceIso hS).hom = (proj B).map (traceIso hS).hom ≫ e' (k z) := by
  let τ := (proj B).mapIso (traceIso hS)
  have hτ : τ.inv ≫ (proj B).map (traceIso hS).hom = 𝟙 _ := τ.inv_hom_id
  have key : IsDot b S fun z => τ.hom ≫ e' (k z) ≫ τ.inv := by
    refine ⟨⟨fun hA hAS _ _ hx hy => ?_, fun {g g'} hg hg' T D h hD hD' => ?_⟩, ?_⟩
    · rw [he'.eq_of_isPreconnected (hA.image k k.continuous.continuousOn)
        (hS.image_eq ▸ image_mono hAS) (mem_image_of_mem k hx) (mem_image_of_mem k hy)]
    · obtain ⟨T', hT⟩ := hS.isInner.exists_carries T
      have hkD : ∀ g : ℂ ≃ₜ ℂ, D ⊆ g '' ball 0 1 → k '' D ⊆ g.trans k '' ball 0 1 := fun g hD =>
        (image_mono hD).trans (image_comp k g _).superset
      obtain ⟨h1, -, h2, -⟩ := trace_merge_trace h hg hD hS hT (h.image hS hT)
      obtain ⟨-, -, h3, -⟩ := trace_merge_trace h hg' hD' hS hT (h.image hS hT)
      have h4 := he'.merge_sub (hg.image hS) (hg'.image hS) (h.image hS hT) (hkD g hD) (hkD g' hD')
      rw [← cancel_mono ((proj B).map (traceIso hS).hom), Preadditive.sub_comp, ← h2, ← h3,
        ← Preadditive.comp_sub, h4, ← Category.assoc, ← (proj B).map_comp, h1, (proj B).map_comp,
        ← Preadditive.comp_sub, ← Preadditive.sub_comp]
      simp only [Category.assoc, hτ, Category.comp_id]
      rfl
    · obtain ⟨r, hr, h⟩ := hS.isInner
      rw [h b (hr.trans_eq (mem_sphere_zero_iff_norm.1 (S.subset_sphere hb)).symm), he'.marked,
        Limits.zero_comp, Limits.comp_zero]
  rw [he.unique hb key hz, Category.assoc, Category.assoc, hτ, Category.comp_id]
  rfl

theorem IsDot.eventually (he : IsDot b S e) (hb : b ∈ B) : ∀ᶠ s : ℝ in 𝓝[<] 1, e (s • b) = 0 := by
  obtain ⟨r, hr, h⟩ := exists_ray S hb
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  rw [← he.marked]
  refine he.eq_of_isPreconnected (A := (fun t : ℝ => t • b) '' Ioc r 1)
    (isPreconnected_Ioc.image _ (by fun_prop)) ?_ ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
    ⟨1, ⟨hr, le_rfl⟩, one_smul ℝ b⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.2.lt_or_eq with ht' | rfl
  · exact (h t ⟨ht.1, ht'⟩).1
  · simpa only [one_smul] using mem_curve S hb

variable (hb : b ∈ B)

/-- The dot on the strand at a point; the strand at the end `b` carries none. -/
def dotAt (S : DiskCob3 B) : ℂ → ((proj B).obj S ⟶ (proj B).obj S) :=
  (exists_isDot hb S).choose

theorem isDot_dotAt (S : DiskCob3 B) : IsDot b S (dotAt hb S) :=
  (exists_isDot hb S).choose_spec

include hb in
theorem exists_handle (S : DiskCob3 B) : ∃ c, ∀ᶠ s : ℝ in 𝓝[<] 1, handleAt S (s • b) = c := by
  obtain ⟨r, hr, h⟩ := exists_ray S hb
  obtain ⟨s, hs, hs'⟩ := exists_between hr
  refine ⟨handleAt S (s • b), ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  refine eq_of_isPreconnected (fun g hg w hw hw0 => handleAt_eq_of_isStrand hg hw hw0)
    (A := (fun t : ℝ => t • b) '' Ioo r 1) (isPreconnected_Ioo.image _ (by fun_prop)) ?_
    (mem_image_of_mem _ ht) (mem_image_of_mem _ ⟨hs, hs'⟩)
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- The handle on the strand at the end `b`. -/
def handle (S : DiskCob3 B) : (proj B).obj S ⟶ (proj B).obj S :=
  (exists_handle hb S).choose

theorem eventually_handleAt (S : DiskCob3 B) :
    ∀ᶠ s : ℝ in 𝓝[<] 1, handleAt S (s • b) = handle hb S :=
  (exists_handle hb S).choose_spec

/-- **The handle at the end `b` is natural.** -/
theorem handle_comp (f : S ⟶ S') :
    handle hb S ≫ (proj B).map f = (proj B).map f ≫ handle hb S' := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  obtain ⟨r, hr, h⟩ := hC.exists_wall
  obtain ⟨r', hr', h'⟩ := exists_ray S hb
  have h0 : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ioo (max (max r r') 0) 1 :=
    Ioo_mem_nhdsLT (max_lt (max_lt hr hr') one_pos)
  obtain ⟨s, hs, h1, h2⟩ :=
    (h0.and ((eventually_handleAt hb S).and (eventually_handleAt hb S'))).exists
  obtain ⟨hs1, hs0⟩ := max_lt_iff.1 hs.1
  obtain ⟨hs1, hs1'⟩ := max_lt_iff.1 hs1
  rw [← h1, ← h2]
  refine handleAt_comp hC (W := closedBall 0 r) isClosed_closedBall
    (fun z hz => h z (by simpa using hz)) (h' s ⟨hs1', hs.2⟩).1 (h' s ⟨hs1', hs.2⟩).2 ?_
  rw [mem_closedBall_zero_iff, not_le, norm_smul, mem_sphere_zero_iff_norm.1 (S.subset_sphere hb),
    mul_one, Real.norm_of_nonneg hs0.le]
  exact hs1

/-- The handle at the end `b` commutes with all morphisms. -/
theorem handle_comm (x : (proj B).obj S ⟶ (proj B).obj S') :
    handle hb S ≫ x = x ≫ handle hb S' := by
  induction mem_closure_homMk x using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨C, hC, rfl⟩ := hx
    exact handle_comp hb (DiskCob3.homMk C hC)
  | zero => rw [Limits.comp_zero, Limits.zero_comp]
  | add x y _ _ hx hy => rw [Preadditive.comp_add, Preadditive.add_comp, hx, hy]
  | neg x _ hx => rw [Preadditive.comp_neg, Preadditive.neg_comp, hx]

end BarNatan.DiskCob3l

end
