/-
The relations between dots and handles.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.Sphere
import Canon.Lemmas.BarNatan.Proofs.StrandTube
import Canon.Lemmas.BarNatan.Proofs.TestCircle

/-!
# The relations between dots and handles

## Main results

For a point `b` of the boundary let `h` be the handle on the strand at `b`, and for a point `z` of a
smoothing let `e z` be the dot on the strand at `z`.

* `BarNatan.DiskCob3l.handleAt_eq`: the handle on the strand at `z` is `h + 2 e z`.
* `BarNatan.DiskCob3l.saddle_comp_reverse`: a saddle between the strands at `z` and `w`, followed by
  the same saddle back, is `e z + e w + h`.
* `BarNatan.DiskCob3l.dotAt_comp_saddle`: before the saddle `e z` and `e w` are the same.
* `BarNatan.DiskCob3l.dotAt_comm`: dots commute.
* `BarNatan.DiskCob3l.dotAt_comp_dotAt`: the square of `e z` is `-h (e z)`.
* `BarNatan.DiskCob3l.birth_comp_dotAt_comp_death`: a sphere with one dot may be removed.
-/

open Set Metric Topology CategoryTheory Filter

noncomputable section

namespace BarNatan.DiskCob3l

open DiskCob3

variable {B : Set ℂ} {S S' T T' : DiskCob3 B} {C : Set (ℂ × ℝ)} {D D' : Set ℂ} {g g' k : ℂ ≃ₜ ℂ}
  {a : ℝ} {b z w : ℂ} (hb : b ∈ B)

theorem dotAt_eq_of_isStrand (hg : IsStrand S g) (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w.im = 0) :
    dotAt hb S (g w) = dotAt hb S (g 0) :=
  (isDot_dotAt hb S).eq_of_isStrand hg hw hw0

/-- Dots do not change along a strand. -/
theorem dotAt_eq_of_isPreconnected {A : Set ℂ} (hA : IsPreconnected A) (hAS : A ⊆ S.curve)
    (hz : z ∈ A) (hw : w ∈ A) : dotAt hb S z = dotAt hb S w :=
  (isDot_dotAt hb S).eq_of_isPreconnected hA hAS hz hw

/-- Every strand has points in the open disc. -/
theorem exists_dotAt_eq (hz : z ∈ S.curve) :
    ∃ w ∈ S.curve, w ∈ ball (0 : ℂ) 1 ∧ dotAt hb S z = dotAt hb S w := by
  obtain ⟨ρ, -, h⟩ := exists_push S isClosed_empty (empty_subset _)
  obtain ⟨h1, A, hA, hAc, h2, h3, -⟩ := h z hz
  exact ⟨_, hA h3, h1, dotAt_eq_of_isPreconnected hb hAc hA h2 h3⟩

/-- Dots move along vertical lines off a disc. -/
theorem dotAt_comp {K : Set ℂ} (hC : IsCobordism S S' C)
    (hK : ∃ n : ℂ ≃ₜ ℂ, n '' closedBall 0 1 = K) (hK1 : K ⊆ ball 0 1) (vC : IsVerticalOff K C)
    (hz : z ∈ S.curve) (hzK : z ∉ K) :
    dotAt hb S z ≫ (proj B).map (DiskCob3.homMk C hC) =
      (proj B).map (DiskCob3.homMk C hC) ≫ dotAt hb S' z := by
  refine (isDot_dotAt hb S).comp hb (isDot_dotAt hb S') hC ?_ hK1 vC
    (isPreconnected_sdiff_disc hK isOpen_ball (convex_ball 0 1).isPreconnected hK1) hz hzK
  obtain ⟨n, rfl⟩ := hK
  exact n.isClosedMap _ isClosed_closedBall

/-- Dots are carried by homeomorphisms of a smaller disc. -/
theorem dotAt_comp_traceIso (hS : Carries k S S') (hz : z ∈ S.curve) :
    dotAt hb S z ≫ (proj B).map (traceIso hS).hom =
      (proj B).map (traceIso hS).hom ≫ dotAt hb S' (k z) :=
  (isDot_dotAt hb S).comp_traceIso hb (isDot_dotAt hb S') hS hz

theorem dotAt_comp_birth (h : AddsDisc S T D) (hz : z ∈ S.curve) :
    dotAt hb S z ≫ (proj B).map h.birth = (proj B).map h.birth ≫ dotAt hb T z :=
  dotAt_comp hb h.isCobordism_birth h.isDisc h.subset h.isVerticalOff_birth hz
    (disjoint_left.1 h.disjoint hz)

theorem dotAt_comp_death (h : AddsDisc S T D) (hz : z ∈ S.curve) :
    dotAt hb T z ≫ (proj B).map h.death = (proj B).map h.death ≫ dotAt hb S z :=
  dotAt_comp hb h.isCobordism_death h.isDisc h.subset h.isVerticalOff_death (h.subset_curve hz)
    (disjoint_left.1 h.disjoint hz)

theorem handleAt_comp_birth (h : AddsDisc S T D) (hz : z ∈ S.curve) (hz1 : z ∈ ball (0 : ℂ) 1) :
    handleAt S z ≫ (proj B).map h.birth = (proj B).map h.birth ≫ handleAt T z :=
  handleAt_comp h.isCobordism_birth h.isClosed h.isVerticalOff_birth hz hz1
    (disjoint_left.1 h.disjoint hz)

/-- A circle that is split off one strand and merged with another one. -/
theorem split_comp_merge_eq_sub_add (h : AddsDisc S T D) (hg : IsStrand S g) (hg' : IsStrand S g')
    (hD : D ⊆ g '' ball 0 1) (hD' : D ⊆ g' '' ball 0 1) : split g h ≫ merge g' h =
      handleAt S (g 0) - dotAt hb S (g 0) + dotAt hb S (g' 0) := by
  have h1 := (isDot_dotAt hb S).merge_sub hg hg' h hD hD'
  rw [← sub_sub_self (merge g h) (merge g' h), h1, Preadditive.comp_sub, ← Category.assoc,
    split_death h hg hD, Category.id_comp,
    split_comp_merge_eq_handleAt h hg hD (mem_ball_self one_pos) rfl]
  abel

/-- **The handle on a strand** is the handle near the end `b` plus twice the dot. -/
theorem handleAt_eq (hz : z ∈ S.curve) (hz1 : z ∈ ball (0 : ℂ) 1) :
    handleAt S z = handle hb S + 2 • dotAt hb S z := by
  have key := eq_zero_of_saddle hb
    (Q := fun S z => handle hb S + 2 • dotAt hb S z - handleAt S z) (fun S g hg w hw hw0 => ?_)
    (fun h z hz hz1 => ?_) (fun {S S' C k a} h w hw hwS => ?_) (fun S => ?_) hz hz1
  · exact (sub_eq_zero.1 key).symm
  · simp only [dotAt_eq_of_isStrand hb hg hw hw0, handleAt_eq_of_isStrand hg hw hw0]
  · simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.nsmul_comp, Preadditive.comp_nsmul, handle_comp,
      dotAt_comp_birth hb h hz, handleAt_comp_birth h hz hz1]
  · obtain ⟨T, D, hD, g, g', v, hv, hg, hg', hgD, hgD', e, e', -, h1⟩ := exists_split_comp_merge h
    have hvS : k v ∈ S.curve := e ▸ (hg.mem_iff 0 (mem_closedBall_self zero_le_one)).2 rfl
    obtain ⟨A, A', hA, hA', hAc, hAc', h2, h2', h3⟩ := h.exists_strands hw hwS hv hvS
    rw [split_comp_merge_eq_sub_add hb hD hg hg' hgD hgD',
      split_comp_merge_eq_sub_add hb hD hg' hg hgD' hgD, e, e'] at h1
    have h4 : ∀ {A x y}, A ⊆ S.curve ∩ ball 0 1 → IsPreconnected A → x ∈ A → y ∈ A →
        handle hb S + 2 • dotAt hb S x - handleAt S x =
          handle hb S + 2 • dotAt hb S y - handleAt S y := fun hA hAc hx hy => by
      rw [dotAt_eq_of_isPreconnected hb hAc (hA.trans inter_subset_left) hx hy,
        eq_of_isPreconnected (fun _ hg _ hw hw0 => handleAt_eq_of_isStrand hg hw hw0) hAc hA hx hy]
    have h5 : handle hb S + 2 • dotAt hb S (k v) - handleAt S (k v) =
        handle hb S + 2 • dotAt hb S (k (-v)) - handleAt S (k (-v)) := by
      rw [← sub_eq_zero] at h1 ⊢
      rw [← neg_eq_zero, ← h1]
      abel
    rcases h3 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩
    · exact (h4 hA hAc h2 h3).trans (h5.trans (h4 hA' hAc' h3' h2'))
    · exact (h4 hA hAc h2 h3').trans (h5.symm.trans (h4 hA' hAc' h3 h2'))
  · filter_upwards [eventually_handleAt hb S, (isDot_dotAt hb S).eventually hb] with s h1 h2
    rw [h1, h2, smul_zero, add_zero, sub_self]

/-- A circle that is split off one strand and merged with another one gives a dot on each of them
and a handle. -/
theorem split_comp_merge_eq_add (h : AddsDisc S T D) (hg : IsStrand S g) (hg' : IsStrand S g')
    (hD : D ⊆ g '' ball 0 1) (hD' : D ⊆ g' '' ball 0 1) : split g h ≫ merge g' h =
      dotAt hb S (g 0) + dotAt hb S (g' 0) + handle hb S := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  rw [split_comp_merge_eq_sub_add hb h hg hg' hD hD', handleAt_eq hb ((hg.mem_iff 0 h0).2 rfl)
    (hg.image_subset (mem_image_of_mem g h0))]
  abel

/-- **A saddle followed by the same saddle back** is a dot on each of the two strands and a
handle. -/
theorem saddle_comp_reverse (h : SaddleAt S S' C k a) (hw : ‖w‖ < 1) (hwS : k w ∈ S.curve) :
    (proj B).map (DiskCob3.homMk C h.isCobordism) ≫
        (proj B).map (reverse (DiskCob3.homMk C h.isCobordism)) =
      dotAt hb S (k w) + dotAt hb S (k (-w)) + handle hb S := by
  obtain ⟨T, D, hD, g, g', v, hv, hg, hg', hgD, hgD', e, e', h1, -⟩ := exists_split_comp_merge h
  have hvS : k v ∈ S.curve := e ▸ (hg.mem_iff 0 (mem_closedBall_self zero_le_one)).2 rfl
  obtain ⟨A, A', hA, hA', hAc, hAc', h2, h2', h3⟩ := h.exists_strands hw hwS hv hvS
  have hA1 := hA.trans inter_subset_left
  have hA1' := hA'.trans inter_subset_left
  rw [h1, split_comp_merge_eq_add hb hD hg hg' hgD hgD', e, e']
  rcases h3 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩
  · rw [dotAt_eq_of_isPreconnected hb hAc hA1 h2 h3,
      dotAt_eq_of_isPreconnected hb hAc' hA1' h2' h3']
  · rw [dotAt_eq_of_isPreconnected hb hAc hA1 h2 h3',
      dotAt_eq_of_isPreconnected hb hAc' hA1' h2' h3, add_comm (dotAt hb S (k (-v)))]

theorem exists_saddle_comp_reverse (h : SaddleAt S S' C k a) : ∃ p ∈ S.curve, ∃ q ∈ S.curve,
    (proj B).map (DiskCob3.homMk C h.isCobordism) ≫
        (proj B).map (reverse (DiskCob3.homMk C h.isCobordism)) =
      dotAt hb S p + dotAt hb S q + handle hb S := by
  obtain ⟨w, hw, hwS⟩ := h.exists_mem
  obtain ⟨A, A', -, hA', -, -, -, h2, -⟩ := h.exists_strands hw hwS hw hwS
  exact ⟨_, hwS, _, (hA' h2).1, saddle_comp_reverse hb h hw hwS⟩

/-- Dots on the two strands that a saddle joins are the same before the saddle. -/
theorem dotAt_comp_saddle (h : SaddleAt S S' C k a) (hw : ‖w‖ < 1) (hwS : k w ∈ S.curve) :
    dotAt hb S (k w) ≫ (proj B).map (DiskCob3.homMk C h.isCobordism) =
      dotAt hb S (k (-w)) ≫ (proj B).map (DiskCob3.homMk C h.isCobordism) := by
  obtain ⟨p, q, hp, hp1, hq, hq1, ⟨A, hA, hAc, h1, h2⟩, ⟨A', hA', hAc', h1', h2'⟩,
    A'', hA'', hAc'', h3, h3'⟩ := h.exists_ends hw hwS
  have hK : ∃ n : ℂ ≃ₜ ℂ, n '' closedBall 0 1 = k '' closedBall 0 (3 / 4) := by
    have h0 : (0 : ℝ) < 3 / 4 := by norm_num
    exact ⟨(Homeomorph.smulOfNeZero (3 / 4 : ℝ) h0.ne').trans k, image_smul_closedBall h0.le k⟩
  have hK1 : k '' closedBall 0 (3 / 4) ⊆ ball 0 1 :=
    (image_mono (closedBall_subset_closedBall (by norm_num))).trans h.image_subset
  have key : ∀ {x : ℂ}, 3 / 4 < ‖x‖ → k x ∉ k '' closedBall 0 (3 / 4) := fun hx h4 =>
    hx.not_ge (mem_closedBall_zero_iff.1 (k.injective.mem_set_image.1 h4))
  rw [dotAt_eq_of_isPreconnected hb hAc (hA.trans inter_subset_left) h1 h2,
    dotAt_eq_of_isPreconnected hb hAc' (hA'.trans inter_subset_left) h1' h2',
    dotAt_comp hb h.isCobordism hK hK1 h.isVerticalOff (hA h2).1 (key hp),
    dotAt_comp hb h.isCobordism hK hK1 h.isVerticalOff (hA' h2').1 (key hq),
    dotAt_eq_of_isPreconnected hb hAc'' (hA''.trans inter_subset_left) h3 h3']

/-- **Dots commute.** -/
theorem dotAt_comm (hz : z ∈ S.curve) (hw : w ∈ S.curve) :
    dotAt hb S z ≫ dotAt hb S w = dotAt hb S w ≫ dotAt hb S z := by
  obtain ⟨z, hz, hz1, e⟩ := exists_dotAt_eq hb hz
  obtain ⟨w, hw, hw1, e'⟩ := exists_dotAt_eq hb hw
  rw [e, e']
  rcases eq_or_ne w z with rfl | hne
  · rfl
  -- a small disc about `z`
  obtain ⟨r, hr, hE⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (isOpen_ball.mem_nhds hz1) (isOpen_compl_singleton.mem_nhds hne.symm))
  have hzE : z ∈ closedBall z r := mem_closedBall_self hr.le
  have hwE : w ∉ closedBall z r := fun h => (hE h).2 rfl
  have hE1 : closedBall z r ⊆ ball 0 1 := fun x hx => (hE hx).1
  have hED : ∃ n : ℂ ≃ₜ ℂ, n '' closedBall 0 1 = closedBall z r :=
    ⟨(Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft z),
      (image_image (z + ·) (r • ·) _).symm.trans (affinity_unitClosedBall hr.le z)⟩
  -- a point near the end `b`
  obtain ⟨r', hr', hray⟩ := exists_ray S hb
  have h0 : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ioo r' 1 := Ioo_mem_nhdsLT hr'
  obtain ⟨s, hs, hs0, hsE⟩ := (h0.and (((isDot_dotAt hb S).eventually hb).and
    (eventually_smul_notMem S hb isClosed_closedBall hE1))).exists
  have key := eq_of_isStrand (S := S)
    (κ := fun x => dotAt hb S z ≫ dotAt hb S x - dotAt hb S x ≫ dotAt hb S z)
    (isOpen_ball.sdiff isClosed_closedBall)
    (isPreconnected_sdiff_disc hED isOpen_ball (convex_ball 0 1).isPreconnected hE1) sdiff_subset
    (fun g hg _ w hw hw0 => by simp only [dotAt_eq_of_isStrand hb hg hw hw0])
    (fun g g' hg hg' hgO hgO' T D h hD hD' => ?_) hw ⟨hw1, hwE⟩ (hray s hs).1 ⟨(hray s hs).2, hsE⟩
  · simp only [hs0, Limits.comp_zero, Limits.zero_comp, sub_zero] at key
    exact sub_eq_zero.1 key
  · have h1 : ∀ g, IsStrand S g → g '' closedBall 0 1 ⊆ ball 0 1 \ closedBall z r →
        D ⊆ g '' ball 0 1 → dotAt hb T z ≫ merge g h = merge g h ≫ dotAt hb S z := by
      intro g hg hgO hD
      obtain ⟨C, hC, vC, e⟩ := exists_homMk_eq_merge h hg hD
      rw [← e]
      exact dotAt_comp hb hC ⟨g, rfl⟩ hg.image_subset vC (h.subset_curve hz)
        fun h2 => (hgO h2).2 hzE
    have h2 := (isDot_dotAt hb S).merge_sub hg hg' h hD hD'
    have h3 : (proj B).map h.death ≫ (dotAt hb S (g 0) - dotAt hb S (g' 0)) ≫ dotAt hb S z =
        (proj B).map h.death ≫ dotAt hb S z ≫ (dotAt hb S (g 0) - dotAt hb S (g' 0)) := by
      rw [← Category.assoc, ← h2, Preadditive.sub_comp, ← h1 g hg hgO hD, ← h1 g' hg' hgO' hD',
        ← Preadditive.comp_sub, h2, ← Category.assoc, dotAt_comp_death hb h hz, Category.assoc]
    have h4 := death_cancel h hg hD h3
    rw [Preadditive.sub_comp, Preadditive.comp_sub] at h4
    rw [← sub_eq_zero] at h4 ⊢
    rw [← neg_eq_zero, ← h4]
    abel

/-- **Two dots on a strand** are minus a dot and a handle. -/
theorem dotAt_comp_dotAt (hz : z ∈ S.curve) :
    dotAt hb S z ≫ dotAt hb S z = -(handle hb S ≫ dotAt hb S z) := by
  obtain ⟨z, hz, hz1, e⟩ := exists_dotAt_eq hb hz
  rw [e, eq_neg_iff_add_eq_zero]
  refine eq_zero_of_saddle hb (Q := fun S z => dotAt hb S z ≫ dotAt hb S z +
    handle hb S ≫ dotAt hb S z) (fun S g hg w hw hw0 => ?_) (fun h z hz _ => ?_)
    (fun {S S' C k a} h w hw hwS => ?_) (fun S => ?_) hz hz1
  · simp only [dotAt_eq_of_isStrand hb hg hw hw0]
  · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      dotAt_comp_birth hb h hz]
    simp only [← Category.assoc, dotAt_comp_birth hb h hz, handle_comp]
  · obtain ⟨A, A', hA, hA', -, -, h3, h4, -⟩ := h.exists_strands hw hwS hw hwS
    have h1 := dotAt_comp_saddle hb h hw hwS
    have h2 := congrArg (· ≫ (proj B).map (reverse (DiskCob3.homMk C h.isCobordism))) h1
    simp only [Category.assoc, saddle_comp_reverse hb h hw hwS, Preadditive.comp_add] at h2
    rw [dotAt_comm hb (hA' h4).1 (hA h3).1, ← handle_comm hb, ← handle_comm hb] at h2
    rw [← sub_eq_zero] at h2 ⊢
    rw [← h2]
    abel
  · filter_upwards [(isDot_dotAt hb S).eventually hb] with s h1
    rw [h1, Limits.comp_zero, Limits.comp_zero, add_zero]

/-- **A circle with a dot** may be removed. -/
theorem birth_comp_dotAt_comp_death (h : AddsDisc S T D) (hz : z ∈ frontier D) :
    (proj B).map h.birth ≫ dotAt hb T z ≫ (proj B).map h.death = 𝟙 _ := by
  obtain ⟨g, hg, hD⟩ := h.exists_isStrand (inter_ball_nonempty ⟨b, mem_curve S hb⟩)
  obtain ⟨S', C, k, a, w, hC, -, hw, hwS, hwD, e⟩ := h.exists_saddle hg hD
  have h1 := congrArg (proj B).map e
  have h2 := saddle_comp_reverse hb hC hw (h.subset_curve hwS)
  rw [dotAt_eq_of_isPreconnected hb h.isPreconnected_frontier
    (h.frontier_subset_curve.trans inter_subset_left) hz hwD]
  rw [(proj B).map_comp, (proj B).map_comp, (proj B).map_comp, (proj B).map_id,
    ← Category.assoc ((proj B).map (DiskCob3.homMk C _)), h2, Preadditive.add_comp,
    Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.comp_add, handle_comp hb, dotAt_comp_death hb h hwS] at h1
  simp only [← Category.assoc, h.birth_comp_death, Limits.zero_comp, zero_add, add_zero] at h1
  rw [← Category.assoc, h1]

end BarNatan.DiskCob3l

end
