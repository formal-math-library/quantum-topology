import Canon.Lemmas.DiscEmbedding.Endgame.Handle
import Canon.Lemmas.DecompositionSpace.BallToBall.Ball

/-!
# The holes of the handle seen in the closed ball

From the eye in the attaching collar the outside of a small ball is the closed unit ball, the
centre standing for infinity. The holes of the handle are seen there as disjoint compact sets
forming a null family; each shrinks in null families, the outer one because it is star shaped
about the centre, and each has an edge free of limits of holes.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

/-- The closed unit ball of `ℂ × ℂ`. -/
abbrev Sight : Type := closedBall (0 : ℂ × ℂ) 1

/-- What the unit ball shows of a set seen from the eye. -/
def sighted (A : Set (ℂ × ℂ)) : Set Sight := Subtype.val ⁻¹' (inwards eye (1 / 4) '' A)

theorem outwards_of_mem_sighted {A : Set (ℂ × ℂ)} (hA : eye ∉ A) {y : Sight}
    (hy : y ∈ sighted A) : (y : ℂ × ℂ) ≠ 0 ∧ outwards eye (1 / 4) y ∈ A := by
  obtain ⟨x, hx, he⟩ := hy
  have hxe : x ≠ eye := fun h => hA (h ▸ hx)
  rw [← he]
  exact ⟨inwards_ne_zero (by norm_num) hxe, by rwa [outwards_inwards (by norm_num) hxe]⟩

theorem mem_sighted_of_outwards {A : Set (ℂ × ℂ)} {y : Sight} (hy : (y : ℂ × ℂ) ≠ 0)
    (h : outwards eye (1 / 4) y ∈ A) : y ∈ sighted A :=
  ⟨_, h, inwards_outwards (by norm_num) hy⟩

theorem isClosed_sighted {A : Set (ℂ × ℂ)} (hA : IsCompact A) (he : eye ∉ A) :
    IsClosed (sighted A) :=
  ((hA.image_of_continuousOn (continuousOn_inwards.mono fun x hx h =>
    he ((mem_singleton_iff.1 h : x = eye) ▸ hx))).isClosed).preimage continuous_subtype_val

/-- Away from the small ball the passage into the unit ball is Lipschitz. -/
theorem norm_inwards_sub_le {x x' : ℂ × ℂ} (hx : 1 / 4 ≤ ‖x - eye‖) (hx' : 1 / 4 ≤ ‖x' - eye‖) :
    ‖inwards eye (1 / 4) x - inwards eye (1 / 4) x'‖ ≤ 12 * ‖x - x'‖ := by
  unfold inwards
  have hab : x - eye - (x' - eye) = x - x' := sub_sub_sub_cancel_right x x' eye
  revert hx hx' hab
  generalize x - eye = a, x' - eye = b
  intro hx hx' hab
  have h1 : 0 < ‖a‖ := by linarith
  have h2 : 0 < ‖b‖ := by linarith
  have h3 : |1 / 4 / ‖a‖ ^ 2 - 1 / 4 / ‖b‖ ^ 2| * ‖b‖ ≤ 8 * ‖a - b‖ := by
    have he : (1 / 4 / ‖a‖ ^ 2 - 1 / 4 / ‖b‖ ^ 2) * ‖b‖
        = (‖b‖ - ‖a‖) * (1 / 4 * (1 / (‖a‖ * ‖b‖) + 1 / ‖a‖ ^ 2)) := by
      field_simp
      ring
    have hc : 1 / (‖a‖ * ‖b‖) ≤ 16 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hd : 1 / ‖a‖ ^ 2 ≤ 16 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [← abs_of_pos h2, ← abs_mul, abs_of_pos h2, he, abs_mul, ]
    refine (mul_le_mul ((abs_sub_comm _ _).trans_le (abs_norm_sub_norm_le a b)) ?_ (abs_nonneg _)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
    · rw [abs_of_nonneg (by positivity)]
      linarith
  have h4 : 1 / 4 / ‖a‖ ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc ‖(1 / 4 / ‖a‖ ^ 2) • a - (1 / 4 / ‖b‖ ^ 2) • b‖
      = ‖(1 / 4 / ‖a‖ ^ 2) • (a - b) + (1 / 4 / ‖a‖ ^ 2 - 1 / 4 / ‖b‖ ^ 2) • b‖ := by
        congr 1; module
    _ ≤ 1 / 4 / ‖a‖ ^ 2 * ‖a - b‖ + |1 / 4 / ‖a‖ ^ 2 - 1 / 4 / ‖b‖ ^ 2| * ‖b‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    _ ≤ 4 * ‖a - b‖ + 8 * ‖a - b‖ :=
        add_le_add (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)) h3
    _ = 12 * ‖x - x'‖ := by rw [← hab]; ring

/-- A null family away from the small ball is seen as a null family. -/
theorem finite_big_sighted {ι : Type*} {A : ι → Set (ℂ × ℂ)}
    (hb : ∀ i, Bornology.IsBounded (A i)) (hfar : ∀ i, ∀ x ∈ A i, 1 / 4 ≤ ‖x - eye‖)
    (hnull : ∀ δ > (0 : ℝ), {i | δ ≤ diam (A i)}.Finite) {δ : ℝ} (hδ : 0 < δ) :
    {i | δ ≤ diam (sighted (A i))}.Finite := by
  refine (hnull (δ / 24) (by positivity)).subset fun i hi => ?_
  show δ / 24 ≤ diam (A i)
  by_contra hc
  push Not at hc
  refine absurd (show δ ≤ diam (sighted (A i)) from hi) (not_le.2
    ((diam_le_of_forall_dist_le (half_pos hδ).le ?_).trans_lt (half_lt_self hδ)))
  rintro y ⟨x, hx, hxy⟩ y' ⟨x', hx', hxy'⟩
  rw [Subtype.dist_eq, dist_eq_norm, ← hxy, ← hxy']
  refine (norm_inwards_sub_le (hfar i x hx) (hfar i x' hx')).trans ?_
  rw [← dist_eq_norm]
  linarith [dist_le_diam_of_mem (hb i) hx hx']

variable (T : LevelTori ℂ (SolidTorus ℂ))

/-- The holes of the handle in the closed ball. -/
def discHole : HoleIndex T → Set Sight
  | none => outsideImage eye (1 / 4) (worldHole T none)
  | some k => sighted (worldHole T (some k))

variable {T} (hroot : ∀ j, range (T.chart [] j) ⊆ torusInterior ℂ)
include hroot

/-- The holes keep away from the small ball about the eye. -/
theorem lt_norm_sub_eye {k : HoleIndex T} {x : ℂ × ℂ} (hx : x ∈ worldHole T k) :
    1 / 4 < ‖x - eye‖ := by
  rcases k with _ | k
  · by_contra hc
    push Not at hc
    have h1 : ‖x.1 - eye.1‖ ≤ 1 / 4 := (norm_fst_le (x - eye)).trans hc
    have h2 : ‖x.2 - eye.2‖ ≤ 1 / 4 := (norm_snd_le (x - eye)).trans hc
    rw [show eye.2 = 0 from rfl, sub_zero] at h2
    exact hx ⟨mem_ball_zero_iff.2 (by linarith [norm_sub_norm_le x.1 eye.1, norm_eye_fst]),
      mem_ball_zero_iff.2 (by linarith)⟩
  · refine lt_of_lt_of_le ?_ (norm_fst_le _)
    rw [Prod.fst_sub, norm_sub_rev]
    linarith [norm_sub_norm_le eye.1 x.1, norm_eye_fst, (norm_lt_of_mem_worldHole hroot hx).1]

theorem eye_not_mem_worldHole (k : HoleIndex T) : eye ∉ worldHole T k := fun h => by
  have := lt_norm_sub_eye hroot h
  rw [sub_self, norm_zero] at this
  linarith

theorem mem_discHole_iff {k : HoleIndex T} {y : Sight} (hy : (y : ℂ × ℂ) ≠ 0) :
    y ∈ discHole T k ↔ outwards eye (1 / 4) y ∈ worldHole T k := by
  rcases k with _ | k
  · exact ⟨fun h => h.resolve_left hy, Or.inr⟩
  · exact ⟨fun h => (outwards_of_mem_sighted (eye_not_mem_worldHole hroot _) h).2,
      mem_sighted_of_outwards hy⟩

theorem isCompact_discHole : ∀ k : HoleIndex T, IsCompact (discHole T k)
  | none => (isClosed_outsideImage (isClosed_worldHole none)).isCompact
  | some k =>
    (isClosed_sighted (isCompact_worldHole k) (eye_not_mem_worldHole hroot _)).isCompact

theorem pairwise_disjoint_discHole :
    Pairwise fun k l => Disjoint (discHole T k) (discHole T l) := by
  intro k l hkl
  refine disjoint_left.2 fun y hk hl => ?_
  by_cases hy : (y : ℂ × ℂ) = 0
  · have hnone : ∀ m, y ∈ discHole T m → m = none := by
      rintro (_ | m) hm
      · rfl
      · exact absurd hy (outwards_of_mem_sighted (eye_not_mem_worldHole hroot _) hm).1
    exact hkl ((hnone k hk).trans (hnone l hl).symm)
  · exact disjoint_left.1 (pairwise_disjoint_worldHole hroot hkl)
      ((mem_discHole_iff hroot hy).1 hk) ((mem_discHole_iff hroot hy).1 hl)

theorem finite_big_discHole {δ : ℝ} (hδ : 0 < δ) :
    {k | δ ≤ diam (discHole T k)}.Finite := by
  refine (((finite_big_sighted (fun k => (isCompact_worldHole k).isBounded)
    (fun k _ hx => (lt_norm_sub_eye hroot hx).le) (fun _ h => finite_big_worldHole h)
    hδ).image some).union (finite_singleton none)).subset ?_
  rintro (_ | k) hk
  · exact Or.inr rfl
  · exact Or.inl ⟨k, hk, rfl⟩

theorem mem_source_of_mem_discHole {k : Option (Σ w, T.Index w)} {y : Sight}
    (hy : y ∈ discHole T (some k)) :
    y ∈ (outwardsPartial (c := eye) (by norm_num : (0 : ℝ) < 1 / 4)).source := by
  obtain ⟨h0, h⟩ := outwards_of_mem_sighted (eye_not_mem_worldHole hroot _) hy
  refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) fun h1 => ?_), h0⟩
  exact (lt_norm_sub_eye hroot h).ne' ((norm_outwards_sub_eq_iff (by norm_num) h0).2 h1)

theorem image_discHole (k : Option (Σ w, T.Index w)) :
    outwardsPartial (c := eye) (by norm_num : (0 : ℝ) < 1 / 4) '' discHole T (some k) =
      worldHole T (some k) := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (outwards_of_mem_sighted (eye_not_mem_worldHole hroot _) hy).2
  · have hxe : x ≠ eye := fun h => eye_not_mem_worldHole hroot _ (h ▸ hx)
    exact ⟨⟨inwards eye (1 / 4) x, inwards_mem_closedBall (by norm_num)
      (lt_norm_sub_eye hroot hx).le⟩, ⟨x, hx, rfl⟩, outwards_inwards (by norm_num) hxe⟩

/-- Each hole in the ball shrinks in null families. -/
theorem shrinksInNullFamilies_discHole :
    ∀ k : HoleIndex T, DecompositionSpace.ShrinksInNullFamilies (discHole T k) := by
  rintro (_ | k)
  · obtain ⟨e, hes, -, hee⟩ :=
      DecompositionSpace.exists_ball_chart (E := ℂ × ℂ) one_pos
    refine DecompositionSpace.shrinksInNullFamilies_of_chart_starConvex e (fun y hy => ?_)
      (isCompact_discHole hroot none) (c := 0) ?_
    · rw [hes]
      refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) fun h1 => ?_)
      rcases hy with h | h
      · rw [h, norm_zero] at h1; exact zero_ne_one h1
      · have h0 : (y : ℂ × ℂ) ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
        exact (lt_norm_sub_eye hroot h).ne' ((norm_outwards_sub_eq_iff (by norm_num) h0).2 h1)
    · rw [show e '' discHole T none = Subtype.val '' discHole T none from
        image_congr fun y _ => hee y]
      refine starConvex_outsideImage ?_ (eye_not_mem_worldHole hroot none)
      show Convex ℝ (bigHandleᶜ)ᶜ
      rw [compl_compl]
      exact (convex_ball _ _).prod (convex_ball _ _)
  rcases k with _ | k
  · refine DecompositionSpace.shrinksInNullFamilies_of_chart_starConvex
      (outwardsPartial (c := eye) (by norm_num : (0 : ℝ) < 1 / 4))
      (fun _ => mem_source_of_mem_discHole hroot) (isCompact_discHole hroot _) (c := 0) ?_
    rw [image_discHole hroot]
    exact ((convex_closedBall _ _).prod (convex_closedBall _ _)).starConvex
      ⟨mem_closedBall_self (by norm_num), mem_closedBall_self (by norm_num)⟩
  · set e := (outwardsPartial (c := eye) (by norm_num : (0 : ℝ) < 1 / 4)).trans polarPartial.symm
      with he
    refine DecompositionSpace.shrinksInNullFamilies_of_chart e (fun y hy => ?_)
      (isCompact_discHole hroot _) ?_
    · refine ⟨mem_source_of_mem_discHole hroot hy, ?_⟩
      obtain ⟨p, hp, hpy⟩ := (image_discHole hroot (some k)).subset (mem_image_of_mem _ hy)
      show outwardsPartial (c := eye) (by norm_num : (0 : ℝ) < 1 / 4) y ∈ polarPartial.target
      rw [← hpy]
      exact polarPartial.map_source (levelHole_subset_source hroot k hp)
    · have himage : e '' discHole T (some (some k)) = T.levelHole k := by
        rw [he, OpenPartialHomeomorph.coe_trans, image_comp, image_discHole hroot]
        show polarPartial.symm '' (polarPartial '' T.levelHole k) = T.levelHole k
        rw [image_image]
        exact (image_congr fun p hp =>
          polarPartial.left_inv (levelHole_subset_source hroot k hp)).trans (image_id _)
      rw [himage]
      exact T.shrinksInNullFamilies_levelHole k

/-- Each hole in the ball has a point that is a limit of points that are no limits of holes. -/
theorem edge_discHole (k : HoleIndex T) :
    (discHole T k ∩ closure (closure (⋃ l, discHole T l))ᶜ).Nonempty := by
  obtain ⟨x, hx, hfar, hxc⟩ := edge_worldHole hroot k
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  set e := outwardsPartial (c := eye) hr with he
  have hxt : x ∈ e.target := hfar
  have hy : (e.symm x : ℂ × ℂ) ≠ 0 := (e.map_target hxt).2
  refine ⟨e.symm x, (mem_discHole_iff hroot hy).2 ?_, ?_⟩
  · rwa [show outwards eye (1 / 4) (e.symm x) = x from e.right_inv hxt]
  set V := (closure (⋃ l, worldHole T l))ᶜ ∩ e.target with hV
  have hopen : IsOpen (e.source ∩ e ⁻¹' V) :=
    e.isOpen_inter_preimage (isClosed_closure.isOpen_compl.inter e.open_target)
  have hsub : e.source ∩ e ⁻¹' V ⊆ (closure (⋃ l, discHole T l))ᶜ := fun z hz hzc => by
    obtain ⟨z', ⟨hz's, hz'V⟩, hz'U⟩ := mem_closure_iff.1 hzc _ hopen hz
    obtain ⟨l, hl⟩ := mem_iUnion.1 hz'U
    exact hz'V.1 (subset_closure (mem_iUnion.2 ⟨l, (mem_discHole_iff hroot hz's.2).1 hl⟩))
  refine closure_mono hsub (closure_mono ?_ (mem_closure_image
    (e.continuousAt_symm hxt) (IsOpen.closure_inter e.open_target ⟨hxc, hxt⟩)))
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨e.map_target hz.2, by rwa [mem_preimage, e.right_inv hz.2]⟩

end DiscEmbedding
