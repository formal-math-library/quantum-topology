/-
Arcs between the rims of the holes in one region of a picture.
-/
import Canon.Lemmas.Jordan.Annulus

/-!
# Arcs in a region

A closed set in the unit disc runs radially near the rims of finitely many smaller discs, and also
inside those of them that are filled.  Two points on the rims that lie in one component of its
complement are joined by an arc that meets neither the set nor the smaller discs: the component is
pushed radially out of the discs, and then a little into the open unit disc.

## Main results

* `RefinedNotions.exists_isArc_off_holes`
-/

open Set Metric Jordan

noncomputable section

namespace RefinedNotions

/-- The factor by which a point is pushed out of the unit disc; it is one from the radius `3 / 2`
on. -/
def pushFactor (w : ℂ) : ℝ :=
  max 1 (5 / 4 * ‖w‖⁻¹ + 1 / 6)

/-- Nothing is pushed inwards. -/
theorem one_le_pushFactor (w : ℂ) : 1 ≤ pushFactor w :=
  le_max_left _ _

/-- Far points stay. -/
theorem pushFactor_of_le {w : ℂ} (hw : 3 / 2 ≤ ‖w‖) : pushFactor w = 1 := by
  have h : ‖w‖⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hw
  exact max_eq_left (by linarith)

/-- The factor is continuous off the centre. -/
theorem continuousOn_pushFactor : ContinuousOn pushFactor {0}ᶜ :=
  continuousOn_const.sup ((continuousOn_const.mul (continuous_norm.continuousOn.inv₀
    fun _ h => norm_ne_zero_iff.2 h)).add continuousOn_const)

/-- The push takes the disc of radius `3 / 2` without its centre into the part off the unit
disc. -/
theorem norm_pushFactor_mul {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ ≤ 3 / 2) :
    1 < ‖(pushFactor w : ℂ) * w‖ ∧ ‖(pushFactor w : ℂ) * w‖ ≤ 3 / 2 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 h0
  have h1 : (5 / 4 * ‖w‖⁻¹ + 1 / 6) * ‖w‖ = 5 / 4 + ‖w‖ / 6 := by field_simp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (one_le_pushFactor w)),
    pushFactor, max_mul_of_nonneg _ _ hpos.le, h1]
  exact ⟨lt_max_of_lt_right (by linarith), max_le (by linarith) (by linarith)⟩

/-- The points of the closed disc off a closed set can be moved a little into the open disc. -/
theorem exists_push_inwards {N : Set ℂ} (hN : IsClosed N) :
    ∃ ε : ℂ → ℝ, Continuous ε ∧ ∀ x ∈ closedBall (0 : ℂ) 1 \ N, 0 < ε x ∧
      ∀ s, 0 < s → s ≤ ε x → ((1 - s : ℝ) : ℂ) * x ∈ ball (0 : ℂ) 1 \ N := by
  have hN' : IsClosed (insert (3 : ℂ) N) := isClosed_singleton.union hN
  refine ⟨fun x => min (infDist x (insert 3 N)) 1 / 2,
    ((continuous_infDist_pt _).min continuous_const).div_const _, fun x hx => ?_⟩
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx.1
  have h0 : 0 < infDist x (insert 3 N) := by
    refine (hN'.notMem_iff_infDist_pos ⟨3, mem_insert _ _⟩).1 ?_
    rintro (rfl | h)
    · norm_num at hx1
    · exact hx.2 h
  have hd := min_le_left (infDist x (insert 3 N)) 1
  have h1 := min_le_right (infDist x (insert 3 N)) 1
  refine ⟨half_pos (lt_min h0 one_pos), fun s hs hsε => ⟨?_, fun hmem => ?_⟩⟩
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg x]
  · have h2 := infDist_le_dist_of_mem (x := x) (mem_insert_of_mem 3 hmem)
    rw [dist_eq_norm, show x - ((1 - s : ℝ) : ℂ) * x = (s : ℂ) * x by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hs.le] at h2
    nlinarith

/-- An arc that starts in a component of a set and leaves the set at its end only stays in the
component until then. -/
theorem isArc_subset_connectedComponentIn {A W : Set ℂ} {x z a : ℂ} (hA : IsArc A x z)
    (hAW : A ⊆ W ∪ {z}) (hx : x ∈ connectedComponentIn W a) :
    A ⊆ connectedComponentIn W a ∪ {z} := fun y hy => by
  by_cases hyz : y = z
  · exact Or.inr hyz
  · rw [connectedComponentIn_eq hx]
    exact Or.inl (hA.isPreconnected_diff_right.subset_connectedComponentIn ⟨hA.left_mem, hA.ne⟩
      (fun w hw => (hAW hw.1).resolve_right hw.2) ⟨hy, hyz⟩)

/-- **Arcs in a region.**  The closed set `T` runs radially near the rims of the discs `H i`, and in
those that are not among the holes `R` also inside.  Two points on the rims in one component of the
complement of `T` and of the holes are joined by an arc that avoids `T` and all the discs. -/
theorem exists_isArc_off_holes {ι : Type*} [Finite ι] {T : Set ℂ} (hT : IsClosed T) (R : Set ι)
    (H : ι → ℂ ≃ₜ ℂ) (hH : ∀ i, H i '' closedBall 0 (3 / 2) ⊆ ball 0 1)
    (hd : Pairwise fun i j =>
      Disjoint (H i '' closedBall 0 (3 / 2)) (H j '' closedBall 0 (3 / 2)))
    (hrad : ∀ i w, ‖w‖ ≤ 3 / 2 → (i ∈ R → 1 ≤ ‖w‖) → H i w ∉ T →
      w ≠ 0 ∧ ∀ r : ℝ, 1 ≤ r → ‖r * w‖ ≤ 3 / 2 → H i (r * w) ∉ T)
    {u v : ℂ} (huv : u ≠ v) (hu : u ∈ sphere (0 : ℂ) 1 ∪ ⋃ i, H i '' sphere 0 1)
    (hv : v ∈ sphere (0 : ℂ) 1 ∪ ⋃ i, H i '' sphere 0 1)
    (h : v ∈ connectedComponentIn (closedBall 0 1 \ (T ∪ ⋃ i ∈ R, H i '' ball 0 1)) u) :
    ∃ L, IsArc L u v ∧ L ⊆ ball 0 1 \ (T ∪ ⋃ i, H i '' closedBall 0 1) ∪ {u, v} := by
  classical
  cases nonempty_fintype ι
  set N : Set ℂ := T ∪ ⋃ i, H i '' closedBall 0 1
  have hN : IsClosed N :=
    hT.union (isClosed_iUnion_of_finite fun i => (H i).isClosedMap _ isClosed_closedBall)
  set X : Set ℂ := closedBall 0 1 \ (T ∪ ⋃ i ∈ R, H i '' ball 0 1)
  -- points just outside of the discs
  have hout : ∀ i w, 1 < ‖w‖ → ‖w‖ ≤ 3 / 2 → H i w ∉ T → H i w ∈ ball (0 : ℂ) 1 \ N := by
    refine fun i w h1 h2 hwT => ⟨hH i ⟨w, mem_closedBall_zero_iff.2 h2, rfl⟩, ?_⟩
    rintro (h3 | h3)
    · exact hwT h3
    · obtain ⟨j, w', hw', he⟩ := mem_iUnion.1 h3
      rw [mem_closedBall_zero_iff] at hw'
      by_cases hji : j = i
      · subst hji
        rw [(H j).injective he] at hw'
        exact absurd h1 (not_lt.2 hw')
      · exact (hd hji).le_bot ⟨⟨w', mem_closedBall_zero_iff.2 (by linarith), he⟩,
          ⟨w, mem_closedBall_zero_iff.2 h2, rfl⟩⟩
  -- the push out of the discs
  let P : ℂ → ℂ := fun z =>
    z + ∑ i, (H i (pushFactor ((H i).symm z) * (H i).symm z) - z)
  have hfar : ∀ i z, z ∉ H i '' closedBall 0 (3 / 2) →
      H i (pushFactor ((H i).symm z) * (H i).symm z) - z = 0 := fun i z hz => by
    have h1 : 3 / 2 ≤ ‖(H i).symm z‖ := by
      by_contra hlt
      exact hz ⟨_, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, (H i).apply_symm_apply z⟩
    rw [pushFactor_of_le h1, Complex.ofReal_one, one_mul, (H i).apply_symm_apply, sub_self]
  have hPi : ∀ i w, ‖w‖ ≤ 3 / 2 → P (H i w) = H i (pushFactor w * w) := fun i w hw => by
    simp only [P]
    rw [Finset.sum_eq_single i (fun j _ hj => hfar j _ fun hz => (hd hj).le_bot ⟨hz,
      ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩⟩) fun hi => absurd (Finset.mem_univ i) hi,
      (H i).symm_apply_apply, add_sub_cancel]
  have hPo : ∀ z, (∀ i, z ∉ H i '' closedBall 0 (3 / 2)) → P z = z := fun z hz => by
    simp only [P]
    rw [Finset.sum_eq_zero fun i _ => hfar i z (hz i), add_zero]
  have hfill : ∀ i w, H i w ∈ X → i ∈ R → 1 ≤ ‖w‖ := fun i w hz hi => by
    by_contra hlt
    exact hz.2 (Or.inr (mem_iUnion₂.2 ⟨i, hi, w, mem_ball_zero_iff.2 (not_le.1 hlt), rfl⟩))
  have hPX : ∀ z ∈ X, P z ∈ closedBall (0 : ℂ) 1 \ N := fun z hz => by
    by_cases hzi : ∃ i, z ∈ H i '' closedBall 0 (3 / 2)
    · obtain ⟨i, w, hw, rfl⟩ := hzi
      rw [mem_closedBall_zero_iff] at hw
      obtain ⟨h0, h1⟩ := hrad i w hw (hfill i w hz) fun hT' => hz.2 (Or.inl hT')
      obtain ⟨h2, h3⟩ := norm_pushFactor_mul h0 hw
      rw [hPi i w hw]
      have h4 := hout i _ h2 h3 (h1 _ (one_le_pushFactor w) h3)
      exact ⟨ball_subset_closedBall h4.1, h4.2⟩
    · push Not at hzi
      rw [hPo z hzi]
      refine ⟨hz.1, ?_⟩
      rintro (h3 | h3)
      · exact hz.2 (Or.inl h3)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h3
        exact hzi i (image_mono (closedBall_subset_closedBall (by norm_num)) hi)
  have hPc : ContinuousOn P X := by
    refine continuousOn_id.add (continuousOn_finsetSum _ fun i _ => ContinuousOn.sub ?_
      continuousOn_id)
    have h0 : MapsTo (H i).symm X {0}ᶜ := fun z hz h => by
      have hz0 : z = H i 0 := by rw [← mem_singleton_iff.1 h, (H i).apply_symm_apply]
      subst hz0
      exact (hrad i 0 (by norm_num) (hfill i 0 hz) fun hT' => hz.2 (Or.inl hT')).1 rfl
    exact (H i).continuous.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_pushFactor.comp (H i).symm.continuous.continuousOn h0)).mul
      (H i).symm.continuous.continuousOn)
  -- the push into the open disc
  obtain ⟨ε, hε, hεN⟩ := exists_push_inwards hN
  set W : Set ℂ := ball (0 : ℂ) 1 \ N
  let Q : ℂ → ℂ := fun x => ((1 - ε x : ℝ) : ℂ) * x
  have hseg : ∀ x ∈ closedBall (0 : ℂ) 1 \ N, segment ℝ (Q x) x ⊆ W ∪ {x} := by
    rintro x hx _ ⟨a, b, ha, hb, hab, rfl⟩
    obtain ⟨h0, h1⟩ := hεN x hx
    have he : a • Q x + b • x = ((1 - a * ε x : ℝ) : ℂ) * x := by
      rw [eq_sub_of_add_eq' hab]
      simp only [Q, Complex.real_smul]
      push_cast
      ring
    rw [he]
    rcases ha.eq_or_lt with rfl | ha
    · right
      simp
    · exact Or.inl (h1 _ (mul_pos ha h0) (mul_le_of_le_one_left h0.le (by linarith)))
  have hQ : ∀ z ∈ X, Q (P z) ∈ W := fun z hz =>
    (hεN _ (hPX z hz)).2 _ (hεN _ (hPX z hz)).1 le_rfl
  have hrim : ∀ z ∈ X, z ∈ sphere (0 : ℂ) 1 ∪ ⋃ i, H i '' sphere 0 1 → z ∉ W ∧
      ∃ x ∈ connectedComponentIn W (Q (P z)), ∃ A, IsArc A x z ∧
        A ⊆ connectedComponentIn W (Q (P z)) ∪ {z} := by
    rintro z hz (hz1 | hz1)
    · have hzW : z ∉ W := fun h => by
        rw [mem_sphere_zero_iff_norm] at hz1
        exact (mem_ball_zero_iff.1 h.1).ne hz1
      have hP : P z = z := hPo z fun i hi => by
        rw [mem_sphere_zero_iff_norm] at hz1
        exact (mem_ball_zero_iff.1 (hH i hi)).ne hz1
      have hx := mem_connectedComponentIn (hQ z hz)
      have hA : IsArc (segment ℝ (Q (P z)) z) (Q (P z)) z :=
        isArc_segment fun h => hzW (h ▸ hQ z hz)
      refine ⟨hzW, _, hx, _, hA, isArc_subset_connectedComponentIn hA ?_ hx⟩
      have h := hseg _ (hPX z hz)
      rwa [hP] at h ⊢
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hz1
      rw [mem_sphere_zero_iff_norm] at hw
      have hw' : ‖w‖ ≤ 3 / 2 := by rw [hw]; norm_num
      obtain ⟨h0, h1⟩ := hrad i w hw' (hfill i w hz) fun hT' => hz.2 (Or.inl hT')
      obtain ⟨h2, h3⟩ := norm_pushFactor_mul h0 hw'
      have hPW : P (H i w) ∈ W := by
        rw [hPi i w hw']
        exact hout i _ h2 h3 (h1 _ (one_le_pushFactor w) h3)
      have hzW : H i w ∉ W := fun h =>
        h.2 (Or.inr (mem_iUnion.2 ⟨i, w, mem_closedBall_zero_iff.2 hw.le, rfl⟩))
      have hx : P (H i w) ∈ connectedComponentIn W (Q (P (H i w))) :=
        (convex_segment _ _).isPreconnected.subset_connectedComponentIn (left_mem_segment _ _ _)
          (fun y hy => (hseg _ (hPX _ hz) hy).elim id fun h => by
            rw [mem_singleton_iff.1 h]
            exact hPW) (right_mem_segment _ _ _)
      have hne : (pushFactor w : ℂ) * w ≠ w := fun h => by
        rw [h] at h2
        exact h2.ne' hw
      have hA : IsArc (H i '' segment ℝ ((pushFactor w : ℂ) * w) w) (P (H i w)) (H i w) := by
        rw [hPi i w hw']
        exact (isArc_segment hne).image (H i).continuous.continuousOn (H i).injective.injOn
      refine ⟨hzW, _, hx, _, hA, isArc_subset_connectedComponentIn hA ?_ hx⟩
      rintro _ ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      have he : a • ((pushFactor w : ℂ) * w) + b • w =
          ((1 + a * (pushFactor w - 1) : ℝ) : ℂ) * w := by
        rw [eq_sub_of_add_eq' hab]
        simp only [Complex.real_smul]
        push_cast
        ring
      rw [norm_mul, Complex.norm_real, hw, mul_one, Real.norm_of_nonneg
        (zero_le_one.trans (one_le_pushFactor w))] at h2 h3
      rw [he]
      rcases ha.eq_or_lt with rfl | ha
      · right
        simp
      · left
        have h4 : 0 < a * (pushFactor w - 1) := mul_pos ha (by linarith)
        have h5 : a * (pushFactor w - 1) ≤ pushFactor w - 1 :=
          mul_le_of_le_one_left (by linarith) (by linarith)
        have h6 : ‖((1 + a * (pushFactor w - 1) : ℝ) : ℂ) * w‖ = 1 + a * (pushFactor w - 1) := by
          rw [norm_mul, Complex.norm_real, hw, mul_one, Real.norm_of_nonneg (by linarith)]
        exact hout i _ (by rw [h6]; linarith) (by rw [h6]; linarith)
          (h1 _ (by linarith) (by rw [h6]; linarith))
  -- one component of the complement
  have huX : u ∈ X := connectedComponentIn_nonempty_iff.1 ⟨v, h⟩
  have hvX : v ∈ X := connectedComponentIn_subset _ _ h
  have hQc : Continuous Q :=
    (Complex.continuous_ofReal.comp (continuous_const.sub hε)).mul continuous_id
  have hQv : Q (P v) ∈ connectedComponentIn W (Q (P u)) := by
    have h1 : IsPreconnected ((Q ∘ P) '' connectedComponentIn X u) :=
      isPreconnected_connectedComponentIn.image _ (hQc.comp_continuousOn
        (hPc.mono (connectedComponentIn_subset _ _)))
    refine h1.subset_connectedComponentIn ⟨u, mem_connectedComponentIn huX, rfl⟩ ?_ ⟨v, h, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hQ z (connectedComponentIn_subset _ _ hz)
  obtain ⟨huW, hua⟩ := hrim u huX hu
  obtain ⟨-, hva⟩ := hrim v hvX hv
  rw [← connectedComponentIn_eq hQv] at hva
  obtain ⟨L, hL, hLW⟩ := exists_isArc_subset_union_pair
    ((isOpen_ball.sdiff hN).connectedComponentIn) isPreconnected_connectedComponentIn huv
    (fun h => huW (connectedComponentIn_subset _ _ h)) hua hva
  exact ⟨L, hL, hLW.trans (union_subset_union_left _ (connectedComponentIn_subset _ _))⟩

end RefinedNotions
