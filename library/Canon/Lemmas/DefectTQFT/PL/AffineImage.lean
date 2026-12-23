/-
Images of simplicial complexes under maps that are affine on each simplex.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.OrderClosed

/-!
# Images under maps that are affine on each simplex

A map that takes the means of the vertices of each simplex to the same means of their images, and
is injective on the space of a complex, carries the complex to a complex.

## Main definitions and results

* `Geometry.SimplicialComplex.imageOfAffineOnFaces`, `space_imageOfAffineOnFaces`.
* `AffineMap.forall_nonpos_or_forall_nonneg`: an affine function of constant sign on an open
  simplex has one sign at the vertices.
-/

open Set

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- An affine function whose sign is constant on an open simplex has one sign at its vertices. -/
theorem AffineMap.forall_nonpos_or_forall_nonneg (d : E →ᵃ[ℝ] ℝ) {σ : Finset E}
    (h : ∀ w w' : E → ℝ, (∀ v ∈ σ, 0 < w v) → (∀ v ∈ σ, 0 < w' v) → ∑ v ∈ σ, w v = 1 →
      ∑ v ∈ σ, w' v = 1 →
      SignType.sign (d (∑ v ∈ σ, w v • v)) = SignType.sign (d (∑ v ∈ σ, w' v • v))) :
    (∀ v ∈ σ, d v ≤ 0) ∨ ∀ v ∈ σ, 0 ≤ d v := by
  classical
  by_contra hn
  simp only [not_or, not_forall, not_le] at hn
  obtain ⟨⟨a, ha, hda⟩, b, hb, hdb⟩ := hn
  have hc : 0 < (σ.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
  have hsum : ∀ w : E → ℝ, ∑ v ∈ σ, w v = 1 →
      d (∑ v ∈ σ, w v • v) = ∑ v ∈ σ, w v * d v := fun w hw => by
    have e := Finset.map_affineCombination σ _root_.id w hw d
    rw [σ.affineCombination_eq_linear_combination _ _ hw,
      σ.affineCombination_eq_linear_combination _ _ hw] at e
    simpa using e
  -- means near one vertex
  have key : ∀ c ∈ σ, ∀ S : Set ℝ, IsOpen S → d c ∈ S → ∃ w : E → ℝ, (∀ v ∈ σ, 0 < w v) ∧
      ∑ v ∈ σ, w v = 1 ∧ d (∑ v ∈ σ, w v • v) ∈ S := by
    intro c hc' S hS hdc
    set W : ℝ → E → ℝ := fun t v => (1 - t) * (if v = c then 1 else 0) + t * (σ.card : ℝ)⁻¹
    have h1 : ∀ t, ∑ v ∈ σ, W t v = 1 := fun t => by
      simp [W, Finset.sum_add_distrib, hc']
      field_simp
      ring
    have hlim : Filter.Tendsto (fun t => ∑ v ∈ σ, W t v * d v) (nhdsWithin 0 (Ioi 0))
        (nhds (d c)) := by
      refine ((by fun_prop : Continuous fun t => ∑ v ∈ σ, W t v * d v).tendsto' 0 _ ?_).mono_left
        nhdsWithin_le_nhds
      simp [W, hc']
    obtain ⟨t, ht, htS⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
      (hlim.eventually (hS.mem_nhds hdc))).exists
    refine ⟨W t, fun v _ => add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) ?_)
      (mul_pos ht.1 (inv_pos.2 hc)), h1 t, by rw [hsum _ (h1 t)]; exact htS⟩
    split_ifs <;> norm_num
  obtain ⟨w, hw, hw1, hwS⟩ := key a ha (Ioi 0) isOpen_Ioi hda
  obtain ⟨w', hw', hw1', hwS'⟩ := key b hb (Iio 0) isOpen_Iio hdb
  have e := h w w' hw hw' hw1 hw1'
  rw [sign_pos hwS, sign_neg hwS'] at e
  exact absurd e (by decide)

namespace Geometry.SimplicialComplex

variable [DecidableEq F]

/-- The image of a complex under a map that is injective on its space and keeps the means of the
vertices of each simplex: its faces are the images of the faces. -/
def imageOfAffineOnFaces (K : SimplicialComplex ℝ E) (f : E → F) (hf : InjOn f K.space)
    (haff : ∀ s ∈ K.faces, ∀ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
      f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • f v) : SimplicialComplex ℝ F where
  faces := (fun s : Finset E => s.image f) '' K.faces
  isRelLowerSet_faces := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(K.nonempty_of_mem_faces hs).image f, fun u hu hne => ?_⟩
    obtain ⟨s', hs', rfl⟩ := Finset.subset_image_iff.1 hu
    exact ⟨s', K.down_closed hs hs' (Finset.image_nonempty.1 hne), rfl⟩
  indep := by
    rintro _ ⟨s, hs, rfl⟩
    classical
    have hinj : InjOn f s := fun x hx y hy => hf (K.convexHull_subset_space hs
      (subset_convexHull ℝ _ hx)) (K.convexHull_subset_space hs (subset_convexHull ℝ _ hy))
    suffices h : AffineIndependent ℝ fun v : s => f v by
      have h' := h.range
      rwa [show range (fun v : s => f v) = ↑(s.image f) from by
        rw [Finset.coe_image, image_eq_range]; rfl] at h'
    rw [affineIndependent_iff_of_fintype]
    intro w hw hwf
    rw [Finset.univ.weightedVSub_eq_linear_combination hw] at hwf
    set u : E → ℝ := fun v => if h : v ∈ s then w ⟨v, h⟩ else 0
    have hval : ∀ v : s, u v = w v := fun v => dif_pos v.2
    have hu : ∑ v ∈ s, u v = 0 := by
      rw [← Finset.sum_coe_sort]; simpa only [hval] using hw
    have huf : ∑ v ∈ s, u v • f v = 0 := by
      rw [← Finset.sum_coe_sort s fun v => u v • f v]; simpa only [hval] using hwf
    -- two means with the same image
    have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.2 (K.nonempty_of_mem_faces hs)
    set M : ℝ := ∑ v ∈ s, |u v| + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
    set ε : ℝ := (s.card : ℝ)⁻¹ / M
    have hε : 0 < ε := by positivity
    have hεu : ∀ v ∈ s, |ε * u v| ≤ (s.card : ℝ)⁻¹ := fun v hv => by
      rw [abs_mul, abs_of_pos hε]
      calc ε * |u v| ≤ ε * M := mul_le_mul_of_nonneg_left (by
            have := Finset.single_le_sum (f := fun v => |u v|) (fun _ _ => abs_nonneg _) hv
            simp only [M]; linarith) hε.le
        _ = (s.card : ℝ)⁻¹ := by simp only [ε]; field_simp
    have hmem : ∀ c : ℝ, |c| ≤ 1 → ∑ v ∈ s, ((s.card : ℝ)⁻¹ + c * (ε * u v)) • v ∈
        convexHull ℝ (s : Set E) ∧ f (∑ v ∈ s, ((s.card : ℝ)⁻¹ + c * (ε * u v)) • v) =
          ∑ v ∈ s, (s.card : ℝ)⁻¹ • f v := by
      intro c hc1
      have h0 : ∀ v ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ + c * (ε * u v) := fun v hv => by
        have h := hεu v hv
        have : |c * (ε * u v)| ≤ (s.card : ℝ)⁻¹ := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans h
        linarith [neg_abs_le (c * (ε * u v))]
      have h1 : ∑ v ∈ s, ((s.card : ℝ)⁻¹ + c * (ε * u v)) = 1 := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu, hc.ne']
      refine ⟨Finset.mem_convexHull'.2 ⟨_, h0, h1, rfl⟩, ?_⟩
      rw [haff s hs _ h0 h1]
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, huf, smul_zero,
        add_zero]
    obtain ⟨hp, hfp⟩ := hmem 1 (by norm_num)
    obtain ⟨hq, hfq⟩ := hmem 0 (by norm_num)
    have e := hf (K.convexHull_subset_space hs hp) (K.convexHull_subset_space hs hq)
      (hfp.trans hfq.symm)
    simp only [one_mul, zero_mul, add_zero, add_smul, Finset.sum_add_distrib,
      add_eq_left] at e
    have hz : ∑ v ∈ s, u v • v = 0 := by
      simp only [mul_smul, ← Finset.smul_sum] at e
      exact (smul_eq_zero.1 e).resolve_left hε.ne'
    have hu0 : ∀ v ∈ s, u v = 0 := fun v hv =>
      affineIndependent_iff.1 (K.indep hs) s.attach (fun y => u y)
        (by rw [Finset.sum_attach s u]; exact hu)
        (by rw [Finset.sum_attach s fun v => u v • v]; exact hz) ⟨v, hv⟩ (Finset.mem_attach _ _)
    exact fun v => (hval v).symm.trans (hu0 v v.2)
  inter_subset_convexHull := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ x ⟨hx, hx'⟩
    classical
    have hback : ∀ r ∈ K.faces, x ∈ convexHull ℝ (↑(r.image f) : Set F) →
        ∃ y ∈ convexHull ℝ (r : Set E), f y = x := fun r hr hx => by
      have hri : InjOn f r := fun a ha b hb => hf (K.convexHull_subset_space hr
        (subset_convexHull ℝ _ ha)) (K.convexHull_subset_space hr (subset_convexHull ℝ _ hb))
      obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
      rw [Finset.sum_image hri] at hw1 hwx
      refine ⟨∑ v ∈ r, w (f v) • v, Finset.mem_convexHull'.2 ⟨fun v => w (f v),
        fun v hv => hw _ (Finset.mem_image_of_mem f hv), hw1, rfl⟩, ?_⟩
      rw [haff r hr (fun v => w (f v)) (fun v hv => hw _ (Finset.mem_image_of_mem f hv)) hw1]
      exact hwx
    obtain ⟨y, hy, rfl⟩ := hback s hs hx
    obtain ⟨y', hy', e⟩ := hback t ht hx'
    obtain rfl := hf (K.convexHull_subset_space ht hy') (K.convexHull_subset_space hs hy) e
    have h := K.inter_subset_convexHull hs ht ⟨hy, hy'⟩
    rw [← Finset.coe_inter, Finset.mem_convexHull'] at h
    obtain ⟨w, hw, hw1, rfl⟩ := h
    have hst : s ∩ t ∈ K.faces := K.down_closed hs Finset.inter_subset_left
      (Finset.nonempty_iff_ne_empty.2 fun h => by simp [h] at hw1)
    rw [haff _ hst w hw hw1]
    refine (convex_convexHull ℝ _).sum_mem hw hw1 fun v hv => subset_convexHull ℝ _ ?_
    obtain ⟨hvs, hvt⟩ := Finset.mem_inter.1 hv
    exact ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem f hvs),
      Finset.mem_coe.2 (Finset.mem_image_of_mem f hvt)⟩

variable (K : SimplicialComplex ℝ E) (f : E → F) (hf : InjOn f K.space)
  (haff : ∀ s ∈ K.faces, ∀ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
    f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • f v)

/-- The space of the image is the image of the space. -/
theorem space_imageOfAffineOnFaces : (K.imageOfAffineOnFaces f hf haff).space = f '' K.space := by
  classical
  have hinj : ∀ s ∈ K.faces, InjOn f s := fun s hs a ha b hb =>
    hf (K.convexHull_subset_space hs (subset_convexHull ℝ _ ha))
      (K.convexHull_subset_space hs (subset_convexHull ℝ _ hb))
  ext y
  rw [mem_space_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
    rw [Finset.sum_image (hinj s hs)] at hw1 ⊢
    have hw' : ∀ v ∈ s, 0 ≤ w (f v) := fun v hv => hw _ (Finset.mem_image_of_mem f hv)
    exact ⟨∑ v ∈ s, w (f v) • v, K.convexHull_subset_space hs
      (Finset.mem_convexHull'.2 ⟨fun v => w (f v), hw', hw1, rfl⟩),
      haff s hs (fun v => w (f v)) hw' hw1⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    refine ⟨s.image f, ⟨s, hs, rfl⟩, ?_⟩
    rw [haff s hs w hw hw1]
    exact (convex_convexHull ℝ _).sum_mem hw hw1 fun v hv =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem f hv))

end Geometry.SimplicialComplex
