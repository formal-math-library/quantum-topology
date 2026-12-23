import Canon.Lemmas.Topology.CollarStretch
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Model
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Collar
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# Filling a split exterior along its longitude

When the exterior of a tube is split into the exteriors of two others along an annulus, as for a
connected sum of knots, the filling along the longitude is the union of the two exteriors glued
along their whole boundary tori: the filling solid torus is cut along the discs `Re d = 0` into
two halves, and each half is absorbed by a collar of the exterior on its side.

## Main results

* `Canon.IsExteriorSplitting.exists_embeddings_of_longitude_filling`
-/

noncomputable section

open Set Topology Metric Function
open scoped ComplexConjugate

namespace Canon

/-- A point of the disc with the height `Im z` between `z` and the vertical diameter. -/
private def betweenPoint (e : ℝ) (p : Torus × ℝ) : ℂ :=
  ⟨(p.1.1 : ℂ).re + e * max (-max (e * (p.1.1 : ℂ).re) 0) (min p.2 0), (p.1.1 : ℂ).im⟩

private theorem sq_re_add_sq_im_circle (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_apply (z : ℂ)
  rw [Circle.normSq_coe] at h
  linarith

private theorem betweenPoint_mem {e : ℝ} (he : e * e = 1) (p : Torus × ℝ) :
    betweenPoint e p ∈ closedBall (0 : ℂ) 1 := by
  have hz := sq_re_add_sq_im_circle p.1.1
  set x := (p.1.1 : ℂ).re
  set v := max (-max (e * x) 0) (min p.2 0)
  have hv0 : v ≤ 0 := max_le (by simp) (min_le_right _ _)
  have hv1 : -max (e * x) 0 ≤ v := le_max_left _ _
  have h : (x + e * v) ^ 2 ≤ x ^ 2 := by
    rcases le_or_gt (e * x) 0 with hx | hx
    · rw [max_eq_right hx] at hv1
      rw [show v = 0 by linarith]
      simp
    · rw [max_eq_left hx.le] at hv1
      have hx2 : (e * x + v) ^ 2 ≤ (e * x) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h1 : (e * x + v) ^ 2 = (x + e * v) ^ 2 := by
        linear_combination (x ^ 2 - v ^ 2) * he
      have h2 : (e * x) ^ 2 = x ^ 2 := by linear_combination x ^ 2 * he
      linarith
  rw [mem_closedBall_zero_iff, ← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [betweenPoint]
  nlinarith

variable {τ σ : SolidTorus → SphereThree} {N : Type*} [TopologicalSpace N]

/-- One side of a split exterior absorbs its half of the filling solid torus. -/
private theorem exists_side (hσ : IsTube σ) (hτ : IsTube τ) {i : knotExterior σ → knotExterior τ}
    (hi : IsClosedEmbedding i) {e : ℝ} (he : e * e = 1)
    (hbd : ∀ z w : Circle, 0 ≤ e * (z : ℂ).re →
      i (hσ.exteriorTorusMap (z, w)) = hτ.exteriorTorusMap (z, w))
    {j : knotExterior τ → N} {k : SolidTorus → N} (hj : IsClosedEmbedding j)
    (hk : IsClosedEmbedding k) (hinter : range j ∩ range k ⊆ k '' SolidTorus.boundary)
    (hmer : ∀ z w : Circle, k (SolidTorus.boundaryMap (w, z)) = j (hτ.exteriorTorusMap (z, w))) :
    ∃ F : C(knotExterior σ, N), Injective F ∧
      range F = range (j ∘ i) ∪ k '' {q | 0 ≤ e * (q.2 : ℂ).re} ∧
      (∀ z w : Circle, 0 ≤ e * (z : ℂ).re → ∀ d : ClosedDisc, (d : ℂ) = ⟨0, (z : ℂ).im⟩ →
        F (hσ.exteriorTorusMap (z, w)) = k (w, d)) ∧
      ∀ z w : Circle, e * (z : ℂ).re < 0 →
        F (hσ.exteriorTorusMap (z, w)) = j (i (hσ.exteriorTorusMap (z, w))) := by
  have := hσ.compactSpace_knotExterior
  obtain ⟨c, -, hc, hc0, -⟩ := hσ.exists_collar
  have hk' := hk.continuous
  let g : C(Torus, ℝ) := ⟨fun p => max (e * (p.1 : ℂ).re) 0, by fun_prop⟩
  let G : C(Torus × ℝ, N) := ⟨fun p => k (p.1.2, ⟨betweenPoint e p, betweenPoint_mem he p⟩),
    hk'.comp ((by fun_prop : Continuous fun p : Torus × ℝ => p.1.2).prodMk
      (Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous fun p : Torus × ℝ =>
          ((p.1.1 : ℂ).re + e * max (-max (e * (p.1.1 : ℂ).re) 0) (min p.2 0),
            (p.1.1 : ℂ).im) by fun_prop)) _))⟩
  let S : Set Torus := {p | 0 ≤ e * (p.1 : ℂ).re}
  have hG : ∀ p u, p ∈ S → -g p ≤ u → u ≤ 0 →
      betweenPoint e (p, u) = ⟨(p.1 : ℂ).re + e * u, (p.1 : ℂ).im⟩ := fun p u _ h1 h2 => by
    have h1' : -max (e * (p.1 : ℂ).re) 0 ≤ u := h1
    simp [betweenPoint, min_eq_left h2, max_eq_right h1']
  have hsurf : ∀ p u, p ∈ S → -g p ≤ u → u < 0 → ‖betweenPoint e (p, u)‖ < 1 := by
    intro p u hp h1 h2
    have hp' : max (e * (p.1 : ℂ).re) 0 = e * (p.1 : ℂ).re := max_eq_left hp
    have h1' : -max (e * (p.1 : ℂ).re) 0 ≤ u := h1
    have hz := sq_re_add_sq_im_circle p.1
    rw [hp'] at h1'
    have hx2 : (e * (p.1 : ℂ).re + u) ^ 2 < (e * (p.1 : ℂ).re) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    have e1 : (e * (p.1 : ℂ).re + u) ^ 2 = ((p.1 : ℂ).re + e * u) ^ 2 := by
      linear_combination ((p.1 : ℂ).re ^ 2 - u ^ 2) * he
    have e2 : (e * (p.1 : ℂ).re) ^ 2 = (p.1 : ℂ).re ^ 2 := by
      linear_combination (p.1 : ℂ).re ^ 2 * he
    rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hG p u hp h1 h2.le,
      Complex.sq_norm, Complex.normSq_apply]
    simp only
    linarith
  obtain ⟨F, hF, hrange, hFS, hFS'⟩ := Topology.exists_collarStretch hc
    ((ContinuousMap.mk j hj.continuous).comp ⟨i, hi.continuous⟩) (hj.injective.comp hi.injective)
    (S := S) (isClosed_le continuous_const (by fun_prop)) g (fun p => le_max_right _ _)
    (fun p hp => max_eq_right (not_le.1 hp).le) G
    (fun p hp => by
      show k (p.2, _) = j (i (c _))
      rw [hc0, hbd p.1 p.2 hp, ← hmer]
      refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
      show betweenPoint e (p, 0) = (p.1 : ℂ)
      rw [hG p 0 hp (neg_nonpos.2 (le_max_right _ _)) le_rfl]
      simp)
    (by
      rintro ⟨⟨z, w⟩, u⟩ ⟨hp, h1, h2⟩ ⟨⟨z', w'⟩, u'⟩ ⟨hp', h1', h2'⟩ h
      obtain ⟨hw, hd⟩ := Prod.ext_iff.1 (hk.injective h)
      have hd' : betweenPoint e ((z, w), u) = betweenPoint e ((z', w'), u') :=
        congrArg Subtype.val hd
      rw [hG _ _ hp h1 h2.le, hG _ _ hp' h1' h2'.le] at hd'
      obtain ⟨hre, him⟩ := Complex.ext_iff.1 hd'
      simp only at hre him hw
      have hp₀ : 0 ≤ e * (z : ℂ).re := hp
      have hp₀' : 0 ≤ e * (z' : ℂ).re := hp'
      have hsq : e * (z : ℂ).re = e * (z' : ℂ).re := by
        refine (sq_eq_sq₀ hp₀ hp₀').1 ?_
        have := sq_re_add_sq_im_circle z
        have := sq_re_add_sq_im_circle z'
        rw [mul_pow, mul_pow, show (z : ℂ).re ^ 2 = (z' : ℂ).re ^ 2 by rw [him] at *; linarith]
      have hzz : (z : ℂ).re = (z' : ℂ).re := by
        linear_combination e * hsq - ((z : ℂ).re - (z' : ℂ).re) * he
      have huu : u = u' := by linear_combination e * hre - e * hzz - (u - u') * he
      rw [show z = z' from Circle.ext (Complex.ext hzz him), hw, huu])
    (by
      rintro q hp h1 h2 ⟨x, hx⟩
      obtain ⟨d, ⟨b, rfl⟩, hb'⟩ := hinter ⟨⟨_, hx⟩, mem_range_self _⟩
      have := congrArg (fun s : SolidTorus => ‖(s.2 : ℂ)‖)
        (hk.injective (a₂ := (q.1.2, ⟨betweenPoint e q, betweenPoint_mem he q⟩)) hb')
      exact (hsurf q.1 q.2 hp h1 h2).ne
        (by simpa [SolidTorus.boundaryMap, Circle.norm_coe] using this.symm))
  refine ⟨F, hF, ?_, fun z w hz d hd => ?_, fun z w hz => ?_⟩
  · rw [hrange]
    refine congrArg₂ (· ∪ ·) rfl ?_
    ext v
    constructor
    · rintro ⟨⟨p, u⟩, ⟨hp, h1, h2⟩, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show 0 ≤ e * (betweenPoint e (p, u)).re
      rw [hG p u hp h1 h2]
      have hp₀ : 0 ≤ e * (p.1 : ℂ).re := hp
      have h1' : -(e * (p.1 : ℂ).re) ≤ u := by simpa [g, max_eq_left hp₀] using h1
      nlinarith
    · rintro ⟨⟨w, d⟩, hd, rfl⟩
      have hd0 : 0 ≤ e * (d : ℂ).re := hd
      have hn : (d : ℂ).re ^ 2 + (d : ℂ).im ^ 2 ≤ 1 := by
        have h := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 d.2)
        rw [Complex.sq_norm, Complex.normSq_apply] at h
        linarith
      set r := √(1 - (d : ℂ).im ^ 2)
      have hr : r ^ 2 = 1 - (d : ℂ).im ^ 2 := Real.sq_sqrt (by nlinarith)
      have hz : (⟨e * r, (d : ℂ).im⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
        refine mem_sphere_zero_iff_norm.2
          ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_)
        rw [Complex.sq_norm, Complex.normSq_apply]
        linear_combination r * r * he + hr
      have hle : e * (d : ℂ).re ≤ r := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) ?_
        rw [hr, mul_pow, sq e, he, one_mul]
        linarith
      refine ⟨((⟨_, hz⟩, w), e * (d : ℂ).re - r), ⟨?_, ?_, by linarith⟩, ?_⟩
      · show 0 ≤ e * (e * r)
        rw [← mul_assoc, he, one_mul]
        positivity
      · show -max (e * (e * r)) 0 ≤ _
        rw [← mul_assoc, he, one_mul, max_eq_left (Real.sqrt_nonneg _)]
        linarith
      · refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
        show betweenPoint e _ = (d : ℂ)
        rw [hG _ _ (show 0 ≤ e * (e * r) by rw [← mul_assoc, he, one_mul]; positivity)
          (show -max (e * (e * r)) 0 ≤ _ by
            rw [← mul_assoc, he, one_mul, max_eq_left (Real.sqrt_nonneg _)]; linarith)
          (by linarith)]
        exact Complex.ext (by simp only; linear_combination (d : ℂ).re * he) rfl
  · have h := hFS (z, w) hz
    rw [hc0] at h
    rw [h]
    refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
    show betweenPoint e _ = (d : ℂ)
    rw [hG _ _ hz le_rfl (neg_nonpos.2 (le_max_right _ _)), hd]
    refine Complex.ext ?_ rfl
    have hz' : max (e * (z : ℂ).re) 0 = e * (z : ℂ).re := max_eq_left hz
    show (z : ℂ).re + e * -max (e * (z : ℂ).re) 0 = 0
    rw [hz']
    linear_combination -(z : ℂ).re * he
  · have h := hFS' (z, w) (not_le.2 hz)
    rw [hc0] at h
    exact h

variable {τ₁ τ₂ : SolidTorus → SphereThree} {h₁ : IsTube τ₁} {h₂ : IsTube τ₂} {h : IsTube τ}
  {i₁ : knotExterior τ₁ → knotExterior τ} {i₂ : knotExterior τ₂ → knotExterior τ}

/-- The filling along the longitude of a split exterior is the union of the two exteriors, their
boundary tori identified by `(z, w) ↦ (-conj z, w)`. -/
theorem IsExteriorSplitting.exists_embeddings_of_longitude_filling [T2Space N]
    (s : IsExteriorSplitting h₁ h₂ h i₁ i₂) {j : knotExterior τ → N} {k : SolidTorus → N}
    (hj : IsClosedEmbedding j) (hk : IsClosedEmbedding k) (hcover : range j ∪ range k = univ)
    (hinter : range j ∩ range k ⊆ k '' SolidTorus.boundary)
    (hmer : ∀ z w : Circle, k (SolidTorus.boundaryMap (w, z)) = j (h.exteriorTorusMap (z, w))) :
    ∃ (g₁ : knotExterior τ₁ → N) (g₂ : knotExterior τ₂ → N), IsClosedEmbedding g₁ ∧
      IsClosedEmbedding g₂ ∧ range g₁ ∪ range g₂ = univ ∧
      ∀ x y, g₁ x = g₂ y ↔ ∃ z z' w : Circle, (z' : ℂ) = -conj (z : ℂ) ∧
        x = h₁.exteriorTorusMap (z, w) ∧ y = h₂.exteriorTorusMap (z', w) := by
  have := h₁.compactSpace_knotExterior
  have := h₂.compactSpace_knotExterior
  obtain ⟨F₁, hF₁, hr₁, hb₁, hb₁'⟩ := exists_side h₁ h s.isClosedEmbedding_left
    (show (-1 : ℝ) * -1 = 1 by norm_num)
    (fun z w hz => s.left_boundaryTorus z w (by linarith)) hj hk hinter hmer
  obtain ⟨F₂, hF₂, hr₂, hb₂, hb₂'⟩ := exists_side h₂ h s.isClosedEmbedding_right
    (one_mul (1 : ℝ)) (fun z w hz => s.right_boundaryTorus z w (by linarith)) hj hk hinter hmer
  refine ⟨F₁, F₂, F₁.continuous.isClosedEmbedding hF₁, F₂.continuous.isClosedEmbedding hF₂,
    eq_univ_of_forall fun v => ?_, ?_⟩
  · rw [hr₁, hr₂]
    rcases hcover.symm ▸ mem_univ v with ⟨x, rfl⟩ | ⟨⟨w, d⟩, rfl⟩
    · rcases s.range_union_range.symm ▸ mem_univ x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact .inl (.inl ⟨y, rfl⟩)
      · exact .inr (.inl ⟨y, rfl⟩)
    · rcases le_total (d : ℂ).re 0 with hd | hd
      · exact .inl (.inr ⟨(w, d), show 0 ≤ -1 * (d : ℂ).re by linarith, rfl⟩)
      · exact .inr (.inr ⟨(w, d), show 0 ≤ 1 * (d : ℂ).re by linarith, rfl⟩)
  have hglue : ∀ z z' w : Circle, (z' : ℂ) = -conj (z : ℂ) →
      F₁ (h₁.exteriorTorusMap (z, w)) = F₂ (h₂.exteriorTorusMap (z', w)) := by
    intro z z' w hz
    have hre : (z' : ℂ).re = -(z : ℂ).re := by rw [hz]; simp
    have him : (z' : ℂ).im = (z : ℂ).im := by rw [hz]; simp
    rcases le_or_gt (z : ℂ).re 0 with h0 | h0
    · have hd : (⟨0, (z : ℂ).im⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, ← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
          Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_re_add_sq_im_circle z]
      rw [hb₁ z w (by linarith) ⟨_, hd⟩ rfl, hb₂ z' w (by linarith) ⟨_, hd⟩ (by rw [him])]
    · rw [hb₁' z w (by linarith), hb₂' z' w (by linarith)]
      exact congrArg j ((s.eq_iff _ _).2 ⟨z, z', w, h0.le, hz, rfl, rfl⟩)
  intro x y
  refine ⟨fun hxy => ?_, ?_⟩
  swap
  · rintro ⟨z, z', w, hz, rfl, rfl⟩
    exact hglue z z' w hz
  -- a common point is a point of the seam
  obtain ⟨z, z', w, hz, hv⟩ : ∃ z z' w : Circle, (z' : ℂ) = -conj (z : ℂ) ∧
      F₁ x = F₁ (h₁.exteriorTorusMap (z, w)) := by
    have hseam : ∀ x' y', i₁ x' = i₂ y' → ∃ z z' w : Circle, (z' : ℂ) = -conj (z : ℂ) ∧
        j (i₁ x') = F₁ (h₁.exteriorTorusMap (z, w)) := by
      intro x' y' he
      obtain ⟨z, z', w, h0, hz, rfl, -⟩ := (s.eq_iff _ _).1 he
      refine ⟨z, z', w, hz, ?_⟩
      rcases h0.lt_or_eq with h0 | h0
      · exact (hb₁' z w (by linarith)).symm
      · have hd : (⟨0, (z : ℂ).im⟩ : ℂ) = (z : ℂ) := Complex.ext h0 rfl
        rw [hb₁ z w (by linarith) (SolidTorus.boundaryMap (w, z)).2 hd.symm]
        exact (congrArg j (s.left_boundaryTorus z w h0.ge)).trans (hmer z w).symm
    have hexists : ∀ z : Circle, ∃ z' : Circle, (z' : ℂ) = -conj (z : ℂ) := fun z =>
      ⟨⟨-conj (z : ℂ), mem_sphere_zero_iff_norm.2 (by simp [Circle.norm_coe])⟩, rfl⟩
    rcases hr₁.subset ⟨x, rfl⟩ with ⟨x', hx'⟩ | ⟨⟨w, d⟩, hd, hx'⟩ <;>
      rcases hr₂.subset ⟨y, rfl⟩ with ⟨y', hy'⟩ | ⟨⟨w', d'⟩, hd', hy'⟩
    · obtain ⟨z, z', w, hz, he⟩ := hseam x' y' (hj.injective (hx'.trans (hxy.trans hy'.symm)))
      exact ⟨z, z', w, hz, hx'.symm.trans he⟩
    · have he : j (i₁ x') = k (w', d') := hx'.trans (hxy.trans hy'.symm)
      obtain ⟨_, ⟨⟨w₀, z₀⟩, rfl⟩, hq⟩ := hinter ⟨⟨_, he⟩, mem_range_self _⟩
      obtain ⟨rfl, hd₀⟩ := Prod.ext_iff.1 (hk.injective hq)
      have hd₀' : (z₀ : ℂ) = (d' : ℂ) := congrArg Subtype.val hd₀
      have h0 : 0 ≤ (z₀ : ℂ).re := by
        have h2 : 0 ≤ 1 * (d' : ℂ).re := hd'
        rw [hd₀']
        linarith
      have he' : i₁ x' = i₂ (h₂.exteriorTorusMap (z₀, w₀)) := hj.injective <| by
        rw [he, ← hq, hmer]
        exact congrArg j (s.right_boundaryTorus z₀ w₀ h0).symm
      obtain ⟨z, z', w, hz, he''⟩ := hseam x' _ he'
      exact ⟨z, z', w, hz, hx'.symm.trans he''⟩
    · have he : j (i₂ y') = k (w, d) := hy'.trans (hxy.symm.trans hx'.symm)
      obtain ⟨_, ⟨⟨w₀, z₀⟩, rfl⟩, hq⟩ := hinter ⟨⟨_, he⟩, mem_range_self _⟩
      obtain ⟨rfl, hd₀⟩ := Prod.ext_iff.1 (hk.injective hq)
      have hd₀' : (z₀ : ℂ) = (d : ℂ) := congrArg Subtype.val hd₀
      have h0 : (z₀ : ℂ).re ≤ 0 := by
        have h2 : 0 ≤ -1 * (d : ℂ).re := hd
        rw [hd₀']
        linarith
      have he' : i₁ (h₁.exteriorTorusMap (z₀, w₀)) = i₂ y' := hj.injective <| by
        rw [he, ← hq, hmer]
        exact congrArg j (s.left_boundaryTorus z₀ w₀ h0)
      obtain ⟨z, z', w, hz, he''⟩ := hseam _ _ he'
      refine ⟨z, z', w, hz, ?_⟩
      rw [← he'', he', hxy, ← hy']
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hk.injective (hx'.trans (hxy.trans hy'.symm)))
      have h1 : 0 ≤ -1 * (d : ℂ).re := hd
      have h2 : 0 ≤ 1 * (d : ℂ).re := hd'
      have hn : (d : ℂ).im ^ 2 ≤ 1 := by
        have h := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 d.2)
        rw [Complex.sq_norm, Complex.normSq_apply] at h
        nlinarith
      obtain ⟨z, hzr, hzi⟩ : ∃ z : Circle, (z : ℂ).re ≤ 0 ∧ (z : ℂ).im = (d : ℂ).im := by
        refine ⟨⟨⟨-√(1 - (d : ℂ).im ^ 2), (d : ℂ).im⟩, mem_sphere_zero_iff_norm.2 ?_⟩,
          neg_nonpos.2 (Real.sqrt_nonneg _), rfl⟩
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
          Complex.normSq_apply]
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 - (d : ℂ).im ^ 2 by linarith)]
      obtain ⟨z', hz'⟩ := hexists z
      refine ⟨z, z', w, hz', ?_⟩
      rw [hb₁ z w (by linarith) d (Complex.ext (by show (d : ℂ).re = 0; linarith) hzi.symm)]
      exact hx'.symm
  exact ⟨z, z', w, hz, hF₁ hv, hF₂ (hxy.symm.trans (hv.trans (hglue z z' w hz)))⟩

end Canon

end
