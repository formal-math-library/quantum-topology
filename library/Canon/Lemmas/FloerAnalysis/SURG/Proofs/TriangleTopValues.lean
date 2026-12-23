/-
The values of the domains at the tops on the two triangles of the torus.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopSides
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopTorus

/-!
# The values on the triangles of the torus

In the squeezed coordinates the three curves of the torus are `x ∈ ℤ`, `y ∈ ℤ` and
`x + y ∈ 3 / 10 + ℤ`.  Between the first two triangles the hexagon reaches out of the bands, so
there a domain has its value at the basepoint.  The middle curve has the crossing with the
longitude between the middles of the two edges, so the edge of a triangle from there to the
meridian passes one of them once more than the other.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.eq_of_isTriangleDomain_torus`: the values are constant.
* `FloerAnalysis.Surgery.TriangleFrame.exists_torusFactors`: the factors and the relation.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The squeeze on the first and on the last three eighths of the unit interval. -/
theorem squeeze_eighth_sides {ε x : ℝ} :
    (0 ≤ x → x ≤ 3 / 8 → squeeze (1 / 8) ε x = ε * x) ∧
      (5 / 8 ≤ x → x ≤ 1 → squeeze (1 / 8) ε x = 1 - ε * (1 - x)) := by
  constructor <;> intro h₁ h₂ <;>
    rw [squeeze_eq (by norm_num) (by norm_num) (m := 0) ⟨by push_cast; linarith,
      by push_cast; linarith⟩]
  · rw [middleStep_eq_zero (by norm_num) (by push_cast; linarith)]
    push_cast; ring
  · rw [middleStep_eq_one (by norm_num) (by push_cast; linarith)]
    push_cast; ring

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- In the two outer bands of the unit square one is on the cross. -/
theorem squeezePair_mem_cross_of_sides (hε : 0 < ε) (hr : ε ≤ F.radius) {p : ℝ × ℝ}
    (h : 0 ≤ p.1 ∧ p.1 ≤ 3 / 8 ∨ 5 / 8 ≤ p.1 ∧ p.1 ≤ 1 ∨ 5 / 8 ≤ p.2 ∧ p.2 ≤ 1) :
    squeezePair ε p ∈ cross F.radius := by
  have hlow : ∀ x, 0 ≤ x → x ≤ 3 / 8 → |squeeze (1 / 8) ε x| < F.radius := fun x h₁ h₂ => by
    rw [squeeze_eighth_sides.1 h₁ h₂, abs_of_nonneg (mul_nonneg hε.le h₁)]
    nlinarith
  have hhigh : ∀ x, 5 / 8 ≤ x → x ≤ 1 → |squeeze (1 / 8) ε x - 1| < F.radius := fun x h₁ h₂ => by
    rw [squeeze_eighth_sides.2 h₁ h₂, show 1 - ε * (1 - x) - 1 = -(ε * (1 - x)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hε.le (by linarith))]
    nlinarith
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact mem_cross.2 (Or.inl ⟨0, by simpa [squeezePair] using hlow _ h₁ h₂⟩)
  · exact mem_cross.2 (Or.inl ⟨1, by simpa [squeezePair] using hhigh _ h₁ h₂⟩)
  · exact mem_cross.2 (Or.inr ⟨1, by simpa [squeezePair] using hhigh _ h₁ h₂⟩)

/-- Inside the unit square off the two diagonal lines one is off the lines of the model. -/
theorem notMem_curves_of_square {p : ℝ × ℝ} (h₁ : p.1 ∈ Ioo (0 : ℝ) 1) (h₂ : p.2 ∈ Ioo (0 : ℝ) 1)
    (h₃ : p.1 + p.2 ≠ 3 / 10) (h₄ : p.1 + p.2 ≠ 13 / 10) :
    p ∉ TorusModel.curves (3 / 10) := by
  have hint : ∀ {x : ℝ} {m : ℤ}, x = m → x ∉ Ioo (0 : ℝ) 1 := by
    rintro x m rfl ⟨ha, hb⟩
    have ha' : 0 < m := by exact_mod_cast ha
    have hb' : m < 1 := by exact_mod_cast hb
    omega
  rintro ⟨m, hm | hm | hm⟩
  · exact hint hm h₁
  · exact hint hm h₂
  · have ha : (-1 : ℤ) < m := by
      have : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [h₁.1, h₂.1]
      exact_mod_cast this
    have hb : m < 2 := by
      have : (m : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith [h₁.2, h₂.2]
      exact_mod_cast this
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact h₃ (by push_cast at hm; linarith)
    · exact h₄ (by push_cast at hm; linarith)

variable (hr : ε ≤ F.radius) (hε8 : ε < 1 / 8)

include hr hε8

/-- **The values on the torus**: one on either triangle, and that of the basepoint between. -/
theorem eq_of_isTriangleDomain_torus {x y v : SymmetricProductSpace S (t + 1)} {f : S → ℤ}
    (hf : HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      x y v f) {p : ℝ × ℝ} :
    (0 < p.1 → 0 < p.2 → p.1 + p.2 < 3 / 10 →
      f (F.squeezedTorus ε p) = f (F.squeezedTorus ε (1 / 10, 1 / 10))) ∧
    (p.1 < 1 → p.2 < 1 → 13 / 10 < p.1 + p.2 →
      f (F.squeezedTorus ε p) = f (F.squeezedTorus ε (7 / 10, 7 / 10))) ∧
    (0 < p.1 → p.1 ≤ 3 / 8 → 0 < p.2 → p.2 ≤ 3 / 8 → 3 / 10 < p.1 + p.2 →
      f (F.squeezedTorus ε p) = f F.base) ∧
    (5 / 8 ≤ p.1 → p.1 < 1 → 5 / 8 ≤ p.2 → p.2 < 1 → p.1 + p.2 < 13 / 10 →
      f (F.squeezedTorus ε p) = f F.base) := by
  have hε1 : ε ≤ 1 := by linarith
  have hseg : ∀ {a b : ℝ × ℝ}, (∀ z ∈ segment ℝ a b, squeezePair ε z ∈ cross F.radius ∧
      z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 ∧ z.1 + z.2 ≠ 3 / 10 ∧ z.1 + z.2 ≠ 13 / 10) →
      f (F.squeezedTorus ε a) = f (F.squeezedTorus ε b) := by
    intro a b hz
    refine (eq_of_isPreconnected hf ((convex_segment a b).isPreconnected.image _ fun z hz' =>
      ((F.squeezedTorus_pos hε hε1 (hz z hz').1).1.contMDiffAt.continuousAt).continuousWithinAt)
      (disjoint_left.2 ?_) (mem_image_of_mem _ (left_mem_segment ℝ a b))
      (mem_image_of_mem _ (right_mem_segment ℝ a b))).symm
    rintro _ ⟨z, hz', rfl⟩ hm
    obtain ⟨hc, h₁, h₂, h₃, h₄⟩ := hz z hz'
    exact notMem_curves_of_square h₁ h₂ h₃ h₄
      ((F.squeezedTorus_mem_upperSet_iff hε (by linarith) hr hc).1 hm)
  have hout : ∀ {a : ℝ}, 3 / 8 ≤ a → a ≤ 5 / 8 →
      squeezePair ε (a, a) ∈ cross F.radius →
      f (F.squeezedTorus ε (a, a)) = f F.base := fun {a} h₁ h₂ hc =>
    eq_base_of_mem_component hf (F.base_mem_component_of_notMem_bands hε8 hr subset_rfl hc (by
      have key : ∀ m : ℤ, 3 / 8 ≤ |a - m| := fun m => by
        rcases le_or_gt m 0 with hm | hm
        · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
          exact le_trans (by linarith) (le_abs_self _)
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          exact le_trans (by linarith) (neg_le_abs _)
      rintro (⟨m, hm⟩ | ⟨m, hm⟩) <;> · simp only at hm; linarith [key m]))
  refine ⟨fun h₁ h₂ h₃ => hseg fun z hz => ?_, fun h₁ h₂ h₃ => hseg fun z hz => ?_,
    fun h₁ h₁' h₂ h₂' h₃ => (hseg (b := (3 / 8, 3 / 8)) fun z hz => ?_).trans
      (hout le_rfl (by norm_num) (squeezePair_mem_cross_of_sides hε hr
        (Or.inl ⟨by norm_num, le_rfl⟩))),
    fun h₁ h₁' h₂ h₂' h₃ => (hseg (b := (5 / 8, 5 / 8)) fun z hz => ?_).trans
      (hout (by norm_num) le_rfl (squeezePair_mem_cross_of_sides hε hr
        (Or.inr (Or.inl ⟨le_rfl, by norm_num⟩))))⟩ <;>
    obtain ⟨c, d, hc0, hd0, hcd, rfl⟩ := hz <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  · have e1 : 0 < c * p.1 + d * (1 / 10) := by
      rcases hc0.eq_or_lt with rfl | hc1
      · linarith
      · positivity
    have e2 : 0 < c * p.2 + d * (1 / 10) := by
      rcases hc0.eq_or_lt with rfl | hc1
      · linarith
      · positivity
    have e3 : c * p.1 + d * (1 / 10) + (c * p.2 + d * (1 / 10)) < 3 / 10 := by nlinarith
    exact ⟨squeezePair_mem_cross_of_sides hε hr (Or.inl ⟨by simp; linarith, by simp; linarith⟩),
      ⟨e1, by linarith⟩, ⟨e2, by linarith⟩, e3.ne, by linarith⟩
  · have e1 : c * p.1 + d * (7 / 10) < 1 := by nlinarith
    have e2 : c * p.2 + d * (7 / 10) < 1 := by nlinarith
    have e3 : 13 / 10 < c * p.1 + d * (7 / 10) + (c * p.2 + d * (7 / 10)) := by nlinarith
    refine ⟨squeezePair_mem_cross_of_sides hε hr ?_,
      ⟨by linarith, e1⟩, ⟨by linarith, e2⟩, by linarith, e3.ne'⟩
    rcases le_or_gt (5 / 8) (c * p.1 + d * (7 / 10)) with e | e
    · exact Or.inr (Or.inl ⟨by simp; linarith, by simp; linarith⟩)
    · exact Or.inr (Or.inr ⟨by simp; linarith, by simp; linarith⟩)
  · have e1 : 0 < c * p.1 + d * (3 / 8) ∧ c * p.1 + d * (3 / 8) ≤ 3 / 8 :=
      ⟨by nlinarith, by nlinarith⟩
    have e2 : 0 < c * p.2 + d * (3 / 8) ∧ c * p.2 + d * (3 / 8) ≤ 3 / 8 :=
      ⟨by nlinarith, by nlinarith⟩
    have e3 : 3 / 10 < c * p.1 + d * (3 / 8) + (c * p.2 + d * (3 / 8)) := by nlinarith
    exact ⟨squeezePair_mem_cross_of_sides hε hr (Or.inl ⟨by simp; linarith, by simp; linarith⟩),
      ⟨e1.1, by linarith⟩, ⟨e2.1, by linarith⟩, e3.ne', by linarith⟩
  · have e1 : 5 / 8 ≤ c * p.1 + d * (5 / 8) ∧ c * p.1 + d * (5 / 8) < 1 :=
      ⟨by nlinarith, by nlinarith⟩
    have e2 : 5 / 8 ≤ c * p.2 + d * (5 / 8) ∧ c * p.2 + d * (5 / 8) < 1 :=
      ⟨by nlinarith, by nlinarith⟩
    have e3 : c * p.1 + d * (5 / 8) + (c * p.2 + d * (5 / 8)) < 13 / 10 := by nlinarith
    exact ⟨squeezePair_mem_cross_of_sides hε hr
        (Or.inr (Or.inl ⟨by simp; linarith, by simp; linarith⟩)),
      ⟨by linarith, e1.2⟩, ⟨by linarith, e2.2⟩, by linarith, e3.ne⟩

variable [RiemannSurface S]

/-- **The factors on the torus.**  At the middle of the first short arc the jump is one multiple
of the difference of the two values, at that of the second another; the first point is on no
other upper circle; and for a domain at the two tops that is zero at the basepoint the two
multiples of its values differ by the one extra passage of the edge. -/
theorem exists_torusFactors :
    ∃ θ : ℝ, (∀ j, F.middleSystem hε hε' (Fin.last t) (Circle.exp θ) ∉
        range (F.meridianSystem j)) ∧
      (∀ j, F.middleSystem hε hε' (Fin.last t) (Circle.exp θ) ∉
        range (F.longitudeSystem ε j)) ∧
      ∃ J₁ J₂ : ℤ,
      (∀ (f : S → ℤ) (a b n : ℤ),
        (∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → p.1 + p.2 < 3 / 10 → f (F.squeezedTorus ε p) = a) →
        (∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ 3 / 8 → 0 < p.2 → p.2 ≤ 3 / 8 → 3 / 10 < p.1 + p.2 →
          f (F.squeezedTorus ε p) = b) →
        HasJump f (F.middleSystem hε hε' (Fin.last t)) θ n → n = (a - b) * J₁) ∧
      ∀ {v : SymmetricProductSpace S (t + 1)} {g : S → ℤ},
        HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
          (F.topFirst ε) (F.topSecond ε) v g → g F.base = 0 →
        g (F.squeezedTorus ε (1 / 10, 1 / 10)) * J₁ -
          g (F.squeezedTorus ε (7 / 10, 7 / 10)) * J₂ = -1 := by
  have hε1 : ε ≤ 1 := by linarith
  have hε2 : ε < 1 / 2 := by linarith
  have hpi := Real.pi_pos
  obtain ⟨hm, hl, hd⟩ := F.range_torus_subset hε hε' hr
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_middleSystem hε (by linarith) hr)
    (F.disjoint_middleSystem hε (by linarith) hr)
  set M := F.middleSystem hε hε' (Fin.last t) with hM
  set sq : ℝ → ℝ := fun r => squeeze (1 / 8) ε r * (2 * π) with hsq
  have hline : ∀ (r : ℝ) (k : ℤ),
      M (Circle.exp (sq r)) = F.squeezedTorus ε (r, 3 / 10 + k - r) := fun r k =>
    (F.line_exp hε hε' r k).2.1
  have hmono : ∀ {a b : ℝ}, a < b → squeeze (1 / 8) ε a < squeeze (1 / 8) ε b := fun hab =>
    strictMono_squeeze (by norm_num) (by norm_num) hε hε' hab
  -- the two middles and their neighbourhoods
  have hpoint : ∀ r : ℝ, ∀ k : ℤ, r ∈ Ioo (0 : ℝ) 1 → 3 / 10 + (k : ℝ) - r ∈ Ioo (0 : ℝ) 1 →
      (r ≤ 3 / 8 ∨ 5 / 8 ≤ r) →
      (∀ j, M (Circle.exp (sq r)) ∉ range (F.meridianSystem j)) ∧
      ∀ j, M (Circle.exp (sq r)) ∉ range (F.longitudeSystem ε j) := by
    intro r k h₁ h₂ h₃
    have hc : squeezePair ε (r, 3 / 10 + (k : ℝ) - r) ∈ cross F.radius :=
      squeezePair_mem_cross_of_sides hε hr (h₃.imp (fun e => ⟨h₁.1.le, e⟩)
        fun e => Or.inl ⟨e, h₁.2.le⟩)
    have hint : ∀ {x : ℝ} {m : ℤ}, x = m → x ∉ Ioo (0 : ℝ) 1 := by
      rintro x m rfl ⟨ha, hb'⟩
      have ha' : 0 < m := by exact_mod_cast ha
      have hb'' : m < 1 := by exact_mod_cast hb'
      omega
    constructor <;> intro j hj <;> rw [hline r k] at hj
    · obtain ⟨m, hm'⟩ := (F.squeezedTorus_mem_meridianSystem_iff hε hε1 hc).1
        (mem_iUnion.2 ⟨j, hj⟩)
      exact hint hm' h₁
    · obtain ⟨m, hm'⟩ := (F.squeezedTorus_mem_longitudeSystem_iff hε hε2 hc).1
        (mem_iUnion.2 ⟨j, hj⟩)
      exact hint hm' h₂
  have hfactor : ∀ (r : ℝ) (k : ℤ) (σ : ℝ), σ ≠ 0 → r ∈ Ioo (0 : ℝ) 1 →
      3 / 10 + (k : ℝ) - r ∈ Ioo (0 : ℝ) 1 → ∀ U ∈ 𝓝 ((r, 3 / 10 + (k : ℝ) - r) : ℝ × ℝ),
      (∀ p ∈ U, squeezePair ε p ∈ cross F.radius ∧ |p.1 + p.2 - (3 / 10 + k)| < 1) →
      ∃ J : ℤ, ∀ (f : S → ℤ) (a b n : ℤ),
        (∀ p ∈ U, σ * (p.1 + p.2 - (3 / 10 + k)) < 0 → f (F.squeezedTorus ε p) = a) →
        (∀ p ∈ U, 0 < σ * (p.1 + p.2 - (3 / 10 + k)) → f (F.squeezedTorus ε p) = b) →
        HasJump f M (sq r) n → n = (a - b) * J := by
    intro r k σ hσ h₁ h₂ U hU hUc
    obtain ⟨J, hJ⟩ := HS.exists_jumpFactor (c := M) (hb.injective (Fin.last t))
      (hb.contMDiff (Fin.last t)) (hb.velocity_ne_zero (Fin.last t)) (θ := sq r)
      (F.squeezedTorus_pos hε hε1 (hUc _ (mem_of_mem_nhds hU)).1).1
      (hline r k).symm (ℓ := fun p => σ * (p.1 + p.2 - (3 / 10 + k))) (by fun_prop) (by
        filter_upwards [hU] with p hp
        obtain ⟨hc, habs⟩ := hUc p hp
        rw [mul_eq_zero, or_iff_right hσ, sub_eq_zero]
        constructor
        · intro he
          obtain ⟨m, hm'⟩ := (F.squeezedTorus_mem_middleSystem_iff hε hε' hr hc).1
            (mem_iUnion.2 ⟨_, he⟩)
          have := eq_zero_of_intCast habs (k := m - k) (by push_cast; linarith)
          linarith
        · intro he
          refine ⟨Circle.exp (sq p.1), (hline p.1 k).trans (congrArg _ (Prod.ext rfl ?_))⟩
          show 3 / 10 + (k : ℝ) - p.1 = p.2
          linarith)
    refine ⟨J, fun f a b n ha hb' hn => hJ f a b n ?_ ?_ hn⟩
    · filter_upwards [hU] with p hp using ha p hp
    · filter_upwards [hU] with p hp using hb' p hp
  set U₁ : Set (ℝ × ℝ) := Ioo (0 : ℝ) (3 / 8) ×ˢ Ioo (0 : ℝ) (3 / 8) with hU₁
  set U₂ : Set (ℝ × ℝ) := Ioo (5 / 8 : ℝ) 1 ×ˢ Ioo (5 / 8 : ℝ) 1 with hU₂
  obtain ⟨J₁, hJ₁⟩ := hfactor (3 / 20) 0 1 one_ne_zero ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ U₁ ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩) fun p hp =>
      ⟨squeezePair_mem_cross_of_sides hε hr (Or.inl ⟨hp.1.1.le, hp.1.2.le⟩), by
        rw [abs_lt]
        constructor <;> push_cast <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩
  obtain ⟨J₂, hJ₂⟩ := hfactor (13 / 20) 1 (-1) (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ U₂ ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩) fun p hp =>
      ⟨squeezePair_mem_cross_of_sides hε hr (Or.inr (Or.inl ⟨hp.1.1.le, hp.1.2.le⟩)), by
        rw [abs_lt]
        constructor <;> push_cast <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩
  obtain ⟨hθa, hθc⟩ := hpoint (3 / 20) 0 ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (Or.inl (by norm_num))
  obtain ⟨hθa', hθc'⟩ := hpoint (13 / 20) 1 ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (Or.inr (by norm_num))
  refine ⟨sq (3 / 20), hθa, hθc, J₁, J₂, fun f a b n ha hb' hn => hJ₁ f a b n
    (fun p hp hlt => ha p hp.1.1 hp.2.1 (by push_cast at hlt; linarith))
    (fun p hp hlt => hb' p hp.1.1 hp.1.2.le hp.2.1 hp.2.2.le (by push_cast at hlt; linarith)) hn,
    fun {v g} hg hw => ?_⟩
  obtain ⟨s, u, hs, hu, hj⟩ := hg.upper
  have hC : ∀ θ, (∀ j, M (Circle.exp θ) ∉ range (F.meridianSystem j)) →
      (∀ j, M (Circle.exp θ) ∉ range (F.longitudeSystem ε j)) →
      HasJump g M θ (crossCount θ (s (Fin.last t)) (u (Fin.last t))) := fun θ h₁ h₂ =>
    hj (Fin.last t) θ fun e => e.elim (fun e => (mem_iUnion.1 e).elim h₁)
      fun e => (mem_iUnion.1 e).elim h₂
  have e₁ := hJ₁ g (g (F.squeezedTorus ε (1 / 10, 1 / 10))) 0 _
    (fun p hp hlt => ((eq_of_isTriangleDomain_torus hr hε8 hg).1 hp.1.1 hp.2.1
      (by push_cast at hlt; linarith)))
    (fun p hp hlt => ((eq_of_isTriangleDomain_torus hr hε8 hg).2.2.1 hp.1.1 hp.1.2.le hp.2.1
      hp.2.2.le (by push_cast at hlt; linarith)).trans hw) (hC _ hθa hθc)
  have e₂ := hJ₂ g (g (F.squeezedTorus ε (7 / 10, 7 / 10))) 0 _
    (fun p hp hlt => ((eq_of_isTriangleDomain_torus hr hε8 hg).2.1 hp.1.2 hp.2.2
      (by push_cast at hlt; linarith)))
    (fun p hp hlt => ((eq_of_isTriangleDomain_torus hr hε8 hg).2.2.2 hp.1.1.le hp.1.2 hp.2.1.le
      hp.2.2 (by push_cast at hlt; linarith)).trans hw) (hC _ hθa' hθc')
  -- the ends of the edge
  have hend : ∀ {P : Fin (t + 1) → S} {w : Fin (t + 1) → ℝ}, (∀ k, P k ∈
      range (F.middleSystem hε hε' k)) →
      SymmetricProductSpace.mk (fun k => F.middleSystem hε hε' k (Circle.exp (w k))) =
        SymmetricProductSpace.mk P → M (Circle.exp (w (Fin.last t))) = P (Fin.last t) :=
    fun hP he => congrFun (eq_of_mk_eq_mk_of_mem (a := fun k => range (F.middleSystem hε hε' k))
      (fun k l hkl => hb.disjoint hkl) (fun k => mem_range_self _) hP he) (Fin.last t)
  obtain ⟨hq₁, hq₂⟩ := F.torus_mem_middle hε hε'
  have hband : ∀ (i : Fin t) (r w : ℝ), w = ε * Real.sin r →
      F.band i (r, w) ∈ range (F.middleSystem hε hε' i.castSucc) := fun i r w hw' => by
    simp only [middleSystem, Fin.snoc_castSucc]
    exact F.mem_range_graphCircle_band i (fun s => by simp) hw'.symm
  have hsy := hend (Fin.lastCases (by simpa only [Fin.snoc_last] using hq₂) fun i => by
    simpa only [Fin.snoc_castSucc] using hband i (π / 2) ε (by simp)) hs
  have hux := hend (Fin.lastCases (by simpa only [Fin.snoc_last] using hq₁) fun i => by
    simpa only [Fin.snoc_castSucc] using hband i 0 0 (by simp)) hu
  rw [Fin.snoc_last, ← F.squeezedTorus_second] at hsy
  rw [Fin.snoc_last, ← F.squeezedTorus_first] at hux
  have hy0 : M (Circle.exp (sq (3 / 10))) = F.squeezedTorus ε (3 / 10, 0) := by
    rw [hline _ 0]; norm_num
  have hx0 : M (Circle.exp (sq 0)) = F.squeezedTorus ε (0, 3 / 10) := by
    rw [hline _ 0]; norm_num
  obtain ⟨m', hm'⟩ := Circle.exp_eq_exp.1 (hb.injective (Fin.last t) (hsy.trans hy0.symm))
  obtain ⟨m, hm''⟩ := Circle.exp_eq_exp.1 (hb.injective (Fin.last t) (hux.trans hx0.symm))
  have hsq0 : sq 0 = 0 := by
    have := squeeze_intCast (ε := ε) (0 : ℤ)
    push_cast at this
    show squeeze (1 / 8) ε 0 * (2 * π) = 0
    rw [this, zero_mul]
  have hsq1 : squeeze (1 / 8) ε 1 = 1 := by
    have := squeeze_intCast (ε := ε) (1 : ℤ)
    push_cast at this
    exact this
  have hord : ∀ {a b : ℝ}, a < b → sq a < sq b := fun hab =>
    mul_lt_mul_of_pos_right (hmono hab) Real.two_pi_pos
  have h01 : sq 1 = 2 * π := by show squeeze (1 / 8) ε 1 * (2 * π) = _; rw [hsq1, one_mul]
  have o₁ := hord (show (0 : ℝ) < 3 / 20 by norm_num)
  have o₂ := hord (show (3 / 20 : ℝ) < 3 / 10 by norm_num)
  have o₃ := hord (show (3 / 10 : ℝ) < 13 / 20 by norm_num)
  have o₄ := hord (show (13 / 20 : ℝ) < 1 by norm_num)
  rw [hm', hm''] at e₁ e₂
  simp only [crossCount, hsq0, zero_add] at e₁ e₂
  rw [show (m : ℝ) * (2 * π) - sq (3 / 20) = 0 + m * (2 * π) - sq (3 / 20) by ring,
    floor_turn (θ := sq (3 / 20)) (r := 0) m (by linarith) (by linarith),
    floor_turn_zero (θ := sq (3 / 20)) (r := sq (3 / 10)) m' (by linarith) (by linarith)] at e₁
  rw [show (m : ℝ) * (2 * π) - sq (13 / 20) = 0 + m * (2 * π) - sq (13 / 20) by ring,
    floor_turn (θ := sq (13 / 20)) (r := 0) m (by linarith) (by linarith),
    floor_turn (θ := sq (13 / 20)) (r := sq (3 / 10)) m' (by linarith) (by linarith)] at e₂
  simp only [sub_zero] at e₁ e₂
  linarith

end TriangleFrame

end FloerAnalysis.Surgery

end
