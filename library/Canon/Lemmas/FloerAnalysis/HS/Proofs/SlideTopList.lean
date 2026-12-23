/-
The classes of triangles at the tops of a slide and their count.
-/
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopTests
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FloerAnalysis.HS.TopTriangleList
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity

/-!
# The count at the tops of a slide

A multi-periodic domain that is non-negative off a closed set which leaves the test points free is
zero: on each group of circles of the pants the values at the free points of the axis and at the
point inside the translate alone leave no coefficient.  So when a class of triangles has
multiplicity zero off such a set, the rigid triangles with its vertices are those of index zero in
the classes that vanish off it, and odd numbers of these along families that tend to the constant
one give, for paths near the complex structure and in every generic set, a family with an odd
number of rigid triangles.

## Main results

* `FloerAnalysis.HS.eq_zero_of_slide_samples`: the samples on the pants.
* `FloerAnalysis.HS.SlideBase.AvoidsTopTests.eq_zero_of_nonneg`: the domains.
* `FloerAnalysis.HS.SlideBase.AvoidsTopTests.rigidTriangles_eq`: the rigid triangles.
* `FloerAnalysis.HS.SlideBase.exists_nhds_forall_odd_top`: the odd count.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS

/-- A point inside a circle has its real part inside the diameter. -/
theorem re_mem_Ioo_of_roundForm_neg {l r : ℝ} (hlr : l < r) {z : ℂ} (h : roundForm l r z < 0) :
    z.re ∈ Ioo l r := by
  rw [roundForm_eq] at h
  constructor <;> by_contra hz <;> nlinarith [not_lt.1 hz, sq_nonneg z.im]

/-- A point inside a circle is inside a circle with a larger diameter. -/
theorem roundForm_neg_of_roundForm_neg {l r l' r' : ℝ} (hlr : l < r) (hl : l' < l) (hr : r < r')
    {z : ℂ} (h : roundForm l r z < 0) : roundForm l' r' z < 0 := by
  obtain ⟨h1, h2⟩ := re_mem_Ioo_of_roundForm_neg hlr h
  rw [roundForm_eq] at h ⊢
  nlinarith [mul_pos (sub_pos.2 hl) (sub_pos.2 h2), mul_pos (sub_pos.2 hr) (sub_pos.2 h1),
    mul_pos (sub_pos.2 hl) (sub_pos.2 hr)]

/-- A point whose real part is outside a diameter is outside its circle. -/
theorem roundForm_pos_of_re {l r : ℝ} (hlr : l < r) {z : ℂ} (h : z.re < l ∨ r < z.re) :
    0 < roundForm l r z := by
  rw [roundForm_eq]
  rcases h with h | h <;> nlinarith [sq_nonneg z.im]

/-- **Samples on the pants.**  Let the discs be those of the kept circle, its slid translate and its
translate, of the old circle and its translate and of the slid circle, in the position of the plane
model.  If a combination vanishes at three points of the axis at the rims and is non-negative at
the points of the axis outside the two short intervals between the left ends of translates and slid
circles, and at a point inside each translate and outside the other two circles of its group, it is
trivial. -/
theorem eq_zero_of_slide_samples {W : Set ℂ} {Free : ℂ → Prop} {oL oR kL kR lS rS kL' kR' po qo pk
    qk x₀ x₂ x₄ : ℝ} (c₁ : x₀ < oL) (c₂ : oL < po) (c₃ : po < lS) (c₄ : lS < x₂) (c₅ : x₂ < oR)
    (c₆ : oR < qo) (c₇ : qo < kL) (c₈ : kL < pk) (c₉ : pk < kL') (d₀ : kL' < x₄) (d₁ : x₄ < kR)
    (d₂ : kR < qk) (d₃ : qk < kR') (d₄ : kR' < rS) {n : Fin 3 ⊕ Fin 2 ⊕ Unit → ℤ} {e : ℤ}
    (hwin : ∀ x : ℝ, x ∈ Icc x₀ lS ∪ Icc x₂ x₄ ∪ Icc kR kR' → (x : ℂ) ∈ W)
    (hfree : ∀ x : ℝ, x ∈ Icc x₀ lS ∪ Icc x₂ x₄ ∪ Icc kR kR' → x ∉ Icc po lS → x ∉ Icc pk kL' →
      Free x)
    (hval : ∀ z ∈ W, (∀ c : Fin 3 ⊕ Fin 2 ⊕ Unit, roundForm
        (Sum.elim ![kL, kL', pk] (Sum.elim ![oL, po] fun _ => lS) c)
        (Sum.elim ![kR, kR', qk] (Sum.elim ![oR, qo] fun _ => rS) c) z ≠ 0) →
      (Free z → 0 ≤ e + ∑ c, n c * if roundForm
          (Sum.elim ![kL, kL', pk] (Sum.elim ![oL, po] fun _ => lS) c)
          (Sum.elim ![kR, kR', qk] (Sum.elim ![oR, qo] fun _ => rS) c) z < 0 then 1 else 0) ∧
      (∀ x ∈ ({x₀, x₂, x₄} : Set ℝ), z = x → e + ∑ c, n c * (if roundForm
          (Sum.elim ![kL, kL', pk] (Sum.elim ![oL, po] fun _ => lS) c)
          (Sum.elim ![kR, kR', qk] (Sum.elim ![oR, qo] fun _ => rS) c) z < 0 then 1 else 0) = 0))
    (hk : ∃ z ∈ W, Free z ∧ roundForm pk qk z < 0 ∧ 0 < roundForm kL kR z ∧
      0 < roundForm kL' kR' z)
    (ho : ∃ z ∈ W, Free z ∧ roundForm po qo z < 0 ∧ 0 < roundForm oL oR z ∧ 0 < roundForm lS rS z)
    (c : Fin 3 ⊕ Fin 2 ⊕ Unit) : n c = 0 := by
  -- the value on a pattern of insides
  set V : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ := fun i₀ i₁ i₂ j₀ j₁ m => e + (n (.inl 0) * i₀ +
    n (.inl 1) * i₁ + n (.inl 2) * i₂ + (n (.inr (.inl 0)) * j₀ + n (.inr (.inl 1)) * j₁ +
      n (.inr (.inr ())) * m)) with hV
  let S : ℤ → ℝ → ℝ → ℂ → Prop := fun i l r z =>
    i = 1 ∧ roundForm l r z < 0 ∨ i = 0 ∧ 0 < roundForm l r z
  have hat : ∀ z ∈ W, ∀ {i₀ i₁ i₂ j₀ j₁ m : ℤ},
      S i₀ kL kR z → S i₁ kL' kR' z → S i₂ pk qk z →
      S j₀ oL oR z → S j₁ po qo z → S m lS rS z →
      (Free z → 0 ≤ V i₀ i₁ i₂ j₀ j₁ m) ∧
        ∀ x ∈ ({x₀, x₂, x₄} : Set ℝ), z = x → V i₀ i₁ i₂ j₀ j₁ m = 0 := by
    intro z hz i₀ i₁ i₂ j₀ j₁ m a₀ a₁ a₂ b₀ b₁ c₀
    have hσ : ∀ c, S ((Sum.elim ![i₀, i₁, i₂] (Sum.elim ![j₀, j₁] fun _ => m) :
        Fin 3 ⊕ Fin 2 ⊕ Unit → ℤ) c) (Sum.elim ![kL, kL', pk] (Sum.elim ![oL, po] fun _ => lS) c)
        (Sum.elim ![kR, kR', qk] (Sum.elim ![oR, qo] fun _ => rS) c) z := by
      rintro (k | k | ⟨⟩)
      · fin_cases k
        exacts [a₀, a₁, a₂]
      · fin_cases k
        exacts [b₀, b₁]
      · exact c₀
    have h := hval z hz fun c => by
      rcases hσ c with ⟨-, h⟩ | ⟨-, h⟩
      exacts [h.ne, h.ne']
    have hif : ∀ c, (if roundForm (Sum.elim ![kL, kL', pk] (Sum.elim ![oL, po] fun _ => lS) c)
        (Sum.elim ![kR, kR', qk] (Sum.elim ![oR, qo] fun _ => rS) c) z < 0 then (1 : ℤ) else 0) =
        Sum.elim ![i₀, i₁, i₂] (Sum.elim ![j₀, j₁] fun _ => m) c := fun c => by
      rcases hσ c with ⟨h1, h⟩ | ⟨h1, h⟩
      · rw [if_pos h]; exact h1.symm
      · rw [if_neg h.not_gt]; exact h1.symm
    simpa [hif, hV, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two] using h
  have sin : ∀ {x l r : ℝ}, l < x → x < r → S 1 l r x := fun h h' => Or.inl ⟨rfl, by
    simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith⟩
  have left : ∀ {x l r : ℝ}, l < r → x < l → S 0 l r x := fun hlr h =>
    Or.inr ⟨rfl, roundForm_pos_of_re hlr (Or.inl h)⟩
  have right : ∀ {x l r : ℝ}, l < r → r < x → S 0 l r x := fun hlr h =>
    Or.inr ⟨rfl, roundForm_pos_of_re hlr (Or.inr h)⟩
  have e₀ : V 0 0 0 0 0 0 = 0 :=
    (hat _ (hwin x₀ (Or.inl (Or.inl ⟨by linarith, c₁.le.trans (c₂.le.trans c₃.le)⟩)))
      (left (c₈.trans_le (c₉.le.trans (d₀.le.trans d₁.le))) (by linarith))
          (left (d₀.trans_le (d₁.le.trans (d₂.le.trans d₃.le)))
          (by linarith))
      (left (c₉.trans_le (d₀.le.trans (d₁.le.trans d₂.le))) (by linarith))
          (left (c₂.trans_le (c₃.le.trans (c₄.le.trans c₅.le))) c₁)
      (left (c₃.trans_le (c₄.le.trans (c₅.le.trans c₆.le))) (c₁.trans_le c₂.le))
          (left (by linarith) (c₁.trans_le (c₂.le.trans c₃.le)))).2
          x₀ (by simp) rfl
  have e₂ : V 0 0 0 1 1 1 = 0 :=
    (hat _ (hwin x₂ (Or.inl (Or.inr ⟨le_rfl, by linarith⟩)))
      (left (c₈.trans_le (c₉.le.trans (d₀.le.trans d₁.le))) (c₅.trans_le (c₆.le.trans c₇.le)))
          (left (d₀.trans_le (d₁.le.trans (d₂.le.trans d₃.le)))
          (by linarith))
      (left (c₉.trans_le (d₀.le.trans (d₁.le.trans d₂.le)))
          (c₅.trans_le (c₆.le.trans (c₇.le.trans c₈.le))))
          (sin (c₂.trans_le (c₃.le.trans c₄.le)) c₅)
      (sin (c₃.trans_le c₄.le) (c₅.trans_le c₆.le)) (sin c₄ (by linarith))).2 x₂ (by simp) rfl
  have e₄ : V 1 1 1 0 0 1 = 0 :=
    (hat _ (hwin x₄ (Or.inl (Or.inr ⟨by linarith, le_rfl⟩)))
      (sin (c₈.trans_le (c₉.le.trans d₀.le)) d₁) (sin d₀ (d₁.trans_le (d₂.le.trans d₃.le)))
      (sin (c₉.trans_le d₀.le) (d₁.trans_le d₂.le))
          (right (c₂.trans_le (c₃.le.trans (c₄.le.trans c₅.le)))
          (by linarith))
      (right (c₃.trans_le (c₄.le.trans (c₅.le.trans c₆.le)))
          (c₇.trans_le (c₈.le.trans (c₉.le.trans d₀.le)))) (sin (by linarith)
          (d₁.trans_le (d₂.le.trans (d₃.le.trans d₄.le))))).2 x₄ (by simp) rfl
  -- the free points of the axis
  have hA : 0 ≤ V 0 0 0 1 0 0 := by
    obtain ⟨x, hx⟩ : ∃ x, x = (oL + po) / 2 := ⟨_, rfl⟩
    have hax : x ∈ Icc x₀ lS ∪ Icc x₂ x₄ ∪ Icc kR kR' :=
      Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    exact (hat x (hwin x hax) (left (c₈.trans_le (c₉.le.trans (d₀.le.trans d₁.le))) (by linarith))
        (left
        (d₀.trans_le (d₁.le.trans (d₂.le.trans d₃.le))) (by linarith))
      (left (c₉.trans_le (d₀.le.trans (d₁.le.trans d₂.le))) (by linarith))
          (sin ((left_lt_add_div_two.2 c₂).trans_eq hx.symm)
          (by linarith))
      (left (c₃.trans_le (c₄.le.trans (c₅.le.trans c₆.le)))
          (hx.trans_lt (add_div_two_lt_right.2 c₂)))
          (left (by linarith) (by linarith))).1
      (hfree x hax (fun h => h.1.not_gt (hx.trans_lt (add_div_two_lt_right.2 c₂))) fun h =>
          by linarith [h.1, h.2])
  have hB : 0 ≤ V 0 0 0 0 1 1 := by
    obtain ⟨x, hx⟩ : ∃ x, x = (oR + qo) / 2 := ⟨_, rfl⟩
    have hax : x ∈ Icc x₀ lS ∪ Icc x₂ x₄ ∪ Icc kR kR' :=
      Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    exact (hat x (hwin x hax) (left (c₈.trans_le (c₉.le.trans (d₀.le.trans d₁.le))) (by linarith))
        (left
        (d₀.trans_le (d₁.le.trans (d₂.le.trans d₃.le))) (by linarith))
      (left (c₉.trans_le (d₀.le.trans (d₁.le.trans d₂.le))) (by linarith))
          (right (c₂.trans_le (c₃.le.trans (c₄.le.trans c₅.le)))
          ((left_lt_add_div_two.2 c₆).trans_eq hx.symm))
      (sin (by linarith) (hx.trans_lt (add_div_two_lt_right.2 c₆)))
          (sin (by linarith) (by linarith))).1
      (hfree x hax (fun h => by linarith [h.1, h.2]) fun h => by linarith [h.1, h.2])
  have hM : 0 ≤ V 0 0 0 0 0 1 := by
    obtain ⟨x, hx⟩ : ∃ x, x = (qo + kL) / 2 := ⟨_, rfl⟩
    have hax : x ∈ Icc x₀ lS ∪ Icc x₂ x₄ ∪ Icc kR kR' :=
      Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    exact (hat x (hwin x hax) (left (c₈.trans_le (c₉.le.trans (d₀.le.trans d₁.le)))
        (hx.trans_lt (add_div_two_lt_right.2 c₇))) (left
        (d₀.trans_le (d₁.le.trans (d₂.le.trans d₃.le))) (by linarith))
      (left (c₉.trans_le (d₀.le.trans (d₁.le.trans d₂.le)))
          ((hx.trans_lt (add_div_two_lt_right.2 c₇)).le.trans_lt c₈))
          (right (c₂.trans_le (c₃.le.trans (c₄.le.trans c₅.le)))
          (c₆.trans_le ((left_lt_add_div_two.2 c₇).trans_eq hx.symm).le))
      (right (c₃.trans_le (c₄.le.trans (c₅.le.trans c₆.le)))
          ((left_lt_add_div_two.2 c₇).trans_eq hx.symm))
          (sin (by linarith) (by linarith))).1
      (hfree x hax (fun h => by linarith [h.1, h.2]) fun h => by linarith [h.1, h.2])
  have hC : 0 ≤ V 1 0 0 0 0 1 := by
    obtain ⟨x, hx⟩ : ∃ x, x = (kL + pk) / 2 := ⟨_, rfl⟩
    have hax : x ∈ Icc x₀ lS ∪ Icc x₂ x₄ ∪ Icc kR kR' :=
      Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    exact (hat x (hwin x hax) (sin ((left_lt_add_div_two.2 c₈).trans_eq hx.symm) (by linarith))
      (left (d₀.trans_le (d₁.le.trans (d₂.le.trans d₃.le)))
          ((hx.trans_lt (add_div_two_lt_right.2 c₈)).le.trans_lt c₉))
          (left (c₉.trans_le (d₀.le.trans (d₁.le.trans d₂.le)))
          (hx.trans_lt (add_div_two_lt_right.2 c₈)))
      (right (c₂.trans_le (c₃.le.trans (c₄.le.trans c₅.le))) (by linarith))
          (right (c₃.trans_le (c₄.le.trans (c₅.le.trans c₆.le)))
          (c₇.trans_le ((left_lt_add_div_two.2 c₈).trans_eq hx.symm).le))
      (sin (by linarith) (by linarith))).1
      (hfree x hax (fun h => by linarith [h.1, h.2]) fun h => h.1.not_gt
          (hx.trans_lt (add_div_two_lt_right.2 c₈)))
  have hD : 0 ≤ V 0 1 1 0 0 1 := by
    obtain ⟨x, hx⟩ : ∃ x, x = (kR + qk) / 2 := ⟨_, rfl⟩
    have hax : x ∈ Icc x₀ lS ∪ Icc x₂ x₄ ∪ Icc kR kR' := Or.inr
        ⟨((left_lt_add_div_two.2 d₂).trans_eq hx.symm).le, by linarith⟩
    exact (hat x (hwin x hax) (right (c₈.trans_le (c₉.le.trans (d₀.le.trans d₁.le)))
        ((left_lt_add_div_two.2 d₂).trans_eq hx.symm))
        (sin (by linarith)
        ((hx.trans_lt (add_div_two_lt_right.2 d₂)).le.trans_lt d₃))
      (sin (by linarith) (hx.trans_lt (add_div_two_lt_right.2 d₂)))
          (right (c₂.trans_le (c₃.le.trans (c₄.le.trans c₅.le)))
          (by linarith))
      (right (c₃.trans_le (c₄.le.trans (c₅.le.trans c₆.le))) (by linarith))
          (sin (by linarith) (by linarith))).1
      (hfree x hax (fun h => by linarith [h.1, h.2]) fun h => by linarith [h.1, h.2])
  have hE : 0 ≤ V 0 1 0 0 0 1 := by
    obtain ⟨x, hx⟩ : ∃ x, x = (qk + kR') / 2 := ⟨_, rfl⟩
    have hax : x ∈ Icc x₀ lS ∪ Icc x₂ x₄ ∪ Icc kR kR' := Or.inr ⟨by linarith,
        (hx.trans_lt (add_div_two_lt_right.2 d₃)).le⟩
    exact (hat x (hwin x hax) (right (c₈.trans_le (c₉.le.trans (d₀.le.trans d₁.le)))
        (d₂.trans_le ((left_lt_add_div_two.2 d₃).trans_eq hx.symm).le)) (sin (by linarith)
        (hx.trans_lt (add_div_two_lt_right.2 d₃)))
      (right (c₉.trans_le (d₀.le.trans (d₁.le.trans d₂.le)))
          ((left_lt_add_div_two.2 d₃).trans_eq hx.symm))
          (right (c₂.trans_le (c₃.le.trans (c₄.le.trans c₅.le)))
          (by linarith))
      (right (c₃.trans_le (c₄.le.trans (c₅.le.trans c₆.le))) (by linarith)) (sin (by linarith)
          ((hx.trans_lt (add_div_two_lt_right.2 d₃)).le.trans_lt d₄))).1
      (hfree x hax (fun h => by linarith [h.1, h.2]) fun h => by linarith [h.1, h.2])
  -- the points inside one translate
  obtain ⟨zk, hzk, hzkX, zk3, zk1, zk2⟩ := hk
  obtain ⟨zo, hzo, hzoX, zo3, zo1, zo2⟩ := ho
  obtain ⟨rk, rk'⟩ := re_mem_Ioo_of_roundForm_neg (l := pk) (r := qk)
      (c₉.trans_le (d₀.le.trans (d₁.le.trans d₂.le))) zk3
  obtain ⟨ro, ro'⟩ := re_mem_Ioo_of_roundForm_neg (l := po) (r := qo)
      (c₃.trans_le (c₄.le.trans (c₅.le.trans c₆.le))) zo3
  have hK : 0 ≤ V 0 0 1 0 0 1 :=
    (hat zk hzk (Or.inr ⟨rfl, zk1⟩) (Or.inr ⟨rfl, zk2⟩) (Or.inl ⟨rfl, zk3⟩)
      (Or.inr ⟨rfl, roundForm_pos_of_re (c₂.trans_le (c₃.le.trans (c₄.le.trans c₅.le))) (Or.inr
          (c₆.trans_le (c₇.le.trans (c₈.le.trans rk.le))))⟩)
      (Or.inr ⟨rfl, roundForm_pos_of_re (c₃.trans_le (c₄.le.trans (c₅.le.trans c₆.le)))
          (Or.inr (c₇.trans_le (c₈.le.trans rk.le)))⟩)
      (Or.inl ⟨rfl, roundForm_neg_of_roundForm_neg (l := pk) (r := qk)
          (c₉.trans_le (d₀.le.trans (d₁.le.trans d₂.le)))
          (c₄.trans_le (c₅.le.trans (c₆.le.trans (c₇.le.trans c₈.le))))
        (d₃.trans_le d₄.le) zk3⟩)).1 hzkX
  have hO : 0 ≤ V 0 0 0 0 1 0 :=
    (hat zo hzo (Or.inr ⟨rfl, roundForm_pos_of_re (c₈.trans_le (c₉.le.trans (d₀.le.trans d₁.le)))
        (Or.inl (ro'.le.trans_lt c₇))⟩)
      (Or.inr ⟨rfl, roundForm_pos_of_re (d₀.trans_le (d₁.le.trans (d₂.le.trans d₃.le))) (Or.inl
          (((ro'.le.trans c₇.le).trans c₈.le).trans_lt c₉))⟩)
      (Or.inr ⟨rfl, roundForm_pos_of_re (c₉.trans_le (d₀.le.trans (d₁.le.trans d₂.le)))
          (Or.inl ((ro'.le.trans c₇.le).trans_lt c₈))⟩)
      (Or.inr ⟨rfl, zo1⟩) (Or.inl ⟨rfl, zo3⟩) (Or.inr ⟨rfl, zo2⟩)).1 hzoX
  simp only [hV, mul_zero, mul_one, add_zero, zero_add] at e₀ e₂ e₄ hA hB hM hC hD hE hK hO
  rcases c with k | k | ⟨⟩
  · fin_cases k <;> simp <;> linarith
  · fin_cases k <;> simp <;> linarith
  · linarith

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideBase D K}
  {a : Fin D.d → Circle → D.Surface} {η : ℝ}
  {hc : ∀ i, IsDiagramFamily D (B.families a η i)}
  {hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j)}
  {h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
    range (B.families a η i m) ∩ range (B.families a η j m') ∩
      range (B.families a η l m'') = ∅}
  {X Q : Set D.Surface}

namespace AvoidsTopTests

/-- The set misses the avoided set of the base. -/
theorem notMem_of_mem (hX : B.AvoidsTopTests η X) {p : D.Surface} (hp : p ∈ K) : p ∉ X :=
  fun h => disjoint_left.1 B.disjoint_skeleton_avoid (hX.subset_skeleton h) hp

/-- The values on the axis and at the points inside the translates leave no coefficient. -/
theorem eq_zero_of_values (hX : B.AvoidsTopTests η X) (hη : η ∈ Ioc 0 (1 / 16))
    {n : Fin 3 ⊕ Fin 2 ⊕ Unit → ℤ} {e : ℤ}
    (hval : ∀ z ∈ B.window, (∀ c, roundForm
        (B.modelLeft η (pantsIndex B.kept B.slid c).1 (pantsIndex B.kept B.slid c).2)
        (B.modelRight η (pantsIndex B.kept B.slid c).1 (pantsIndex B.kept B.slid c).2) z ≠ 0) →
      (B.chart z ∉ X → 0 ≤ e + ∑ c, n c * if roundForm
          (B.modelLeft η (pantsIndex B.kept B.slid c).1 (pantsIndex B.kept B.slid c).2)
          (B.modelRight η (pantsIndex B.kept B.slid c).1 (pantsIndex B.kept B.slid c).2) z < 0
          then 1 else 0) ∧
      (∀ i ∈ ({0, 2, 4} : Set (Fin 7)), z = B.modelMark i → e + ∑ c, n c * (if roundForm
          (B.modelLeft η (pantsIndex B.kept B.slid c).1 (pantsIndex B.kept B.slid c).2)
          (B.modelRight η (pantsIndex B.kept B.slid c).1 (pantsIndex B.kept B.slid c).2) z < 0
          then 1 else 0) = 0))
    (c : Fin 3 ⊕ Fin 2 ⊕ Unit) : n c = 0 := by
  -- the ends
  obtain ⟨hδ8, s1, s2, s3, s4, s5⟩ := B.small
  have hOL := B.shape.outLeft_lt; have hold := B.shape.old_lt; have hOR := B.shape.oldRight_lt
  have hkept := B.shape.kept_lt; have hKR := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hηδ : 0 < η * B.δ := mul_pos hη.1 hδ
  have hηδ' : η * B.δ ≤ B.δ / 16 := by nlinarith [hη.2]
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := translate_ends B.shape.kept_lt hηδ
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := translate_ends_offset B.shape.old_lt B.offset_nonneg
    ((le_abs_self _).trans_lt B.abs_offset_lt) hηδ
  set pk := (B.shape.keptLeft + B.shape.keptRight) / 2 + η * B.δ -
    Real.sqrt (((B.shape.keptRight - B.shape.keptLeft) / 2) ^ 2 + (η * B.δ) ^ 2) with hpk
  set qk := (B.shape.keptLeft + B.shape.keptRight) / 2 + η * B.δ +
    Real.sqrt (((B.shape.keptRight - B.shape.keptLeft) / 2) ^ 2 + (η * B.δ) ^ 2) with hqk
  set po := (B.shape.oldLeft + B.shape.oldRight) / 2 + η * B.δ -
    Real.sqrt (((B.shape.oldRight - B.shape.oldLeft) / 2) ^ 2 +
      2 * B.offset * (η * B.δ) + (η * B.δ) ^ 2) with hpo
  set qo := (B.shape.oldLeft + B.shape.oldRight) / 2 + η * B.δ +
    Real.sqrt (((B.shape.oldRight - B.shape.oldLeft) / 2) ^ 2 +
      2 * B.offset * (η * B.δ) + (η * B.δ) ^ 2) with hqo
  -- the discs in the order of the index
  set L : Fin 3 ⊕ Fin 2 ⊕ Unit → ℝ := Sum.elim ![B.shape.keptLeft, B.shape.keptLeft + B.δ / 8, pk]
    (Sum.elim ![B.shape.oldLeft, po] fun _ => B.shape.oldLeft + B.δ / 8) with hL
  set R : Fin 3 ⊕ Fin 2 ⊕ Unit → ℝ :=
    Sum.elim ![B.shape.keptRight, B.shape.keptRight + B.δ / 8, qk]
      (Sum.elim ![B.shape.oldRight, qo] fun _ => B.shape.outRight - B.δ / 8) with hR
  have hends : ∀ c, B.modelLeft η (pantsIndex B.kept B.slid c).1 (pantsIndex B.kept B.slid c).2 =
      L c ∧ B.modelRight η (pantsIndex B.kept B.slid c).1 (pantsIndex B.kept B.slid c).2 = R c := by
    rintro (k | k | ⟨⟩)
    · fin_cases k <;> simp [pantsIndex, modelLeft, modelRight, hL, hR, hpk, hqk]
    · fin_cases k <;>
        simp [pantsIndex, modelLeft, modelRight, hL, hR, hpo, hqo, B.kept_ne.symm]
    · simp [pantsIndex, modelLeft, modelRight, hL, hR, B.kept_ne.symm]
  simp only [hends, hL, hR] at hval
  have hwin : ∀ x : ℝ, x ∈ Icc (B.modelMark 0) (B.shape.oldLeft + B.δ / 8) ∪
      Icc (B.modelMark 2) (B.modelMark 4) ∪
      Icc B.shape.keptRight (B.shape.keptRight + B.δ / 8) → (x : ℂ) ∈ B.window := fun x hx => by
    refine B.enlarge_subset (B.shape.ofReal_mem_enlarge B.small ?_)
    simp only [modelMark, Matrix.cons_val] at hx
    rcases hx with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
  refine eq_zero_of_slide_samples (x₀ := B.modelMark 0) (x₂ := B.modelMark 2)
    (x₄ := B.modelMark 4) (Free := fun z => B.chart z ∉ X) ?_ o1 ?_ ?_ ?_ ?_ ?_ k1 ?_ ?_ ?_ ?_ ?_
    ?_ hwin (fun x hx h1 h2 hmem => ?_) (fun z hz hne => ⟨(hval z hz hne).1, ?_⟩) ?_ ?_ c
  rotate_right 4
  · obtain ⟨l, hl, hlx, hxr⟩ := hX.axis x (hwin x hx) hmem
    rcases hl with rfl | rfl <;>
      simp only [modelLeft, ↓reduceIte, if_neg B.kept_ne.symm, Matrix.cons_val] at hlx hxr
    exacts [h2 ⟨hlx, hxr⟩, h1 ⟨hlx, hxr⟩]
  · rintro x (rfl | rfl | rfl) he
    exacts [(hval z hz hne).2 0 (by simp) he, (hval z hz hne).2 2 (by simp) he,
      (hval z hz hne).2 4 (by simp) he]
  · simpa [modelLeft, modelRight, hpk, hqk] using hX.exists_point B.kept (Or.inl rfl)
  · simpa [modelLeft, modelRight, hpo, hqo, B.kept_ne.symm] using
      hX.exists_point B.slid (Or.inr rfl)
  all_goals first | (simp only [modelMark, Matrix.cons_val]; linarith) | linarith

/-- **Domains non-negative off the set vanish.** -/
theorem eq_zero_of_nonneg (hX : B.AvoidsTopTests η X) (hXc : IsClosed X)
    (hη : η ∈ Ioc 0 (1 / 16)) (hw : range D.w ⊆ K)
    (ht : HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q)
    (hQ : Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c))) (hQs : Disjoint Q B.skeleton)
    {φ : D.Surface → ℤ}
    (hφ : (familiesQuadruple D (B.families a η) hc hx h3).IsMultiPeriodicDomain φ)
    (hnn : ∀ p ∉ X, p ∉ (⋃ i, ⋃ c, range (B.families a η i c)) → 0 ≤ φ p) {p : D.Surface}
    (hp : p ∉ ⋃ i, ⋃ c, range (B.families a η i c)) : φ p = 0 := by
  choose α hinj hα using fun l : {l // l ≠ B.kept ∧ l ≠ B.slid} =>
    hX.exists_angle l.1 l.2.1 l.2.2
  let M₀ := B.slideModel hη hw hc hx h3
  let M : SlideModel (familiesQuadruple D (B.families a η) hc hx h3) :=
    { M₀ with
      angle₀ := α
      angle₁ := fun l => α l + π
      injective_height := hinj
      reversed_height := fun l c c' h => by
        change modelHeight η c (α l) < modelHeight η c' (α l) at h
        show modelHeight η c' (α l + π) < modelHeight η c (α l + π)
        fin_cases c <;> fin_cases c' <;> simp [modelHeight, wave] at h ⊢ <;> linarith }
  have hnear : ∀ x, x ∉ X → ∀ᶠ y in 𝓝 x,
      y ∉ (⋃ i, ⋃ c, range (B.families a η i c)) → 0 ≤ φ y := fun x hx =>
    Filter.mem_of_superset (hXc.isOpen_compl.mem_nhds hx) hnn
  refine M.eq_zero_of_pants_values ht hφ
    (fun q hq => hnn q (fun h => disjoint_left.1 hQs hq (hX.subset_skeleton h))
      (disjoint_left.1 hQ hq))
    (fun l θ hθ y hy _ => hnear _ (hα l θ hθ y hy)) (fun n e hval hrim => ?_) hp
  refine fun c => hX.eq_zero_of_values hη (e := e) (fun z hz hne =>
    ⟨fun hzX => hval z hz hne (0 ≤ ·) (hnear _ hzX),
      fun i hi he => hval z hz hne (· = 0) (he ▸ hrim _ ?_)⟩) c
  rcases hi with rfl | rfl | rfl <;> simp [M, M₀, slideModel]

/-- **The rigid triangles at the tops** are the triangles of index zero in the classes that vanish
off the set. -/
theorem rigidTriangles_eq (hX : B.AvoidsTopTests η X) (hXc : IsClosed X)
    (hη : η ∈ Ioc 0 (1 / 16)) (hw : range D.w ⊆ K)
    (ht : HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q)
    (hQ : Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c))) (hQs : Disjoint Q B.skeleton)
    (Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3))
    {x : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 2}
    {y : (familiesQuadruple D (B.families a η) hc hx h3).Generator 2 3}
    {v : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3}
    {ψ₀ : TriangleClass (torus (range ∘ B.coreCurve)) (torus (range ∘ B.slidFamily))
      (torus (range ∘ B.translateCurve η)) x.1 y.1 v.1}
    (hψ₀ : ∀ p ∉ X, IsTriangleMultiplicity p ψ₀ 0)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {t : ℝ} {L : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ B.coreCurve) (range ∘ B.slidFamily)
      (range ∘ B.translateCurve η) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac t L) :
    rigidTriangles (range ∘ B.coreCurve) (range ∘ B.slidFamily) (range ∘ B.translateCurve η)
        D.w L x.1 y.1 v.1 =
      {u | ∃ ψ : TriangleClass (torus (range ∘ B.coreCurve)) (torus (range ∘ B.slidFamily))
          (torus (range ∘ B.translateCurve η)) x.1 y.1 v.1,
        (∀ p ∈ Xᶜ ∩ (⋃ i, ⋃ c, range (B.families a η i c))ᶜ, IsTriangleMultiplicity p ψ 0) ∧
        (∀ μ, IsTriangleIndex (range ∘ B.coreCurve) (range ∘ B.slidFamily)
          (range ∘ B.translateCurve η) ψ μ ↔ μ = 0) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ} := by
  have hwn := (familiesQuadruple D (B.families a η) hc hx h3).w_notMem
  have hwoff : ∀ m, D.w m ∈ Xᶜ ∩ (⋃ i, ⋃ c, range (B.families a η i c))ᶜ := fun m =>
    ⟨hX.notMem_of_mem (hw (mem_range_self m)), fun hm =>
      let ⟨i, hi⟩ := mem_iUnion.1 hm; hwn m i hi⟩
  have hwfree : ∀ (ψ : TriangleClass (torus (range ∘ B.coreCurve)) (torus (range ∘ B.slidFamily))
      (torus (range ∘ B.translateCurve η)) x.1 y.1 v.1),
      (∀ m, IsTriangleMultiplicity (D.w m) ψ 0) → IsWFreeTriangle D.w ψ := fun ψ hψ m n => by
    refine ⟨fun hn => isTriangleMultiplicity_unique (fun k => ?_) hn (hψ m), fun h => h ▸ hψ m⟩
    exact ⟨fun e => hwn m 1 (mem_iUnion.2 ⟨k, e⟩), fun e => hwn m 2 (mem_iUnion.2 ⟨k, e⟩),
      fun e => hwn m 3 (mem_iUnion.2 ⟨k, e⟩)⟩
  ext u
  refine ⟨fun ⟨ψ, hψw, hμ, hu⟩ => ⟨ψ, fun p hp => ?_, hμ, hu⟩,
    fun ⟨ψ, hψ, hμ, hu⟩ => ⟨ψ, hwfree ψ fun m => hψ _ (hwoff m), hμ, hu⟩⟩
  exact isTriangleMultiplicity_of_mem_moduli
    (M := familiesQuadruple D (B.families a η) hc hx h3) Δ (i := 1) (j := 2) (l := 3) (by decide)
    (by decide) (by decide) (x := x) (y := y) (v := v)
    (hwfree ψ₀ fun m => hψ₀ _ (hwoff m).1) (O := Xᶜ) (fun q hq _ => hψ₀ q hq)
    (fun φ hφ hnn q hq => hX.eq_zero_of_nonneg hXc hη hw ht hQ hQs hφ hnn hq)
    hfam hψw hu hp.2 (hψ₀ p hp.1)

end AvoidsTopTests

/-- **The odd count at the tops.**  For paths near the complex structure every generic set holds a
family with an odd number of rigid triangles at vertices where a class vanishes off a set that
leaves the test points free, as soon as the triangles of index zero in the classes that vanish off
it are odd in number along families that tend to the constant one. -/
theorem exists_nhds_forall_odd_top (hX : B.AvoidsTopTests η X) (hXc : IsClosed X)
    (hη : η ∈ Ioc 0 (1 / 16)) (hw : range D.w ⊆ K)
    (ht : HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q)
    (hQ : Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c))) (hQs : Disjoint Q B.skeleton)
    (Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3))
    {x : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 2}
    {y : (familiesQuadruple D (B.families a η) hc hx h3).Generator 2 3}
    {v : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3}
    {ψ₀ : TriangleClass (torus (range ∘ B.coreCurve)) (torus (range ∘ B.slidFamily))
      (torus (range ∘ B.translateCurve η)) x.1 y.1 v.1}
    (hψ₀ : ∀ p ∉ X, IsTriangleMultiplicity p ψ₀ 0)
    (hodd : ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)))) →
      ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ n, IsTriangleFamily (range ∘ B.coreCurve) (range ∘ B.slidFamily)
          (range ∘ B.translateCurve η) Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1
          (L n)) →
        Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) →
        ∀ᶠ n in atTop, Odd {u | ∃ ψ : TriangleClass (torus (range ∘ B.coreCurve))
            (torus (range ∘ B.slidFamily)) (torus (range ∘ B.translateCurve η)) x.1 y.1 v.1,
          (∀ p ∈ Xᶜ ∩ (⋃ i, ⋃ c, range (B.families a η i c))ᶜ, IsTriangleMultiplicity p ψ 0) ∧
          (∀ μ, IsTriangleIndex (range ∘ B.coreCurve) (range ∘ B.slidFamily)
            (range ∘ B.translateCurve η) ψ μ ↔ μ = 0) ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (L n) ψ}.ncard) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ B.coreCurve) (range ∘ B.slidFamily)
            (range ∘ B.translateCurve η) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ Odd (rigidTriangles (range ∘ B.coreCurve) (range ∘ B.slidFamily)
            (range ∘ B.translateCurve η) D.w L x.1 y.1 v.1).ncard := by
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  exact exists_nhds_forall_generic (hJ₀ 1 2).1 (hJ₀ 2 3).1 fun J hJ hlim L hL hLlim =>
    (hodd J hJ hlim L hL hLlim).mono fun n hn => by
      rwa [hX.rigidTriangles_eq hXc hη hw ht hQ hQs Δ hψ₀ (hL n)]

end SlideBase

end FloerAnalysis.HS

end
