import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowStrand
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Fields
import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map

/-!
# The bend of a strand is moved along the middle line

A plane automorphism moves a point of the middle line, away from the sides, to another one and
carries the straight stretches from it to the middles of top and bottom to those from the other.

## Main results

* `BordismPresentation.StringNets.exists_isPlaneAut_bend`: the automorphism.
* `BordismPresentation.StringNets.IsStrand.mapData`: moved strands are strands.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped NNReal

universe s v u

/-- The height over the middle line of a broken line between the middles of bottom and top, as a
part of the distance of the two ends. -/
def bendProfile (y : ℝ) : ℝ := 1 - |2 * y - 1|

theorem bendProfile_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : bendProfile y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩),
    sub_le_self _ (abs_nonneg _)⟩

/-- **The bend is moved**: the broken lines from the middle of the bottom over a point of the
middle line to the middle of the top go to one another. -/
theorem exists_isPlaneAut_bend {m m' : ℂ} (hm : m.re ∈ Icc (1 / 8 : ℝ) (7 / 8))
    (hmi : m.im = 1 / 2) (hm' : m'.re ∈ Icc (1 / 8 : ℝ) (7 / 8)) (hmi' : m'.im = 1 / 2) :
    ∃ D : ℂ ≃ₜ ℂ, IsPlaneAut D ∧ D m = m' ∧
      ∀ e ∈ ({⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩} : Set ℂ), ∀ s ∈ Icc (0 : ℝ) 1,
        D ((1 - s : ℝ) * e + (s : ℝ) * m) = (1 - s : ℝ) * e + (s : ℝ) * m' := by
  set k := m.re - 1 / 2 with hk
  set d := (m'.re - m.re) / 64 with hd
  have hd' : |d| * 16 ≤ 1 / 4 := by
    have : |m'.re - m.re| ≤ 3 / 4 :=
      abs_le.2 ⟨by linarith [hm.2, hm'.1], by linarith [hm.1, hm'.2]⟩
    rw [hd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    linarith
  -- the field of one step
  let P : ℂ → ℝ := fun x =>
    max 0 (min (1 - |2 * x.im - 1|) (8 * min x.re (1 - x.re)))
  have hP : IsTameFun 16 P := by
    have h2 : IsTameFun 16 fun x : ℂ => 2 * x.im + -1 :=
      (isTameFun_im.const_mul (K' := 16) (c := 2) (by norm_num)).add_const (-1)
    have h1 : IsTameFun 16 fun x : ℂ => 1 - |2 * x.im - 1| := by
      simpa [abs_eq_max_neg, sub_eq_add_neg] using ((h2.max h2.neg).neg).const_add 1
    have h3 : IsTameFun 16 fun x : ℂ => 8 * min x.re (1 - x.re) := by
      simpa [sub_eq_add_neg] using
        (isTameFun_re.min (isTameFun_re.neg.const_add 1)).const_mul (K' := 16) (c := 8)
          (by norm_num)
    exact (IsTameFun.const 0).max (h1.min h3)
  have hzero : ∀ x, x ∉ openUnitSquare → P x = 0 := fun x hx => by
    refine max_eq_left ?_
    by_contra h
    rw [not_le, lt_min_iff] at h
    have h1 := abs_lt.1 (show |2 * x.im - 1| < 1 by linarith [h.1])
    have h2 := lt_min_iff.1 (show (0 : ℝ) < min x.re (1 - x.re) by linarith [h.2])
    exact hx ⟨⟨h2.1, by linarith [h2.2]⟩, by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨F, hF, hFd, -⟩ := exists_isPlaneAut_disp (f := fun x => d * P x) (g := fun _ => 0)
    (hP.const_mul (by exact_mod_cast hd')) (IsTameFun.const 0)
    (fun x hx => by simp [hzero x hx]) (fun x _ => rfl)
  suffices h : ∀ j : ℕ, j ≤ 64 → ∃ D : ℂ ≃ₜ ℂ, IsPlaneAut D ∧ ∀ y ∈ Icc (0 : ℝ) 1,
      D ⟨1 / 2 + k * bendProfile y, y⟩ = ⟨1 / 2 + (k + j * d) * bendProfile y, y⟩ by
    obtain ⟨D, hD, hDy⟩ := h 64 le_rfl
    have key : ∀ e ∈ ({⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩} : Set ℂ), ∀ s ∈ Icc (0 : ℝ) 1,
        D ((1 - s : ℝ) * e + (s : ℝ) * m) = (1 - s : ℝ) * e + (s : ℝ) * m' := by
      intro e he s hs
      have hpt : ∀ n : ℂ, n.im = 1 / 2 →
          ((1 - s : ℝ) : ℂ) * e + (s : ℂ) * n = ⟨1 / 2 + (n.re - 1 / 2) *
            bendProfile ((1 - s) * e.im + s / 2), (1 - s) * e.im + s / 2⟩ := by
        intro n hn
        have hT : bendProfile ((1 - s) * e.im + s / 2) = s := by
          rcases he with rfl | rfl <;> simp only [bendProfile]
          · rw [abs_of_nonpos (by linarith [hs.2])]; ring
          · rw [abs_of_nonneg (by linarith [hs.2])]; ring
        rw [hT]
        have hre : e.re = 1 / 2 := by rcases he with rfl | rfl <;> rfl
        apply Complex.ext <;> simp [hre, hn] <;> ring
      have hy : (1 - s) * e.im + s / 2 ∈ Icc (0 : ℝ) 1 := by
        rcases he with rfl | rfl <;> simp only [mem_Icc] <;> constructor <;>
          linarith [hs.1, hs.2]
      rw [hpt m hmi, hpt m' hmi', ← hk, hDy _ hy,
        show k + (64 : ℕ) * d = m'.re - 1 / 2 by rw [hk, hd]; push_cast; ring]
    refine ⟨D, hD, ?_, key⟩
    have := key ⟨1 / 2, 0⟩ (Or.inl rfl) 1 (right_mem_Icc.2 zero_le_one)
    simpa using this
  intro j
  induction j with
  | zero => exact fun _ => ⟨Homeomorph.refl ℂ, IsPlaneAut.refl, fun y _ => by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨D, hD, hDy⟩ := ih (Nat.le_of_succ_le hj)
    refine ⟨D.trans F, hD.trans hF, fun y hy => ?_⟩
    show F (D _) = _
    rw [hDy y hy, hFd]
    have hj' : |k + j * d| ≤ 3 / 8 := by
      have hj64 : (j : ℝ) ≤ 64 := by exact_mod_cast Nat.le_of_succ_le hj
      have e : k + j * d = (1 - j / 64) * k + j / 64 * (m'.re - 1 / 2) := by rw [hk, hd]; ring
      rw [e, abs_le]
      have h0 : (0 : ℝ) ≤ j / 64 := by positivity
      have h1 : 0 ≤ 1 - (j : ℝ) / 64 := by linarith
      constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left hm.1 h1, mul_le_mul_of_nonneg_left hm.2 h1,
          mul_le_mul_of_nonneg_left hm'.1 h0, mul_le_mul_of_nonneg_left hm'.2 h0]
    obtain ⟨hT0, hT1⟩ := bendProfile_mem hy
    have hPv : P ⟨1 / 2 + (k + j * d) * bendProfile y, y⟩ = bendProfile y := by
      show max 0 (min (bendProfile y) _) = _
      rw [min_eq_left ?_, max_eq_right hT0]
      obtain ⟨a, b⟩ := abs_le.1 hj'
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8), le_min_iff]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right a hT0, mul_le_mul_of_nonneg_right b hT0]
    apply Complex.ext
    · show _ + d * P _ = _
      rw [hPv]
      push_cast
      ring
    · simp [disp]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {p m q : ℂ} {X : C}

/-- A map of the plane that keeps the piece and is affine along the two stretches, followed by a
map of the surface, carries a strand to a strand. -/
theorem IsStrand.mapData {φ : S → S} (hφ : Function.Injective φ) {D : ℂ → ℂ}
    (hDQ : D '' Q = Q) (hφh : ∀ z ∈ Q, φ (h z) = h (D z)) (hQ : Convex ℝ Q) (hQc : IsClosed Q)
    (hm : D m ∈ interior Q)
    (hleft : ∀ t ∈ Icc (0 : ℝ) 1, D ((1 - t : ℝ) * p + (t : ℝ) * m) =
      (1 - t : ℝ) * p + (t : ℝ) * D m)
    (hright : ∀ t ∈ Icc (0 : ℝ) 1, D ((1 - t : ℝ) * m + (t : ℝ) * q) =
      (1 - t : ℝ) * D m + (t : ℝ) * q)
    (H : IsStrand G h Q p m q X) :
    IsStrand (StringNets.mapData φ G) h Q p (D m) q X := by
  obtain ⟨hmQ, hpF, hqF, ⟨e, ψ, χ, hX, h0, h1, h2, h3, h4, h5, h6, hon⟩, hsub, hv⟩ := H
  have hmem : ∀ {a b : ℂ}, a ∈ Q → b ∈ Q → ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b ∈ Q := fun ha hb t ht => by
    rw [← Complex.real_smul, ← Complex.real_smul]
    exact hQ ha hb (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hback : ∀ x, φ x ∈ h '' Q → x ∈ h '' Q := by
    rintro x ⟨w, hw, e'⟩
    obtain ⟨z, hz, rfl⟩ := hDQ.symm.subset hw
    exact ⟨z, hz, hφ ((hφh z hz).trans e')⟩
  have hpQ := hQc.frontier_subset hpF
  have hqQ := hQc.frontier_subset hqF
  have hmQ' := interior_subset hmQ
  refine ⟨hm, hpF, hqF, ⟨e, ψ, χ, hX, h0, h1, h2, h3, h4, h5, h6, fun t ht => ?_⟩, ?_, ?_⟩
  · show φ (G.edge e (ψ t)) = _ ∧ φ (G.edge e (χ t)) = _
    rw [(hon t ht).1, (hon t ht).2, hφh _ (hmem hpQ hmQ' t ht), hφh _ (hmem hmQ' hqQ t ht),
      hleft t ht, hright t ht]
    exact ⟨rfl, rfl⟩
  · rintro y ⟨hy, hyQ⟩
    rw [support_mapData] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨z, hz, rfl⟩ := hsub ⟨hx, hback x hyQ⟩
    rcases hz with hz | hz
    · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hz
      refine ⟨_, .inl ?_, (hφh _ (hmem hpQ hmQ' t ht)).symm⟩
      exact mem_segment_iff_exists.2 ⟨t, ht, (hleft t ht).symm⟩
    · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hz
      refine ⟨_, .inr ?_, (hφh _ (hmem hmQ' hqQ t ht)).symm⟩
      exact mem_segment_iff_exists.2 ⟨t, ht, (hright t ht).symm⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ hyQ
    exact disjoint_left.1 hv ⟨v, rfl⟩ (hback _ hyQ)

end BordismPresentation.StringNets
