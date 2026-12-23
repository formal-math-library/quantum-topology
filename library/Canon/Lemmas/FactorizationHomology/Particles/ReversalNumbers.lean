/-
Turning configurations of points in an annulus inside out keeps their number.
-/
import Canon.Lemmas.FactorizationHomology.Particles.ConfigurationSheets
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The number of points of a configuration that is turned inside out

Let `φ` be a map from the finite sets of points of the plane without zero to itself with a homotopy
inverse, which up to homotopy exchanges the inside and the outside of the circle of radius one. The
number of points after `φ` does not change along a path. As the points of a configuration can be
moved so that just one of them is outside the circle, some configuration with a single image shows
that single points have single images.

* `FactorizationHomology.AnnulusReversal.ncard_points_eq_one`: the image of a single point.
* `FactorizationHomology.AnnulusReversal.ncard_points_fst` and
  `FactorizationHomology.AnnulusReversal.ncard_points_snd`: the same inside and outside the circle.
* `FactorizationHomology.AnnulusReversal.ncard_points_eq_two`: the image of two points.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory Topology Set

noncomputable section

namespace FactorizationHomology.AnnulusReversal

/-- The number of points after a map is the same at both ends of an edge. -/
theorem ncard_points_app_δ {A : SSet.{0}} {X : TopCat.{0}} {R : X → X → Prop} {z : C(X, ℂ)}
    (hz : IsEmbedding z) (hR : ∀ x y, R x y ↔ x ≠ y) (f : A ⟶ TopCat.configurations X R)
    (e : A _⦋1⦌) :
    (points z (f.app _ (A.δ 0 e))).ncard = (points z (f.app _ (A.δ 1 e))).ncard := by
  rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, ncard_points, ncard_points,
    ncard_tracks_δ hz hR, ncard_tracks_δ hz hR]

variable {X X₁ X₂ : TopCat.{0}} {z : C(X, ℂ)} {z₁ : C(X₁, ℂ)} {z₂ : C(X₂, ℂ)}
    (hz : IsEmbedding z) (hz' : Set.range z = {w | w ≠ 0})
    (hz₁ : IsEmbedding z₁) (hz₁' : Set.range z₁ = {w | w ≠ 0 ∧ ‖w‖ < 1})
    (hz₂ : IsEmbedding z₂) (hz₂' : Set.range z₂ = {w | 1 < ‖w‖})
    {R : X → X → Prop} {R₁ : X₁ → X₁ → Prop} {R₂ : X₂ → X₂ → Prop}
    (hR : ∀ x y, R x y ↔ x ≠ y) (hR₁ : ∀ x y, R₁ x y ↔ x ≠ y) (hR₂ : ∀ x y, R₂ x y ↔ x ≠ y)
    {φ : TopCat.configurations X R ⟶ TopCat.configurations X R}
    {φ₁ : TopCat.configurations X₁ R₁ ⟶ TopCat.configurations X₂ R₂}
    {φ₂ : TopCat.configurations X₂ R₂ ⟶ TopCat.configurations X₁ R₁}
    {μ : TopCat.configurations X₁ R₁ ⊗ TopCat.configurations X₂ R₂ ⟶ TopCat.configurations X R}
    (hμ : ∀ d S T, tracks z (μ.app d (S, T)) = tracks z₁ S ∪ tracks z₂ T)

include hμ in
/-- The points of a union. -/
theorem points_union (S : (TopCat.configurations X₁ R₁) _⦋0⦌)
    (T : (TopCat.configurations X₂ R₂) _⦋0⦌) :
    points z (μ.app _ (S, T)) = points z₁ S ∪ points z₂ T := by
  rw [points, hμ, image_union]
  rfl

include hz₁' hz₂' hμ in
/-- The number of points of a union. -/
theorem ncard_points_union (S : (TopCat.configurations X₁ R₁) _⦋0⦌)
    (T : (TopCat.configurations X₂ R₂) _⦋0⦌) :
    (points z (μ.app _ (S, T))).ncard = (points z₁ S).ncard + (points z₂ T).ncard := by
  rw [points_union hμ, ncard_union_eq _ (finite_points S) (finite_points T)]
  refine disjoint_left.2 fun w hw hw' => ?_
  have h := hz₁' ▸ points_subset_range S hw
  have h' := hz₂' ▸ points_subset_range T hw'
  exact h.2.not_gt h'

variable (hφμ : Homotopic (μ ≫ φ) ((φ₁ ⊗ₘ φ₂) ≫ (β_ _ _).hom ≫ μ))
    (hφ₀ : ∀ S : (TopCat.configurations X R) _⦋0⦌, S.1 = ∅ → (φ.app _ S).1 = ∅)
    {χ : TopCat.configurations X R ⟶ TopCat.configurations X R}
    (hφχ : Homotopic (φ ≫ χ) (𝟙 _)) (hχφ : Homotopic (χ ≫ φ) (𝟙 _))

include hz hz₁' hz₂' hR hμ hφμ in
/-- The number of points of a union that is turned inside out. -/
theorem ncard_points_reversed (S : (TopCat.configurations X₁ R₁) _⦋0⦌)
    (T : (TopCat.configurations X₂ R₂) _⦋0⦌) :
    (points z (φ.app _ (μ.app _ (S, T)))).ncard =
      (points z₂ (φ₁.app _ S)).ncard + (points z₁ (φ₂.app _ T)).ncard := by
  have h := hφμ.eq (N := fun v => (points z v).ncard) (ncard_points_app_δ hz hR (𝟙 _)) (S, T)
  refine h.trans ((ncard_points_union hz₁' hz₂' hμ _ _).trans (add_comm _ _))

include hz hR hz' in
/-- All single points give the same number of points. -/
theorem ncard_points_single {v w : (TopCat.configurations X R) _⦋0⦌} {a b : ℂ}
    (hv : points z v = {a}) (hw : points z w = {b}) :
    (points z (φ.app _ v)).ncard = (points z (φ.app _ w)).ncard := by
  have ha : a ∈ {w | w ≠ (0 : ℂ)} := hz' ▸ points_subset_range v (hv ▸ mem_singleton a)
  have hb : b ∈ {w | w ≠ (0 : ℂ)} := hz' ▸ points_subset_range w (hw ▸ mem_singleton b)
  let g : Unit → C(ℝ, ℂ) := fun _ =>
    ⟨fun t => Complex.exp ((1 - t) * Complex.log a + t * Complex.log b), by fun_prop⟩
  refine eq_of_isSheet hz hR (N := fun v => (points z (φ.app _ v)).ncard) (g := g)
    (ncard_points_app_δ hz hR φ) ⟨fun _ t _ => ?_, fun i j h => (h (Subsingleton.elim _ _)).elim⟩
    ?_ ?_
  · rw [hz']
    exact Complex.exp_ne_zero _
  · simp [hv, g, Complex.exp_log ha]
  · simp [hw, g, Complex.exp_log hb]

include hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ in
/-- One point of a configuration can be moved outwards and the others inwards. -/
theorem exists_eq_union {x : (TopCat.configurations X R) _⦋0⦌} (hx : (points z x).Nonempty)
    {α : Type*} {N : (TopCat.configurations X R) _⦋0⦌ → α}
    (hN : ∀ e, N ((TopCat.configurations X R).δ 0 e) = N ((TopCat.configurations X R).δ 1 e)) :
    ∃ S T b, points z₂ T = {b} ∧ N x = N (μ.app _ (S, T)) := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image _ norm (finite_points x) hx
  have h₀ (b) (hb : b ∈ points z x) : b ≠ 0 := by
    have h : b ∈ {w | w ≠ (0 : ℂ)} := hz' ▸ points_subset_range x hb
    exact h
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 (h₀ a ha)
  -- the factors by which the points move
  let m : ℂ → ℝ := fun b => if b = a then 2 / ‖a‖ else 1 / (2 * ‖a‖)
  have hm (b) : 0 < m b := by
    dsimp only [m]
    split_ifs <;> positivity
  have hma : m a * ‖a‖ = 2 := by simp [m, hpos.ne']
  have hmb {b : ℂ} (hb : b ≠ a) : m b * ‖a‖ = 1 / 2 := by
    simp only [m, if_neg hb]
    field_simp
  have hf (b) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t) + t * m b := by
    rcases ht.1.eq_or_lt with rfl | h
    · simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 ht.2) (mul_pos h (hm b))
  let g : points z x → C(ℝ, ℂ) := fun b => ⟨fun t => ((1 - t) + t * m b : ℝ) * b.1, by fun_prop⟩
  have hne (b : ℂ) (hb : b ∈ points z x) (hab : b ≠ a) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((1 - t) + t * m b : ℝ) * b ≠ ((1 - t) + t * m a : ℝ) * a := fun h => by
    have h₁ := congrArg norm h
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hf b t ht).le,
      Complex.norm_of_nonneg (hf a t ht).le] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (hmax b hb) (hf b t ht).le
    obtain rfl : t = 0 := ht.1.antisymm'
      (by linear_combination 2 / 3 * (h₂ - h₁ - t * (hma - hmb hab)))
    exact hab (by simpa using h)
  have hg : IsSheet z (Icc 0 1) g := by
    refine ⟨fun b t ht => hz' ▸ ?_, fun b c hbc t ht => ?_⟩
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hf b t ht).ne') (h₀ b b.2)
    · change ((1 - t) + t * m b : ℝ) * b.1 ≠ ((1 - t) + t * m c : ℝ) * c.1
      rcases eq_or_ne b.1 a with hb | hb
      · rw [hb]
        exact (hne c c.2 (fun h => hbc (Subtype.ext (hb.trans h.symm))) t ht).symm
      · rcases eq_or_ne c.1 a with hc | hc
        · rw [hc]
          exact hne b b.2 hb t ht
        · have hm' : m b = m c := by simp only [m, if_neg hb, if_neg hc]
          rw [hm']
          exact (mul_right_injective₀ (Complex.ofReal_ne_zero.2 (hf c t ht).ne')).ne
            fun h => hbc (Subtype.ext h)
  have hn (b : ℂ) : ‖(m b * b : ℂ)‖ = m b * ‖b‖ := by
    rw [norm_mul, Complex.norm_of_nonneg (hm b).le]
  obtain ⟨S, hS⟩ := exists_points_eq hz₁ hR₁ (A := (fun b => m b * b) '' (points z x \ {a}))
    ((finite_points x).sdiff.image _) (by
      rw [hz₁']
      rintro _ ⟨b, ⟨hb, hab⟩, rfl⟩
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (hm b).ne') (h₀ b hb), ?_⟩
      rw [hn]
      refine (mul_le_mul_of_nonneg_left (hmax b hb) (hm b).le).trans_lt ?_
      rw [hmb hab]
      norm_num)
  obtain ⟨T, hT⟩ := exists_points_eq hz₂ hR₂ (finite_singleton (m a * a : ℂ)) (by
    rw [hz₂', singleton_subset_iff, mem_ofPred, hn, hma]
    norm_num)
  have : Finite (points z x) := finite_points x
  refine ⟨S, T, _, hT, eq_of_isSheet hz hR hN hg ?_ ?_⟩
  · simp [g]
  · rw [points_union hμ, hS, hT, ← image_singleton (f := fun b : ℂ => (m b * b : ℂ)), ← image_union,
      sdiff_union_of_subset (singleton_subset_iff.2 ha), image_eq_range]
    simp [g]

include hφ₀ in
/-- No point is carried to no point. -/
theorem points_eq_empty {v : (TopCat.configurations X R) _⦋0⦌} (h : points z v = ∅) :
    points z (φ.app _ v) = ∅ := by
  rw [points, tracks, hφ₀ v (image_eq_empty.1 (image_eq_empty.1 h)), image_empty, image_empty]

include hz hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀ in
/-- No point is carried to no point on both sides of the circle. -/
theorem exists_points_eq_empty : ∃ S T, points z₁ S = ∅ ∧ points z₂ T = ∅ ∧
    (points z₂ (φ₁.app _ S)).ncard = 0 ∧ (points z₁ (φ₂.app _ T)).ncard = 0 := by
  obtain ⟨S, hS⟩ := exists_points_eq hz₁ hR₁ finite_empty (empty_subset _)
  obtain ⟨T, hT⟩ := exists_points_eq hz₂ hR₂ finite_empty (empty_subset _)
  have h := ncard_points_reversed hz hz₁' hz₂' hR hμ hφμ S T
  rw [points_eq_empty hφ₀ (by rw [points_union hμ, hS, hT, union_empty]), ncard_empty] at h
  exact ⟨S, T, hS, hT, by omega, by omega⟩

include hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀ hφχ hχφ in
/-- **A single point is carried to a single point.** -/
theorem ncard_points_eq_one {v : (TopCat.configurations X R) _⦋0⦌} {a : ℂ}
    (hv : points z v = {a}) : (points z (φ.app _ v)).ncard = 1 := by
  obtain ⟨S₀, T₀, hS₀, hT₀, h₀, -⟩ :=
    exists_points_eq_empty hz hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀
  have he : points z (μ.app _ (S₀, T₀)) = ∅ := by rw [points_union hμ, hS₀, hT₀, union_empty]
  obtain ⟨T, hT⟩ := exists_points_eq hz₂ hR₂ (finite_singleton (2 : ℂ)) (by simp [hz₂'])
  set w := μ.app _ (S₀, T)
  have hw : points z w = {2} := by rw [points_union hμ, hS₀, hT, empty_union]
  rw [ncard_points_single hz hz' hR hv hw]
  -- a configuration which goes to a single point
  have hχ : (points z (φ.app _ (χ.app _ w))).ncard = 1 := by
    have h := hχφ.eq (N := fun v => (points z v).ncard) (ncard_points_app_δ hz hR (𝟙 _)) w
    exact h.trans (by rw [NatTrans.id_app]; exact hw ▸ ncard_singleton _)
  have hle : (points z (φ.app _ w)).ncard ≤ 1 := by
    obtain ⟨S, T', b, hT', h⟩ := exists_eq_union hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ
      (x := χ.app _ w) (nonempty_iff_ne_empty.2 fun h => by
        rw [points_eq_empty hφ₀ h, ncard_empty] at hχ
        exact zero_ne_one hχ) (N := fun v => (points z (φ.app _ v)).ncard)
      (ncard_points_app_δ hz hR φ)
    have h₂ := ncard_points_reversed hz hz₁' hz₂' hR hμ hφμ S₀ T'
    have h₃ := ncard_points_reversed hz hz₁' hz₂' hR hμ hφμ S T'
    rw [ncard_points_single hz hz' hR hw (w := μ.app _ (S₀, T')) (b := b)
      (by rw [points_union hμ, hS₀, hT', empty_union])]
    omega
  refine hle.antisymm (Nat.one_le_iff_ne_zero.2 fun h => ?_)
  -- the empty configuration and a single point would go to the same place
  have h₂ : φ.app _ w = φ.app _ (μ.app _ (S₀, T₀)) := eq_of_points_eq hz (by
    rw [(ncard_eq_zero (finite_points _)).1 h, points_eq_empty hφ₀ he])
  have h₃ := hφχ.eq (N := fun v => (points z v).ncard) (ncard_points_app_δ hz hR (𝟙 _))
  have h₄ := (h₃ w).symm.trans ((congrArg (fun v => (points z (χ.app _ v)).ncard) h₂).trans (h₃ _))
  rw [NatTrans.id_app, types_id_apply, types_id_apply, hw, he] at h₄
  simp at h₄

include hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀ hφχ hχφ

/-- A single point inside the circle is carried to a single point. -/
theorem ncard_points_fst {S : (TopCat.configurations X₁ R₁) _⦋0⦌} {a : ℂ}
    (hS : points z₁ S = {a}) : (points z₂ (φ₁.app _ S)).ncard = 1 := by
  obtain ⟨S₀, T₀, hS₀, hT₀, -, h₀⟩ :=
    exists_points_eq_empty hz hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀
  have h := ncard_points_reversed hz hz₁' hz₂' hR hμ hφμ S T₀
  rw [ncard_points_eq_one hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀ hφχ hχφ (a := a)
    (by rw [points_union hμ, hS, hT₀, union_empty]), h₀] at h
  exact h.symm

/-- A single point outside the circle is carried to a single point. -/
theorem ncard_points_snd {T : (TopCat.configurations X₂ R₂) _⦋0⦌} {b : ℂ}
    (hT : points z₂ T = {b}) : (points z₁ (φ₂.app _ T)).ncard = 1 := by
  obtain ⟨S₀, T₀, hS₀, hT₀, h₀, -⟩ :=
    exists_points_eq_empty hz hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀
  have h := ncard_points_reversed hz hz₁' hz₂' hR hμ hφμ S₀ T
  rw [ncard_points_eq_one hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀ hφχ hχφ (a := b)
    (by rw [points_union hμ, hS₀, hT, empty_union]), h₀, zero_add] at h
  exact h.symm

/-- Two points are carried to two points. -/
theorem ncard_points_eq_two {v : (TopCat.configurations X R) _⦋0⦌} {r : ℝ} (hr : 0 < r)
    (hr' : r < 2) (hv : points z v = {2 + (r : ℂ), 2 - (r : ℂ)}) :
    (points z (φ.app _ v)).ncard = 2 := by
  obtain ⟨S, hS⟩ := exists_points_eq hz₁ hR₁ (finite_singleton ((1 - r / 2 : ℝ) : ℂ)) (by
    rw [hz₁', singleton_subset_iff]
    refine ⟨Complex.ofReal_ne_zero.2 (by linarith), ?_⟩
    rw [Complex.norm_of_nonneg] <;> linarith)
  obtain ⟨T, hT⟩ := exists_points_eq hz₂ hR₂ (finite_singleton ((1 + r / 2 : ℝ) : ℂ)) (by
    rw [hz₂', singleton_subset_iff, mem_ofPred, Complex.norm_of_nonneg] <;> linarith)
  have h := ncard_points_reversed hz hz₁' hz₂' hR hμ hφμ S T
  rw [ncard_points_fst hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀ hφχ hχφ hS,
    ncard_points_snd hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀ hφχ hχφ hT] at h
  refine Eq.trans ?_ h
  let g : Fin 2 → C(ℝ, ℂ) := ![⟨fun t => ((1 - t / 2) * (2 + r) : ℝ), by fun_prop⟩,
    ⟨fun t => ((1 - t / 2) * (2 - r) : ℝ), by fun_prop⟩]
  refine eq_of_isSheet hz hR (N := fun v => (points z (φ.app _ v)).ncard) (g := g)
    (ncard_points_app_δ hz hR φ) (isSheet_pair fun t ht => ?_) ?_ ?_
  · have h₀ : 0 < 1 - t / 2 := by linarith [ht.2]
    rw [hz']
    refine ⟨Complex.ofReal_ne_zero.2 (mul_pos h₀ (by linarith)).ne',
      Complex.ofReal_ne_zero.2 (mul_pos h₀ (by linarith)).ne', Complex.ofReal_injective.ne ?_⟩
    exact (mul_lt_mul_of_pos_left (by linarith) h₀).ne'
  · rw [hv, range_fin_two]
    simp [g]
  · rw [points_union hμ, hS, hT, range_fin_two, union_comm]
    exact congrArg₂ (fun a b : ℝ => {(a : ℂ), (b : ℂ)}) (by ring) (by ring)

end FactorizationHomology.AnnulusReversal
