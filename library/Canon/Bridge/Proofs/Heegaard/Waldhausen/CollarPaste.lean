import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Canon.Other.Proofs.Manifold.Isotopy
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A homeomorphism of split spaces made a product along the collars

Let two compact spaces be split by closed surfaces with two-sided collars, and let a homeomorphism
carry the sides to the sides. Both sides are pushed off a slab about the surface, and the slab is
filled by an isotopy of the restriction to the surface. So the homeomorphism is replaced by one
that keeps the sides and is near the surface the product of any isotopic map with the identity.

## Main results

* `Manifold3.CollarPaste.exists_homeomorph_collar_eq`
-/

noncomputable section

open Set Filter Function Topology
open scoped unitInterval

namespace Manifold3.CollarPaste

/-- The shift of the line by `ε` times a tent of height `2` about the origin. -/
def shift (ε t : ℝ) : ℝ := t + ε * max 0 (2 - |t| / 2)

/-- The shift is continuous. -/
theorem continuous_shift (ε : ℝ) : Continuous (shift ε) := by unfold shift; fun_prop

/-- The shift moves nothing outside `[-4, 4]`. -/
theorem shift_of_four_le_abs (ε : ℝ) {t : ℝ} (h : 4 ≤ |t|) : shift ε t = t := by
  rw [shift, max_eq_left (by linarith), mul_zero, add_zero]

/-- The origin goes to height `2 ε`. -/
theorem shift_zero (ε : ℝ) : shift ε 0 = 2 * ε := by simp [shift, mul_comm]

/-- Shifts of size at most one are increasing. -/
theorem strictMono_shift {ε : ℝ} (hε : |ε| ≤ 1) : StrictMono (shift ε) := by
  intro s t hst
  have h1 : |max 0 (2 - |s| / 2) - max 0 (2 - |t| / 2)| ≤ (t - s) / 2 := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
      show 2 - |s| / 2 - (2 - |t| / 2) = (|t| - |s|) / 2 by ring, abs_div, abs_two]
    gcongr
    exact (abs_abs_sub_abs_le_abs_sub t s).trans (abs_of_pos (sub_pos.2 hst)).le
  have h2 : |ε * (max 0 (2 - |s| / 2) - max 0 (2 - |t| / 2))| ≤ (t - s) / 2 := by
    rw [abs_mul]
    calc |ε| * |max 0 (2 - |s| / 2) - max 0 (2 - |t| / 2)| ≤ 1 * ((t - s) / 2) :=
          mul_le_mul hε h1 (abs_nonneg _) zero_le_one
      _ = (t - s) / 2 := one_mul _
  have h3 := (abs_le.1 h2).2
  simp only [shift]
  nlinarith

/-- Shifts are surjective. -/
theorem surjective_shift (ε : ℝ) : Surjective (shift ε) := by
  intro y
  have ha : 4 ≤ |(|y| + 4)| := by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg y]
  have hb : 4 ≤ |-(|y| + 4)| := by rw [abs_neg]; exact ha
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -(|y| + 4) ≤ |y| + 4 by
      linarith [abs_nonneg y]) (continuous_shift ε).continuousOn
    (show y ∈ Icc (shift ε (-(|y| + 4))) (shift ε (|y| + 4)) by
      rw [shift_of_four_le_abs ε ha, shift_of_four_le_abs ε hb]
      constructor <;> linarith [le_abs_self y, neg_le_abs y])
  exact ⟨x, hx⟩

/-- Above the origin the upward shift is at least `2`, with equality only at the origin. -/
theorem two_le_shift_one {t : ℝ} (ht : 0 ≤ t) : 2 + t / 2 ≤ shift 1 t := by
  rw [shift, one_mul, abs_of_nonneg ht]
  linarith [le_max_right 0 (2 - t / 2)]

/-- Below the origin the downward shift is at most `-2`. -/
theorem shift_neg_one_le {t : ℝ} (ht : t ≤ 0) : shift (-1) t ≤ -2 + t / 2 := by
  rw [shift, abs_of_nonpos ht]
  linarith [le_max_right 0 (2 - -t / 2)]

variable {S M : Type*} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace M] [T2Space M]
  {c : S × ℝ → M} (hc : IsOpenEmbedding c)

include hc in
/-- A shift of the collar coordinate, extended by the identity. -/
theorem exists_push {ε : ℝ} (hε : |ε| ≤ 1) :
    ∃ K : M ≃ₜ M, (∀ s t, K (c (s, t)) = c (s, shift ε t)) ∧ ∀ x ∉ range c, K x = x := by
  let r : S × ℝ ≃ₜ S × ℝ := (Homeomorph.refl S).prodCongr
    (StrictMono.orderIsoOfSurjective _ (strictMono_shift hε) (surjective_shift ε)).toHomeomorph
  obtain ⟨K, hK, hK'⟩ := Canon.exists_homeomorph_extend hc r
    (isCompact_univ.prod (isCompact_Icc (a := (-4 : ℝ)) (b := 4))) fun x hx => by
      refine Prod.ext rfl (shift_of_four_le_abs ε ?_)
      by_contra h
      exact hx ⟨trivial, abs_le.1 (not_le.1 h).le⟩
  exact ⟨K, fun s t => hK (s, t), fun x hx => hK' x fun h => hx (image_subset_range _ _ h)⟩

variable {g : M → ℝ} (hpos : ∀ s t, 0 < g (c (s, t)) ↔ 0 < t)
  (hzero : ∀ s t, g (c (s, t)) = 0 ↔ t = 0) (hsub : ∀ x, g x = 0 → x ∈ range c)

include hpos hzero in
omit [CompactSpace S] [TopologicalSpace S] [TopologicalSpace M] [T2Space M] in
/-- The function is negative exactly below the surface. -/
theorem neg_iff (s : S) (t : ℝ) : g (c (s, t)) < 0 ↔ t < 0 := by
  constructor
  · intro h
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exact ht
    · exact absurd ((hzero s t).2 ht) h.ne
    · exact absurd ((hpos s t).2 ht) h.not_gt
  · intro h
    rcases lt_trichotomy (g (c (s, t))) 0 with hg | hg | hg
    · exact hg
    · exact absurd ((hzero s t).1 hg) h.ne
    · exact absurd ((hpos s t).1 hg) h.not_gt

include hpos hzero hsub in
omit [CompactSpace S] [TopologicalSpace S] [T2Space M] in
/-- The upper side pushed up is strictly positive. -/
theorem pos_push {K : M ≃ₜ M} (hK : ∀ s t, K (c (s, t)) = c (s, shift 1 t))
    (hK' : ∀ x ∉ range c, K x = x) {x : M} (hx : 0 ≤ g x) : 0 < g (K x) := by
  by_cases hr : x ∈ range c
  · obtain ⟨⟨s, t⟩, rfl⟩ := hr
    have ht : 0 ≤ t := not_lt.1 fun h => ((neg_iff hpos hzero s t).2 h).not_ge hx
    rw [hK, hpos]
    linarith [two_le_shift_one ht]
  · rw [hK' x hr]
    exact hx.lt_of_ne fun h => hr (hsub x h.symm)

include hpos hzero hsub in
omit [CompactSpace S] [TopologicalSpace S] [T2Space M] in
/-- The lower side pushed down is strictly negative. -/
theorem neg_push {K : M ≃ₜ M} (hK : ∀ s t, K (c (s, t)) = c (s, shift (-1) t))
    (hK' : ∀ x ∉ range c, K x = x) {x : M} (hx : g x ≤ 0) : g (K x) < 0 := by
  by_cases hr : x ∈ range c
  · obtain ⟨⟨s, t⟩, rfl⟩ := hr
    have ht : t ≤ 0 := not_lt.1 fun h => ((hpos s t).2 h).not_ge hx
    rw [hK, neg_iff hpos hzero]
    linarith [shift_neg_one_le ht]
  · rw [hK' x hr]
    exact hx.lt_of_ne fun h => hr (hsub x h)

include hc hpos hzero hsub in
/-- A map given on the two pushed sides and on the slab is continuous. -/
theorem exists_paste {S' N : Type*} [TopologicalSpace S'] [TopologicalSpace N] {c' : S' × ℝ → N}
    (hc' : Continuous c') (hg : Continuous g) {F : M → N} (hF : Continuous F) {b : S → S'}
    (hb : ∀ s, F (c (s, 0)) = c' (b s, 0)) {β : ℝ → S → S'}
    (hβ : Continuous fun p : ℝ × S => β p.1 p.2) (hβ2 : ∀ t s, 2 ≤ |t| → β t s = b s)
    {Kp Km : M ≃ₜ M} (hKp : ∀ s t, Kp (c (s, t)) = c (s, shift 1 t))
    (hKp' : ∀ x ∉ range c, Kp x = x) (hKm : ∀ s t, Km (c (s, t)) = c (s, shift (-1) t))
    (hKm' : ∀ x ∉ range c, Km x = x) {Hp Hm : N → N} (hHp : Continuous Hp) (hHm : Continuous Hm)
    (hHp0 : ∀ s, Hp (c' (s, 0)) = c' (s, 2)) (hHm0 : ∀ s, Hm (c' (s, 0)) = c' (s, -2)) :
    ∃ f : M → N, Continuous f ∧ (∀ x, 0 ≤ g x → f (Kp x) = Hp (F x)) ∧
      (∀ x, g x ≤ 0 → f (Km x) = Hm (F x)) ∧
      (∀ s t, |t| ≤ 2 → f (c (s, t)) = c' (β t s, t)) ∧
      Kp '' {x | 0 ≤ g x} ∪ Km '' {x | g x ≤ 0} ∪ c '' (univ ×ˢ Icc (-2) 2) = univ := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · have hne : ∀ x, g x ≠ 0 := fun x hx => by
      obtain ⟨p, -⟩ := hsub x hx
      exact isEmptyElim p.1
    have hid : ∀ x, x ∉ range c := fun x ⟨p, _⟩ => isEmptyElim p.1
    refine ⟨fun x => if 0 ≤ g x then Hp (F x) else Hm (F x), ?_, fun x hx => ?_, fun x hx => ?_,
      fun s => isEmptyElim s, eq_univ_of_forall fun x => .inl ?_⟩
    · exact continuous_if (fun x hx => absurd (frontier_le_subset_eq continuous_const hg hx).symm
        (hne x)) (hHp.comp hF).continuousOn (hHm.comp hF).continuousOn
    · simp [hKp' x (hid x), hx]
    · simp [hKm' x (hid x), (hx.lt_of_ne (hne x)).not_ge]
    · exact (le_total 0 (g x)).imp (fun h => ⟨x, h, hKp' x (hid x)⟩)
        fun h => ⟨x, h, hKm' x (hid x)⟩
  let e := hc.toOpenPartialHomeomorph c
  have he : ∀ p, e.symm (c p) = p := fun p => hc.toOpenPartialHomeomorph_left_inv c
  set A₀ : Set M := c '' (univ ×ˢ Icc (-2 : ℝ) 2) with hA₀
  let f : M → N := fun x => if x ∈ A₀ then c' (β (e.symm x).2 (e.symm x).1, (e.symm x).2)
    else if 0 < g x then Hp (F (Kp.symm x)) else Hm (F (Km.symm x))
  have hf0 : ∀ s t, |t| ≤ 2 → f (c (s, t)) = c' (β t s, t) := fun s t ht => by
    simp only [f, if_pos (show c (s, t) ∈ A₀ from ⟨(s, t), ⟨trivial, abs_le.1 ht⟩, rfl⟩), he]
  have hfp : ∀ x, 0 ≤ g x → f (Kp x) = Hp (F x) := fun x hx => by
    by_cases h0 : Kp x ∈ A₀
    · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, e'⟩ := h0
      have hxr : x ∈ range c := by
        by_contra hr
        exact hr ⟨(s, t), e'.trans (hKp' x hr)⟩
      obtain ⟨⟨s', u⟩, rfl⟩ := hxr
      rw [hKp] at e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hc.injective e')
      have hu : 0 ≤ u := not_lt.1 fun h => ((neg_iff hpos hzero _ u).2 h).not_ge hx
      obtain rfl : u = 0 := le_antisymm (by linarith [two_le_shift_one hu, ht.2]) hu
      rw [hKp, shift_zero, mul_one, hf0 _ 2 (by norm_num), hb, hHp0, hβ2 2 _ (by norm_num)]
    · simp only [f, if_neg h0, if_pos (pos_push hpos hzero hsub hKp hKp' hx),
        Homeomorph.symm_apply_apply]
  have hfm : ∀ x, g x ≤ 0 → f (Km x) = Hm (F x) := fun x hx => by
    by_cases h0 : Km x ∈ A₀
    · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, e'⟩ := h0
      have hxr : x ∈ range c := by
        by_contra hr
        exact hr ⟨(s, t), e'.trans (hKm' x hr)⟩
      obtain ⟨⟨s', u⟩, rfl⟩ := hxr
      rw [hKm] at e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hc.injective e')
      have hu : u ≤ 0 := not_lt.1 fun h => ((hpos _ u).2 h).not_ge hx
      obtain rfl : u = 0 := le_antisymm hu (by linarith [shift_neg_one_le hu, ht.1])
      rw [hKm, shift_zero, show (2 : ℝ) * -1 = -2 by norm_num, hf0 _ (-2) (by norm_num), hb, hHm0,
        hβ2 (-2) _ (by norm_num)]
    · simp only [f, if_neg h0, if_neg (neg_push hpos hzero hsub hKm hKm' hx).not_gt,
        Homeomorph.symm_apply_apply]
  have hcover : Kp '' {x | 0 ≤ g x} ∪ Km '' {x | g x ≤ 0} ∪ A₀ = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, rfl⟩ := Kp.surjective x
    by_cases hy : 0 ≤ g y
    · exact .inl (.inl ⟨y, hy, rfl⟩)
    obtain ⟨z, hz⟩ := Km.surjective (Kp y)
    by_cases hzg : g z ≤ 0
    · exact .inl (.inr ⟨z, hzg, hz⟩)
    refine .inr ?_
    have hr : y ∈ range c := by
      by_contra hr
      rw [hKp' y hr] at hz
      have hzr : z ∉ range c := fun ⟨⟨s, t⟩, h⟩ => hr ⟨(s, shift (-1) t), by rw [← hKm, h, hz]⟩
      rw [hKm' z hzr] at hz
      exact hy (hz ▸ (not_le.1 hzg).le)
    obtain ⟨⟨s, u⟩, rfl⟩ := hr
    have hzr : z ∈ range c := by
      by_contra hzr
      exact hzr ⟨(s, shift 1 u), by rw [← hKp, ← hz, hKm' z hzr]⟩
    obtain ⟨⟨s', v⟩, rfl⟩ := hzr
    rw [hKp, hKm] at hz
    obtain ⟨rfl, hvu⟩ := Prod.mk.inj (hc.injective hz)
    have hu : u ≤ 0 := not_lt.1 fun h => hy ((hpos _ u).2 h).le
    have hv : 0 ≤ v := not_lt.1 fun h => hzg ((neg_iff hpos hzero _ v).2 h).le
    rw [hKp]
    refine ⟨_, ⟨trivial, ?_, ?_⟩, rfl⟩
    · rw [← hvu]
      linarith [(strictMono_shift (show |(-1 : ℝ)| ≤ 1 by norm_num)).monotone hv,
        shift_zero (-1)]
    · linarith [(strictMono_shift (show |(1 : ℝ)| ≤ 1 by norm_num)).monotone hu, shift_zero 1]
  refine ⟨f, ?_, hfp, hfm, hf0, hcover⟩
  have hA₀c : IsClosed A₀ :=
    ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hp : IsClosed (Kp '' {x | 0 ≤ g x}) :=
    Kp.isClosedMap _ (isClosed_le continuous_const hg)
  have hm : IsClosed (Km '' {x | g x ≤ 0}) :=
    Km.isClosedMap _ (isClosed_le hg continuous_const)
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hp hm) ?_
    (hp.union hm) hA₀c
  · refine ((hHp.comp hF).comp Kp.symm.continuous).continuousOn.congr ?_
    rintro _ ⟨x, hx, rfl⟩
    simp [hfp x hx]
  · refine ((hHm.comp hF).comp Km.symm.continuous).continuousOn.congr ?_
    rintro _ ⟨x, hx, rfl⟩
    simp [hfm x hx]
  · refine ContinuousOn.congr (f := fun x => c' (β (e.symm x).2 (e.symm x).1, (e.symm x).2)) ?_
      fun x hx => if_pos hx
    have hG : Continuous fun p : S × ℝ => c' (β p.2 p.1, p.2) :=
      hc'.comp ((hβ.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd)
    exact hG.comp_continuousOn (e.continuousOn_symm.mono fun x ⟨p, _, hp⟩ => by
      simpa [e] using ⟨p.1, p.2, hp⟩)

include hc hpos hzero hsub in
/-- A homeomorphism that keeps the sides is replaced by one that keeps them and is along the
collars the product of a given isotopic map of the surfaces with the identity. -/
theorem exists_homeomorph_collar_eq {S' N : Type*} [TopologicalSpace S'] [CompactSpace S']
    [TopologicalSpace N] [T2Space N] [CompactSpace M] {c' : S' × ℝ → N} (hc' : IsOpenEmbedding c')
    {g' : N → ℝ} (hpos' : ∀ s t, 0 < g' (c' (s, t)) ↔ 0 < t)
    (hzero' : ∀ s t, g' (c' (s, t)) = 0 ↔ t = 0) (hsub' : ∀ x, g' x = 0 → x ∈ range c')
    (hg : Continuous g) (hg' : Continuous g') (F : M ≃ₜ N)
    (hFp : ∀ x, 0 < g x ↔ 0 < g' (F x)) (hFz : ∀ x, g x = 0 ↔ g' (F x) = 0)
    {b φ : S ≃ₜ S'} (hb : ∀ s, F (c (s, 0)) = c' (b s, 0)) (hiso : Canon.AreIsotopic b φ) :
    ∃ F' : M ≃ₜ N, (∀ x, 0 < g x ↔ 0 < g' (F' x)) ∧ (∀ x, g x = 0 ↔ g' (F' x) = 0) ∧
      ∀ s t, |t| ≤ 1 → F' (c (s, t)) = c' (φ s, t) := by
  obtain ⟨G, hG, hG0, hG1⟩ := hiso
  let u : ℝ → I := fun t => projIcc 0 1 zero_le_one (2 - |t|)
  have hu : Continuous u := continuous_projIcc.comp (continuous_const.sub continuous_abs)
  have hu2 : ∀ t : ℝ, 2 ≤ |t| → u t = 0 := fun t ht => projIcc_of_le_left _ (by linarith)
  have hu1 : ∀ t : ℝ, |t| ≤ 1 → u t = 1 := fun t ht => projIcc_of_right_le _ (by linarith)
  let β : ℝ → S → S' := fun t s => (G (u t, s)).2
  let β' : ℝ → S' → S := fun t s => (G.symm (u t, s)).2
  have hβ : Continuous fun p : ℝ × S => β p.1 p.2 :=
    continuous_snd.comp (G.continuous.comp ((hu.comp continuous_fst).prodMk continuous_snd))
  have hβ' : Continuous fun p : ℝ × S' => β' p.1 p.2 :=
    continuous_snd.comp (G.symm.continuous.comp ((hu.comp continuous_fst).prodMk continuous_snd))
  have hG' : ∀ p, (G.symm p).1 = p.1 := fun p => by rw [← hG (G.symm p), G.apply_symm_apply]
  have hβl : ∀ t s, β' t (β t s) = s := fun t s => by
    show (G.symm (u t, (G (u t, s)).2)).2 = s
    rw [show (u t, (G (u t, s)).2) = G (u t, s) from Prod.ext (hG (u t, s)).symm rfl,
      G.symm_apply_apply]
  have hβr : ∀ t s, β t (β' t s) = s := fun t s => by
    show (G (u t, (G.symm (u t, s)).2)).2 = s
    rw [show (u t, (G.symm (u t, s)).2) = G.symm (u t, s) from Prod.ext (hG' (u t, s)).symm rfl,
      G.apply_symm_apply]
  have hβ2 : ∀ t s, 2 ≤ |t| → β t s = b s := fun t s ht => by
    show (G (u t, s)).2 = b s
    rw [hu2 t ht, hG0]
  have hβ'2 : ∀ t s, 2 ≤ |t| → β' t s = b.symm s := fun t s ht => by
    conv_lhs => rw [← b.apply_symm_apply s, ← hβ2 t _ ht]
    exact hβl t _
  have hb' : ∀ s, F.symm (c' (s, 0)) = c (b.symm s, 0) := fun s => by
    rw [F.symm_apply_eq, hb, b.apply_symm_apply]
  obtain ⟨Kp, hKp, hKp'⟩ := exists_push hc (ε := 1) (by norm_num)
  obtain ⟨Km, hKm, hKm'⟩ := exists_push hc (ε := -1) (by norm_num)
  obtain ⟨Hp, hHp, hHp'⟩ := exists_push hc' (ε := 1) (by norm_num)
  obtain ⟨Hm, hHm, hHm'⟩ := exists_push hc' (ε := -1) (by norm_num)
  have h2 : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → shift ε 0 = 2 * ε := fun ε _ => shift_zero ε
  obtain ⟨f, hf, hfp, hfm, hf0, hcov⟩ := exists_paste hc hpos hzero hsub hc'.continuous hg
    F.continuous hb hβ hβ2 hKp hKp' hKm hKm' Hp.continuous Hm.continuous
    (fun s => by rw [hHp, h2 1 (.inl rfl), mul_one])
    (fun s => by rw [hHm, h2 (-1) (.inr rfl)]; norm_num)
  obtain ⟨f', hf', hfp', hfm', hf0', hcov'⟩ := exists_paste hc' hpos' hzero' hsub' hc.continuous
    hg' F.symm.continuous hb' hβ' hβ'2 hHp hHp' hHm hHm' Kp.continuous Km.continuous
    (fun s => by rw [hKp, h2 1 (.inl rfl), mul_one])
    (fun s => by rw [hKm, h2 (-1) (.inr rfl)]; norm_num)
  have hFn : ∀ x, g x ≤ 0 ↔ g' (F x) ≤ 0 := fun x => by
    rw [← not_lt, ← not_lt, hFp]
  have hFg : ∀ x, 0 ≤ g x ↔ 0 ≤ g' (F x) := fun x => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hFp, eq_comm, hFz, eq_comm]
  have hl : ∀ x, f' (f x) = x := fun x => by
    rcases hcov.ge (mem_univ x) with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    · rw [hfp y hy, hfp' (F y) ((hFg y).1 hy), F.symm_apply_apply]
    · rw [hfm y hy, hfm' (F y) ((hFn y).1 hy), F.symm_apply_apply]
    · rw [hf0 s t (abs_le.2 ht), hf0' _ t (abs_le.2 ht), hβl]
  have hr : ∀ x, f (f' x) = x := fun x => by
    rcases hcov'.ge (mem_univ x) with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    · rw [hfp' y hy, hfp _ ((hFg _).2 (by rwa [F.apply_symm_apply])), F.apply_symm_apply]
    · rw [hfm' y hy, hfm _ ((hFn _).2 (by rwa [F.apply_symm_apply])), F.apply_symm_apply]
    · rw [hf0' s t (abs_le.2 ht), hf0 _ t (abs_le.2 ht), hβr]
  refine ⟨⟨⟨f, f', hl, hr⟩, hf, hf'⟩, fun x => ?_, fun x => ?_, fun s t ht => ?_⟩
  · show 0 < g x ↔ 0 < g' (f x)
    rcases hcov.ge (mem_univ x) with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    · rw [hfp y hy]
      exact iff_of_true (pos_push hpos hzero hsub hKp hKp' hy)
        (pos_push hpos' hzero' hsub' hHp hHp' ((hFg y).1 hy))
    · rw [hfm y hy]
      exact iff_of_false (neg_push hpos hzero hsub hKm hKm' hy).not_gt
        (neg_push hpos' hzero' hsub' hHm hHm' ((hFn y).1 hy)).not_gt
    · rw [hf0 s t (abs_le.2 ht), hpos, hpos']
  · show g x = 0 ↔ g' (f x) = 0
    rcases hcov.ge (mem_univ x) with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    · rw [hfp y hy]
      exact iff_of_false (pos_push hpos hzero hsub hKp hKp' hy).ne'
        (pos_push hpos' hzero' hsub' hHp hHp' ((hFg y).1 hy)).ne'
    · rw [hfm y hy]
      exact iff_of_false (neg_push hpos hzero hsub hKm hKm' hy).ne
        (neg_push hpos' hzero' hsub' hHm hHm' ((hFn y).1 hy)).ne
    · rw [hf0 s t (abs_le.2 ht), hzero, hzero']
  · show f (c (s, t)) = c' (φ s, t)
    rw [hf0 s t (by linarith)]
    show c' ((G (u t, s)).2, t) = _
    rw [hu1 t ht, hG1]

end Manifold3.CollarPaste
