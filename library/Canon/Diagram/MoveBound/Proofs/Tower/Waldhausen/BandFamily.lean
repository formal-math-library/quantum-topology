/-
Bands with piecewise affine heights in a set of weights.
-/
import Canon.Lemmas.FactorizationHomology.IntervalSqueeze
import Canon.Manifold3.CutAlong
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Bands in a set of weights

A family of bands about a surface is an open product neighbourhood of the surface whose closed
middle part is a union of hulls of at most four points, with the height affine on each of them.

## Main definitions

* `LowDimensionalTopology.Tower.IsBandFamily`: such a family, with a bound on the number of hulls.

## Main results

* `LowDimensionalTopology.Tower.IsBandFamily.exists_shrink`: bands fit into open sets about them.
* `LowDimensionalTopology.Tower.IsBandFamily.exists_union`: two families apart are one.
* `LowDimensionalTopology.Tower.IsBandFamily.isCutAlong_level`: the cut along a level of the heights.
-/

open Set Topology Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {N K L : ℕ} {Y : Set (Fin N → ℝ)} {S : Set Y} {c : S × ℝ → Y}

/-- **A family of bands.**  The product neighbourhood `c` of the compact surface `S` has as its
closed band `c (S × [-1, 1])` a union of at most `K` hulls of four points, and the height is affine
on each hull. -/
structure IsBandFamily (K : ℕ) (S : Set Y) (c : S × ℝ → Y) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  apply_zero : ∀ x : S, c (x, 0) = x
  isCompact : IsCompact S
  exists_hulls : ∃ F : Finset (Finset (Fin N → ℝ)), F.card ≤ K ∧ (∀ C ∈ F, C.card ≤ 4) ∧
    Subtype.val '' (c '' {p | |p.2| ≤ 1}) = ⋃ C ∈ F, convexHull ℝ (C : Set (Fin N → ℝ)) ∧
    ∀ C ∈ F, ∃ h : (Fin N → ℝ) →ᵃ[ℝ] ℝ, ∀ p : S × ℝ, |p.2| ≤ 1 →
      (c p : Fin N → ℝ) ∈ convexHull ℝ (C : Set (Fin N → ℝ)) → h (c p) = p.2

/-- A larger bound is one as well. -/
theorem IsBandFamily.mono (h : IsBandFamily K S c) (hKL : K ≤ L) : IsBandFamily L S c :=
  { h with exists_hulls := h.exists_hulls.imp fun _ hF => ⟨hF.1.trans hKL, hF.2⟩ }

/-- The closed band is closed. -/
theorem IsBandFamily.isClosed_band (h : IsBandFamily K S c) :
    IsClosed (c '' {p | |p.2| ≤ 1}) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 h.isCompact
  refine ((IsCompact.image ?_ h.isOpenEmbedding.continuous)).isClosed
  have : {p : S × ℝ | |p.2| ≤ 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by
    ext p
    simp [abs_le]
  exact this ▸ isCompact_univ.prod isCompact_Icc

/-- **The open band is the cut along the surface.** -/
theorem IsBandFamily.isCutAlong (h : IsBandFamily K S c) :
    IsCutAlong S (c '' {p | |p.2| < 1})ᶜ :=
  ⟨c, h.isOpenEmbedding, h.apply_zero, by simpa [abs_le] using h.isClosed_band, by
    simp [abs_lt]⟩

/-- A strictly increasing squeeze of the line into `(-1 - δ, 1 + δ)` that fixes `[-1, 1]`. -/
theorem exists_bandSqueeze {δ : ℝ} (hδ : 0 < δ) : ∃ f : ℝ → ℝ, IsOpenEmbedding f ∧
    (∀ r, |r| ≤ 1 → f r = r) ∧ ∀ r, |f r| < 1 + δ := by
  let k : ℝ → ℝ := fun r => max (-1) (min r 1)
  let f : ℝ → ℝ := fun r => k r + δ * ((r - k r) / (1 + |r - k r|))
  have hk : ∀ r, -1 ≤ k r ∧ k r ≤ 1 := fun r =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hid : ∀ r : ℝ, |r| ≤ 1 → f r = r := fun r hr => by
    obtain ⟨h1, h2⟩ := abs_le.1 hr
    simp [f, k, min_eq_left h2, max_eq_right h1]
  have hlt : ∀ r, |f r| < 1 + δ := fun r => by
    have h1 : |(r - k r) / (1 + |r - k r|)| < 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + |r - k r| by positivity),
        div_lt_one (by positivity)]
      linarith
    calc |f r| ≤ |k r| + |δ * ((r - k r) / (1 + |r - k r|))| := abs_add_le _ _
      _ < 1 + δ := by
        rw [abs_mul, abs_of_pos hδ]
        exact add_lt_add_of_le_of_lt (abs_le.2 (hk r)) (mul_lt_of_lt_one_right hδ h1)
  have hmono : StrictMono f := fun x y hxy => by
    have key : ∀ a b : ℝ, a ≤ b → a / (1 + |a|) ≤ b / (1 + |b|) := fun a b hab => by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith
      · nlinarith [abs_nonneg a, abs_nonneg b]
      · rw [abs_of_nonpos ha, abs_of_nonneg hb]; nlinarith
      · rw [abs_of_nonpos ha, abs_of_nonpos hb]; nlinarith
    have hkm : k x ≤ k y := max_le_max le_rfl (min_le_min hxy.le le_rfl)
    have hrm : x - k x ≤ y - k y := by
      simp only [k]
      rcases le_total x 1 with h | h <;> rcases le_total y 1 with h' | h' <;>
        simp only [min_eq_left, min_eq_right, h, h'] <;>
        rcases le_total (-1) x with h₁ | h₁ <;> rcases le_total (-1) y with h₂ | h₂ <;>
        simp only [max_eq_left, max_eq_right, h₁, h₂, show (-1 : ℝ) ≤ 1 by norm_num] <;> linarith
    rcases hkm.lt_or_eq with h | h
    · exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (key _ _ hrm) hδ.le)
    · refine add_lt_add_of_le_of_lt h.le (mul_lt_mul_of_pos_left ?_ hδ)
      have hlt' : x - k x < y - k y := by linarith
      refine (key _ _ hrm).lt_of_ne fun he => ?_
      rw [div_eq_div_iff (by positivity) (by positivity)] at he
      rcases le_total 0 (x - k x) with ha | ha <;> rcases le_total 0 (y - k y) with hb | hb
      · rw [abs_of_nonneg ha, abs_of_nonneg hb] at he; nlinarith
      · linarith
      · rw [abs_of_nonpos ha, abs_of_nonneg hb] at he; nlinarith
      · rw [abs_of_nonpos ha, abs_of_nonpos hb] at he; nlinarith
  have hc : Continuous f := by
    simp only [f, k]
    exact Continuous.add (by fun_prop) (continuous_const.mul
      (Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity))
  exact ⟨f, IntervalSqueeze.isOpenEmbedding_of_strictMono hc hmono, hid, hlt⟩

/-- **The bands fit into every open set about their closed part.** -/
theorem IsBandFamily.exists_shrink (h : IsBandFamily K S c) {U : Set Y} (hU : IsOpen U)
    (hband : c '' {p | |p.2| ≤ 1} ⊆ U) :
    ∃ c', IsBandFamily K S c' ∧ (∀ p : S × ℝ, |p.2| ≤ 1 → c' p = c p) ∧ range c' ⊆ U := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 h.isCompact
  obtain ⟨u, v, -, hv, hu, hIv, huv⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (hU.preimage h.isOpenEmbedding.continuous)
    fun p hp => hband ⟨p, abs_le.2 hp.2, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := isCompact_Icc.exists_thickening_subset_open hv hIv
  obtain ⟨f, hf, hid, hlt⟩ := exists_bandSqueeze hδ
  have hg : ∀ p : S × ℝ, |p.2| ≤ 1 → c (p.1, f p.2) = c p := fun p hp => by rw [hid _ hp]
  have himage : (fun p : S × ℝ => c (p.1, f p.2)) '' {p | |p.2| ≤ 1} = c '' {p | |p.2| ≤ 1} :=
    image_congr hg
  refine ⟨fun p => c (p.1, f p.2), ⟨h.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hf),
    fun x => by rw [hg (x, 0) (by simp)]; exact h.apply_zero x, h.isCompact, ?_⟩, hg, ?_⟩
  · obtain ⟨F, hF, hF4, hcover, hh⟩ := h.exists_hulls
    refine ⟨F, hF, hF4, himage ▸ hcover, fun C hC => (hh C hC).imp fun A hA p hp hpC => ?_⟩
    rw [hg p hp] at hpC ⊢
    exact hA p hp hpC
  · rintro _ ⟨p, rfl⟩
    refine huv (a := (p.1, f p.2)) ⟨hu (mem_univ _), hball ?_⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨max (-1) (min (f p.2) 1), ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩,
      ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 (hlt p.2)
    rw [Real.dist_eq, abs_lt]
    rcases le_total (f p.2) 1 with ha | ha <;> rcases le_total (-1) (f p.2) with hb | hb <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, ha, hb,
        show (-1 : ℝ) ≤ 1 by norm_num] <;> constructor <;> linarith

/-- **Cutting along a level of the heights leaves what the open bands leave.** -/
theorem IsBandFamily.isCutAlong_level (h : IsBandFamily K S c) {a : ℝ} (ha : |a| < 1) :
    IsCutAlong (c '' {p | p.2 = a}) (c '' {p | |p.2| < 1})ᶜ := by
  let f : ℝ → ℝ := fun r => r + a * max 0 (1 - |r|)
  have hmono : StrictMono f := fun x y hxy => by
    have hb : |max 0 (1 - |y|) - max 0 (1 - |x|)| ≤ y - x := by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show 1 - |y| - (1 - |x|) = |x| - |y| by ring, ← abs_of_pos (sub_pos.2 hxy),
        abs_sub_comm y x]
      exact abs_abs_sub_abs_le_abs_sub x y
    have : |a * (max 0 (1 - |y|) - max 0 (1 - |x|))| < y - x := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hb (abs_nonneg a)).trans_lt
        (mul_lt_of_lt_one_left (sub_pos.2 hxy) ha)
    have := neg_abs_le (a * (max 0 (1 - |y|) - max 0 (1 - |x|)))
    simp only [f]
    linarith
  have hf : IsOpenEmbedding f :=
    IntervalSqueeze.isOpenEmbedding_of_strictMono (by simp only [f]; fun_prop) hmono
  have hf0 : f 0 = a := by simp [f]
  have hf1 : f 1 = 1 ∧ f (-1) = -1 := by simp [f]
  let T : Set Y := c '' {p | p.2 = a}
  have hi : IsEmbedding fun s : S => c (s, a) :=
    h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft a)
  let ι : S ≃ₜ T := hi.toHomeomorph.trans (Homeomorph.setCongr (by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(s, a), rfl, rfl⟩
    · rintro ⟨⟨s, r⟩, rfl, rfl⟩
      exact ⟨s, rfl⟩))
  have himage : ∀ P : ℝ → Prop, ∀ (_ : ∀ r, P (f r) ↔ P r) (_ : ∀ r, P r → r ∈ range f),
      (fun q : T × ℝ => c (ι.symm q.1, f q.2)) '' {q | P q.2} = c '' {p | P p.2} := by
    intro P hP hr
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(ι.symm q.1, f q.2), (hP _).2 hq, rfl⟩
    · rintro ⟨⟨s, r⟩, hp, rfl⟩
      obtain ⟨r', rfl⟩ := hr r hp
      exact ⟨(ι s, r'), (hP r').1 hp, by simp⟩
  have hsurj : ∀ r, |r| ≤ 1 → r ∈ range f := fun r hr => by
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      hf.continuous.continuousOn
      (show r ∈ Icc (f (-1)) (f 1) by rw [hf1.1, hf1.2]; exact abs_le.1 hr)
    exact ⟨x, hx⟩
  refine ⟨fun q => c (ι.symm q.1, f q.2),
    h.isOpenEmbedding.comp (ι.symm.isOpenEmbedding.prodMap hf), fun x => ?_, ?_, ?_⟩
  · show c (ι.symm x, f 0) = x
    rw [hf0]
    exact congrArg Subtype.val (ι.apply_symm_apply x)
  · rw [himage (fun r => r ∈ Icc (-1 : ℝ) 1) (fun r => ?_) fun r hr => hsurj r (abs_le.2 hr)]
    · simpa [abs_le] using h.isClosed_band
    · conv_lhs => rw [mem_Icc, ← hf1.2, hmono.le_iff_le]
      rw [mem_Icc, ← hf1.1, hmono.le_iff_le, hf1.1]
  · rw [himage (fun r => r ∈ Ioo (-1 : ℝ) 1) (fun r => ?_) fun r hr => hsurj r (abs_le.2
      ⟨hr.1.le, hr.2.le⟩)]
    · simp [abs_lt]
    · conv_lhs => rw [mem_Ioo, ← hf1.2, hmono.lt_iff_lt]
      rw [mem_Ioo, ← hf1.1, hmono.lt_iff_lt, hf1.1]

/-- **Two families apart are one.** -/
theorem IsBandFamily.exists_union {S' : Set Y} {c' : S' × ℝ → Y} (h : IsBandFamily K S c)
    (h' : IsBandFamily L S' c') (hd : Disjoint (range c) (range c')) :
    ∃ c'' : ↥(S ∪ S') × ℝ → Y, IsBandFamily (K + L) (S ∪ S') c'' ∧
      ∀ P : ℝ → Prop, c'' '' {p | P p.2} = c '' {p | P p.2} ∪ c' '' {p | P p.2} := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.1 h.isCompact
  have : CompactSpace S' := isCompact_iff_compactSpace.1 h'.isCompact
  let i : S ⊕ S' → ↥(S ∪ S') :=
    Sum.elim (inclusion subset_union_left) (inclusion subset_union_right)
  have hbij : Function.Bijective i := by
    refine ⟨?_, fun x => x.2.elim (fun hx => ⟨.inl ⟨x, hx⟩, rfl⟩) fun hx => ⟨.inr ⟨x, hx⟩, rfl⟩⟩
    refine Function.Injective.sumElim (inclusion_injective _) (inclusion_injective _)
      fun x y e => ?_
    have e' : (x : Y) = y := congrArg Subtype.val e
    exact disjoint_left.1 hd ⟨_, h.apply_zero x⟩ ⟨_, (h'.apply_zero y).trans e'.symm⟩
  have hi : Continuous (Equiv.ofBijective i hbij) :=
    (continuous_inclusion _).sumElim (continuous_inclusion _)
  let e : (S ⊕ S') × ℝ ≃ₜ ↥(S ∪ S') × ℝ :=
    hi.homeoOfEquivCompactToT2.prodCongr (Homeomorph.refl ℝ)
  let g : S × ℝ ⊕ S' × ℝ → Y := Sum.elim c c'
  have hg : IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap (h.isOpenEmbedding.continuous.sumElim
      h'.isOpenEmbedding.continuous) (Function.Injective.sumElim h.isOpenEmbedding.injective
        h'.isOpenEmbedding.injective fun x y e => ?_) ?_
    · exact disjoint_left.1 hd ⟨x, rfl⟩ ⟨y, e.symm⟩
    · exact h.isOpenEmbedding.isOpenMap.sumElim h'.isOpenEmbedding.isOpenMap
  let m : S × ℝ ⊕ S' × ℝ ≃ₜ ↥(S ∪ S') × ℝ := Homeomorph.sumProdDistrib.symm.trans e
  refine ⟨g ∘ m.symm, ?_, ?_⟩
  swap
  · intro P
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q | q, rfl⟩ := m.surjective p
      · exact .inl ⟨q, hp, by simp [g]⟩
      · exact .inr ⟨q, hp, by simp [g]⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact ⟨m (.inl q), hq, by simp [g]⟩
      · exact ⟨m (.inr q), hq, by simp [g]⟩
  refine ⟨hg.comp m.symm.isOpenEmbedding, fun x => ?_, h.isCompact.union h'.isCompact, ?_⟩
  · obtain ⟨q | q, hq⟩ : ∃ q : S × ℝ ⊕ S' × ℝ, m q = (x, 0) := m.surjective _
    all_goals
      rw [← hq, Function.comp_apply, m.symm_apply_apply]
      obtain ⟨q, r⟩ := q
      obtain ⟨hx, rfl⟩ := Prod.ext_iff.1 hq
    · exact (h.apply_zero q).trans (congrArg Subtype.val hx)
    · exact (h'.apply_zero q).trans (congrArg Subtype.val hx)
  obtain ⟨F, hF, hF4, hcover, hh⟩ := h.exists_hulls
  obtain ⟨F', hF', hF4', hcover', hh'⟩ := h'.exists_hulls
  refine ⟨F ∪ F', (Finset.card_union_le _ _).trans (add_le_add hF hF'), fun C hC =>
    (Finset.mem_union.1 hC).elim (hF4 C) (hF4' C), ?_, fun C hC => ?_⟩
  · have hi : (g ∘ m.symm) '' {p | |p.2| ≤ 1} =
        c '' {p | |p.2| ≤ 1} ∪ c' '' {p | |p.2| ≤ 1} := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨q | q, rfl⟩ := m.surjective p
        · exact .inl ⟨q, hp, by simp [g]⟩
        · exact .inr ⟨q, hp, by simp [g]⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
        · exact ⟨m (.inl q), hq, by simp [g]⟩
        · exact ⟨m (.inr q), hq, by simp [g]⟩
    rw [hi, image_union, hcover, hcover', Finset.set_biUnion_union]
  have hsub : ∀ {T : Set Y} {d : T × ℝ → Y} {G : Finset (Finset (Fin N → ℝ))},
      Subtype.val '' (d '' {p | |p.2| ≤ 1}) = ⋃ C ∈ G, convexHull ℝ (C : Set (Fin N → ℝ)) →
      C ∈ G → ∀ z : Y, (z : Fin N → ℝ) ∈ convexHull ℝ (C : Set (Fin N → ℝ)) → z ∈ range d := by
    intro T d G hG hCG z hz
    obtain ⟨_, ⟨q, -, rfl⟩, hv⟩ := hG.symm.subset (mem_iUnion₂.2 ⟨C, hCG, hz⟩)
    exact ⟨q, Subtype.ext hv⟩
  rcases Finset.mem_union.1 hC with hC | hC
  · refine (hh C hC).imp fun A hA p hp hpC => ?_
    obtain ⟨q | q, rfl⟩ := m.surjective p <;>
      simp only [Function.comp_apply, m.symm_apply_apply, g, Sum.elim_inl, Sum.elim_inr] at hpC ⊢
    · exact hA q hp hpC
    · exact absurd ⟨q, rfl⟩ (disjoint_left.1 hd (hsub hcover hC _ hpC))
  · refine (hh' C hC).imp fun A hA p hp hpC => ?_
    obtain ⟨q | q, rfl⟩ := m.surjective p <;>
      simp only [Function.comp_apply, m.symm_apply_apply, g, Sum.elim_inl, Sum.elim_inr] at hpC ⊢
    · exact absurd (hsub hcover' hC _ hpC) (disjoint_left.1 hd ⟨q, rfl⟩)
    · exact hA q hp hpC

end LowDimensionalTopology.Tower
