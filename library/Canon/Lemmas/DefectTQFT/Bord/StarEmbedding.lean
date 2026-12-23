/-
Embeddings of cones on links of vertices.
-/
import Canon.Lemmas.DefectTQFT.Bord.Conical
import Canon.Lemmas.Topology.EndProduct.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# Local homeomorphisms near vertices

The open star of a vertex of a labelled complex, without the vertex, is the product of the link
with an interval.  A local homeomorphism that takes a vertex to a vertex embeds half-open cylinders
on the links in this way.

## Main results

* `DefectTQFT.StratifiedComplex.isEmbedding_rayPoint`,
  `DefectTQFT.StratifiedComplex.map_rayPoint_nhds`: the star as a product.
* `DefectTQFT.StratifiedComplex.exists_isEndEmbedding`: the embedding of the cylinders.
-/

open Set Function EndProduct Topology Filter
open scoped unitInterval

universe u

/-- An embedding into the range of another one factors through it. -/
theorem Topology.IsEmbedding.exists_isOpenEmbedding_lift {A B X : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] {m : B → X} (hm : IsEmbedding m) {f : A → X}
    (hf : IsOpenEmbedding f)
    (h : range f ⊆ range m) : ∃ k : A → B, m ∘ k = f ∧ IsOpenEmbedding k := by
  choose k hk using fun a => h (mem_range_self a)
  have hk' : m ∘ k = f := funext hk
  have hkc : Continuous k := hm.isInducing.continuous_iff.2 (hk' ▸ hf.continuous)
  refine ⟨k, hk', .of_comp hkc hm.continuous (hk' ▸ hf.isEmbedding), ?_⟩
  have : range k = m ⁻¹' range f := by
    ext b
    refine ⟨?_, fun ⟨a, ha⟩ => ⟨a, hm.injective ((hk a).trans ha)⟩⟩
    rintro ⟨a, rfl⟩
    exact ⟨a, (hk a).symm⟩
  exact this ▸ hf.isOpen_range.preimage hm.continuous

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {v v' w : ℕ}

/-- Away from the vertex the closed star is the product of the link with the heights. -/
theorem isEmbedding_rayPoint :
    IsEmbedding fun q : (P.link w).Space × {t : I // t ≠ 0} => rayPoint q.1 q.2.1 := by
  let m : (P.link w).Space × I → P.Space := fun q => rayPoint q.1 q.2
  let s : Set P.Space := {x | x.1 w ≠ 1}
  have hs : ∀ q, m q ∈ s ↔ q.2 ≠ 0 := fun q => by
    show (rayPoint q.1 q.2).1 w ≠ 1 ↔ _
    rw [rayPoint_apply_self, ne_eq, sub_eq_self]
    exact not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let e : (P.link w).Space × {t : I // t ≠ 0} ≃ₜ m ⁻¹' s :=
    { toFun q := ⟨(q.1, q.2.1), (hs _).2 q.2.2⟩
      invFun q := (q.1.1, ⟨q.1.2, (hs _).1 q.2⟩)
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hm : IsClosedMap (s.restrictPreimage m) :=
    IsClosedMap.restrictPreimage continuous_rayPoint.isClosedMap s
  have h : IsClosedEmbedding (s.restrictPreimage m ∘ e) :=
    .of_continuous_injective_isClosedMap
      ((continuous_rayPoint.restrictPreimage).comp e.continuous)
      (fun q q' h => by
        obtain ⟨h1, h2⟩ := rayPoint_eq_iff.1 (congrArg Subtype.val h)
        exact Prod.ext (h2.resolve_left q.2.2) (Subtype.ext h1))
      (hm.comp e.isClosedMap)
  exact IsEmbedding.subtypeVal.comp h.isEmbedding

/-- The points of the open star other than the vertex have the products of the link with intervals
as neighbourhoods. -/
theorem map_rayPoint_nhds {z : (P.link w).Space} {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    Filter.map (fun q : (P.link w).Space × I => rayPoint q.1 q.2) (𝓝 (z, t)) =
      𝓝 (rayPoint z t) := by
  let ι : {t : I // t ≠ 0 ∧ t ≠ 1} → {t : I // t ≠ 0} := fun t => ⟨t, t.2.1⟩
  have hι : IsEmbedding ι := .of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
  have h : IsOpenEmbedding
      fun q : (P.link w).Space × {t : I // t ≠ 0 ∧ t ≠ 1} => rayPoint q.1 q.2.1 := by
    refine ⟨isEmbedding_rayPoint.comp (IsEmbedding.id.prodMap hι), ?_⟩
    have hc : Continuous fun x : P.Space => x.1 w :=
      (continuous_apply w).comp continuous_subtype_val
    have : range (fun q : (P.link w).Space × {t : I // t ≠ 0 ∧ t ≠ 1} => rayPoint q.1 q.2.1) =
        {x | 0 < x.1 w} ∩ {x | x.1 w ≠ 1} := by
      ext x
      constructor
      · rintro ⟨⟨z, t, h0, h1⟩, rfl⟩
        have h0' : (t : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
        have h1' : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => h1 (Subtype.ext h)
        refine ⟨?_, ?_⟩
        · show 0 < (rayPoint z t).1 w
          rw [rayPoint_apply_self]
          linarith
        · show (rayPoint z t).1 w ≠ 1
          rw [rayPoint_apply_self]
          exact fun h => h0' (by linarith)
      · rintro ⟨h0, h1⟩
        obtain ⟨z, t, h0, h1, -, e⟩ := exists_rayPoint_eq x h0 h1
        exact ⟨(z, ⟨t, h0, h1⟩), e⟩
    rw [this]
    exact (isOpen_lt continuous_const hc).inter (isOpen_ne_fun hc continuous_const)
  have hi : IsOpenEmbedding (Prod.map id Subtype.val :
      (P.link w).Space × {t : I // t ≠ 0 ∧ t ≠ 1} → (P.link w).Space × I) := by
    refine IsOpenEmbedding.id.prodMap (IsOpen.isOpenEmbedding_subtypeVal ?_)
    exact isOpen_ne.inter isOpen_ne
  rw [show (z, t) = Prod.map id Subtype.val (z, (⟨t, h0, h1⟩ : {t : I // t ≠ 0 ∧ t ≠ 1})) from rfl,
    ← hi.map_nhds_eq, Filter.map_map]
  exact h.map_nhds_eq _

/-- A change of the radii. -/
theorem exists_radius {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧ f 0 = 0 ∧ f 1 = a ∧ f 2 = b := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨⟨⟨fun t => a * min t 1 + (b - a) * max (t - 1) 0,
    fun r => min r a / a + max (r - a) 0 / (b - a), fun t => ?_, fun r => ?_⟩,
    by fun_prop, by fun_prop⟩, fun s t h => ?_, ?_, ?_, ?_⟩
  · dsimp only
    rcases le_total t 1 with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), mul_zero, add_zero,
        min_eq_left (by nlinarith), max_eq_right (by nlinarith), zero_div, add_zero,
        mul_div_cancel_left₀ _ ha.ne']
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h), mul_one,
        min_eq_right (by nlinarith), add_sub_cancel_left, max_eq_left (by nlinarith),
        mul_div_cancel_left₀ _ hba.ne', div_self ha.ne', add_sub_cancel]
  · dsimp only
    rcases le_total r a with h | h
    · have h1 : r / a ≤ 1 := (div_le_one ha).2 h
      rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), zero_div, add_zero, min_eq_left h1,
        max_eq_right (sub_nonpos.2 h1), mul_zero, add_zero, mul_div_cancel₀ _ ha.ne']
    · have h1 : 0 ≤ (r - a) / (b - a) := div_nonneg (sub_nonneg.2 h) hba.le
      rw [min_eq_right h, max_eq_left (sub_nonneg.2 h), div_self ha.ne', min_eq_right (by linarith),
        add_sub_cancel_left, max_eq_left h1, mul_div_cancel₀ _ hba.ne', mul_one, add_sub_cancel]
  · show a * min s 1 + (b - a) * max (s - 1) 0 < a * min t 1 + (b - a) * max (t - 1) 0
    rcases le_total s 1 with h1 | h1 <;> rcases le_total t 1 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2, max_eq_right (by linarith), max_eq_right (by linarith)]
      nlinarith
    · rw [min_eq_left h1, min_eq_right h2, max_eq_right (by linarith), max_eq_left (by linarith)]
      rcases h1.lt_or_eq with h3 | rfl
      · nlinarith
      · nlinarith
    · linarith
    · rw [min_eq_right h1, min_eq_right h2, max_eq_left (by linarith), max_eq_left (by linarith)]
      nlinarith
  · show a * min 0 1 + (b - a) * max (0 - 1) 0 = 0
    norm_num
  · show a * min 1 1 + (b - a) * max (1 - 1) 0 = a
    norm_num
  · show a * min 2 1 + (b - a) * max (2 - 1) 0 = b
    norm_num

/-- A height in the half-open cylinder as a radius. -/
def radius (t : Ioc (0 : ℝ) 1) : I := ⟨t, t.2.1.le, t.2.2⟩

/-- A local homeomorphism that takes a vertex to a vertex embeds a small half-open cylinder on the
link of the one in that on the link of the other; the heights are radii by `f`. -/
theorem exists_isEndEmbedding {g : P.Space → Q.Space} {x₀ : P.Space} (hx₀ : x₀.1 = Pi.single v 1)
    (hgx₀ : (g x₀).1 = Pi.single v' 1) {a b R : I} {f : ℝ ≃ₜ ℝ} (hf : StrictMono f) (hf0 : f 0 = 0)
    (hf1 : f 1 = a) (hf2 : f 2 = b) (hR0 : 0 < R) (hR1 : R < 1)
    (hgo : IsOpenEmbedding fun x : {x : P.Space // 1 - (b : ℝ) < x.1 v} => g x)
    (hl : ∀ x : P.Space, 1 - (b : ℝ) < x.1 v → Q.labelAt (g x) = P.labelAt x)
    (hg : ∀ x : P.Space, 1 - (b : ℝ) < x.1 v → 1 - (R : ℝ) < (g x).1 v') :
    ∃ k : (P.link v).Space × Ioo (0 : ℝ) 2 → (Q.link v').Space × Ioc (0 : ℝ) 1,
      IsOpenEmbedding k ∧ IsEndEmbedding (k ∘ inclusion) ∧
      (∀ q, (Q.link v').labelAt (k q).1 = (P.link v).labelAt q.1) ∧
      (∀ q (t : I), (t : ℝ) = f q.2 → g (rayPoint q.1 t) = rayPoint (k q).1 (R * radius (k q).2)) ∧
      ∀ x t, (x, t) ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔
        ∃ y : P.Space, 1 - (a : ℝ) < y.1 v ∧ g y = rayPoint x (R * radius t) := by
  have ha' : (0 : ℝ) < a := hf0.symm.trans_lt ((hf one_pos).trans_eq hf1)
  have hab' : (a : ℝ) < b := hf1.symm.trans_lt ((hf one_lt_two).trans_eq hf2)
  have hR0' : (0 : ℝ) < R := hR0
  have hR1' : (R : ℝ) < 1 := hR1
  have hfpos : ∀ t : Ioo (0 : ℝ) 2, 0 < f t := fun t => hf0.symm.trans_lt (hf t.2.1)
  have hfb : ∀ t : Ioo (0 : ℝ) 2, f t < b := fun t => (hf t.2.2).trans_eq hf2
  let ρ : Ioo (0 : ℝ) 2 → {t : I // t ≠ 0} := fun t =>
    ⟨⟨f t, (hfpos t).le, (hfb t).le.trans b.2.2⟩, fun h => (hfpos t).ne' (congrArg Subtype.val h)⟩
  let τ : Ioc (0 : ℝ) 1 → {t : I // t ≠ 0} := fun t =>
    ⟨R * radius t, mul_ne_zero hR0.ne' fun h => t.2.1.ne' (congrArg Subtype.val h)⟩
  have hρ : IsEmbedding ρ := by
    refine .of_comp (by fun_prop) (continuous_subtype_val.comp continuous_subtype_val) ?_
    exact f.isEmbedding.comp IsEmbedding.subtypeVal
  have hτ : IsEmbedding τ := by
    have hc : Continuous τ := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact continuous_const.mul continuous_subtype_val
    refine .of_comp hc (continuous_subtype_val.comp continuous_subtype_val) ?_
    exact (Homeomorph.mulLeft₀ (R : ℝ) hR0'.ne').isEmbedding.comp IsEmbedding.subtypeVal
  let m' : (Q.link v').Space × Ioc (0 : ℝ) 1 → Q.Space := fun q => rayPoint q.1 (τ q.2).1
  have hm' : IsEmbedding m' := isEmbedding_rayPoint.comp (IsEmbedding.id.prodMap hτ)
  have hmv' : ∀ q, (m' q).1 v' = 1 - R * q.2 := fun q => rayPoint_apply_self _ _
  have hmv : ∀ q : (P.link v).Space × Ioo (0 : ℝ) 2, (rayPoint q.1 (ρ q.2).1).1 v = 1 - f q.2 :=
    fun q => rayPoint_apply_self _ _
  let m : (P.link v).Space × Ioo (0 : ℝ) 2 → {x : P.Space // 1 - (b : ℝ) < x.1 v} := fun q =>
    ⟨rayPoint q.1 (ρ q.2).1, by
      rw [hmv]
      linarith [hfb q.2]⟩
  have hx₀b : 1 - (b : ℝ) < x₀.1 v := by
    rw [hx₀, Pi.single_eq_same]
    linarith
  have hrange : ∀ x : {x : P.Space // 1 - (b : ℝ) < x.1 v}, x.1.1 v ≠ 1 → ∃ q, m q = x :=
      fun x h1 => by
    obtain ⟨z, r, hr0, -, hr, e⟩ := exists_rayPoint_eq x.1 (by linarith [b.2.2, x.2]) h1
    have hr0' : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 fun h => hr0 (Subtype.ext h.symm)
    have hfr : f (f.symm r) = r := f.apply_symm_apply _
    refine ⟨(z, ⟨f.symm r, hf.lt_iff_lt.1 ?_, hf.lt_iff_lt.1 ?_⟩), ?_⟩
    · rwa [hf0, hfr]
    · rw [hf2, hfr]
      linarith [x.2]
    · exact Subtype.ext ((congrArg (rayPoint z) (Subtype.ext hfr)).trans e)
  have hrange' : ∀ y : Q.Space, 1 - (R : ℝ) ≤ y.1 v' → y.1 v' ≠ 1 → ∃ q, m' q = y :=
      fun y h h1 => by
    obtain ⟨z, r, hr0, -, hr, e⟩ := exists_rayPoint_eq y (by linarith) h1
    have hr0' : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 fun h => hr0 (Subtype.ext h.symm)
    exact ⟨(z, ⟨r / R, by positivity, by rw [div_le_one hR0']; linarith⟩),
      (congrArg _ (Subtype.ext (mul_div_cancel₀ _ hR0'.ne'))).trans e⟩
  have hne : ∀ x : {x : P.Space // 1 - (b : ℝ) < x.1 v}, (g x).1 v' = 1 → x.1.1 v = 1 :=
      fun x h => by
    have h1 : g x = g x₀ := Subtype.ext ((val_eq_single_of_apply_eq_one h).trans hgx₀.symm)
    have h2 : x = ⟨x₀, hx₀b⟩ := hgo.injective h1
    rw [h2, hx₀, Pi.single_eq_same]
  have hq1 : ∀ q, (m q).1.1 v ≠ 1 := fun q h => by
    have h' : 1 - f q.2 = 1 := (hmv q).symm.trans h
    linarith [hfpos q.2]
  have hmo : IsOpenEmbedding m := by
    refine ⟨.of_comp ?_ continuous_subtype_val
      (isEmbedding_rayPoint.comp (IsEmbedding.id.prodMap hρ)), ?_⟩
    · exact ((isEmbedding_rayPoint.comp (IsEmbedding.id.prodMap hρ)).continuous).subtype_mk _
    · have : range m = {x | x.1.1 v ≠ 1} := by
        ext x
        refine ⟨?_, hrange x⟩
        rintro ⟨q, rfl⟩
        exact hq1 q
      rw [this]
      exact isOpen_ne_fun ((continuous_apply v).comp
        (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
  obtain ⟨k, hk, hko⟩ := hm'.exists_isOpenEmbedding_lift (hgo.comp hmo) (by
    rintro _ ⟨q, rfl⟩
    exact hrange' _ (hg _ (m q).2).le fun h => hq1 q (hne _ h))
  have hk' : ∀ q, m' (k q) = g (m q) := fun q => congrFun hk q
  -- the image of the half-open cylinder is seen in the complex
  have himage : ∀ {p} {y : P.Space}, 1 - (a : ℝ) ≤ y.1 v → g y = m' p →
      ∃ q, (k ∘ inclusion) q = p ∧ y.1 v = 1 - f q.2 := fun {p y} hy h => by
    obtain ⟨q, hq⟩ := hrange ⟨y, by linarith⟩ fun h1 => by
      have h2 : y = x₀ := Subtype.ext ((val_eq_single_of_apply_eq_one h1).trans hx₀.symm)
      have h3 := congrArg (fun y : Q.Space => y.1 v') h
      simp only [h2, hgx₀, Pi.single_eq_same, hmv'] at h3
      have := mul_pos hR0' p.2.2.1
      linarith
    have hqy : rayPoint q.1 (ρ q.2).1 = y := congrArg Subtype.val hq
    have hyq : y.1 v = 1 - f q.2 := by rw [← hqy, hmv]
    have hqp : k q = p := hm'.injective (by rw [hk', hq, ← h])
    exact ⟨(q.1, ⟨q.2, q.2.2.1, hf.le_iff_le.1 (by linarith)⟩), hqp, hyq⟩
  have hinc : ∀ q : (P.link v).Space × Ioc (0 : ℝ) 1,
      (m (inclusion q)).1.1 v = 1 - f q.2 ∧ g (m (inclusion q)) = m' (k (inclusion q)) :=
    fun q => ⟨hmv _, (hk' _).symm⟩
  have hc : Continuous fun x : P.Space => x.1 v := (continuous_apply v).comp continuous_subtype_val
  have hi : IsEmbedding (inclusion : (P.link v).Space × Ioc (0 : ℝ) 1 → _) := by
    let ι : Ioc (0 : ℝ) 1 → Ioo (0 : ℝ) 2 := fun t => ⟨t, t.2.1, t.2.2.trans_lt one_lt_two⟩
    have hι : IsEmbedding ι := .of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
    exact IsEmbedding.id.prodMap hι
  have hlt : ∀ p, p ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔
      ∃ y : P.Space, 1 - (a : ℝ) < y.1 v ∧ g y = m' p := fun p => by
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨m (inclusion q), ?_, (hinc q).2⟩
      rw [(hinc q).1, ← hf1]
      exact sub_lt_sub_left (hf hq) 1
    · rintro ⟨y, hy, h⟩
      obtain ⟨q, hq, e⟩ := himage hy.le h
      exact ⟨q, hf.lt_iff_lt.1 (by linarith), hq⟩
  refine ⟨k, hko, ⟨⟨hko.isEmbedding.comp hi, ?_⟩, ?_, fun q => ?_, ?_⟩, fun q => ?_,
    fun q t ht => ?_, fun x t => hlt (x, t)⟩
  · have h1 : range (k ∘ inclusion) = m' ⁻¹' (g '' {x | 1 - (a : ℝ) ≤ x.1 v}) := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        refine ⟨m (inclusion q), ?_, (hinc q).2⟩
        show 1 - (a : ℝ) ≤ (m (inclusion q)).1.1 v
        rw [(hinc q).1, ← hf1]
        exact sub_le_sub_left (hf.monotone q.2.2.2) 1
      · rintro ⟨y, hy, h⟩
        obtain ⟨q, hq, -⟩ := himage hy h
        exact ⟨q, hq⟩
    have h2 : ContinuousOn g {x | 1 - (b : ℝ) < x.1 v} := continuousOn_iff_continuous_domRestrict.2
      hgo.continuous
    rw [h1]
    exact (((isClosed_le continuous_const hc).isCompact.image_of_continuousOn
      (h2.mono fun x (hx : 1 - (a : ℝ) ≤ x.1 v) => by
        show 1 - (b : ℝ) < x.1 v
        linarith)).isClosed).preimage hm'.continuous
  · have : (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} = k '' {q | (q.2 : ℝ) < 1} := by
      rw [image_comp]
      congr 1
      ext q
      refine ⟨?_, fun hq => ⟨(q.1, ⟨q.2, q.2.2.1, le_of_lt hq⟩), hq, rfl⟩⟩
      rintro ⟨q, hq, rfl⟩
      exact hq
    rw [this]
    exact hko.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  · have h := hg _ (m (inclusion q)).2
    rw [← hk', hmv'] at h
    show ((k (inclusion q)).2 : ℝ) < 1
    exact lt_of_mul_lt_mul_left (by linarith) hR0'.le
  · have h1 : IsOpen (g '' {x | 1 - (a : ℝ) < x.1 v}) := by
      have h2 := hgo.isOpenMap _ ((isOpen_lt continuous_const hc).preimage
        (continuous_subtype_val (p := fun x : P.Space => 1 - (b : ℝ) < x.1 v)) :
          IsOpen (Subtype.val ⁻¹' {x | 1 - (a : ℝ) < x.1 v}))
      convert h2 using 1
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : 1 - (a : ℝ) < x.1 v := hx
        exact ⟨⟨x, by linarith⟩, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    obtain ⟨R', hR'0, -, hR'⟩ := exists_star_subset hgx₀ (h1.mem_nhds ⟨x₀, by
      show 1 - (a : ℝ) < x₀.1 v
      rw [hx₀, Pi.single_eq_same]
      linarith, rfl⟩)
    refine ⟨R' / R, by positivity, fun p hp => ?_⟩
    rw [lt_div_iff₀ hR0'] at hp
    obtain ⟨y, hy, h⟩ := hR' (m' p) (by
      rw [hmv']
      linarith)
    obtain ⟨q, hq, -⟩ := himage (le_of_lt hy) h
    exact ⟨q, hq⟩
  · have h := congrArg Q.labelAt (hk' q)
    rw [hl _ (m q).2] at h
    refine ((labelAt_rayPoint _ (τ _).2 fun h1 => ?_).symm.trans h).trans
      (labelAt_rayPoint _ (ρ _).2 fun h1 => ?_)
    · have : (R : ℝ) * (k q).2 = 1 := congrArg Subtype.val h1
      nlinarith [(k q).2.2.2, (k q).2.2.1]
    · have : f q.2 = 1 := congrArg Subtype.val h1
      linarith [hfb q.2, b.2.2]
  · rw [show rayPoint (k q).1 (R * radius (k q).2) = g (m q) from hk' q]
    exact congrArg (fun r => g (rayPoint q.1 r)) (Subtype.ext ht)

end DefectTQFT.StratifiedComplex
