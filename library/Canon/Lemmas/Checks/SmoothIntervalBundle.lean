import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.UnitInterval

/-!
# Smooth bundles over intervals

A smooth bundle over an open interval is a product.  Two local trivialisations over overlapping
intervals differ by a smooth family of diffeomorphisms of the fibre; the second one is changed by
this family, with the parameter kept constant from some point on, so that it extends the first.

## Main definitions

* `Checks.SmoothBundle.IsProductOver`: a trivialisation over a set of reals.
* `Checks.SmoothBundle.IsLocallyProduct`: smooth bundles with a given fibre.

## Main results

* `Checks.SmoothBundle.IsProductOver.glue`: overlapping trivialisations.
* `Checks.SmoothBundle.IsLocallyProduct.exists_isProductOver`: bundles over open intervals.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Checks.SmoothBundle

/-- A smooth function that is the identity below `u` and takes values in `[u, v]` above `u`. -/
def clamp (u v s : ℝ) : ℝ :=
  s + (v - s) * Real.smoothTransition ((s - u) / (v - u))

/-- The function `clamp u v` is smooth. -/
theorem contDiff_clamp (u v : ℝ) : ContDiff ℝ ∞ (clamp u v) := by
  unfold clamp
  refine contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- The function `clamp u v` is the identity below `u`. -/
theorem clamp_of_le {u v s : ℝ} (huv : u < v) (hs : s ≤ u) : clamp u v s = s := by
  rw [clamp, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, add_zero]

/-- Above `u` the values of `clamp u v` lie between `u` and `v`. -/
theorem clamp_mem {u v s : ℝ} (huv : u < v) (hs : u ≤ s) : clamp u v s ∈ Icc u v := by
  rcases le_total v s with h | h
  · rw [clamp, Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
      mul_one, add_sub_cancel]
    exact ⟨huv.le, le_rfl⟩
  · have h₀ := Real.smoothTransition.nonneg ((s - u) / (v - u))
    have h₁ := Real.smoothTransition.le_one ((s - u) / (v - u))
    constructor <;> rw [clamp] <;> nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]

variable (I J) in
/-- Over the set `U` the manifold `M` with the function `p` is the product of `Y` and `U` with the
projection to `U`: the smooth maps `φ` and `ψ` are inverse to each other. -/
structure IsProductOver (p : M → ℝ) (U : Set ℝ) (φ : Y × ℝ → M) (ψ : M → Y) : Prop where
  contMDiffOn : ContMDiffOn (J.prod 𝓘(ℝ)) I ∞ φ (univ ×ˢ U)
  contMDiffOn_inv : ContMDiffOn I J ∞ ψ (p ⁻¹' U)
  map_apply : ∀ y, ∀ s ∈ U, p (φ (y, s)) = s
  left_inv : ∀ y, ∀ s ∈ U, ψ (φ (y, s)) = y
  right_inv : ∀ x, p x ∈ U → φ (ψ x, p x) = x

variable {p : M → ℝ} {U U₁ U₂ V : Set ℝ} {φ φ₁ φ₂ : Y × ℝ → M} {ψ ψ₁ ψ₂ : M → Y}

/-- A product over a set of reals is a product over each smaller set. -/
theorem IsProductOver.mono (h : IsProductOver I J p U φ ψ) (hV : V ⊆ U) :
    IsProductOver I J p V φ ψ :=
  ⟨h.1.mono (prod_mono_right hV), h.2.mono (preimage_mono hV), fun y s hs => h.3 y s (hV hs),
    fun y s hs => h.4 y s (hV hs), fun x hx => h.5 x (hV hx)⟩

/-- The trivialisation is smooth at the points over an open set. -/
theorem IsProductOver.contMDiffAt (h : IsProductOver I J p U φ ψ) (hU : IsOpen U) {q : Y × ℝ}
    (hq : q.2 ∈ U) : ContMDiffAt (J.prod 𝓘(ℝ)) I ∞ φ q :=
  h.1.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hq⟩)

/-- The inverse of the trivialisation is smooth at the points over an open set. -/
theorem IsProductOver.contMDiffAt_inv (h : IsProductOver I J p U φ ψ) (hU : IsOpen U)
    (hp : Continuous p) {x : M} (hx : p x ∈ U) : ContMDiffAt I J ∞ ψ x :=
  h.2.contMDiffAt ((hU.preimage hp).mem_nhds hx)

/-- Two trivialisations that overlap are glued; the first one is not changed below `u`. -/
theorem IsProductOver.glue (hp : Continuous p) (hpU : ContMDiffOn I 𝓘(ℝ) ∞ p (p ⁻¹' U₂))
    (h₁ : IsProductOver I J p U₁ φ₁ ψ₁)
    (h₂ : IsProductOver I J p U₂ φ₂ ψ₂) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) {u v : ℝ} (huv : u < v)
    (hsub₁ : Icc u v ⊆ U₁) (hsub₂ : Icc u v ⊆ U₂) :
    ∃ (φ : Y × ℝ → M) (ψ : M → Y), IsProductOver I J p (U₁ ∩ Iic u ∪ U₂ ∩ Ici u) φ ψ ∧
      ∀ y, ∀ s ≤ u, φ (y, s) = φ₁ (y, s) := by
  classical
  have hu : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  let F (q : Y × ℝ) : M := φ₂ (ψ₂ (φ₁ (q.1, clamp u v q.2)), q.2)
  let G (x : M) : Y := ψ₁ (φ₂ (ψ₂ x, clamp u v (p x)))
  have hF (q : Y × ℝ) (hq : q.2 ≤ u) (hq₁ : q.2 ∈ U₁) (hq₂ : q.2 ∈ U₂) : F q = φ₁ q := by
    have := h₂.right_inv (φ₁ q) (by rwa [h₁.map_apply _ _ hq₁])
    rw [h₁.map_apply _ _ hq₁] at this
    simp only [F, clamp_of_le huv hq]
    exact this
  have hG (x : M) (hx : p x ≤ u) (hx₂ : p x ∈ U₂) : G x = ψ₁ x := by
    simp only [G, clamp_of_le huv hx]
    rw [h₂.right_inv x hx₂]
  have hFs (q : Y × ℝ) (hq : u ≤ q.2) (hq₂ : q.2 ∈ U₂) : ContMDiffAt (J.prod 𝓘(ℝ)) I ∞ F q := by
    have hc := clamp_mem huv hq
    have e₁ : ContMDiffAt (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) ∞
        (fun q : Y × ℝ => (q.1, clamp u v q.2)) q :=
      contMDiffAt_fst.prodMk ((contDiff_clamp u v).contMDiff.contMDiffAt.comp q contMDiffAt_snd)
    have e₂ : ContMDiffAt (J.prod 𝓘(ℝ)) I ∞ (fun q : Y × ℝ => φ₁ (q.1, clamp u v q.2)) q :=
      (h₁.contMDiffAt hU₁ (q := (q.1, clamp u v q.2)) (hsub₁ hc)).comp q e₁
    have e₃ : ContMDiffAt (J.prod 𝓘(ℝ)) J ∞ (fun q : Y × ℝ => ψ₂ (φ₁ (q.1, clamp u v q.2))) q :=
      (h₂.contMDiffAt_inv hU₂ hp (by
        rw [h₁.map_apply _ _ (hsub₁ hc)]
        exact hsub₂ hc)).comp q e₂
    exact (h₂.contMDiffAt hU₂ (q := (ψ₂ (φ₁ (q.1, clamp u v q.2)), q.2)) hq₂).comp q
      (e₃.prodMk contMDiffAt_snd)
  have hGs (x : M) (hx : u ≤ p x) (hx₂ : p x ∈ U₂) : ContMDiffAt I J ∞ G x := by
    have hc := clamp_mem huv hx
    have e₀ : ContMDiffAt I 𝓘(ℝ) ∞ p x := hpU.contMDiffAt ((hU₂.preimage hp).mem_nhds hx₂)
    have e₁ : ContMDiffAt I (J.prod 𝓘(ℝ)) ∞ (fun x => (ψ₂ x, clamp u v (p x))) x :=
      (h₂.contMDiffAt_inv hU₂ hp hx₂).prodMk ((contDiff_clamp u v).contMDiff.contMDiffAt.comp x e₀)
    have e₂ : ContMDiffAt I I ∞ (fun x => φ₂ (ψ₂ x, clamp u v (p x))) x :=
      (h₂.contMDiffAt hU₂ (q := (ψ₂ x, clamp u v (p x))) (hsub₂ hc)).comp x e₁
    exact (h₁.contMDiffAt_inv hU₁ hp (by
      rw [h₂.map_apply _ _ (hsub₂ hc)]
      exact hsub₁ hc)).comp x e₂
  refine ⟨fun q => if q.2 ≤ u then φ₁ q else F q, fun x => if p x ≤ u then ψ₁ x else G x,
    ⟨fun q hq => ?_, fun x hx => ?_, fun y s hs => ?_, fun y s hs => ?_, fun x hx => ?_⟩,
    fun y s hs => if_pos hs⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases h : q.2 < u
    · have hq₁ : q.2 ∈ U₁ := hq.2.elim And.left fun h' => absurd h (not_lt.2 h'.2)
      refine (h₁.contMDiffAt hU₁ hq₁).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with q' hq'
      exact if_pos (le_of_lt hq')
    · have hq₂ : q.2 ∈ U₂ := hq.2.elim (fun h' => le_antisymm h'.2 (not_lt.1 h) ▸ hsub₂ hu) And.left
      refine (hFs q (not_lt.1 h) hq₂).congr_of_eventuallyEq ?_
      have ho : IsOpen (U₂ ∩ (U₁ ∪ Ioi u)) := hU₂.inter (hU₁.union isOpen_Ioi)
      have hmem : q.2 ∈ U₂ ∩ (U₁ ∪ Ioi u) :=
        ⟨hq₂, (not_lt.1 h).eq_or_lt.imp (fun h' : u = q.2 => h' ▸ hsub₁ hu) id⟩
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hmem)] with q' hq'
      split_ifs with h'
      · exact (hF q' h' (hq'.2.resolve_right (not_lt.2 h')) hq'.1).symm
      · rfl
  · refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases h : p x < u
    · have hx₁ : p x ∈ U₁ := hx.elim And.left fun h' => absurd h (not_lt.2 h'.2)
      refine (h₁.contMDiffAt_inv hU₁ hp hx₁).congr_of_eventuallyEq ?_
      filter_upwards [hp.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with x' hx'
      exact if_pos (le_of_lt hx')
    · have hx₂ : p x ∈ U₂ := hx.elim (fun h' => le_antisymm h'.2 (not_lt.1 h) ▸ hsub₂ hu) And.left
      refine (hGs x (not_lt.1 h) hx₂).congr_of_eventuallyEq ?_
      filter_upwards [hp.continuousAt.preimage_mem_nhds (hU₂.mem_nhds hx₂)] with x' hx'
      split_ifs with h'
      · exact (hG x' h' hx').symm
      · rfl
  · by_cases h : s ≤ u
    · rw [if_pos h, h₁.map_apply _ _
        (hs.elim And.left fun h' => le_antisymm h h'.2 ▸ hsub₁ hu)]
    · rw [if_neg h]
      exact h₂.map_apply _ _ (hs.elim (fun h' => absurd h'.2 h) And.left)
  · by_cases h : s ≤ u
    · have hs₁ : s ∈ U₁ := hs.elim And.left fun h' => le_antisymm h h'.2 ▸ hsub₁ hu
      simp only [if_pos h, h₁.map_apply _ _ hs₁, h₁.left_inv _ _ hs₁]
    · have hs₂ : s ∈ U₂ := hs.elim (fun h' => absurd h'.2 h) And.left
      have hc := clamp_mem huv (not_le.1 h).le
      have hps : p (F (y, s)) = s := h₂.map_apply _ _ hs₂
      have e := h₂.right_inv (φ₁ (y, clamp u v s)) (by
        rw [h₁.map_apply _ _ (hsub₁ hc)]
        exact hsub₂ hc)
      rw [h₁.map_apply _ _ (hsub₁ hc)] at e
      simp only [if_neg h, hps]
      simp only [G, hps]
      simp only [F, h₂.left_inv _ _ hs₂]
      rw [e, h₁.left_inv _ _ (hsub₁ hc)]
  · by_cases h : p x ≤ u
    · have hx₁ : p x ∈ U₁ := hx.elim And.left fun h' => le_antisymm h h'.2 ▸ hsub₁ hu
      simp only [if_pos h, h₁.right_inv _ hx₁]
    · have hx₂ : p x ∈ U₂ := hx.elim (fun h' => absurd h'.2 h) And.left
      have hc := clamp_mem huv (not_le.1 h).le
      have e := h₁.right_inv (φ₂ (ψ₂ x, clamp u v (p x))) (by
        rw [h₂.map_apply _ _ (hsub₂ hc)]
        exact hsub₁ hc)
      rw [h₂.map_apply _ _ (hsub₂ hc)] at e
      simp only [if_neg h, F, G]
      rw [e, h₂.left_inv _ _ (hsub₂ hc), h₂.right_inv x hx₂]

/-- Two open sets with a common point `u`, one cut off above `u` and the other below `u`, have an
open union. -/
theorem isOpen_glue {u : ℝ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hu₁ : u ∈ U₁) (hu₂ : u ∈ U₂) :
    IsOpen (U₁ ∩ Iic u ∪ U₂ ∩ Ici u) := by
  have h : U₁ ∩ Iic u ∪ U₂ ∩ Ici u = U₁ ∩ Iio u ∪ U₁ ∩ U₂ ∪ U₂ ∩ Ioi u := by
    ext s
    rcases lt_trichotomy s u with h | rfl | h
    · simp [h, h.le, h.not_ge, h.not_gt, or_iff_left_of_imp And.left]
    · simp [hu₁, hu₂]
    · simp [h, h.le, h.not_ge, h.not_gt, or_iff_right_of_imp And.right]
  rw [h]
  exact ((hU₁.inter isOpen_Iio).union (hU₁.inter hU₂)).union (hU₂.inter isOpen_Ioi)

variable (I J) in
/-- The function `p` is locally a projection of a product with `Y` over `V`. -/
def IsLocallyProduct (Y : Type*) [TopologicalSpace Y] [ChartedSpace H' Y] (p : M → ℝ) (V : Set ℝ) :
    Prop :=
  ∀ t ∈ V, ∃ (U : Set ℝ) (φ : Y × ℝ → M) (ψ : M → Y), IsOpen U ∧ t ∈ U ∧ IsProductOver I J p U φ ψ

/-- A trivialisation is extended over a compact interval, without a change below its left end. -/
theorem IsProductOver.extend (hp : Continuous p) (hV : IsOpen V)
    (hpV : ContMDiffOn I 𝓘(ℝ) ∞ p (p ⁻¹' V)) (hloc : IsLocallyProduct I J Y p V)
    (hU : IsOpen U) (h : IsProductOver I J p U φ ψ) {a b : ℝ} (ha : a ∈ U) (hab : a ≤ b)
    (hsub : Icc a b ⊆ V) :
    ∃ (U' : Set ℝ) (φ' : Y × ℝ → M) (ψ' : M → Y), IsOpen U' ∧ IsProductOver I J p U' φ' ψ' ∧
      U ∩ Iic a ∪ Icc a b ⊆ U' ∧ ∀ y, ∀ s ≤ a, φ' (y, s) = φ (y, s) := by
  choose W φW ψW hW hmem hprod using fun t : Icc a b => hloc t (hsub t.2)
  obtain ⟨t, h0, hmono, ⟨n, hn⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun i => Subtype.val ⁻¹' (W i ∩ V))
    (fun i => ((hW i).inter hV).preimage continuous_subtype_val)
    fun x _ => mem_iUnion.2 ⟨x, hmem x, hsub x.2⟩
  suffices key : ∀ n, ∃ (U' : Set ℝ) (φ' : Y × ℝ → M) (ψ' : M → Y), IsOpen U' ∧
      IsProductOver I J p U' φ' ψ' ∧ U ∩ Iic a ∪ Icc a (t n) ⊆ U' ∧
        ∀ y, ∀ s ≤ a, φ' (y, s) = φ (y, s) by
    have := key n
    rwa [hn n le_rfl] at this
  intro n
  induction n with
  | zero =>
    refine ⟨U, φ, ψ, hU, h, ?_, fun _ _ _ => rfl⟩
    rw [h0]
    rintro s (hs | hs)
    · exact hs.1
    · exact le_antisymm hs.2 hs.1 ▸ ha
  | succ n ih =>
    obtain ⟨U', φ', ψ', hU', h', hsub', hag⟩ := ih
    obtain ⟨i, hi⟩ := hcov n
    have hle : (t n : ℝ) ≤ t (n + 1) := hmono n.le_succ
    have hn₁ : (t n : ℝ) ∈ U' := hsub' (.inr ⟨(t n).2.1, le_rfl⟩)
    have hn₂ : (t n : ℝ) ∈ W i ∩ V := hi ⟨le_rfl, hmono n.le_succ⟩
    obtain ⟨v, hv, hvs⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 <| mem_nhdsWithin_of_mem_nhds <|
      (hU'.inter ((hW i).inter hV)).mem_nhds ⟨hn₁, hn₂⟩
    obtain ⟨φ'', ψ'', h'', hag''⟩ := IsProductOver.glue hp (hpV.mono fun x hx => hx.2) h'
      ((hprod i).mono inter_subset_left) hU' ((hW i).inter hV) hv (fun s hs => (hvs hs).1)
      fun s hs => (hvs hs).2
    refine ⟨_, φ'', ψ'', isOpen_glue hU' ((hW i).inter hV) hn₁ hn₂, h'', ?_, fun y s hs =>
      (hag'' y s (hs.trans (t n).2.1)).trans (hag y s hs)⟩
    rintro s (hs | hs)
    · exact .inl ⟨hsub' (.inl hs), hs.2.trans (t n).2.1⟩
    · rcases le_total s (t n) with h | h
      · exact .inl ⟨hsub' (.inr ⟨hs.1, h⟩), h⟩
      · exact .inr ⟨hi (a := ⟨s, hs.1, hs.2.trans (t (n + 1)).2.2⟩) ⟨h, hs.2⟩, h⟩

/-- A trivialisation over the lower part of an interval is extended over the interval. -/
theorem IsProductOver.extend_top (hp : Continuous p) (hV : IsOpen V) (hV' : V.OrdConnected)
    (hpV : ContMDiffOn I 𝓘(ℝ) ∞ p (p ⁻¹' V)) (hloc : IsLocallyProduct I J Y p V) (hU : IsOpen U)
    (h : IsProductOver I J p U φ ψ) {a : ℝ} (ha : a ∈ V) (hsub : V ∩ Iic a ⊆ U) :
    ∃ (φ' : Y × ℝ → M) (ψ' : M → Y), IsProductOver I J p V φ' ψ' := by
  classical
  have : Nonempty V := ⟨⟨a, ha⟩⟩
  obtain ⟨x, hx, hxt⟩ := exists_seq_monotone_tendsto_atTop_atTop V
  let b (n : ℕ) : ℝ := max a (x n)
  have hb (n : ℕ) : b n ∈ V := by
    obtain h | h : b n = a ∨ b n = x n := max_choice _ _ <;> rw [h]
    exacts [ha, (x n).2]
  have hbm : Monotone b := fun m n hmn => max_le_max le_rfl (hx hmn)
  have hbt {s : ℝ} (hs : s ∈ V) : ∃ n, s < b n := by
    obtain ⟨s', hs', h'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hs))
    obtain ⟨n, hn⟩ := (hxt.eventually_ge_atTop ⟨s', h' ⟨hs'.le, le_rfl⟩⟩).exists
    exact ⟨n, hs'.trans_le (le_max_of_le_right hn)⟩
  let P (n : ℕ) (T : Set ℝ × (Y × ℝ → M) × (M → Y)) : Prop :=
    IsOpen T.1 ∧ IsProductOver I J p T.1 T.2.1 T.2.2 ∧ V ∩ Iic (b n) ⊆ T.1
  have hstep (n : ℕ) (T : Set ℝ × (Y × ℝ → M) × (M → Y)) (hT : P n T) :
      ∃ T', P (n + 1) T' ∧ ∀ y, ∀ s ≤ b n, T'.2.1 (y, s) = T.2.1 (y, s) := by
    obtain ⟨U', φ', ψ', hU', h', hs', hag⟩ := hT.2.1.extend hp hV hpV hloc hT.1 (a := b n)
      (b := b (n + 1)) (hT.2.2 ⟨hb n, self_mem_Iic⟩) (hbm n.le_succ) (hV'.out (hb n) (hb (n + 1)))
    refine ⟨(U', φ', ψ'), ⟨hU', h', fun s hs => hs' ?_⟩, hag⟩
    rcases le_total s (b n) with hsn | hsn
    · exact .inl ⟨hT.2.2 ⟨hs.1, hsn⟩, hsn⟩
    · exact .inr ⟨hsn, hs.2⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T, P 0 T := by
    obtain ⟨U', φ', ψ', hU', h', hs', -⟩ := h.extend hp hV hpV hloc hU (hsub ⟨ha, self_mem_Iic⟩)
      (le_max_left a (x 0)) (hV'.out ha (hb 0))
    refine ⟨(U', φ', ψ'), hU', h', fun s hs => hs' ?_⟩
    rcases le_total s a with hsn | hsn
    · exact .inl ⟨hsub ⟨hs.1, hsn⟩, hsn⟩
    · exact .inr ⟨hsn, hs.2⟩
  choose! f hf hfa using hstep
  let T (n : ℕ) : Set ℝ × (Y × ℝ → M) × (M → Y) := n.rec T₀ f
  have hT (n : ℕ) : P n (T n) := by
    induction n with
    | zero => exact hT₀
    | succ n ih => exact hf n _ ih
  have hag {m n : ℕ} (hmn : m ≤ n) (y : Y) (s : ℝ) (hs : s ≤ b m) :
      (T n).2.1 (y, s) = (T m).2.1 (y, s) := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => exact (hfa n _ (hT n) y s (hs.trans (hbm hmn))).trans ih
  have hN (s : ℝ) (hs : s ∈ V) : ∃ n, s ≤ b n := (hbt hs).imp fun _ => le_of_lt
  let N (s : ℝ) : ℕ := if h : ∃ n, s ≤ b n then Nat.find h else 0
  have hφ {n : ℕ} (y : Y) {s : ℝ} (hs : s ≤ b n) : (T (N s)).2.1 (y, s) = (T n).2.1 (y, s) := by
    have h : ∃ n, s ≤ b n := ⟨n, hs⟩
    have hNs : N s = Nat.find h := dif_pos h
    rw [hNs]
    exact (hag (Nat.find_min' h hs) y s (Nat.find_spec h)).symm
  have hψ {n : ℕ} {x : M} (hxV : p x ∈ V) (hs : p x ≤ b n) :
      (T (N (p x))).2.2 x = (T n).2.2 x := by
    have h : ∃ n, p x ≤ b n := ⟨n, hs⟩
    have hNs : N (p x) = Nat.find h := dif_pos h
    have hm : p x ∈ (T (N (p x))).1 := (hT _).2.2 ⟨hxV, hNs ▸ Nat.find_spec h⟩
    have e := (hT _).2.1.right_inv x hm
    rw [hφ _ hs] at e
    rw [← (hT n).2.1.left_inv ((T (N (p x))).2.2 x) (p x) ((hT n).2.2 ⟨hxV, hs⟩), e]
  refine ⟨fun q => (T (N q.2)).2.1 q, fun x => (T (N (p x))).2.2 x, fun q hq => ?_, fun x hx => ?_,
    fun y s hs => ?_, fun y s hs => ?_, fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := hbt hq.2
    refine (((hT n).2.1.contMDiffAt (hT n).1
      ((hT n).2.2 ⟨hq.2, hn.le⟩)).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hn)] with q' hq'
    exact hφ q'.1 (le_of_lt hq')
  · obtain ⟨n, hn⟩ := hbt hx
    refine (((hT n).2.1.contMDiffAt_inv (hT n).1 hp
      ((hT n).2.2 ⟨hx, hn.le⟩)).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hp.continuousAt.preimage_mem_nhds
      ((hV.inter isOpen_Iio).mem_nhds ⟨hx, hn⟩)] with x' hx'
    exact hψ hx'.1 (le_of_lt hx'.2)
  · obtain ⟨n, hn⟩ := hN s hs
    exact (congrArg p (hφ y hn)).trans ((hT n).2.1.map_apply y s ((hT n).2.2 ⟨hs, hn⟩))
  · obtain ⟨n, hn⟩ := hN s hs
    have hs' := (hT n).2.2 ⟨hs, hn⟩
    have e := (hT n).2.1.map_apply y s hs'
    simp only [hφ y hn]
    rw [hψ (n := n) (by rwa [e]) (by rwa [e])]
    exact (hT n).2.1.left_inv y s hs'
  · obtain ⟨n, hn⟩ := hN _ hx
    simp only [hφ _ hn, hψ hx hn]
    exact (hT n).2.1.right_inv x ((hT n).2.2 ⟨hx, hn⟩)

/-- The trivialisation of the opposite function. -/
theorem IsProductOver.neg (h : IsProductOver I J p U φ ψ) :
    IsProductOver I J (-p) (Neg.neg ⁻¹' U) (fun q => φ (q.1, -q.2)) ψ where
  contMDiffOn := h.1.comp (contMDiff_fst.prodMk
    (contDiff_neg.contMDiff.comp contMDiff_snd)).contMDiffOn fun _ hq => ⟨mem_univ _, hq.2⟩
  contMDiffOn_inv := h.2.mono fun x hx => by simpa using hx
  map_apply y s hs := by rw [Pi.neg_apply, h.3 y _ hs, neg_neg]
  left_inv y s hs := h.4 y _ hs
  right_inv x hx := by simpa using h.5 x (by simpa using hx)

/-- **A smooth bundle over an interval is a product.** -/
theorem IsLocallyProduct.exists_isProductOver (hp : Continuous p) (hV : IsOpen V)
    (hV' : V.OrdConnected) (hne : V.Nonempty) (hpV : ContMDiffOn I 𝓘(ℝ) ∞ p (p ⁻¹' V))
    (h : IsLocallyProduct I J Y p V) :
    ∃ (φ : Y × ℝ → M) (ψ : M → Y), IsProductOver I J p V φ ψ := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨U, φ, ψ, hU, htU, h₀⟩ := h t ht
  obtain ⟨a, ha, haU⟩ := mem_nhdsLE_iff_exists_Icc_subset.1
    (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU))
  obtain ⟨φ₁, ψ₁, h₁⟩ := h₀.extend_top (V := V ∩ Ioi a) hp (hV.inter isOpen_Ioi)
    (hV'.inter ordConnected_Ioi) (hpV.mono fun x hx => hx.1) (fun s hs => h s hs.1) hU ⟨ht, ha⟩
    fun s hs => haU ⟨le_of_lt hs.1.2, hs.2⟩
  have hloc : IsLocallyProduct I J Y (-p) (Neg.neg ⁻¹' V) := fun s hs =>
    let ⟨_, _, _, hU', hs', h'⟩ := h _ hs
    ⟨_, _, _, hU'.preimage continuous_neg, hs', h'.neg⟩
  obtain ⟨φ₂, ψ₂, h₂⟩ := h₁.neg.extend_top hp.neg (hV.preimage continuous_neg)
    (hV'.preimage_anti fun _ _ => neg_le_neg)
    (contDiff_neg.contMDiff.comp_contMDiffOn (hpV.mono fun x hx => by simpa using hx)) hloc
    ((hV.inter isOpen_Ioi).preimage continuous_neg) (a := -t) (by simpa using ht)
    fun s hs => ⟨hs.1, ha.trans_le (le_neg_of_le_neg hs.2)⟩
  exact ⟨_, _, neg_neg p ▸ h₂.neg.mono fun s hs => by simpa using hs⟩

end Checks.SmoothBundle
