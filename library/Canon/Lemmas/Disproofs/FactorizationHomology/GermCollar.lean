import Canon.Lemmas.Disproofs.FactorizationHomology.GermUnion
import Canon.Lemmas.Disproofs.FactorizationHomology.InfinityTheory

/-!
# Germs at infinity and the middle level of a collar

A collar in a space `M` is an open embedding `κ : X × ℝ → M` that is closed on `X × [-a, a]` for
every `a`.  If `X` is contractible at infinity, then the collapse of the one-point compactification
of `M` to that of the complement of the middle level `κ (X × 0)` is an equivalence of germs at
infinity up to homotopy.  Its inverse sends a neighbourhood of the middle level to infinity and
contracts the points of the collar that are close to infinity.

## Main definitions and results

* `Disproofs.IsCollar κ`: collars.
* `Disproofs.collarPush κ H`: the homotopy of the one-point compactification of `M` given by
  a contraction `H` of the one-point compactification of `X` near infinity.
* `Disproofs.IsCollar.bijective_pull`: removing the middle level of a collar does not change
  the homotopy classes of germs at infinity.
-/

open Set Topology OnePoint unitInterval

namespace Disproofs

/-- The cutoff function, with values in the unit interval: for `s` in `[-1, 1]` it is the truncation
of `u`, for `s` outside `(-2, 2)` it vanishes. -/
noncomputable def cutoff (u s : ℝ) : I :=
  projIcc 0 1 zero_le_one (min u (2 - |s|))

/-- The cutoff function is continuous. -/
@[fun_prop]
theorem continuous_cutoff {M : Type*} [TopologicalSpace M] {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => cutoff (f x) (g x) := by
  unfold cutoff
  fun_prop

/-- The cutoff function at nonpositive times. -/
theorem cutoff_of_nonpos {u : ℝ} (hu : u ≤ 0) (s : ℝ) : cutoff u s = 0 :=
  projIcc_of_le_left _ ((min_le_left _ _).trans hu)

/-- The cutoff function outside the middle part of the line. -/
theorem cutoff_of_two_le {s : ℝ} (hs : 2 ≤ |s|) (u : ℝ) : cutoff u s = 0 :=
  projIcc_of_le_left _ ((min_le_right _ _).trans (sub_nonpos.2 hs))

/-- The cutoff function at late times in the middle of the line. -/
theorem cutoff_of_one_le {u s : ℝ} (hu : 1 ≤ u) (hs : |s| ≤ 1) : cutoff u s = 1 :=
  projIcc_of_right_le _ (le_min hu (by linarith))

/-- Multiplication by a number of the unit interval does not increase absolute values. -/
theorem abs_one_sub_mul_le (t : I) (s : ℝ) : |(1 - (t : ℝ)) * s| ≤ |s| := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.2 t.2.2)]
  exact mul_le_of_le_one_left (abs_nonneg s) (sub_le_self _ t.2.1)

/-- The map `κ` on `X × ℝ`, extended to `OnePoint X × ℝ` by infinity. -/
def collarMap {M X : Type*} (κ : X × ℝ → M) (p : OnePoint X × ℝ) : OnePoint M :=
  p.1.elim ∞ fun x => κ (x, p.2)

/-- A finite value of the extension is a value of the map at the same time. -/
theorem exists_of_collarMap_eq {M X : Type*} {κ : X × ℝ → M} {p : OnePoint X} {s : ℝ} {m : M}
    (h : collarMap κ (p, s) = m) : ∃ x, κ (x, s) = m := by
  induction p using OnePoint.rec with
  | infty => exact absurd h (infty_ne_coe m)
  | coe x => exact ⟨x, coe_injective h⟩

/-- The homotopy of the one-point compactification of `M` given by a map `κ : X × ℝ → M` and a
homotopy `H` of the one-point compactification of `X`.  In the middle of the collar it first moves
`κ (x, s)` to `κ (x, 0)` and then applies `H` to `x`; outside the middle part of the collar it does
not move the points, and the cutoff function interpolates. -/
noncomputable def collarPush {M X : Type*} (κ : X × ℝ → M) (H : OnePoint X × I → OnePoint X)
    (r : I) : M → OnePoint M :=
  Function.extend κ (fun y => collarMap κ (H (y.1, cutoff (2 * r - 1) y.2),
    (1 - (cutoff (2 * r) y.2 : ℝ)) * y.2)) (↑)

variable {M X N : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace N]

/-- A *collar* in the space `M`: an open embedding of `X × ℝ` such that the image of `X × [-a, a]`
is closed for every `a`. -/
structure IsCollar (κ : X × ℝ → M) : Prop where
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding κ
  /-- The bounded parts of the collar are closed. -/
  isClosed_image : ∀ a, IsClosed (κ '' (univ ×ˢ Icc (-a) a))

namespace IsCollar

variable {κ : X × ℝ → M} (hκ : IsCollar κ)
include hκ

/-- The part of a compact set in the middle of a collar is compact in the collar. -/
theorem isCompact_preimage {K : Set M} (hK : IsCompact K) (a : ℝ) :
    IsCompact (κ ⁻¹' K ∩ univ ×ˢ Icc (-a) a) := by
  have h := hκ.isOpenEmbedding.isInducing.isCompact_preimage_iff
    (K := K ∩ κ '' (univ ×ˢ Icc (-a) a)) (inter_subset_right.trans (image_subset_range _ _))
  rw [preimage_inter, preimage_image_eq _ hκ.isOpenEmbedding.injective] at h
  exact h.2 (hK.inter_right (hκ.isClosed_image a))

/-- A collar with the points at infinity added is continuous. -/
theorem continuous_collarMap [T2Space X] [T2Space M] : Continuous (collarMap κ) := by
  refine continuous_iff_continuousAt.2 fun ⟨p, s⟩ => ?_
  induction p using OnePoint.rec with
  | infty =>
    intro W hW
    obtain ⟨K, ⟨-, hK⟩, hKW⟩ := hasBasis_nhds_infty.mem_iff.1 hW
    have hC := (hκ.isCompact_preimage hK (|s| + 1)).image continuous_fst
    refine Filter.mem_map.2 (Filter.mem_of_superset (prod_mem_nhds
      (hasBasis_nhds_infty.mem_of_mem ⟨hC.isClosed, hC⟩) (Icc_mem_nhds (a := -(|s| + 1))
        (b := |s| + 1) (by linarith [neg_abs_le s]) (by linarith [le_abs_self s]))) ?_)
    rintro ⟨p, s'⟩ ⟨⟨x, hx, rfl⟩ | rfl, hs'⟩
    · exact hKW (Or.inl ⟨κ (x, s'), fun h => hx ⟨(x, s'), ⟨h, mem_univ _, hs'⟩, rfl⟩, rfl⟩)
    · exact hKW (Or.inr rfl)
  | coe x =>
    have he : IsOpenEmbedding (Prod.map ((↑) : X → OnePoint X) (id : ℝ → ℝ)) :=
      isOpenEmbedding_coe.prodMap .id
    refine (he.continuousAt_iff (x := (x, s))).1 ?_
    exact (continuous_coe.comp hκ.isOpenEmbedding.continuous).continuousAt

variable {H : OnePoint X × I → OnePoint X} {U : Set (OnePoint X)}

/-- The homotopy on the collar. -/
theorem collarPush_apply (r : I) (x : X) (s : ℝ) :
    collarPush κ H r (κ (x, s)) = collarMap κ (H (x, cutoff (2 * r - 1) s),
      (1 - (cutoff (2 * r) s : ℝ)) * s) :=
  hκ.isOpenEmbedding.injective.extend_apply _ _ _

/-- The homotopy does not move the points outside the middle part of the collar. -/
theorem collarPush_of_notMem (h0 : ∀ x, H (x, 0) = x) (r : I) {m : M}
    (hm : m ∉ κ '' (univ ×ˢ Icc (-2) 2)) : collarPush κ H r m = m := by
  by_cases h : ∃ y, κ y = m
  · obtain ⟨⟨x, s⟩, rfl⟩ := h
    have hs : 2 ≤ |s| := by
      by_contra! hs
      exact hm ⟨(x, s), ⟨mem_univ _, abs_le.1 hs.le⟩, rfl⟩
    rw [hκ.collarPush_apply, cutoff_of_two_le hs, cutoff_of_two_le hs, h0]
    simp [collarMap]
  · exact Function.extend_apply' _ _ _ h

/-- The homotopy starts at the identity. -/
theorem collarPush_zero (h0 : ∀ x, H (x, 0) = x) (m : M) : collarPush κ H 0 m = m := by
  by_cases h : ∃ y, κ y = m
  · obtain ⟨⟨x, s⟩, rfl⟩ := h
    rw [hκ.collarPush_apply, cutoff_of_nonpos (by simp), cutoff_of_nonpos (by simp), h0]
    simp [collarMap]
  · exact Function.extend_apply' _ _ _ h

/-- The homotopy ends with a map that sends a neighbourhood of the middle level to infinity. -/
theorem collarPush_one (h1 : ∀ x, H (x, 1) = ∞) (x : X) {s : ℝ} (hs : |s| ≤ 1) :
    collarPush κ H 1 (κ (x, s)) = ∞ := by
  rw [hκ.collarPush_apply, cutoff_of_one_le (by norm_num) hs, h1]
  rfl

/-- The homotopy is continuous outside the middle part of the collar, where it is constant. -/
theorem continuousAt_collarPush_of_notMem (h0 : ∀ x, H (x, 0) = x) {m : M}
    (hm : m ∉ κ '' (univ ×ˢ Icc (-2) 2)) (r : I) :
    ContinuousAt (fun y : M × I => collarPush κ H y.2 y.1) (m, r) := by
  have h : ContinuousAt (fun y : M × I => (y.1 : OnePoint M)) (m, r) :=
    (continuous_coe.comp continuous_fst).continuousAt
  exact h.congr (Filter.eventually_of_mem (prod_mem_nhds
    ((hκ.isClosed_image 2).isOpen_compl.mem_nhds hm) Filter.univ_mem) fun y hy =>
      (hκ.collarPush_of_notMem h0 y.2 hy.1).symm)

/-- The homotopy is continuous at the points of the collar that lie over a neighbourhood of
infinity. -/
theorem continuousAt_collarPush_of_mem [T2Space X] [T2Space M] (hH : ContinuousOn H (U ×ˢ univ))
    {x : X} (hx : U ∈ 𝓝 (x : OnePoint X)) (s : ℝ) (r : I) :
    ContinuousAt (fun y : M × I => collarPush κ H y.2 y.1) (κ (x, s), r) := by
  have he : IsOpenEmbedding (Prod.map κ (id : I → I)) := hκ.isOpenEmbedding.prodMap .id
  refine (he.continuousAt_iff (x := ((x, s), r))).1 ?_
  have h1 : Continuous fun y : (X × ℝ) × I => ((y.1.1 : OnePoint X), cutoff (2 * y.2 - 1) y.1.2) :=
    (continuous_coe.comp (by fun_prop)).prodMk (by fun_prop)
  have h2 : Continuous fun y : (X × ℝ) × I => (1 - (cutoff (2 * y.2) y.1.2 : ℝ)) * y.1.2 := by
    fun_prop
  have h3 : ContinuousAt (fun y : (X × ℝ) × I => collarMap κ
      (H ((y.1.1 : OnePoint X), cutoff (2 * y.2 - 1) y.1.2),
        (1 - (cutoff (2 * y.2) y.1.2 : ℝ)) * y.1.2)) ((x, s), r) :=
    hκ.continuous_collarMap.continuousAt.comp
      (((hH.continuousAt (prod_mem_nhds hx Filter.univ_mem)).comp (x := ((x, s), r))
        h1.continuousAt).prodMk h2.continuousAt)
  exact h3.congr (.of_forall fun y => (hκ.collarPush_apply y.2 y.1.1 y.1.2).symm)

/-- The homotopy is continuous off a compact set. -/
theorem continuousAt_collarPush [T2Space X] [T2Space M] (hH : ContinuousOn H (U ×ˢ univ))
    (h0 : ∀ x, H (x, 0) = x) {K : Set X} (hK : ∀ x ∉ K, U ∈ 𝓝 (x : OnePoint X)) {m : M}
    (hm : m ∉ κ '' (K ×ˢ Icc (-2) 2)) (r : I) :
    ContinuousAt (fun y : M × I => collarPush κ H y.2 y.1) (m, r) := by
  by_cases h : m ∈ κ '' (univ ×ˢ Icc (-2) 2)
  · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := h
    exact hκ.continuousAt_collarPush_of_mem hH (hK x fun hx => hm ⟨(x, s), ⟨hx, hs⟩, rfl⟩) s r
  · exact hκ.continuousAt_collarPush_of_notMem h0 h r

/-- The homotopy keeps the points close to infinity close to infinity. -/
theorem exists_isCompact_collarPush [T2Space X] (hU : U ∈ 𝓝 ∞) (hH : ContinuousOn H (U ×ˢ univ))
    (h0 : ∀ x, H (x, 0) = x) (hp : ∀ t, H (∞, t) = ∞) {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ ∀ m, ∀ k ∈ K, ∀ r, collarPush κ H r m = k → m ∈ K' := by
  have hC := (hκ.isCompact_preimage hK 2).image continuous_fst
  obtain ⟨V, hV, -, hVW⟩ := exists_mem_nhds_forall_mem hU hH hp
    (hasBasis_nhds_infty.mem_of_mem ⟨hC.isClosed, hC⟩)
  obtain ⟨K₁, ⟨-, hK₁⟩, hKV⟩ := hasBasis_nhds_infty.mem_iff.1 hV
  refine ⟨K ∪ κ '' (K₁ ×ˢ Icc (-2) 2), hK.union ((hK₁.prod isCompact_Icc).image
    hκ.isOpenEmbedding.continuous), fun m k hk r hm => ?_⟩
  by_contra hm'
  rw [mem_union, not_or] at hm'
  by_cases h : m ∈ κ '' (univ ×ˢ Icc (-2) 2)
  · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := h
    have hx : x ∉ K₁ := fun hx => hm'.2 ⟨(x, s), ⟨hx, hs⟩, rfl⟩
    rw [hκ.collarPush_apply] at hm
    obtain ⟨x', hx', h⟩ | h := hVW x (hKV (Or.inl ⟨x, hx, rfl⟩)) (cutoff (2 * r - 1) s)
    · rw [← h] at hm
      obtain rfl := coe_injective hm
      exact hx' ⟨(x', _), ⟨hk, mem_univ _, abs_le.1 ((abs_one_sub_mul_le _ s).trans
        (abs_le.2 hs))⟩, rfl⟩
    · rw [mem_singleton_iff.1 h] at hm
      exact infty_ne_coe k hm
  · rw [hκ.collarPush_of_notMem h0 r h, coe_eq_coe] at hm
    exact hm'.1 (hm ▸ hk)

/-- A compact set that misses the middle level of a collar stays away from it. -/
theorem exists_le_abs {K : Set M} (hK : IsCompact K) (h : ∀ x, κ (x, 0) ∉ K) :
    ∃ δ > 0, ∀ x s, κ (x, s) ∈ K → δ ≤ |s| := by
  have hC := (hκ.isCompact_preimage hK 1).image continuous_snd
  have h0 : (0 : ℝ) ∉ Prod.snd '' (κ ⁻¹' K ∩ univ ×ˢ Icc (-1) 1) := by
    rintro ⟨⟨x, _⟩, ⟨hx, -⟩, rfl⟩
    exact h x hx
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1 (hC.isClosed.isOpen_compl.mem_nhds h0)
  refine ⟨min δ 1, lt_min hδ one_pos, fun x s hs => ?_⟩
  by_contra! hlt
  rw [lt_min_iff] at hlt
  exact hδK (by simpa using hlt.1) ⟨(x, s), ⟨hs, mem_univ _, abs_le.1 hlt.2.le⟩, rfl⟩

/-- Neighbourhoods of infinity for the complement of the middle level: the points of the complement
that are close to the middle level or to infinity form one. -/
theorem mem_nhds_infty_of_forall [T2Space N] {j : N → M} (hj : IsOpenEmbedding j)
    (hr : range j = (range fun x => κ (x, 0))ᶜ) {K : Set M} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    {s : Set (OnePoint N)} (hs : ∞ ∈ s)
    (h : ∀ n : N, j n ∉ K \ κ '' (univ ×ˢ Ioo (-δ) δ) → (n : OnePoint N) ∈ s) : s ∈ 𝓝 ∞ := by
  have hC : IsCompact (j ⁻¹' (K \ κ '' (univ ×ˢ Ioo (-δ) δ))) := by
    refine (hj.isInducing.isCompact_preimage_iff ?_).2 (hK.diff
      (hκ.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)))
    rintro _ ⟨-, hm⟩
    rw [hr]
    rintro ⟨x, rfl⟩
    exact hm ⟨(x, 0), ⟨mem_univ _, by simpa using hδ⟩, rfl⟩
  refine Filter.mem_of_superset (hasBasis_nhds_infty.mem_of_mem ⟨hC.isClosed, hC⟩) ?_
  rintro _ (⟨n, hn, rfl⟩ | rfl)
  · exact h n hn
  · exact hs

end IsCollar

/-- A neighbourhood of infinity contains the complement of a compact set. -/
theorem exists_isCompact_forall_mem {W : Set (OnePoint M)} (hW : W ∈ 𝓝 ∞) :
    ∃ K : Set M, IsCompact K ∧ ∀ p : OnePoint M, (∀ k ∈ K, p ≠ k) → p ∈ W := by
  obtain ⟨K, ⟨-, hK⟩, hKW⟩ := hasBasis_nhds_infty.mem_iff.1 hW
  refine ⟨K, hK, fun p hp => hKW ?_⟩
  induction p using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe m => exact Or.inl ⟨m, fun hm => hp m hm rfl, rfl⟩

/-- **The middle level of a collar may be removed.**  Let `κ` be a collar in `M` along a space that
is contractible at infinity, and let `j` be an open embedding with image the complement of the
middle level of the collar.  Then the collapse of `j` gives a bijection between the homotopy
classes of germs at infinity. -/
theorem IsCollar.bijective_pull [T2Space M] [T2Space X] [T2Space N] {κ : X × ℝ → M}
    (hκ : IsCollar κ) (hX : ContractibleAtInfinity X) {j : N → M} (hj : IsOpenEmbedding j)
    (hr : range j = (range fun x => κ (x, 0))ᶜ) {c : C(OnePoint M, OnePoint N)} (hc : c ∞ = ∞)
    (hc' : ∀ p, c p = collapse j p) {Y : Type*} [TopologicalSpace Y] {q : Y} :
    Function.Bijective (GermClass.pull (r := q) (PointedGerm.ofContinuousMap c hc)) := by
  classical
  obtain ⟨U, hU, H₀, hH₀, H00, H01, H0p⟩ := hX
  -- extend the contraction to a map with the right ends
  let H : OnePoint X × I → OnePoint X := fun y =>
    if y.1 ∈ U then H₀ y else if y.2 = 0 then y.1 else ∞
  have hH : ContinuousOn H (U ×ˢ univ) := hH₀.congr fun y hy => if_pos hy.1
  have h0 : ∀ x, H (x, 0) = x := fun x => by
    by_cases hx : x ∈ U
    · simp only [H, if_pos hx, H00 x hx]
    · simp only [H, if_neg hx, if_true]
  have h1 : ∀ x, H (x, 1) = ∞ := fun x => by
    by_cases hx : x ∈ U
    · simp only [H, if_pos hx, H01 x hx]
    · simp only [H, if_neg hx, one_ne_zero, if_false]
  have hp : ∀ t, H (∞, t) = ∞ := fun t => (if_pos (mem_of_mem_nhds hU)).trans (H0p t)
  clear_value H
  clear H00 H01 H0p hH₀
  -- off a compact set the homotopy of the collar is continuous
  obtain ⟨K₀, ⟨-, hK₀⟩, hK₀U⟩ := hasBasis_nhds_infty.mem_iff.1 (interior_mem_nhds.2 hU)
  have hK₀' : ∀ x ∉ K₀, U ∈ 𝓝 (x : OnePoint X) := fun x hx =>
    mem_interior_iff_mem_nhds.1 (hK₀U (Or.inl ⟨x, hx, rfl⟩))
  let B : Set M := κ '' (K₀ ×ˢ Icc (-2) 2)
  have hB : IsCompact B := (hK₀.prod isCompact_Icc).image hκ.isOpenEmbedding.continuous
  have hG : ∀ m ∉ B, ∀ r, ContinuousAt (fun y : M × I => collarPush κ H y.2 y.1) (m, r) :=
    fun m hm r => hκ.continuousAt_collarPush hH h0 hK₀' hm r
  have hjx : ∀ x, κ (x, 0) ∉ range j := fun x h => (hr ▸ h) ⟨x, rfl⟩
  have hc0 : ∀ p : OnePoint X, c (collarMap κ (p, 0)) = ∞ := fun p => by
    induction p using OnePoint.rec with
    | infty => exact hc
    | coe x => exact (hc' _).trans (collapse_of_notMem (hjx x))
  have hO : IsOpen (κ '' (univ ×ˢ Ioo (-1) 1)) :=
    hκ.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  -- the homotopy inverse
  let UN : Set (OnePoint N) :=
    {n | n.elim True fun n => j n ∉ B \ κ '' (univ ×ˢ Ioo (-1) 1)}
  have hUN : UN ∈ 𝓝 ∞ := hκ.mem_nhds_infty_of_forall hj hr hB one_pos trivial fun n hn => hn
  let D : OnePoint N → OnePoint M := fun n => n.elim ∞ fun n => collarPush κ H 1 (j n)
  have hD : ContinuousOn (fun y : OnePoint N × I => D y.1) (UN ×ˢ univ) := by
    refine continuousOn_of_infty (q := ∞) (fun _ => rfl) (fun W hW => ?_) fun n hn t => ?_
    · obtain ⟨K, hK, hKW⟩ := exists_isCompact_forall_mem hW
      obtain ⟨K', hK', h⟩ := hκ.exists_isCompact_collarPush hU hH h0 hp hK
      refine ⟨{n | D n ∈ W}, hκ.mem_nhds_infty_of_forall hj hr hK' one_pos
        (show D ∞ ∈ W from mem_of_mem_nhds hW)
        fun n hn => hKW _ fun k hk hnk => hn ⟨h _ k hk _ hnk, ?_⟩, fun n hn _ => hn⟩
      rintro ⟨⟨x, s⟩, ⟨-, hs⟩, hxs⟩
      have := hκ.collarPush_one h1 x (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
      rw [hxs] at this
      exact infty_ne_coe k (this.symm.trans hnk)
    · by_cases hnB : j n ∈ B
      · have hnO : j n ∈ κ '' (univ ×ˢ Ioo (-1) 1) := not_not.1 fun h => hn ⟨hnB, h⟩
        refine (continuousAt_const (y := (∞ : OnePoint M))).congr (Filter.eventually_of_mem
          (prod_mem_nhds ((hO.preimage hj.continuous).mem_nhds hnO) Filter.univ_mem) ?_)
        rintro ⟨n', t'⟩ ⟨⟨⟨x, s⟩, ⟨-, hs⟩, hxs⟩, -⟩
        have := hκ.collarPush_one h1 x (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
        rw [hxs] at this
        exact this.symm
      · exact (hG _ hnB 1).comp (f := fun y : N × I => (j y.1, (1 : I))) (x := (n, t))
          ((hj.continuous.comp continuous_fst).prodMk continuous_const).continuousAt
  let d : PointedGerm (∞ : OnePoint N) (∞ : OnePoint M) :=
    ⟨D, rfl, UN, hUN, hD.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : I))))
      fun x hx => ⟨hx, mem_univ _⟩⟩
  -- the two composites are homotopic to the identity
  have hdc : (PointedGerm.ofContinuousMap (.id (OnePoint M)) rfl).Homotopic
      (d.comp (PointedGerm.ofContinuousMap c hc)) := by
    refine ⟨_, hasBasis_nhds_infty.mem_of_mem ⟨hB.isClosed, hB⟩,
      fun y => y.1.elim ∞ fun m => collarPush κ H y.2 m,
      continuousOn_of_infty (q := ∞) (fun _ => rfl) (fun W hW => ?_) fun m hm r => hG m ?_ r,
      fun p _ => ?_, fun p _ => ?_, fun _ => rfl⟩
    · obtain ⟨K, hK, hKW⟩ := exists_isCompact_forall_mem hW
      obtain ⟨K', hK', h⟩ := hκ.exists_isCompact_collarPush hU hH h0 hp hK
      refine ⟨_, hasBasis_nhds_infty.mem_of_mem ⟨hK'.isClosed, hK'⟩, ?_⟩
      rintro _ (⟨m, hm, rfl⟩ | rfl) r
      · exact hKW _ fun k hk hmk => hm (h _ k hk _ hmk)
      · exact mem_of_mem_nhds hW
    · obtain ⟨m', hm', h⟩ | h := hm
      · exact coe_injective h ▸ hm'
      · exact absurd h (coe_ne_infty m)
    · induction p using OnePoint.rec with
      | infty => rfl
      | coe m => exact hκ.collarPush_zero h0 m
    · induction p using OnePoint.rec with
      | infty => exact (congrArg D hc).symm
      | coe m =>
        by_cases hm : m ∈ range j
        · obtain ⟨n, rfl⟩ := hm
          exact (congrArg D ((hc' _).trans (collapse_coe hj.injective n))).symm
        · obtain ⟨x, rfl⟩ : m ∈ range fun x => κ (x, 0) := not_not.1 fun h => hm (hr ▸ h)
          exact (hκ.collarPush_one h1 x (by simp)).trans
            (congrArg D ((hc' _).trans (collapse_of_notMem hm))).symm
  have hcd : (PointedGerm.ofContinuousMap (.id (OnePoint N)) rfl).Homotopic
      ((PointedGerm.ofContinuousMap c hc).comp d) := by
    refine ⟨UN, hUN, fun y => y.1.elim ∞ fun n => c (collarPush κ H y.2 (j n)),
      continuousOn_of_infty (q := ∞) (fun _ => rfl) (fun W hW => ?_) fun n hn r => ?_,
      fun p _ => ?_, fun p _ => ?_, fun _ => rfl⟩
    · obtain ⟨K, hK, hKW⟩ := exists_isCompact_forall_mem hW
      obtain ⟨K', hK', h⟩ := hκ.exists_isCompact_collarPush hU hH h0 hp (hK.image hj.continuous)
      obtain ⟨δ, hδ, hδK⟩ := hκ.exists_le_abs (hK.image hj.continuous)
        fun x hx => hjx x (image_subset_range _ _ hx)
      refine ⟨{n | ∀ r, (n.elim ∞ fun n => c (collarPush κ H r (j n))) ∈ W},
        hκ.mem_nhds_infty_of_forall hj hr hK' hδ (fun _ => mem_of_mem_nhds hW)
        fun n hn r => hKW _ fun k hk hnk => ?_, fun n hn r => hn r⟩
      have hnk' := (collapse_eq_coe_iff hj.injective).1 ((hc' _).symm.trans hnk)
      refine hn ⟨h _ _ (mem_image_of_mem j hk) _ hnk', ?_⟩
      rintro ⟨⟨x, s⟩, ⟨-, hs⟩, hxs⟩
      rw [← hxs, hκ.collarPush_apply] at hnk'
      obtain ⟨x', hx'⟩ := exists_of_collarMap_eq hnk'
      exact (((hδK _ _ (hx' ▸ mem_image_of_mem j hk)).trans (abs_one_sub_mul_le _ s)).trans_lt
        (abs_lt.2 hs)).false
    · by_cases hnB : j n ∈ B
      · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, hxs⟩ : j n ∈ κ '' (univ ×ˢ Ioo (-1) 1) :=
          not_not.1 fun h => hn ⟨hnB, h⟩
        have key : ContinuousAt (fun y : M × I => c (collarPush κ H y.2 y.1)) (κ (x, s), r) := by
          have he : IsOpenEmbedding (Prod.map κ (id : I → I)) := hκ.isOpenEmbedding.prodMap .id
          refine (he.continuousAt_iff (x := ((x, s), r))).1 ?_
          have h2 : Continuous fun y : (X × ℝ) × I =>
              c (κ (y.1.1, (1 - (cutoff (2 * y.2) y.1.2 : ℝ)) * y.1.2) : OnePoint M) :=
            c.continuous.comp (continuous_coe.comp (hκ.isOpenEmbedding.continuous.comp
              (by fun_prop)))
          refine h2.continuousAt.congr (Filter.eventually_of_mem (prod_mem_nhds
            ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, hs⟩) Filter.univ_mem) ?_)
          rintro ⟨⟨x', s'⟩, r'⟩ ⟨⟨-, hs'⟩, -⟩
          refine Eq.trans ?_ (congrArg c (hκ.collarPush_apply r' x' s')).symm
          change c (collarMap κ (x', _)) = _
          obtain h | h := le_total (2 * (r' : ℝ)) 1
          · rw [cutoff_of_nonpos (sub_nonpos.2 h), h0]
          · rw [cutoff_of_one_le h (abs_le.2 ⟨hs'.1.le, hs'.2.le⟩), Icc.coe_one, sub_self, zero_mul,
              hc0, hc0]
        exact ContinuousAt.comp (f := fun y : N × I => (j y.1, y.2)) (x := (n, r)) (hxs ▸ key)
          ((hj.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
      · exact c.continuous.continuousAt.comp ((hG _ hnB r).comp
          (f := fun y : N × I => (j y.1, y.2)) (x := (n, r))
          ((hj.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt)
    · induction p using OnePoint.rec with
      | infty => rfl
      | coe n =>
        exact (congrArg c (hκ.collarPush_zero h0 _)).trans
          ((hc' _).trans (collapse_coe hj.injective n))
    · induction p using OnePoint.rec with
      | infty => exact hc.symm
      | coe n => rfl
  refine Function.bijective_iff_has_inverse.2 ⟨GermClass.pull d, fun x => ?_, fun x => ?_⟩
  · obtain ⟨f, rfl⟩ := x.exists_mk
    exact GermClass.mk_eq_mk.2 (PointedGerm.Homotopic.comp_left f hcd.symm)
  · obtain ⟨f, rfl⟩ := x.exists_mk
    exact GermClass.mk_eq_mk.2 (PointedGerm.Homotopic.comp_left f hdc.symm)


end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
