/-
The complement of a closed braid as a product of the page and a circle, closed up along the axis.
-/
import Canon.Lemmas.Braid.StraightenHomeo
import Canon.Lemmas.Braid.CylinderMap
import Canon.Lemmas.Braid.PageGroup
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.FundamentalGroup.ClosedProduct
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# The complement of a closed braid as a closed-up product

The complement of the closed braid of a non-empty word `w` on `n` strands is the union of a tube
around the axis of the braid and of the product of the page, the half-plane without the `n`
points of the strands, and a circle, twisted by the map of the page that follows the strands once
around the axis. This file exhibits this decomposition with the twists of
`Canon.Lemmas.Braid.Straighten`: two charts `Braid.Straighten.wordChart w` and
`Braid.Straighten.seamChart w` on the product of the page and an interval of depths, the first
for the depths between `0` and the length of `w`, the second for the depths around `0`, where
the bottom of the braid is glued to its top. The van Kampen theorem for a closed-up product,
`FundamentalGroup.exists_surjective_ker_eq_of_closedProduct`, then presents the fundamental group
of the complement as the fundamental group of the page modulo the relations that identify every
loop with its image under the map of the whole word.

## Main results

* `Braid.IsClosedBraid.carrier_eq_image_cylMap`: the closed braid of `w` is the image of the
  strands under the winding map.
* `Braid.Straighten.isOpenEmbedding_wordChart`, `Braid.Straighten.isOpenEmbedding_seamChart`: the
  two charts are open embeddings.
* `Braid.Straighten.image_wordChart_inter_image_seamChart`: the two charts overlap just after
  and just before the seam, where they agree
  (`Braid.Straighten.wordChart_eq_seamChart`) and differ by the map of the whole word
  (`Braid.Straighten.wordChart_eq_seamChart_sub`).
* `Braid.IsClosedBraid.compl_carrier_eq`: the complement of the closed braid of `w` is the union
  of the tube around the axis and the images of the two charts.
* `Braid.IsClosedBraid.exists_hom_page`: the complement of the closed braid of `w` is
  path-connected, and its fundamental group is the quotient of the fundamental group of the page
  by the normal closure of the classes `[l]⁻¹ * [wordMap w (length w) ∘ l]` of the loops `l` of
  the page.
* `Braid.IsClosedBraid.exists_slice_hom_page`: the quotient map is induced by the slice of the
  page at the depth `1 / 4`.
-/

open Set
open scoped Manifold

namespace Braid

namespace Straighten

variable {n : ℕ}

/-! ### The closed braid as an image of the winding map -/

/-- The closed braid of a non-empty word is the image of its strands under the winding map, the
depth `s` of the braid being wound to the angle `2 * π * s / length w`. -/
theorem _root_.Braid.IsClosedBraid.carrier_eq_image_cylMap {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    L.carrier = {x | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ w.length ∧
      x = cylMap n w.length (strand w k s, s)} := by
  have hlen : (0 : ℝ) < w.length := by
    exact_mod_cast List.length_pos_iff.2 hw
  rw [hL.carrier_eq_image_geometricBraid]
  ext x
  simp only [mem_image, mem_geometricBraid]
  constructor
  · rintro ⟨p, ⟨k, s, hs0, hs1, rfl⟩, rfl⟩
    refine ⟨k, w.length * s, by positivity, by nlinarith, ?_⟩
    have h : 2 * Real.pi * (w.length * s) / w.length = 2 * Real.pi * s := by
      field_simp
    simp [cylMap, ClosedBraid.cyl, ClosedBraid.pagePos, h]
  · rintro ⟨k, s, hs0, hs1, rfl⟩
    refine ⟨_, ⟨k, s / w.length, by positivity, (div_le_one hlen).2 hs1, rfl⟩, ?_⟩
    have h : (w.length : ℝ) * (s / w.length) = s := by field_simp
    have h' : 2 * Real.pi * s / w.length = 2 * Real.pi * (s / w.length) := by ring
    simp [cylMap, ClosedBraid.cyl, ClosedBraid.pagePos, h, h']

/-- The points of the strands have real part less than `n`. -/
theorem _root_.Braid.strand_re_lt (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    (strand w k t).re < n := by
  have := (strand_re_mem w k t).2
  linarith

/-- A point of the winding map at a depth between `0` and the length of the word lies on the
closed braid exactly when its point of the plane is the point of a strand at this depth. -/
theorem _root_.Braid.IsClosedBraid.cylMap_mem_carrier_iff {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) {p : ℂ} {s : ℝ} (hp : p.re < n) (hs0 : 0 ≤ s)
    (hs1 : s ≤ w.length) :
    cylMap n w.length (p, s) ∈ L.carrier ↔ ∃ k : Fin n, p = strand w k s := by
  have hlen : (0 : ℝ) < w.length := by
    exact_mod_cast List.length_pos_iff.2 hw
  rw [hL.carrier_eq_image_cylMap hw]
  constructor
  · rintro ⟨k, s', hs'0, hs'1, h⟩
    obtain ⟨h1, j, hj⟩ := (cylMap_eq_iff hlen hp (strand_re_lt w k s')).1 h
    obtain hj0 | rfl | hj0 := lt_trichotomy j 0
    · have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj0
      have h2 : (j : ℝ) * w.length ≤ -w.length := by nlinarith
      have hs' : s' = 0 := by linarith
      have hs : s = w.length := by linarith
      refine ⟨(strandPerm w).symm k, ?_⟩
      rw [h1, hs', hs, strand_zero, strand_length, Equiv.apply_symm_apply]
    · refine ⟨k, ?_⟩
      rw [h1, hj]
      simp
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Int.add_one_le_of_lt hj0
      have h2 : (w.length : ℝ) ≤ (j : ℝ) * w.length := by nlinarith
      have hs' : s' = w.length := by linarith
      have hs : s = 0 := by linarith
      refine ⟨strandPerm w k, ?_⟩
      rw [h1, hs', hs, strand_zero, strand_length]
  · rintro ⟨k, rfl⟩
    exact ⟨k, s, hs0, hs1, rfl⟩

/-! ### The page and the maps of the plane near the seam -/

/-- The page is open in the plane. -/
theorem isOpen_page (n : ℕ) : IsOpen (page n) := by
  have h : page n = {p : ℂ | p.re < n} ∩ ⋂ k : Fin n, {(k.val : ℂ)}ᶜ := by
    ext p
    simp [page]
  rw [h]
  exact (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_iInter_of_finite fun k => isOpen_compl_singleton)

/-- The maps that follow a geometric braid are injective. -/
theorem wordMap_injective (w : List (Fin (n - 1) × Bool)) (s : ℝ) :
    Function.Injective (wordMap w s) :=
  Function.LeftInverse.injective (wordInv_wordMap w s)

/-- The inverses of the maps that follow a geometric braid fix the points of real part at least
`n - 1 / 2`. -/
theorem wordInv_of_le_re (w : List (Fin (n - 1) × Bool)) (s : ℝ) {p : ℂ}
    (hp : (n : ℝ) - 1 / 2 ≤ p.re) : wordInv w s p = p := by
  conv_lhs => rw [← wordMap_of_le_re w s hp]
  exact wordInv_wordMap w s p

/-- The inverses of the maps that follow a geometric braid preserve the half-planes to the left
of the vertical lines of abscissa at least `n - 1 / 2`. -/
theorem wordInv_re_lt_iff (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) (x : ℝ)
    (hx : (n : ℝ) - 1 / 2 ≤ x) : (wordInv w s p).re < x ↔ p.re < x := by
  rw [← wordMap_re_lt_iff w s (wordInv w s p) x hx, wordMap_wordInv]

/-- The map of the plane at the depth `s` near the seam of the closed braid of `w`, where the
depth `length w` is glued to the depth `0`: the map `wordMap w s` after the seam, and the map
`wordMap w (s + length w)` preceded by the inverse of the map of the whole word before the
seam. -/
noncomputable def seam (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) : ℂ :=
  wordMap w s (wordMap w (s + w.length) (wordInv w w.length p))

/-- The inverse of `seam w s`. -/
noncomputable def seamInv (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) : ℂ :=
  wordMap w w.length (wordInv w (s + w.length) (wordInv w s p))

/-- After the seam the map near the seam is the map that follows the braid. -/
theorem seam_of_nonneg (w : List (Fin (n - 1) × Bool)) {s : ℝ} (hs : 0 ≤ s) (p : ℂ) :
    seam w s p = wordMap w s p := by
  rw [seam, wordMap_of_length_le w (by linarith : (w.length : ℝ) ≤ s + w.length), wordMap_wordInv]

/-- Before the seam the map near the seam is the inverse of the map of the whole word, followed
by the map that follows the braid, one turn of the closed braid later. -/
theorem seam_of_nonpos (w : List (Fin (n - 1) × Bool)) {s : ℝ} (hs : s ≤ 0) (p : ℂ) :
    seam w s p = wordMap w (s + w.length) (wordInv w w.length p) := by
  rw [seam, wordMap_of_nonpos w hs]

/-- `seamInv w s` is a left inverse of `seam w s`. -/
theorem seamInv_seam (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) :
    seamInv w s (seam w s p) = p := by
  rw [seamInv, seam, wordInv_wordMap, wordInv_wordMap, wordMap_wordInv]

/-- `seamInv w s` is a right inverse of `seam w s`. -/
theorem seam_seamInv (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) :
    seam w s (seamInv w s p) = p := by
  rw [seamInv, seam, wordInv_wordMap, wordMap_wordInv, wordMap_wordInv]

/-- The maps near the seam are injective. -/
theorem seam_injective (w : List (Fin (n - 1) × Bool)) (s : ℝ) :
    Function.Injective (seam w s) :=
  Function.LeftInverse.injective (seamInv_seam w s)

/-- The map near the seam is continuous in the depth and the point together. -/
theorem continuous_seam_prod (w : List (Fin (n - 1) × Bool)) :
    Continuous fun x : ℝ × ℂ => seam w x.1 x.2 := by
  have h1 : Continuous fun x : ℝ × ℂ => wordInv w w.length x.2 :=
    (continuous_wordInv_prod w).comp (continuous_const.prodMk continuous_snd)
  have h2 : Continuous fun x : ℝ × ℂ => wordMap w (x.1 + w.length) (wordInv w w.length x.2) :=
    (continuous_wordMap_prod w).comp ((continuous_fst.add continuous_const).prodMk h1)
  exact (continuous_wordMap_prod w).comp (continuous_fst.prodMk h2)

/-- The inverse of the map near the seam is continuous in the depth and the point together. -/
theorem continuous_seamInv_prod (w : List (Fin (n - 1) × Bool)) :
    Continuous fun x : ℝ × ℂ => seamInv w x.1 x.2 := by
  have h1 : Continuous fun x : ℝ × ℂ => wordInv w x.1 x.2 := continuous_wordInv_prod w
  have h2 : Continuous fun x : ℝ × ℂ => wordInv w (x.1 + w.length) (wordInv w x.1 x.2) :=
    (continuous_wordInv_prod w).comp ((continuous_fst.add continuous_const).prodMk h1)
  exact (continuous_wordMap_prod w).comp (continuous_const.prodMk h2)

/-- The maps near the seam fix the points of real part at least `n - 1 / 2`. -/
theorem seam_of_le_re (w : List (Fin (n - 1) × Bool)) (s : ℝ) {p : ℂ}
    (hp : (n : ℝ) - 1 / 2 ≤ p.re) : seam w s p = p := by
  rw [seam, wordInv_of_le_re w _ hp, wordMap_of_le_re w _ hp, wordMap_of_le_re w _ hp]

/-- The maps near the seam preserve the half-planes to the left of the vertical lines of abscissa
at least `n - 1 / 2`. -/
theorem seam_re_lt_iff (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) (x : ℝ)
    (hx : (n : ℝ) - 1 / 2 ≤ x) : (seam w s p).re < x ↔ p.re < x := by
  rw [seam, wordMap_re_lt_iff w _ _ x hx, wordMap_re_lt_iff w _ _ x hx,
    wordInv_re_lt_iff w _ _ x hx]

/-- The homeomorphism of the page induced by the map of the whole word. -/
noncomputable def pageHomeomorph (w : List (Fin (n - 1) × Bool)) : ↥(page n) ≃ₜ ↥(page n) where
  toFun q := ⟨wordMap w w.length q, (wordMap_mem_page_iff w q).2 q.2⟩
  invFun q := ⟨wordInv w w.length q, (wordMap_mem_page_iff w _).1 (by
    rw [wordMap_wordInv]
    exact q.2)⟩
  left_inv q := Subtype.ext (wordInv_wordMap w _ _)
  right_inv q := Subtype.ext (wordMap_wordInv w _ _)
  continuous_toFun := ((continuous_wordMap w _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (((continuous_wordInv_prod w).comp
    (continuous_const.prodMk continuous_id)).comp continuous_subtype_val).subtype_mk _

/-- The homeomorphism of the page induced by the map of the whole word fixes the base point. -/
theorem pageHomeomorph_base (w : List (Fin (n - 1) × Bool)) :
    pageHomeomorph w ⟨base n, base_mem_page n⟩ = ⟨base n, base_mem_page n⟩ :=
  Subtype.ext (wordMap_base w _)

/-! ### The charts of the complement -/

/-- A family of homeomorphisms of the plane that preserve the half-plane of the points of real
part less than `n`, followed by the winding map, is an open embedding of the product of the page
and an open interval of length at most `m`. -/
theorem isOpenEmbedding_cylMap_comp {m : ℝ} (hm : 0 < m) {Φ Φ' : ℝ → ℂ → ℂ}
    (hΦ : Continuous fun x : ℝ × ℂ => Φ x.1 x.2) (hΦ' : Continuous fun x : ℝ × ℂ => Φ' x.1 x.2)
    (h₁ : ∀ s p, Φ' s (Φ s p) = p) (h₂ : ∀ s p, Φ s (Φ' s p) = p)
    (hre : ∀ s p, (Φ s p).re < n ↔ p.re < n) {a b : ℝ} (hab : b ≤ a + m) :
    Topology.IsOpenEmbedding fun x : ↥(page n) × Ioo a b =>
      cylMap n m (Φ x.2 x.1, x.2) := by
  let H : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun x => (Φ x.2 x.1, x.2)
      invFun := fun x => (Φ' x.2 x.1, x.2)
      left_inv := fun x => Prod.ext (h₁ _ _) rfl
      right_inv := fun x => Prod.ext (h₂ _ _) rfl
      continuous_toFun := (hΦ.comp continuous_swap).prodMk continuous_snd
      continuous_invFun := (hΦ'.comp continuous_swap).prodMk continuous_snd }
  let Ψ : ↥(page n) × Ioo a b → {p : ℂ // p.re < n} × Ioo a (a + m) := fun x =>
    (⟨Φ x.2 x.1, (hre _ _).2 x.1.2.1⟩, ⟨x.2, x.2.2.1, x.2.2.2.trans_le hab⟩)
  have hΨ : Topology.IsOpenEmbedding Ψ := by
    have hι : Topology.IsOpenEmbedding
        (Prod.map Subtype.val Subtype.val : {p : ℂ // p.re < n} × Ioo a (a + m) → ℂ × ℝ) :=
      (isOpen_lt Complex.continuous_re continuous_const).isOpenEmbedding_subtypeVal.prodMap
        isOpen_Ioo.isOpenEmbedding_subtypeVal
    refine Topology.IsOpenEmbedding.of_comp Ψ hι ?_
    exact H.isOpenEmbedding.comp ((isOpen_page n).isOpenEmbedding_subtypeVal.prodMap
      isOpen_Ioo.isOpenEmbedding_subtypeVal)
  exact (isOpenEmbedding_cylMap hm a).comp hΨ

/-- The open tube of radius `1 / 2` around the axis of the closed braids. -/
def axisTube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 < 1 / 4}

/-- The collar of the page: its points of real part greater than `n - 1 / 2`, which no twist
moves. -/
def pageCollar (n : ℕ) : Set ↥(page n) :=
  {q | (n : ℝ) - 1 / 2 < (q : ℂ).re}

/-- The part near the axis of the image of a family of maps of the page that fix the points of
real part at least `n - 1 / 2` is the image of the collar. -/
theorem axisTube_inter_image_cylMap_comp {m : ℝ} {Φ : ℝ → ℂ → ℂ}
    (hinj : ∀ s, Function.Injective (Φ s))
    (hfix : ∀ s p, (n : ℝ) - 1 / 2 ≤ p.re → Φ s p = p)
    (hre : ∀ s p, (Φ s p).re < n ↔ p.re < n) (I : Set ℝ) :
    axisTube ∩ (fun x : ↥(page n) × ℝ => cylMap n m (Φ x.2 x.1, x.2)) '' (univ ×ˢ I) =
      (fun x : ↥(page n) × ℝ => cylMap n m (Φ x.2 x.1, x.2)) '' (pageCollar n ×ˢ I) := by
  ext x
  constructor
  · rintro ⟨hx, ⟨q, s⟩, ⟨-, hs⟩, rfl⟩
    refine ⟨(q, s), ⟨?_, hs⟩, rfl⟩
    have hx' : ((n : ℝ) - (Φ s q).re) ^ 2 < 1 / 4 := by
      rw [← cylMap_sq_add_sq m _ s]
      exact hx
    have h1 : (Φ s q).re < n := (hre s q).2 q.2.1
    have h2 : (n : ℝ) - 1 / 2 < (Φ s q).re := by nlinarith
    have h4 : Φ s q = q := hinj s (hfix s _ h2.le)
    change (n : ℝ) - 1 / 2 < (q : ℂ).re
    rw [h4] at h2
    exact h2
  · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
    refine ⟨?_, (q, s), ⟨mem_univ _, hs⟩, rfl⟩
    have hq' : (n : ℝ) - 1 / 2 < (q : ℂ).re := hq
    have hq'' : (q : ℂ).re < n := q.2.1
    change cylMap n m (Φ s q, s) 0 ^ 2 + cylMap n m (Φ s q, s) 1 ^ 2 < 1 / 4
    rw [cylMap_sq_add_sq, hfix s q hq'.le]
    nlinarith

/-- The tube around the axis is open. -/
theorem isOpen_axisTube : IsOpen axisTube :=
  isOpen_lt (by fun_prop) continuous_const

/-- The tube around the axis is convex. -/
theorem convex_axisTube : Convex ℝ axisTube := by
  intro x hx y hy a b ha hb hab
  have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 / 4 := hx
  have hy' : y 0 ^ 2 + y 1 ^ 2 < 1 / 4 := hy
  change (a • x + b • y) 0 ^ 2 + (a • x + b • y) 1 ^ 2 < 1 / 4
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have h0 : (a * x 0 + (1 - a) * y 0) ^ 2 ≤ a * x 0 ^ 2 + (1 - a) * y 0 ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
  have h1 : (a * x 1 + (1 - a) * y 1) ^ 2 ≤ a * x 1 ^ 2 + (1 - a) * y 1 ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simpa using hy'
  · nlinarith

/-- The tube around the axis is simply connected. -/
theorem isSimplyConnected_axisTube : IsSimplyConnected axisTube := by
  have hne : axisTube.Nonempty := ⟨0, by simp [axisTube]⟩
  have := convex_axisTube.contractibleSpace hne
  change SimplyConnectedSpace ↥axisTube
  infer_instance

/-- The collar of the page is the open strip between the vertical lines of abscissas `n - 1 / 2`
and `n`. -/
theorem image_val_pageCollar (n : ℕ) :
    (Subtype.val '' pageCollar n : Set ℂ) =
      {p : ℂ | (n : ℝ) - 1 / 2 < p.re} ∩ {p : ℂ | p.re < n} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, q.2.1⟩
  · rintro ⟨hp, hp'⟩
    have hp₁ : (n : ℝ) - 1 / 2 < p.re := hp
    refine ⟨⟨p, hp', fun k hk => ?_⟩, hp, rfl⟩
    have hk' : (k.val : ℝ) ≤ (n : ℝ) - 1 := by
      have : k.val + 1 ≤ n := k.2
      have : ((k.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this
      linarith
    rw [hk] at hp₁
    simp at hp₁
    linarith

/-- The base point of the page lies in its collar. -/
theorem base_mem_pageCollar (n : ℕ) :
    (⟨base n, base_mem_page n⟩ : ↥(page n)) ∈ pageCollar n := by
  change (n : ℝ) - 1 / 2 < (base n).re
  rw [base]
  linarith

/-- The collar of the page is simply connected. -/
theorem isSimplyConnected_pageCollar (n : ℕ) : IsSimplyConnected (pageCollar n) := by
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, image_val_pageCollar]
  have hne : ({p : ℂ | (n : ℝ) - 1 / 2 < p.re} ∩ {p : ℂ | p.re < n}).Nonempty :=
    ⟨base n, (base_mem_pageCollar n :), (base_mem_page n).1⟩
  have := ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).contractibleSpace hne
  change SimplyConnectedSpace ↥({p : ℂ | (n : ℝ) - 1 / 2 < p.re} ∩ {p : ℂ | p.re < n})
  infer_instance

/-- The chart of the complement of the closed braid of `w` away from the seam: the point `q` of
the page at the depth `s` is carried along the strands by `wordMap w s` and wound around the
axis. -/
noncomputable def wordChart (w : List (Fin (n - 1) × Bool)) (x : ↥(page n) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cylMap n w.length (wordMap w x.2 x.1, x.2)

/-- The chart of the complement of the closed braid of `w` around the seam. -/
noncomputable def seamChart (w : List (Fin (n - 1) × Bool)) (x : ↥(page n) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cylMap n w.length (seam w x.2 x.1, x.2)

/-- The chart away from the seam is an open embedding of the product of the page and the open
interval of the depths between `0` and the length of the word. -/
theorem isOpenEmbedding_wordChart {w : List (Fin (n - 1) × Bool)} (hw : w ≠ []) :
    Topology.IsOpenEmbedding fun x : ↥(page n) × Ioo (0 : ℝ) w.length =>
      wordChart w (x.1, x.2) :=
  isOpenEmbedding_cylMap_comp (by exact_mod_cast List.length_pos_iff.2 hw)
    (continuous_wordMap_prod w) (continuous_wordInv_prod w) (wordInv_wordMap w)
    (wordMap_wordInv w) (fun s p => wordMap_re_lt_iff w s p n (by linarith)) (zero_add _).ge

/-- The chart around the seam is an open embedding of the product of the page and the open
interval of the depths between `-1 / 2` and `1 / 2`. -/
theorem isOpenEmbedding_seamChart {w : List (Fin (n - 1) × Bool)} (hw : w ≠ []) :
    Topology.IsOpenEmbedding fun x : ↥(page n) × Ioo (-1 / 2 : ℝ) (1 / 2) =>
      seamChart w (x.1, x.2) := by
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  exact isOpenEmbedding_cylMap_comp (by linarith) (continuous_seam_prod w)
    (continuous_seamInv_prod w) (seamInv_seam w) (seam_seamInv w)
    (fun s p => seam_re_lt_iff w s p n (by linarith)) (by linarith)

/-- The part of the image of the chart away from the seam inside the tube around the axis is the
image of the collar of the page. -/
theorem axisTube_inter_image_wordChart (w : List (Fin (n - 1) × Bool)) (I : Set ℝ) :
    axisTube ∩ wordChart w '' (univ ×ˢ I) = wordChart w '' (pageCollar n ×ˢ I) :=
  axisTube_inter_image_cylMap_comp (wordMap_injective w) (fun s _ hp => wordMap_of_le_re w s hp)
    (fun s p => wordMap_re_lt_iff w s p n (by linarith)) I

/-- The part of the image of the chart around the seam inside the tube around the axis is the
image of the collar of the page. -/
theorem axisTube_inter_image_seamChart (w : List (Fin (n - 1) × Bool)) (I : Set ℝ) :
    axisTube ∩ seamChart w '' (univ ×ˢ I) = seamChart w '' (pageCollar n ×ˢ I) :=
  axisTube_inter_image_cylMap_comp (seam_injective w) (fun s _ hp => seam_of_le_re w s hp)
    (fun s p => seam_re_lt_iff w s p n (by linarith)) I

/-- Just after the seam the two charts agree. -/
theorem wordChart_eq_seamChart (w : List (Fin (n - 1) × Bool)) (q : ↥(page n)) {s : ℝ}
    (hs : 0 ≤ s) : wordChart w (q, s) = seamChart w (q, s) := by
  rw [wordChart, seamChart, seam_of_nonneg w hs]

/-- Just before the seam the two charts differ by the map of the whole word. -/
theorem wordChart_eq_seamChart_sub {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    (q : ↥(page n)) {s : ℝ} (hs : s ≤ w.length) :
    wordChart w (q, s) = seamChart w (pageHomeomorph w q, s - w.length) := by
  have hlen : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.2 hw
  have hre : (wordMap w s q).re < n := (wordMap_re_lt_iff w s q n (by linarith)).2 q.2.1
  have h : seam w (s - w.length) (pageHomeomorph w q) = wordMap w s q := by
    rw [seam_of_nonpos w (by linarith)]
    change wordMap w (s - w.length + w.length) (wordInv w w.length (wordMap w w.length q)) = _
    rw [wordInv_wordMap, sub_add_cancel]
  rw [wordChart, seamChart, h]
  exact (cylMap_eq_iff hlen hre hre).2 ⟨rfl, -1, by push_cast; ring⟩

/-- The two charts overlap just after and just before the seam only. -/
theorem image_wordChart_inter_image_seamChart {w : List (Fin (n - 1) × Bool)} (hw : w ≠ []) :
    wordChart w '' (univ ×ˢ Ioo (0 : ℝ) w.length) ∩
        seamChart w '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) =
      wordChart w '' (univ ×ˢ Ioo (0 : ℝ) (1 / 2)) ∪
        wordChart w '' (univ ×ˢ Ioo ((w.length : ℝ) - 1 / 2) w.length) := by
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  ext x
  constructor
  · rintro ⟨⟨⟨q, s⟩, ⟨-, hs⟩, rfl⟩, ⟨q', s'⟩, ⟨-, hs'⟩, h⟩
    have hre : (wordMap w s q).re < n := (wordMap_re_lt_iff w s q n (by linarith)).2 q.2.1
    have hre' : (seam w s' q').re < n := (seam_re_lt_iff w s' q' n (by linarith)).2 q'.2.1
    obtain ⟨-, j, hj⟩ := (cylMap_eq_iff (by linarith) hre' hre).1 h
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨hs'0, hs'1⟩ := hs'
    change s = s' + j * w.length at hj
    obtain hj0 | rfl | hj0 := lt_trichotomy j 0
    · have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj0
      have h2 : (j : ℝ) * w.length ≤ -w.length := by nlinarith
      linarith
    · refine Or.inl ⟨(q, s), ⟨mem_univ _, hs0, ?_⟩, rfl⟩
      simp only [Int.cast_zero, zero_mul, add_zero] at hj
      rw [hj]
      exact hs'1
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Int.add_one_le_of_lt hj0
      have h2 : (w.length : ℝ) ≤ (j : ℝ) * w.length := by nlinarith
      exact Or.inr ⟨(q, s), ⟨mem_univ _, by linarith, hs1⟩, rfl⟩
  · rintro (⟨⟨q, s⟩, ⟨-, hs0, hs1⟩, rfl⟩ | ⟨⟨q, s⟩, ⟨-, hs0, hs1⟩, rfl⟩)
    · exact ⟨⟨(q, s), ⟨mem_univ _, hs0, by linarith⟩, rfl⟩, (q, s),
        ⟨mem_univ _, by linarith, hs1⟩, (wordChart_eq_seamChart w q hs0.le).symm⟩
    · exact ⟨⟨(q, s), ⟨mem_univ _, by linarith, hs1⟩, rfl⟩, (pageHomeomorph w q, s - w.length),
        ⟨mem_univ _, by linarith, by linarith⟩, (wordChart_eq_seamChart_sub hw q hs1.le).symm⟩

/-! ### The charts cover the complement of the closed braid -/

/-- The tube around the axis does not meet the closed braid. -/
theorem _root_.Braid.IsClosedBraid.axisTube_subset_compl_carrier {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) : axisTube ⊆ L.carrierᶜ := by
  intro x hx hxL
  rw [hL.carrier_eq_image_cylMap hw] at hxL
  obtain ⟨k, s, -, -, rfl⟩ := hxL
  have h : cylMap n w.length (strand w k s, s) 0 ^ 2 + cylMap n w.length (strand w k s, s) 1 ^ 2
      < 1 / 4 := hx
  rw [cylMap_sq_add_sq] at h
  have := (strand_re_mem w k s).2
  nlinarith

/-- The image of the chart away from the seam does not meet the closed braid. -/
theorem _root_.Braid.IsClosedBraid.image_wordChart_subset_compl_carrier {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    wordChart w '' (univ ×ˢ Ioo (0 : ℝ) w.length) ⊆ L.carrierᶜ := by
  rintro _ ⟨⟨q, s⟩, ⟨-, hs0, hs1⟩, rfl⟩ hxL
  have hre : (wordMap w s q).re < n := (wordMap_re_lt_iff w s q n (by linarith)).2 q.2.1
  obtain ⟨k, hk⟩ := (hL.cylMap_mem_carrier_iff hw hre hs0.le hs1.le).1 hxL
  rw [← wordMap_natCast] at hk
  exact q.2.2 k (wordMap_injective w s hk)

/-- The image of the chart around the seam does not meet the closed braid. -/
theorem _root_.Braid.IsClosedBraid.image_seamChart_subset_compl_carrier {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    seamChart w '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) ⊆ L.carrierᶜ := by
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  rintro _ ⟨⟨q, s⟩, ⟨-, hs0, hs1⟩, rfl⟩ hxL
  have hre : (seam w s q).re < n := (seam_re_lt_iff w s q n (by linarith)).2 q.2.1
  obtain hs | hs := le_total 0 s
  · obtain ⟨k, hk⟩ := (hL.cylMap_mem_carrier_iff hw hre hs (by linarith)).1 hxL
    rw [← wordMap_natCast, seam_of_nonneg w hs] at hk
    exact q.2.2 k (wordMap_injective w s hk)
  · have h : seamChart w (q, s) = cylMap n w.length (seam w s q, s + w.length) :=
      (cylMap_eq_iff (by linarith) hre hre).2 ⟨rfl, 1, by push_cast; ring⟩
    rw [h] at hxL
    obtain ⟨k, hk⟩ := (hL.cylMap_mem_carrier_iff hw hre (by linarith) (by linarith)).1 hxL
    rw [← wordMap_natCast, seam_of_nonpos w hs] at hk
    have hq : (q : ℂ) = ((strandPerm w k).val : ℂ) := by
      rw [← strand_length, ← wordMap_natCast, ← wordMap_injective w _ hk, wordMap_wordInv]
    exact q.2.2 _ hq

/-- The complement of the closed braid of a non-empty word is the union of the tube around the
axis and the images of the two charts. -/
theorem _root_.Braid.IsClosedBraid.compl_carrier_eq {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    L.carrierᶜ = (axisTube ∪ wordChart w '' (univ ×ˢ Ioo (0 : ℝ) w.length)) ∪
      (axisTube ∪ seamChart w '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2))) := by
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  refine Subset.antisymm (fun x hx => ?_) (union_subset
    (union_subset (hL.axisTube_subset_compl_carrier hw)
      (hL.image_wordChart_subset_compl_carrier hw))
    (union_subset (hL.axisTube_subset_compl_carrier hw)
      (hL.image_seamChart_subset_compl_carrier hw)))
  by_cases hx' : x ∈ axisTube
  · exact Or.inl (Or.inl hx')
  have hx0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hx' (by simp [axisTube, hcon.1, hcon.2])
  obtain ⟨p, s, hp, ⟨hs0, hs1⟩, rfl⟩ := exists_cylMap_eq (n := n) (by linarith) 0 x hx0
  rw [zero_add] at hs1
  have hk : ∀ k : Fin n, p ≠ strand w k s := fun k hk =>
    hx ((hL.cylMap_mem_carrier_iff hw hp hs0 hs1.le).2 ⟨k, hk⟩)
  obtain rfl | hs := eq_or_lt_of_le hs0
  · have hq : p ∈ page n := ⟨hp, fun k hk' => hk k (by rw [strand_zero]; exact hk')⟩
    refine Or.inr (Or.inr ⟨(⟨p, hq⟩, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, ?_⟩)
    rw [seamChart, seam_of_nonneg w le_rfl, wordMap_of_nonpos w le_rfl]
  · have hq : wordInv w s p ∈ page n :=
      ⟨(wordInv_re_lt_iff w s p n (by linarith)).2 hp, fun k hk' => hk k (by
        rw [← wordMap_natCast, ← hk', wordMap_wordInv])⟩
    refine Or.inl (Or.inr ⟨(⟨wordInv w s p, hq⟩, s), ⟨mem_univ _, hs, hs1⟩, ?_⟩)
    rw [wordChart, wordMap_wordInv]

/-! ### The fundamental group of the complement -/

/-- The complement of the closed braid of a non-empty word `w` is path-connected, and the slice
of the page at the depth `1 / 4`, just after the seam, induces a surjection from the fundamental
group of the page onto the fundamental group of the complement: it sends the class of a loop `l`
of the page to the class of the loop `t ↦ wordChart w (l t, 1 / 4)`. The kernel of the surjection
is the normal closure of the elements `[l]⁻¹ * [wordMap w (length w) ∘ l]`, for the loops `l` of
the page at its base point. -/
theorem _root_.Braid.IsClosedBraid.exists_slice_hom_page {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    IsPathConnected L.carrierᶜ ∧
      ∃ (hx₀ : wordChart w (⟨base n, base_mem_page n⟩, 1 / 4) ∈ L.carrierᶜ)
        (π : FundamentalGroup ↥(page n) ⟨base n, base_mem_page n⟩ →*
          FundamentalGroup ↥(L.carrierᶜ) ⟨wordChart w (⟨base n, base_mem_page n⟩, 1 / 4), hx₀⟩),
        (∀ (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n)
            (γ : Path (wordChart w (⟨base n, base_mem_page n⟩, 1 / 4))
              (wordChart w (⟨base n, base_mem_page n⟩, 1 / 4)))
            (hγ : ∀ t, γ t ∈ L.carrierᶜ),
            (∀ t, γ t = wordChart w (⟨l t, hl t⟩, 1 / 4)) →
              π (VanKampen.loopClass (base_mem_page n) l hl) = VanKampen.loopClass hx₀ γ hγ) ∧
          Function.Surjective π ∧
          π.ker = Subgroup.normalClosure
            {g | ∃ (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n)
                (hl' : ∀ t, pushLoop (wordMap w w.length) (continuous_wordMap w _)
                  (wordMap_base w _) l t ∈ page n),
              g = (VanKampen.loopClass (base_mem_page n) l hl)⁻¹ *
                VanKampen.loopClass (base_mem_page n)
                  (pushLoop (wordMap w w.length) (continuous_wordMap w _) (wordMap_base w _) l)
                  hl'} := by
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  have : PathConnectedSpace ↥(page n) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_page n)
  obtain ⟨hpc, hx₀, π, hslice, hπ, hker⟩ :=
    FundamentalGroup.exists_slice_surjective_ker_eq_of_closedProduct
    (N := axisTube) (A := pageCollar n) (b := ⟨base n, base_mem_page n⟩)
    (wordChart w) (seamChart w) (a₁ := 0) (b₁ := w.length) (c₁ := 1 / 2)
    (d₁ := w.length - 1 / 2) (a₂ := -1 / 2) (b₂ := 1 / 2) (κ := w.length)
    (by norm_num) (by linarith) (by linarith)
    (isOpenEmbedding_wordChart hw) (isOpenEmbedding_seamChart hw) isOpen_axisTube
    isSimplyConnected_axisTube (isSimplyConnected_pageCollar n) (base_mem_pageCollar n) rfl rfl
    (axisTube_inter_image_wordChart w _) (axisTube_inter_image_seamChart w _)
    (by rw [← union_inter_distrib_left, image_wordChart_inter_image_seamChart hw, union_assoc])
    (fun q s hs => ⟨⟨by linarith [hs.1], hs.2⟩, wordChart_eq_seamChart w q hs.1.le⟩)
    (pageHomeomorph w) (pageHomeomorph_base w)
    (fun q s hs => ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
      wordChart_eq_seamChart_sub hw q hs.2.le⟩)
    (s₀ := 1 / 4) (by norm_num)
  rw [hL.compl_carrier_eq hw]
  refine ⟨hpc, hx₀, π, fun l hl γ hγ h => ?_, hπ, ?_⟩
  · exact hslice (l.subtypeMk hl) (γ.subtypeMk hγ) h
  rw [hker]
  congr 1
  ext g
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨l.map continuous_subtype_val, fun t => (l t).2, fun t => ?_, rfl⟩
    rw [pushLoop_apply]
    exact (wordMap_mem_page_iff w _).2 (l t).2
  · rintro ⟨l, hl, hl', rfl⟩
    exact ⟨l.subtypeMk hl, rfl⟩

/-- The complement of the closed braid of a non-empty word `w` is path-connected, and its
fundamental group, at a point of the page at a depth just after the seam, is a quotient of the
fundamental group of the page: the kernel of the quotient map is the normal closure of the
elements `[l]⁻¹ * [wordMap w (length w) ∘ l]`, for the loops `l` of the page at its base
point. -/
theorem _root_.Braid.IsClosedBraid.exists_hom_page {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    IsPathConnected L.carrierᶜ ∧
      ∃ (x₀ : EuclideanSpace ℝ (Fin 3)) (hx₀ : x₀ ∈ L.carrierᶜ)
        (π : FundamentalGroup ↥(page n) ⟨base n, base_mem_page n⟩ →*
          FundamentalGroup ↥(L.carrierᶜ) ⟨x₀, hx₀⟩),
        Function.Surjective π ∧
          π.ker = Subgroup.normalClosure
            {g | ∃ (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n)
                (hl' : ∀ t, pushLoop (wordMap w w.length) (continuous_wordMap w _)
                  (wordMap_base w _) l t ∈ page n),
              g = (VanKampen.loopClass (base_mem_page n) l hl)⁻¹ *
                VanKampen.loopClass (base_mem_page n)
                  (pushLoop (wordMap w w.length) (continuous_wordMap w _) (wordMap_base w _) l)
                  hl'} := by
  obtain ⟨hpc, hx₀, π, -, hπ, hker⟩ := hL.exists_slice_hom_page hw
  exact ⟨hpc, _, hx₀, π, hπ, hker⟩

end Straighten

end Braid
