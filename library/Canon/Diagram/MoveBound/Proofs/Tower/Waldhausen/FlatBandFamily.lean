/-
The band of a flat surface with sides, with an affine height on few hulls.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandFamily
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatDiscSides
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplexSlab
import Canon.Manifold3.EssentialDisc
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Levels
import Mathlib.Analysis.Convex.Contractible

/-!
# The band of a flat surface

A surface made of flat discs with chosen sides, for instance an essential disc, has a collar that
moves the points along the segments across the discs.  With the height made linear the closed band
meets each tetrahedron in the slabs of half width one quarter about the discs, on which the height
is four times the offset from the disc, with the sign of the chosen side.  The signs of any collar
differ from the sides by a factor that is locally constant on the surface; turning the collar over
where it is `-1` gives the signs of the sides.

## Main results

* `LowDimensionalTopology.Tower.exists_collar_sides`: a collar with the signs of the sides.
* `LowDimensionalTopology.Tower.exists_bandFamily_flat_of_sides`: the band as a family of bands.
* `LowDimensionalTopology.Tower.exists_bandFamily_flat`: the case of an essential disc.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A height can be read in a new time in which it is linear on the band. -/
theorem exists_time_linear {h : ℝ → ℝ} (hcont : Continuous h) (hmono : StrictMono h)
    (h0 : h 0 = 0) (hneg : h (-1) = -(1 / 4)) (hpos : h 1 = 1 / 4) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = 0 ∧ (∀ s, |s| ≤ 1 → h (ψ s) = s / 4) ∧
      ∀ r, |h r| ≤ 1 / 4 → ψ (4 * h r) = r := by
  let k : ℝ → ℝ := fun r => max (-1) (min r 1)
  let f : ℝ → ℝ := fun r => 4 * h (k r) + (r - k r)
  have hk : ∀ r, |r| ≤ 1 → k r = r := fun r hr => by
    simp [k, (abs_le.1 hr).1, (abs_le.1 hr).2]
  have hmon : ∀ a b, a ≤ b → k a ≤ k b ∧ a - k a ≤ b - k b := fun a b hab => by
    simp only [k]
    constructor
    · exact max_le_max le_rfl (min_le_min hab le_rfl)
    · rcases max_cases (-1 : ℝ) (min a 1) with ⟨e, h₁⟩ | ⟨e, h₁⟩ <;>
        rcases max_cases (-1 : ℝ) (min b 1) with ⟨e', h₂⟩ | ⟨e', h₂⟩ <;>
        rcases min_cases a 1 with ⟨e'', h₃⟩ | ⟨e'', h₃⟩ <;>
        rcases min_cases b 1 with ⟨e₃, h₄⟩ | ⟨e₃, h₄⟩ <;> rw [e, e'] <;> linarith
  have hf : StrictMono f := fun a b hab => by
    obtain ⟨h1, h2⟩ := hmon a b hab.le
    show 4 * h (k a) + (a - k a) < 4 * h (k b) + (b - k b)
    rcases h1.lt_or_eq with h3 | h3
    · linarith [hmono h3]
    · rw [h3]
      linarith
  have hout : ∀ r, 1 ≤ |r| → f r = r := fun r hr => by
    rcases le_abs.1 hr with h | h
    · simp [f, k, min_eq_right h, hpos]
    · have h' : min r 1 = r := min_eq_left (by linarith)
      simp [f, k, h', max_eq_left (show r ≤ -1 by linarith), hneg]
  have hsurj : Surjective f := fun y => by
    have hy : (1 : ℝ) ≤ |y| + 1 := by linarith [abs_nonneg y]
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (show -(|y| + 1) ≤ |y| + 1 by linarith)
      (show Continuous f by fun_prop).continuousOn
      (show y ∈ Icc (f (-(|y| + 1))) (f (|y| + 1)) by
        rw [hout _ (by rw [abs_neg]; exact hy.trans (le_abs_self _)),
          hout _ (hy.trans (le_abs_self _))]
        constructor <;> linarith [le_abs_self y, neg_abs_le y])
    exact ⟨r, hr⟩
  let e : ℝ ≃o ℝ := hf.orderIsoOfSurjective f hsurj
  have hef : ∀ r, e r = f r := fun r => rfl
  refine ⟨e.symm.toHomeomorph, e.symm_apply_eq.2 ?_, fun s hs => ?_, fun r hr => ?_⟩
  · simp [hef, f, k, h0]
  · set r := e.symm s
    have hs' : f r = s := e.apply_symm_apply s
    have hr : |r| ≤ 1 := by
      by_contra! hlt
      rw [hout r hlt.le] at hs'
      linarith [hs' ▸ hs]
    show h r = s / 4
    rw [← hs', show f r = 4 * h r by simp [f, hk r hr]]
    ring
  · refine e.symm_apply_eq.2 ?_
    have hr1 : |r| ≤ 1 := abs_le.2 ⟨hmono.le_iff_le.1 (hneg ▸ (abs_le.1 hr).1),
      hmono.le_iff_le.1 (hpos ▸ (abs_le.1 hr).2)⟩
    simp [hef, f, hk r hr1]

variable {d : ℕ × List (List ℕ)}
  {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ}

/-- **The signs of a collar follow the sides up to a factor.**  Two discs near a common point
have one product of the collar sign and the side, read at an edge that crosses both. -/
theorem sign_mul_side_eq (hy : IsLabelledNumbers V y)
    {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool} (hν : IsEdgeSideChoice V y ν) {A : Type*}
    {c : A × ℝ → tetrahedraSpace d} {s : Fin (tetraList d).length → Fin 7 → ℕ → ℝ}
    (hs : ∀ t k j, s t k j = 1 ∨ s t k j = -1)
    (hlevel : ∀ R ⊆ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ t (v : stdSimplex ℝ (Fin 4))
      (p : tetrahedraSpace d), placeMap V t v = (p : Fin (d.1 + 1) → ℝ) →
      (p ∈ c '' {q | q.2 / 4 ∈ R} ↔ ∃ k j, j < y (t, k.castLE (by norm_num)) ∧
        s t k j * (discLevel y t k v - (j + 1)) ∈ R))
    (hplace : ∀ t (v : stdSimplex ℝ (Fin 4)), placeMap V t v ∈ tetrahedraSpace d)
    {t u : Fin (tetraList d).length} {v v' : stdSimplex ℝ (Fin 4)}
    (hv : placeMap V t v = placeMap V u v') {k k' : Fin 7} {j j' : ℕ}
    (hj : j < y (t, k.castLE (by norm_num))) (hj' : j' < y (u, k'.castLE (by norm_num)))
    (ho : |discLevel y t k v - (j + 1)| ≤ 1 / 4) (ho' : |discLevel y u k' v' - (j' + 1)| ≤ 1 / 4) :
    s t k j * (if ν (t, k, j) then -1 else 1) =
      s u k' j' * (if ν (u, k', j') then -1 else 1) := by
  classical
  set A₀ : Fin 4 → ℝ := fun b => discWeight y t k b - (j + 1)
  set A₁ : Fin 4 → ℝ := fun b => discWeight y u k' b - (j' + 1)
  have hsum : discLevel y t k v - (j + 1) = ∑ b, (v : Fin 4 → ℝ) b * A₀ b := by
    simp only [A₀, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, coord_sum, one_mul,
      ← discLevel_eq_sum]
  have hone : ∀ b, 1 ≤ |A₀ b| := fun b => by
    have hsplit := hy.numbers.isFlatCoordinates.isLevelSplit (t, false) k
    have h1 : (j : ℝ) + 1 ≤ y (t, k.castLE (by norm_num)) := by exact_mod_cast hj
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    refine le_abs.2 ?_
    by_cases hb : b ∈ separatedCorners k
    · right
      have h : discWeight y t k b ≤ 0 := hsplit.nonpos b hb
      show 1 ≤ -(discWeight y t k b - (j + 1))
      linarith
    · left
      have h : (y (t, k.castLE (by norm_num)) : ℝ) + 1 ≤ discWeight y t k b := hsplit.le b hb
      show 1 ≤ discWeight y t k b - (j + 1)
      linarith
  -- corners on the two sides, in the face of the point
  obtain ⟨b, hb0, hb⟩ : ∃ b, (v : Fin 4 → ℝ) b ≠ 0 ∧ 1 ≤ A₀ b := by
    by_contra! h
    have h' : ∑ b, (v : Fin 4 → ℝ) b * A₀ b ≤ ∑ b, (v : Fin 4 → ℝ) b * -1 :=
      Finset.sum_le_sum fun b _ => by
        rcases eq_or_ne ((v : Fin 4 → ℝ) b) 0 with e | e
        · simp [e]
        · exact mul_le_mul_of_nonneg_left
            (by linarith [(le_abs.1 (hone b)).resolve_left (h b e).not_ge]) (v.2.1 b)
    rw [← hsum, ← Finset.sum_mul, coord_sum, one_mul] at h'
    linarith [(abs_le.1 ho).1]
  obtain ⟨c', hc0, hc⟩ : ∃ c', (v : Fin 4 → ℝ) c' ≠ 0 ∧ A₀ c' ≤ -1 := by
    by_contra! h
    have h' : ∑ b, (v : Fin 4 → ℝ) b * 1 ≤ ∑ b, (v : Fin 4 → ℝ) b * A₀ b :=
      Finset.sum_le_sum fun b _ => by
        rcases eq_or_ne ((v : Fin 4 → ℝ) b) 0 with e | e
        · simp [e]
        · exact mul_le_mul_of_nonneg_left
            ((le_abs.1 (hone b)).resolve_right fun hn => by linarith [h b e]) (v.2.1 b)
    rw [← hsum, ← Finset.sum_mul, coord_sum, one_mul] at h'
    linarith [(abs_le.1 ho).2]
  have hbc : b ≠ c' := fun e => by rw [e] at hb; linarith
  obtain ⟨b', hbb', -⟩ := exists_label_of_ne_zero hy.label_injective hv hb0
  obtain ⟨c'', hcc', -⟩ := exists_label_of_ne_zero hy.label_injective hv hc0
  -- points of the edge
  let edge (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) (b c : Fin 4) : stdSimplex ℝ (Fin 4) :=
    ⟨δ • Pi.single b 1 + (1 - δ) • Pi.single c 1,
      convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ b) (single_mem_stdSimplex ℝ c) hδ.1
        (sub_nonneg.2 hδ.2) (add_sub_cancel δ 1)⟩
  have hedge_apply : ∀ δ hδ b c a, (edge δ hδ b c : Fin 4 → ℝ) a =
      δ * (Pi.single b 1 : Fin 4 → ℝ) a + (1 - δ) * (Pi.single c 1 : Fin 4 → ℝ) a :=
    fun δ hδ b c a => rfl
  have hedge : ∀ δ hδ, placeMap V t (edge δ hδ b c') = placeMap V u (edge δ hδ b' c'') :=
    fun δ hδ => by
      have hsingle : ∀ t b, placeMap V t (Pi.single b 1) = Pi.single (V t b) 1 :=
        fun t b => by simp [placeMap, Pi.single_apply]
      show placeMap V t (δ • _ + _) = placeMap V u (δ • _ + _)
      simp only [map_add, map_smul, hsingle, hbb', hcc']
  have hlev : ∀ (t : Fin (tetraList d).length) k (r : ℝ) δ hδ b c,
      discLevel y t k (edge δ hδ b c) - r =
        δ * (discWeight y t k b - r) + (1 - δ) * (discWeight y t k c - r) :=
    fun t k r δ hδ b c => by
      refine (discLevel_combination (add_sub_cancel δ 1) _ _).trans ?_
      simp [discLevel_eq_sum, Pi.single_apply]
  set δ₀ := -A₀ c' / (A₀ b - A₀ c') with hδ₀
  have hden : 0 < A₀ b - A₀ c' := by linarith
  have hδ₀m : δ₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
  have hzero : discLevel y t k (edge δ₀ hδ₀m b c') - (j + 1) = 0 := by
    refine (hlev _ _ _ _ hδ₀m _ _).trans ?_
    show δ₀ * A₀ b + (1 - δ₀) * A₀ c' = 0
    rw [hδ₀]
    field_simp
    ring
  have hzero' : discLevel y u k' (edge δ₀ hδ₀m b' c'') - (j' + 1) = 0 := by
    obtain ⟨l, i, hi, hl⟩ := (hy.mem_flatBand_iff (R := {0}) (by simp) (by simp)
      (hedge δ₀ hδ₀m)).2 ⟨k, j, hj, hzero⟩
    have hnear := abs_offset_eq hy (hedge δ₀ hδ₀m).symm hv.symm hi hj hl hzero
    obtain ⟨rfl, rfl⟩ := hy.numbers.eq_of_near hi hj'
      (show |discLevel y u l v' - (i + 1)| < 1 / 2 by linarith) (by linarith)
    exact hl
  -- the sides there
  have hside := hν t u k k' j j' (edge δ₀ hδ₀m b c') (edge δ₀ hδ₀m b' c'') b b' hj hj'
    (mem_flatPiece_iff.2 (sub_eq_zero.1 hzero)) (mem_flatPiece_iff.2 (sub_eq_zero.1 hzero'))
    (hedge δ₀ hδ₀m) (le_trans (Finset.card_le_card (t := {b, c'}) fun a ha => by
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hedge_apply, hn.1, hn.2] at ha) Finset.card_le_two)
    (by
      have : δ₀ ≠ 0 := (div_pos (by linarith) hden).ne'
      simpa [hedge_apply, hbc] using this)
    hbb'.symm
  -- a point a little way along the edge
  set M := |A₀ b| + |A₀ c'| + |A₁ b'| + |A₁ c''| + 1
  have hM : 0 < M := by positivity
  set η := (1 - δ₀) / (4 * M) with hη
  have hδ1 : δ₀ < 1 := (div_lt_one hden).2 (by linarith)
  have hη0 : 0 < η := by rw [hη]; exact div_pos (by linarith) (by positivity)
  have hηM : η * M ≤ 1 / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hδ₀m.1]
  have hδ : δ₀ + η ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hδ₀m.1], by
    have : η ≤ 1 - δ₀ := div_le_self (by linarith) (by
      nlinarith [abs_nonneg (A₀ c'), abs_nonneg (A₁ b'), abs_nonneg (A₁ c''), hb,
        abs_nonneg (A₀ b)])
    linarith⟩
  have hz₀ : δ₀ * A₀ b + (1 - δ₀) * A₀ c' = 0 := (hlev t k _ _ hδ₀m b c').symm.trans hzero
  have hz₁ : δ₀ * A₁ b' + (1 - δ₀) * A₁ c'' = 0 := (hlev u k' _ _ hδ₀m b' c'').symm.trans hzero'
  have hoff : discLevel y t k (edge _ hδ b c') - (j + 1) = η * (A₀ b - A₀ c') :=
    (hlev t k _ _ hδ b c').trans (by simp only [A₀] at hz₀ ⊢; linear_combination hz₀)
  have hoff' : discLevel y u k' (edge _ hδ b' c'') - (j' + 1) = η * (A₁ b' - A₁ c'') :=
    (hlev u k' _ _ hδ b' c'').trans (by simp only [A₁] at hz₁ ⊢; linear_combination hz₁)
  have hsmall : ∀ a a' : ℝ, |a| + |a'| ≤ M → |η * (a - a')| ≤ 1 / 4 := fun a a' h => by
    rw [abs_mul, abs_of_pos hη0]
    exact (mul_le_mul_of_nonneg_left ((abs_sub a a').trans h) hη0.le).trans hηM
  have hsm := hsmall (A₀ b) (A₀ c') (by
    simp only [M]; linarith [abs_nonneg (A₁ b'), abs_nonneg (A₁ c'')])
  have hsm' := hsmall (A₁ b') (A₁ c'') (by
    simp only [M]; linarith [abs_nonneg (A₀ b), abs_nonneg (A₀ c')])
  have habs : ∀ t k j (r : ℝ), |s t k j * r| = |r| := fun t k j r => by
    rcases hs t k j with e | e <;> rw [e] <;> simp
  have hR : ({s t k j * (η * (A₀ b - A₀ c'))} : Set ℝ) ⊆ Icc (-(1 / 4)) (1 / 4) :=
    singleton_subset_iff.2 (abs_le.1 ((habs t k j _).trans_le hsm))
  obtain ⟨l, i, hi, hl⟩ := (hlevel _ hR u (edge _ hδ b' c'') ⟨_, hplace t (edge _ hδ b c')⟩
    (hedge _ hδ).symm).1 ((hlevel _ hR t (edge _ hδ b c') _ rfl).2
      ⟨k, j, hj, by rw [hoff]; rfl⟩)
  obtain ⟨rfl, rfl⟩ := hy.numbers.eq_of_near hi hj'
    (show |discLevel y u l (edge _ hδ b' c'') - (i + 1)| < 1 / 2 by
      rw [← habs u l i, mem_singleton_iff.1 hl, habs]
      linarith)
    (by rw [hoff']; linarith)
  rw [mem_singleton_iff, hoff'] at hl
  have hcollar : s u l i * (A₁ b' - A₁ c'') = s t k j * (A₀ b - A₀ c') :=
    mul_left_cancel₀ hη0.ne' (by linear_combination hl)
  have hδpos : 0 < δ₀ := div_pos (by linarith) hden
  have hbsep : b ∉ separatedCorners k := fun hm => by
    linarith [show A₀ b < 0 from (discWeight_sub_neg_iff hy.numbers hj b).1 hm]
  have hD₀ : 0 < A₀ b - A₀ c' := hden
  rw [decide_eq_false hbsep] at hside
  by_cases hb' : b' ∈ separatedCorners l
  · have h1 : A₁ b' < 0 := (discWeight_sub_neg_iff hy.numbers hj' b').1 hb'
    have hneg : A₁ b' - A₁ c'' < 0 := by nlinarith only [hz₁, h1, hδpos, hδ1]
    have hsu : s u l i = -s t k j := by
      rcases hs t k j with e | e <;> rcases hs u l i with e' | e' <;> rw [e, e'] at hcollar ⊢ <;>
        linarith
    rw [decide_eq_true hb', Bool.false_xor, Bool.true_xor] at hside
    rw [hsu, hside]
    cases ν (u, l, i) <;> simp
  · have h1 : 0 < A₁ b' := (discWeight_sub_neg_iff hy.numbers hj' b').2 hb'
    have hpos : 0 < A₁ b' - A₁ c'' := by nlinarith only [hz₁, h1, hδpos, hδ1]
    have hsu : s u l i = s t k j := by
      rcases hs t k j with e | e <;> rcases hs u l i with e' | e' <;> rw [e, e'] at hcollar ⊢ <;>
        linarith
    rw [decide_eq_false hb', Bool.false_xor, Bool.false_xor] at hside
    rw [hsu, hside]

/-- **A collar with the signs of given sides.**  The factor between the signs of a collar and the
sides is locally constant on the surface, so turning the collar over there gives the sides. -/
theorem exists_collar_sides (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hy : IsLabelledNumbers V y) {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool}
    (hν : IsEdgeSideChoice V y ν) :
    ∃ c : flatSet V y × ℝ → tetrahedraSpace d, IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
      ∀ R ⊆ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ t (v : stdSimplex ℝ (Fin 4)) (p : tetrahedraSpace d),
        placeMap V t v = (p : Fin (d.1 + 1) → ℝ) →
          (p ∈ c '' {q | q.2 / 4 ∈ R} ↔ ∃ k j, j < y (t, k.castLE (by norm_num)) ∧
            (if ν (t, k, j) then -1 else 1) * (discLevel y t k v - (j + 1)) ∈ R) := by
  classical
  obtain ⟨c₀, h, s, hc₀, hc₀0, hcont, hmono, h0, hneg, hpos, hs, hmem⟩ :=
    Hyperbolisation.exists_signedCollar hd hman hV hy hν
  obtain ⟨V₀, hV₀, -, -, -, -, hspace⟩ := exists_cornerLabels hd
  obtain rfl : V = V₀ :=
    funext fun t => funext fun b => Fin.ext ((hV t b).symm.trans (hV₀ t b))
  obtain ⟨ψ, hψ0, hψ, hψ'⟩ := exists_time_linear hcont hmono h0 hneg hpos
  let c₁ : flatSet V y × ℝ → tetrahedraSpace d := fun q => c₀ (q.1, ψ q.2)
  have hc₁ : IsOpenEmbedding c₁ := hc₀.comp (IsOpenEmbedding.id.prodMap ψ.isOpenEmbedding)
  have hlevel : ∀ R ⊆ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ t (v : stdSimplex ℝ (Fin 4))
      (p : tetrahedraSpace d), placeMap V t v = (p : Fin (d.1 + 1) → ℝ) →
      (p ∈ c₁ '' {q | q.2 / 4 ∈ R} ↔ ∃ k j, j < y (t, k.castLE (by norm_num)) ∧
        s t k j * (discLevel y t k v - (j + 1)) ∈ R) := by
    intro R hR t v p hp
    rw [← hmem R hR t v p hp]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(q.1, ψ q.2), ?_, rfl⟩
      have h4 := abs_le.2 (hR hq)
      rw [abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)] at h4
      show h (ψ q.2) ∈ R
      rw [hψ q.2 (by linarith)]
      exact hq
    · rintro ⟨⟨z, r⟩, hr, rfl⟩
      refine ⟨(z, 4 * h r), ?_, by simp only [c₁, hψ' r (abs_le.2 (hR hr))]⟩
      show 4 * h r / 4 ∈ R
      rw [mul_div_cancel_left₀ _ four_ne_zero]
      exact hr
  have hplace : ∀ t (v : stdSimplex ℝ (Fin 4)), placeMap V t v ∈ tetrahedraSpace d := fun t v =>
    hspace ▸ mem_iUnion.2 ⟨t, v, mem_univ _, rfl⟩
  -- the factor on the slab of each disc
  let Disc := Σ t, Σ k : Fin 7, Fin (y (t, k.castLE (by norm_num)))
  let slab : Disc → Set (tetrahedraSpace d) := fun D =>
    (fun v : stdSimplex ℝ (Fin 4) => (⟨_, hplace D.1 v⟩ : tetrahedraSpace d)) ''
      {v | |discLevel y D.1 D.2.1 v - ((D.2.2 : ℕ) + 1)| ≤ 1 / 4}
  let fac : Disc → ℝ := fun D => s D.1 D.2.1 D.2.2 * if ν (D.1, D.2.1, D.2.2) then -1 else 1
  let G : tetrahedraSpace d → ℝ := fun z =>
    if hz : ∃ D, z ∈ slab D then fac hz.choose else 1
  have hfac : ∀ D, fac D = 1 ∨ fac D = -1 := fun D => by
    rcases hs D.1 D.2.1 D.2.2 with e | e <;> simp only [fac, e] <;> split_ifs <;> norm_num
  have hGD : ∀ D, ∀ z ∈ slab D, G z = fac D := fun D z hz => by
    have hex : ∃ D, z ∈ slab D := ⟨D, hz⟩
    simp only [G, dif_pos hex]
    obtain ⟨v, hv, hv'⟩ := hex.choose_spec
    obtain ⟨v', hv₁, rfl⟩ := hz
    exact sign_mul_side_eq hy hν hs hlevel hplace (congrArg Subtype.val hv') (Fin.is_lt _)
      (Fin.is_lt _) hv hv₁
  have hG1 : ∀ z, G z ^ 2 = 1 := fun z => by
    simp only [G]
    split_ifs with hz
    · rcases hfac hz.choose with e | e <;> rw [e] <;> norm_num
    · norm_num
  have hGc : ContinuousOn G (⋃ D, slab D) := by
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun D => ?_) fun D =>
      continuousOn_const.congr (hGD D)
    have := hman.t2Space
    refine ((IsClosed.isCompact (isClosed_le ?_ continuous_const)).image ?_).isClosed
    · simp only [discLevel_eq_sum]
      exact ((continuous_finsetSum _ fun b _ =>
        ((continuous_apply b).comp continuous_subtype_val).mul continuous_const).sub
          continuous_const).abs
    · exact ((placeMap V D.1).continuous_of_finiteDimensional.comp
        continuous_subtype_val).subtype_mk _
  have hband : ∀ x a, |a| ≤ 1 → c₁ (x, a) ∈ ⋃ D, slab D := fun x a ha => by
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using (c₁ (x, a)).2
    obtain ⟨k, j, hj, hI⟩ := (hlevel (Icc _ _) subset_rfl t v _ hv).1
      ⟨(x, a), ⟨by linarith [(abs_le.1 ha).1], by linarith [(abs_le.1 ha).2]⟩, rfl⟩
    refine mem_iUnion.2 ⟨⟨t, k, ⟨j, hj⟩⟩, v, ?_, Subtype.ext hv⟩
    show |discLevel y t k v - (j + 1)| ≤ 1 / 4
    rcases hs t k j with e | e <;> rw [e] at hI <;> simp only [mem_Icc, one_mul, neg_mul] at hI <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  let E : flatSet V y → ℝ := fun x => G (c₁ (x, 0))
  have hEc : Continuous E :=
    hGc.comp_continuous (hc₁.continuous.comp (by fun_prop)) fun x => hband x 0 (by simp)
  have hE : ∀ x a, |a| ≤ 1 → G (c₁ (x, a)) = E x := fun x a ha => by
    have hcon : ContinuousOn (fun a => G (c₁ (x, a))) (Icc (-1 : ℝ) 1) :=
      hGc.comp (hc₁.continuous.comp (by fun_prop)).continuousOn fun a ha => hband x a (abs_le.2 ha)
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases isPreconnected_Icc.eq_one_or_eq_neg_one_of_sq_eq hcon (fun a _ => hG1 _) with e | e <;>
      exact (e (abs_le.1 ha)).trans (e h0).symm
  have hEE : ∀ x, E x * E x = 1 := fun x => by rw [← sq]; exact hG1 _
  let turn : flatSet V y × ℝ ≃ₜ flatSet V y × ℝ :=
    { toFun := fun q => (q.1, E q.1 * q.2)
      invFun := fun q => (q.1, E q.1 * q.2)
      left_inv := fun q => by simp [← mul_assoc, hEE]
      right_inv := fun q => by simp [← mul_assoc, hEE]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨c₁ ∘ turn, hc₁.comp turn.isOpenEmbedding,
    fun x => by simp [turn, c₁, hψ0, hc₀0], fun R hR t v p hp => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨x, a⟩, ha, rfl⟩
    have hEabs : |E x| = 1 := by
      rcases mul_self_eq_one_iff.1 (hEE x) with e | e <;> simp [e]
    have ha4 : |a / 4| ≤ 1 / 4 := abs_le.2 (hR ha)
    have hea : |E x * a| ≤ 1 := by
      rw [abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)] at ha4
      rw [abs_mul, hEabs]
      linarith
    have hmemI : E x * a / 4 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) :=
      ⟨by linarith [(abs_le.1 hea).1], by linarith [(abs_le.1 hea).2]⟩
    obtain ⟨k, j, hj, hl⟩ := (hlevel {E x * a / 4} (singleton_subset_iff.2 hmemI) t v _ hp).1
      ⟨(x, E x * a), rfl, rfl⟩
    refine ⟨k, j, hj, ?_⟩
    have hsz : |discLevel y t k v - (j + 1)| ≤ 1 / 4 := by
      have := abs_le.2 hmemI
      rw [← mem_singleton_iff.1 hl, abs_mul] at this
      rcases hs t k j with e | e <;> rw [e] at this <;> simpa using this
    have hf : E x = s t k j * if ν (t, k, j) then -1 else 1 :=
      (hE x _ hea).symm.trans (hGD ⟨t, k, ⟨j, hj⟩⟩ _ ⟨v, hsz, Subtype.ext hp⟩)
    rw [mem_singleton_iff] at hl
    have ha' : a / 4 ∈ R := ha
    suffices e : (if ν (t, k, j) then -1 else 1) * (discLevel y t k v - (j + 1)) = a / 4 from
      e ▸ ha'
    rcases hs t k j with e | e <;> rw [e] at hl hf <;> split_ifs at hf ⊢ <;> rw [hf] at hl <;>
      linarith
  · rintro ⟨k, j, hj, hl⟩
    set o := discLevel y t k v - (j + 1)
    have hso : |o| ≤ 1 / 4 := by
      have := abs_le.2 (hR hl)
      split_ifs at this <;> simpa using this
    have hso' : s t k j * o ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
      refine abs_le.1 ?_
      rcases hs t k j with e | e <;> rw [e] <;> simpa using hso
    obtain ⟨⟨x, a⟩, ha, rfl⟩ := (hlevel {s t k j * o} (singleton_subset_iff.2 hso') t v p hp).2
      ⟨k, j, hj, rfl⟩
    have ha' : a / 4 = s t k j * o := ha
    have hf : E x = s t k j * if ν (t, k, j) then -1 else 1 :=
      (hE x a (abs_le.2 ⟨by linarith [hso'.1], by linarith [hso'.2]⟩)).symm.trans
        (hGD ⟨t, k, ⟨j, hj⟩⟩ _ ⟨v, hso, Subtype.ext hp⟩)
    refine ⟨(x, E x * a), ?_, by simp [turn, ← mul_assoc, hEE]⟩
    show E x * a / 4 ∈ R
    convert hl using 1
    rw [mul_div_assoc, ha', hf]
    rcases hs t k j with e | e <;> rw [e] <;> ring

/-- **The band of a flat surface with sides.**  It is a family of bands with few hulls, its open
part leaves the cut space, its ends are the edges of the bands, and its height is four times the
offset from each disc with the sign of the chosen side. -/
theorem exists_bandFamily_flat_of_sides {w : ℕ} (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hy : IsLabelledNumbers V y) (hw : ∀ t, ∑ k : Fin 10, y (t, k) ≤ w)
    (hcpt : IsCompact (flatSet V y)) {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool}
    (hν : IsEdgeSideChoice V y ν) :
    ∃ c : flatSet V y × ℝ → tetrahedraSpace d,
      IsBandFamily (iteratedExp 3 ((tetraList d).length + d.1 + w + 10)) (flatSet V y) c ∧
      Subtype.val '' (c '' {p | |p.2| < 1})ᶜ = cutComplement V y ∧
      Subtype.val '' (c '' {p | |p.2| = 1}) = placedBand V y {r | |r| = 1 / 4} ∧
      ∀ R ⊆ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ (t : Fin (tetraList d).length)
        (v : stdSimplex ℝ (Fin 4)) (p : tetrahedraSpace d),
        placeMap V t v = (p : Fin (d.1 + 1) → ℝ) →
          (p ∈ c '' {q | q.2 / 4 ∈ R} ↔ ∃ k j, j < y (t, k.castLE (by norm_num)) ∧
            (if ν (t, k, j) then -1 else 1) * (discLevel y t k v - (j + 1)) ∈ R) := by
  classical
  obtain ⟨c, hc, hc0, hlevel⟩ := exists_collar_sides hd hman hV hy hν
  let s : Fin (tetraList d).length → Fin 7 → ℕ → ℝ := fun t k j => if ν (t, k, j) then -1 else 1
  have hs : ∀ t k j, s t k j = 1 ∨ s t k j = -1 := fun t k j => by
    simp only [s]
    split_ifs <;> simp
  obtain ⟨V₀, hV₀, -, -, -, -, hspace⟩ := exists_cornerLabels hd
  obtain rfl : V = V₀ :=
    funext fun t => funext fun b => Fin.ext ((hV t b).symm.trans (hV₀ t b))
  -- the levels of the band in a tetrahedron
  have hsym : ∀ R ⊆ Icc (-(1 / 4) : ℝ) (1 / 4), (∀ r ∈ R, -r ∈ R) →
      ∀ t (v : stdSimplex ℝ (Fin 4)) (p : tetrahedraSpace d),
        placeMap V t v = (p : Fin (d.1 + 1) → ℝ) →
          (p ∈ c '' {q | q.2 / 4 ∈ R} ↔ v ∈ flatBand y t R) := by
    intro R hR hRneg t v p hp
    rw [hlevel R hR t v p hp]
    refine exists_congr fun k => exists_congr fun j => and_congr_right fun _ => ?_
    show s t k j * _ ∈ R ↔ _
    rcases hs t k j with e | e <;> rw [e]
    · rw [one_mul]
    · rw [neg_one_mul]
      exact ⟨fun h' => neg_neg (discLevel y t k v - (j + 1)) ▸ hRneg _ h', hRneg _⟩
  have hpoint : ∀ p : tetrahedraSpace d, ∃ (t : Fin (tetraList d).length)
      (v : stdSimplex ℝ (Fin 4)), placeMap V t v = (p : Fin (d.1 + 1) → ℝ) := fun p => by
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using p.2
    exact ⟨t, v, hv⟩
  have hplace : ∀ t (v : stdSimplex ℝ (Fin 4)), placeMap V t v ∈ tetrahedraSpace d := fun t v =>
    hspace ▸ mem_iUnion.2 ⟨t, v, mem_univ _, rfl⟩
  have hplaced : ∀ R ⊆ Icc (-(1 / 4) : ℝ) (1 / 4), (∀ r ∈ R, -r ∈ R) →
      Subtype.val '' (c '' {q | q.2 / 4 ∈ R}) = placedBand V y R := by
    intro R hR hRneg
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, v, hv⟩ := hpoint p
      exact mem_iUnion.2 ⟨t, v, (hsym R hR hRneg t v p hv).1 hp, hv⟩
    · intro hz
      obtain ⟨t, v, hv, rfl⟩ := mem_iUnion.1 hz
      exact ⟨⟨_, hplace t v⟩, (hsym R hR hRneg t v _ rfl).2 hv, rfl⟩
  have hIcc : ∀ r ∈ Icc (-(1 / 4) : ℝ) (1 / 4), -r ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := fun r hr =>
    ⟨neg_le_neg hr.2, by linarith [hr.1]⟩
  have habs : ∀ r : ℝ, |r / 4| = |r| / 4 := fun r => by
    rw [abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
  refine ⟨c, ⟨hc, fun x => ?_, hcpt, ?_⟩, ?_, ?_,
    hlevel⟩
  · exact hc0 x
  · -- the hulls of each slab and the height there
    choose F₀ hF₀ hF₀c hF₀u using fun p : Σ t, Σ k : Fin 7, Fin (y (t, k.castLE (by norm_num))) =>
      exists_hulls_slab (G := separatedCorners p.2.1) (w := discWeight y p.1 p.2.1)
        (a := (p.2.2 : ℕ) + 1 - 1 / 4) (b := (p.2.2 : ℕ) + 1 + 1 / 4)
        (fun i hi => by
          have h1 : discWeight y p.1 p.2.1 i ≤ 0 :=
            ((hy.numbers.isFlatCoordinates).isLevelSplit (p.1, false) p.2.1).nonpos i hi
          have h2 : (0 : ℝ) ≤ (p.2.2 : ℕ) := Nat.cast_nonneg _
          linarith)
        (fun i hi => by
          have h1 : (y (p.1, p.2.1.castLE (by norm_num)) : ℝ) + 1 ≤ discWeight y p.1 p.2.1 i :=
            ((hy.numbers.isFlatCoordinates).isLevelSplit (p.1, false) p.2.1).le i hi
          have h2 : ((p.2.2 : ℕ) : ℝ) + 1 ≤ y (p.1, p.2.1.castLE (by norm_num)) := by
            exact_mod_cast p.2.2.isLt
          linarith)
        (by linarith)
    let F := Finset.univ.biUnion fun p => (F₀ p).image fun C => C.image (placeMap V p.1)
    have hband : Subtype.val '' (c '' {q | |q.2| ≤ 1}) =
        placedBand V y (Icc (-(1 / 4)) (1 / 4)) := by
      rw [← hplaced _ subset_rfl hIcc]
      congr 2
      ext q
      show |q.2| ≤ 1 ↔ q.2 / 4 ∈ Icc (-(1 / 4) : ℝ) (1 / 4)
      rw [mem_Icc, ← abs_le, habs, div_le_div_iff_of_pos_right four_pos]
    have hhull : ∀ p, ∀ C ∈ F₀ p,
        convexHull ℝ (↑(C.image (placeMap V p.1)) : Set (Fin (d.1 + 1) → ℝ)) =
          placeMap V p.1 '' convexHull ℝ (C : Set (Fin 4 → ℝ)) := fun p C _ => by
      rw [Finset.coe_image, ← LinearMap.image_convexHull]
    refine ⟨F, ?_, fun C hC => ?_, ?_, fun C hC => ?_⟩
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (2 ^ 32) fun p _ =>
        Finset.card_image_le.trans (hF₀ p)).trans ?_)
      simp only [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, smul_eq_mul]
      set A := (tetraList d).length + d.1 + w + 10
      have h1 : ∀ t, ∑ k : Fin 7, y (t, k.castLE (by norm_num)) ≤ 7 * A := fun t =>
        (Finset.sum_le_card_nsmul _ _ A fun k _ =>
          ((Finset.single_le_sum (f := fun k => y (t, k)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)).trans (hw t)).trans (by omega)).trans (by simp)
      refine (Nat.mul_le_mul_right _
        (Finset.sum_le_card_nsmul _ _ (7 * A) fun t _ => h1 t)).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hA2 : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
      calc (tetraList d).length * (7 * A) * 2 ^ 32 ≤ 2 ^ A * (2 ^ 3 * 2 ^ A) * 2 ^ 32 := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_trans (by omega) hA2) ?_)
            exact Nat.mul_le_mul (by norm_num) hA2
        _ = 2 ^ (A + (3 + A) + 32) := by ring
        _ ≤ 2 ^ 2 ^ 2 ^ A := Nat.pow_le_pow_right two_pos (by
            have h5 : 2 * A + 35 ≤ 2 ^ A := by
              obtain ⟨m, hm⟩ : ∃ m, A = m + 10 := ⟨A - 10, by omega⟩
              have : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
              rw [hm, pow_add]
              norm_num
              omega
            have h6 : 2 ^ A ≤ 2 ^ 2 ^ A := Nat.lt_two_pow_self.le
            omega)
        _ = iteratedExp 3 A := by simp [iteratedExp_succ]
    · obtain ⟨p, -, hC⟩ := Finset.mem_biUnion.1 hC
      obtain ⟨C, hC₀, rfl⟩ := Finset.mem_image.1 hC
      exact Finset.card_image_le.trans (hF₀c p C hC₀)
    · rw [hband]
      ext z
      simp only [mem_iUnion]
      constructor
      · intro hz
        obtain ⟨t, v, ⟨k, j, hj, hv⟩, rfl⟩ := mem_iUnion.1 hz
        have hvl : ∑ b, (v : Fin 4 → ℝ) b * discWeight y t k b ∈
            Icc ((j : ℝ) + 1 - 1 / 4) (j + 1 + 1 / 4) := by
          rw [← discLevel_eq_sum]
          constructor <;> linarith [hv.1, hv.2]
        obtain ⟨C, hC, hvC⟩ := mem_iUnion₂.1 ((hF₀u ⟨t, k, j, hj⟩).superset ⟨v.2, hvl⟩)
        refine ⟨C.image (placeMap V t),
          Finset.mem_biUnion.2 ⟨⟨t, k, j, hj⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ hC⟩, ?_⟩
        rw [hhull ⟨t, k, j, hj⟩ C hC]
        exact mem_image_of_mem _ hvC
      · rintro ⟨C, hC, hz⟩
        obtain ⟨p, -, hC⟩ := Finset.mem_biUnion.1 hC
        obtain ⟨C, hC₀, rfl⟩ := Finset.mem_image.1 hC
        rw [hhull p C hC₀] at hz
        obtain ⟨v, hv, rfl⟩ := hz
        obtain ⟨hvs, hvl⟩ := (hF₀u p).subset (mem_iUnion₂.2 ⟨C, hC₀, hv⟩)
        refine mem_iUnion.2 ⟨p.1, ⟨v, hvs⟩, ⟨p.2.1, p.2.2, p.2.2.isLt, ?_⟩, rfl⟩
        show discLevel y p.1 p.2.1 v - ((p.2.2 : ℕ) + 1) ∈ Icc (-(1 / 4) : ℝ) (1 / 4)
        rw [discLevel_eq_sum]
        constructor <;> linarith [hvl.1, hvl.2]
    · obtain ⟨p, -, hC⟩ := Finset.mem_biUnion.1 hC
      obtain ⟨C, hC₀, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨t, k, j⟩ := p
      let g : (Fin (d.1 + 1) → ℝ) →ᵃ[ℝ] ℝ :=
        (4 * s t k j) • ((∑ b, discWeight y t k b • LinearMap.proj (V t b) :
          (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ _ (((j : ℕ) : ℝ) + 1))
      refine ⟨g, fun q hq hqC => ?_⟩
      rw [hhull ⟨t, k, j⟩ C hC₀] at hqC
      obtain ⟨v, hv, hvq⟩ := hqC
      obtain ⟨hvs, hvl⟩ := (hF₀u ⟨t, k, j⟩).subset (mem_iUnion₂.2 ⟨C, hC₀, hv⟩)
      set o := discLevel y t k v - ((j : ℕ) + 1) with ho
      have hoI : o ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
        rw [ho, discLevel_eq_sum]
        constructor <;> linarith [hvl.1, hvl.2]
      have hso : s t k j * o ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
        rcases hs t k j with e | e <;> rw [e]
        · rwa [one_mul]
        · rw [neg_one_mul]
          exact hIcc o hoI
      obtain ⟨q', hq', he⟩ := (hlevel {s t k j * o} (singleton_subset_iff.2 hso) t ⟨v, hvs⟩ (c q)
        hvq).2 ⟨k, j, j.isLt, rfl⟩
      obtain rfl : q' = q := hc.injective he
      have hg : g (c q') = 4 * s t k j * o := by
        rw [← hvq]
        simp [g, ho, discLevel_eq_sum, placeMap_apply_label hy.label_injective, mul_comm]
      rw [hg, mul_assoc, show s t k j * o = q'.2 / 4 from (mem_singleton_iff.1 hq').symm]
      ring
  · -- the open band leaves the cut space
    have hset : {q : flatSet V y × ℝ | |q.2| < 1} = {q | q.2 / 4 ∈ {r : ℝ | |r| < 1 / 4}} := by
      ext q
      show |q.2| < 1 ↔ |q.2 / 4| < 1 / 4
      rw [habs, div_lt_div_iff_of_pos_right four_pos]
    have hin : ∀ t (v : stdSimplex ℝ (Fin 4)) (p : tetrahedraSpace d),
        placeMap V t v = (p : Fin (d.1 + 1) → ℝ) →
          (p ∈ c '' {q | q.2 / 4 ∈ {r : ℝ | |r| < 1 / 4}} ↔ v ∈ flatBand y t {r | |r| < 1 / 4}) :=
      hsym _ (fun r hr => Ioo_subset_Icc_self (abs_lt.1 hr)) fun r hr => by simpa using hr
    rw [hset]
    ext z
    simp only [cutComplement, mem_iUnion, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, v, hv⟩ := hpoint p
      exact ⟨t, v, fun hb => hp ((hin t v p hv).2 hb), hv⟩
    · rintro ⟨t, v, hv, rfl⟩
      exact ⟨⟨_, hplace t v⟩, fun hp => hv ((hin t v _ rfl).1 hp), rfl⟩
  · rw [← hplaced {r | |r| = 1 / 4} (fun r hr => abs_le.1 (le_of_eq hr)) fun r hr => by
      simpa using hr]
    congr 2
    ext q
    show |q.2| = 1 ↔ |q.2 / 4| = 1 / 4
    rw [habs, div_left_inj' four_ne_zero]

/-- **The band of a flat disc.**  A disc has sides, so it has such a band. -/
theorem exists_bandFamily_flat {w : ℕ} (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hy : IsLabelledNumbers V y) (hw : ∀ t, ∑ k : Fin 10, y (t, k) ≤ w)
    (hD : IsEssentialDisc (flatSet V y)) :
    ∃ c : flatSet V y × ℝ → tetrahedraSpace d,
      IsBandFamily (iteratedExp 3 ((tetraList d).length + d.1 + w + 10)) (flatSet V y) c ∧
      Subtype.val '' (c '' {p | |p.2| < 1})ᶜ = cutComplement V y ∧
      Subtype.val '' (c '' {p | |p.2| = 1}) = placedBand V y {r | |r| = 1 / 4} := by
  obtain ⟨f, hf, hrange, -⟩ := hD.1
  have hcpt : IsCompact (flatSet V y) := hrange ▸ isCompact_range hf.continuous
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (flatSet V y) :=
    (hf.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.contractibleSpace
  obtain ⟨ν, hν⟩ := exists_isEdgeSideChoice_of_simplyConnected hd hman hV hy hcpt
  obtain ⟨c, h1, h2, h3, -⟩ := exists_bandFamily_flat_of_sides hd hman hV hy hw hcpt hν
  exact ⟨c, h1, h2, h3⟩

end LowDimensionalTopology.Tower
