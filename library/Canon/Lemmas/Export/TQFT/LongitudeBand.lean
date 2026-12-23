/-
Vertical bands round the holes of the standard handlebodies, and their sliding along the heights.
-/
import Canon.Export.TQFT.HoleLongitude
import Canon.Lemmas.Skein.BandFamilyUnion
import Canon.Lemmas.Skein.Functoriality

/-!
# Sliding a longitude along the heights

A round vertical band about a hole can be moved to any other heights of its slab, and keeps clear
of a link which stays below both of its ends.

## Main results

* `Export.LongitudeBand.exists_rim`: the band at given heights is a framed link.
* `Export.LongitudeBand.isotopicB_of_rim`: two bands above one link give isotopic unions.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace Export.LongitudeBand

variable {genera : List ℕ} (k : Fin genera.length) (j : Fin (genera.get k))

/-- A height of the `k`-th slab, from a number. -/
def slabHeight (x : ℝ) : ℝ := 2 * (k : ℕ) + 1 / 2 + Real.pi⁻¹ * Real.arctan x

/-- The number of a height of the `k`-th slab. -/
def slabTan (z : ℝ) : ℝ := Real.tan (Real.pi * (z - (2 * (k : ℕ) + 1 / 2)))

theorem slabHeight_mem (x : ℝ) :
    slabHeight k x ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := by
  have hl : -(1 / 2 : ℝ) < Real.pi⁻¹ * Real.arctan x := by
    rw [inv_mul_eq_div, lt_div_iff₀ Real.pi_pos]
    linarith [Real.neg_pi_div_two_lt_arctan x]
  have hu : Real.pi⁻¹ * Real.arctan x < 1 / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two x]
  unfold slabHeight
  constructor <;> linarith

theorem strictMono_slabHeight : StrictMono (slabHeight k) := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (inv_pos.2 Real.pi_pos)) _

theorem slabHeight_slabTan {z : ℝ} (hz : z ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1)) :
    slabHeight k (slabTan k z) = z := by
  have h := Real.pi_pos
  rw [slabHeight, slabTan, Real.arctan_tan (by nlinarith [hz.1]) (by nlinarith [hz.2])]
  field_simp
  ring

theorem slabTan_lt {z z' : ℝ} (hz : z ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1))
    (hz' : z' ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1)) (h : z < z') :
    slabTan k z < slabTan k z' := by
  rwa [← (strictMono_slabHeight k).lt_iff_lt, slabHeight_slabTan k hz, slabHeight_slabTan k hz']

/-- The round band of radius `5/4` about the hole between two heights. -/
def rim (lo hi : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 ∈ Icc lo hi ∧ ‖(⟨p 0, p 1⟩ : ℂ) - 3 * ((j : ℕ) + 1)‖ = 5 / 4}

/-- A parametrisation of the band, from the numbers of the middle and of the width. -/
def bandMap (A B : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (3 * ((j : ℕ) + 1) + 5 / 4 * Real.cos (2 * Real.pi * p.1)) • EuclideanSpace.single 0 1 +
    (5 / 4 * Real.sin (2 * Real.pi * p.1)) • EuclideanSpace.single 1 1 +
    slabHeight k (A + B * p.2) • EuclideanSpace.single 2 1

theorem bandMap_two (A B : ℝ) (p : ℝ × ℝ) :
    bandMap k j A B p 2 = slabHeight k (A + B * p.2) := by
  simp [bandMap]

theorem spacePlaneCoord_bandMap (A B : ℝ) (p : ℝ × ℝ) :
    spacePlaneCoord (bandMap k j A B p) =
      3 * ((j : ℕ) + 1) + ((5 / 4 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * p.1) := by
  apply Complex.ext <;>
    simp [spacePlaneCoord, bandMap, Circle.coe_exp, Complex.exp_re, Complex.exp_im]

theorem bandMap_mem (A B : ℝ) (p : ℝ × ℝ) : bandMap k j A B p ∈ standardHandlebodies genera := by
  refine ⟨k, by rw [bandMap_two]; exact slabHeight_mem k _, ?_, fun i => ?_⟩
  · rw [spacePlaneCoord_bandMap]
    refine (norm_add_le _ _).trans_lt ?_
    have hj : ((j : ℕ) : ℝ) + 1 ≤ (genera.get k : ℕ) := by exact_mod_cast j.2
    rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real,
      show ((j : ℕ) : ℂ) + 1 = (((j : ℕ) + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast,
      Nat.cast_succ, show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(5 / 4 : ℝ)‖ = 5 / 4 by norm_num]
    linarith
  · rw [spacePlaneCoord_bandMap]
    rcases eq_or_ne i j with rfl | hi
    · rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, Complex.norm_real]
      norm_num
    · have h0 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 :=
        sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne hi)
      have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
        have := (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
        push_cast at this
        exact this
      have h2 := norm_sub_norm_le (3 * (((i : ℕ) : ℂ) + 1) - 3 * (((j : ℕ) : ℂ) + 1))
        (((5 / 4 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * p.1))
      have h3 : ‖3 * (((i : ℕ) : ℂ) + 1) - 3 * (((j : ℕ) : ℂ) + 1)‖ =
          3 * |((i : ℕ) : ℝ) - (j : ℕ)| := by
        rw [show 3 * (((i : ℕ) : ℂ) + 1) - 3 * (((j : ℕ) : ℂ) + 1) =
          ((3 * (((i : ℕ) : ℝ) - (j : ℕ)) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      rw [h3, norm_mul, Circle.norm_coe, Complex.norm_real] at h2
      rw [show (3 * ((j : ℕ) + 1) : ℂ) + ((5 / 4 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * p.1) -
          3 * (((i : ℕ) : ℂ) + 1) = -(3 * (((i : ℕ) : ℂ) + 1) - 3 * (((j : ℕ) : ℂ) + 1) -
            ((5 / 4 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * p.1)) by ring, norm_neg]
      norm_num at h2 ⊢
      linarith

theorem contDiff_bandMap :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => bandMap k j q.1 q.2.1 q.2.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => slabHeight k (q.1 + q.2.1 * q.2.2.2) := by
    unfold slabHeight
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
      (f := fun q : ℝ × ℝ × ℝ × ℝ => q.1 + q.2.1 * q.2.2.2) (by fun_prop)))
  unfold bandMap
  refine ((ContDiff.smul (𝕜' := ℝ) (F := EuclideanSpace ℝ (Fin 3)) ?_ contDiff_const).add
    (ContDiff.smul (𝕜' := ℝ) (F := EuclideanSpace ℝ (Fin 3)) ?_ contDiff_const)).add
    (h.smul contDiff_const)
  · fun_prop
  · fun_prop

theorem injective_fderiv_bandMap {A B : ℝ} (hB : B ≠ 0) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (bandMap k j A B) p) := by
  have hπ := Real.pi_ne_zero
  have hd : HasFDerivAt (bandMap k j A B) _ p :=
    ((((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * Real.pi)).cos).const_mul
        (5 / 4 : ℝ)).const_add (3 * ((j : ℕ) + 1) : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      (((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * Real.pi)).sin).const_mul
        (5 / 4 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) |>.add
      ((((((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul B).const_add A).arctan).const_mul
        Real.pi⁻¹ |>.const_add (2 * ((k : ℕ) : ℝ) + 1 / 2)).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  rw [hd.fderiv, injective_iff_map_eq_zero]
  rintro ⟨u, v⟩ huv
  have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) huv
  have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) huv
  have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) huv
  simp [hB, hπ] at e0 e1 e2
  have hv : v = 0 := by
    rcases e2 with h0 | h0
    · exfalso
      nlinarith [sq_nonneg (A + B * p.2)]
    · exact h0
  have hu : u = 0 := by
    by_contra hu
    have hs : Real.sin (2 * Real.pi * p.1) = 0 := e0.resolve_right hu
    have hc : Real.cos (2 * Real.pi * p.1) = 0 := e1.resolve_right hu
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * p.1)
    rw [hs, hc] at this
    norm_num at this
  rw [hu, hv]
  rfl

theorem isBandFamily_bandMap (A : ℝ) {B : ℝ} (hB : 0 < B) :
    IsBandFamily (𝓡 3) fun _ : Fin 1 => bandMap k j A B := by
  refine ⟨fun _ => ?_, fun _ s t => ?_, fun _ s t _ => ?_,
    fun i i' s t s' t' _ _ e => ⟨Subsingleton.elim i i', ?_⟩,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · exact ((contDiff_bandMap k j).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).contMDiff
  · simp only [bandMap, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [mfderiv_eq_fderiv]
    exact injective_fderiv_bandMap k j hB.ne' (s, t)
  · have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e
    have ez := congrArg spacePlaneCoord e
    simp only [bandMap_two] at e2
    rw [spacePlaneCoord_bandMap, spacePlaneCoord_bandMap, add_right_inj,
      mul_right_inj' (by norm_num)] at ez
    refine ⟨mul_left_cancel₀ hB.ne' (add_left_cancel ((strictMono_slabHeight k).injective e2)), ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext ez).symm
    exact ⟨m, mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) (by rw [hm]; ring)⟩

theorem bandSet_bandMap (A : ℝ) {B : ℝ} (hB : 0 < B) :
    bandSet (fun _ : Fin 1 => bandMap k j A B) =
      rim k j (slabHeight k (A - B)) (slabHeight k (A + B)) := by
  ext q
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    refine ⟨?_, ?_⟩
    · rw [bandMap_two]
      exact ⟨(strictMono_slabHeight k).monotone (by nlinarith),
        (strictMono_slabHeight k).monotone (by nlinarith)⟩
    · show ‖spacePlaneCoord _ - _‖ = _
      rw [spacePlaneCoord_bandMap, add_sub_cancel_left, norm_mul, Circle.norm_coe,
        Complex.norm_real]
      norm_num
  · rintro ⟨hq, hn⟩
    change ‖spacePlaneCoord q - _‖ = 5 / 4 at hn
    have hslab : q 2 ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) :=
      ⟨(slabHeight_mem k _).1.trans_le hq.1, hq.2.trans_lt (slabHeight_mem k _).2⟩
    have hx : A + B * ((slabTan k (q 2) - A) / B) = slabTan k (q 2) := by field_simp; ring
    have hm := slabHeight_slabTan k hslab
    have h1 : A - B ≤ slabTan k (q 2) := (strictMono_slabHeight k).le_iff_le.1 (hm.symm ▸ hq.1)
    have h2 : slabTan k (q 2) ≤ A + B := (strictMono_slabHeight k).le_iff_le.1 (hm.symm ▸ hq.2)
    obtain ⟨s, hs⟩ := Circle.exists_exp_two_pi_mul
      ⟨(spacePlaneCoord q - 3 * ((j : ℕ) + 1)) / ((5 / 4 : ℝ) : ℂ), by
        simp [Submonoid.unitSphere, hn]⟩
    refine ⟨0, s, (slabTan k (q 2) - A) / B, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hB, div_le_one hB, abs_le]
      constructor <;> linarith
    have e2 : bandMap k j A B (s, (slabTan k (q 2) - A) / B) 2 = q 2 := by
      rw [bandMap_two, hx, hm]
    have ez : spacePlaneCoord (bandMap k j A B (s, (slabTan k (q 2) - A) / B)) =
        spacePlaneCoord q := by
      have hs' := congrArg (fun z : Circle => (z : ℂ)) hs
      simp only at hs'
      rw [spacePlaneCoord_bandMap, hs', mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
    ext i
    fin_cases i
    · exact congrArg Complex.re ez
    · exact congrArg Complex.im ez
    · exact e2

/-- The band between two heights of the slab is a framed link of the handlebodies. -/
theorem exists_rim {lo hi : ℝ} (hlo : 2 * (k : ℕ) < lo) (hlt : lo < hi)
    (hhi : hi < 2 * (k : ℕ) + 1) :
    ∃ C : FramedLink (𝓡 3) (standardHandlebodies genera),
      Subtype.val '' (C : Set (standardHandlebodies genera)) = rim k j lo hi := by
  have h0 : lo ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := ⟨hlo, hlt.trans hhi⟩
  have h1 : hi ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := ⟨hlo.trans hlt, hhi⟩
  have hB : 0 < (slabTan k hi - slabTan k lo) / 2 := by linarith [slabTan_lt k h0 h1 hlt]
  obtain ⟨C, hC⟩ := FramedLink.exists_of_forall_mem_opens
    (isBandFamily_bandMap k j ((slabTan k hi + slabTan k lo) / 2) hB)
    (fun _ p => bandMap_mem k j _ _ p)
  refine ⟨C, ?_⟩
  rw [hC, bandSet_bandMap k j _ hB]
  congr 1
  · convert slabHeight_slabTan k h0 using 2; ring
  · convert slabHeight_slabTan k h1 using 2; ring

/-- Two bands above one link give isotopic unions with it. -/
theorem isotopicB_of_rim {L W₀ W₁ : FramedLink (𝓡 3) (standardHandlebodies genera)}
    {lo₀ hi₀ lo₁ hi₁ : ℝ} (hlo₀ : 2 * (k : ℕ) < lo₀) (hlt₀ : lo₀ < hi₀)
    (hhi₀ : hi₀ < 2 * (k : ℕ) + 1) (hlo₁ : 2 * (k : ℕ) < lo₁) (hlt₁ : lo₁ < hi₁)
    (hhi₁ : hi₁ < 2 * (k : ℕ) + 1)
    (hL : ∀ x ∈ L, (x : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) →
      (x : EuclideanSpace ℝ (Fin 3)) 2 < lo₀ ∧ (x : EuclideanSpace ℝ (Fin 3)) 2 < lo₁)
    (hW₀ : Subtype.val '' (W₀ : Set (standardHandlebodies genera)) =
      Subtype.val '' (L : Set (standardHandlebodies genera)) ∪ rim k j lo₀ hi₀)
    (hW₁ : Subtype.val '' (W₁ : Set (standardHandlebodies genera)) =
      Subtype.val '' (L : Set (standardHandlebodies genera)) ∪ rim k j lo₁ hi₁) :
    W₀.IsotopicB W₁ := by
  have m0 : lo₀ ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := ⟨hlo₀, hlt₀.trans hhi₀⟩
  have n0 : hi₀ ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := ⟨hlo₀.trans hlt₀, hhi₀⟩
  have m1 : lo₁ ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := ⟨hlo₁, hlt₁.trans hhi₁⟩
  have n1 : hi₁ ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := ⟨hlo₁.trans hlt₁, hhi₁⟩
  set a₀ := slabTan k lo₀ with ha₀
  set b₀ := slabTan k hi₀ with hb₀
  set a₁ := slabTan k lo₁ with ha₁
  set b₁ := slabTan k hi₁ with hb₁
  have g0 : a₀ < b₀ := slabTan_lt k m0 n0 hlt₀
  have g1 : a₁ < b₁ := slabTan_lt k m1 n1 hlt₁
  let A : ℝ → ℝ := fun u => (1 - u) * ((b₀ + a₀) / 2) + u * ((b₁ + a₁) / 2)
  let B : ℝ → ℝ := fun u => (1 - u) * ((b₀ - a₀) / 2) + u * ((b₁ - a₁) / 2)
  have hB : ∀ u ∈ Icc (0 : ℝ) 1, 0 < B u := fun u hu => by
    simp only [B]
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · linarith
    · nlinarith [hu.2]
  obtain ⟨n, c, hc, hcU, hLc⟩ := FramedLink.exists_bands_subtype_val L
  have hG₁ : IsBandDeformation (𝓡 3) fun _ : ℝ => c :=
    ⟨fun i => contMDiff_bands_const hc i, fun _ _ => hc⟩
  have hG₂ : IsBandDeformation (𝓡 3) fun (u : ℝ) (_ : Fin 1) => bandMap k j (A u) (B u) :=
    ⟨fun _ => ((contDiff_bandMap k j).comp (f := fun q : ℝ × ℝ × ℝ => (A q.1, B q.1, q.2))
      (by fun_prop)).contMDiff, fun u hu => isBandFamily_bandMap k j _ (hB u hu)⟩
  have hG := hG₁.append hG₂ fun u hu => by
    rw [← hLc, bandSet_bandMap k j _ (hB u hu), Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨hq, -⟩
    obtain ⟨e0, e1⟩ := hL x hx
      ⟨(slabHeight_mem k _).1.trans_le hq.1, hq.2.trans_lt (slabHeight_mem k _).2⟩
    have hmin : min a₀ a₁ ≤ A u - B u := by
      simp only [A, B]
      nlinarith [min_le_left a₀ a₁, min_le_right a₀ a₁, hu.1, hu.2]
    have := ((strictMono_slabHeight k).monotone hmin).trans hq.1
    rcases le_total a₀ a₁ with h | h
    · rw [min_eq_left h, ha₀, slabHeight_slabTan k m0] at this
      linarith
    · rw [min_eq_right h, ha₁, slabHeight_slabTan k m1] at this
      linarith
  refine (hG.bandIsotopic_opens (fun u i p => ?_) ?_ ?_).isotopic
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hcU i p
    | right i => rw [Fin.append_right]; exact bandMap_mem k j _ _ p
  · rw [hW₀, bandSet_append, bandSet_bandMap k j _ (hB 0 ⟨le_rfl, zero_le_one⟩), ← hLc]
    simp only [A, B]
    rw [← slabHeight_slabTan k m0, ← slabHeight_slabTan k n0, ← ha₀, ← hb₀]
    congr 2 <;> ring_nf
  · rw [hW₁, bandSet_append, bandSet_bandMap k j _ (hB 1 ⟨zero_le_one, le_rfl⟩), ← hLc]
    simp only [A, B]
    rw [← slabHeight_slabTan k m1, ← slabHeight_slabTan k n1, ← ha₁, ← hb₁]
    congr 2 <;> ring_nf

end Export.LongitudeBand

end
