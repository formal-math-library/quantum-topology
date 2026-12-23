/-
The boundary of a convolution of counts.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CountMaps
import Canon.Lemmas.BorderedFloer.ModuleCategory.SplitSum

/-!
# The boundary is a derivation for convolution

The differentiated and the multiplied levels of a convolution lie in one of its two factors, so the
boundary of a convolution of two families of counts is the sum of the two convolutions with the
boundary of one factor, at every sequence.  In particular the boundary of a convolution vanishes at
a sequence as soon as the boundaries of the factors vanish at its pieces, and no module for the
structure in the middle is needed.

## Main results

* `BorderedFloer.countBoundary_constantCurves`: the boundary of the constant curves.
* `BorderedFloer.countBoundary_add`: additivity.
* `BorderedFloer.countBoundary_chordConvolution`: the Leibniz rule.
-/

open Finset FurtherNotions

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The differentiated levels are additive. -/
theorem chordDiffTerms_add : ∀ (s : Finset (Fin (2 * k)))
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (F G : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
    chordDiffTerms Z s ρs (fun t => F t + G t) =
      chordDiffTerms Z s ρs F + chordDiffTerms Z s ρs G
  | s, [], F, G => by simp [chordDiffTerms]
  | s, ρ :: ρs, F, G => by
    simp only [chordDiffTerms, mul_add, Finset.sum_add_distrib,
      chordDiffTerms_add (pairsAfter Z s ρ) ρs]
    ring

/-- The differentiated levels of a combination. -/
theorem chordDiffTerms_sum {ι : Type*} (I : Finset ι) (c : ι → ZMod 2) :
    ∀ (s : Finset (Fin (2 * k))) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (F : ι → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
      chordDiffTerms Z s ρs (fun t => ∑ i ∈ I, c i * F i t) =
        ∑ i ∈ I, c i * chordDiffTerms Z s ρs (F i)
  | s, [], F => by simp [chordDiffTerms]
  | s, ρ :: ρs, F => by
    simp only [chordDiffTerms, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
      chordDiffTerms_sum I c (pairsAfter Z s ρ) ρs]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]

/-- The multiplied levels are additive. -/
theorem chordMergeTerms_add : ∀ (s : Finset (Fin (2 * k)))
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (F G : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
    chordMergeTerms Z s ρs (fun t => F t + G t) =
      chordMergeTerms Z s ρs F + chordMergeTerms Z s ρs G
  | s, [], F, G => by simp [chordMergeTerms]
  | s, [ρ], F, G => by simp [chordMergeTerms]
  | s, ρ :: σ :: ρs, F, G => by
    simp only [chordMergeTerms, mul_add, Finset.sum_add_distrib,
      chordMergeTerms_add (pairsAfter Z s ρ) (σ :: ρs)]
    ring

/-- The multiplied levels of a combination. -/
theorem chordMergeTerms_sum {ι : Type*} (I : Finset ι) (c : ι → ZMod 2) :
    ∀ (s : Finset (Fin (2 * k))) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (F : ι → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
      chordMergeTerms Z s ρs (fun t => ∑ i ∈ I, c i * F i t) =
        ∑ i ∈ I, c i * chordMergeTerms Z s ρs (F i)
  | s, [], F => by simp [chordMergeTerms]
  | s, [ρ], F => by simp [chordMergeTerms]
  | s, ρ :: σ :: ρs, F => by
    simp only [chordMergeTerms, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
      chordMergeTerms_sum I c (pairsAfter Z s ρ) (σ :: ρs)]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]

variable {Y : Type*} [Fintype Y]

/-- The sum over the splittings of products of two families of functions. -/
def splitProduct (f g : Y → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ZMod 2 :=
  ∑ y, ∑ j ∈ range (ρs.length + 1), f y (ρs.take j) * g y (ρs.drop j)

/-- One set at a time. -/
theorem splitProduct_cons (f g : Y → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    splitProduct f g (ρ :: ρs) =
      (∑ y, f y [] * g y (ρ :: ρs)) + splitProduct (fun y t => f y (ρ :: t)) g ρs := by
  simp only [splitProduct, List.length_cons, Finset.sum_range_succ' (n := ρs.length + 1),
    List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
    Finset.sum_add_distrib]
  rw [add_comm]

/-- The product is additive in the first family. -/
theorem splitProduct_add (f f' g : Y → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    splitProduct (fun y t => f y t + f' y t) g ρs = splitProduct f g ρs + splitProduct f' g ρs := by
  simp only [splitProduct, add_mul, Finset.sum_add_distrib]

/-- The product of a combination of first families. -/
theorem splitProduct_sum {ι : Type*} (I : Finset ι) (c : ι → ZMod 2)
    (f : ι → Y → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (g : Y → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    splitProduct (fun y t => ∑ i ∈ I, c i * f i y t) g ρs =
      ∑ i ∈ I, c i * splitProduct (f i) g ρs := by
  simp only [splitProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := I)]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

variable {t : Y → Finset (Fin (2 * k))}

/-- **Differentiated levels of a product** lie in one of the factors. -/
theorem chordDiffTerms_splitProduct
    (g : Y → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    ∀ (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (s : Finset (Fin (2 * k)))
      (f : Y → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
      (∀ y r, f y r ≠ 0 → occupiedAfter Z s r = t y) →
      chordDiffTerms Z s ρs (splitProduct f g) =
        splitProduct (fun y r => chordDiffTerms Z s r (f y)) g ρs +
          splitProduct f (fun y r => chordDiffTerms Z (t y) r (g y)) ρs
  | [], s, f, _ => by simp [splitProduct, chordDiffTerms]
  | ρ :: ρs, s, f, hf => by
    have h0 : ∀ y, f y [] ≠ 0 → t y = s := fun y h => (hf y [] h).symm
    have hs : ∀ y, f y [] * chordDiffTerms Z (t y) (ρ :: ρs) (g y) =
        f y [] * chordDiffTerms Z s (ρ :: ρs) (g y) := fun y => by
      by_cases h : f y [] = 0
      · simp [h]
      · rw [h0 y h]
    rw [splitProduct_cons, splitProduct_cons]
    simp only [hs]
    simp only [chordDiffTerms, zero_mul, Finset.sum_const_zero, zero_add, splitProduct_cons,
      splitProduct_add, splitProduct_sum, chordDiffTerms_add, chordDiffTerms_sum, mul_add,
      Finset.sum_add_distrib]
    rw [chordDiffTerms_splitProduct g ρs (pairsAfter Z s ρ) (fun y r => f y (ρ :: r))
      fun y r h => hf y (ρ :: r) h]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
    ring

/-- **Multiplied levels of a product** lie in one of the factors. -/
theorem chordMergeTerms_splitProduct
    (g : Y → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    ∀ (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (s : Finset (Fin (2 * k)))
      (f : Y → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
      (∀ y r, f y r ≠ 0 → occupiedAfter Z s r = t y) →
      chordMergeTerms Z s ρs (splitProduct f g) =
        splitProduct (fun y r => chordMergeTerms Z s r (f y)) g ρs +
          splitProduct f (fun y r => chordMergeTerms Z (t y) r (g y)) ρs
  | [], s, f, _ => by simp [splitProduct, chordMergeTerms]
  | [ρ], s, f, _ => by simp [splitProduct, chordMergeTerms, Finset.sum_range_succ]
  | ρ :: σ :: ρs, s, f, hf => by
    have h0 : ∀ y, f y [] ≠ 0 → t y = s := fun y h => (hf y [] h).symm
    have hs : ∀ y, f y [] * chordMergeTerms Z (t y) (ρ :: σ :: ρs) (g y) =
        f y [] * chordMergeTerms Z s (ρ :: σ :: ρs) (g y) := fun y => by
      by_cases h : f y [] = 0
      · simp [h]
      · rw [h0 y h]
    have hone : ∀ y, chordMergeTerms Z s [ρ] (f y) = 0 := fun y => by simp [chordMergeTerms]
    have hrec : ∀ y, chordMergeTerms Z (pairsAfter Z s ρ) [] (fun r => f y (ρ :: r)) = 0 :=
      fun y => by simp [chordMergeTerms]
    have ih := chordMergeTerms_splitProduct g (σ :: ρs) (pairsAfter Z s ρ)
      (fun y r => f y (ρ :: r)) fun y r h => hf y (ρ :: r) h
    rw [splitProduct_cons (fun y r => chordMergeTerms Z (pairsAfter Z s ρ) r
      fun r' => f y (ρ :: r'))] at ih
    simp only [hrec, zero_mul, Finset.sum_const_zero, zero_add] at ih
    rw [splitProduct_cons, splitProduct_cons,
      splitProduct_cons f fun y r => chordMergeTerms Z (t y) r (g y)]
    simp only [hs]
    simp only [show ∀ y, chordMergeTerms Z s [] (f y) = 0 from fun y => by simp [chordMergeTerms],
      hone, zero_mul, Finset.sum_const_zero, zero_add]
    simp only [chordMergeTerms, splitProduct_add, splitProduct_sum]
    rw [show (fun r => splitProduct f g (ρ :: r)) = fun r =>
        (∑ y, f y [] * g y (ρ :: r)) + splitProduct (fun y r' => f y (ρ :: r')) g r from
      funext fun r => splitProduct_cons f g ρ r, chordMergeTerms_add, chordMergeTerms_sum, ih]
    simp only [splitProduct_cons, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
    ring

variable {H H' H'' : AnalyticBorderedDiagram Z} {J : H.StructureFamily} {J' : H'.StructureFamily}
  {K : H''.StructureFamily}

/-- The convolution is the product of the families of maps. -/
theorem chordConvolution_eq_splitSum {G G' G'' : Type*} [Fintype G'] [Finite G'']
    (F : G → G' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (F' : G' → G'' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) (x : G) (z : G'')
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    chordConvolution F F' x z ρs =
      splitSum (fun r => matrixRows fun a b => F a b r) (fun r => matrixRows fun a b => F' a b r)
        ρs x z := by
  simp only [chordConvolution, splitSum_apply, matrixRows_apply]
  exact Finset.sum_comm

/-- Convolution is associative. -/
theorem chordConvolution_assoc {G G' G'' G''' : Type*} [Fintype G'] [Fintype G''] [Finite G''']
    (F : G → G' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (F' : G' → G'' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (F'' : G'' → G''' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) (x : G) (z : G''')
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    chordConvolution (chordConvolution F F') F'' x z ρs =
      chordConvolution F (chordConvolution F' F'') x z ρs := by
  set f := fun r => matrixRows fun a b => F a b r
  set g := fun r => matrixRows fun a b => F' a b r
  set h := fun r => matrixRows fun a b => F'' a b r
  have h₁ : (fun r => matrixRows fun a b => chordConvolution F F' a b r) = splitSum f g :=
    funext fun r => funext fun a => Finsupp.ext fun b => chordConvolution_eq_splitSum F F' a b r
  have h₂ : (fun r => matrixRows fun a b => chordConvolution F' F'' a b r) = splitSum g h :=
    funext fun r => funext fun a => Finsupp.ext fun b => chordConvolution_eq_splitSum F' F'' a b r
  rw [chordConvolution_eq_splitSum, chordConvolution_eq_splitSum, h₁, h₂, splitSum_assoc]

/-- **The Leibniz rule** at every sequence. -/
theorem countBoundary_chordConvolution [Fintype H.Generator] [Fintype H'.Generator]
    [Fintype H''.Generator]
    {F : H.Generator → H''.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : RespectsPairs Z H.occupied H''.occupied F)
    (G : H''.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (x : H.Generator) (z : H'.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    countBoundary J J' (chordConvolution F G) x z ρs =
      chordConvolution (countBoundary J K F) G x z ρs +
        chordConvolution F (countBoundary K J' G) x z ρs := by
  have hd : chordDiffTerms Z (H.occupied x) ρs (chordConvolution F G x z) = _ :=
    chordDiffTerms_splitProduct (fun y => G y z) ρs (H.occupied x) (F x) (hF x)
  have hm : chordMergeTerms Z (H.occupied x) ρs (chordConvolution F G x z) = _ :=
    chordMergeTerms_splitProduct (fun y => G y z) ρs (H.occupied x) (F x) (hF x)
  rw [countBoundary, hd, hm, chordConvolution_assoc,
    ← chordConvolution_assoc (H.curveCount J)]
  have hk := chordConvolution_assoc F (H''.curveCount K) G x z ρs
  simp only [chordConvolution, countBoundary, splitProduct, mul_add, add_mul,
    Finset.sum_add_distrib] at hk ⊢
  grind

/-- The boundary is additive. -/
theorem countBoundary_add [Fintype H.Generator] [Fintype H'.Generator]
    (F G : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (x : H.Generator) (z : H'.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    countBoundary J J' (fun a b r => F a b r + G a b r) x z ρs =
      countBoundary J J' F x z ρs + countBoundary J J' G x z ρs := by
  simp only [countBoundary, chordConvolution, chordDiffTerms_add, chordMergeTerms_add, add_mul,
    mul_add, Finset.sum_add_distrib]
  ring

/-- **The boundary of the constant curves** is the sum of the two counts. -/
theorem countBoundary_constantCurves [Fintype H.Generator] (J J' : H.StructureFamily)
    (x z : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    countBoundary J J' constantCurves x z ρs =
      H.curveCount J' x z ρs + H.curveCount J x z ρs := by
  classical
  have hd : ∀ (r : List (Finset (Fin (4 * k) × Fin (4 * k)))) (s : Finset (Fin (2 * k)))
      (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2), (∀ ρ t, F (ρ :: t) = 0) →
      chordDiffTerms Z s r F = 0 ∧ chordMergeTerms Z s r F = 0 := by
    intro r
    induction r with
    | nil => exact fun s F _ => by simp [chordDiffTerms, chordMergeTerms]
    | cons ρ r ih =>
      intro s F hF
      obtain ⟨h1, h2⟩ := ih (pairsAfter Z s ρ) (fun t => F (ρ :: t)) fun σ t => hF _ _
      simp only [hF] at h1 h2
      refine ⟨by simp [chordDiffTerms, hF, h1], ?_⟩
      rcases r with _ | ⟨σ, r⟩
      · simp [chordMergeTerms]
      · simp [chordMergeTerms, hF, h2]
  obtain ⟨h1, h2⟩ := hd ρs (H.occupied x) (constantCurves x z) fun ρ t => by simp [constantCurves]
  rw [countBoundary, h1, h2, add_zero, add_zero]
  congr 1
  · simp only [chordConvolution, constantCurves, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp),
      Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      rw [if_neg]
      rintro ⟨-, he⟩
      have := congrArg List.length he
      simp only [List.length_take, List.length_nil, Finset.mem_range] at this hj
      omega
    · simp
  · simp only [chordConvolution, constantCurves, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single z (fun y _ hy => by simp [hy]) (by simp),
      Finset.sum_eq_single ρs.length]
    · simp
    · intro j hj hj0
      rw [if_neg]
      rintro ⟨-, he⟩
      rw [List.drop_eq_nil_iff] at he
      simp only [Finset.mem_range] at hj
      omega
    · simp

end BorderedFloer
