/-
Commutation of two adjacent columns for grid complexes with arbitrary weights of the cells.
-/
import Canon.Lemmas.Dowlin.WeightedComplex
import Canon.Lemmas.Grid.CommutationSigned
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Commutation with arbitrary weights of the cells

Let `w` give weights in a commutative ring to the cells of the toroidal grid of size `n`, and
let `w'` be `w` with the adjacent columns `i`, `j` exchanged (`Grid.swapWeight`).  No hypothesis on
the weights is needed for the identities of a commutation:

* the signed pentagon maps through the bottoms of any two rows `ra ≠ rb` anticommute with the
  counts of rectangles of `w` and `w'` (`Grid.weightedBoundary_comp_pentMap`,
  `Grid.weightedBoundary_comp_pentMap'`);
* both composites of the pentagon maps are `μ` plus the commutator of the count of rectangles
  with a hexagon map, where `μ` is the weight of the column `i` in the rows from `ra` to `rb`
  times that of the column `j` in the rows from `rb` to `ra` (`Grid.pentMap'_comp_pentMap`,
  `Grid.pentMap_comp_pentMap'`).

If `μ` is a unit the two weighted counts are therefore homotopy equivalent, in the sense of
anticommuting maps; the differentials need not square to zero.
-/

open Finset

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A]

/-! ### Exchange of two columns, changes of rings -/

/-- The weights with the columns `i` and `j` exchanged. -/
def swapWeight (i j : Fin n) (w : Fin n × Fin n → A) : Fin n × Fin n → A :=
  fun p => w (Equiv.swap i j p.1, p.2)

omit [CommRing A] in
@[simp]
theorem swapWeight_swapWeight (i j : Fin n) (w : Fin n × Fin n → A) :
    swapWeight i j (swapWeight i j w) = w := by
  funext p
  simp [swapWeight]

/-- The weight of a 2-chain for the exchanged weights is that of the exchanged 2-chain. -/
theorem cellWeight_swapWeight (i j : Fin n) (w : Fin n × Fin n → A) (C : Fin n × Fin n → ℤ) :
    cellWeight (swapWeight i j w) C = cellWeight w fun p => C (Equiv.swap i j p.1, p.2) := by
  refine Fintype.prod_equiv ((Equiv.swap i j).prodCongr (Equiv.refl _)) _ _ fun p => ?_
  simp [swapWeight, Prod.map]

/-- Opposite coefficients give the opposite count. -/
theorem rectCount_neg (S : SignAssignment n) (c : EmptyRectB n → A) :
    rectCount S (-c) = -rectCount S c := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp [rectCount_single]

variable (T : SignAssignment n) (w : Fin n × Fin n → A)

/-- The signed pentagon map through the bottom of the row `ra`, from the weights `w` to those
with the columns `i` and `j` exchanged. -/
noncomputable def pentMap (i j ra : Fin n) :
    (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A) :=
  rectCount T fun r => if PentCond j ra r.rect then
    -(sideSign j r.rect : A) * cellWeight w (pentChain j i ra r.rect) else 0

/-- The signed pentagon map of the opposite direction, through the bottom of the row `rb`. -/
noncomputable def pentMap' (i j rb : Fin n) :
    (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A) :=
  rectCount T fun r => if PentCond j rb r.rect then
    (sideSign j r.rect : A) * cellWeight w (pentChain i j rb r.rect) else 0

/-- The signed hexagon map of the rows `ra` and `rb`. -/
noncomputable def hexMap (i j ra rb : Fin n) :
    (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A) :=
  rectCount T fun r => if HexCond j ra rb r.rect then
    cellWeight w (hexChain i j ra rb r.rect) else 0

/-- The weight of the column `i` in the rows from `ra` to `rb` and of the column `j` in the rows
from `rb` to `ra`. -/
def hexWeight (i j ra rb : Fin n) : A :=
  cellWeight w (vAnnulus i j + colShift i j rb ra)

/-! ### The identities -/

variable {T w} {i j : Fin n}

/-- The weighted count of rectangles for exchanged weights counts exchanged 2-chains. -/
theorem weightedBoundary_swapWeight :
    weightedBoundary T (swapWeight i j w) =
      rectCount T fun r => cellWeight w (swapChain i j r.rect) := by
  unfold weightedBoundary
  simp only [cellWeight_swapWeight]
  rfl

/-- **The pentagon map anticommutes with the weighted counts of rectangles.** -/
theorem weightedBoundary_comp_pentMap (hij : (i : ℕ) + 1 = j) (ra : Fin n) :
    weightedBoundary T (swapWeight i j w) ∘ₗ pentMap T w i j ra +
      pentMap T w i j ra ∘ₗ weightedBoundary T w = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  rw [weightedBoundary_swapWeight]
  unfold pentMap weightedBoundary
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    LinearMap.zero_apply, rectCount_rectCount_single]
  refine Eq.trans ?_ (sum_pent_terms_signed T.sign (Or.inr ⟨T, rfl⟩) hij ra
    (fun C z => Finsupp.single z (-cellWeight w C)) x)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r₁ _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r₂ _ => ?_
  rw [cellWeight_add w (r₁.rect.chain_nonneg) (pentChain_nonneg j i ra r₂.rect),
    cellWeight_add w (pentChain_nonneg j i ra r₁.rect) (swapChain_nonneg i j r₂.rect)]
  split_ifs <;>
    simp only [smul_add, smul_zero, ← Finsupp.smul_single', Finsupp.smul_single, zsmul_eq_mul,
      ← Finsupp.single_add, mul_zero, zero_mul, add_zero, zero_add] <;>
    first
      | exact (Finsupp.single_zero _)
      | (congr 1; simp only [smul_eq_mul, Units.val_mul, Int.cast_mul]; ring)

/-- The pentagon map of the opposite direction is the opposite of the pentagon map of the
exchanged weights through the same row. -/
theorem pentMap'_eq_neg (hne : i ≠ j) (rb : Fin n) :
    pentMap' T w i j rb = -pentMap T (swapWeight i j w) i j rb := by
  have h : ∀ r : RectB n, cellWeight (swapWeight i j w) (pentChain j i rb r) =
      cellWeight w (pentChain i j rb r) := fun r => by
    rw [cellWeight_swapWeight]
    congr 1
    funext p
    exact pentChain_swap hne rb r p
  unfold pentMap' pentMap
  rw [← rectCount_neg]
  congr 1
  funext r
  simp only [Pi.neg_apply]
  split_ifs with hc
  · rw [h, neg_mul, neg_neg]
  · rw [neg_zero]

/-- **The pentagon map of the opposite direction anticommutes with the weighted counts of
rectangles.** -/
theorem weightedBoundary_comp_pentMap' (hij : (i : ℕ) + 1 = j) (rb : Fin n) :
    weightedBoundary T w ∘ₗ pentMap' T w i j rb +
      pentMap' T w i j rb ∘ₗ weightedBoundary T (swapWeight i j w) = 0 := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have h := weightedBoundary_comp_pentMap (T := T) (w := swapWeight i j w) hij rb
  rw [swapWeight_swapWeight] at h
  rw [pentMap'_eq_neg hne]
  refine LinearMap.ext fun v => ?_
  have hv := LinearMap.congr_fun h v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_neg,
    LinearMap.zero_apply] at hv ⊢
  rw [← neg_add, hv, neg_zero]

/-- **The hexagon homotopy.**  The composite of the pentagon maps through the bottoms of `ra` and
of `rb` is `μ` plus the commutator of the weighted count of rectangles with the hexagon map. -/
theorem pentMap'_comp_pentMap (hij : (i : ℕ) + 1 = j) {ra rb : Fin n} (hab : ra ≠ rb) :
    pentMap' T w i j rb ∘ₗ pentMap T w i j ra =
      hexWeight w i j ra rb • LinearMap.id + (weightedBoundary T w ∘ₗ hexMap T w i j ra rb +
        hexMap T w i j ra rb ∘ₗ weightedBoundary T w) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  unfold pentMap' pentMap hexMap weightedBoundary
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, rectCount_rectCount_single]
  have key := sum_hex_terms_signed T.sign (Or.inr ⟨T, rfl⟩) hij hab
    (fun C z => Finsupp.single z (cellWeight w C)) x
  simp only [smul_add, sum_add_distrib] at key
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, hexWeight]
  have hneg : ∀ (a b c s p : Equiv.Perm (Fin n) →₀ A),
      a + b + c = -s → p = -c → p = s + (b + a) := by
    intro a b c s p h hp
    have hc : c = -s - a - b := by rw [← h]; abel
    rw [hp, hc]
    abel
  refine (hneg _ _ _ _ _ key ?_).trans (congrArg _ (congrArg₂ (· + ·) ?_ ?_))
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun r₁ _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun r₂ _ => ?_
    rw [cellWeight_add w (pentChain_nonneg j i ra r₁.rect) (pentChain_nonneg i j rb r₂.rect)]
    split_ifs <;> simp_all only [and_self, and_false, false_and, smul_zero, neg_zero, mul_zero,
      zero_mul, Finsupp.single_zero, not_true_eq_false, Finsupp.smul_single, zsmul_eq_mul,
      ← Finsupp.single_neg]
    congr 1
    simp only [Units.val_mul, Int.cast_mul]
    ring
  · refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ => ?_
    split_ifs with h
    swap; · simp
    rw [cellWeight_add w (hexChain_nonneg hij ra rb _ h) r₂.rect.chain_nonneg,
      Finsupp.smul_single,
      zsmul_eq_mul]
  · refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ => ?_
    split_ifs with h
    swap; · simp
    rw [cellWeight_add w r₁.rect.chain_nonneg (hexChain_nonneg hij ra rb _ h),
      Finsupp.smul_single,
      zsmul_eq_mul]

/-- The hexagon weight of the exchanged weights, with the rows exchanged, is the same. -/
theorem hexWeight_swapWeight (hij : (i : ℕ) + 1 = j) {ra rb : Fin n} (hab : ra ≠ rb) :
    hexWeight (swapWeight i j w) i j rb ra = hexWeight w i j ra rb := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hv : ∀ q : Fin n × Fin n, vAnnulus i j q = if q.1 = i then 1 else 0 := fun q => by
    unfold vAnnulus
    simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff]
    split_ifs <;> omega
  rw [hexWeight, hexWeight, cellWeight_swapWeight]
  congr 1
  funext p
  have hcomp := arcInd_compl hab p.2
  simp only [Pi.add_apply, hv, colShift]
  by_cases h1 : p.1 = i
  · simp only [h1, Equiv.swap_apply_left, if_true, if_neg hne, if_neg hne.symm]
    linarith
  · by_cases h2 : p.1 = j
    · simp only [h2, Equiv.swap_apply_right, if_true, if_neg hne, if_neg hne.symm]
      linarith
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h1, if_neg h2]
      ring

/-- **The hexagon homotopy on the exchanged weights.** -/
theorem pentMap_comp_pentMap' (hij : (i : ℕ) + 1 = j) {ra rb : Fin n} (hab : ra ≠ rb) :
    pentMap T w i j ra ∘ₗ pentMap' T w i j rb =
      hexWeight w i j ra rb • LinearMap.id +
        (weightedBoundary T (swapWeight i j w) ∘ₗ hexMap T (swapWeight i j w) i j rb ra +
          hexMap T (swapWeight i j w) i j rb ra ∘ₗ weightedBoundary T (swapWeight i j w)) := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  rw [← hexWeight_swapWeight hij hab, ← pentMap'_comp_pentMap hij hab.symm, pentMap'_eq_neg hne,
    pentMap'_eq_neg hne, swapWeight_swapWeight, LinearMap.neg_comp, LinearMap.comp_neg]

end Grid
