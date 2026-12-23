import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Cluster.FiniteType.FramePolygon
import Canon.Lemmas.Cluster.FiniteType.RankTwoStrand

/-!
# The rank two periods of coefficients and exchange matrices

The mutation of a coefficient tuple in a semifield, together with the exchange matrix, at the
two sides of the polygon of two labels `k` and `l` with `-(b_kl b_lk) ≤ 3`: the two sides end
at the same tuple and matrix, up to the exchange of `k` and `l` in type `A₂`.

## Main declarations

* `Cluster.coeffStep`: one mutation of a coefficient tuple and an exchange matrix.
* `Cluster.coeffStep_polygon`: the two sides of the polygon have the same end.
-/

namespace Cluster

open ClusterAlgebra

variable {ι P : Type*} [DecidableEq ι] [CoefficientSemifield P]

/-- One mutation of a coefficient tuple and an exchange matrix. -/
def coeffStep (p : (ι → P) × Matrix ι ι ℤ) (k : ι) : (ι → P) × Matrix ι ι ℤ :=
  (fun j => if j = k then (p.1 k)⁻¹
    else p.1 j * p.1 k ^ max (p.2 k j) 0 * (p.1 k + 1) ^ (-p.2 k j),
    matrixMutation id p.2 k)

/-- The correction term of a matrix mutation by positive parts. -/
private theorem half_correction (x y : ℤ) :
    (|x| * y + x * |y|) / 2 = max x 0 * y + x * max (-y) 0 := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp [abs_of_nonneg, abs_of_nonpos, hx, hy] <;> omega

/-- Away from the row and column `k` mutation adds the correction term to the entries. -/
private theorem mutation_off {B : Matrix ι ι ℤ} {i j k : ι} (hi : i ≠ k) (hj : j ≠ k) :
    matrixMutation id B k i j =
      B i j + (max (B i k) 0 * B k j + B i k * max (-B k j) 0) := by
  simp [matrixMutation, hi, hj, half_correction]

/-- What a strand records of a coefficient tuple and a matrix at two labels. -/
private def HasPair (s : Strand P) (p : (ι → P) × Matrix ι ι ℤ) (e : ι × ι) : Prop :=
  s.a = p.1 e.1 ∧ s.b = p.1 e.2 ∧ s.β = p.2 e.1 e.2 ∧ s.γ = p.2 e.2 e.1

/-- What a strand records at a third label. -/
private def HasThird (s : Strand P) (p : (ι → P) × Matrix ι ι ℤ) (e : ι × ι) (j : ι) : Prop :=
  s.z = p.1 j ∧ s.u = p.2 e.1 j ∧ s.v = p.2 e.2 j

/-- The diagonal of the matrix at two labels is zero and their entries have opposite signs. -/
private def IsOpposed (B : Matrix ι ι ℤ) (e : ι × ι) : Prop :=
  e.1 ≠ e.2 ∧ B e.1 e.1 = 0 ∧ B e.2 e.2 = 0 ∧ B e.1 e.2 * B e.2 e.1 ≤ 0

/-- One mutation turns the strand that records the pair and the third labels. -/
private theorem step_turn {s : Strand P} {p : (ι → P) × Matrix ι ι ℤ} {x y : ι}
    (hp : IsOpposed p.2 (x, y)) (hs : HasPair s p (x, y)) :
    IsOpposed (coeffStep p x).2 (y, x) ∧ HasPair s.turn (coeffStep p x) (y, x) ∧
      ∀ j, j ≠ x → j ≠ y → HasThird s p (x, y) j →
        HasThird s.turn (coeffStep p x) (y, x) j := by
  obtain ⟨hxy, hx, hy, hsg⟩ := hp
  obtain ⟨ha, hb, hβ, hγ⟩ := hs
  simp only at hxy hx hy hsg ha hb hβ hγ
  have e₁ : (coeffStep p x).2 x y = -p.2 x y := by simp [coeffStep, matrixMutation]
  have e₂ : (coeffStep p x).2 y x = -p.2 y x := by simp [coeffStep, matrixMutation]
  refine ⟨⟨hxy.symm, ?_, by simp [coeffStep, matrixMutation, hx], ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [coeffStep, mutation_off hxy.symm hxy.symm, hy, zero_add]
    rcases le_or_gt (p.2 y x) 0 with h | h
    · rw [max_eq_right h]
      rcases le_or_gt (p.2 x y) 0 with h' | h'
      · rcases mul_eq_zero.1 (le_antisymm hsg (mul_nonneg_of_nonpos_of_nonpos h' h)) with
          h'' | h'' <;> simp [h'']
      · simp [max_eq_right (neg_nonpos.2 h'.le)]
    · have h' : p.2 x y ≤ 0 := by nlinarith
      rw [max_eq_left h.le, max_eq_left (neg_nonneg.2 h')]
      ring
  · simp only [e₁, e₂]
    linarith
  · simp [Strand.turn, coeffStep, ha, hb, hβ, hxy.symm]
  · simp [Strand.turn, coeffStep, ha]
  · simp [Strand.turn, e₂, hγ]
  · simp [Strand.turn, e₁, hβ]
  · intro j hjx hjy ⟨hz, hu, hv⟩
    simp only at hu hv
    refine ⟨?_, ?_, ?_⟩
    · simp [Strand.turn, coeffStep, ha, hz, hu, hjx]
    · simp [Strand.turn, coeffStep, mutation_off hxy.symm hjx, hu, hv, hγ, add_assoc]
    · simp [Strand.turn, coeffStep, matrixMutation, hu]

/-- After `n` mutations along the polygon the recorded strand is turned `n` times. -/
private theorem foldl_turn (n : ℕ) :
    ∀ {s : Strand P} {p : (ι → P) × Matrix ι ι ℤ} {k l : ι},
      IsOpposed p.2 (k, l) → HasPair s p (k, l) →
      IsOpposed ((polygonWord k l n).foldl coeffStep p).2 (Prod.swap^[n] (k, l)) ∧
      HasPair (Strand.turn^[n] s) ((polygonWord k l n).foldl coeffStep p)
        (Prod.swap^[n] (k, l)) ∧
      ∀ j, j ≠ k → j ≠ l → HasThird s p (k, l) j →
        HasThird (Strand.turn^[n] s) ((polygonWord k l n).foldl coeffStep p)
          (Prod.swap^[n] (k, l)) j := by
  induction n with
  | zero => exact fun hp hs => ⟨hp, hs, fun j _ _ h => h⟩
  | succ n ih =>
    intro s p k l hp hs
    obtain ⟨hp', hs', hj'⟩ := step_turn hp hs
    obtain ⟨hp'', hs'', hj''⟩ := ih hp' hs'
    exact ⟨hp'', hs'', fun j hk hl h => hj'' j hl hk (hj' j hk hl h)⟩

/-- Exchanging the two labels once for each step of the polygon gives its permutation. -/
private theorem swap_iterate_polygonLength (B : Matrix ι ι ℤ) (k l : ι) :
    Prod.swap^[polygonLength B k l] (k, l) = (polygonPerm B k l k, polygonPerm B k l l) := by
  unfold polygonLength polygonPerm
  split_ifs <;> simp

/-- The polygon permutation fixes the labels other than `k` and `l`. -/
private theorem polygonPerm_of_ne {B : Matrix ι ι ℤ} {k l j : ι} (hk : j ≠ k) (hl : j ≠ l) :
    polygonPerm B k l j = j := by
  unfold polygonPerm
  split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne, hk, hl]

section Polygon

variable {B : Matrix ι ι ℤ} {k l : ι} (hkl : k ≠ l) (hk : B k k = 0) (hl : B l l = 0)
  (hb : 0 < B k l) (hc : B l k < 0) (hle : -(B k l * B l k) ≤ 3)
include hkl hk hl hb hc hle

/-- The coefficients and the rows of the two labels at the two ends of the polygon. -/
private theorem coeff_eq (y : ι → P) :
    let L := (polygonWord k l (polygonLength B k l)).foldl coeffStep (y, B)
    let R := [l, k].foldl coeffStep (y, B)
    ∀ j, L.1 (polygonPerm B k l j) = R.1 j ∧
      L.2 (polygonPerm B k l k) (polygonPerm B k l j) = R.2 k j ∧
      L.2 (polygonPerm B k l l) (polygonPerm B k l j) = R.2 l j := by
  intro L R j
  have hR : [l, k] = polygonWord l k 2 := rfl
  have hopp : IsOpposed (y, B).2 (k, l) := ⟨hkl, hk, hl, by nlinarith⟩
  have hopp' : IsOpposed (y, B).2 (l, k) := ⟨hkl.symm, hl, hk, by nlinarith⟩
  let s : Strand P := ⟨y k, y l, y j, B k l, B l k, B k j, B l j⟩
  obtain ⟨hdL, hsL, hjL⟩ := foldl_turn (polygonLength B k l) (s := s) hopp ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hdR, hsR, hjR⟩ :=
    foldl_turn 2 (s := s.swap) hopp' ⟨rfl, rfl, rfl, rfl⟩
  have hswap : Prod.swap^[2] (l, k) = (l, k) := rfl
  rw [hswap, ← hR] at hdR hsR hjR
  rw [swap_iterate_polygonLength] at hdL hsL hjL
  have hp : Strand.turn^[polygonLength B k l] s = Strand.swap (Strand.turn^[2] s.swap) := by
    simpa [polygonLength, s] using s.polygon hb hc (by simpa [s] using hle)
  rw [hp] at hsL hjL
  obtain ⟨haL, hbL, hβL, hγL⟩ := hsL
  obtain ⟨haR, hbR, hβR, hγR⟩ := hsR
  simp only [Strand.swap] at haL hbL hβL hγL
  obtain ⟨-, hkL, hlL, -⟩ := hdL
  obtain ⟨-, hlR, hkR, -⟩ := hdR
  by_cases hjk : j = k
  · subst hjk
    exact ⟨haL.symm.trans hbR, hkL.trans hkR.symm, hγL.symm.trans hβR⟩
  by_cases hjl : j = l
  · subst hjl
    exact ⟨hbL.symm.trans haR, hβL.symm.trans hγR, hlL.trans hlR.symm⟩
  obtain ⟨hzL, huL, hvL⟩ := hjL j hjk hjl ⟨rfl, rfl, rfl⟩
  obtain ⟨hzR, huR, hvR⟩ := hjR j hjl hjk ⟨rfl, rfl, rfl⟩
  simp only [Strand.swap] at hzL huL hvL
  rw [polygonPerm_of_ne hjk hjl]
  exact ⟨hzL.symm.trans hzR, huL.symm.trans hvR, hvL.symm.trans huR⟩

end Polygon

/-- A row of the matrix, as a tuple of tropical coefficients, mutates as the matrix does. -/
private theorem foldl_row {i : ι} (w : List ι) :
    ∀ (B : Matrix ι ι ℤ) (y : ι → P), (∀ x ∈ w, x ≠ i) →
      w.foldl coeffStep ((fun j => Tropical.trop (B i j)), B) =
        ((fun j => Tropical.trop ((w.foldl coeffStep (y, B)).2 i j)),
          (w.foldl coeffStep (y, B)).2) := by
  induction w with
  | nil => exact fun _ _ _ => rfl
  | cons k w ih =>
    intro B y hw
    have hik : i ≠ k := (hw k List.mem_cons_self).symm
    have h : coeffStep ((fun j => Tropical.trop (B i j)), B) k =
        ((fun j => Tropical.trop (matrixMutation id B k i j)), matrixMutation id B k) := by
      refine Prod.ext (funext fun j => ?_) rfl
      by_cases hj : j = k
      · subst hj
        exact Tropical.untrop_injective (by simp [coeffStep, matrixMutation])
      · simp only [coeffStep, if_neg hj, mutation_off hik hj]
        apply Tropical.untrop_injective
        simp only [Tropical.untrop_mul, Tropical.untrop_zpow, Tropical.untrop_add,
          Tropical.untrop_trop, Tropical.untrop_one, smul_eq_mul]
        rcases le_total 0 (B i k) with h₁ | h₁ <;> rcases le_total 0 (B k j) with h₂ | h₂ <;>
          simp [h₁, h₂] <;> ring
    simp only [List.foldl_cons, h]
    exact ih _ _ fun x hx => hw x (List.mem_cons_of_mem _ hx)

/-- The two sides of the polygon of `k` and `l` end at the same coefficients and matrix, up to
the relabelling of the polygon. -/
theorem coeffStep_polygon {B : Matrix ι ι ℤ} {k l : ι} (hkl : k ≠ l) (hk : B k k = 0)
    (hl : B l l = 0) (hb : 0 < B k l) (hc : B l k < 0) (hle : -(B k l * B l k) ≤ 3)
    (y : ι → P) :
    let p := (polygonWord k l (polygonLength B k l)).foldl coeffStep (y, B)
    (p.1 ∘ polygonPerm B k l, p.2.submatrix (polygonPerm B k l) (polygonPerm B k l)) =
      [l, k].foldl coeffStep (y, B) := by
  intro p
  refine Prod.ext (funext fun j => (coeff_eq hkl hk hl hb hc hle y j).1) (Matrix.ext fun i j => ?_)
  by_cases hik : i = k
  · subst hik
    exact (coeff_eq hkl hk hl hb hc hle y j).2.1
  by_cases hil : i = l
  · subst hil
    exact (coeff_eq hkl hk hl hb hc hle y j).2.2
  have hw : ∀ n a c, a ≠ i → c ≠ i → ∀ x ∈ polygonWord a c n, x ≠ i := by
    intro n
    induction n with
    | zero => simp [polygonWord]
    | succ n ih =>
      intro a c ha hc
      simpa [polygonWord, ha] using ih c a hc ha
  have h := (coeff_eq hkl hk hl hb hc hle (fun j => Tropical.trop (B i j)) j).1
  rw [foldl_row _ B y (hw _ k l (Ne.symm hik) (Ne.symm hil)),
    foldl_row [l, k] B y (by simp [Ne.symm hik, Ne.symm hil])] at h
  simpa [polygonPerm_of_ne hik hil] using Tropical.trop_injective h

end Cluster
