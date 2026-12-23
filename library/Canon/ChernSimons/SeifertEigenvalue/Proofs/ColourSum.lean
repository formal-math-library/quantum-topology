/-
Sums over increasing colours of a chain.
-/
import Canon.ChernSimons.UnitaryMatrixModel.Proofs.StarSurgery

/-!
# Increasing tuples of colours

The colours of `U(N)` are increasing tuples of residues.  The summand of a chain is antisymmetric
in each colour it pairs twice, so a sum over all tuples is `N!` times one over increasing tuples.

## Main definitions

* `ChernSimons.colourPairing`, `ChernSimons.shiftedColour`, `ChernSimons.legColours`

## Main results

* `ChernSimons.chainDetValue_eq_sum_increasing`
-/

noncomputable section

open Finset Canon Matrix

namespace ChernSimons

variable {N l : ℕ}

/-- The colours: increasing tuples of residues mod `l`. -/
abbrev IncreasingTuple (N l : ℕ) : Type :=
  {m : Fin N → Fin l // ∀ i j, i < j → m i < m j}

/-- The alternating pairing of two colours. -/
def colourPairing (l : ℕ) (x y : Fin N → ℚ) : ℂ :=
  (Matrix.of fun i j => expPiI (-(2 * x i * y j) / l)).det

/-- The colour of a tuple of residues at the shift `d / 2`. -/
def shiftedColour (d : ℤ) (m : Fin N → Fin l) (i : Fin N) : ℚ :=
  ((m i : ℕ) : ℚ) + d / 2

/-- The colours along a leg, that of the vertex it hangs from first. -/
def legColours {n : ℕ} (d : Fin n → ℤ) (x : Fin N → ℚ) (c : Fin n → IncreasingTuple N l) :
    Fin (n + 1) → Fin N → ℚ :=
  Fin.cons x fun i => shiftedColour (d i) (c i).1

/-- The pairing is symmetric. -/
theorem colourPairing_comm (l : ℕ) (x y : Fin N → ℚ) :
    colourPairing l x y = colourPairing l y x := by
  rw [colourPairing, ← det_transpose, colourPairing]
  congr 1
  ext i j
  simp only [transpose_apply, of_apply]
  congr 1
  ring

/-- The pairing is alternating. -/
theorem colourPairing_comp_perm (l : ℕ) (σ : Equiv.Perm (Fin N)) (x y : Fin N → ℚ) :
    colourPairing l (x ∘ σ) y = ((Equiv.Perm.sign σ : ℤ) : ℂ) * colourPairing l x y :=
  det_permute σ (Matrix.of fun i j => expPiI (-(2 * x i * y j) / l))

/-- The sum over the colours of a chain is alternating in the colours it hangs from. -/
theorem chainDetValue_comp_perm (l : ℕ) (σ : Equiv.Perm (Fin N)) :
    ∀ (cs : List (ℤ × ℤ)) (x : Fin N → ℚ),
      chainDetValue l cs (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * chainDetValue l cs x
  | [], x => colourPairing_comp_perm l σ x rootHalf
  | (a, d) :: cs, x => by
    simp only [chainDetValue, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have h := colourPairing_comp_perm l σ x (shiftedColour d c)
    simp only [colourPairing, shiftedColour] at h
    rw [h]
    ring

open Classical in
/-- A sum of a symmetric function over the injective tuples. -/
theorem sum_injective_eq_factorial_mul (F : (Fin N → Fin l) → ℂ)
    (hF : ∀ c (σ : Equiv.Perm (Fin N)), F (c ∘ σ) = F c) :
    ∑ c : Fin N → Fin l with Function.Injective c, F c =
      (N.factorial : ℂ) * ∑ c : IncreasingTuple N l, F c.1 := by
  have h : ∑ c : Fin N → Fin l with Function.Injective c, F c =
      ∑ x : IncreasingTuple N l × Equiv.Perm (Fin N), F x.1.1 := by
    refine (sum_bij (fun x _ => x.1.1 ∘ x.2) (fun x _ => ?_) ?_ (fun c hc => ?_)
      fun x _ => ?_).symm
    · exact mem_filter.2 ⟨mem_univ _,
        (StrictMono.injective fun i j => x.1.2 i j).comp x.2.injective⟩
    · rintro ⟨c, σ⟩ _ ⟨c', σ'⟩ _ h
      have hr : c.1 = c'.1 := by
        refine (StrictMono.range_inj (fun i j => c.2 i j) fun i j => c'.2 i j).1 ?_
        have h' := congrArg Set.range h
        simpa [Set.range_comp] using h'
      obtain rfl := Subtype.ext hr
      refine Prod.ext rfl (Equiv.ext fun i => ?_)
      exact (StrictMono.injective fun i j => c.2 i j) (congrFun h i)
    · have hs : StrictMono (c ∘ Tuple.sort c) :=
        (Tuple.monotone_sort c).strictMono_of_injective
          ((mem_filter.1 hc).2.comp (Tuple.sort c).injective)
      refine ⟨(⟨c ∘ Tuple.sort c, fun i j h => hs h⟩, (Tuple.sort c).symm), mem_univ _, ?_⟩
      funext i
      simp
    · exact (hF _ _).symm
  rw [h, Fintype.sum_prod_type, mul_sum]
  simp [Fintype.card_perm]

/-- The colours of a longer leg. -/
theorem legColours_cons {n : ℕ} (d : Fin (n + 1) → ℤ) (x : Fin N → ℚ) (c₀ : IncreasingTuple N l)
    (c : Fin n → IncreasingTuple N l) (i : Fin (n + 1)) :
    legColours d x (Fin.cons c₀ c) i.succ =
      legColours (fun i => d i.succ) (shiftedColour (d 0) c₀.1) c i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [legColours]

/-- **The sum over the colours of a chain by increasing tuples.** -/
theorem chainDetValue_eq_sum_increasing (l : ℕ) : ∀ {n : ℕ} (w d : Fin n → ℤ) (x : Fin N → ℚ),
    chainDetValue l (List.ofFn fun i => (w i, d i)) x = (N.factorial : ℂ) ^ n *
      ∑ c : Fin n → IncreasingTuple N l,
        (∏ i : Fin n, (∏ t, expPiI ((w i : ℚ) * shiftedColour (d i) (c i).1 t ^ 2 / l)) *
            colourPairing l (legColours d x c i.castSucc) (legColours d x c i.succ)) *
          colourPairing l (legColours d x c (Fin.last n)) rootHalf
  | 0, _, _, x => by
    simp [chainDetValue, legColours, colourPairing]
  | n + 1, w, d, x => by
    classical
    set cs := List.ofFn fun i : Fin n => (w i.succ, d i.succ)
    set F : (Fin N → Fin l) → ℂ := fun c =>
      (∏ t, expPiI ((w 0 : ℚ) * shiftedColour (d 0) c t ^ 2 / l)) *
        colourPairing l x (shiftedColour (d 0) c) * chainDetValue l cs (shiftedColour (d 0) c)
    have h : chainDetValue l (List.ofFn fun i => (w i, d i)) x = ∑ c, F c := by
      rw [List.ofFn_succ]
      rfl
    have hzero : ∀ c, ¬ Function.Injective c → F c = 0 := fun c hc => by
      obtain ⟨i, j, hij, hne⟩ := by
        simpa [Function.Injective] using hc
      have : colourPairing l x (shiftedColour (d 0) c) = 0 :=
        det_zero_of_column_eq hne fun t => by simp [shiftedColour, hij]
      simp [F, this]
    have hperm : ∀ c (σ : Equiv.Perm (Fin N)), F (c ∘ σ) = F c := fun c σ => by
      have hx : shiftedColour (d 0) (c ∘ σ) = shiftedColour (d 0) c ∘ σ := rfl
      simp only [F, hx]
      rw [chainDetValue_comp_perm, colourPairing_comm l x, colourPairing_comp_perm,
        ← colourPairing_comm l x, Function.comp_def,
        Equiv.prod_comp σ fun t => expPiI ((w 0 : ℚ) * shiftedColour (d 0) c t ^ 2 / l)]
      have : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      linear_combination ((∏ t, expPiI ((w 0 : ℚ) * shiftedColour (d 0) c t ^ 2 / l)) *
        colourPairing l x (shiftedColour (d 0) c) * chainDetValue l cs (shiftedColour (d 0) c)) *
          this
    have hsub : ∑ c, F c = ∑ c : Fin N → Fin l with Function.Injective c, F c :=
      (sum_filter_of_ne fun c _ hne => by_contra fun hc => hne (hzero c hc)).symm
    rw [h, hsub, sum_injective_eq_factorial_mul F hperm,
      ← (Fin.consEquiv fun _ => IncreasingTuple N l).sum_comp, Fintype.sum_prod_type, mul_sum,
      mul_sum, pow_succ]
    refine sum_congr rfl fun c₀ _ => ?_
    simp only [F, chainDetValue_eq_sum_increasing l (fun i : Fin n => w i.succ), cs, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [Fin.prod_univ_succ, show (Fin.consEquiv fun _ => IncreasingTuple N l) (c₀, c) =
      Fin.cons c₀ c from rfl, ← Fin.succ_last]
    simp only [legColours_cons, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_zero,
      Fin.castSucc_zero]
    rw [show legColours (fun i : Fin n => d i.succ) (shiftedColour (d 0) c₀.1) c 0 =
        shiftedColour (d 0) c₀.1 from Fin.cons_zero ..,
      show legColours d x (Fin.cons c₀ c) 0 = x from Fin.cons_zero ..]
    ring

end ChernSimons

end
