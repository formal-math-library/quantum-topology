import Canon.Lemmas.FiniteTypeFoundations.Diagrams.Mix
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.WickTranslation
import Mathlib.Data.Matrix.Mul

/-!
# The exponential of a shift is a linear change of colours

The derivation that moves one leg by a matrix `M` whose square is zero has the exponential that
replaces every colour `d` by `d + M d`.

## Main definitions and results

* `DiagramSpace.shiftMatrix`: the matrix of a shift.
* `DiagramSpace.sum_shiftMove_iterate`: the exponential of the shift.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C S ι : Type} [Fintype C] [Fintype S]

section combinations

variable {D : Type} [Fintype D] {L : Type} [Fintype L] [DecidableEq L]

open Classical in
/-- A combination of colours at one leg as the sum of the combinations of the whole graph. -/
theorem mixAt_update_sum {J : Type} [Fintype J] (v : L → D → k) (l : L) (r : J → k)
    (u : J → D → k) (x : Space k L) :
    mixAt (Function.update v l (∑ j, r j • u j)) x =
      ∑ j, r j • mixAt (Function.update v l (u j)) x := by
  simp only [mixAt_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : ∀ y : D → k, ∏ m, Function.update v l y m (f m) =
      y (f l) * ∏ m ∈ Finset.univ.erase l, v m (f m) := fun y => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun m hm => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)])
  simp only [h, ← Finset.sum_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    mul_assoc]

open Classical in
/-- A leg with the zero combination gives zero. -/
theorem mixAt_eq_zero (v : L → D → k) {l : L} (h : v l = 0) (x : Space k L) :
    mixAt v x = 0 := by
  rw [mixAt_apply]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [h]), zero_smul]

open Classical in
/-- Legs with single colours give the coloured graph. -/
theorem mixAt_single (col : L → D) (x : Space k L) :
    mixAt (fun l => Pi.single (col l) (1 : k)) x = ofSpace k col x := by
  rw [mixAt_apply, Finset.sum_eq_single col]
  · simp
  · intro f _ hf
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hf
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (Pi.single_eq_of_ne hl 1), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

open Classical in
/-- The combinations of a sum expand over the sets of legs. -/
theorem mixAt_add (v v' : L → D → k) (x : Space k L) :
    mixAt (v + v') x = ∑ U : Finset L, mixAt (U.piecewise v v') x := by
  simp only [mixAt_apply, Pi.add_apply, Finset.prod_add, Finset.powerset_univ, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun f _ => congrArg₂ (· • ·) ?_ rfl
  have h : ∀ l, U.piecewise v v' l (f l) =
      U.piecewise (fun l => v l (f l)) (fun l => v' l (f l)) l := fun l => by
    by_cases hl : l ∈ U <;> simp [hl]
  rw [Finset.prod_congr rfl fun l _ => h l, Finset.prod_piecewise, Finset.univ_inter]

open Classical in
/-- Moving one leg of a combination. -/
theorem legMoveHom_mixAt (g : D → k) (c : D) (v : L → D → k) (x : Space k L) :
    legMoveHom g c (mixAt v x) =
      ∑ l, mixAt (Function.update v l ((∑ d, v l d * g d) • Pi.single c (1 : k))) x := by
  refine (?_ : (legMoveHom g c).comp (mixAt v) x = _).trans (LinearMap.sum_apply _ _ _)
  refine LinearMap.congr_fun (Space.hom_ext fun n G => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, mixAt_apply, ofSpace_of, map_sum,
    map_smul, legMoveHom_of, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Equiv.sum_comp (Equiv.funSplitAt l D).symm, ← Equiv.sum_comp (Equiv.funSplitAt l D).symm,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun rest _ => ?_
  set R : k := ∏ j : {j // j ≠ l}, v j.1 (rest j) with hR
  have hupd : ∀ d, Function.update ((Equiv.funSplitAt l D).symm (d, rest)) l c =
      (Equiv.funSplitAt l D).symm (c, rest) := fun d => by
    funext j
    by_cases hj : j = l
    · subst hj; simp
    · simp [hj]
  have hprod : ∀ (y : D → k) (d : D),
      ∏ j, Function.update v l y j ((Equiv.funSplitAt l D).symm (d, rest) j) = y d * R := by
    intro y d
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), hR,
      Finset.prod_subtype (Finset.univ.erase l) (p := fun j => j ≠ l) (by simp)]
    refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun j _ => ?_)
    simp [j.2]
  have hv : ∀ d, ∏ j, v j ((Equiv.funSplitAt l D).symm (d, rest) j) = v l d * R := fun d => by
    rw [← hprod (v l) d, Function.update_eq_self]
  simp only [hprod, hv, hupd]
  rw [← Finset.sum_smul]
  symm
  rw [Finset.sum_eq_single c]
  · refine congrArg₂ (· • ·) ?_ rfl
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by simp [mul_right_comm]
  · intro d _ hd
    simp [hd]
  · exact fun h => absurd (Finset.mem_univ _) h

end combinations

variable [Fintype ι] (w : Sym2 S → k) (r : ι → k) (a : ι → S) (c : ι → C)

open Classical in
/-- The matrix of a shift: a leg of colour `d` moves to the kept colours with the weights of `d`
and the glued ends of the struts. -/
def shiftMatrix : Matrix (C ⊕ S) (C ⊕ S) k :=
  Matrix.of fun d d' => ∑ i,
    r i * rightWeight w s(Sum.inr (a i), d) * if Sum.inl (c i) = d' then 1 else 0

/-- The linear change of colours of a shift: `d ↦ d + M d` for its matrix `M`. -/
def shiftColours : C ⊕ S → C ⊕ S → k :=
  open Classical in fun d => Pi.single d 1 + shiftMatrix w r a c d

/-- A shift does not move a kept colour, so its matrix squares to zero. -/
theorem shiftMatrix_mul_self : shiftMatrix w r a c * shiftMatrix w r a c = 0 := by
  classical
  ext d d'
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  rcases e with e | e
  · simp [shiftMatrix]
  · simp [shiftMatrix]

open Classical in
/-- The shift on combinations. -/
theorem shiftMove_mixAt {L : Type} [Fintype L] [DecidableEq L] (v : L → C ⊕ S → k)
    (x : Space k L) :
    shiftMove w r a c (mixAt v x) =
      ∑ l, mixAt (Function.update v l (Matrix.vecMul (v l) (shiftMatrix w r a c))) x := by
  simp only [shiftMove_apply, legMoveHom_mixAt, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mixAt_update_sum]
  refine congrArg (fun y => mixAt (Function.update v l y) x) (funext fun d' => ?_)
  simp only [Matrix.vecMul, dotProduct, shiftMatrix, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [eq_comm (a := d')]
  ring

open Classical in
/-- The powers of the shift on combinations. -/
theorem shiftMove_iterate_mixAt {L : Type} [Fintype L] [DecidableEq L] (v : L → C ⊕ S → k)
    (j : ℕ) (x : Space k L) :
    (⇑(shiftMove w r a c))^[j] (mixAt v x) =
      j.factorial • ∑ U ∈ (Finset.univ : Finset L).powersetCard j,
        mixAt (U.piecewise (fun l => Matrix.vecMul (v l) (shiftMatrix w r a c)) v) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, map_sum, Nat.factorial_succ, mul_comm,
      mul_smul]
    refine congrArg _ ?_
    simp only [shiftMove_mixAt]
    set vM := fun l => Matrix.vecMul (v l) (shiftMatrix w r a c) with hvM
    have hterm : ∀ U : Finset L, ∀ l,
        mixAt (Function.update (U.piecewise vM v) l
          (Matrix.vecMul (U.piecewise vM v l) (shiftMatrix w r a c))) x =
        if l ∈ U then 0 else mixAt ((insert l U).piecewise vM v) x := by
      intro U l
      by_cases hl : l ∈ U
      · rw [if_pos hl]
        refine mixAt_eq_zero _ (l := l) ?_ x
        rw [Function.update_self, Finset.piecewise_eq_of_mem _ _ _ hl, hvM,
          Matrix.vecMul_vecMul, shiftMatrix_mul_self, Matrix.vecMul_zero]
      · rw [if_neg hl, Finset.piecewise_eq_of_notMem _ _ _ hl, Finset.piecewise_insert]
    simp only [hterm]
    rw [Finset.smul_sum, Finset.sum_sigma']
    refine Eq.trans ?_ (Finset.sum_congr rfl fun U hU => ?_ :
      ∑ U ∈ (Finset.univ : Finset L).powersetCard (j + 1), ∑ _l ∈ U, mixAt (U.piecewise vM v) x = _)
    · rw [Finset.sum_sigma']
      rw [← Finset.sum_filter_of_ne (p := fun p : Σ _ : Finset L, L => p.2 ∉ p.1)
        (fun p _ hp h => hp (if_pos h))]
      refine Finset.sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩)
        ?_ ?_ ?_ ?_ fun p hp => ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard] at hp
        simp [Finset.mem_powersetCard, Finset.card_insert_of_notMem hp.2, hp.1.1.2]
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
        simp [Finset.mem_powersetCard, Finset.card_erase_of_mem hp.2, hp.1.2]
      · intro p hp
        simp only [Finset.mem_filter] at hp
        simp [Finset.erase_insert hp.2]
      · intro p hp
        simp only [Finset.mem_sigma] at hp
        simp [Finset.insert_erase hp.2]
      · simp only [Finset.mem_filter] at hp
        rw [if_neg hp.2]
    · rw [Finset.sum_const, (Finset.mem_powersetCard.mp hU).2]

variable [Algebra ℚ k]

open Classical in
/-- **The exponential of the shift** is the linear change of colours `d ↦ d + M d`. -/
theorem sum_shiftMove_iterate {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (col : L → C ⊕ S) {N : ℕ} (hN : Fintype.card L < N) :
    ∑ j ∈ Finset.range N, algebraMap ℚ k ((j.factorial : ℚ)⁻¹) •
        (⇑(shiftMove w r a c))^[j] (of k G col) =
      mix (shiftColours w r a c) (of k G col) := by
  rw [← ofSpace_cls col G, mix_ofSpace]
  conv_lhs => rw [← mixAt_single col]
  simp only [shiftMove_iterate_mixAt]
  have hj : ∀ j : ℕ, ∀ y : DiagramSpace k (C ⊕ S),
      algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • j.factorial • y = y := fun j y => by
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr j.factorial_ne_zero), map_one, one_smul]
  simp only [hj]
  simp only [Finset.powersetCard_eq_filter]
  rw [Finset.sum_fiberwise_of_maps_to (fun U _ => Finset.mem_range.mpr
    (lt_of_le_of_lt (Finset.card_le_univ U) hN)), Finset.powerset_univ, ← mixAt_add]
  refine congrArg (fun y => mixAt y (G.cls k)) (funext fun l => funext fun d' => ?_)
  simp [shiftColours, Pi.single_apply, add_comm]

end DiagramSpace

end FiniteTypeFoundations

end
