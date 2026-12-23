import Canon.Lemmas.Associator.PentagonHexagon.CocycleVanish
import Canon.Lemmas.Associator.PentagonHexagon.Cocycle
import Canon.Lemmas.Associator.GroupLike
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The pentagon equation forces the hexagon equations

Furusho's theorem: for a group-like series `φ` in two letters over an algebraically closed field of
characteristic zero that satisfies the pentagon equation there is a constant `c`, unique up to
sign, with which both hexagon equations hold for `exp(c t)`.

In the hexagons the inverse value `φ(a, b)⁻¹` is written `φ(b, a)`; the two-cycle relation
`Associator.eval_mul_eval_swap` says that they are equal.

## Main results

* `Associator.hexagonSide_eq_expSeries`: with `c² = 6 γ`, `γ` the coefficient of `[A, B]` in
  `φ`, the hexagon holds at every triple whose sum is central for it.
* `Associator.exists_hexagon_of_pentagon`: both hexagons hold for some `c`.
* `Associator.hexagon_parameter_sq_eq`: two such constants have the same square.
-/

open PowerSeries ChordDiagram

namespace Associator

variable {K : Type*} [Field K] [Algebra ℚ K]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
  (hP : eval Φ (HorizontalAlgebra.chord K (0 : Fin 4) 1 (by decide))
        (HorizontalAlgebra.chord K (1 : Fin 4) 2 (by decide) +
          HorizontalAlgebra.chord K (1 : Fin 4) 3 (by decide)) *
      eval Φ (HorizontalAlgebra.chord K (0 : Fin 4) 2 (by decide) +
          HorizontalAlgebra.chord K (1 : Fin 4) 2 (by decide))
        (HorizontalAlgebra.chord K (2 : Fin 4) 3 (by decide)) =
    eval Φ (HorizontalAlgebra.chord K (1 : Fin 4) 2 (by decide))
        (HorizontalAlgebra.chord K (2 : Fin 4) 3 (by decide)) *
      eval Φ (HorizontalAlgebra.chord K (0 : Fin 4) 1 (by decide) +
          HorizontalAlgebra.chord K (0 : Fin 4) 2 (by decide))
        (HorizontalAlgebra.chord K (1 : Fin 4) 3 (by decide) +
          HorizontalAlgebra.chord K (2 : Fin 4) 3 (by decide)) *
      eval Φ (HorizontalAlgebra.chord K (0 : Fin 4) 1 (by decide))
        (HorizontalAlgebra.chord K (1 : Fin 4) 2 (by decide)))
  (hG : IsGroupLike Φ)

include hP hG

/-- At a triple whose sum is central for it the hexagon side is the image of the hexagon side in
two free letters. -/
theorem map_hexagonSide_free {S : Type*} [Ring S] [Algebra K S] (c : K) {P Q U : S}
    (hCP : Commute (P + Q + U) P) (hCQ : Commute (P + Q + U) Q) :
    hexagonSide Φ c P Q U =
      PowerSeries.map (FreeAlgebra.lift K ![P, Q]).toRingHom
        (hexagonSide Φ c (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K 1)
          (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K 1)) := by
  rw [map_hexagonSide]
  simp only [map_sub, map_neg, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hW : Commute (-P - Q) (P + Q + U) := (hCP.symm.neg_left).sub_left hCQ.symm
  have e₁ : eval Φ Q (-P - Q) = eval Φ Q U := by
    rw [← eval_shift_right hP hG hCQ.symm hW]
    congr 1
    abel
  have e₂ : eval Φ (-P - Q) P = eval Φ U P := by
    rw [← eval_shift_left hP hG hW hCP.symm]
    congr 1
    abel
  rw [hexagonSide, hexagonSide, e₁, e₂]

variable [CharZero K]

/-- The hexagon in two free letters, by induction on the degree. -/
theorem hexagonSide_free_eq {γ c : K}
    (h2 : GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 2 Φ =
      γ • (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0))
    (hc : c ^ 2 = 6 * γ) :
    hexagonSide Φ c (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K 1)
        (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K 1) =
      expSeries c (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) := by
  set x := FreeAlgebra.ι K (0 : Fin 2)
  set y := FreeAlgebra.ι K (1 : Fin 2)
  set D := hexagonSide Φ c x y (-x - y) with hD
  set E := expSeries c (x + y) with hE
  have h1 := component_one_eq_zero hP hG
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [hD, coeff_zero_hexagonSide hG, hE, KV.coeff_expSeries]; simp
    | 1, _ => rw [hD, coeff_one_hexagonSide hG h1]
    | 2, _ =>
      have h0 : 3 * γ - c ^ 2 / 2 = 0 := by rw [hc]; ring
      rw [hD, coeff_two_hexagonSide hG h1 h2, h0, zero_smul, add_zero]
    | m + 3, ih =>
      have hv : VanishesBelow (m + 3) (D - E) := fun j hj => by rw [map_sub, ih j hj, sub_self]
      have hx : x ∈ FreeAlgebra.gradedPart K (Fin 2) 1 := KV.ι_mem_gradedPart_one 0
      have hy : y ∈ FreeAlgebra.gradedPart K (Fin 2) 1 := KV.ι_mem_gradedPart_one 1
      have hw : -x - y ∈ FreeAlgebra.gradedPart K (Fin 2) 1 :=
        Submodule.sub_mem _ (Submodule.neg_mem _ hx) hy
      have hev : ∀ a ∈ FreeAlgebra.gradedPart K (Fin 2) 1,
          ∀ b ∈ FreeAlgebra.gradedPart K (Fin 2) 1,
            eval Φ a b ∈ GradedCompletion (FreeAlgebra.gradedPart K (Fin 2)) := by
        intro a ha b hb d
        rw [coeff_eval]
        exact lift_mem_graded _ (fun i => by fin_cases i <;> simp [ha, hb]) d _
          (GradedCompletion.component_mem d Φ)
      have hex : ∀ a ∈ FreeAlgebra.gradedPart K (Fin 2) 1,
          expSeries c a ∈ GradedCompletion (FreeAlgebra.gradedPart K (Fin 2)) := by
        intro a ha d
        rw [KV.coeff_expSeries]
        exact Submodule.smul_mem _ _ (by simpa using SetLike.pow_mem_graded d ha)
      have hGmem : coeff (m + 3) (D - E) ∈ FreeAlgebra.gradedPart K (Fin 2) (m + 3) :=
        Subalgebra.sub_mem _ (mul_mem (mul_mem (mul_mem (mul_mem (hev y hy _ hw) (hex y hy))
          (hev x hx y hy)) (hex x hx)) (hev _ hw x hx)) (hex _ (add_mem hx hy)) (m + 3)
      have hprim : freeComul K (Fin 2) (coeff (m + 3) (D - E)) =
          coeff (m + 3) (D - E) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] coeff (m + 3) (D - E) := by
        have px := freeComul_of_mem_gradedPart_one hx
        have py := freeComul_of_mem_gradedPart_one hy
        have pw := freeComul_of_mem_gradedPart_one hw
        have pn := freeComul_of_mem_gradedPart_one (Submodule.neg_mem _ (add_mem hx hy))
        have hgl : IsGroupLikeSeries (expSeries c (-(x + y)) * D) :=
          (isGroupLikeSeries_expSeries c pn).mul
            ((((((isGroupLikeSeries_eval hG py pw).mul (isGroupLikeSeries_expSeries c py)).mul
              (isGroupLikeSeries_eval hG px py)).mul (isGroupLikeSeries_expSeries c px)).mul
              (isGroupLikeSeries_eval hG pw px)))
        have hN : expSeries c (-(x + y)) * D - 1 = expSeries c (-(x + y)) * (D - E) := by
          rw [mul_sub, hE, KV.expSeries_neg_mul_expSeries]
        have hcoeff : coeff (m + 3) (expSeries c (-(x + y)) * D) = coeff (m + 3) (D - E) := by
          have h := (hv.mul_left (expSeries c (-(x + y)))).2
          rw [← hN, map_sub, coeff_one, if_neg (Nat.succ_ne_zero _), sub_zero] at h
          rw [h, KV.coeff_expSeries]
          simp
        rw [← hcoeff]
        exact hgl.primitive_coeff (Nat.succ_ne_zero _) (hN ▸ (hv.mul_left _).1)
      have hzero : coeff (m + 3) (D - E) = 0 := by
        refine eq_zero_of_cocycle (by omega) hGmem hprim ?_
        let t : Fin 4 → Fin 4 → HorizontalAlgebra K 4 :=
          fun i j => if h : i = j then 0 else HorizontalAlgebra.chord K i j h
        have h := coeff_hexagonSide_cocycle hP hG c (coeff (m + 3) (D - E))
          (S := HorizontalAlgebra K 4) (n := m + 3) (fun P Q U hCP hCQ => by
            have he : hexagonSide Φ c P Q U - expSeries c (P + Q) =
                PowerSeries.map (FreeAlgebra.lift K ![P, Q]).toRingHom (D - E) := by
              rw [map_sub, ← map_hexagonSide_free hP hG c hCP hCQ, hE, KV.map_expSeries]
              simp [x, y]
            rw [he]
            exact ⟨fun j hj => by rw [coeff_map, hv j hj, map_zero], coeff_map _ _ _⟩) t
          (fun i j => by
            by_cases hij : i = j
            · subst hij; rfl
            · simp only [t, dif_neg hij, dif_neg (Ne.symm hij)]
              exact HorizontalAlgebra.chord_comm (k := K) i j hij)
          (fun i j l hij hil hjl => by
            simp only [t, dif_neg hij, dif_neg hil, dif_neg hjl]
            exact HorizontalAlgebra.chord_mul_add i j l hij hil hjl)
          (fun i j l m' hij hlm hil him hjl hjm => by
            simp only [t, dif_neg hij, dif_neg hlm]
            exact HorizontalAlgebra.chord_mul_chord_of_disjoint i j l m' hij hlm hil him hjl hjm)
        let sf : FreeAlgebra K (Fin 3) →ₐ[K] HorizontalAlgebra K 4 :=
          HorizontalAlgebra.strandFree K (Fin.last 3)
        have hsf : ∀ u v : FreeAlgebra K (Fin 3), sf (FreeAlgebra.lift K ![u, v]
            (coeff (m + 3) (D - E))) =
              FreeAlgebra.lift K ![sf u, sf v] (coeff (m + 3) (D - E)) := fun u v => by
          have hh : sf.comp (FreeAlgebra.lift K ![u, v]) = FreeAlgebra.lift K ![sf u, sf v] :=
            FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp)
          exact DFunLike.congr_fun hh _
        have hι : ∀ i : Fin 3, sf (FreeAlgebra.ι K i) = t i.castSucc 3 := fun i => by
          fin_cases i <;> simp [sf, t, HorizontalAlgebra.strandFree]
        refine HorizontalAlgebra.strandFree_injective (k := K) (Fin.last 3) ?_
        change sf _ = sf _
        rw [map_add, map_add, hsf, hsf, hsf, hsf, map_add, map_add, hι, hι, hι]
        exact h
      rwa [map_sub, sub_eq_zero] at hzero

/-- **The pentagon forces the hexagon.** If `c² = 6 γ`, with `γ` the coefficient of `[A, B]` in
`φ`, then `exp(c (P + Q)) = φ(Q, U) exp(c Q) φ(P, Q) exp(c P) φ(U, P)` at all `P`, `Q`, `U`
whose sum commutes with them. -/
theorem hexagonSide_eq_expSeries {γ c : K}
    (h2 : GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 2 Φ =
      γ • (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0))
    (hc : c ^ 2 = 6 * γ) {S : Type*} [Ring S] [Algebra K S] {P Q U : S}
    (hCP : Commute (P + Q + U) P) (hCQ : Commute (P + Q + U) Q) :
    hexagonSide Φ c P Q U = expSeries c (P + Q) := by
  rw [map_hexagonSide_free hP hG c hCP hCQ, hexagonSide_free_eq hP hG h2 hc, KV.map_expSeries]
  simp

omit [Algebra ℚ K] [CharZero K] hP hG in
/-- In `A_h(3)` the sum of the three chords commutes with each chord. -/
theorem commute_total_chord_three (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Commute (HorizontalAlgebra.chord K i j hij + HorizontalAlgebra.chord K i l hil +
        HorizontalAlgebra.chord K j l hjl) (HorizontalAlgebra.chord K i j hij) := by
  have h : Commute (HorizontalAlgebra.chord K i j hij)
      (HorizontalAlgebra.chord K i l hil + HorizontalAlgebra.chord K j l hjl) :=
    HorizontalAlgebra.chord_mul_add i j l hij hil hjl
  convert ((Commute.refl _).add_right h).symm using 1
  abel

/-- **Furusho's theorem, existence.** A group-like solution of the pentagon equation satisfies
both hexagon equations with `exp(c t)` for some `c`. -/
theorem exists_hexagon_of_pentagon [IsAlgClosed K] :
    ∃ c : K,
      expSeries c (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide) +
          HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)) =
        eval Φ (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide))
            (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide)) *
          expSeries c (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) *
          eval Φ (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide))
            (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) *
          expSeries c (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)) *
          eval Φ (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide))
            (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)) ∧
      expSeries c (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide) +
          HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) =
        eval Φ (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide))
            (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)) *
          expSeries c (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) *
          eval Φ (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide))
            (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) *
          expSeries c (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide)) *
          eval Φ (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide))
            (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide)) := by
  obtain ⟨γ, h2⟩ := exists_component_two_eq hG (component_one_eq_zero hP hG)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (6 * γ) (n := 2) (by norm_num)
  refine ⟨c, ?_, ?_⟩
  · rw [add_comm]
    refine (hexagonSide_eq_expSeries hP hG h2 hc ?_ ?_).symm
    · convert commute_total_chord_three (K := K) 1 2 0 (by decide) (by decide) (by decide) using 1
      rw [HorizontalAlgebra.chord_comm (k := K) (2 : Fin 3) 0,
        HorizontalAlgebra.chord_comm (k := K) (1 : Fin 3) 0]
      abel
    · convert commute_total_chord_three (K := K) 0 2 1 (by decide) (by decide) (by decide) using 1
      rw [HorizontalAlgebra.chord_comm (k := K) (2 : Fin 3) 1]
      abel
  · refine (hexagonSide_eq_expSeries hP hG h2 hc ?_ ?_).symm
    · exact commute_total_chord_three (K := K) 0 1 2 (by decide) (by decide) (by decide)
    · convert commute_total_chord_three (K := K) 0 2 1 (by decide) (by decide) (by decide) using 1
      rw [HorizontalAlgebra.chord_comm (k := K) (2 : Fin 3) 1]
      abel

/-- **Furusho's theorem, uniqueness up to sign.** A constant with which the first hexagon holds has
square `6 γ`; two such constants have the same square. -/
theorem hexagon_parameter_sq_eq {c₁ c₂ : K}
    (h₁ : expSeries c₁ (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide) +
          HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)) =
        eval Φ (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide))
            (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide)) *
          expSeries c₁ (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) *
          eval Φ (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide))
            (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) *
          expSeries c₁ (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)) *
          eval Φ (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide))
            (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)))
    (h₂ : expSeries c₂ (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide) +
          HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)) =
        eval Φ (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide))
            (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide)) *
          expSeries c₂ (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) *
          eval Φ (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide))
            (HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) *
          expSeries c₂ (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)) *
          eval Φ (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide))
            (HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide))) :
    c₁ ^ 2 = c₂ ^ 2 := by
  obtain ⟨γ, h2⟩ := exists_component_two_eq hG (component_one_eq_zero hP hG)
  set x := FreeAlgebra.ι K (0 : Fin 2)
  set y := FreeAlgebra.ι K (1 : Fin 2)
  let sf : FreeAlgebra K (Fin 2) →ₐ[K] HorizontalAlgebra K 3 :=
    HorizontalAlgebra.strandFree K (Fin.last 2)
  have hsx : sf x = HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide) := by
    simp [sf, x, HorizontalAlgebra.strandFree]
  have hsy : sf y = HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide) := by
    simp [sf, y, HorizontalAlgebra.strandFree]
  have key : ∀ c : K, expSeries c (sf x + sf y) = hexagonSide Φ c (sf y) (sf x)
      (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide)) → c ^ 2 = 6 * γ := by
    intro c h
    rw [map_hexagonSide_free hP hG c ?_ ?_, map_hexagonSide] at h
    · simp only [map_sub, map_neg, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      have h' := congrArg (coeff 2) h
      rw [coeff_two_hexagonSide hG (component_one_eq_zero hP hG) h2, add_comm (sf y) (sf x),
        left_eq_add, ← map_mul, ← map_mul, ← map_sub, ← map_smul] at h'
      have h0 : (3 * γ - c ^ 2 / 2) • (y * x - x * y) = 0 :=
        HorizontalAlgebra.strandFree_injective (k := K) (Fin.last 2) (h'.trans (map_zero sf).symm)
      have hne : y * x - x * y ≠ 0 := by
        intro hz
        have := congrArg (fun p => (FreeAlgebra.lift K
          ![!![(0 : K), 1; 0, 0], !![(0 : K), 0; 1, 0]] p) 0 0) hz
        simp [x, y] at this
      have h3 := (smul_eq_zero.1 h0).resolve_right hne
      linear_combination (-2 : K) * h3
    all_goals rw [hsx, hsy]
    · convert commute_total_chord_three (K := K) 1 2 0 (by decide) (by decide) (by decide) using 1
      rw [HorizontalAlgebra.chord_comm (k := K) (2 : Fin 3) 0,
        HorizontalAlgebra.chord_comm (k := K) (1 : Fin 3) 0]
      abel
    · convert commute_total_chord_three (K := K) 0 2 1 (by decide) (by decide) (by decide) using 1
      rw [HorizontalAlgebra.chord_comm (k := K) (2 : Fin 3) 1]
      abel
  rw [key c₁ (by rw [hsx, hsy]; exact h₁), key c₂ (by rw [hsx, hsy]; exact h₂)]

end Associator
