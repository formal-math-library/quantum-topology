/-
Example points of a chart of `Y_2` and points fixed by the torus.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Coordinates
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.LociExamples
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Stack

/-!
# Example chains in the chart of the word `e f`

For every scalar `a` the chain `⟨e₁ + a f₁⟩ ⊂ ker z` of `Y_2` lies in the chart of the stacks of
the word `e f` with coordinate `a`, and for `a = 0` it is fixed by every scaling.

## Main results

* `CautisKamnitzer.exists_kernel_point`
-/

noncomputable section

open Submodule Matrix

namespace CautisKamnitzer

open Chain

/-- A scaling keeps the span of coordinate vectors. -/
theorem map_scaleEquiv_span_single {A : Type} [CommRing A] {N : ℕ} (u : Fin 2 × Fin N → Aˣ)
    (q : Set (Fin 2 × Fin N)) :
    (span A ((fun p => (Pi.single p 1 : Fin 2 × Fin N → A)) '' q)).map (scaleEquiv u).toLinearMap =
      span A ((fun p => (Pi.single p 1 : Fin 2 × Fin N → A)) '' q) := by
  have h (p : Fin 2 × Fin N) : scaleEquiv u (Pi.single p 1) =
      (u p : A) • (Pi.single p 1 : Fin 2 × Fin N → A) := funext fun x => by
    rcases eq_or_ne x p with rfl | hx
    · simp [scaleEquiv_apply]
    · simp [scaleEquiv_apply, hx]
  refine le_antisymm (map_le_iff_le_comap.2 (span_le.2 ?_)) (span_le.2 ?_)
  · rintro _ ⟨p, hp, rfl⟩
    show scaleEquiv u _ ∈
      span A ((fun p => (Pi.single p 1 : Fin 2 × Fin N → A)) '' q)
    rw [h]
    exact smul_mem _ _ (subset_span ⟨p, hp, rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨((u p)⁻¹ : Aˣ) • Pi.single p 1, ?_, ?_⟩
    · exact smul_mem _ _ (subset_span ⟨p, hp, rfl⟩)
    · show scaleEquiv u _ = _
      funext x
      rcases eq_or_ne x p with rfl | hx
      · simp [scaleEquiv_apply, Units.smul_def]
      · simp [scaleEquiv_apply, Units.smul_def, hx]

/-- Base change of the span of coordinate vectors. -/
theorem coordMap_span_single {A B : Type} [CommRing A] [CommRing B] {N : ℕ} (f : A →+* B)
    (q : Set (Fin 2 × Fin N)) :
    coordMap f (span A ((fun p => (Pi.single p 1 : Fin 2 × Fin N → A)) '' q)) =
      span B ((fun p => (Pi.single p 1 : Fin 2 × Fin N → B)) '' q) := by
  have h (p : Fin 2 × Fin N) : f ∘ (Pi.single p 1 : Fin 2 × Fin N → A) = Pi.single p 1 :=
    funext fun x => by
      rcases eq_or_ne x p with rfl | hx
      · simp
      · simp [hx]
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨v, hv, rfl⟩
    show f ∘ v ∈ span B _
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨p, hp, rfl⟩ := hv
      rw [h]
      exact subset_span ⟨p, hp, rfl⟩
    | zero =>
      convert zero_mem (span B ((fun p => (Pi.single p 1 : Fin 2 × Fin N → B)) '' q))
      simp
    | add a b _ _ ha hb =>
      rw [comp_add f a b]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [comp_smul f r a]
      exact smul_mem _ _ ha
  · rintro _ ⟨p, hp, rfl⟩
    show Pi.single p 1 ∈ coordMap f _
    rw [← h]
    exact comp_mem_coordMap (subset_span ⟨p, hp, rfl⟩)

/-- A chain of coordinate subspaces is fixed by every scaling after any base change. -/
theorem Chain.scale_map_eq_self {A B : Type} [CommRing A] [CommRing B] {N n : ℕ}
    {L : Chain A N n} (hL : ∀ k ≤ n, ∃ q : Set (Fin 2 × Fin N),
      L.member k = span A ((fun p => (Pi.single p 1 : Fin 2 × Fin N → A)) '' q))
    (f : A →+* B) {u : Fin 2 × Fin N → Bˣ} {c : Bˣ} (hu : IsShiftCompatible u c) :
    (L.map f).scale hu = L.map f := ext_member fun k hk => by
  obtain ⟨q, hq⟩ := hL k hk
  rw [member_scale, member_map, hq, coordMap_span_single, map_scaleEquiv_span_single]

/-- **The points `⟨e₁ + a f₁⟩ ⊂ ker z` of the chart of the word `e f`.** -/
theorem exists_kernel_point (a : ℂ) {w : ℕ → Fin 2} (h0 : w 0 = 0) (h1 : w 1 = 1) :
    ∃ L : Chain ℂ 2 2, L.member 2 = (⊥ : Submodule ℂ (Fin 2 × Fin 2 → ℂ)).comap (shift ℂ 2) ∧
      L.IsFramedBy (stackFrame w le_rfl) ∧
      (∀ M, (L.space 1).IsFrameMatrix (stackFrame w le_rfl 1) M → ∀ r, M (1, 0) r = a) ∧
      (a = 0 → ∀ k ≤ 2, ∃ q : Set (Fin 2 × Fin 2),
        L.member k = span ℂ ((fun p => (Pi.single p 1 : Fin 2 × Fin 2 → ℂ)) '' q)) := by
  have hli : LinearIndependent ℂ
      ![(Pi.single (0, 0) 1 + a • Pi.single (1, 0) 1 : Fin 2 × Fin 2 → ℂ), Pi.single (1, 0) 1] := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have hs : s = 0 := by simpa using congrFun h (0, 0)
    refine ⟨hs, ?_⟩
    simpa [hs] using congrFun h (1, 0)
  obtain ⟨L, hm1, hm2⟩ := exists_chain_pair
    (u := Pi.single (0, 0) 1 + a • Pi.single (1, 0) 1) (v := Pi.single (1, 0) 1)
    hli
    (by rw [map_add, map_smul, shift_two_single_zero, shift_two_single_zero, smul_zero, add_zero])
    (by rw [shift_two_single_zero]; exact zero_mem _)
  have hker : span ℂ {Pi.single (0, 0) 1 + a • Pi.single (1, 0) 1,
      (Pi.single (1, 0) 1 : Fin 2 × Fin 2 → ℂ)} =
      span ℂ {Pi.single (0, 0) 1, Pi.single (1, 0) 1} := by
    refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
    · rintro _ (rfl | rfl)
      · exact add_mem (subset_span (by simp)) (smul_mem _ _ (subset_span (by simp)))
      · exact subset_span (by simp)
    · rintro _ (rfl | rfl)
      · rw [show (Pi.single (0, 0) 1 : Fin 2 × Fin 2 → ℂ) =
          (Pi.single (0, 0) 1 + a • Pi.single (1, 0) 1) - a • Pi.single (1, 0) 1 by simp]
        exact sub_mem (subset_span (by simp)) (smul_mem _ _ (subset_span (by simp)))
      · exact subset_span (by simp)
  have hs (i : Fin 3) (r : Fin (i : ℕ)) :
      stackFrame w (le_refl 2) i r = if (r : ℕ) = 0 then (0, 0) else (1, 0) := by
    obtain ⟨r, hr⟩ := r
    have h2 : r < 2 := lt_of_lt_of_le hr (Nat.le_of_lt_succ i.2)
    interval_cases r <;> simp [stackFrame, stack, height, h0, h1, Finset.filter_singleton]
  let M₁ : Matrix (Fin 2 × Fin 2) (Fin ((1 : Fin 3) : ℕ)) ℂ :=
    Matrix.of fun x _ => (Pi.single (0, 0) 1 + a • Pi.single (1, 0) 1 : Fin 2 × Fin 2 → ℂ) x
  have hM₁ : (L.space 1).IsFrameMatrix (stackFrame w le_rfl 1) M₁ := by
    refine ⟨Matrix.ext fun r r' => ?_, ?_⟩
    · have h : (r : ℕ) < 1 := r.2
      have h' : (r' : ℕ) < 1 := r'.2
      obtain rfl : r = r' := Fin.ext (by omega)
      simp [M₁, hs]
    · rw [Matrix.range_mulVecLin, show L.space 1 = L.member 1 from rfl, hm1]
      congr 1
      ext v
      simp only [Set.mem_singleton_iff, Set.mem_range]
      exact ⟨fun h => ⟨⟨0, Nat.one_pos⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  refine ⟨L, by rw [hm2, hker, comap_shift_bot_two], fun i => ?_,
    fun M hM r => by rw [hM.unique hM₁]; simp [M₁], fun ha k hk => ?_⟩
  · fin_cases i
    · exact ⟨0, Matrix.ext fun r => r.elim0, by
        rw [Matrix.mulVecLin_zero, LinearMap.range_zero]; exact L.space_zero⟩
    · exact ⟨M₁, hM₁⟩
    · refine ⟨Matrix.of fun x r => (Pi.single (if (r : ℕ) = 0 then (0, 0) else (1, 0)) 1 :
        Fin 2 × Fin 2 → ℂ) x, Matrix.ext fun r r' => ?_, ?_⟩
      · rw [Matrix.submatrix_apply, hs]
        fin_cases r <;> fin_cases r' <;> simp
      · rw [Matrix.range_mulVecLin]
        show L.member 2 = _
        rw [hm2, hker]
        congr 1
        ext v
        constructor
        · rintro (rfl | rfl)
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
        · rintro ⟨r, rfl⟩
          fin_cases r
          exacts [Or.inl rfl, Or.inr rfl]
  · subst ha
    interval_cases k
    · exact ⟨∅, by rw [member_zero, Set.image_empty, span_empty]⟩
    · exact ⟨{(0, 0)}, by rw [hm1, Set.image_singleton, zero_smul, add_zero]⟩
    · exact ⟨{(0, 0), (1, 0)}, by rw [hm2, hker, Set.image_pair]⟩

/-- **The fixed point `⟨f₁⟩ ⊂ ker z` of the chart of the word `f e`.** -/
theorem exists_kernel_point_swapped {w : ℕ → Fin 2} (h0 : w 0 = 1) (h1 : w 1 = 0) :
    ∃ L : Chain ℂ 2 2, L.member 2 = (⊥ : Submodule ℂ (Fin 2 × Fin 2 → ℂ)).comap (shift ℂ 2) ∧
      L.IsFramedBy (stackFrame w le_rfl) ∧
      ∀ k ≤ 2, ∃ q : Set (Fin 2 × Fin 2),
        L.member k = span ℂ ((fun p => (Pi.single p 1 : Fin 2 × Fin 2 → ℂ)) '' q) := by
  obtain ⟨L, hm1, hm2⟩ := exists_chain_pair (u := Pi.single (1, 0) 1) (v := Pi.single (0, 0) 1)
    (linearIndependent_pair_of_coord (p := (1, 0)) (q := (0, 0)) (by simp) (by simp) (by simp))
    (shift_two_single_zero _) (by rw [shift_two_single_zero]; exact zero_mem _)
  have hs (i : Fin 3) (r : Fin (i : ℕ)) :
      stackFrame w (le_refl 2) i r = if (r : ℕ) = 0 then (1, 0) else (0, 0) := by
    obtain ⟨r, hr⟩ := r
    have h2 : r < 2 := lt_of_lt_of_le hr (Nat.le_of_lt_succ i.2)
    interval_cases r <;> simp [stackFrame, stack, height, h0, h1, Finset.filter_singleton]
  refine ⟨L, by rw [hm2, comap_shift_bot_two, Set.pair_comm], fun i => ?_, fun k hk => ?_⟩
  · fin_cases i
    · exact ⟨0, Matrix.ext fun r => r.elim0, by
        rw [Matrix.mulVecLin_zero, LinearMap.range_zero]; exact L.space_zero⟩
    · refine ⟨Matrix.of fun x _ => (Pi.single (1, 0) 1 : Fin 2 × Fin 2 → ℂ) x,
        Matrix.ext fun r r' => ?_, ?_⟩
      · rw [Matrix.submatrix_apply, hs]
        fin_cases r
        fin_cases r'
        simp
      · rw [Matrix.range_mulVecLin]
        show L.member 1 = _
        rw [hm1]
        congr 1
        ext v
        simp only [Set.mem_singleton_iff, Set.mem_range]
        exact ⟨fun h => ⟨⟨0, Nat.one_pos⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    · refine ⟨Matrix.of fun x r => (Pi.single (if (r : ℕ) = 0 then (1, 0) else (0, 0)) 1 :
        Fin 2 × Fin 2 → ℂ) x, Matrix.ext fun r r' => ?_, ?_⟩
      · rw [Matrix.submatrix_apply, hs]
        fin_cases r <;> fin_cases r' <;> simp
      · rw [Matrix.range_mulVecLin]
        show L.member 2 = _
        rw [hm2]
        congr 1
        ext v
        constructor
        · rintro (rfl | rfl)
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
        · rintro ⟨r, rfl⟩
          fin_cases r
          exacts [Or.inl rfl, Or.inr rfl]
  · interval_cases k
    · exact ⟨∅, by rw [member_zero, Set.image_empty, span_empty]⟩
    · exact ⟨{(1, 0)}, by rw [hm1, Set.image_singleton]⟩
    · exact ⟨{(1, 0), (0, 0)}, by rw [hm2, Set.image_pair]⟩

end CautisKamnitzer

end
