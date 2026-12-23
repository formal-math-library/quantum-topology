/-
The SO(3) state sum of glued tetrahedra as a sum over all even colours of the edges.
-/
import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StellarShapes

/-!
# The `SO(3)` state sum as a sum over all even colours

The admissibility of a colouring is carried by the reciprocal trihedral coefficients of the faces:
the colours of the two sides of a face are the same three, so a colouring with every face admissible
is admissible.  So the state sum is a sum over all maps from the edges to the even colours.

## Main results

* `TuraevViro.GluedTetrahedra.turaevViroSO3_eq_sum_colour`
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The colour of an edge does not depend on the order of its vertices. -/
theorem colour_comm (c : T.Edge → ℕ) (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    T.colour c t a b h = T.colour c t b a h.symm :=
  congrArg (fun s => c (T.edge t s)) (Subtype.ext (Finset.pair_comm a b))

/-- The colours are carried by the gluing of a face. -/
theorem colour_perm (c : T.Edge → ℕ) (f : T.Face) {a b : Fin 4} (h : a ≠ b)
    (ha : a ≠ (T.side (f, false)).2) (hb : b ≠ (T.side (f, false)).2) :
    T.colour c (T.side (f, true)).1 (T.perm f a) (T.perm f b) ((T.perm f).injective.ne h) =
      T.colour c (T.side (f, false)).1 a b h :=
  congrArg c (Quot.sound ⟨f, rfl, by simp [ha.symm, hb.symm], rfl,
    by simp [Finset.image_insert]⟩).symm

/-- The triangle of three vertices of an admissible side is admissible in any order. -/
theorem admissible_colour {r : ℕ} {c : T.Edge → ℕ} {x : T.Tet × Fin 4}
    (hx : Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2)
    {a b d : Fin 4} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (ha : a ≠ x.2) (hb : b ≠ x.2)
    (hd : d ≠ x.2) :
    Admissible r (T.colour c x.1 a b hab) (T.colour c x.1 a d had) (T.colour c x.1 b d hbd) := by
  obtain ⟨t, i⟩ := x
  obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq ha
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hb
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hd
  have h1 := T.colour_comm c t (Fin.succAbove_right_injective.ne
    (show (1 : Fin 3) ≠ 0 by decide) : i.succAbove 1 ≠ i.succAbove 0)
  have h2 := T.colour_comm c t (Fin.succAbove_right_injective.ne
    (show (2 : Fin 3) ≠ 0 by decide) : i.succAbove 2 ≠ i.succAbove 0)
  have h3 := T.colour_comm c t (Fin.succAbove_right_injective.ne
    (show (2 : Fin 3) ≠ 1 by decide) : i.succAbove 2 ≠ i.succAbove 1)
  simp only [sideColours, Admissible, Nat.even_iff] at hx ⊢
  fin_cases n <;> fin_cases m <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false]
      at hab had hbd <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h1, h2, h3] <;> omega

/-- The weight of the triangle of three vertices of a side is that of the side. -/
theorem triangleInv_colour {r : ℕ} {q : ℂˣ} (c : T.Edge → ℕ) (x : T.Tet × Fin 4) {a b d : Fin 4}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (ha : a ≠ x.2) (hb : b ≠ x.2) (hd : d ≠ x.2) :
    triangleInv r q (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2 =
      triangleInv r q (T.colour c x.1 a b hab) (T.colour c x.1 a d had)
        (T.colour c x.1 b d hbd) := by
  obtain ⟨t, i⟩ := x
  obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq ha
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hb
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hd
  have h1 := T.colour_comm c t (Fin.succAbove_right_injective.ne
    (show (1 : Fin 3) ≠ 0 by decide) : i.succAbove 1 ≠ i.succAbove 0)
  have h2 := T.colour_comm c t (Fin.succAbove_right_injective.ne
    (show (2 : Fin 3) ≠ 0 by decide) : i.succAbove 2 ≠ i.succAbove 0)
  have h3 := T.colour_comm c t (Fin.succAbove_right_injective.ne
    (show (2 : Fin 3) ≠ 1 by decide) : i.succAbove 2 ≠ i.succAbove 1)
  simp only [sideColours]
  fin_cases n <;> fin_cases m <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false]
      at hab had hbd <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h1, h2, h3] <;>
    first
    | rfl
    | exact triangleInv_swap _ _ _
    | exact triangleInv_rotate _ _ _
    | exact (triangleInv_rotate _ _ _).symm
    | exact (triangleInv_swap _ _ _).trans (triangleInv_rotate _ _ _)
    | exact (triangleInv_swap _ _ _).trans (triangleInv_rotate _ _ _).symm

/-- A colouring is admissible when it is so on the first side of every face. -/
theorem admissible_sideColours {r : ℕ} {c : T.Edge → ℕ}
    (h : ∀ f : T.Face, Admissible r (T.sideColours c (T.side (f, false))).1
      (T.sideColours c (T.side (f, false))).2.1 (T.sideColours c (T.side (f, false))).2.2)
    (x : T.Tet × Fin 4) :
    Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2 := by
  obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective x
  · exact h f
  · have key : ∀ n, ∃ p, p ≠ (T.side (f, false)).2 ∧
        (T.side (f, true)).2.succAbove n = T.perm f p := fun n =>
      ⟨(T.perm f).symm ((T.side (f, true)).2.succAbove n), fun e => Fin.succAbove_ne _ n (by
        rw [Equiv.symm_apply_eq] at e
        rw [e, T.perm_apex]), by simp⟩
    obtain ⟨p, hp, ep⟩ := key 0
    obtain ⟨q, hq, eq⟩ := key 1
    obtain ⟨s, hs, es⟩ := key 2
    have hne : ∀ {n m : Fin 3} {p q : Fin 4}, n ≠ m →
        (T.side (f, true)).2.succAbove n = T.perm f p →
        (T.side (f, true)).2.succAbove m = T.perm f q → p ≠ q := fun hnm h h' e =>
      hnm (Fin.succAbove_right_injective (h.trans (e ▸ h'.symm)))
    have hpq := hne (show (0 : Fin 3) ≠ 1 by decide) ep eq
    have hps := hne (show (0 : Fin 3) ≠ 2 by decide) ep es
    have hqs := hne (show (1 : Fin 3) ≠ 2 by decide) eq es
    simp only [sideColours, ep, eq, es, T.colour_perm c f hpq hp hq, T.colour_perm c f hps hp hs,
      T.colour_perm c f hqs hq hs]
    exact T.admissible_colour (h f) hpq hps hqs hp hq hs

/-- The even colours of a colouring of the edges. -/
def evenColours {r : ℕ} (f : T.Edge → Colour r) : T.Edge → ℕ := fun e => (f e).1

open Classical in
/-- **The state sum over all even colours.** -/
theorem turaevViroSO3_eq_sum_colour {r : ℕ} (hr : 2 ≤ r) (A : ℂˣ) :
    T.turaevViroSO3 r A = (so3TuraevViroEta r (A ^ 2) ^ 2) ^ Nat.card T.Vertex *
      ∑ f : T.Edge → Colour r,
        (∏ e, colorWeight (A ^ 2) (f e).1) *
          (∏ t : T.Tet, tetrahedronTerm r (A ^ 2)
            (T.colour (T.evenColours f) t 0 1 (by decide))
            (T.colour (T.evenColours f) t 0 2 (by decide))
            (T.colour (T.evenColours f) t 1 2 (by decide))
            (T.colour (T.evenColours f) t 2 3 (by decide))
            (T.colour (T.evenColours f) t 1 3 (by decide))
            (T.colour (T.evenColours f) t 0 3 (by decide))) *
          ∏ φ : T.Face, triangleInv r (A ^ 2)
            (T.sideColours (T.evenColours f) (T.side (φ, false))).1
            (T.sideColours (T.evenColours f) (T.side (φ, false))).2.1
            (T.sideColours (T.evenColours f) (T.side (φ, false))).2.2 := by
  unfold turaevViroSO3
  congr 1
  · congr 1
    rw [so3TuraevViroEta, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg r)]
    simp
  rw [← Finset.sum_filter_of_ne (p := fun f : T.Edge → Colour r =>
    T.evenColours f ∈ T.admissibleColourings r) (fun f _ hne => ?_)]
  · refine Finset.sum_bij' (fun c hc e => (⟨c e, ?_⟩ : Colour r)) (fun f _ => T.evenColours f)
      ?_ ?_ (fun c hc => rfl) (fun f hf => funext fun e => rfl) fun c hc => ?_
    · simp only [Finset.mem_filter, admissibleColourings, Fintype.mem_piFinset,
        Finset.mem_range] at hc
      simp only [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨by have := hc.1.1 e; omega, hc.2 e⟩
    · exact fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).1⟩
    · intro f hf
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hf).2, fun e => ?_⟩
      exact (Finset.mem_filter.1 (f e).2).2
    · simp only [Finset.mem_filter, admissibleColourings, Fintype.mem_piFinset,
        Finset.mem_range] at hc
      have adm := hc.1.2
      unfold kauffmanLinsWeight
      rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun e _ => ?_
          rw [Canon.colorWeight, ← qInt_natCast_eq_other]
          push_cast
          rfl
        · refine Finset.prod_congr rfl fun t _ => ?_
          rw [tet_eq_other, tetrahedronTerm, if_pos]
          · rfl
          have a0 := adm (t, 0)
          have a1 := adm (t, 1)
          have a2 := adm (t, 2)
          have a3 := adm (t, 3)
          simp only [sideColours, Admissible, Nat.even_iff] at a0 a1 a2 a3
          simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff]
          norm_num [Fin.succAbove, Fin.lt_def, show Fin.succ (2 : Fin 3) = 3 from rfl,
            show Fin.castSucc (2 : Fin 3) = 2 from rfl] at a0 a1 a2 a3
          simp only [evenColours, colour] at *
          omega
      · refine Finset.prod_congr rfl fun φ _ => ?_
        have h := adm (T.side (φ, false))
        rw [admissible_iff_other hr] at h
        rw [triangleInv, if_pos (by exact h), theta_eq_other]
        congr 1
        exact thetaCoefficient_comp_perm (A ^ 2) ![_, _, _] (Equiv.swap 0 2)
  · by_contra hn
    apply hne
    obtain ⟨φ, hφ⟩ : ∃ φ : T.Face, ¬ Admissible r
        (T.sideColours (T.evenColours f) (T.side (φ, false))).1
        (T.sideColours (T.evenColours f) (T.side (φ, false))).2.1
        (T.sideColours (T.evenColours f) (T.side (φ, false))).2.2 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      refine hn (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun e => Finset.mem_range.2 ?_,
        T.admissible_sideColours hall⟩)
      have h := Finset.mem_Iic.1 (Finset.mem_filter.1 (f e).2).1
      simp only [evenColours]
      omega
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ φ) (if_neg ?_))
    exact fun h => hφ ((admissible_iff_other hr _ _ _).2 h)

end TuraevViro.GluedTetrahedra

end
