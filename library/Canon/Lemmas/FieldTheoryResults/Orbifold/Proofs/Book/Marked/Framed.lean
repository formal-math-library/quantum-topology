/-
Closed braids with given blackboard framings and a set of the first page carried along.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Kink
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Radial

/-!
# Any framing by kinks

Kinks on the closed braid of a word give every component any integer on the diagonal of the
linking matrix.  The isotopy of space that makes them moves a set of the first page that lies
between the slots outwards by the number of the new strands, so it keeps its place in the row of
the slots.

## Main results

* `FieldTheoryResults.Orbifold.exists_framedBraid`: the closed braid with the given diagonal.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension ReshetikhinTuraev
open scoped ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- An isotopy relative to a set is an isotopy. -/
theorem isAmbientIsotopyRel_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} {H : ℝ → E → E} (h : IsAmbientIsotopyRel B H) : IsAmbientIsotopyRel ∅ H :=
  ⟨h.1, h.2.1, fun u => ⟨(h.2.2 u).1, by simp, mapsTo_empty _ _, fun _ _ => notMem_empty _⟩⟩

/-- **Any framing.**  For integers `κ c` there is an isotopy of space that carries the closed braid
of `w`, up to a change of parameters, to the closed braid of a word with `j` more strands in which
the component `c` has the diagonal entry `κ c`, and a set `S` of the first page between the slots
to its translate by `j`; each slot stays on its component. -/
theorem exists_framedBraid {n m : ℕ} {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hS4 : ∀ p ∈ S, 1 / 4 ≤ p.1) (w : List (Fin (n - 1) × Bool)) {f : Fin m → Fin n}
    (hf : ∀ x, ∃! c, (strandPerm w).SameCycle (f c) x)
    (hoff : ∀ i : Fin n, ((n : ℝ) - i.val, (0 : ℝ)) ∉ S) (κ : Fin m → ℤ) :
    ∃ (j : ℕ) (w' : List (Fin (n + j - 1) × Bool)) (f' : Fin m → Fin (n + j))
      (hf' : ∀ x, ∃! c, (strandPerm w').SameCycle (f' c) x),
      (∀ c, linkingMatrix w' (Component.mk _ (f' c)) (Component.mk _ (f' c)) = κ c) ∧
      (∀ (x : Fin n) c, (strandPerm w).SameCycle (f c) x →
        (strandPerm w').SameCycle (f' c) ⟨x.val, by omega⟩) ∧
      ∃ (H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (φ : Fin m → ℝ → ℝ),
        (∀ c, ContDiff ℝ ∞ (φ c) ∧ (∀ t, 0 < deriv (φ c) t) ∧
          ∀ t, φ c (t + 2 * Real.pi) = φ c t + 2 * Real.pi) ∧
        IsAmbientIsotopyRel ∅ H ∧
        (∀ c t, H 1 (closedBraid w f hf c t) = closedBraid w' f' hf' c (φ c t)) ∧
        ∀ p ∈ S, H 1 (cyl p 0) = cyl (p.1 + j, p.2) 0 := by
  classical
  suffices key : ∀ (d n : ℕ) (S : Set (ℝ × ℝ)) (w : List (Fin (n - 1) × Bool))
      (f : Fin m → Fin n) (hf : ∀ x, ∃! c, (strandPerm w).SameCycle (f c) x),
      IsCompact S → (∀ p ∈ S, 1 / 4 ≤ p.1) → (∀ i : Fin n, ((n : ℝ) - i.val, (0 : ℝ)) ∉ S) →
      (∑ c, (κ c - linkingMatrix w (Component.mk _ (f c)) (Component.mk _ (f c))).natAbs = d) →
      ∃ (j N : ℕ) (_ : N = n + j) (w' : List (Fin (N - 1) × Bool)) (f' : Fin m → Fin N)
        (hf' : ∀ x, ∃! c, (strandPerm w').SameCycle (f' c) x),
        (∀ c, linkingMatrix w' (Component.mk _ (f' c)) (Component.mk _ (f' c)) = κ c) ∧
        (∀ (x : Fin n) c, (strandPerm w).SameCycle (f c) x →
          (strandPerm w').SameCycle (f' c) ⟨x.val, by omega⟩) ∧
        ∃ (H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (φ : Fin m → ℝ → ℝ),
          (∀ c, ContDiff ℝ ∞ (φ c) ∧ (∀ t, 0 < deriv (φ c) t) ∧
            ∀ t, φ c (t + 2 * Real.pi) = φ c t + 2 * Real.pi) ∧
          IsAmbientIsotopyRel ∅ H ∧
          (∀ c t, H 1 (closedBraid w f hf c t) = closedBraid w' f' hf' c (φ c t)) ∧
          ∀ p ∈ S, H 1 (cyl p 0) = cyl (p.1 + j, p.2) 0 by
    obtain ⟨j, N, rfl, w', f', hf', hκ, hx, H, φ, hrest⟩ := key _ n S w f hf hS hS4 hoff rfl
    exact ⟨j, w', f', hf', hκ, hx, H, φ, hrest⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro n S w f hf hS hS4 hoff hd
  by_cases hall : ∀ c, linkingMatrix w (Component.mk _ (f c)) (Component.mk _ (f c)) = κ c
  · exact ⟨0, n, rfl, w, f, hf, hall, fun _ _ h => h, fun _ x => x,
      fun _ t => t, fun _ => ⟨contDiff_id, fun t => by simp, fun t => rfl⟩,
      IsAmbientIsotopyRel.refl ∅, fun _ _ => rfl, fun p _ => by simp⟩
  push Not at hall
  obtain ⟨c₀, hc₀⟩ := hall
  let b : Bool := decide (linkingMatrix w (Component.mk _ (f c₀)) (Component.mk _ (f c₀)) < κ c₀)
  obtain ⟨w₁, hf₁, hx₁, hdiag, ψ, φ₁, hφ₁, hψ, hψ1⟩ :=
    exists_kink hS (fun p hp => by linarith [hS4 p hp]) w hf (f c₀) b hoff
  -- the move away from the axis by one slot
  obtain ⟨h, g, -, -, hh, hall'⟩ := exists_radial_shift zero_le_one
  obtain ⟨hs, hm, hp0, H₀, hH₀, hH₀1⟩ := hall' h (List.mem_cons_self ..)
  set S₁ := (fun p : ℝ × ℝ => (p.1 + 1, p.2)) '' S
  have hS₁ : IsCompact S₁ := hS.image (by fun_prop)
  have hS₁4 : ∀ p ∈ S₁, 1 / 4 ≤ p.1 := by
    rintro _ ⟨p, hp, rfl⟩
    linarith [hS4 p hp]
  have hoff₁ : ∀ i : Fin (n + 1), (((n + 1 : ℕ) : ℝ) - i.val, (0 : ℝ)) ∉ S₁ := by
    rintro i ⟨p, hp, e⟩
    simp only [Prod.mk.injEq] at e
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last] at e
      push_cast at e
      linarith [e.1, hS4 p hp]
    | cast i =>
      refine hoff i ?_
      simp only [Fin.val_castSucc] at e
      push_cast at e
      convert hp using 1
      ext <;> simp only <;> linarith [e.1, e.2]
  -- the distance to the goal falls
  have hcyc : ∀ c, (strandPerm w).SameCycle (f c) (f c₀) ↔ c = c₀ := fun c =>
    ⟨fun h => eq_of_sameCycle_base hf h, fun h => h ▸ Equiv.Perm.SameCycle.refl _ _⟩
  have hlt : ∑ c, (κ c - linkingMatrix w₁ (Component.mk _ (f c).castSucc)
      (Component.mk _ (f c).castSucc)).natAbs < d := by
    rw [← hd]
    refine Finset.sum_lt_sum (fun c _ => ?_) ⟨c₀, Finset.mem_univ _, ?_⟩
    · rw [hdiag c]
      by_cases hc : c = c₀
      · subst hc
        rw [if_pos ((hcyc c).2 rfl)]
        by_cases hb : linkingMatrix w (Component.mk _ (f c)) (Component.mk _ (f c)) < κ c <;>
          simp only [b, hb, decide_true, decide_false, if_true, Bool.false_eq_true, if_false] <;>
          omega
      · rw [if_neg (fun h => hc ((hcyc c).1 h)), add_zero]
    · rw [hdiag c₀, if_pos ((hcyc c₀).2 rfl)]
      by_cases hb : linkingMatrix w (Component.mk _ (f c₀)) (Component.mk _ (f c₀)) < κ c₀ <;>
        simp only [b, hb, decide_true, decide_false, if_true, Bool.false_eq_true, if_false] <;>
        omega
  obtain ⟨j, N, hN, w', f', hf', hκ, hx, H, φ, hφ, hH, hH1, hHS⟩ :=
    ih _ hlt (n + 1) S₁ w₁ (fun c => (f c).castSucc) hf₁ hS₁ hS₁4 hoff₁ rfl
  refine ⟨1 + j, N, by omega, w', f', hf', hκ,
    fun x c h => hx x.castSucc c (hx₁ x c h),
    fun u x => H u (ψ u (H₀ u x)), fun c t => φ c (φ₁ c t),
    fun c => ⟨(hφ c).1.comp (hφ₁ c).1, fun t => ?_, fun t => ?_⟩,
    (hH₀.comp (isAmbientIsotopyRel_empty hψ)).comp hH, fun c t => ?_, fun p hp => ?_⟩
  · have h2 := (((hφ c).1.differentiable (by simp)) (φ₁ c t)).hasDerivAt.comp t
      (((hφ₁ c).1.differentiable (by simp)) t).hasDerivAt
    show 0 < deriv (φ c ∘ φ₁ c) t
    rw [h2.deriv]
    exact mul_pos ((hφ c).2.1 _) ((hφ₁ c).2.1 t)
  · simp only [(hφ₁ c).2.2, (hφ c).2.2]
  · simp only
    rw [closedBraid_apply, hH₀1 _ _ (lt_of_lt_of_le one_pos (one_le_strandPos_fst w _ _)),
      hh _ (by linarith [one_le_strandPos_fst w (f c) (minimalPeriod (strandPerm w) (f c) * t)]),
      hψ1 c t, hH1]
  · simp only
    rw [hH₀1 _ _ (by linarith [hS4 p hp]), hh _ (hS4 p hp),
      eqOn_pageSet hS₁ hψ 1 ⟨_, ⟨p, hp, rfl⟩, rfl⟩, id_eq, hHS _ ⟨p, hp, rfl⟩]
    congr 2
    push_cast
    ring

end FieldTheoryResults.Orbifold

end
