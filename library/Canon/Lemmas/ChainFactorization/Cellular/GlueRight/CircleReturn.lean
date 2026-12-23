/-
The circle of a first return.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleStates

/-!
# The circle of a first return

If a second step is the first return of a step to some of the corners of a circle, renamed, then
those corners, renamed, are its circle.

* `ChainFactorization.IsCircleList.filter_map`: the circle of a first return.
-/

namespace ChainFactorization

open List

namespace IsCircleList

variable {f f' : Equiv.Perm ℕ} {s : ℕ} {C C' : List ℕ}

/-- **The circle of a first return**: the corners that are kept, renamed. -/
theorem filter_map (h : IsCircleList f s C) (keep : ℕ → Bool) (ρ : ℕ → ℕ) {s' : ℕ}
    (hs : ((C.filter keep).map ρ).head? = some s')
    (hρ : ∀ x ∈ C, keep x = true → ∀ x' ∈ C, keep x' = true → ρ x = ρ x' → x = x')
    (hstep : ∀ x ∈ C, keep x = true → ∃ k, f' (ρ x) = ρ (f^[k + 1] x) ∧
      keep (f^[k + 1] x) = true ∧ ∀ i < k, keep (f^[i + 1] x) = false) :
    IsCircleList f' s' ((C.filter keep).map ρ) := by
  set D := (C.filter keep).map ρ with hD
  have hn : D.Nodup := (h.nodup.filter _).map_on fun x hx x' hx' e =>
    hρ x (List.mem_filter.1 hx).1 (List.mem_filter.1 hx).2 x' (List.mem_filter.1 hx').1
      (List.mem_filter.1 hx').2 e
  refine ⟨?_, hn, fun e he => ?_⟩
  · cases hDs : D with
    | nil => simp [hDs] at hs
    | cons z D' => exact ⟨D', by simp [hDs] at hs; rw [hs]⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hx
    obtain ⟨y, R, hR⟩ : ∃ y R, Q ++ (P ++ x :: Q) = y :: R := by
      cases Q with
      | nil =>
        cases P with
        | nil => exact ⟨x, [], rfl⟩
        | cons z P => exact ⟨z, P ++ [x], rfl⟩
      | cons z Q => exact ⟨z, _, rfl⟩
    have hinf : [x, y] <:+: (C ++ C).filter keep := by
      refine ⟨P, R, ?_⟩
      rw [List.filter_append, hPQ]
      simp [← hR]
    obtain ⟨A, B, hAB⟩ := hinf
    rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at hAB
    obtain ⟨A', T, hAT, -, hT⟩ := List.filter_eq_append_iff.1 hAB.symm
    obtain ⟨U, V, rfl, hU, hkx, hV⟩ := List.filter_eq_cons_iff.1 hT
    obtain ⟨N, W, rfl, hN, hky, -⟩ := List.filter_eq_cons_iff.1 hV
    have hchain : ∀ (M : List ℕ) (z : ℕ) (A T : List ℕ), C ++ C = A ++ (z :: M) ++ T →
        ∀ i (hi : i < M.length), f^[i + 1] z = M[i] := by
      intro M
      induction M with
      | nil => simp
      | cons m M ihM =>
        intro z A T hC i hi
        have hz : f z = m := by
          rw [h.step z (by
            have : z ∈ C ++ C := by rw [hC]; simp
            simpa using this)]
          exact formPerm_eq_of_infix h.nodup ⟨A, M ++ T, by simp [hC]⟩
        cases i with
        | zero => simpa using hz
        | succ i =>
          rw [Function.iterate_succ_apply, hz, ihM m (A ++ [z]) T (by simp [hC]) i
            (by simpa using hi)]
          simp
    have hC2 : C ++ C = (A' ++ U) ++ (x :: (N ++ [y])) ++ W := by simp [hAT]
    have hit := hchain (N ++ [y]) x (A' ++ U) W hC2
    obtain ⟨k, hk, hkk, hki⟩ := hstep x (List.mem_filter.1 hx).1 (List.mem_filter.1 hx).2
    have hkN : k = N.length := by
      rcases Nat.lt_trichotomy k N.length with hlt | heq | hgt
      · rw [hit k (by simp; omega), List.getElem_append_left hlt] at hkk
        exact absurd hkk (hN _ (List.getElem_mem hlt))
      · exact heq
      · have := hki N.length hgt
        rw [hit N.length (by simp), List.getElem_append_right le_rfl] at this
        simp [hky] at this
    rw [hk, hkN, hit N.length (by simp), List.getElem_append_right le_rfl]
    refine Eq.trans (b := ρ y) ?_ (formPerm_eq_of_infix hn ⟨P.map ρ, R.map ρ, ?_⟩).symm
    · simp
    · rw [hD, hPQ]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [← List.map_cons, ← hR, List.map_append, List.map_append, List.map_cons]

end IsCircleList

end ChainFactorization
