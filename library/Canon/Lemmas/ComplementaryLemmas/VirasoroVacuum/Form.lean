import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Basic

/-!
# The contravariant form of a vacuum representation

A vacuum representation of the Virasoro algebra has a symmetric bilinear form for which `L n` and
`L (-n)` are adjoint.
-/

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A symmetric bilinear form for which `L n` and `L (-n)` are adjoint, with the value `1` on the
vacuum. -/
structure IsContravariant (L : ℤ → Module.End ℂ V) (Ω : V) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  apply_vacuum : B Ω Ω = 1
  adjoint : ∀ n u v, B (L n u) v = B u (L (-n) v)
  symm : ∀ u v, B u v = B v u

/-- The vector `L n₁ ⋯ L nₖ v`. -/
def word (L : ℤ → Module.End ℂ V) (v : V) (l : List ℤ) : V := l.foldr (fun n v => L n v) v

theorem word_nil (L : ℤ → Module.End ℂ V) (v : V) : word L v [] = v := rfl

theorem word_cons (L : ℤ → Module.End ℂ V) (v : V) (n : ℤ) (l : List ℤ) :
    word L v (n :: l) = L n (word L v l) := rfl

theorem word_append (L : ℤ → Module.End ℂ V) (v : V) (l m : List ℤ) :
    word L v (l ++ m) = word L (word L v m) l := List.foldr_append

theorem word_add (L : ℤ → Module.End ℂ V) (v w : V) (l : List ℤ) :
    word L (v + w) l = word L v l + word L w l := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [word_cons, word_cons, word_cons, ih, map_add]

theorem word_smul (L : ℤ → Module.End ℂ V) (a : ℂ) (v : V) (l : List ℤ) :
    word L (a • v) l = a • word L v l := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [word_cons, word_cons, ih, map_smul]

/-- The adjoint word `L (-nₖ) ⋯ L (-n₁)`. -/
def adjoint (l : List ℤ) : List ℤ := (l.map Neg.neg).reverse

theorem adjoint_append (l m : List ℤ) : adjoint (l ++ m) = adjoint m ++ adjoint l := by
  rw [adjoint, List.map_append, List.reverse_append, adjoint, adjoint]

theorem adjoint_cons (n : ℤ) (l : List ℤ) : adjoint (n :: l) = adjoint l ++ [-n] := by
  rw [adjoint, List.map_cons, List.reverse_cons, adjoint]

theorem adjoint_adjoint (l : List ℤ) : adjoint (adjoint l) = l := by
  rw [adjoint, adjoint, List.map_reverse, List.reverse_reverse, List.map_map]
  simp

namespace IsVacuum

variable {L : ℤ → Module.End ℂ V} {c : ℂ} {Ω : V} (H : IsVacuum L c Ω)

include H

theorem apply_word_swap {ε : V →ₗ[ℂ] ℂ} (u w : List ℤ) (m n : ℤ) :
    ε (word L Ω (u ++ m :: n :: w)) = ε (word L Ω (u ++ n :: m :: w)) +
      ((m - n : ℤ) : ℂ) * ε (word L Ω (u ++ (m + n) :: w)) +
        (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) * (c / 12) else 0) * ε (word L Ω (u ++ w)) := by
  simp only [word_append, word_cons]
  rw [H.commutator m n, word_add, word_add, word_smul, word_smul, map_add, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]

/-- The vacuum expectation value of a word is the one of its adjoint. -/
theorem apply_word_adjoint {ε : V →ₗ[ℂ] ℂ} (hε : ∀ n ≤ 0, ∀ v, ε (L n v) = 0) (l : List ℤ) :
    ε (word L Ω (adjoint l)) = ε (word L Ω l) := by
  induction hk : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    let d : List ℤ → ℂ := fun l => ε (word L Ω (adjoint l)) - ε (word L Ω l)
    have hswap (u w : List ℤ) (m n : ℤ) (h : (u ++ m :: n :: w).length = k) :
        d (u ++ m :: n :: w) = d (u ++ n :: m :: w) := by
      have hadj (u w : List ℤ) (m n : ℤ) : adjoint (u ++ m :: n :: w) =
          adjoint w ++ -n :: -m :: adjoint u := by
        simp [adjoint_append, adjoint_cons]
      have hadj' : adjoint (u ++ (m + n) :: w) = adjoint w ++ (-n + -m) :: adjoint u := by
        simp [adjoint_append, adjoint_cons]
      have h1 := ih _ (by simp at h ⊢; omega) (u ++ (m + n) :: w) rfl
      have h2 := ih _ (by simp at h ⊢; omega) (u ++ w) rfl
      rw [hadj'] at h1
      rw [adjoint_append] at h2
      simp only [d]
      rw [hadj, hadj, H.apply_word_swap (adjoint w), H.apply_word_swap u, h1, h2]
      have hκ : (if -n + -m = 0 then (((-n) ^ 3 - -n : ℤ) : ℂ) * (c / 12) else 0) =
          if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) * (c / 12) else 0 := by
        split_ifs with h h' h'
        · rw [show -n = m by omega]
        · omega
        · omega
        · rfl
      rw [hκ]
      push_cast
      ring
    have hmove (u w : List ℤ) (m : ℤ) (h : (u ++ m :: w).length = k) :
        d (u ++ m :: w) = d (u ++ w ++ [m]) := by
      induction w generalizing u with
      | nil => simp
      | cons n w ihw =>
        have h' := ihw (u ++ [n]) (by simp at h ⊢; omega)
        rw [hswap u w m n h]
        simpa using h'
    have hzero (l : List ℤ) : word L 0 l = 0 := by
      have h := word_smul L 0 0 l
      rwa [zero_smul, zero_smul] at h
    refine sub_eq_zero.1 (show d l = 0 from ?_)
    cases l with
    | nil => exact sub_self _
    | cons m l =>
      rcases le_or_gt m 0 with hm | hm
      · simp only [d]
        rw [adjoint_cons, word_append, word_cons, word_nil, H.apply_vacuum _ (by omega), hzero,
          word_cons, hε m hm, map_zero, sub_zero]
      · have h := hmove [] l m hk
        rw [List.nil_append, List.nil_append] at h
        rw [h]
        simp only [d]
        rw [show adjoint (l ++ [m]) = -m :: adjoint l from adjoint_append l [m], word_cons,
          hε _ (by omega), word_append, word_cons, word_nil, H.apply_vacuum _ (by omega), hzero,
          map_zero, sub_zero]

/-- **The contravariant form.** -/
theorem exists_isContravariant : ∃ B, IsContravariant L Ω B := by
  obtain ⟨ε, hΩ, hε⟩ := H.exists_coefficient
  let E : (List ℤ →₀ ℂ) →ₗ[ℂ] V := Finsupp.linearCombination ℂ (word L Ω)
  have hE (l : List ℤ) : E (Finsupp.single l 1) = word L Ω l := by
    rw [Finsupp.linearCombination_single, one_smul]
  let D : (List ℤ →₀ ℂ) →ₗ[ℂ] V →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun l =>
    { toFun := fun v => ε (word L v (adjoint l))
      map_add' := fun v w => by rw [word_add, map_add]
      map_smul' := fun a v => by rw [word_smul, map_smul, RingHom.id_apply] }
  have hD (l : List ℤ) (v : V) : D (Finsupp.single l 1) v = ε (word L v (adjoint l)) := by
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have hED : D.compl₂ E = (D.compl₂ E).flip := Finsupp.lhom_ext' fun l => LinearMap.ext_ring <|
    Finsupp.lhom_ext' fun m => LinearMap.ext_ring <| by
      change D (Finsupp.single l 1) (E (Finsupp.single m 1)) =
        D (Finsupp.single m 1) (E (Finsupp.single l 1))
      rw [hE, hE, hD, hD, ← word_append, ← word_append, ← H.apply_word_adjoint hε, adjoint_append,
        adjoint_adjoint]
  have hsurj : LinearMap.range E = ⊤ := H.eq_top _ ⟨_, hE []⟩ (by
    rintro n _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | single l a =>
      refine ⟨Finsupp.single (n :: l) a, ?_⟩
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, word_cons, map_smul])
  obtain ⟨s, hs⟩ := E.exists_rightInverse_of_surjective hsurj
  have hsE (v : V) : E (s v) = v := LinearMap.congr_fun hs v
  have hsym (x y : List ℤ →₀ ℂ) : D x (E y) = D y (E x) := LinearMap.congr_fun₂ hED x y
  have hB (x : List ℤ →₀ ℂ) (v : V) : D (s (E x)) v = D x v := by
    rw [← hsE v, hsym, hsE, hsym, hsE]
  refine ⟨D ∘ₗ s, ?_, fun n u v => ?_, fun u v => ?_⟩
  · rw [← word_nil L Ω, ← hE, LinearMap.comp_apply, hB, hD, hE]
    exact hΩ
  · have h (x : List ℤ →₀ ℂ) : D (s (L n (E x))) v = D x (L (-n) v) := by
      induction x using Finsupp.induction_linear with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | single l a =>
        rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
          map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hE, ← word_cons, ← hE, hB,
          hD, hD, adjoint_cons, word_append]
        rfl
    rw [← hsE u, LinearMap.comp_apply, LinearMap.comp_apply, h, hB]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hsE u, ← hsE v, hB, hB, hsym]

end IsVacuum

end ComplementaryLemmas.VirasoroVacuum
