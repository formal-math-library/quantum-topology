import Canon.Lemmas.ComplementaryLemmas.NStepFlag.EqCrossing
import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Graded

/-!
# The degrees of the equivariant crossing maps
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag
open scoped TensorProduct

variable {r : ℕ}

/-- The part of degree `d` of the equivariant bimodule of a letter. -/
def eqStepDeg (s : ℤˣ × Fin r) (o : Option (DimSeq r)) (d : ℤ) : AddSubgroup (eqTwoStep s o).1 :=
  eqCohomDeg (plusSeq ((if s.1 = 1 then o else signedStep s o).getD emptySeq) s.2) d

/-- Degrees add up in the equivariant bimodule of a letter. -/
instance (s : ℤˣ × Fin r) (o : Option (DimSeq r)) : SetLike.GradedMonoid (eqStepDeg s o) :=
  inferInstanceAs (SetLike.GradedMonoid (deg _))

/-- The equivariant bimodule of a letter: the actions of the rings keep degrees, and it is generated
by the line over the right ring, degree by degree. -/
theorem eqStepDeg_spec {s : ℤˣ × Fin r} {o : Option (DimSeq r)} {k : DimSeq r} (ho : o = some k)
    (hk : IsValid k) (h : (signedStep s o).isSome) {d : ℤ} :
    (∀ a ∈ deg (eqRelations ((signedStep s o).getD emptySeq)) d,
      (eqTwoStep s o).2.1 a ∈ eqStepDeg s o d) ∧
    (∀ b ∈ deg (eqRelations (o.getD emptySeq)) d, (eqTwoStep s o).2.2 b ∈ eqStepDeg s o d) ∧
    (∀ y ∈ eqStepDeg s o d,
      y ∈ adjoin (deg (eqRelations (o.getD emptySeq))) (eqTwoStep s o).2.2 (eqLetterXi s o) d) := by
  subst ho
  obtain ⟨ε, i⟩ := s
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨h₁, h₂⟩ := signedStep_up h
    have hL : IsLine (plusSeq k i) i ((signedStep (1, i) (some k)).getD emptySeq) k := by
      rw [h₂]
      exact isLine_plusSeq hk h₁
    have hJ := (isFlagRing_eqCohomology _ hL.valid).mem
    have hx := series_line hL hJ
    have hl := map_series_lower hL hJ
      (eqForget_mk_X (plusSeq k i) i.castSucc ((signedStep (1, i) (some k)).getD emptySeq)
        fun _ => hL.lower)
    have hr := map_series_upper hL hJ (eqForget_mk_X (plusSeq k i) i.succ k fun _ => hL.upper)
    exact ⟨fun a ha => map_mem_deg hx hl ha, fun b hb => map_mem_deg hx hr hb,
      fun y hy => deg_le_adjoin hx hr hy⟩
  · obtain ⟨h₁, h₂⟩ := signedStep_down h
    have hL : IsLine (plusSeq ((signedStep (-1, i) (some k)).getD emptySeq) i) i k
        ((signedStep (-1, i) (some k)).getD emptySeq) := by
      rw [h₂]
      exact isLine_plusSeq_lower hk h₁
    have hJ := (isFlagRing_eqCohomology _ hL.valid).mem
    have hx := series_line hL hJ
    have hr := map_series_lower hL hJ
      (eqForget_mk_X (plusSeq ((signedStep (-1, i) (some k)).getD emptySeq) i) i.castSucc k
        fun _ => hL.lower)
    have hl := map_series_upper hL hJ
      (eqForget_mk_X (plusSeq ((signedStep (-1, i) (some k)).getD emptySeq) i) i.succ
        ((signedStep (-1, i) (some k)).getD emptySeq) fun _ => hL.upper)
    exact ⟨fun a ha => map_mem_deg hx hl ha, fun b hb => map_mem_deg hx hr hb,
      fun y hy => deg_le_adjoin hx hr hy⟩

/-- Degrees add up in the equivariant bimodule of a word of two letters. -/
instance (k : DimSeq r) (s s' : ℤˣ × Fin r) : SetLike.GradedMonoid (eqIteratedDeg k [s, s']) :=
  letI := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  letI := (eqIterated k [s']).2.1.toAlgebra
  letI : SetLike.GradedMonoid (eqIteratedDeg k [s']) :=
    inferInstanceAs (SetLike.GradedMonoid (eqStepDeg s' (some k)))
  inferInstanceAs (SetLike.GradedMonoid (tensorDeg (EqRingOf (signedAction [s'] k))
    (eqStepDeg s (signedAction [s'] k)) (eqIteratedDeg k [s'])))

/-- The equivariant bimodule of a word of two letters is spanned over the right ring by the
monomials in the lines, degree by degree. -/
theorem mem_closure_of_mem_eqIteratedDeg {k : DimSeq r} (hk : IsValid k) {s s' : ℤˣ × Fin r}
    (h : (signedAction [s, s'] k).isSome) {d : ℤ} {x : (eqIterated k [s, s']).1}
    (hx : x ∈ eqIteratedDeg k [s, s'] d) :
    x ∈ AddSubgroup.closure {y | ∃ (a c : ℕ) (b : EqCohomology k),
      b ∈ eqCohomDeg k (d - 2 * a - 2 * c) ∧
        (eqIterated k [s, s']).2.2 b * eqStrandDiagram k [s, s'] [(a, 1), (c, 1)] = y} := by
  have h' := isSome_signedStep h
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 h'
  let _ := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (eqIterated k [s']).2.1.toAlgebra
  let _ : SetLike.GradedMonoid (eqIteratedDeg k [s']) :=
    inferInstanceAs (SetLike.GradedMonoid (eqStepDeg s' (some k)))
  have h₁ {d : ℤ} := eqStepDeg_spec hk' (by simpa [hk'] using isValid_signedStep hk h') h (d := d)
  have h₂ {d : ℤ} := eqStepDeg_spec rfl hk h' (d := d)
  have := mem_closure_of_mem_tensorDeg (M := EqRingOf (signedAction [s'] k))
    (G₁ := eqStepDeg s (signedAction [s'] k)) (G₂ := eqIteratedDeg k [s'])
    (r₂ := (eqIterated k [s']).2.2) (fun hy => h₁.2.2 _ hy) (fun hy => h₂.2.2 _ hy)
    (fun hm => h₂.1 _ hm) hx
  refine (AddSubgroup.closure_mono ?_) this
  rintro _ ⟨a, c, b, hb, rfl⟩
  exact ⟨a, c, b, hb,
    congrArg ((eqIterated k [s, s']).2.2 b * ·) (eqStrandDiagram_eq_tmul k s s' a c)⟩

/-- Every element of the equivariant bimodule of a word of two letters is a sum of homogeneous
ones. -/
theorem iSup_eqIteratedDeg (k : DimSeq r) (s s' : ℤˣ × Fin r) :
    ⨆ d, eqIteratedDeg k [s, s'] d = ⊤ :=
  letI := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  letI := (eqIterated k [s']).2.1.toAlgebra
  iSup_tensorDeg (M := EqRingOf (signedAction [s'] k)) (G₁ := eqStepDeg s (signedAction [s'] k))
    (G₂ := eqIteratedDeg k [s']) iSup_deg iSup_deg

/-- **The equivariant crossing is unique**: two maps of right modules that agree on the monomials in
the lines are equal. -/
theorem ext_eqStrandDiagram {k : DimSeq r} {s s' : ℤˣ × Fin r} {T : Type*} [CommRing T]
    {ρ : EqCohomology k →+* T} {f g : (eqIterated k [s, s']).1 →+ T}
    (hf : ∀ b x, f ((eqIterated k [s, s']).2.2 b * x) = ρ b * f x)
    (hg : ∀ b x, g ((eqIterated k [s, s']).2.2 b * x) = ρ b * g x)
    (h : (signedAction [s, s'] k).isSome → ∀ a b, f (eqStrandDiagram k [s, s'] [(a, 1), (b, 1)]) =
      g (eqStrandDiagram k [s, s'] [(a, 1), (b, 1)])) : f = g := by
  by_cases hs : IsValid k ∧ (signedAction [s, s'] k).isSome
  · refine AddMonoidHom.ext fun x => ?_
    have hx : x ∈ ⨆ d, eqIteratedDeg k [s, s'] d :=
      iSup_eqIteratedDeg k s s' ▸ AddSubgroup.mem_top x
    induction hx using AddSubgroup.iSup_induction' with
    | hp d x hx =>
      refine (AddSubgroup.closure_le (K := f.eqLocus g)).2 ?_
        (mem_closure_of_mem_eqIteratedDeg hs.1 hs.2 hx)
      rintro _ ⟨a, c, b, -, rfl⟩
      exact (hf _ _).trans ((congrArg (ρ b * ·) (h hs.2 a c)).trans (hg _ _).symm)
    | h1 => rw [map_zero, map_zero]
    | hadd x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  · have := subsingleton_eqIterated (not_and_or.1 hs)
    exact AddMonoidHom.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- An equivariant diagram of two strands has twice the number of its dots as its degree. -/
theorem eqStrandDiagram_mem_eqIteratedDeg (k : DimSeq r) (s s' : ℤˣ × Fin r) (a b : ℕ) :
    eqStrandDiagram k [s, s'] [(a, 1), (b, 1)] ∈ eqIteratedDeg k [s, s'] (2 * a + 2 * b) := by
  let _ := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (eqIterated k [s']).2.1.toAlgebra
  have h (s : ℤˣ × Fin r) (o : Option (DimSeq r)) (a : ℕ) :
      eqLetterXi s o ^ a ∈ eqStepDeg s o (2 * a) := by
    have : eqLetterXi s o ∈ eqStepDeg s o 2 :=
      ⟨X (s.2.succ.castSucc, 0), isWeightedHomogeneous_X .., rfl⟩
    convert SetLike.pow_mem_graded a this using 1
    simp [mul_comm]
  have := tmul_mem_tensorDeg (M := EqRingOf (signedAction [s'] k))
    (G₁ := eqStepDeg s (signedAction [s'] k)) (G₂ := eqIteratedDeg k [s'])
    (h s (signedAction [s'] k) a) (h s' (some k) b)
  rw [eqStrandDiagram_eq_tmul]
  exact this

/-- The action of the right ring on the equivariant bimodule of a word of two letters keeps
degrees. -/
theorem right_mem_eqIteratedDeg {k : DimSeq r} (hk : IsValid k) {s s' : ℤˣ × Fin r}
    (h : (signedAction [s, s'] k).isSome) {d : ℤ} {b : EqCohomology k} (hb : b ∈ eqCohomDeg k d) :
    (eqIterated k [s, s']).2.2 b ∈ eqIteratedDeg k [s, s'] d := by
  let _ := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (eqIterated k [s']).2.1.toAlgebra
  have := tmul_mem_tensorDeg (M := EqRingOf (signedAction [s'] k)) (G₂ := eqIteratedDeg k [s'])
    (SetLike.one_mem_graded (eqStepDeg s (signedAction [s'] k)))
    ((eqStepDeg_spec rfl hk (isSome_signedStep h)).2.1 b hb)
  rw [zero_add] at this
  exact this

/-- A map of equivariant bimodules that takes the monomials in the lines to homogeneous elements has
a degree. -/
theorem map_mem_eqIteratedDeg {k : DimSeq r} {s s' t t' : ℤˣ × Fin r}
    {f : (eqIterated k [s, s']).1 →+ (eqIterated k [t, t']).1}
    (hf : ∀ b x, f ((eqIterated k [s, s']).2.2 b * x) = (eqIterated k [t, t']).2.2 b * f x) {δ : ℤ}
    (hv : (signedAction [s, s'] k).isSome → ∀ a b : ℕ,
      f (eqStrandDiagram k [s, s'] [(a, 1), (b, 1)]) ∈ eqIteratedDeg k [t, t'] (2 * a + 2 * b + δ))
    {d : ℤ} {x : (eqIterated k [s, s']).1} (hx : x ∈ eqIteratedDeg k [s, s'] d) :
    f x ∈ eqIteratedDeg k [t, t'] (d + δ) := by
  by_cases hs : IsValid k ∧ (signedAction [s, s'] k).isSome
  · by_cases ht : (signedAction [t, t'] k).isSome
    · refine (AddSubgroup.closure_le (K := (eqIteratedDeg k [t, t'] (d + δ)).comap f)).2 ?_
        (mem_closure_of_mem_eqIteratedDeg hs.1 hs.2 hx)
      rintro _ ⟨a, c, b, hb, rfl⟩
      have := SetLike.mul_mem_graded (right_mem_eqIteratedDeg hs.1 ht hb) (hv hs.2 a c)
      rw [← hf, show d - 2 * a - 2 * c + (2 * a + 2 * c + δ) = d + δ by ring] at this
      exact this
    · have := subsingleton_eqIterated (.inr ht)
      rw [Subsingleton.elim (f x) 0]
      exact zero_mem _
  · have := subsingleton_eqIterated (not_and_or.1 hs)
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _

/-- An equivariant crossing with homogeneous values has a degree. -/
theorem HasEqCrossing.exists_mem {k : DimSeq r} {s s' : ℤˣ × Fin r}
    {v : ℕ → ℕ → (eqIterated k [s', s]).1} (h : HasEqCrossing k s s' v) {δ : ℤ}
    (hv : ∀ a b : ℕ, v a b ∈ eqIteratedDeg k [s', s] (2 * a + 2 * b + δ)) :
    ∃ f : (eqIterated k [s, s']).1 →+ (eqIterated k [s', s]).1, IsEqBimodHom k f ∧
      (∀ d, ∀ x ∈ eqIteratedDeg k [s, s'] d, f x ∈ eqIteratedDeg k [s', s] (d + δ)) ∧
      ((signedAction [s, s'] k).isSome → ∀ a b,
        f (eqStrandDiagram k [s, s'] [(a, 1), (b, 1)]) = v a b) := by
  obtain ⟨f, ⟨hl, hr⟩, hf⟩ := h
  exact ⟨f, ⟨hl, hr⟩, fun d x hx => map_mem_eqIteratedDeg hr
    (fun hs a b => by rw [hf hs]; exact hv a b) hx, hf⟩

/-- The terms of the equivariant divided difference have two less than the degree of the
monomial. -/
theorem sum_eqStrandDiagram_mem (k : DimSeq r) (s s' : ℤˣ × Fin r) (a b c : ℕ) (hc : c ≤ a + b) :
    ∑ f ∈ Finset.range c, eqStrandDiagram k [s, s'] [(a + b - 1 - f, 1), (f, 1)] ∈
      eqIteratedDeg k [s, s'] (2 * a + 2 * b + -2) := by
  refine sum_mem fun f hf => ?_
  rw [Finset.mem_range] at hf
  have := eqStrandDiagram_mem_eqIteratedDeg k s s' (a + b - 1 - f) f
  rwa [show (2 * ((a + b - 1 - f : ℕ) : ℤ) + 2 * f) = 2 * a + 2 * b + -2 by omega] at this

/-- **The equivariant upward crossing has a degree**: the map of equivariant bimodules with the
values (6.8) of Khovanov and Lauda, for the orientation `1 → 2 → ⋯`, lowers degrees by two for equal
colours, raises them by two if the edge goes from `j` to `i`, and keeps them otherwise. -/
theorem exists_eqCrossing_up (k : DimSeq r) (i j : Fin r) :
    ∃ f : (eqIterated k [(1, i), (1, j)]).1 →+ (eqIterated k [(1, j), (1, i)]).1, IsEqBimodHom k f ∧
      (∀ d, ∀ x ∈ eqIteratedDeg k [(1, i), (1, j)] d, f x ∈ eqIteratedDeg k [(1, j), (1, i)]
        (d + if i = j then -2 else if (j : ℕ) + 1 = i then 2 else 0)) ∧
      ((signedAction [(1, i), (1, j)] k).isSome → ∀ a b,
        f (eqStrandDiagram k [(1, i), (1, j)] [(a, 1), (b, 1)]) =
          if i = j then
            ∑ f ∈ Finset.range a, eqStrandDiagram k [(1, j), (1, i)] [(a + b - 1 - f, 1), (f, 1)] -
              ∑ g ∈ Finset.range b, eqStrandDiagram k [(1, j), (1, i)] [(a + b - 1 - g, 1), (g, 1)]
          else if (j : ℕ) + 1 = i then
            eqStrandDiagram k [(1, j), (1, i)] [(b, 1), (a + 1, 1)] -
              eqStrandDiagram k [(1, j), (1, i)] [(b + 1, 1), (a, 1)]
          else eqStrandDiagram k [(1, j), (1, i)] [(b, 1), (a, 1)]) := by
  refine (hasEqCrossing_up k i j).exists_mem fun a b => ?_
  have h := eqStrandDiagram_mem_eqIteratedDeg k (1, j) (1, i)
  split_ifs
  · exact sub_mem (sum_eqStrandDiagram_mem k _ _ a b a (by omega))
      (sum_eqStrandDiagram_mem k _ _ a b b (by omega))
  · refine sub_mem ?_ ?_
    · convert h b (a + 1) using 2
      push_cast
      ring
    · convert h (b + 1) a using 2
      push_cast
      ring
  · convert h b a using 2
    ring

/-- **The equivariant downward crossing has a degree**: the map of equivariant bimodules with the
values (6.9) of Khovanov and Lauda, for the orientation `1 → 2 → ⋯`, lowers degrees by two for equal
colours, raises them by two if the edge goes from `i` to `j`, and keeps them otherwise. -/
theorem exists_eqCrossing_down (k : DimSeq r) (i j : Fin r) :
    ∃ f : (eqIterated k [(-1, i), (-1, j)]).1 →+ (eqIterated k [(-1, j), (-1, i)]).1,
      IsEqBimodHom k f ∧
      (∀ d, ∀ x ∈ eqIteratedDeg k [(-1, i), (-1, j)] d, f x ∈ eqIteratedDeg k [(-1, j), (-1, i)]
        (d + if i = j then -2 else if (i : ℕ) + 1 = j then 2 else 0)) ∧
      ((signedAction [(-1, i), (-1, j)] k).isSome → ∀ a b,
        f (eqStrandDiagram k [(-1, i), (-1, j)] [(a, 1), (b, 1)]) =
          if i = j then
            ∑ f ∈ Finset.range b,
                eqStrandDiagram k [(-1, j), (-1, i)] [(a + b - 1 - f, 1), (f, 1)] -
              ∑ g ∈ Finset.range a,
                eqStrandDiagram k [(-1, j), (-1, i)] [(a + b - 1 - g, 1), (g, 1)]
          else if (i : ℕ) + 1 = j then
            eqStrandDiagram k [(-1, j), (-1, i)] [(b + 1, 1), (a, 1)] -
              eqStrandDiagram k [(-1, j), (-1, i)] [(b, 1), (a + 1, 1)]
          else eqStrandDiagram k [(-1, j), (-1, i)] [(b, 1), (a, 1)]) := by
  refine (hasEqCrossing_down k i j).exists_mem fun a b => ?_
  have h := eqStrandDiagram_mem_eqIteratedDeg k (-1, j) (-1, i)
  split_ifs
  · exact sub_mem (sum_eqStrandDiagram_mem k _ _ a b b (by omega))
      (sum_eqStrandDiagram_mem k _ _ a b a (by omega))
  · refine sub_mem ?_ ?_
    · convert h (b + 1) a using 2
      push_cast
      ring
    · convert h b (a + 1) using 2
      push_cast
      ring
  · convert h b a using 2
    ring

end ComplementaryLemmas.NStepFlag
