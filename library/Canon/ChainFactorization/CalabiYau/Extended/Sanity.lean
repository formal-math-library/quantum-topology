import Canon.ChainFactorization.CalabiYau.Extended
import Canon.ChainFactorization.CalabiYau.AssociatedCategory
import Canon.Models.ChainFactorization.CalabiYau.CircleCohomology
import Canon.Models.ChainFactorization.CalabiYau.Thickening
import Canon.Lemmas.ChainFactorization.CalabiYau.DiscFunctional
import Canon.Lemmas.ChainFactorization.CalabiYau.EmptySequence
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology
import Canon.Lemmas.FurtherTheory.Costello.UnitLaw
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscCells

/-!
# Unital extended Calabi–Yau A∞ categories: tests and examples

The main example has the ground ring at every sequence of intervals, in degree zero; it is the
category with any set of objects in which every morphism module is the ground ring, with the
product as composition and as pairing.  The example of dimension one is the cohomology ring of a
circle, `K[ε]` with `ε` of degree `-1` and trace `1`.
-/

namespace ChainFactorization.ExtendedSanity

universe w u v

open CategoryTheory
open DerivedExtension (GComplex)
open scoped TensorProduct

noncomputable section

variable {Λ : Type u}

section Combinatorics

/-- The end of an interval is kept as well as its start. -/
theorem isEmpty_of_target_ne {a b c : Λ} (h : b ≠ c) : IsEmpty (IntervalPerm [(a, b)] [(a, c)]) :=
  ⟨fun σ => by
    have := σ.get_equiv ⟨0, by simp⟩
    simp at this
    exact h this.symm⟩

/-- Two intervals with the same label can be exchanged, and this is no identity. -/
theorem swap_ne_refl (p : Λ × Λ) :
    IntervalPerm.swap [p] [p] ≠ IntervalPerm.refl [p, p] := fun h => by
  have := congrArg (fun σ : IntervalPerm [p, p] [p, p] => (σ.equiv ⟨0, by simp⟩).1) h
  change (1 : ℕ) = 0 at this
  omega

/-- Labels must be kept: no permutation carries `(a, b)` to `(b, a)` for different objects. -/
theorem isEmpty_of_label_ne {a b : Λ} (h : a ≠ b) : IsEmpty (IntervalPerm [(a, b)] [(b, a)]) :=
  ⟨fun σ => by
    have := σ.get_equiv ⟨0, by simp⟩
    have h0 : σ.equiv ⟨0, by simp⟩ = ⟨0, by simp⟩ :=
      Fin.ext (by have := (σ.equiv ⟨0, by simp⟩).2; simp at this ⊢)
    rw [h0] at this
    simp at this
    exact h this.1.symm⟩

/-- A permutation keeps the number of intervals. -/
theorem length_eq {α β : List (Λ × Λ)} (σ : IntervalPerm α β) : α.length = β.length :=
  Fin.equiv_iff_eq.1 ⟨σ.equiv⟩

/-- Two sequences are related by a permutation exactly if every interval occurs in them equally
often. -/
theorem nonempty_iff_perm {α β : List (Λ × Λ)} : Nonempty (IntervalPerm α β) ↔ α.Perm β := by
  refine ⟨fun ⟨σ⟩ => ?_, fun h => ?_⟩
  · have h : ((List.finRange α.length).map σ.equiv).Perm (List.finRange β.length) :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.equiv.injective)
        (List.nodup_finRange _)).2 fun i => by simp [σ.equiv.surjective i]
    have h' := h.map β.get
    rwa [List.map_map, List.map_get_finRange, show β.get ∘ σ.equiv = α.get from
      funext σ.get_equiv, List.map_get_finRange] at h'
  · induction h with
    | nil => exact ⟨IntervalPerm.refl _⟩
    | cons x _ h => exact h.map (IntervalPerm.append (IntervalPerm.refl [x]))
    | swap x y l => exact ⟨(IntervalPerm.swap [y] [x]).append (IntervalPerm.refl l)⟩
    | trans _ _ h₁ h₂ => exact h₁.elim fun σ => h₂.map σ.trans

/-- A sequence of intervals is a boundary without circles, and its permutations are the
identifications of such boundaries. -/
theorem bijective_boundaryIso (α β : List (Λ × Λ)) :
    Function.Bijective (IntervalPerm.boundaryIso (α := α) (β := β)) :=
  ⟨fun _ _ h => IntervalPerm.ext (congrArg BoundaryIso.intervals h), fun ⟨_, i, hs, ht⟩ =>
    ⟨⟨i, fun o => Prod.ext (hs o) (ht o)⟩, congrArg (fun c : Fin 0 ≃ Fin 0 =>
      (⟨c, i, hs, ht⟩ : BoundaryIso (openBoundary α) (openBoundary β))) (Subsingleton.elim _ _)⟩⟩

end Combinatorics

section Laws

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim)

/-- The units are cycles. -/
theorem d_unit (a : Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ [])) :
    Φ.d (α ++ [(a, a)]) (Φ.act (.unit a) α x) = Φ.act (.unit a) α (Φ.d (α ++ []) x) := by
  refine (Φ.d_act (.unit a) α x).trans ?_
  simp [Disc.deg, IntervalFunctor.discBoundary]
  exact add_zero _

/-- The binary operation is a chain map. -/
theorem d_mult_two (a b c : Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ [(a, b), (b, c)])) :
    Φ.d (α ++ [(a, c)]) (Φ.act (.mult [a, b, c] (Nat.le_refl 3)) α x) =
      Φ.act (.mult [a, b, c] (Nat.le_refl 3)) α (Φ.d (α ++ [(a, b), (b, c)]) x) := by
  refine (Φ.d_act (.mult [a, b, c] (Nat.le_refl 3)) α x).trans ?_
  simp [Disc.deg, IntervalFunctor.discBoundary, IntervalFunctor.relationSum, Finset.sum_range_succ]
  exact add_zero _

/-- The pairing is closed of degree `dim`. -/
theorem pairing_closed (a b : Λ) (α : List (Λ × Λ)) {p : ℤ}
    {x : Φ.obj (α ++ [(a, b), (b, a)])} (hx : x ∈ Φ.deg (α ++ [(a, b), (b, a)]) p) :
    Φ.act (.pairing a b) α x ∈ Φ.deg (α ++ []) (p + dim) ∧
      Φ.d (α ++ []) (Φ.act (.pairing a b) α x) =
        dim.negOnePow • Φ.act (.pairing a b) α (Φ.d (α ++ [(a, b), (b, a)]) x) := by
  refine ⟨Φ.act_mem (.pairing a b) α hx, ?_⟩
  refine (Φ.d_act (.pairing a b) α x).trans ?_
  simp [Disc.deg, IntervalFunctor.discBoundary]
  exact add_zero _

/-- With the pairing symmetric and the zigzag the copairing is determined: exchanging its two
intervals multiplies it by `(-1) ^ dim`. -/
theorem copairing_symm (a b : Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ [])) :
    (Φ.perm ((IntervalPerm.refl α).append (IntervalPerm.swap [(a, b)] [(b, a)]))
        (Φ.act (.copairing a b) α x) : Φ.obj (α ++ [(b, a), (a, b)])) =
      dim.negOnePow • (Φ.act (.copairing b a) α x : Φ.obj (α ++ [(b, a), (a, b)])) :=
  Φ.copairing_symm a b α x

/-- The relation of four objects is associativity up to homotopy, the two bracketings with
opposite signs, whatever the operations are. -/
theorem relationSum_four (F : IntervalFunctor.{w, u, v} K Λ)
    (act : ∀ (g : Disc Λ) (α : List (Λ × Λ)), F.obj (α ++ g.source) →ₗ[K] F.obj (α ++ g.target))
    (a b c e : Λ) (α : List (Λ × Λ)) (x : F.obj (α ++ arcs [a, b, c, e])) :
    F.relationSum act [a, b, c, e] (by simp) α x =
      F.relationTerm act [a, b, c, e] (by simp) 0 2 (by simp) (by omega) (by simp) α x -
        F.relationTerm act [a, b, c, e] (by simp) 1 2 (by simp) (by omega) (by simp) α x := by
  simp [IntervalFunctor.relationSum, Finset.sum_range_succ, sub_eq_add_neg,
    Int.negOnePow_even 2 even_two]

/-- The relation of five objects: of the five terms those with a block of three at either end and
that with a block of two in the middle have the sign opposite to the other two, so both exponents
`r` and `s t` count. -/
theorem relationSum_five (F : IntervalFunctor.{w, u, v} K Λ)
    (act : ∀ (g : Disc Λ) (α : List (Λ × Λ)), F.obj (α ++ g.source) →ₗ[K] F.obj (α ++ g.target))
    (a b c e f : Λ) (α : List (Λ × Λ)) (x : F.obj (α ++ arcs [a, b, c, e, f])) :
    F.relationSum act [a, b, c, e, f] (by simp) α x =
      F.relationTerm act [a, b, c, e, f] (by simp) 0 2 (by simp) (by omega) (by simp) α x -
        F.relationTerm act [a, b, c, e, f] (by simp) 1 2 (by simp) (by omega) (by simp) α x +
        F.relationTerm act [a, b, c, e, f] (by simp) 2 2 (by simp) (by omega) (by simp) α x -
        F.relationTerm act [a, b, c, e, f] (by simp) 0 3 (by simp) (by omega) (by simp) α x -
        F.relationTerm act [a, b, c, e, f] (by simp) 1 3 (by simp) (by omega) (by simp) α x := by
  simp [IntervalFunctor.relationSum, Finset.sum_range_succ, Int.negOnePow_even 4 (by decide),
    Int.negOnePow_even 2 even_two, Int.negOnePow_odd 3 (by decide)]
  abel

/-- The boundary of the operation on three morphisms is minus the difference of the two
bracketings, whatever the operations are. -/
theorem discBoundary_three (F : IntervalFunctor.{w, u, v} K Λ)
    (act : ∀ (g : Disc Λ) (α : List (Λ × Λ)), F.obj (α ++ g.source) →ₗ[K] F.obj (α ++ g.target))
    (a b c e : Λ) (α : List (Λ × Λ)) (x : F.obj (α ++ arcs [a, b, c, e])) :
    (F.discBoundary act (.mult [a, b, c, e] (Nat.le_succ 3)) α x : F.obj (α ++ [(a, e)])) =
      F.relationTerm act [a, b, c, e] (by simp) 1 2 (by simp) (by omega) (by simp) α x -
        F.relationTerm act [a, b, c, e] (by simp) 0 2 (by simp) (by omega) (by simp) α x := by
  refine (congrArg Neg.neg (relationSum_four F act a b c e α x)).trans ?_
  exact neg_sub _ _

/-- So the product is associative in homology: on a cycle the two bracketings differ by a
boundary. -/
theorem bracketings_sub_mem_range (a b c e : Λ) (α : List (Λ × Λ))
    {x : Φ.obj (α ++ arcs [a, b, c, e])} (hx : Φ.d (α ++ arcs [a, b, c, e]) x = 0) :
    Φ.toIntervalFunctor.relationTerm Φ.act [a, b, c, e] (by simp) 1 2 (by simp) (by omega)
        (by simp) α x -
      Φ.toIntervalFunctor.relationTerm Φ.act [a, b, c, e] (by simp) 0 2 (by simp) (by omega)
        (by simp) α x ∈ LinearMap.range (Φ.d (α ++ [(a, e)])) := by
  refine ⟨Φ.act (.mult [a, b, c, e] (Nat.le_succ 3)) α x, ?_⟩
  refine (Φ.d_act (.mult [a, b, c, e] (Nat.le_succ 3)) α x).trans ?_
  erw [hx, map_zero, smul_zero, zero_add]
  exact discBoundary_three _ _ a b c e α x

/-- The units are no extra data: where all of them are zero there are no morphisms. -/
theorem eq_zero_of_units_eq_zero (h : ∀ (e : Λ) (α : List (Λ × Λ)), Φ.act (.unit e) α = 0)
    (a b : Λ) (x : Φ.obj ([] ++ [(a, b)])) : x = 0 := by
  rw [← Φ.mult_unit_right a b [] x]
  simp only [IntervalFunctor.unitAfter, h]
  exact (congrArg _ (map_zero _)).trans (map_zero _)

/-- An extended category in degree zero of non-zero dimension has no non-zero morphisms. -/
theorem eq_zero_of_degree_zero (hdim : dim ≠ 0)
    (h : ∀ (α : List (Λ × Λ)) (n : ℤ), n ≠ 0 → Φ.deg α n = ⊥) (a b : Λ)
    (x : Φ.obj ([] ++ [(a, b)])) : x = 0 := by
  have mem : ∀ (α : List (Λ × Λ)) (y : Φ.obj α), y ∈ Φ.deg α 0 := fun α y => by
    have ht : (⨆ n, Φ.deg α n) = ⊤ := by
      let _ := Φ.decomposition α
      exact (DirectSum.Decomposition.isInternal (Φ.deg α)).submodule_iSup_eq_top
    have hy : y ∈ ⨆ n, Φ.deg α n := ht ▸ Submodule.mem_top
    refine (iSup_le fun n => ?_ : (⨆ n, Φ.deg α n) ≤ Φ.deg α 0) hy
    by_cases hn : n = 0
    · rw [hn]
    · rw [h α n hn]; exact bot_le
  have hc : ∀ y, Φ.act (.copairing b a) ([] ++ [(a, b)]) y = 0 := fun y => by
    have := Φ.act_mem (.copairing b a) ([] ++ [(a, b)]) (mem _ y)
    rw [Disc.deg, zero_add, h _ _ (neg_ne_zero.2 hdim), Submodule.mem_bot] at this
    exact this
  rw [← Φ.zigzag a b [] x]
  erw [hc, map_zero, map_zero, map_zero]

/-- The zero module in degree zero at every sequence. -/
abbrev zeroFamily : ComplexFamily.{0, 0} ℤ (List (PUnit.{1} × PUnit.{1})) where
  obj _ := ModuleCat.of ℤ PUnit.{1}
  deg _ _ := ⊥
  decomposition _ := DirectSum.IsInternal.chooseDecomposition _ (by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨fun n => disjoint_bot_left, Submodule.eq_top_iff'.2 fun x =>
      (Subsingleton.elim 0 x) ▸ zero_mem _⟩)
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl

/-- The zero functor. -/
def zeroExtended : UnitalExtendedCalabiYau.{0, 0, 0} ℤ PUnit.{1} 0 where
  toComplexFamily := zeroFamily
  perm _ := 0
  comparison _ _ := 0
  perm_mem {_ _} _ {_ _} _ := zero_mem _
  d_perm _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  perm_refl _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  perm_trans _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  comparison_mem _ _ := zero_mem _
  d_comparison _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  comparison_perm _ _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  comparison_assoc _ _ _ _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  comparison_symm _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  isHomologyIso_comparison _ _ := ⟨LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _,
    fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩,
    fun _ _ => ⟨0, map_zero _, 0, Subsingleton.elim (α := PUnit.{1}) _ _⟩⟩
  act _ _ := 0
  act_mem _ _ {_ _} _ := zero_mem _
  d_act _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  act_perm _ {_ _} _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  act_comparison _ _ _ {_ _} _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  act_act _ _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  mult_unit_right _ _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  mult_unit_left _ _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  mult_unit_higher _ _ _ _ _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  pairing_symm _ _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  zigzag _ _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _
  cyclic _ _ _ _ _ _ _ := Subsingleton.elim (α := PUnit.{1}) _ _

/-- Nothing is asked at the empty sequence: the functor with all values zero is an extended
category, so the units need not go to units. -/
theorem exists_all_subsingleton :
    ∃ Φ : UnitalExtendedCalabiYau.{0, 0, 0} ℤ PUnit.{1} 0, ∀ α, Subsingleton (Φ.obj α) :=
  ⟨zeroExtended, fun _ => inferInstanceAs (Subsingleton PUnit.{1})⟩

/-- On homogeneous morphisms the pairing is symmetric with the Koszul sign. -/
theorem pairing_symm_tmul (a b : Λ) {p q : ℤ} {x : Φ.obj [(a, b)]} {y : Φ.obj [(b, a)]}
    (hx : x ∈ Φ.deg [(a, b)] p) (hy : y ∈ Φ.deg [(b, a)] q) :
    (Φ.act (.pairing a b) [] (Φ.comparison [(a, b)] [(b, a)] (x ⊗ₜ y)) : Φ.obj []) =
      ((p * q).negOnePow : ℤ) •
        (Φ.act (.pairing b a) [] (Φ.comparison [(b, a)] [(a, b)] (y ⊗ₜ x)) : Φ.obj []) := by
  refine (Φ.pairing_symm a b [] _).trans ?_
  rw [show (IntervalPerm.refl ([] : List (Λ × Λ))).append
      (IntervalPerm.swap [(a, b)] [(b, a)]) = IntervalPerm.swap [(a, b)] [(b, a)] from
    IntervalPerm.ext_pos fun ⟨i, hi⟩ => by
      rcases i with _ | _ | i <;> first | rfl | (simp at hi)]
  erw [Φ.comparison_symm hx hy]
  exact map_zsmul (Φ.act (.pairing b a) []) _ _

/-- The comparisons are more than a lax structure: where one vanishes, every cycle at the
concatenation is a boundary. -/
theorem exists_d_eq_of_comparison_eq_zero (F : IntervalFunctor.{w, u, v} K Λ)
    {α β : List (Λ × Λ)} (h : F.comparison α β = 0) {z : F.obj (α ++ β)}
    (hz : F.d (α ++ β) z = 0) : ∃ v, F.d (α ++ β) v = z := by
  obtain ⟨-, -, hsurj⟩ := F.isHomologyIso_comparison α β
  obtain ⟨w, -, v, hv⟩ := hsurj z hz
  rw [h, LinearMap.zero_apply, sub_zero] at hv
  exact ⟨v, hv⟩

/-- The comparison maps respect the permutations: to exchange two homogeneous factors beside a third
one takes the product `x y z` to `y x z`, with the Koszul sign of `x` and `y`. -/
theorem perm_swap_append (F : IntervalFunctor.{w, u, v} K Λ) {α β γ : List (Λ × Λ)} {p q : ℤ}
    {x : F.obj α} {y : F.obj β} (z : F.obj γ) (hx : x ∈ F.deg α p) (hy : y ∈ F.deg β q) :
    F.perm ((IntervalPerm.swap α β).append (IntervalPerm.refl γ))
        (F.comparison (α ++ β) γ (F.comparison α β (x ⊗ₜ y) ⊗ₜ z)) =
      (p * q).negOnePow • F.comparison (β ++ α) γ (F.comparison β α (y ⊗ₜ x) ⊗ₜ z) := by
  rw [← F.comparison_perm, F.comparison_symm hx hy, F.perm_refl]
  rcases Int.even_or_odd (p * q) with h | h
  · rw [Int.negOnePow_even _ h, one_smul, one_smul]
  · rw [Int.negOnePow_odd _ h, Units.neg_smul, Units.neg_smul, one_smul, one_smul,
      TensorProduct.neg_tmul, map_neg]

variable {Φ₁ : UnitalExtendedCalabiYau.{w, u, u} K Λ dim}

/-- For three morphisms `⟨x y, z⟩ = (-1)^(|x| (|y| + |z|)) ⟨y z, x⟩`. -/
theorem cyclic_two (a b c : Λ) {p q r : ℤ} {x : Φ₁.obj [(a, b)]} {y : Φ₁.obj [(b, c)]}
    {z : Φ₁.obj [(c, a)]} (hx : x ∈ Φ₁.deg [(a, b)] p) (hy : y ∈ Φ₁.deg [(b, c)] q)
    (hz : z ∈ Φ₁.deg [(c, a)] r) :
    (Φ₁.act (.pairing a c) [] (Φ₁.comparison [(a, c)] [(c, a)]
        ((Φ₁.act (.mult [a, b, c] (Nat.le_refl 3)) []
          (Φ₁.comparison [(a, b)] [(b, c)] (x ⊗ₜ y)) : Φ₁.obj [(a, c)]) ⊗ₜ z)) : Φ₁.obj []) =
      ((p * (q + r)).negOnePow : ℤ) •
        (Φ₁.act (.pairing b a) [] (Φ₁.comparison [(b, a)] [(a, b)]
          ((Φ₁.act (.mult [b, c, a] (Nat.le_refl 3)) []
            (Φ₁.comparison [(b, c)] [(c, a)] (y ⊗ₜ z)) : Φ₁.obj [(b, a)]) ⊗ₜ x)) : Φ₁.obj []) := by
  have closed : ∀ (a b c : Λ) {p q r : ℤ} {x : Φ₁.obj [(a, b)]} {y : Φ₁.obj [(b, c)]}
      {z : Φ₁.obj [(c, a)]}, x ∈ Φ₁.deg [(a, b)] p → y ∈ Φ₁.deg [(b, c)] q → z ∈ Φ₁.deg [(c, a)] r →
      Φ₁.toIntervalFunctor.closedOperation Φ₁.act [a, b, c] (Nat.le_refl 3) []
          (Φ₁.comparison ([(a, b)] ++ [(b, c)]) [(c, a)]
            (Φ₁.comparison [(a, b)] [(b, c)] (x ⊗ₜ y) ⊗ₜ z)) =
        (Φ₁.act (.pairing a c) [] (Φ₁.comparison [(a, c)] [(c, a)]
          ((Φ₁.act (.mult [a, b, c] (Nat.le_refl 3)) []
            (Φ₁.comparison [(a, b)] [(b, c)] (x ⊗ₜ y)) : Φ₁.obj [(a, c)]) ⊗ₜ z)) : Φ₁.obj []) := by
    intro a b c p q r x y z hx hy hz
    simp only [IntervalFunctor.closedOperation]
    refine (Φ₁.perm_refl [] _).trans ?_
    refine congrArg (Φ₁.act (.pairing a c) []) ?_
    refine (Φ₁.perm_refl _ _).trans ?_
    exact UnitalExtendedCalabiYau.actBetween_comparison (.mult [a, b, c] (Nat.le_refl 3)) [] _
      (Φ₁.comparison_mem hx hy) hz
  have e : IntervalFunctor.rotateFirst a b [c] [] =
      ((IntervalPerm.ofEq (List.append_assoc [(a, b)] [(b, c)] [(c, a)])).trans
        (IntervalPerm.swap [(a, b)] ([(b, c)] ++ [(c, a)]))) :=
    IntervalPerm.ext_pos fun ⟨i, hi⟩ => by
      rcases i with _ | _ | _ | i <;> first | rfl | (simp [arcs] at hi; omega)
  have h := Φ₁.cyclic a b [c] (Nat.le_refl 3) (Nat.le_refl 3) []
    (Φ₁.comparison ([(a, b)] ++ [(b, c)]) [(c, a)]
      (Φ₁.comparison [(a, b)] [(b, c)] (x ⊗ₜ y) ⊗ₜ z))
  rw [closed a b c hx hy hz] at h
  refine h.trans ?_
  rw [e]
  erw [Φ₁.perm_trans]
  erw [Φ₁.comparison_assoc, Φ₁.comparison_symm hx (Φ₁.comparison_mem hy hz)]
  refine Eq.trans ?_ (congrArg (((p * (q + r)).negOnePow : ℤ) • ·) (closed b c a hy hz hx))
  rw [show (((([c].length : ℕ) : ℤ) + 1).negOnePow) = 1 from Int.negOnePow_even 2 even_two,
    Units.smul_def, Units.val_one, one_smul]
  exact map_zsmul (Φ₁.toIntervalFunctor.closedOperation Φ₁.act [b, c, a] (Nat.le_refl 3) []) _ _

/-- For four morphisms `⟨m₃(x, y, z), w⟩ = -(-1)^(|x| (|y| + |z| + |w|)) ⟨m₃(y, z, w), x⟩`. -/
theorem cyclic_three (a b c e : Λ) {p q r s : ℤ} {x : Φ₁.obj [(a, b)]} {y : Φ₁.obj [(b, c)]}
    {z : Φ₁.obj [(c, e)]} {w : Φ₁.obj [(e, a)]} (hx : x ∈ Φ₁.deg [(a, b)] p)
    (hy : y ∈ Φ₁.deg [(b, c)] q) (hz : z ∈ Φ₁.deg [(c, e)] r) (hw : w ∈ Φ₁.deg [(e, a)] s) :
    (Φ₁.act (.pairing a e) [] (Φ₁.comparison [(a, e)] [(e, a)]
        ((Φ₁.act (.mult [a, b, c, e] (Nat.le_succ 3)) []
          (Φ₁.comparison ([(a, b)] ++ [(b, c)]) [(c, e)]
            (Φ₁.comparison [(a, b)] [(b, c)] (x ⊗ₜ y) ⊗ₜ z)) : Φ₁.obj [(a, e)]) ⊗ₜ w)) :
        Φ₁.obj []) =
      -(((p * (q + r + s)).negOnePow : ℤ) •
        (Φ₁.act (.pairing b a) [] (Φ₁.comparison [(b, a)] [(a, b)]
          ((Φ₁.act (.mult [b, c, e, a] (Nat.le_succ 3)) []
            (Φ₁.comparison ([(b, c)] ++ [(c, e)]) [(e, a)]
              (Φ₁.comparison [(b, c)] [(c, e)] (y ⊗ₜ z) ⊗ₜ w)) : Φ₁.obj [(b, a)]) ⊗ₜ x)) :
          Φ₁.obj [])) := by
  have closed : ∀ (a b c e : Λ) {t s : ℤ} {v : Φ₁.obj [(a, b), (b, c), (c, e)]}
      {w : Φ₁.obj [(e, a)]}, v ∈ Φ₁.deg [(a, b), (b, c), (c, e)] t → w ∈ Φ₁.deg [(e, a)] s →
      Φ₁.toIntervalFunctor.closedOperation Φ₁.act [a, b, c, e] (Nat.le_succ 3) []
          (Φ₁.comparison [(a, b), (b, c), (c, e)] [(e, a)] (v ⊗ₜ w)) =
        (Φ₁.act (.pairing a e) [] (Φ₁.comparison [(a, e)] [(e, a)]
          ((Φ₁.act (.mult [a, b, c, e] (Nat.le_succ 3)) [] v : Φ₁.obj [(a, e)]) ⊗ₜ w)) :
          Φ₁.obj []) := by
    intro a b c e t s v w hv hw
    simp only [IntervalFunctor.closedOperation]
    refine (Φ₁.perm_refl [] _).trans ?_
    refine congrArg (Φ₁.act (.pairing a e) []) ?_
    refine (Φ₁.perm_refl _ _).trans ?_
    exact UnitalExtendedCalabiYau.actBetween_comparison (.mult [a, b, c, e] (Nat.le_succ 3)) [] _
      hv hw
  have hxy : Φ₁.comparison ([(a, b)] ++ [(b, c)]) [(c, e)]
      (Φ₁.comparison [(a, b)] [(b, c)] (x ⊗ₜ y) ⊗ₜ z) =
        Φ₁.comparison [(a, b)] ([(b, c)] ++ [(c, e)])
          (x ⊗ₜ Φ₁.comparison [(b, c)] [(c, e)] (y ⊗ₜ z)) :=
    (Φ₁.perm_refl _ _).symm.trans (Φ₁.comparison_assoc [(a, b)] [(b, c)] [(c, e)] x y z)
  have hyz : Φ₁.comparison [(b, c)] [(c, e)] (y ⊗ₜ z) ∈ Φ₁.deg [(b, c), (c, e)] (q + r) :=
    Φ₁.comparison_mem hy hz
  have hxyzw : Φ₁.comparison ([(a, b)] ++ ([(b, c)] ++ [(c, e)])) [(e, a)]
      (Φ₁.comparison [(a, b)] ([(b, c)] ++ [(c, e)])
          (x ⊗ₜ Φ₁.comparison [(b, c)] [(c, e)] (y ⊗ₜ z)) ⊗ₜ w) =
        Φ₁.comparison [(a, b)] (([(b, c)] ++ [(c, e)]) ++ [(e, a)])
          (x ⊗ₜ Φ₁.comparison ([(b, c)] ++ [(c, e)]) [(e, a)]
            (Φ₁.comparison [(b, c)] [(c, e)] (y ⊗ₜ z) ⊗ₜ w)) :=
    (Φ₁.perm_refl _ _).symm.trans
      (Φ₁.comparison_assoc [(a, b)] ([(b, c)] ++ [(c, e)]) [(e, a)] x _ w)
  have er : IntervalFunctor.rotateFirst a b [c, e] [] =
      IntervalPerm.swap [(a, b)] [(b, c), (c, e), (e, a)] :=
    IntervalPerm.ext_pos fun ⟨i, hi⟩ => by
      rcases i with _ | _ | _ | _ | i <;> first | rfl | (simp [arcs] at hi; omega)
  have hv := Φ₁.comparison_mem (Φ₁.comparison_mem hx hy) hz
  refine (closed a b c e hv hw).symm.trans
    ((Φ₁.cyclic a b [c, e] (Nat.le_succ 3) (Nat.le_succ 3) [] _).trans ?_)
  rw [er]
  erw [hxy, hxyzw, Φ₁.comparison_symm hx (Φ₁.comparison_mem hyz hw)]
  refine Eq.trans ?_ (congrArg (fun v => -(((p * (q + r + s)).negOnePow : ℤ) • v))
    (closed b c e a (Φ₁.comparison_mem hyz hw) hx))
  rw [show ((([c, e].length : ℕ) : ℤ) + 1).negOnePow = -1 from Int.negOnePow_odd 3 (by decide),
    Units.neg_smul, one_smul]
  exact congrArg Neg.neg
    (map_zsmul (Φ₁.toIntervalFunctor.closedOperation Φ₁.act [b, c, e, a] (Nat.le_succ 3) []) _ _)

/-- The ternary operation vanishes when its middle argument is a unit. -/
theorem mult_three_unit (a b c : Λ) {p q : ℤ} {x : Φ₁.obj [(a, b)]} {y : Φ₁.obj [(b, c)]}
    {u : Φ₁.obj []} (hx : x ∈ Φ₁.deg [(a, b)] p) (hy : y ∈ Φ₁.deg [(b, c)] q)
    (hu : u ∈ Φ₁.deg [] 0) :
    (Φ₁.act (.mult [a, b, b, c] (Nat.le_succ 3)) []
      (Φ₁.comparison ([(a, b)] ++ [(b, b)]) [(b, c)]
        (Φ₁.comparison [(a, b)] [(b, b)] (x ⊗ₜ (Φ₁.act (.unit b) [] u : Φ₁.obj [(b, b)])) ⊗ₜ y)) :
        Φ₁.obj [(a, c)]) = 0 := by
  have r : ∀ (δ : List (Λ × Λ)) (e : δ = δ) (z : Φ₁.obj δ),
      Φ₁.perm (IntervalPerm.ofEq e) z = z := fun δ e z =>
    (congrArg (fun σ => Φ₁.perm σ z) (IntervalPerm.ext (Equiv.ext fun _ => rfl) :
      IntervalPerm.ofEq e = IntervalPerm.refl δ)).trans (Φ₁.perm_refl δ z)
  let v : Φ₁.obj ([(a, b)] ++ []) := Φ₁.comparison [(a, b)] [] (x ⊗ₜ u)
  have hv : v ∈ Φ₁.deg ([(a, b)] ++ []) (p + 0) := Φ₁.comparison_mem hx hu
  have h1 : (Φ₁.comparison [(a, b)] [(b, b)] (x ⊗ₜ (Φ₁.act (.unit b) [] u : Φ₁.obj [(b, b)])) :
      Φ₁.obj [(a, b), (b, b)]) = Φ₁.act (.unit b) [(a, b)] v := by
    have h := Φ₁.act_comparison (.unit b) [(a, b)] [] (p := p) u hx
    simp only [Disc.deg, mul_zero, Int.negOnePow_zero, one_smul] at h
    exact h.trans ((r _ _ _).trans (congrArg (Φ₁.act (.unit b) [(a, b)]) (r _ _ _)))
  have h2 := UnitalExtendedCalabiYau.actBetween_comparison (Φ := Φ₁) (.unit b) [(a, b)] [(b, c)]
    (z := v) (y := y) hv hy
  have h3 := Φ₁.mult_unit_higher [a, b, b, c] (Nat.le_refl 4) 1 (by simp) rfl []
    (Φ₁.comparison ([(a, b)] ++ []) [(b, c)] (v ⊗ₜ y))
  refine Eq.trans (congrArg (Φ₁.act (.mult [a, b, b, c] (Nat.le_succ 3)) []) ?_) h3
  rw [h1]
  refine h2.symm.trans (Eq.trans ?_ (r _ _ _).symm)
  simp only [IntervalFunctor.actBetween, IntervalFunctor.unitAfter, LinearMap.comp_apply]
  refine congrArg (Φ₁.perm _) (congrArg (Φ₁.act _ _) ?_)
  exact congrArg (fun σ => Φ₁.perm σ _) (IntervalPerm.ext_pos fun ⟨i, hi⟩ => by
    rcases i with _ | _ | i <;> first | rfl | (simp at hi) :
    IntervalPerm.swapLast [(a, b)] [] [(b, c)] = _)

end Laws

section Units

variable {K : Type w} [Field K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim)

/-- Comparison with an element at the empty sequence. -/
private def mulEmpty (x : Φ.obj []) (α : List (Λ × Λ)) : Φ.obj α →ₗ[K] Φ.obj α :=
  Φ.perm (IntervalPerm.ofEq (List.append_nil α)) ∘ₗ Φ.comparison α [] ∘ₗ
    (TensorProduct.mk K (Φ.obj α) (Φ.obj [])).flip x

private theorem perm_eq_self {δ : List (Λ × Λ)} (σ : IntervalPerm δ δ) (h : ∀ i, σ.pos i = i)
    (z : Φ.obj δ) : Φ.perm σ z = z :=
  (congrArg (fun σ => Φ.perm σ z) (IntervalPerm.ext_pos fun i => h i :
    σ = IntervalPerm.refl δ)).trans (Φ.perm_refl δ z)

private theorem isHomologyIso_mulEmpty {x : Φ.obj []}
    (hx : IsHomologyIso (0 : K →ₗ[K] K) (Φ.d []) (LinearMap.toSpanSingleton K (Φ.obj []) x))
    (α : List (Λ × Λ)) : IsHomologyIso (Φ.d α) (Φ.d α) (mulEmpty Φ x α) := by
  let C := GComplex.ofFamily Φ.toComplexFamily α
  have hanti : Φ.d α ∘ₗ degreeSign Φ.toComplexFamily α +
      degreeSign Φ.toComplexFamily α ∘ₗ Φ.d α = 0 :=
    LinearMap.ext fun y => add_eq_zero_iff_eq_neg.2 (C.d_sign y)
  have hinv : degreeSign Φ.toComplexFamily α ∘ₗ
      degreeSign Φ.toComplexFamily α = LinearMap.id :=
    LinearMap.ext fun y => C.sign_sign y
  have h := IsHomologyIso.id_tensorMap (A := Φ.obj α) (LinearMap.ext fun y => Φ.d_d y)
    (by simp) (LinearMap.ext fun y => Φ.d_d y) hanti hinv hx
  have hr := (IsHomologyIso.of_bijective (dM := Φ.d α)
    (dN := TensorProduct.map (Φ.d α) (LinearMap.id : K →ₗ[K] K) +
      TensorProduct.map (degreeSign Φ.toComplexFamily α) (0 : K →ₗ[K] K))
    (f := (TensorProduct.rid K (Φ.obj α)).symm.toLinearMap)
    (LinearMap.ext fun y => by simp) (TensorProduct.rid K (Φ.obj α)).symm.bijective).comp h
  have hp : IsHomologyIso (Φ.d (α ++ [])) (Φ.d α)
      (Φ.perm (IntervalPerm.ofEq (List.append_nil α))) := by
    refine IsHomologyIso.of_bijective (LinearMap.ext fun y => (Φ.d_perm _ y).symm) ?_
    refine Function.bijective_iff_has_inverse.2
      ⟨Φ.perm (IntervalPerm.ofEq (List.append_nil α).symm), fun y => ?_, fun y => ?_⟩ <;>
    exact (Φ.perm_trans _ _ y).symm.trans (perm_eq_self Φ _ (fun _ => rfl) y)
  have hc : IsHomologyIso (Φ.d α) (Φ.d α) _ :=
    (hr.comp (Φ.isHomologyIso_comparison α [])).comp hp
  convert hc using 1
  exact LinearMap.ext fun y => by simp [mulEmpty]

/-- Multiplication from the right by the image of `x` under the unit disc at `b`. -/
def mulUnit (a b : Λ) (x : Φ.obj []) : Φ.obj [(a, b)] →ₗ[K] Φ.obj [(a, b)] :=
  Φ.act (.mult [a, b, b] (Nat.le_refl 3)) [] ∘ₗ Φ.comparison [(a, b)] [(b, b)] ∘ₗ
    (TensorProduct.mk K (Φ.obj [(a, b)]) (Φ.obj [(b, b)])).flip (Φ.act (.unit b) [] x)

/-- Over a field, when the empty sequence has the homology of the ground field, it has a cycle
whose image under a unit disc is neutral for the product up to boundaries only: the units of the
morphism complexes are units up to homotopy. -/
theorem exists_unit_neutral_mod_boundaries {e : Φ.obj []} (he₀ : e ∈ Φ.deg [] 0)
    (he : IsHomologyIso (0 : K →ₗ[K] K) (Φ.d []) (LinearMap.toSpanSingleton K (Φ.obj []) e)) :
    ∃ x ∈ Φ.deg [] 0, Φ.d [] x = 0 ∧ ∀ (a b : Λ) (z : Φ.obj [(a, b)]), Φ.d [(a, b)] z = 0 →
      mulUnit Φ a b x z - z ∈ LinearMap.range (Φ.d [(a, b)]) := by
  have hde : Φ.d [] e = 0 := by simpa using (LinearMap.congr_fun he.1 (1 : K)).symm
  have hdv : Φ.d [] (mulEmpty Φ e [] e) = 0 := by
    rw [← LinearMap.comp_apply, ← (isHomologyIso_mulEmpty Φ he []).1, LinearMap.comp_apply, hde,
      map_zero]
  obtain ⟨c, -, w, hw⟩ := he.2.2 _ hdv
  have hc : c ≠ 0 := fun h => by
    rw [h, map_zero, sub_zero] at hw
    obtain ⟨y, hy⟩ := he.2.1 1 rfl ((isHomologyIso_mulEmpty Φ he []).2.1 e hde ⟨w, hw⟩ |>
      fun ⟨t, ht⟩ => ⟨t, by simpa using ht⟩)
    exact one_ne_zero (hy.symm.trans (LinearMap.zero_apply y))
  refine ⟨c⁻¹ • e, Submodule.smul_mem _ _ he₀, by rw [map_smul, hde, smul_zero],
    fun a b z hz => ?_⟩
  let α : List (Λ × Λ) := [(a, b)]
  have hF : mulUnit Φ a b e = mulEmpty Φ e α := by
    refine (GComplex.ofFamily Φ.toComplexFamily α).hom_ext fun p u hu => ?_
    simp only [mulUnit]
    have h := Φ.act_comparison (.unit b) [(a, b)] [] (x := u) e hu
    simp only [Disc.deg, mul_zero, Int.negOnePow_zero, one_smul] at h
    refine Eq.trans ?_ (Φ.mult_unit_right a b [] (mulEmpty Φ e α u))
    refine congrArg (Φ.act _ []) ?_
    refine Eq.trans h ?_
    refine Eq.trans (perm_eq_self Φ _ (fun _ => rfl) _) (Eq.symm
      ((perm_eq_self Φ _ (fun _ => rfl) _).trans ?_))
    simp only [IntervalFunctor.unitAfter, LinearMap.comp_apply, mulEmpty,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    refine congrArg (Φ.act (.unit b) [(a, b)]) ?_
    exact ((Φ.perm_trans _ _ _).symm.trans (perm_eq_self Φ _ (fun _ => rfl) _)).trans
      (perm_eq_self Φ _ (fun _ => rfl) _).symm
  have hFF : mulEmpty Φ e α (mulEmpty Φ e α z) - c • mulEmpty Φ e α z ∈
      LinearMap.range (Φ.d α) := by
    have assoc : mulEmpty Φ e α (mulEmpty Φ e α z) = mulEmpty Φ (mulEmpty Φ e [] e) α z := by
      have h := Φ.comparison_assoc α [] [] z e e
      simp only [mulEmpty, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
      refine Eq.trans ?_ (congrArg (Φ.perm _)
        ((h.trans (congrArg (fun v => Φ.comparison α [] (z ⊗ₜ v))
          (perm_eq_self Φ _ (fun _ => rfl) _).symm))))
      refine congrArg (Φ.perm _) ?_
      refine (congrArg (fun v => Φ.comparison α [] (_ ⊗ₜ v)) (Φ.perm_refl [] e).symm).trans
        ((Φ.comparison_perm (IntervalPerm.ofEq (List.append_nil α)) (IntervalPerm.refl []) _ _).trans
          (congrArg (fun σ => Φ.perm σ _) ?_))
      refine IntervalPerm.ext_pos fun i => ?_
      simp
    have split : mulEmpty Φ (mulEmpty Φ e [] e) α z - c • mulEmpty Φ e α z =
        mulEmpty Φ (Φ.d [] w) α z := by
      rw [hw]
      simp [mulEmpty]
    rw [assoc, split]
    refine ⟨mulEmpty Φ w α (degreeSign Φ.toComplexFamily α z), ?_⟩
    have hs : Φ.d α (degreeSign Φ.toComplexFamily α z) = 0 := by
      rw [show Φ.d α (degreeSign Φ.toComplexFamily α z) = -degreeSign Φ.toComplexFamily α (Φ.d α z)
        from (GComplex.ofFamily Φ.toComplexFamily α).d_sign z, hz, map_zero, neg_zero]
    have h := LinearMap.congr_fun (Φ.isHomologyIso_comparison α []).1
      (degreeSign Φ.toComplexFamily α z ⊗ₜ w)
    simp only [tensorD, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, hs, TensorProduct.zero_tmul, zero_add] at h
    rw [show degreeSign Φ.toComplexFamily α (degreeSign Φ.toComplexFamily α z) = z
        from (GComplex.ofFamily Φ.toComplexFamily α).sign_sign z] at h
    simp only [mulEmpty, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [Φ.d_perm, ← h]
  have hdF : Φ.d α (mulEmpty Φ e α z) = 0 := by
    rw [← LinearMap.comp_apply, ← (isHomologyIso_mulEmpty Φ he α).1, LinearMap.comp_apply, hz,
      map_zero]
  obtain ⟨y, hy⟩ := (isHomologyIso_mulEmpty Φ he α).2.1 (mulEmpty Φ e α z - c • z)
    (by rw [map_sub, map_smul, hdF, hz, smul_zero, sub_zero]) (by rwa [map_sub, map_smul])
  refine ⟨c⁻¹ • y, ?_⟩
  rw [map_smul, hy, smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine congrArg (· - z) ?_
  rw [← hF]
  exact (map_smul (Φ.act (.mult [a, b, b] (Nat.le_refl 3)) [] ∘ₗ Φ.comparison [(a, b)] [(b, b)] ∘ₗ
    TensorProduct.mk K (Φ.obj [(a, b)]) (Φ.obj [(b, b)]) z ∘ₗ Φ.act (.unit b) []) c⁻¹ e).symm

/-- So the morphism complexes of an extended category over a field have units up to homotopy, all
from one cycle at the empty sequence, though nothing is asked there. -/
theorem exists_unit_neutral : ∃ x ∈ Φ.deg [] 0, Φ.d [] x = 0 ∧
    ∀ (a b : Λ) (z : Φ.obj [(a, b)]), Φ.d [(a, b)] z = 0 →
      mulUnit Φ a b x z - z ∈ LinearMap.range (Φ.d [(a, b)]) := by
  rcases Φ.toIntervalFunctor.exists_generator_or_acyclic.symm with h | ⟨e, he₀, he⟩
  · refine ⟨0, zero_mem _, map_zero _, fun a b z hz => ?_⟩
    have h₀ : mulUnit Φ a b 0 z = 0 := map_zero (Φ.act (.mult [a, b, b] (Nat.le_refl 3)) [] ∘ₗ
      Φ.comparison [(a, b)] [(b, b)] ∘ₗ TensorProduct.mk K (Φ.obj [(a, b)]) (Φ.obj [(b, b)]) z ∘ₗ
        Φ.act (.unit b) [])
    rw [h₀, zero_sub]
    exact neg_mem (by apply h [(a, b)]; exact hz)
  · exact exists_unit_neutral_mod_boundaries Φ he₀ he

end Units

section GroundRing

variable (K : Type w) [CommRing K] (Λ)

/-- One copy of the ground ring, in degree zero, at each sequence of intervals. -/
abbrev groundFamily : ComplexFamily.{w, w} K (List (Λ × Λ)) where
  obj _ := ModuleCat.of K K
  deg _ n := if n = 0 then ⊤ else ⊥
  decomposition _ := DirectSum.IsInternal.chooseDecomposition _ (by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun n => ?_, top_unique (le_iSup_of_le (0 : ℤ) (by simp))⟩
    by_cases h : n = 0
    · subst h
      simp +contextual
    · simp [h])
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl

/-- The factor of a disc: one for the product, the units, the pairing and the copairing, zero for
the higher operations. -/
def factor : Disc Λ → K
  | .mult L _ => if L.length = 3 then 1 else 0
  | .unit _ => 1
  | .pairing _ _ => 1
  | .copairing _ _ => 1

/-- The comparisons are products in the ground ring. -/
abbrev groundFunctor : IntervalFunctor.{w, u, w} K Λ where
  toComplexFamily := groundFamily Λ K
  perm _ := LinearMap.id
  comparison _ _ := (TensorProduct.lid K K).toLinearMap
  perm_mem {_ _} _ {_ _} h := h
  d_perm _ _ := rfl
  perm_refl _ _ := rfl
  perm_trans _ _ _ := rfl
  comparison_mem {α β p q x y} hx hy := by
    change (x : K) • (y : K) ∈ (if p + q = 0 then (⊤ : Submodule K K) else ⊥)
    change (x : K) ∈ (if p = 0 then (⊤ : Submodule K K) else ⊥) at hx
    change (y : K) ∈ (if q = 0 then (⊤ : Submodule K K) else ⊥) at hy
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · simp [hp, hq]
      · simp_all
    · simp_all
  d_comparison {α β p x} y hx := by simp [groundFamily]
  comparison_perm _ _ _ _ := rfl
  comparison_assoc α β γ x y z := mul_assoc (x : K) y z
  comparison_symm {α β p q x y} hx hy := by
    change (x : K) ∈ (if p = 0 then (⊤ : Submodule K K) else ⊥) at hx
    change (x : K) * (y : K) = ((p * q).negOnePow : ℤ) • ((y : K) * (x : K))
    by_cases hp : p = 0
    · simp [hp, mul_comm]
    · simp_all
  isHomologyIso_comparison α β := by
    refine ⟨?_, fun x _ hx => ?_, fun z _ => ⟨(TensorProduct.lid K K).symm z, ?_, 0, ?_⟩⟩
    · ext; simp [tensorD, groundFamily]
    · obtain ⟨y, hy⟩ := hx
      exact ⟨0, (map_zero _).trans ((TensorProduct.lid K K).map_eq_zero_iff.1 hy.symm).symm⟩
    · simp [tensorD, groundFamily]
    · simp [groundFamily]

/-- A family that is not h-split is not one of these: the ground ring at every sequence, with the
comparisons zero, is a lax structure and no h-split functor. -/
theorem not_exists_ground_zero [Nontrivial K] :
    ¬ ∃ F : IntervalFunctor.{w, u, w} K Λ,
      F.toComplexFamily = groundFamily Λ K ∧ ∀ α β, F.comparison α β = 0 := by
  rintro ⟨⟨X, _, comparison, _, _, _, _, _, _, _, _, _, hiso⟩, rfl, h⟩
  obtain ⟨-, -, hsurj⟩ := hiso [] []
  obtain ⟨_, -, v, hv⟩ := hsurj (1 : K) rfl
  rw [show comparison [] [] = 0 from h [] []] at hv
  exact zero_ne_one ((show (0 : K) = 1 - 0 from hv).trans (sub_zero 1))

/-- A disc multiplies by its factor. -/
def groundAct (g : Disc Λ) (α : List (Λ × Λ)) :
    (groundFunctor Λ K).obj (α ++ g.source) →ₗ[K] (groundFunctor Λ K).obj (α ++ g.target) :=
  LinearMap.toSpanSingleton K K (factor Λ K g)

theorem groundAct_apply (g : Disc Λ) (α : List (Λ × Λ)) (x : K) :
    (groundAct Λ K g α x : K) = x * factor Λ K g := rfl

variable {Λ}

/-- The nested operations vanish unless both are binary. -/
theorem ground_relationSum (L : List Λ) (h : 2 ≤ L.length) (α : List (Λ × Λ)) :
    (groundFunctor Λ K).relationSum (groundAct Λ K) L h α = 0 := by
  apply LinearMap.ext
  intro x
  simp only [IntervalFunctor.relationSum, LinearMap.sum_apply]
  by_cases h4 : L.length = 4
  · simp [h4, Finset.sum_range_succ, IntervalFunctor.relationTerm, IntervalFunctor.actBetween,
      outer, block, groundFunctor]
    change ((x : K) * factor Λ K (.mult (List.take 3 (List.drop 0 L)) (by simp [h4]))) *
        factor Λ K (.mult (List.take 1 L ++ List.drop 2 L) (by simp [h4])) +
      -(((x : K) * factor Λ K (.mult (List.take 3 (List.drop 1 L)) (by simp [h4]))) *
        factor Λ K (.mult (List.take 2 L ++ List.drop 3 L) (by simp [h4]))) = 0
    simp [factor, h4]
  · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hrs
    · have : factor Λ K (.mult (outer L r s) (length_outer L r s hrs.1 hrs.2.2)) *
          factor Λ K (.mult (block L r s) (length_block L r s hrs.1 hrs.2.1)) = 0 := by
        simp [factor, outer, block]
        omega
      rw [LinearMap.smul_apply]
      refine (congrArg _ ?_).trans (smul_zero _)
      change ((x : K) * factor Λ K (.mult (block L r s) _)) * factor Λ K (.mult (outer L r s) _) = 0
      rw [mul_assoc, mul_comm (factor Λ K (.mult (block L r s) _)), this, mul_zero]
    · rfl

variable (Λ)

/-- The category with all morphism modules the ground ring, as an extended category of dimension
zero. -/
def ground : UnitalExtendedCalabiYau.{w, u, w} K Λ 0 where
  toIntervalFunctor := groundFunctor Λ K
  act := groundAct Λ K
  act_mem g α {p x} hx := by
    change (x : K) * factor Λ K g ∈ (if p + g.deg 0 = 0 then (⊤ : Submodule K K) else ⊥)
    change (x : K) ∈ (if p = 0 then (⊤ : Submodule K K) else ⊥) at hx
    by_cases hp : p = 0
    · cases g <;> simp [factor, Disc.deg, hp]
      split_ifs <;> simp_all
    · simp_all
  d_act g α x := by
    cases g with
    | mult L h =>
      simp [groundFunctor, groundFamily, IntervalFunctor.discBoundary, ground_relationSum]
    | _ => simp [groundFunctor, groundFamily, IntervalFunctor.discBoundary]
  act_perm _ _ _ _ _ := rfl
  act_comparison g γ α {p x} y hx := by
    change (x : K) * ((y : K) * factor Λ K g) =
      ((p * g.deg 0).negOnePow : ℤ) • (((x : K) * (y : K)) * factor Λ K g)
    change (x : K) ∈ (if p = 0 then (⊤ : Submodule K K) else ⊥) at hx
    by_cases hp : p = 0
    · simp [hp]; ring
    · simp_all
  act_act g h α x := by
    change ((x : K) * factor Λ K g) * factor Λ K h =
      ((g.deg 0 * h.deg 0).negOnePow : ℤ) • (((x : K) * factor Λ K h) * factor Λ K g)
    cases g <;> cases h <;> simp [factor, Disc.deg] <;> split_ifs <;> simp_all
  mult_unit_right a b α x := by
    change ((x : K) * 1) * 1 = (x : K)
    simp
  mult_unit_left a b α x := by
    change ((x : K) * 1) * 1 = (x : K)
    simp
  mult_unit_higher L h4 i hi e α x := by
    change ((x : K) * 1) * (if L.length = 3 then 1 else 0) = 0
    simp [show L.length ≠ 3 by omega]
  pairing_symm a b α x := rfl
  zigzag a b α x := by
    change ((x : K) * 1) * 1 = (x : K)
    simp
  cyclic a c M h h' α x := by
    change ((x : K) * (if (a :: c :: M).length = 3 then 1 else 0)) * 1 =
      (((M.length : ℤ) + 1).negOnePow : ℤ) •
        (((x : K) * (if ((c :: M) ++ [a]).length = 3 then 1 else 0)) * 1)
    rcases M with _ | ⟨e, _ | ⟨f, M⟩⟩ <;> simp [Int.negOnePow_even 2 even_two] at *

/-- The pairing can take a generator of the homology at the empty sequence as a value, as it
does on two units: with another sign in the cyclic law it could not over the integers. -/
theorem exists_pairing_generator :
    ∃ (Φ : UnitalExtendedCalabiYau.{0, 0, 0} ℤ Unit 0) (x : Φ.obj [])
      (z : Φ.obj [((), ()), ((), ())]),
      IsHomologyIso (0 : ℤ →ₗ[ℤ] ℤ) (Φ.d []) (LinearMap.toSpanSingleton ℤ (Φ.obj []) x) ∧
        (Φ.act (.pairing () ()) [] z : Φ.obj []) = x := by
  refine ⟨ground Unit ℤ, (1 : ℤ), (1 : ℤ), ⟨?_, fun k _ hk => ?_, fun z _ => ?_⟩,
    mul_one (1 : ℤ)⟩
  · ext; rfl
  · obtain ⟨y, hy⟩ := hk
    exact ⟨0, (hy.trans (mul_one (show ℤ from k)) : (0 : ℤ) = k)⟩
  · exact ⟨(show ℤ from z), rfl, 0, (sub_eq_zero.2 (mul_one (show ℤ from z)).symm).symm⟩

/-- The annulus without marked intervals, the pairing after the copairing, has the value one: the
morphism modules have rank one. -/
theorem ground_annulus (a b : Λ) : ((ground Λ K).act (.pairing a b) []
    ((ground Λ K).act (.copairing a b) [] (1 : K)) : K) = (1 : K) := by
  change ((1 : K) * 1) * 1 = (1 : K)
  simp

/-- The identity is a quasi-isomorphism. -/
theorem quasiIso_id (Φ : UnitalExtendedCalabiYau.{w, u, w} K Λ 0) :
    UnitalExtendedCalabiYau.quasiIso (𝟙 Φ) := fun _ =>
  ⟨rfl, fun _ _ h => h, fun z hz => ⟨z, hz, 0, (map_zero _).trans (sub_self z).symm⟩⟩

/-- The zero morphism of the example. -/
def zeroHom : ground Λ K ⟶ ground Λ K where
  app _ := 0
  app_mem _ := zero_mem _
  d_app _ := by simp
  app_perm _ _ := by simp
  app_comparison _ _ := by simp
  app_act _ _ _ := by simp

/-- The zero morphism is no quasi-isomorphism. -/
theorem not_quasiIso_zero [Nontrivial K] :
    ¬ UnitalExtendedCalabiYau.quasiIso (zeroHom Λ K) := fun h => by
  obtain ⟨-, hinj, -⟩ := h []
  obtain ⟨y, hy⟩ := hinj (show (groundFunctor Λ K).obj [] from (1 : K)) rfl ⟨0, rfl⟩
  exact one_ne_zero (α := K) (hy.symm.trans rfl)

/-- A morphism of the example with itself is an idempotent number at the empty sequence: it has
to respect the products. -/
theorem hom_ground_idem (f : ground Λ K ⟶ ground Λ K) (c : K)
    (hc : f.app [] (1 : K) = c) : c * c = c := by
  have h := f.app_comparison (α := []) (β := []) (1 : K) (1 : K)
  erw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, hc] at h
  exact h.symm

end GroundRing

section Circle

open CircleCohomology

variable (K : Type w) [CommRing K] (p : Λ × Λ) (a b c : Λ)

/-- There are extended categories of non-zero dimension. -/
theorem exists_dim_one : Nonempty (UnitalExtendedCalabiYau.{w, u, w} K Λ 1) := ⟨circle K Λ⟩

/-- The generator has degree `-1`. -/
theorem circle_gen_mem :
    ExteriorAlgebra.ι K (gen K [p] 0) ∈ (circle K Λ).deg [p] (-1) :=
  mem_degree_of_mem (k := 1) (by
    show _ ∈ LinearMap.range (ExteriorAlgebra.ι K) ^ 1
    rw [pow_one]; exact ⟨_, rfl⟩)

/-- The generator is no zero. -/
theorem circle_gen_ne_zero [Nontrivial K] : ExteriorAlgebra.ι K (gen K [p] 0) ≠ 0 := fun h =>
  one_ne_zero (α := K) (congrFun (ExteriorAlgebra.ι_eq_zero_iff _ |>.1 h) ⟨0, Nat.one_pos⟩)

/-- The trace of the generator is one: the pairing of `ε` with `1`. -/
theorem circle_pairing : (circle K Λ).act (.pairing a b) []
    (ExteriorAlgebra.ι K (gen K [(a, b), (b, a)] 0)) =
      (1 : Value K ([] : List (Λ × Λ))) := by
  show act (.pairing a b) [] _ = _
  simp only [act_pairing, contract]
  erw [CliffordAlgebra.contractLeft_ι, AlgHom.commutes, coord_gen]
  simp [Disc.source]
  rfl

/-- The pairing of `1` with `1` is zero: it has degree one. -/
theorem circle_pairing_one : (circle K Λ).act (.pairing a b) []
    (1 : Value K [(a, b), (b, a)]) = (0 : Value K ([] : List (Λ × Λ))) := by
  show act (.pairing a b) [] _ = _
  erw [act_pairing]
  exact (congrArg _ (CliffordAlgebra.contractLeft_one _ _)).trans (map_zero _)

/-- The square of the generator is zero. -/
theorem circle_mult : (circle K Λ).act (.mult [a, b, c] (by simp)) []
    (ExteriorAlgebra.ι K (gen K [(a, b), (b, c)] 0) *
      ExteriorAlgebra.ι K (gen K [(a, b), (b, c)] 1)) = (0 : Value K [(a, c)]) := by
  show act (.mult [a, b, c] _) [] _ = _
  rw [act_mult_of_eq _ _ rfl]
  erw [AlgHom.toLinearMap_apply]
  erw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, push_gen, push_gen]
  simp only [List.length_nil, Nat.min_zero]
  exact ExteriorAlgebra.ι_sq_zero _

/-- The product of the unit with the generator is the generator. -/
theorem circle_mult_one : (circle K Λ).act (.mult [a, b, c] (by simp)) []
    (ExteriorAlgebra.ι K (gen K [(a, b), (b, c)] 1)) = ExteriorAlgebra.ι K (gen K [(a, c)] 0) := by
  show act (.mult [a, b, c] _) [] _ = _
  rw [act_mult_of_eq _ _ rfl]
  erw [AlgHom.toLinearMap_apply]
  erw [ExteriorAlgebra.map_apply_ι, push_gen]
  rfl

/-- Exchanging two generators changes the sign. -/
theorem circle_swap : (circle K Λ).perm (IntervalPerm.swap [p] [p])
    (ExteriorAlgebra.ι K (gen K [p, p] 0) * ExteriorAlgebra.ι K (gen K [p, p] 1)) =
      -(ExteriorAlgebra.ι K (gen K [p, p] 0) * ExteriorAlgebra.ι K (gen K [p, p] 1)) := by
  show rename (posFun (IntervalPerm.swap [p] [p])) ([p] ++ [p]) ([p] ++ [p])
    (ExteriorAlgebra.ι K (gen K ([p] ++ [p]) 0) * ExteriorAlgebra.ι K (gen K ([p] ++ [p]) 1)) = _
  erw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, push_gen, push_gen]
  rw [if_pos (by simp), if_pos (by simp), posFun_swap _ _ (by simp), posFun_swap _ _ (by simp)]
  simp only [List.length_singleton, lt_irrefl]
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- The copairing is the difference of the two generators. -/
theorem circle_copairing : (circle K Λ).act (.copairing a b) [] (1 : Value K ([] : List (Λ × Λ))) =
    ExteriorAlgebra.ι K (gen K [(a, b), (b, a)] 0 - gen K [(a, b), (b, a)] 1) := by
  show act (.copairing a b) [] _ = _
  erw [act_copairing]
  exact (congrArg (_ * ·) (map_one _)).trans (mul_one _)

/-- The annulus without marked intervals has the value zero, the Euler characteristic of the
circle. -/
theorem circle_annulus : (circle K Λ).act (.pairing a b) []
    ((circle K Λ).act (.copairing a b) [] (1 : Value K ([] : List (Λ × Λ)))) =
      (0 : Value K ([] : List (Λ × Λ))) := by
  refine (congrArg ((circle K Λ).act (.pairing a b) []) (circle_copairing K a b)).trans ?_
  show act (.pairing a b) []
    (ExteriorAlgebra.ι K (gen K [(a, b), (b, a)] 0 - gen K [(a, b), (b, a)] 1)) = _
  erw [act_pairing, CliffordAlgebra.contractLeft_ι, AlgHom.commutes, map_sub, coord_gen, coord_gen]
  simp [Disc.source]
  rfl

/-- Exchanging two elements of odd degree can change the sign of their product, and that sign is
seen: over the integers the product of two generators is not its own negative. -/
theorem exists_odd_symm :
    ∃ (F : IntervalFunctor.{0, 0, 0} ℤ Unit) (x : F.obj [((), ())]), x ∈ F.deg [((), ())] (-1) ∧
      F.perm (IntervalPerm.swap [((), ())] [((), ())])
          (F.comparison [((), ())] [((), ())] (x ⊗ₜ x)) =
        -F.comparison [((), ())] [((), ())] (x ⊗ₜ x) ∧
      F.comparison [((), ())] [((), ())] (x ⊗ₜ x) +
        F.comparison [((), ())] [((), ())] (x ⊗ₜ x) ≠ 0 := by
  let p : Unit × Unit := ((), ())
  refine ⟨(circle ℤ Unit).toIntervalFunctor, ExteriorAlgebra.ι ℤ (gen ℤ [p] 0),
    circle_gen_mem ℤ p, ?_, fun h => ?_⟩
  · refine ((circle ℤ Unit).comparison_symm (circle_gen_mem ℤ p) (circle_gen_mem ℤ p)).trans ?_
    rw [Int.negOnePow_odd _ (by decide)]
    exact (Units.neg_smul _ _).trans (congrArg Neg.neg (one_smul ℤˣ _))
  · have e : ((circle ℤ Unit).comparison [p] [p] (ExteriorAlgebra.ι ℤ (gen ℤ [p] 0) ⊗ₜ
        ExteriorAlgebra.ι ℤ (gen ℤ [p] 0)) : Value ℤ [p, p]) =
        ExteriorAlgebra.ι ℤ (gen ℤ [p, p] 0) * ExteriorAlgebra.ι ℤ (gen ℤ [p, p] 1) := by
      change product [p] [p] _ = _
      refine (product_tmul _ _).trans ?_
      erw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, push_gen, push_gen]
      simp [p]
    replace h : ExteriorAlgebra.ι ℤ (gen ℤ [p, p] 0) * ExteriorAlgebra.ι ℤ (gen ℤ [p, p] 1) +
        ExteriorAlgebra.ι ℤ (gen ℤ [p, p] 0) * ExteriorAlgebra.ι ℤ (gen ℤ [p, p] 1) = 0 :=
      ((congrArg₂ (· + ·) e e).symm.trans h : _)
    have h' := congrArg (contract (coord ℤ (fun i => decide (i = 0)) [p, p])) h
    rw [map_add, map_zero] at h'
    erw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, coord_gen,
      coord_gen] at h'
    simp [← map_add] at h'
    have h2 := congrFun h' ⟨1, by simp⟩
    simp [gen] at h2

/-- Two pairings of odd degree beside each other anticommute.  Without this sign twice the square
of every value of the pairing would vanish in dimension one; over the integers it need not. -/
theorem exists_pairing_sq :
    ∃ (Φ : UnitalExtendedCalabiYau.{0, 0, 0} ℤ Unit 1) (z : Φ.obj [((), ()), ((), ())])
      (x : Φ.obj []), z ∈ Φ.deg [((), ()), ((), ())] (-1) ∧
        (Φ.act (.pairing () ()) [] z : Φ.obj []) = x ∧
        Φ.comparison [] [] (x ⊗ₜ x) + Φ.comparison [] [] (x ⊗ₜ x) ≠ 0 := by
  refine ⟨circle ℤ Unit, ExteriorAlgebra.ι ℤ (gen ℤ [((), ()), ((), ())] 0),
    (1 : Value ℤ ([] : List (Unit × Unit))), ?_, circle_pairing ℤ () (), fun h => ?_⟩
  · exact mem_degree_of_mem (k := 1) (by
      show _ ∈ LinearMap.range (ExteriorAlgebra.ι ℤ) ^ 1
      rw [pow_one]; exact ⟨_, rfl⟩)
  · have e : ((circle ℤ Unit).comparison [] [] ((1 : Value ℤ ([] : List (Unit × Unit))) ⊗ₜ
        (1 : Value ℤ ([] : List (Unit × Unit)))) : Value ℤ ([] : List (Unit × Unit))) =
          (1 : Value ℤ ([] : List (Unit × Unit))) := by
      change product [] [] _ = _
      refine (product_tmul _ _).trans ?_
      exact (congrArg₂ (· * ·) (map_one _) (map_one _)).trans (one_mul _)
    replace h : (1 : Value ℤ ([] : List (Unit × Unit))) + 1 = 0 :=
      (congrArg₂ (· + ·) e e).symm.trans h
    have h' := congrArg ExteriorAlgebra.algebraMapInv h
    rw [map_add, map_one, map_zero] at h'
    exact absurd h' (by decide)

end Circle


section Morphisms

variable (K : Type w) [CommRing K] (a b : Λ) {d : ℤ}

/-- A morphism respects the pairing: one that fixes the value at the empty sequence and multiplies
the value at two opposite intervals by `c` has `c = 1`. -/
theorem hom_ground_pairing (f : ground Λ K ⟶ ground Λ K) (c : K) (h₀ : f.app [] (1 : K) = (1 : K))
    (hc : f.app [(a, b), (b, a)] (1 : K) = c) : c = 1 := by
  have h : f.app [] ((1 : K) * 1 : K) =
      (groundAct Λ K (.pairing a b) [] (f.app [(a, b), (b, a)] (1 : K)) : K) :=
    f.app_act (.pairing a b) [] (1 : K)
  erw [one_mul, h₀, hc, groundAct_apply] at h
  exact ((mul_one c).symm.trans h.symm :)

open CircleCohomology in
/-- Of the scalings of the generators of the circle only the trivial one is a morphism: the
pairing of `ε` with `1` is one. -/
theorem hom_circle_pairing [Nontrivial K] (f : circle K Λ ⟶ circle K Λ) (c : K)
    (h₀ : f.app [] (1 : Value K ([] : List (Λ × Λ))) = (1 : Value K ([] : List (Λ × Λ))))
    (hc : f.app [(a, b), (b, a)] (ExteriorAlgebra.ι K (gen K [(a, b), (b, a)] 0)) =
      c • ExteriorAlgebra.ι K (gen K [(a, b), (b, a)] 0)) : c = 1 := by
  have h := f.app_act (.pairing a b) [] (ExteriorAlgebra.ι K (gen K [(a, b), (b, a)] 0))
  erw [hc, circle_pairing, map_smul, circle_pairing, h₀] at h
  have h' := congrArg ExteriorAlgebra.algebraMapInv h
  erw [map_one, map_smul, map_one, smul_eq_mul, mul_one] at h'
  exact h'.symm

/-- Morphisms respect the permutations: two that agree at a sequence of intervals agree at the same
intervals in any other order. -/
theorem app_eq_of_perm (Φ Ψ : UnitalExtendedCalabiYau.{w, u, v} K Λ d) (f g : Φ ⟶ Ψ)
    (α β : List (Λ × Λ)) (σ : IntervalPerm α β) (h : f.app α = g.app α) : f.app β = g.app β := by
  let τ : IntervalPerm β α := ⟨σ.equiv.symm, fun i => by
    rw [← σ.get_equiv, σ.equiv.apply_symm_apply]⟩
  have hσ (y : Φ.obj β) : Φ.perm σ (Φ.perm τ y) = y := by
    rw [← Φ.perm_trans, show τ.trans σ = .refl β from IntervalPerm.ext σ.equiv.symm_trans_self,
      Φ.perm_refl]
  exact LinearMap.ext fun y => by rw [← hσ y, f.app_perm, g.app_perm, h]

/-- Isomorphisms are quasi-isomorphisms. -/
theorem quasiIso_of_isIso {Φ Ψ : UnitalExtendedCalabiYau.{w, u, v} K Λ d} (f : Φ ⟶ Ψ) [IsIso f] :
    UnitalExtendedCalabiYau.quasiIso f := fun α => by
  have hl : ∀ x, (inv f).app α (f.app α x) = x := fun x =>
    congrArg (fun g : Φ ⟶ Φ => g.app α x) (IsIso.hom_inv_id f)
  have hr : ∀ y, f.app α ((inv f).app α y) = y := fun y =>
    congrArg (fun g : Ψ ⟶ Ψ => g.app α y) (IsIso.inv_hom_id f)
  refine ⟨LinearMap.ext fun x => f.d_app x, fun x _ hx => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨(inv f).app α y, by rw [← (inv f).d_app, hy, hl]⟩
  · exact ⟨(inv f).app α z, by rw [← (inv f).d_app, hz, map_zero], 0,
      by rw [map_zero, hr, sub_self]⟩

/-- Composites of quasi-isomorphisms are quasi-isomorphisms. -/
theorem quasiIso_comp {Φ Ψ X : UnitalExtendedCalabiYau.{w, u, v} K Λ d} {f : Φ ⟶ Ψ} {g : Ψ ⟶ X}
    (hf : UnitalExtendedCalabiYau.quasiIso f) (hg : UnitalExtendedCalabiYau.quasiIso g) :
    UnitalExtendedCalabiYau.quasiIso (f ≫ g) := fun α => (hf α).comp (hg α)

open OnePoint (Triple tripleMul) in
/-- The maps `(a, u, v) ↦ (a, u + β v, c v)` respect the products and the discs. -/
theorem shear_mul_act (β c : ℚ) (x y : Triple) (g : Disc Λ) :
    let f : Triple → Triple := fun x => (x.1, x.2.1 + β * x.2.2, c * x.2.2)
    f (tripleMul x y) = tripleMul (f x) (f y) ∧
      f (Thickening.scalar g • x) = Thickening.scalar g • f x := by
  simp [tripleMul, Prod.ext_iff]
  constructor <;> constructor <;> ring

open OnePoint (Triple tripleDeg tripleD tripleMul) in
/-- A morphism is a chain map of degree zero.  The maps `(a, u, v) ↦ (a, u + β v, c v)` of the
thickened example respect the permutations, the products and the discs for all `β` and `c`; they
form a morphism only if `c = 1`, as otherwise they are no chain maps, and `β = 0`, as otherwise
they mix the degrees. -/
theorem exists_hom_shear_iff (β c : ℚ) :
    (∃ f : Thickening.thickened Λ ⟶ Thickening.thickened Λ, ∀ (α : List (Λ × Λ)) (x : Triple),
      (f.app α x : Triple) = (x.1, x.2.1 + β * x.2.2, c * x.2.2)) ↔ c = 1 ∧ β = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    let v : Triple := (0, 0, 1)
    have hd : (f.app [] (tripleD v) : Triple) = tripleD (f.app [] v : Triple) :=
      f.d_app (α := []) v
    have hm : (f.app [] v : Triple) ∈ tripleDeg 1 :=
      f.app_mem (α := []) (OnePoint.mem_tripleDeg.2 ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl⟩ :
        v ∈ tripleDeg 1)
    rw [hf, hf] at hd
    rw [hf] at hm
    obtain ⟨-, hu, -⟩ := OnePoint.mem_tripleDeg.1 hm
    refine ⟨?_, ?_⟩
    · simpa [tripleD, v] using (congrArg (fun y : Triple => y.2.1) hd).symm
    · simpa [v] using hu
  · rintro ⟨rfl, rfl⟩
    exact ⟨𝟙 _, fun α x => by simp; rfl⟩

open OnePoint (Triple tripleDeg tripleD tripleMul) in
/-- Forgetting the contractible part of the thickened example. -/
def forgetIdeal : Thickening.thickened Λ ⟶ ground Λ ℚ where
  app _ := LinearMap.fst ℚ ℚ (ℚ × ℚ)
  app_mem {α p x} h := by
    change (x : Triple).1 ∈ (if p = 0 then (⊤ : Submodule ℚ ℚ) else ⊥)
    rcases (OnePoint.mem_tripleDeg.1 (show (x : Triple) ∈ tripleDeg p from h)).1 with h | h
    · simp [h]
    · rw [h]; exact zero_mem _
  d_app {α} x := by
    change (tripleD (x : Triple)).1 = (0 : ℚ)
    rfl
  app_perm _ _ := rfl
  app_comparison _ _ := rfl
  app_act g α x := (show ∀ y : Triple, (Thickening.scalar g • y).1 = y.1 * factor Λ ℚ g from
    fun y => by cases g <;> simp [Thickening.scalar, factor]; split_ifs <;> simp) x

/-- A quasi-isomorphism need not be bijective. -/
theorem quasiIso_forgetIdeal_and_not_injective :
    UnitalExtendedCalabiYau.quasiIso (forgetIdeal (Λ := Λ)) ∧
      ¬ Function.Injective ((forgetIdeal (Λ := Λ)).app []) := by
  refine ⟨fun α => ⟨LinearMap.ext fun x => (forgetIdeal (Λ := Λ)).d_app x, fun x hx h => ?_,
    fun z _ => ⟨((show ℚ from z), (0, 0)), ?_, 0, ?_⟩⟩, fun h => ?_⟩
  · refine (show ∀ y : OnePoint.Triple, OnePoint.tripleD y = 0 →
      y.1 ∈ LinearMap.range (0 : ℚ →ₗ[ℚ] ℚ) → y ∈ LinearMap.range OnePoint.tripleD from
        fun y hy h' => ?_) x hx h
    obtain ⟨a, u, v⟩ := y
    obtain ⟨b, hb⟩ := h'
    have hv : v = 0 := by simpa [OnePoint.tripleD] using hy
    have ha : a = 0 := by simpa using hb.symm
    subst ha hv
    exact ⟨(0, 0, u), by simp [OnePoint.tripleD]⟩
  · show OnePoint.tripleD ((show ℚ from z), (0, 0)) = 0
    simp [OnePoint.tripleD]
  · exact (map_zero _).trans (sub_self _).symm
  · exact absurd (congrArg (fun y : OnePoint.Triple => y.2.1)
      (@h (((0 : ℚ), ((1 : ℚ), (0 : ℚ))) : OnePoint.Triple) 0 rfl)) one_ne_zero

end Morphisms

section AnyCharacteristic

variable {K : Type w} [Field K] {ι : Type u} {M : ComplexFamily.{w, v} K ι} {a b : ι}

/-- A functional that vanishes on the boundaries, with value one at an element that is no
boundary. -/
private theorem exists_functional {x : M.obj a} (hx : x ∉ LinearMap.range (M.d a)) :
    ∃ φ : M.obj a →ₗ[K] K, φ ∘ₗ M.d a = 0 ∧ φ x = 1 := by
  obtain ⟨φ, hφ, h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(φ x)⁻¹ • φ, LinearMap.ext fun y => ?_, by simp [hφ]⟩
  have : φ (M.d a y) = 0 := (Submodule.eq_bot_iff _).1 h _ ⟨_, ⟨y, rfl⟩, rfl⟩
  simp [this]

/-- A functional on the first factor that vanishes on boundaries takes boundaries of the tensor
product to boundaries. -/
private theorem evalLeft_mem_range {φ : M.obj a →ₗ[K] K} (hφ : φ ∘ₗ M.d a = 0)
    {t : M.obj a ⊗[K] M.obj b} (ht : t ∈ LinearMap.range (tensorD M M a b)) :
    TensorProduct.lid K _ (φ.rTensor _ t) ∈ LinearMap.range (M.d b) := by
  obtain ⟨s, rfl⟩ := ht
  have h : (TensorProduct.lid K (M.obj b)).toLinearMap ∘ₗ φ.rTensor _ ∘ₗ tensorD M M a b =
      M.d b ∘ₗ (TensorProduct.lid K (M.obj b)).toLinearMap ∘ₗ
        (φ ∘ₗ degreeSign M a).rTensor _ :=
    TensorProduct.ext' fun x y => by
      have := LinearMap.congr_fun hφ x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
      simp [tensorD, this]
  exact ⟨_, (LinearMap.congr_fun h s).symm⟩

private theorem tensorD_cycles {x : M.obj a} {y : M.obj b} (hx : M.d a x = 0)
    (hy : M.d b y = 0) : tensorD M M a b (x ⊗ₜ y) = 0 := by
  simp [tensorD, hx, hy]

private theorem generator_notMem_range {z : M.obj a}
    (hz : IsHomologyIso (0 : K →ₗ[K] K) (M.d a) (LinearMap.toSpanSingleton K (M.obj a) z)) :
    z ∉ LinearMap.range (M.d a) := fun h => by
  obtain ⟨r, hr⟩ := hz.2.1 1 rfl (by simpa using h)
  exact one_ne_zero (hr.symm.trans (LinearMap.zero_apply r))

/-- A generator of the homology can be scaled to an idempotent one. -/
private theorem exists_idempotent {m : M.obj a ⊗[K] M.obj a →ₗ[K] M.obj a}
    (hm : IsHomologyIso (tensorD M M a a) (M.d a) m) {y : M.obj a} (hy₀ : y ∈ M.deg a 0)
    (he : IsHomologyIso (0 : K →ₗ[K] K) (M.d a) (LinearMap.toSpanSingleton K (M.obj a) y)) :
    ∃ z ∈ M.deg a 0, IsHomologyIso (0 : K →ₗ[K] K) (M.d a)
      (LinearMap.toSpanSingleton K (M.obj a) z) ∧
      m (z ⊗ₜ z) - z ∈ LinearMap.range (M.d a) := by
  have hy : M.d a y = 0 := by simpa using (LinearMap.congr_fun he.1 1).symm
  have hyr := generator_notMem_range he
  obtain ⟨φ, hφ, hφy⟩ := exists_functional hyr
  have hcyc : M.d a (m (y ⊗ₜ y)) = 0 := by
    have := LinearMap.congr_fun hm.1 (y ⊗ₜ y)
    simpa [tensorD_cycles hy hy] using this.symm
  obtain ⟨c, -, hc⟩ := he.2.2 _ hcyc
  rw [LinearMap.toSpanSingleton_apply] at hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_zero] at hc
    have h := evalLeft_mem_range hφ (hm.2.1 _ (tensorD_cycles hy hy) hc)
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hφy, one_smul] at h
    exact hyr h
  refine ⟨c⁻¹ • y, (M.deg a 0).smul_mem _ hy₀, ⟨?_, fun r _ h => ?_, fun x hx => ?_⟩, ?_⟩
  · refine LinearMap.ext fun r => ?_
    simp [hy]
  · refine ⟨0, ?_⟩
    by_contra hr0
    have hr0 : r ≠ 0 := fun h => hr0 (by simp [h])
    have h' := (LinearMap.range (M.d a)).smul_mem (c * r⁻¹) h
    rw [LinearMap.toSpanSingleton_apply, smul_smul, smul_smul,
      show c * r⁻¹ * r * c⁻¹ = 1 by field_simp, one_smul] at h'
    exact hyr h'
  · obtain ⟨r, -, hr⟩ := he.2.2 x hx
    rw [LinearMap.toSpanSingleton_apply] at hr
    exact ⟨r * c, rfl, by
      rwa [LinearMap.toSpanSingleton_apply, smul_smul, mul_assoc, mul_inv_cancel₀ hc0, mul_one]⟩
  · have h := (LinearMap.range (M.d a)).smul_mem (c⁻¹ * c⁻¹) hc
    rw [smul_sub, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one] at h
    rwa [TensorProduct.smul_tmul_smul, map_smul]

/-- An idempotent class that generates the homology acts by the identity on homology. -/
private theorem unit_acts {m : M.obj a ⊗[K] M.obj a →ₗ[K] M.obj a}
    {l : M.obj a ⊗[K] M.obj b →ₗ[K] M.obj b}
    (hl : IsHomologyIso (tensorD M M a b) (M.d b) l)
    (hml : ∀ x y w, l (m (x ⊗ₜ y) ⊗ₜ w) = l (x ⊗ₜ l (y ⊗ₜ w))) {z : M.obj a}
    (hz : IsHomologyIso (0 : K →ₗ[K] K) (M.d a) (LinearMap.toSpanSingleton K (M.obj a) z))
    (hzz : m (z ⊗ₜ z) - z ∈ LinearMap.range (M.d a)) {w : M.obj b} (hw : M.d b w = 0) :
    l (z ⊗ₜ w) - w ∈ LinearMap.range (M.d b) := by
  have hz₀ : M.d a z = 0 := by simpa using (LinearMap.congr_fun hz.1 1).symm
  obtain ⟨φ, hφ, hφz⟩ := exists_functional (generator_notMem_range hz)
  have hd : ∀ t, M.d b (l t) = l (tensorD M M a b t) := fun t =>
    (LinearMap.congr_fun hl.1 t).symm
  have hlz : M.d b (l (z ⊗ₜ w)) = 0 := by rw [hd, tensorD_cycles hz₀ hw, map_zero]
  obtain ⟨s, hs⟩ := hzz
  have h := evalLeft_mem_range hφ (hl.2.1 (z ⊗ₜ (l (z ⊗ₜ w) - w))
    (tensorD_cycles hz₀ (by rw [map_sub, hlz, hw, sub_zero])) ⟨l (s ⊗ₜ w), by
      rw [hd, TensorProduct.tmul_sub, map_sub, ← hml, ← map_sub, ← TensorProduct.sub_tmul, ← hs]
      simp [tensorD, hw]⟩)
  simpa [hφz] using h

end AnyCharacteristic

section Sign

open OnePoint (Triple tripleDeg tripleD tripleMul mem_tripleDeg)

/-- Another product on the thickened rationals: the element of degree zero in the contractible
part is idempotent and fixes the element of degree one. -/
def idempotentMul : Triple →ₗ[ℚ] Triple →ₗ[ℚ] Triple :=
  LinearMap.mk₂ ℚ (fun x y => (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1 + x.2.1 * y.2.1,
      (x.1 + x.2.1) * y.2.2 + x.2.2 * (y.1 + y.2.1)))
    (fun x x' y => by ext <;> simp <;> ring) (fun r x y => by ext <;> simp <;> ring)
    (fun x y y' => by ext <;> simp <;> ring) (fun r x y => by ext <;> simp <;> ring)

/-- The two products agree up to the contractible part. -/
theorem fst_lift_idempotentMul (z : Triple ⊗[ℚ] Triple) :
    (TensorProduct.lift idempotentMul z).1 = (TensorProduct.lift tripleMul z).1 :=
  LinearMap.congr_fun (TensorProduct.ext' fun _ _ => rfl :
    LinearMap.fst ℚ ℚ (ℚ × ℚ) ∘ₗ TensorProduct.lift idempotentMul =
      LinearMap.fst ℚ ℚ (ℚ × ℚ) ∘ₗ TensorProduct.lift tripleMul) z

/-- The Leibniz rule. -/
theorem tripleD_idempotentMul {p : ℤ} {x : Triple} (y : Triple) (hx : x ∈ tripleDeg p) :
    tripleD (idempotentMul x y) =
      idempotentMul (tripleD x) y + p.negOnePow • idempotentMul x (tripleD y) := by
  obtain ⟨a, u, v⟩ := x
  obtain ⟨ha, hu, hv⟩ := mem_tripleDeg.1 hx
  rcases eq_or_ne p 0 with rfl | h0
  · obtain rfl : v = 0 := hv.resolve_left (by norm_num)
    ext <;> simp [idempotentMul, tripleD, add_mul]
  · obtain rfl : a = 0 := ha.resolve_left h0
    obtain rfl : u = 0 := hu.resolve_left h0
    rcases eq_or_ne p 1 with rfl | h1
    · ext <;> simp [idempotentMul, tripleD]
      ring
    · obtain rfl : v = 0 := hv.resolve_left h1
      ext <;> simp [idempotentMul, tripleD]

/-- Sequences of intervals valued in the thickened rationals, compared by that product. -/
def idempotentFunctor : IntervalFunctor.{0, 0, 0} ℚ Unit where
  toComplexFamily := Thickening.family Unit
  perm _ := LinearMap.id
  comparison _ _ := TensorProduct.lift idempotentMul
  perm_mem {_ _} _ {_ _} h := h
  d_perm _ _ := rfl
  perm_refl _ _ := rfl
  perm_trans _ _ _ := rfl
  comparison_mem {_ _ p q x y} hx hy := by
    refine (show ∀ x y : Triple, x ∈ tripleDeg p → y ∈ tripleDeg q →
      idempotentMul x y ∈ tripleDeg (p + q) from fun x y hx hy => ?_) x y hx hy
    obtain ⟨a, u, v⟩ := x
    obtain ⟨b, u', v'⟩ := y
    obtain ⟨ha, hu, hv⟩ := mem_tripleDeg.1 hx
    obtain ⟨hb, hu', hv'⟩ := mem_tripleDeg.1 hy
    refine mem_tripleDeg.2 ?_
    rcases eq_or_ne p 0 with rfl | h0
    · obtain rfl : v = 0 := hv.resolve_left (by norm_num)
      rcases eq_or_ne q 0 with rfl | h0'
      · obtain rfl : v' = 0 := hv'.resolve_left (by norm_num)
        simp [idempotentMul]
      · obtain rfl : b = 0 := hb.resolve_left h0'
        obtain rfl : u' = 0 := hu'.resolve_left h0'
        rcases hv' with rfl | rfl <;> simp [idempotentMul]
    · obtain rfl : a = 0 := ha.resolve_left h0
      obtain rfl : u = 0 := hu.resolve_left h0
      rcases eq_or_ne q 0 with rfl | h0'
      · obtain rfl : v' = 0 := hv'.resolve_left (by norm_num)
        rcases hv with rfl | rfl <;> simp [idempotentMul]
      · obtain rfl : b = 0 := hb.resolve_left h0'
        obtain rfl : u' = 0 := hu'.resolve_left h0'
        simp [idempotentMul]
  d_comparison y hx := tripleD_idempotentMul y hx
  comparison_perm _ _ _ _ := rfl
  comparison_assoc _ _ _ x y z := (show ∀ x y z : Triple,
    idempotentMul (idempotentMul x y) z = idempotentMul x (idempotentMul y z) from fun x y z => by
      ext <;> simp [idempotentMul] <;> ring) x y z
  comparison_symm {_ _ p q x y} hx hy := by
    refine (show ∀ x y : Triple, x ∈ tripleDeg p → y ∈ tripleDeg q →
      idempotentMul x y = (p * q).negOnePow • idempotentMul y x from fun x y hx hy => ?_) x y hx hy
    obtain ⟨a, u, v⟩ := x
    obtain ⟨b, u', v'⟩ := y
    obtain ⟨ha, hu, hv⟩ := mem_tripleDeg.1 hx
    obtain ⟨hb, hu', hv'⟩ := mem_tripleDeg.1 hy
    rcases eq_or_ne p 0 with rfl | h0
    · rw [zero_mul, Int.negOnePow_zero, one_smul]
      ext <;> simp [idempotentMul] <;> ring
    rcases eq_or_ne q 0 with rfl | h0'
    · rw [mul_zero, Int.negOnePow_zero, one_smul]
      ext <;> simp [idempotentMul] <;> ring
    obtain rfl : a = 0 := ha.resolve_left h0
    obtain rfl : u = 0 := hu.resolve_left h0
    obtain rfl : b = 0 := hb.resolve_left h0'
    obtain rfl : u' = 0 := hu'.resolve_left h0'
    ext <;> simp [idempotentMul]
  isHomologyIso_comparison α β := by
    obtain ⟨h₁, h₂, h₃⟩ := (Thickening.intervals Unit).isHomologyIso_comparison α β
    have hd : TensorProduct.lift idempotentMul ∘ₗ
        tensorD (Thickening.family Unit) (Thickening.family Unit) α β =
          tripleD ∘ₗ TensorProduct.lift idempotentMul := by
      refine TensorProduct.ext' fun x y => ?_
      let := (Thickening.family Unit).decomposition α
      induction x using DirectSum.Decomposition.inductionOn
        (ℳ := (Thickening.family Unit).deg α) with
      | zero => simp
      | add x x' hx hx' =>
        simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at hx hx' ⊢
        rw [hx, hx']
      | @homogeneous n g =>
        obtain ⟨g, hg⟩ := g
        simp only [LinearMap.comp_apply, tensorD_tmul _ _ hg, Units.smul_def, map_add, map_zsmul]
        exact (tripleD_idempotentMul y hg).symm
    have key : ∀ z : Triple ⊗[ℚ] Triple,
        tensorD (Thickening.family Unit) (Thickening.family Unit) α β z = 0 →
        TensorProduct.lift idempotentMul z - TensorProduct.lift tripleMul z ∈
          LinearMap.range tripleD := fun z hz => by
      have e : tripleD (TensorProduct.lift idempotentMul z) = 0 :=
        (LinearMap.congr_fun hd z).symm.trans (by simp [hz])
      have e' : tripleD (TensorProduct.lift tripleMul z) = 0 :=
        (LinearMap.congr_fun h₁ z).symm.trans ((congrArg _ hz).trans (map_zero _))
      refine ⟨(0, 0, (TensorProduct.lift idempotentMul z - TensorProduct.lift tripleMul z).2.1),
        Prod.ext ?_ (Prod.ext rfl ?_)⟩
      · simp [tripleD, fst_lift_idempotentMul]
      · have e₂ := congrArg (fun t : Triple => t.2.1) e
        have e₂' := congrArg (fun t : Triple => t.2.1) e'
        simp only [tripleD] at e₂ e₂' ⊢
        simp_all
    refine ⟨hd, fun x hx h => h₂ x hx ?_, fun z hz => ?_⟩
    · have := sub_mem h (key x hx)
      rwa [sub_sub_cancel] at this
    · obtain ⟨x, hx, h⟩ := h₃ z hz
      exact ⟨x, hx, (sub_sub_sub_cancel_right (z : Triple) _ _) ▸ sub_mem h (key x hx)⟩

/-- The boundary of a product carries the Koszul sign, so the product of an element of odd degree
with its own boundary need not vanish. -/
theorem exists_comparison_boundary_ne_zero :
    ∃ (F : IntervalFunctor.{0, 0, 0} ℚ Unit) (x : F.obj []), x ∈ F.deg [] 1 ∧
      F.comparison [] [] (x ⊗ₜ F.d [] x) ≠ 0 := by
  refine ⟨idempotentFunctor, ((0, 0, 1) : Triple), mem_tripleDeg.2 (by simp), fun h => ?_⟩
  have h' : (idempotentMul (0, 0, 1) (tripleD (0, 0, 1))).2.2 = 0 :=
    congrArg (fun t : Triple => t.2.2) h
  simp [idempotentMul, tripleD] at h'

end Sign

section Field

variable {K : Type w} [Field K] (F : IntervalFunctor.{w, u, v} K Λ)

/-- Nothing is asked at the empty sequence, and little is left open there: over a field the unit
goes to a unit up to quasi-isomorphism, or the extended category has no homology at all. -/
theorem unital_or_acyclic {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim) :
    (∃ x ∈ Φ.deg [] 0, IsHomologyIso (0 : K →ₗ[K] K) (Φ.d [])
        (LinearMap.toSpanSingleton K (Φ.obj []) x)) ∨
      ∀ (α : List (Λ × Λ)) (z : Φ.obj α), Φ.d α z = 0 → z ∈ LinearMap.range (Φ.d α) :=
  Φ.toIntervalFunctor.exists_generator_or_acyclic

/-- Over a field h-split is split on homology: the classes of two cycles multiply to the class of
their product, and this is a bijection from the tensor product of the homologies. -/
theorem split_on_homology (α β : List (Λ × Λ)) :
    ∃ f : totalHomology (F.d α) ⊗[K] totalHomology (F.d β) →ₗ[K] totalHomology (F.d (α ++ β)),
      (∀ (x : LinearMap.ker (F.d α)) (y : LinearMap.ker (F.d β)),
        ∃ h : F.comparison α β ((x : F.obj α) ⊗ₜ (y : F.obj β)) ∈ LinearMap.ker (F.d (α ++ β)),
          f (Submodule.Quotient.mk x ⊗ₜ Submodule.Quotient.mk y) =
            Submodule.Quotient.mk ⟨_, h⟩) ∧
      Function.Bijective f :=
  F.exists_bijective_homologyProduct α β

/-- Over a field the empty sequence has the homology of the ground field, and its generator acts as
the identity on the homology of every value, unless all values are acyclic as in
`exists_all_subsingleton`: but for the zero functor the unit law follows from h-splitness. -/
theorem acyclic_or_unit : (∀ α, LinearMap.ker (F.d α) ≤ LinearMap.range (F.d α)) ∨
    ∃ e ∈ F.deg [] 0, IsHomologyIso (0 : K →ₗ[K] K) (F.d [])
        (LinearMap.toSpanSingleton K (F.obj []) e) ∧
      ∀ α z, F.d α z = 0 → F.perm (.ofEq (List.nil_append α)) (F.comparison [] α (e ⊗ₜ z)) - z ∈
        LinearMap.range (F.d α) := by
  have hperm : ∀ {α} (σ : IntervalPerm α α) (x : F.obj α), σ.equiv = Equiv.refl _ →
      F.perm σ x = x := fun {α} σ x h => by
    rw [show σ = IntervalPerm.refl α from IntervalPerm.ext h, F.perm_refl]
  have hassoc : ∀ α (x y : F.obj []) (w : F.obj α),
      F.comparison [] α (F.comparison [] [] (x ⊗ₜ y) ⊗ₜ w) =
        F.comparison [] α (x ⊗ₜ F.comparison [] α (y ⊗ₜ w)) := fun α x y w =>
    (hperm _ _ (Equiv.ext fun _ => rfl)).symm.trans (F.comparison_assoc [] [] α x y w)
  rcases F.exists_generator_or_acyclic.symm with h | ⟨e, he₀, he⟩
  · refine .inl fun α => ?_
    intro z hz
    apply h α
    exact LinearMap.mem_ker.1 hz
  · obtain ⟨z, hz, hq, hzz⟩ := exists_idempotent (F.isHomologyIso_comparison [] []) he₀ he
    refine .inr ⟨z, hz, hq, fun α w hw => ?_⟩
    rw [hperm (α := α) (.ofEq (List.nil_append α)) _ (Equiv.ext fun _ => rfl)]
    exact unit_acts (F.isHomologyIso_comparison [] α) (hassoc α) hq hzz hw

/-- So the homology at a sequence is the tensor product of that at its first interval and that at
the others. -/
theorem homology_cons (p : Λ × Λ) (α : List (Λ × Λ)) :
    Nonempty (totalHomology (F.d [p]) ⊗[K] totalHomology (F.d α) ≃ₗ[K]
      totalHomology (F.d (p :: α))) := by
  obtain ⟨f, -, hf⟩ := F.exists_bijective_homologyProduct [p] α
  exact ⟨LinearEquiv.ofBijective f hf⟩

/-- Being h-split is exact: maps with the comparison maps of `F` up to a family of
quasi-isomorphisms out of `F` are quasi-isomorphisms. -/
theorem hSplit_of_quasiIso (N : ComplexFamily.{w, v} K (List (Λ × Λ)))
    (φ : ∀ α, F.obj α →ₗ[K] N.obj α) (hdeg : ∀ {α p x}, x ∈ F.deg α p → φ α x ∈ N.deg α p)
    (hφ : ∀ α, IsHomologyIso (F.d α) (N.d α) (φ α)) (α β : List (Λ × Λ))
    (g : N.obj α ⊗[K] N.obj β →ₗ[K] N.obj (α ++ β))
    (hg : g ∘ₗ tensorD N N α β = N.d (α ++ β) ∘ₗ g)
    (h : g ∘ₗ TensorProduct.map (φ α) (φ β) = φ (α ++ β) ∘ₗ F.comparison α β) :
    IsHomologyIso (tensorD N N α β) (N.d (α ++ β)) g :=
  (isHomologyIso_iff_of_quasiIso F.toComplexFamily N α β (α ++ β) φ hdeg hφ
    (F.isHomologyIso_comparison α β).1 hg h).1 (F.isHomologyIso_comparison α β)

end Field

end

end ChainFactorization.ExtendedSanity
