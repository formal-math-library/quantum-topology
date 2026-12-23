/-
Bounded linear forms on classical observables that kill products.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.FieldTheory.Prefactorization
import Canon.Lemmas.FieldTheory.BV.Convenient.Value
import Canon.Lemmas.FieldTheory.LocalConstancy.PointValue
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Forms on observables that kill products

A bounded linear form on the classical observables of Euclidean space that kills the products of
observables on disjoint opens without constant terms sees the constant and linear terms alone: terms
of higher degree are limits of combinations of products of values at distinct points.

## Main results

* `BVTheory.eq_zero_of_observableMul`: forms on observables.
* `BVTheory.eq_zero_of_map_mul`: forms on an algebra that is mapped onto the observables.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {k l m : ℕ} {p : ℤ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

/-- The sequence with a single coefficient is an observable. -/
theorem isClassicalObservable_single {G : Functional E k} (hG : G ∈ observableTerms E k U p) :
    IsClassicalObservable U p (Pi.single k G : Jet E) :=
  isClassicalObservable_of_coeff fun j => by
    rcases eq_or_ne j k with rfl | hj
    · simpa using hG
    · simp [hj]

/-- On smooth arrays the value of an observable is its coefficient. -/
theorem observableValue_of_isSmoothKernel {O : Jet E} (hU : IsOpen U)
    (hO : IsClassicalObservable U p O) (s : SectionOver E U) (hs : IsSmoothKernel s.kernel) :
    observableValue U s O = O s.degree s.kernel :=
  observableValue_eq hU s (hO.isDistribution _) (hO.hasCompactSupportIn _).isCompact_distSupport
    (hO.hasCompactSupportIn _).distSupport_subset hs fun _ _ => .rfl

/-- The tuples of points whose first one differs from the others are dense. -/
theorem dense_setOf_ne_first (hn : 0 < n) (l : ℕ) :
    Dense {y : Fin (1 + l) → EuclideanSpace ℝ (Fin n) |
      ∀ j, y (Fin.natAdd 1 j) ≠ y (Fin.castAdd l 0)} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine Metric.dense_iff.2 fun y ε hε => ?_
  obtain ⟨v, hv, hvy⟩ := ((finite_range fun j => y (Fin.natAdd 1 j)).countable.dense_compl
    ℝ).exists_dist_lt (y (Fin.castAdd l 0)) hε
  refine ⟨update y (Fin.castAdd l 0) v, ?_, fun j => ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rcases eq_or_ne i (Fin.castAdd l 0) with rfl | hi
    · rw [update_self, dist_comm]
      exact hvy
    · rw [update_of_ne hi, dist_self]
      exact hε
  · have hne : Fin.natAdd 1 j ≠ Fin.castAdd l 0 := fun h => by simp [Fin.ext_iff] at h
    rw [update_self, update_of_ne hne]
    exact fun h => hv ⟨j, h⟩

/-- The product term with zero in front is zero. -/
theorem mulTerm_zero_left (G : Functional E l) : mulTerm m (0 : Functional E k) G = 0 := by
  simpa using mulTerm_smul_left (m := m) 0 (0 : Functional E k) G

/-- The product term with zero behind is zero. -/
theorem mulTerm_zero_right {F : Functional E k} (hF : F 0 = 0) :
    mulTerm m F (0 : Functional E l) = 0 := by
  by_cases h : k + l = m
  · subst h
    rw [mulTerm_add]
    exact (onSmooth_congr fun s _ => Finset.sum_eq_zero fun π _ => hF).trans
      (funext fun s => ite_self 0)
  · exact mulTerm_of_ne _ _ h

/-- A product of observables without constant terms has no linear term. -/
theorem observableMul_one_eq_zero {A B : Jet E} (hA : A 0 = 0) (hA1 : A 1 0 = 0) (hB : B 0 = 0) :
    observableMul A B 1 = 0 := by
  rw [observableMul_eq_sum]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  obtain ⟨rfl, -⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  · rw [hA, mulTerm_zero_left]
  · rw [hB, mulTerm_zero_right hA1]

/-- The product of observables with one coefficient each has one coefficient. -/
theorem observableMul_single {F : Functional E k} (hF : F 0 = 0) (G : Functional E l) :
    observableMul (Pi.single k F) (Pi.single l G) = Pi.single (k + l) (mulTerm (k + l) F G) := by
  funext m
  rw [observableMul_eq_sum, Finset.sum_eq_single (k, l)]
  · rcases eq_or_ne m (k + l) with rfl | hm
    · simp
    · rw [Pi.single_eq_of_ne hm, mulTerm_of_ne _ _ (Ne.symm hm)]
  · rintro ⟨i, j⟩ - hij
    rcases eq_or_ne i k with rfl | hi
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne fun h => hij (Prod.ext rfl h),
        mulTerm_zero_right hF]
    · rw [Pi.single_eq_of_ne hi, mulTerm_zero_left]
  · intro h
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact mulTerm_of_ne _ _ fun h' => h (Finset.mem_antidiagonal.2 h')

/-- **A bounded form that kills products kills all terms of higher degree**: if it vanishes on the
products of observables on disjoint opens without constant terms, it vanishes on the observables
whose constant and linear terms are zero. -/
theorem eq_zero_of_observableMul (hn : 0 < n) {ψ : Jet E → ℝ}
    (hadd : ∀ O O' : Jet E, IsClassicalObservable univ p O → IsClassicalObservable univ p O' →
      ψ (O + O') = ψ O + ψ O')
    (hsmul : ∀ (c : ℝ) (O : Jet E), IsClassicalObservable univ p O → ψ (c • O) = c * ψ O)
    (hbd : ∀ B ⊆ {O : Jet E | IsClassicalObservable univ p O},
      IsScalarlyBounded (observableValue univ) B → ∃ c : ℝ, ∀ O ∈ B, |ψ O| ≤ c)
    (hmul : ∀ U V : Opens (EuclideanSpace ℝ (Fin n)), Disjoint U V → ∀ q r, q + r = p →
      ∀ A B : Jet E, IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) q A →
        IsClassicalObservable (V : Set (EuclideanSpace ℝ (Fin n))) r B → A 0 = 0 → B 0 = 0 →
          ψ (observableMul A B) = 0)
    {O : Jet E} (hO : IsClassicalObservable univ p O) (h0 : O 0 = 0) (h1 : O 1 = 0) : ψ O = 0 := by
  have hψ0 : ψ 0 = 0 := by
    simpa using hsmul 0 0 (isClassicalObservable_of_coeff fun k => zero_mem _)
  have hsec : ∀ a : SectionOver E univ, IsSmoothKernel a.kernel := fun a =>
    contMDiffOn_univ.1 (by simpa using a.contMDiffOn)
  -- the terms of each degree above one
  have hterm : ∀ l, 0 < l → ∀ F ∈ observableTerms E (1 + l) univ p,
      ψ (Pi.single (1 + l) F) = 0 := fun l hl F hF => by
    let ψl : observableTerms E (1 + l) (univ : Set (EuclideanSpace ℝ (Fin n))) p →ₗ[ℝ] ℝ :=
      { toFun := fun F => ψ (Pi.single (1 + l) F.1)
        map_add' := fun F G => by
          rw [Submodule.coe_add, Pi.single_add, hadd _ _ (isClassicalObservable_single F.2)
            (isClassicalObservable_single G.2)]
        map_smul' := fun c F => by
          rw [Submodule.coe_smul, Pi.single_smul, hsmul _ _ (isClassicalObservable_single F.2)]
          rfl }
    have h := eq_zero_of_dense (dense_setOf_ne_first hn l) ψl (fun B hB => ?_) fun y hy α hα => ?_
    · exact congrArg (fun f => f ⟨F, hF⟩) h
    · obtain ⟨c, hc⟩ := hbd ((fun F => Pi.single (1 + l) F.1) '' B)
        (by rintro _ ⟨F, -, rfl⟩; exact isClassicalObservable_single F.2) fun a => by
          have ha := hsec a
          have hv : ∀ F ∈ B, observableValue univ a (Pi.single (1 + l) F.1) =
              (Pi.single (1 + l) F.1 : Jet E) a.degree a.kernel := fun F _ =>
            observableValue_of_isSmoothKernel isOpen_univ (isClassicalObservable_single F.2) a ha
          obtain ⟨d, s, hs⟩ := a
          rcases eq_or_ne d (1 + l) with rfl | hd
          · obtain ⟨c, hc⟩ := hB s ha
            refine ⟨c, ?_⟩
            rintro _ ⟨F, hF, rfl⟩
            rw [hv F hF, Pi.single_eq_same]
            exact hc F hF
          · refine ⟨0, ?_⟩
            rintro _ ⟨F, hF, rfl⟩
            rw [hv F hF, Pi.single_eq_of_ne hd]
            exact (abs_zero).le
      exact ⟨c, fun F hF => hc _ ⟨F, hF, rfl⟩⟩
    · let y₀ : Fin 1 → EuclideanSpace ℝ (Fin n) := y ∘ Fin.castAdd l
      let z : Fin l → EuclideanSpace ℝ (Fin n) := y ∘ Fin.natAdd 1
      let α₀ : Fin 1 → Fin E.size := α ∘ Fin.castAdd l
      let β : Fin l → Fin E.size := α ∘ Fin.natAdd 1
      have hyz : Fin.append y₀ z = y := Fin.append_castAdd_natAdd
      have hαβ : Fin.append α₀ β = α := Fin.append_castAdd_natAdd
      obtain ⟨U, V, hU, hV, hyU, hzV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
        (isCompact_singleton (x := y₀ 0)) (finite_range z).isCompact
        (disjoint_singleton_left.2 fun ⟨j, hj⟩ => hy j hj)
      have hF := pointValue_mem (E := E) (U := U) (y := y₀) (α := α₀)
        (fun i => by rw [Fin.fin_one_eq_zero i]; exact hyU rfl) (add_neg_cancel _)
      have hG := pointValue_mem (E := E) (U := V) (y := z) (α := β)
        (fun i => hzV ⟨i, rfl⟩) (add_neg_cancel _)
      have hF' := mem_observableTerms_of_slotTerms (symmetrise_mem hF) (isSymmetric_symmetrise _)
      have hG' := mem_observableTerms_of_slotTerms (symmetrise_mem hG) (isSymmetric_symmetrise _)
      have hdeg : -E.wordDegree α₀ + -E.wordDegree β = p := by
        rw [← hαβ, wordDegree_append] at hα
        omega
      obtain ⟨c, hc, h⟩ := mulTerm_pointValue (p := p) y₀ α₀ z β
      have hmem : mulTerm (1 + l) (symmetrise (pointValue y₀ α₀)) (symmetrise (pointValue z β)) ∈
          observableTerms E (1 + l) univ p :=
        hdeg ▸ mulTerm_mem (observableTerms_mono (subset_univ U) hF')
          (observableTerms_mono (subset_univ V) hG')
      refine ⟨c⁻¹ • ⟨_, hmem⟩, ?_, fun s hs => ?_⟩
      · rw [map_smul, smul_eq_mul]
        refine mul_eq_zero_of_right _ ?_
        show ψ (Pi.single (1 + l) _) = 0
        rw [← observableMul_single hF'.1.map_zero]
        exact hmul ⟨U, hU⟩ ⟨V, hV⟩ (Opens.coe_disjoint.1 hUV) _ _ hdeg _ _
          (isClassicalObservable_single hF') (isClassicalObservable_single hG')
          (Pi.single_eq_of_ne (by omega) _) (Pi.single_eq_of_ne (by omega) _)
      · show c⁻¹ * mulTerm (1 + l) _ _ s.1 = _
        rw [h s hs, hyz, hαβ, inv_mul_cancel_left₀ hc]
  -- the remainders
  let R : ℕ → Jet E := fun N k => if k < N then 0 else O k
  have hR : ∀ N, IsClassicalObservable univ p (R N) := fun N => isClassicalObservable_of_coeff
    fun k => by
      by_cases h : k < N
      · simp [R, h]
      · simpa [R, h] using hO.coeff k
  have hψR : ∀ N, ψ (R N) = ψ O := fun N => by
    induction N with
    | zero => rfl
    | succ N ih =>
      have e : R N = Pi.single N (O N) + R (N + 1) := by
        funext k
        rcases lt_trichotomy k N with h | rfl | h
        · simp [R, h, h.ne, h.not_gt]
        · simp [R]
        · simp [R, h.ne', h.not_gt, h.not_ge]
      have h : ψ (Pi.single N (O N)) = 0 := by
        match N with
        | 0 => rw [h0, Pi.single_zero, hψ0]
        | 1 => rw [h1, Pi.single_zero, hψ0]
        | l + 2 =>
          have := hterm (l + 1) l.succ_pos
          rw [show 1 + (l + 1) = l + 2 by omega] at this
          exact this _ (hO.coeff _)
      rw [← ih, e, hadd _ _ (isClassicalObservable_single (hO.coeff N)) (hR (N + 1)), h, zero_add]
  obtain ⟨C, hC⟩ := hbd (range fun N : ℕ => (N : ℝ) • R N)
    (by
      rintro _ ⟨N, rfl⟩
      exact isClassicalObservable_of_coeff fun k => Submodule.smul_mem _ _ ((hR N).coeff k))
    fun a => ⟨a.degree * |O a.degree a.kernel|, by
      rintro _ ⟨N, rfl⟩
      rw [observableValue_smul isOpen_univ a _ (hR N),
        observableValue_of_isSmoothKernel isOpen_univ (hR N) a (hsec a)]
      by_cases h : a.degree < N
      · simp only [R, h, if_true, Pi.zero_apply, mul_zero, abs_zero]
        positivity
      · simp only [R, h, if_false, abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (not_lt.1 h)) (abs_nonneg _)⟩
  by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_gt (C / |ψ O|)
  have h := hC _ ⟨N, rfl⟩
  rw [hsmul _ _ (hR N), hψR, abs_mul, Nat.abs_cast] at h
  rw [div_lt_iff₀ (abs_pos.2 hne)] at hN
  exact hN.not_ge h

variable {R : Type*} [CommRing R] {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}

/-- **A bounded form that kills products**, on an algebra that is mapped onto the classical
observables with its products, vanishes where the constant and linear terms do. -/
theorem eq_zero_of_map_mul [Algebra ℝ R] (hn : 0 < n) {π : ∀ U p, (F.obj U).X p →+ Jet E}
    (hrange : ∀ U p, range (π U p) =
      {O | IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O})
    (hsmul : ∀ (c : ℝ) a, π ⊤ p (algebraMap ℝ R c • a) = c • π ⊤ p a)
    (hmul : ∀ {U V} (hd : Disjoint U V) {q r} (hr : q + r = p) a b,
      π ⊤ p (F.mul le_top le_top hd hr a b) = observableMul (π U q a) (π V r b))
    {ψ : (F.obj ⊤).X p →+ ℝ} (hψ : ∀ (c : ℝ) a, ψ (algebraMap ℝ R c • a) = c * ψ a)
    (hker : ∀ a, π ⊤ p a = 0 → ψ a = 0)
    (hbd : ∀ B ⊆ range (π ⊤ p), IsScalarlyBounded (observableValue univ) B →
      ∃ S, π ⊤ p '' S = B ∧ ∃ c : ℝ, ∀ a ∈ S, |ψ a| ≤ c)
    (hψmul : ∀ U V (hd : Disjoint U V) q r (hr : q + r = p) a b, π U q a 0 = 0 → π V r b 0 = 0 →
      ψ (F.mul le_top le_top hd hr a b) = 0)
    {a : (F.obj ⊤).X p} (h0 : π ⊤ p a 0 = 0) (h1 : π ⊤ p a 1 = 0) : ψ a = 0 := by
  have hcongr : ∀ a b, π ⊤ p a = π ⊤ p b → ψ a = ψ b := fun a b h => by
    rw [← sub_eq_zero, ← map_sub]
    exact hker _ (by rw [map_sub, h, sub_self])
  have htop : ∀ O : Jet E, IsClassicalObservable univ p O ↔ O ∈ range (π ⊤ p) := fun O => by
    rw [hrange]
    rfl
  let lift : Jet E → (F.obj ⊤).X p := invFun (π ⊤ p)
  have hlift : ∀ O, IsClassicalObservable univ p O → π ⊤ p (lift O) = O := fun O hO =>
    invFun_eq ((htop O).1 hO)
  have ha := (htop _).2 ⟨a, rfl⟩
  rw [← hcongr (lift (π ⊤ p a)) a (hlift _ ha)]
  refine eq_zero_of_observableMul (ψ := fun O => ψ (lift O)) hn (fun O O' hO hO' => ?_)
    (fun c O hO => ?_) (fun B hB hb => ?_) (fun U V hd q r hr A B hA hB hA0 hB0 => ?_) ha h0 h1
  · rw [← map_add]
    refine hcongr _ _ ?_
    rw [map_add, hlift O hO, hlift O' hO', hlift]
    exact isClassicalObservable_of_coeff fun k => add_mem (hO.coeff k) (hO'.coeff k)
  · rw [← hψ]
    refine hcongr _ _ ?_
    rw [hsmul, hlift O hO, hlift]
    exact isClassicalObservable_of_coeff fun k => Submodule.smul_mem _ c (hO.coeff k)
  · obtain ⟨S, rfl, c, hc⟩ := hbd B (fun O hO => (htop O).1 (hB hO)) hb
    refine ⟨c, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    rw [hcongr _ b (hlift _ ((htop _).2 ⟨b, rfl⟩))]
    exact hc b hb
  · obtain ⟨a, rfl⟩ := (hrange U q).superset hA
    obtain ⟨b, rfl⟩ := (hrange V r).superset hB
    rw [← hmul hd hr, hcongr _ _ (hlift _ ((htop _).2 ⟨_, rfl⟩))]
    exact hψmul U V hd q r hr a b hA0 hB0

end BVTheory
