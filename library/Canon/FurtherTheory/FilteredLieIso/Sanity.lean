import Canon.FurtherTheory.FilteredLieIso
import Canon.Lemmas.FurtherTheory.FreeGroupMalcev
import Canon.Lemmas.FurtherTheory.GradedLieCompletion
import Canon.Lemmas.StatementNotions.CompleteHopf.Completion
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for isomorphisms of filtered Lie algebras

* If a Lie algebra is isomorphic to the completion of a graded one, then its filtration is a
  complete filtration of a Lie algebra, the graded one is graded, and it is the associated graded
  Lie algebra.
* The formal sums form a Lie algebra, and the isomorphisms are those of Lie algebras onto it.  In
  degree zero they are the isomorphisms of Lie algebras.
* The Malcev Lie algebra of a free group is the completed free Lie algebra.
* Polynomials, with the bracket zero, are not the completion of a graded Lie algebra, and the
  negative of an isomorphism is in general not one.
-/

noncomputable section

open GoldmanTuraev StatementNotions

namespace FurtherTheory.FilteredLieIsoSanity

section General

variable {k M L : Type*} [CommRing k] [LieRing M] [LieAlgebra k M] [LieRing L] [LieAlgebra k L]
  {F : ℕ → Submodule k M} {ℳ : ℕ → Submodule k L} {e : M ≃ₗ[k] GradedCompletion.space ℳ}

/-- The filtration begins with the whole Lie algebra. -/
theorem filtration_zero (h : IsFilteredLieIso F ℳ e) : F 0 = ⊤ :=
  eq_top_iff.2 fun x _ => (h.mem_iff x 0).2 fun d hd => absurd hd (Nat.not_lt_zero d)

/-- The filtration decreases. -/
theorem filtration_antitone (h : IsFilteredLieIso F ℳ e) : Antitone F := fun i j hij x hx =>
  (h.mem_iff x i).2 fun d hd => (h.mem_iff x j).1 hx d (hd.trans_le hij)

/-- **Filtrations of Lie algebras.**  The brackets of the `i`-th and the `j`-th step lie in the
`(i + j)`-th. -/
theorem lie_mem_filtration (h : IsFilteredLieIso F ℳ e) {i j : ℕ} {x y : M} (hx : x ∈ F i)
    (hy : y ∈ F j) : ⁅x, y⁆ ∈ F (i + j) := by
  rw [h.mem_iff] at hx hy ⊢
  intro d hd
  rw [h.map_lie]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rcases lt_or_ge q.1 i with h1 | h1
  · rw [hx _ h1, zero_lie]
  · rw [hy _ (by omega), lie_zero]

/-- The first step is the whole Lie algebra exactly if nothing has degree zero. -/
theorem filtration_one_eq_top_iff (h : IsFilteredLieIso F ℳ e) : F 1 = ⊤ ↔ ℳ 0 = ⊥ := by
  refine ⟨fun h1 => (Submodule.eq_bot_iff _).2 fun a ha => ?_, fun h0 => eq_top_iff.2 fun x _ => ?_⟩
  · obtain ⟨v, hv⟩ := exists_eq_single ha
    have h2 := (h.mem_iff (e.symm v) 1).1 (h1 ▸ Submodule.mem_top) 0 one_pos
    rwa [e.apply_symm_apply, hv, Pi.single_eq_same] at h2
  · refine (h.mem_iff x 1).2 fun d hd => ?_
    obtain rfl := Nat.lt_one_iff.1 hd
    exact (Submodule.mem_bot k).1 (h0 ▸ (e x).2 0)

/-- **Completeness.**  A Lie algebra that is isomorphic to the completion of a graded one is
complete. -/
theorem complete (h : IsFilteredLieIso F ℳ e) : Function.Bijective (filtrationCompletion.of F) := by
  have hF := filtration_antitone h
  refine isCompletion_id_iff.1 (isCompletion_of_forall hF hF (fun _ _ => Iff.rfl)
    (fun m z => ⟨z, by simp⟩) (fun z hz => ?_) fun a ha => ?_)
  · refine e.map_eq_zero_iff.1 (Subtype.ext (funext fun d => ?_))
    exact (h.mem_iff z (d + 1)).1 (hz _) d d.lt_succ_self
  · refine ⟨e.symm ⟨fun d => (e (a (d + 1))).1 d, fun d => (e _).2 d⟩, fun m =>
      (h.mem_iff _ m).2 fun d hd => ?_⟩
    have h1 := (h.mem_iff _ _).1 (ha (d + 1) m hd) d d.lt_succ_self
    rw [map_sub] at h1 ⊢
    rw [LinearMap.id_apply, e.apply_symm_apply]
    exact sub_eq_zero.2 (sub_eq_zero.1 h1).symm

/-- **Graded Lie algebras.**  The brackets of the parts of degrees `i` and `j` lie in the part of
degree `i + j`. -/
theorem gradedBracket (h : IsFilteredLieIso F ℳ e) : SetLike.GradedBracket ℳ :=
  ⟨fun i j a b ha hb => by
    obtain ⟨v, hv⟩ := exists_eq_single ha
    obtain ⟨w, hw⟩ := exists_eq_single hb
    have h1 := (e ⁅e.symm v, e.symm w⁆).2 (i + j)
    rwa [h.map_lie, e.apply_symm_apply, e.apply_symm_apply, hv, hw, sum_lie_single,
      Pi.single_eq_same] at h1⟩

/-- **The associated graded Lie algebra.**  The first term gives an isomorphism from the quotient
of the `i`-th step by the next onto the part of degree `i`, and the first term of a bracket is the
bracket of the first terms. -/
theorem leading_term (h : IsFilteredLieIso F ℳ e) (i j : ℕ) :
    (∀ a ∈ ℳ i, ∃ x ∈ F i, (e x).1 i = a) ∧ (∀ x ∈ F i, (e x).1 i = 0 ↔ x ∈ F (i + 1)) ∧
      ∀ x ∈ F i, ∀ y ∈ F j, (e ⁅x, y⁆).1 (i + j) = ⁅(e x).1 i, (e y).1 j⁆ := by
  refine ⟨fun a ha => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨v, hv⟩ := exists_eq_single ha
    refine ⟨e.symm v, (h.mem_iff _ i).2 fun d hd => ?_, ?_⟩ <;> rw [e.apply_symm_apply, hv]
    exacts [Pi.single_eq_of_ne hd.ne _, Pi.single_eq_same i _]
  · rw [h.mem_iff] at hx ⊢
    exact ⟨fun h0 d hd => (Nat.lt_succ_iff_lt_or_eq.1 hd).elim (hx d) fun h1 => h1 ▸ h0,
      fun h1 => h1 i i.lt_succ_self⟩
  · rw [h.map_lie]
    refine Finset.sum_eq_single_of_mem (i, j) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)
      fun q hq hne => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rcases lt_trichotomy q.1 i with h1 | h1 | h1
    · rw [(h.mem_iff x i).1 hx _ h1, zero_lie]
    · exact absurd (Prod.ext h1 (by omega)) hne
    · rw [(h.mem_iff y j).1 hy _ (by omega), lie_zero]

/-- The negative of an isomorphism is one exactly if twice every bracket vanishes. -/
theorem neg_iff (h : IsFilteredLieIso F ℳ e) :
    IsFilteredLieIso F ℳ (e.trans (LinearEquiv.neg k)) ↔ ∀ x y : M, 2 • ⁅x, y⁆ = 0 := by
  have h1 : ∀ x d, (e.trans (LinearEquiv.neg k) x).1 d = -(e x).1 d := fun _ _ => rfl
  have h2 : ∀ x y : M, 2 • ⁅x, y⁆ = 0 ↔ ∀ d, -(e ⁅x, y⁆).1 d = (e ⁅x, y⁆).1 d := fun x y => by
    rw [← e.map_eq_zero_iff, map_nsmul, two_nsmul, ← neg_eq_iff_add_eq_zero, Subtype.ext_iff,
      funext_iff]
    rfl
  refine ⟨fun h' x y => (h2 x y).2 fun d => ?_, fun h0 => ⟨fun x y d => ?_, fun x m => ?_⟩⟩
  · rw [← h1, h'.map_lie, h.map_lie]
    simp only [h1, neg_lie, lie_neg, neg_neg]
  · rw [h1, (h2 x y).1 (h0 x y), h.map_lie]
    simp only [h1, neg_lie, lie_neg, neg_neg]
  · rw [h.mem_iff]
    simp only [h1, neg_eq_zero]

/-- **Lie algebras in degree zero.**  When both Lie algebras lie in degree zero, an isomorphism of
filtered Lie algebras is an isomorphism of Lie algebras. -/
theorem degree_zero_iff
    (e : M ≃ₗ[k] GradedCompletion.space fun d => if d = 0 then (⊤ : Submodule k L) else ⊥) :
    IsFilteredLieIso (fun m => if m = 0 then ⊤ else ⊥) (fun d => if d = 0 then ⊤ else ⊥) e ↔
      ∀ x y, (e ⁅x, y⁆).1 0 = ⁅(e x).1 0, (e y).1 0⁆ := by
  have h0 : ∀ x {d}, d ≠ 0 → (e x).1 d = 0 := fun x d hd => by
    have h : (e x).1 d ∈ if d = 0 then (⊤ : Submodule k L) else ⊥ := (e x).2 d
    rwa [if_neg hd, Submodule.mem_bot] at h
  refine ⟨fun h x y => by rw [h.map_lie]; simp, fun h => ⟨fun x y d => ?_, fun x m => ?_⟩⟩
  · rcases eq_or_ne d 0 with rfl | hd
    · rw [h]; simp
    · rw [h0 _ hd, Finset.sum_eq_zero]
      intro q hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rcases eq_or_ne q.1 0 with h1 | h1
      · rw [h0 y (by omega : q.2 ≠ 0), lie_zero]
      · rw [h0 x h1, zero_lie]
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [if_neg hm, Submodule.mem_bot, ← e.map_eq_zero_iff]
      refine ⟨fun h1 d _ => h1 ▸ rfl, fun h1 => Subtype.ext (funext fun d => ?_)⟩
      rcases eq_or_ne d 0 with rfl | hd
      exacts [h1 0 (Nat.pos_of_ne_zero hm), h0 x hd]

variable (ℳ) in
/-- **The completed Lie algebra.**  The formal sums of homogeneous elements of a graded Lie algebra
form a Lie algebra that contains the homogeneous elements with their brackets.  The isomorphisms of
filtered Lie algebras are the isomorphisms of Lie algebras onto it that respect the orders. -/
theorem exists_lieRing [SetLike.GradedBracket ℳ] :
    ∃ R : LieRing (GradedCompletion.space ℳ), R.toAddCommGroup = Submodule.addCommGroup _ ∧
      (∀ (i j : ℕ) (a b : L) (v w : GradedCompletion.space ℳ), v.1 = Pi.single i a →
        w.1 = Pi.single j b → ⁅v, w⁆.1 = Pi.single (i + j) ⁅a, b⁆) ∧
      ∀ (F : ℕ → Submodule k M) (e : M ≃ₗ[k] GradedCompletion.space ℳ), IsFilteredLieIso F ℳ e ↔
        (∀ x y, e ⁅x, y⁆ = ⁅e x, e y⁆) ∧ ∀ x m, x ∈ F m ↔ ∀ d < m, (e x).1 d = 0 := by
  refine ⟨completedLieRing ℳ, rfl, fun i j a b v w hv hw => funext fun d => ?_, fun F e =>
    ⟨fun h => ⟨fun x y => Subtype.ext (funext fun d => h.map_lie x y d), h.mem_iff⟩,
      fun h => ⟨fun x y d => congrFun (congrArg Subtype.val (h.1 x y)) d, h.2⟩⟩⟩
  refine Eq.trans ?_ (sum_lie_single i j a b d)
  rw [← hv, ← hw]
  rfl

/-- Isomorphisms of Lie algebras that respect the filtrations compose with them. -/
theorem comp {M' : Type*} [LieRing M'] [LieAlgebra k M'] (h : IsFilteredLieIso F ℳ e)
    (f : M' ≃ₗ⁅k⁆ M) : IsFilteredLieIso (fun m => (F m).comap f.toLinearEquiv.toLinearMap) ℳ
      (f.toLinearEquiv.trans e) :=
  ⟨fun x y d => (congrArg (fun z => (e z).1 d) (f.map_lie x y)).trans (h.map_lie _ _ d),
    fun x m => h.mem_iff (f x) m⟩

end General

attribute [local instance 100] LieRing.ofAssociativeRing

open Polynomial in
/-- **Polynomials**, with the bracket zero and the filtration by the powers of the variable, are not
the completion of a graded Lie algebra: they are not complete. -/
theorem not_isFilteredLieIso_polynomial {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (ℳ : ℕ → Submodule k L) (e : k[X] ≃ₗ[k] GradedCompletion.space ℳ) :
    ¬ IsFilteredLieIso (fun m => (Ideal.span {(X : k[X]) ^ m}).restrictScalars k) ℳ e := fun h => by
  obtain ⟨p, hp⟩ := (isCompletion_id_iff.2 (complete h)).exists_limit
    (a := fun m => ∑ i ∈ Finset.range m, X ^ i) fun m m' hm => by
      rw [← Finset.sum_Ico_eq_sub _ hm]
      exact sum_mem fun i hi =>
        Ideal.mem_span_singleton.2 (pow_dvd_pow X (Finset.mem_Ico.1 hi).1)
  have h1 : p.coeff p.natDegree.succ = 1 := by
    have h2 := X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (hp (p.natDegree + 2)))
      p.natDegree.succ (by omega)
    rw [LinearMap.id_apply, coeff_sub, sub_eq_zero] at h2
    rw [h2, finsetSum_coeff]
    simp [coeff_X_pow]
  rw [coeff_eq_zero_of_natDegree_lt p.natDegree.lt_succ_self] at h1
  exact zero_ne_one h1

open Group GroupAlgebraCompletion GradedCompletion in
/-- **Free groups.**  In characteristic zero the completed group algebra of the free group on `X` is
the algebra of series in non-commuting variables `X_x`, by `x ↦ exp X_x`, and this gives an
isomorphism of filtered Lie algebras from the Malcev Lie algebra onto the completed free Lie
algebra. -/
theorem exists_freeGroup (k X : Type*) [Field k] [CharZero k] :
    ∃ φ : GroupAlgebraCompletion k (FreeGroup X) ≃ₐ[k]
        GradedCompletion (FreeAlgebra.gradedPart k X),
      (∀ x, φ (of k _ (MonoidAlgebra.single (.of x) 1)) = exp (FreeGroup.magnusVar k X x)) ∧
      ∃ e : malcevLie k (FreeGroup X) ≃ₗ[k] GradedCompletion.space (FreeLieAlgebra.gradedPart k X),
        IsFilteredLieIso (fun m => (filtration k (FreeGroup X) m).comap
          (SMulMemClass.subtype (malcevLie k (FreeGroup X)))) (FreeLieAlgebra.gradedPart k X) e ∧
        ∀ z d, component _ d (φ z.1) = FreeLieAlgebra.toFreeAlgebra k X ((e z).1 d) :=
  exists_isFilteredLieIso_freeGroup

end FurtherTheory.FilteredLieIsoSanity

end
