/-
Specialisation of twisted cohomology at a nonzero complex number.
-/
import Canon.Lemmas.CassonGordon.Twisted.Cohomology
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Specialisation of twisted cohomology

Evaluation at a nonzero complex number `ζ` carries twisted cochains to complex cochains twisted by
the values of the multipliers.  As the twisted relative cohomology in degrees two and three is
finitely generated, for all but finitely many `ζ` the values of a family of cocycles that is a
basis over the rational functions are a basis of the relative cohomology twisted at `ζ`.

## Main definitions

* `Knot.CassonGordon.evalUnit ζ`, `Knot.CassonGordon.evalMultiplier a ζ`.

## Main results

* `Knot.CassonGordon.finite_setOf_evalUnit_eq_zero`: a nonzero Laurent polynomial has finitely
  many roots.
* `Knot.CassonGordon.exists_specialisation`: generic specialisation of a basis.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix (twistedCocycles twistedCoboundaries)

/-- Evaluation of a Laurent polynomial at a nonzero complex number. -/
abbrev evalUnit (ζ : ℂˣ) : ℂ[T;T⁻¹] →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) ζ

/-- Evaluation fixes constants. -/
theorem evalUnit_C (ζ : ℂˣ) (c : ℂ) : evalUnit ζ (LaurentPolynomial.C c) = c :=
  LaurentPolynomial.eval₂_C _ _ _

/-- The evaluation of the polynomial attached to a Laurent polynomial. -/
theorem eval_of_toLaurent_eq {f : ℂ[T;T⁻¹]} {p : Polynomial ℂ} {n : ℕ}
    (hp : p.toLaurent = f * LaurentPolynomial.T n) (ζ : ℂˣ) :
    p.eval (ζ : ℂ) = evalUnit ζ f * (ζ : ℂ) ^ n := by
  have h := congrArg (evalUnit ζ) hp
  rw [map_mul, evalUnit, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T_n] at h
  exact h

/-- A nonzero Laurent polynomial has finitely many nonzero roots. -/
theorem finite_setOf_evalUnit_eq_zero {s : ℂ[T;T⁻¹]} (hs : s ≠ 0) :
    (Set.ofPred fun ζ : ℂˣ => evalUnit ζ s = 0).Finite := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow s
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, (LaurentPolynomial.isUnit_T _).mul_left_eq_zero] at hp
    exact hs hp
  refine ((Polynomial.finite_setOfPred_isRoot hp0).preimage
    (f := fun ζ : ℂˣ => (ζ : ℂ)) Units.val_injective.injOn).subset fun ζ hζ => ?_
  change p.eval (ζ : ℂ) = 0
  rw [eval_of_toLaurent_eq hp, show evalUnit ζ s = 0 from hζ, zero_mul]

/-- A Laurent polynomial that vanishes at `ζ` is a multiple of `t - ζ`. -/
theorem exists_eq_mul_of_evalUnit_eq_zero {ζ : ℂˣ} {f : ℂ[T;T⁻¹]} (hf : evalUnit ζ f = 0) :
    ∃ g, f = (LaurentPolynomial.T 1 - LaurentPolynomial.C (ζ : ℂ)) * g := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  obtain ⟨q, rfl⟩ : Polynomial.X - Polynomial.C (ζ : ℂ) ∣ p :=
    Polynomial.dvd_iff_isRoot.2 (by
      rw [Polynomial.IsRoot, eval_of_toLaurent_eq hp, hf, zero_mul])
  refine ⟨q.toLaurent * LaurentPolynomial.T (-n), ?_⟩
  rw [map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C] at hp
  rw [← mul_assoc, hp, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, mul_one]

/-- A finitely generated submodule whose elements have nonzero multiples in `N` has a nonzero
common multiplier into `N`. -/
theorem exists_ne_zero_smul_mem {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] {G N : Submodule R M} (hG : G.FG)
    (h : ∀ g ∈ G, ∃ c : R, c ≠ 0 ∧ c • g ∈ N) : ∃ s : R, s ≠ 0 ∧ ∀ g ∈ G, s • g ∈ N := by
  obtain ⟨t, rfl⟩ := hG
  choose! c hc hcN using h
  refine ⟨∏ g ∈ t, c g, Finset.prod_ne_zero_iff.2 fun g hg => hc g (Submodule.subset_span hg),
    fun g hg => ?_⟩
  refine (Submodule.span_le (p := N.comap (LinearMap.lsmul R M (∏ g ∈ t, c g)))).2
    (fun x hx => ?_) hg
  change (∏ g ∈ t, c g) • x ∈ N
  classical
  rw [← Finset.prod_erase_mul t c hx, mul_smul]
  exact N.smul_mem _ (hcN x (Submodule.subset_span hx))

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- The multipliers of `a` evaluated at `ζ`. -/
abbrev evalMultiplier (a : singularCochain X (ZMod m × ℤ) 1) (ζ : ℂˣ) : singularCochain X ℂ 1 :=
  fun e => evalUnit ζ (multiplier a e)

/-- The value at `ζ` of a twisted cochain. -/
abbrev evalCochain (ζ : ℂˣ) {n : ℕ} (φ : singularCochain X ℂ[T;T⁻¹] n) : singularCochain X ℂ n :=
  fun σ => evalUnit ζ (φ σ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space X] [CompactSpace X]
  [NeZero m] {a : singularCochain X (ZMod m × ℤ) 1}
  (hX : ∀ x : X, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
  (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
  {S : Set X} [CompactSpace S]
  (hS : ∀ x : S, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph S C, x ∈ Φ.source)
include hX ha hS

/-- **Generic specialisation.**  Let the classes of `φ` be a basis of the twisted relative
cohomology of degree two over the rational functions.  Then there is a nonzero Laurent polynomial
`s` such that at every `ζ` that is not a root of `s` the values of `φ` are independent and span
the cohomology twisted at `ζ`. -/
theorem exists_specialisation {k : ℕ} {φ : Fin k → singularCochain X ℂ[T;T⁻¹] 2}
    (hφ : ∀ i, φ i ∈ twistedCocycles S a)
    (hspan : ∀ ψ ∈ twistedCocycles S a, ∃ (c : ℂ[T;T⁻¹]) (b : Fin k → ℂ[T;T⁻¹]), c ≠ 0 ∧
      (fun σ => c * ψ σ - ∑ i, b i * φ i σ) ∈ twistedCoboundaries S a)
    (hind : ∀ b : Fin k → ℂ[T;T⁻¹],
      (fun σ => ∑ i, b i * φ i σ) ∈ twistedCoboundaries S a → b = 0) :
    ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ ∀ ζ : ℂˣ, evalUnit ζ s ≠ 0 →
      (∀ c : Fin k → ℂ, (∑ i, c i • evalCochain ζ (φ i)) ∈
          relativeTwistedCoboundaries (evalMultiplier a ζ) S 1 → c = 0) ∧
      ∀ ψ ∈ relativeTwistedCocycles (evalMultiplier a ζ) S 2, ∃ c : Fin k → ℂ,
        ψ - ∑ i, c i • evalCochain ζ (φ i) ∈
          relativeTwistedCoboundaries (evalMultiplier a ζ) S 1 := by
  classical
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  set B₂ := relativeTwistedCoboundaries (multiplier a) S 1
  set B₃ := relativeTwistedCoboundaries (multiplier a) S 2
  have hB₂ : ∀ {η : singularCochain X ℂ[T;T⁻¹] 2}, η ∈ twistedCoboundaries S a ↔ η ∈ B₂ :=
    fun {η} => ⟨fun ⟨κ, hκ, he⟩ => ⟨κ, restrictCochain_eq_zero_iff.2 hκ,
      (twistedDifferential_monomial a κ).trans he⟩, fun ⟨κ, hκ, he⟩ =>
        ⟨κ, restrictCochain_eq_zero_iff.1 hκ, (twistedDifferential_monomial a κ).symm.trans he⟩⟩
  have hP₂ : ∀ {η}, η ∈ twistedCocycles S a ↔
      η ∈ relativeTwistedCocycles (multiplier a) S 2 := fun {η} =>
    ⟨fun h => ⟨restrictCochain_eq_zero_iff.2 h.1, (twistedDifferential_monomial a η).trans h.2⟩,
      fun h => ⟨restrictCochain_eq_zero_iff.1 h.1,
        (twistedDifferential_monomial a η).symm.trans h.2⟩⟩
  obtain ⟨G₂, hG₂, hG₂P, h₂⟩ := exists_fg_relativeTwistedCocycles hX ha hS 0
  obtain ⟨s₂, hs₂, hs₂G⟩ := exists_ne_zero_smul_mem
    (N := Submodule.span ℂ[T;T⁻¹] (Set.range φ) ⊔ B₂) hG₂ fun g hg => by
      obtain ⟨c, b, hc, hcb⟩ := hspan g (hP₂.2 (hG₂P hg))
      refine ⟨c, hc, Submodule.mem_sup.2 ⟨∑ i, b i • φ i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), _, hB₂.1 hcb,
        funext fun σ => ?_⟩⟩
      simp [Finset.sum_apply]
  have hs₂P : ∀ x ∈ relativeTwistedCocycles (multiplier a) S 2,
      ∃ b : Fin k → ℂ[T;T⁻¹], s₂ • x - ∑ i, b i • φ i ∈ B₂ := fun x hx => by
    obtain ⟨g, hg, y, hy, rfl⟩ := Submodule.mem_sup.1 (h₂ hx)
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (hs₂G g hg)
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hp
    exact ⟨b, by
      rw [smul_add, ← hpq, add_assoc, add_sub_cancel_left]
      exact B₂.add_mem hq (B₂.smul_mem _ hy)⟩
  obtain ⟨G₃, hG₃, -, h₃⟩ := exists_fg_relativeTwistedCocycles hX ha hS 1
  let T₃ := (Submodule.torsion ℂ[T;T⁻¹] (_ ⧸ B₃)).comap B₃.mkQ
  have hT₃ : ∀ {x}, x ∈ T₃ ↔ ∃ c : ℂ[T;T⁻¹], c ≠ 0 ∧ c • x ∈ B₃ := fun {x} => by
    rw [Submodule.mem_comap, Submodule.mem_torsion_iff]
    refine ⟨fun ⟨⟨c, hc⟩, hcx⟩ => ⟨c, nonZeroDivisors.ne_zero hc,
      (Submodule.Quotient.mk_eq_zero B₃).1 hcx⟩, fun ⟨c, hc, hcx⟩ =>
        ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩, (Submodule.Quotient.mk_eq_zero B₃).2 hcx⟩⟩
  have : IsNoetherian ℂ[T;T⁻¹] G₃ := isNoetherian_of_fg_of_noetherian G₃ hG₃
  have : IsNoetherian ℂ[T;T⁻¹] ↥(G₃ ⊓ T₃) := isNoetherian_of_le inf_le_left
  obtain ⟨s₃, hs₃, hs₃G⟩ := exists_ne_zero_smul_mem (N := B₃)
    (Submodule.FG.of_finite (N := G₃ ⊓ T₃)) fun g hg => hT₃.1 hg.2
  refine ⟨s₂ * s₃, mul_ne_zero hs₂ hs₃, fun ζ hζ => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hζ
  set l : ℂ[T;T⁻¹] := LaurentPolynomial.T 1 - LaurentPolynomial.C (ζ : ℂ)
  have hlζ : evalUnit ζ l = 0 := by
    simp [l, evalUnit, LaurentPolynomial.eval₂_T]
  have hl : l ≠ 0 := fun h => by
    have h1 := congrArg (fun f : ℂ[T;T⁻¹] => f.coeff 1) h
    simp only [l, ← LaurentPolynomial.single_eq_C, LaurentPolynomial.T,
      AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
      Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    simp at h1
  have hdiv : ∀ {n : ℕ} {D : singularCochain X ℂ[T;T⁻¹] n}, evalCochain ζ D = 0 →
      ∃ θ, D = l • θ := fun {n D} hD => by
    choose θ hθ using fun σ => exists_eq_mul_of_evalUnit_eq_zero (congrFun hD σ)
    exact ⟨θ, funext hθ⟩
  have hev : ∀ {n : ℕ} (η : singularCochain X ℂ[T;T⁻¹] n),
      twistedDifferential (evalMultiplier a ζ) n (evalCochain ζ η) =
        evalCochain ζ (twistedDifferential (multiplier a) n η) :=
    fun η => twistedDifferential_map (evalUnit ζ) _ _ η
  have hconst : ∀ {n : ℕ} (η : singularCochain X ℂ n),
      evalCochain ζ (fun σ => LaurentPolynomial.C (η σ)) = η :=
    fun η => funext fun σ => evalUnit_C ζ _
  have hevB : ∀ {η}, η ∈ B₂ → evalCochain ζ η ∈
      relativeTwistedCoboundaries (evalMultiplier a ζ) S 1 := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact ⟨evalCochain ζ κ, funext fun τ => (congrArg (evalUnit ζ) (congrFun hκ τ)).trans
      (map_zero _), hev κ⟩
  refine ⟨fun c hc => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨η, hη, he⟩ := hc
    set η' : singularCochain X ℂ[T;T⁻¹] 1 := fun σ => LaurentPolynomial.C (η σ)
    have hη' : restrictCochain S 1 η' = 0 := funext fun τ =>
      (congrArg (⇑LaurentPolynomial.C) (congrFun hη τ)).trans (map_zero _)
    set D := ∑ i, LaurentPolynomial.C (c i) • φ i - twistedDifferential (multiplier a) 1 η'
    have hD0 : evalCochain ζ D = 0 := by
      funext σ
      have h1 := congrFun he σ
      rw [← hconst η, hev] at h1
      simp only [D, evalCochain, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        map_sub, map_sum, map_mul, evalUnit_C, Pi.zero_apply] at h1 ⊢
      rw [h1, sub_self]
    obtain ⟨θ, hθ⟩ := hdiv hD0
    have hDP : D ∈ relativeTwistedCocycles (multiplier a) S 2 := by
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (hP₂.1 (hφ i))) ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker, restrictCochain_twistedDifferential, hη', map_zero]
      · exact twistedDifferential_twistedDifferential hX ha 1 η'
    have hθP : θ ∈ relativeTwistedCocycles (multiplier a) S 2 := by
      rw [hθ] at hDP
      refine ⟨funext fun τ => (mul_eq_zero.1 (congrFun hDP.1 τ)).resolve_left hl,
        funext fun τ => ?_⟩
      have h1 := congrFun (show twistedDifferential (multiplier a) 2 (l • θ) = 0 from hDP.2) τ
      rw [map_smul] at h1
      exact (mul_eq_zero.1 h1).resolve_left hl
    obtain ⟨b, hb⟩ := hs₂P θ hθP
    have h0 : (∑ i, (s₂ * LaurentPolynomial.C (c i) - l * b i) • φ i) ∈ B₂ := by
      have heq : (∑ i, (s₂ * LaurentPolynomial.C (c i) - l * b i) • φ i) =
          l • (s₂ • θ - ∑ i, b i • φ i) + s₂ • twistedDifferential (multiplier a) 1 η' := by
        rw [smul_sub, smul_comm, ← hθ, smul_sub, Finset.smul_sum, Finset.smul_sum]
        simp only [sub_smul, mul_smul, Finset.sum_sub_distrib]
        abel
      rw [heq]
      exact B₂.add_mem (B₂.smul_mem _ hb) (B₂.smul_mem _ ⟨η', hη', rfl⟩)
    funext i
    have h1 := congrArg (evalUnit ζ)
      (congrFun (hind (fun i => s₂ * LaurentPolynomial.C (c i) - l * b i) (hB₂.2 (by
      convert h0 using 1
      funext σ
      simp [Finset.sum_apply]))) i)
    clear h0
    simp only [map_sub, map_mul, evalUnit_C, hlζ, zero_mul, sub_zero, Pi.zero_apply,
      map_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hζ.1
  · set ψ' : singularCochain X ℂ[T;T⁻¹] 2 := fun σ => LaurentPolynomial.C (ψ σ)
    have hψ' : restrictCochain S 2 ψ' = 0 := funext fun τ =>
      (congrArg (⇑LaurentPolynomial.C) (congrFun hψ.1 τ)).trans (map_zero _)
    obtain ⟨θ, hθ⟩ := hdiv (show evalCochain ζ (twistedDifferential (multiplier a) 2 ψ') = 0 by
      rw [← hev, hconst]
      exact hψ.2)
    have hθP : θ ∈ relativeTwistedCocycles (multiplier a) S 3 := by
      refine ⟨funext fun τ => ((mul_eq_zero (a := l)).1 ?_).resolve_left hl,
        funext fun τ => ((mul_eq_zero (a := l)).1 ?_).resolve_left hl⟩
      · have h := restrictCochain_twistedDifferential (multiplier a) S 2 ψ'
        rw [hψ', map_zero, hθ, map_smul] at h
        exact congrFun h τ
      · have h := twistedDifferential_twistedDifferential hX ha 2 ψ'
        rw [hθ, map_smul] at h
        exact congrFun h τ
    obtain ⟨g, hg, y, hy, hgy⟩ := Submodule.mem_sup.1 (h₃ hθP)
    have hgT : g ∈ T₃ := hT₃.2 ⟨l, hl, by
      have : l • g = twistedDifferential (multiplier a) 2 ψ' - l • y := by
        rw [hθ, ← hgy, smul_add, add_sub_cancel_right]
      rw [this]
      exact B₃.sub_mem ⟨ψ', hψ', rfl⟩ (B₃.smul_mem _ hy)⟩
    obtain ⟨κ, hκ, hκθ⟩ : s₃ • θ ∈ B₃ := by
      rw [← hgy, smul_add]
      exact B₃.add_mem (hs₃G g ⟨hg, hgT⟩) (B₃.smul_mem _ hy)
    have hP : s₃ • ψ' - l • κ ∈ relativeTwistedCocycles (multiplier a) S 2 :=
      ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_smul, hψ',
          show restrictCochain S 2 κ = 0 from hκ, smul_zero, smul_zero, sub_zero],
        by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_smul, hκθ, hθ, smul_comm,
          sub_self]⟩
    obtain ⟨b, hb⟩ := hs₂P _ hP
    refine ⟨fun i => (evalUnit ζ (s₂ * s₃))⁻¹ * evalUnit ζ (b i), ?_⟩
    have hne : evalUnit ζ (s₂ * s₃) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hζ.1 hζ.2
    convert Submodule.smul_mem _ (evalUnit ζ (s₂ * s₃))⁻¹ (hevB hb) using 1
    funext σ
    simp only [evalCochain, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub,
      map_sum, map_mul, hlζ, zero_mul, ψ', evalUnit_C, mul_sub, Finset.mul_sum] at hne ⊢
    congr 1
    · simp only [mul_zero, sub_zero]
      rw [← mul_assoc (evalUnit ζ s₂), inv_mul_cancel_left₀ hne]
    · exact Finset.sum_congr rfl fun i _ => by ring

end Knot.CassonGordon
