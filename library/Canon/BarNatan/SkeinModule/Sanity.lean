/-
Tests for the skein module of the crossingless tangles with `k` ends.
-/
import Canon.BarNatan.SkeinModule
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Tests for the skein module of crossingless tangles

The skein module `S_k` is spanned by the classes of the smoothings.  The class of a smoothing
depends only on its arcs and on the number of its loops, and a loop is worth `q + q⁻¹`.  Sending
a smoothing with `n` loops to `(q + q⁻¹) ^ n` times the basis vector of its arcs is a linear
embedding of `S_k` into the free module on the pairings of the `k` boundary points
(`skeinEval`), so that the relations do not collapse the module: the classes of the smoothings
without loops, one for each way of joining the boundary points by arcs that do not cross, are a
basis.  The module has the universal property of the source's presentation.  For `k = 0` it is
free on the class of the empty smoothing, for `k = 4` on the two classes of the two smoothings
without loops.
-/

namespace BarNatan

namespace SkeinModuleSanity

open LaurentPolynomial

variable {k : ℕ}

/-! ### Smoothings used in the tests -/

/-- The smoothing with the arcs of `O` and `n` loops. -/
def withLoops (O : Smoothing k) (n : ℕ) : Smoothing k :=
  ⟨O.pair, O.pair_pair, O.pair_ne, O.noncrossing, Fin n⟩

/-- The smoothing without boundary points made of `n` loops. -/
def loops (n : ℕ) : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin n⟩

/-- The smoothing with four boundary points whose arcs join `0` to `1` and `2` to `3`. -/
def cupCap : Smoothing 4 :=
  ⟨![1, 0, 3, 2], by decide, by decide, by decide, Fin 0⟩

/-- The smoothing with four boundary points whose arcs join `0` to `3` and `1` to `2`. -/
def parallel : Smoothing 4 :=
  ⟨![3, 2, 1, 0], by decide, by decide, by decide, Fin 0⟩

/-! ### The quotient map -/

/-- The quotient map from the formal combinations of smoothings onto the skein module. -/
noncomputable def quot (k : ℕ) : (Smoothing k →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] SkeinModule k :=
  (skeinRelations k).mkQ

/-- The class of a multiple of a smoothing is the multiple of the class of the smoothing. -/
theorem quot_single (O : Smoothing k) (a : ℤ[T;T⁻¹]) :
    quot k (Finsupp.single O a) = a • SkeinModule.mk O := by
  have h : quot k (Finsupp.single O 1) = SkeinModule.mk O := rfl
  rw [← h, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem quot_surjective : Function.Surjective (quot k) :=
  Submodule.mkQ_surjective (skeinRelations k)

/-- A formal combination among the relations has class zero. -/
theorem quot_eq_zero_of_mem {x : Smoothing k →₀ ℤ[T;T⁻¹]} (hx : x ∈ skeinRelations k) :
    quot k x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 hx

/-- The linear map on the skein module induced by a linear map on the formal combinations of
smoothings that vanishes on the relations. -/
noncomputable def lift {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    (f : (Smoothing k →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] M) (h : skeinRelations k ≤ LinearMap.ker f) :
    SkeinModule k →ₗ[ℤ[T;T⁻¹]] M :=
  (skeinRelations k).liftQ f h

theorem lift_quot {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    (f : (Smoothing k →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] M) (h : skeinRelations k ≤ LinearMap.ker f)
    (x : Smoothing k →₀ ℤ[T;T⁻¹]) : lift f h (quot k x) = f x :=
  rfl

theorem lift_mk {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    (f : (Smoothing k →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] M) (h : skeinRelations k ≤ LinearMap.ker f)
    (O : Smoothing k) : lift f h (SkeinModule.mk O) = f (Finsupp.single O 1) :=
  rfl

/-! ### The relations -/

/-- Two smoothings with the same arcs and equally many loops have the same class. -/
theorem mk_eq_of_pair_eq {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop) :
    SkeinModule.mk O' = SkeinModule.mk O := by
  have h := quot_eq_zero_of_mem (Submodule.subset_span ⟨O, O', hp, Or.inl ⟨hc, rfl⟩⟩)
  rw [map_sub, sub_eq_zero, quot_single, quot_single, one_smul, one_smul] at h
  exact h

/-- **The loop relation.**  A smoothing with a further loop is `q + q⁻¹` times the smoothing
without it. -/
theorem mk_eq_smul_of_card_eq_succ {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop + 1) :
    SkeinModule.mk O' = (T 1 + T (-1) : ℤ[T;T⁻¹]) • SkeinModule.mk O := by
  have h := quot_eq_zero_of_mem (Submodule.subset_span ⟨O, O', hp, Or.inr ⟨hc, rfl⟩⟩)
  rw [map_sub, sub_eq_zero, quot_single, quot_single, one_smul] at h
  exact h

/-- A smoothing with `n` further loops is `(q + q⁻¹) ^ n` times the smoothing without them. -/
theorem mk_eq_pow_smul {O O' : Smoothing k} (hp : O'.pair = O.pair) (n : ℕ)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop + n) :
    SkeinModule.mk O' = ((T 1 + T (-1) : ℤ[T;T⁻¹]) ^ n) • SkeinModule.mk O := by
  induction n generalizing O' with
  | zero => rw [pow_zero, one_smul]; exact mk_eq_of_pair_eq hp hc
  | succ n ih =>
    have h1 : SkeinModule.mk O' = (T 1 + T (-1) : ℤ[T;T⁻¹]) •
        SkeinModule.mk (withLoops O (Fintype.card O.Loop + n)) :=
      mk_eq_smul_of_card_eq_succ hp (by
        rw [hc]
        change _ = Fintype.card (Fin (Fintype.card O.Loop + n)) + 1
        rw [Fintype.card_fin, add_assoc])
    rw [h1, ih (O' := withLoops O (Fintype.card O.Loop + n)) rfl (Fintype.card_fin _), smul_smul,
      ← pow_succ']

/-- The class of a smoothing is `(q + q⁻¹)` to the number of its loops times the class of the
smoothing with the same arcs and no loop. -/
theorem mk_eq_pow_smul_withLoops (O : Smoothing k) :
    SkeinModule.mk O = ((T 1 + T (-1) : ℤ[T;T⁻¹]) ^ Fintype.card O.Loop) •
      SkeinModule.mk (withLoops O 0) :=
  mk_eq_pow_smul (O := withLoops O 0) (O' := O) rfl (Fintype.card O.Loop) (by
    change _ = Fintype.card (Fin 0) + _
    rw [Fintype.card_fin, zero_add])

/-- `n` loops without boundary points are worth `(q + q⁻¹) ^ n` times the empty smoothing. -/
theorem mk_loops (n : ℕ) :
    SkeinModule.mk (loops n) = ((T 1 + T (-1) : ℤ[T;T⁻¹]) ^ n) • SkeinModule.mk (loops 0) :=
  mk_eq_pow_smul (O := loops 0) (O' := loops n) rfl n (by
    change Fintype.card (Fin n) = Fintype.card (Fin 0) + n
    rw [Fintype.card_fin, Fintype.card_fin, zero_add])

/-- The classes of the smoothings span the skein module. -/
theorem span_range_mk :
    Submodule.span ℤ[T;T⁻¹] (Set.range (SkeinModule.mk (k := k))) = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨y, rfl⟩ := quot_surjective x
  clear * -
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single O a =>
    rw [quot_single]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨O, rfl⟩)

/-- The classes of the smoothings without loops span the skein module. -/
theorem span_mk_isEmpty_loop :
    Submodule.span ℤ[T;T⁻¹] {x : SkeinModule k | ∃ O : Smoothing k, IsEmpty O.Loop ∧
      x = SkeinModule.mk O} = ⊤ := by
  rw [eq_top_iff, ← span_range_mk, Submodule.span_le]
  rintro _ ⟨O, rfl⟩
  rw [mk_eq_pow_smul_withLoops O]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨withLoops O 0, Fin.isEmpty', rfl⟩)

/-! ### The relations do not collapse the module -/

/-- The linear map on formal combinations of smoothings that sends a smoothing with `n` loops to
`(q + q⁻¹) ^ n` times the basis vector of its arcs. -/
noncomputable def evalSmoothing (k : ℕ) :
    (Smoothing k →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ((Fin k → Fin k) →₀ ℤ[T;T⁻¹]) :=
  Finsupp.lsum ℤ[T;T⁻¹] fun O : Smoothing k =>
    LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Finsupp.single O.pair ((T 1 + T (-1)) ^ Fintype.card O.Loop))

theorem evalSmoothing_single (O : Smoothing k) (a : ℤ[T;T⁻¹]) :
    evalSmoothing k (Finsupp.single O a) =
      Finsupp.single O.pair (a * (T 1 + T (-1)) ^ Fintype.card O.Loop) := by
  rw [evalSmoothing, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Finsupp.smul_single,
    smul_eq_mul]

theorem skeinRelations_le_ker : skeinRelations k ≤ LinearMap.ker (evalSmoothing k) := by
  rw [skeinRelations, Submodule.span_le]
  rintro _ ⟨O, O', hp, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, evalSmoothing_single, evalSmoothing_single,
      hp, hc, sub_self]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, evalSmoothing_single, evalSmoothing_single,
      hp, hc, pow_succ', one_mul, sub_self]

/-- The evaluation of the skein module in the free module on the pairings of the boundary
points: the class of a smoothing with `n` loops goes to `(q + q⁻¹) ^ n` times the basis vector
of its arcs. -/
noncomputable def skeinEval (k : ℕ) :
    SkeinModule k →ₗ[ℤ[T;T⁻¹]] ((Fin k → Fin k) →₀ ℤ[T;T⁻¹]) :=
  lift (evalSmoothing k) skeinRelations_le_ker

theorem skeinEval_mk (O : Smoothing k) :
    skeinEval k (SkeinModule.mk O) =
      Finsupp.single O.pair ((T 1 + T (-1)) ^ Fintype.card O.Loop) := by
  rw [skeinEval, lift_mk, evalSmoothing_single, one_mul]

/-- The arcs `p` join the boundary points in pairs and do not cross. -/
def IsMatching (p : Fin k → Fin k) : Prop :=
  (∀ i, p (p i) = i) ∧ (∀ i, p i ≠ i) ∧ IsCrossingless p

instance instDecidableIsMatching (p : Fin k → Fin k) : Decidable (IsMatching p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The smoothing without loops with the arcs `p`. -/
def ofMatching (p : Fin k → Fin k) (h : IsMatching p) : Smoothing k :=
  ⟨p, h.1, h.2.1, h.2.2, Fin 0⟩

theorem isMatching_pair (O : Smoothing k) : IsMatching O.pair :=
  ⟨O.pair_pair, O.pair_ne, O.noncrossing⟩

/-- The linear map from the free module on the pairings of the boundary points to the skein
module that sends the basis vector of arcs that do not cross to the class of the smoothing
without loops with these arcs, and the other basis vectors to zero. -/
noncomputable def skeinBack (k : ℕ) :
    ((Fin k → Fin k) →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] SkeinModule k :=
  Finsupp.lsum ℤ[T;T⁻¹] fun p : Fin k → Fin k =>
    LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (if h : IsMatching p then SkeinModule.mk (ofMatching p h) else 0)

theorem skeinBack_single (p : Fin k → Fin k) (h : IsMatching p) (a : ℤ[T;T⁻¹]) :
    skeinBack k (Finsupp.single p a) = a • SkeinModule.mk (ofMatching p h) := by
  rw [skeinBack, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, dif_pos h]

/-- The evaluation has a left inverse. -/
theorem skeinBack_skeinEval (x : SkeinModule k) : skeinBack k (skeinEval k x) = x := by
  have h : (skeinBack k).comp (skeinEval k) = LinearMap.id := by
    refine LinearMap.ext_on span_range_mk ?_
    rintro _ ⟨O, rfl⟩
    rw [LinearMap.comp_apply, skeinEval_mk, skeinBack_single _ (isMatching_pair O),
      LinearMap.id_apply]
    exact (mk_eq_pow_smul_withLoops O).symm
  exact LinearMap.congr_fun h x

/-- There is a linear map from the skein module to the free module on the pairings of the
boundary points that sends the class of a smoothing with `n` loops to `(q + q⁻¹) ^ n` times the
basis vector of its arcs. -/
theorem exists_eval (k : ℕ) :
    ∃ L : SkeinModule k →ₗ[ℤ[T;T⁻¹]] ((Fin k → Fin k) →₀ ℤ[T;T⁻¹]),
      ∀ O : Smoothing k, L (SkeinModule.mk O) =
        Finsupp.single O.pair ((T 1 + T (-1)) ^ Fintype.card O.Loop) :=
  ⟨skeinEval k, skeinEval_mk⟩

/-- **The relations do not collapse the skein module**: the evaluation in the free module on
the pairings of the boundary points is injective. -/
theorem skeinEval_injective : Function.Injective (skeinEval k) :=
  Function.LeftInverse.injective skeinBack_skeinEval

/-- The ring homomorphism that sets `q = 1`. -/
noncomputable def evalOne : ℤ[T;T⁻¹] →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

theorem evalOne_T (n : ℤ) : evalOne (T n) = 1 := by
  rw [evalOne, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]

theorem evalOne_loop_pow (n : ℕ) : evalOne ((T 1 + T (-1)) ^ n) = 2 ^ n := by
  rw [map_pow, map_add, evalOne_T, evalOne_T, one_add_one_eq_two]

theorem loop_pow_ne_zero (n : ℕ) : ((T 1 + T (-1) : ℤ[T;T⁻¹]) ^ n) ≠ 0 := by
  intro h
  have h2 := evalOne_loop_pow n
  rw [h, map_zero] at h2
  exact absurd h2.symm (pow_ne_zero n two_ne_zero)

theorem loop_pow_injective {n m : ℕ}
    (h : ((T 1 + T (-1) : ℤ[T;T⁻¹]) ^ n) = (T 1 + T (-1)) ^ m) : n = m := by
  have h2 := congrArg evalOne h
  rw [evalOne_loop_pow, evalOne_loop_pow] at h2
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h2)

/-- Two smoothings have the same class exactly when they have the same arcs and equally many
loops. -/
theorem mk_eq_mk_iff (O O' : Smoothing k) :
    SkeinModule.mk O = SkeinModule.mk O' ↔
      O.pair = O'.pair ∧ Fintype.card O.Loop = Fintype.card O'.Loop := by
  refine ⟨fun h => ?_, fun h => mk_eq_of_pair_eq h.1 h.2⟩
  have h2 := congrArg (skeinEval k) h
  rw [skeinEval_mk, skeinEval_mk, Finsupp.single_eq_single_iff] at h2
  rcases h2 with ⟨hp, hc⟩ | ⟨h0, _⟩
  · exact ⟨hp, loop_pow_injective hc⟩
  · exact absurd h0 (loop_pow_ne_zero _)

/-- Smoothings with different arcs have different classes. -/
theorem mk_ne_of_pair_ne {O O' : Smoothing k} (h : O.pair ≠ O'.pair) :
    SkeinModule.mk O ≠ SkeinModule.mk O' :=
  fun h2 => h ((mk_eq_mk_iff O O').1 h2).1

/-- The two smoothings without loops with four boundary points have different classes. -/
theorem mk_cupCap_ne_mk_parallel : SkeinModule.mk cupCap ≠ SkeinModule.mk parallel :=
  mk_ne_of_pair_ne (by decide)

/-- A loop is not worth `1`: the class of a loop is not the class of the empty smoothing. -/
theorem mk_loops_one_ne : SkeinModule.mk (loops 1) ≠ SkeinModule.mk (loops 0) :=
  fun h => absurd ((mk_eq_mk_iff _ _).1 h).2 (by decide)

/-- The skein module has no torsion on the classes of the smoothings: a multiple of the class of
a smoothing vanishes only if the coefficient does. -/
theorem smul_mk_eq_zero_iff (a : ℤ[T;T⁻¹]) (O : Smoothing k) :
    a • SkeinModule.mk O = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h2 := congrArg (skeinEval k) h
  rw [map_smul, skeinEval_mk, map_zero, Finsupp.smul_single, smul_eq_mul,
    Finsupp.single_eq_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_right (loop_pow_ne_zero _)

/-- The variable `q` does not act as the identity: `q` times the class of a smoothing is not
that class. -/
theorem T_smul_mk_ne (O : Smoothing k) :
    (T 1 : ℤ[T;T⁻¹]) • SkeinModule.mk O ≠ SkeinModule.mk O := by
  intro h
  have h2 : (T 1 - 1 : ℤ[T;T⁻¹]) • SkeinModule.mk O = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  have h3 : (T 1 : ℤ[T;T⁻¹]) = T 0 := by
    rw [T_zero]
    exact sub_eq_zero.1 ((smul_mk_eq_zero_iff _ O).1 h2)
  have h4 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 0) h3
  simp only [T_apply] at h4
  norm_num at h4

/-! ### The universal property -/

/-- **The universal property of the skein module.**  A map from the smoothings to a module over
the Laurent polynomials that takes the same value on smoothings with the same arcs and equally
many loops, and for which a further loop is worth `q + q⁻¹`, extends to the skein module by a
unique linear map. -/
theorem existsUnique_lift {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    (f : Smoothing k → M)
    (h₁ : ∀ O O' : Smoothing k, O'.pair = O.pair →
      Fintype.card O'.Loop = Fintype.card O.Loop → f O' = f O)
    (h₂ : ∀ O O' : Smoothing k, O'.pair = O.pair →
      Fintype.card O'.Loop = Fintype.card O.Loop + 1 → f O' = (T 1 + T (-1) : ℤ[T;T⁻¹]) • f O) :
    ∃! L : SkeinModule k →ₗ[ℤ[T;T⁻¹]] M, ∀ O, L (SkeinModule.mk O) = f O := by
  have hker : skeinRelations k ≤ LinearMap.ker
      (Finsupp.lsum ℤ[T;T⁻¹] fun O : Smoothing k => LinearMap.toSpanSingleton ℤ[T;T⁻¹] M (f O)) := by
    rw [skeinRelations, Submodule.span_le]
    rintro _ ⟨O, O', hp, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lsum_single, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, one_smul, one_smul,
        h₁ O O' hp hc, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lsum_single, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, one_smul,
        h₂ O O' hp hc, sub_self]
  refine ⟨lift _ hker, fun O => ?_, fun L hL => ?_⟩
  · rw [lift_mk, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
  · refine LinearMap.ext_on span_range_mk ?_
    rintro _ ⟨O, rfl⟩
    rw [hL O, lift_mk, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]

/-! ### Small cases -/

/-- Without boundary points the skein module is free on the class of the empty smoothing: every
element is a unique multiple of it, so that `S_0` is the ring of Laurent polynomials. -/
theorem existsUnique_smul_mk_loops (x : SkeinModule 0) :
    ∃! a : ℤ[T;T⁻¹], x = a • SkeinModule.mk (loops 0) := by
  have hx : x ∈ Submodule.span ℤ[T;T⁻¹] {SkeinModule.mk (loops 0)} := by
    have h := span_mk_isEmpty_loop (k := 0)
    have h2 : {y : SkeinModule 0 | ∃ O : Smoothing 0, IsEmpty O.Loop ∧ y = SkeinModule.mk O} ⊆
        {SkeinModule.mk (loops 0)} := by
      rintro _ ⟨O, hO, rfl⟩
      exact mk_eq_of_pair_eq (funext fun i => i.elim0)
        (by rw [Fintype.card_eq_zero]; exact Fintype.card_fin 0)
    exact Submodule.span_mono h2 (h ▸ Submodule.mem_top)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨a, rfl, fun b hb => ?_⟩
  have h3 : (b - a) • SkeinModule.mk (loops 0) = 0 := by rw [sub_smul, ← hb, sub_self]
  exact sub_eq_zero.1 ((smul_mk_eq_zero_iff _ _).1 h3)

/-- The arcs of a smoothing with four boundary points are those of `cupCap` or those of
`parallel`. -/
theorem pair_eq_of_four : ∀ p : Fin 4 → Fin 4, IsMatching p →
    p = cupCap.pair ∨ p = parallel.pair := by
  decide +kernel

/-- With four boundary points the skein module is free on the classes of the two smoothings
without loops: every element is a unique combination of them. -/
theorem existsUnique_smul_add_smul (x : SkeinModule 4) :
    ∃! a : ℤ[T;T⁻¹] × ℤ[T;T⁻¹],
      x = a.1 • SkeinModule.mk cupCap + a.2 • SkeinModule.mk parallel := by
  have hx : x ∈ Submodule.span ℤ[T;T⁻¹] {SkeinModule.mk cupCap, SkeinModule.mk parallel} := by
    have h := span_mk_isEmpty_loop (k := 4)
    have h2 : {y : SkeinModule 4 | ∃ O : Smoothing 4, IsEmpty O.Loop ∧ y = SkeinModule.mk O} ⊆
        {SkeinModule.mk cupCap, SkeinModule.mk parallel} := by
      rintro _ ⟨O, hO, rfl⟩
      rcases pair_eq_of_four O.pair (isMatching_pair O) with hp | hp
      · exact Or.inl (mk_eq_of_pair_eq hp
          (by rw [Fintype.card_eq_zero]; exact Fintype.card_fin 0))
      · exact Or.inr (mk_eq_of_pair_eq hp
          (by rw [Fintype.card_eq_zero]; exact Fintype.card_fin 0))
    exact Submodule.span_mono h2 (h ▸ Submodule.mem_top)
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
  refine ⟨(a, b), rfl, fun c hc => ?_⟩
  have h3 := congrArg (skeinEval 4) hc
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, skeinEval_mk, skeinEval_mk] at h3
  have h4 := congrArg (fun f => f cupCap.pair) h3
  have h5 := congrArg (fun f => f parallel.pair) h3
  have hne : cupCap.pair ≠ parallel.pair := by decide
  have hc0 : Fintype.card cupCap.Loop = 0 := Fintype.card_fin 0
  have hp0 : Fintype.card parallel.Loop = 0 := Fintype.card_fin 0
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero,
    add_zero, zero_add, hc0, hp0, pow_zero, mul_one] at h4 h5
  exact Prod.ext h4.symm h5.symm

end SkeinModuleSanity

end BarNatan
