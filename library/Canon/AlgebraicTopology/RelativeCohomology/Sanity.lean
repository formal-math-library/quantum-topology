/-
Tests for relative singular cohomology.
-/
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.SharedLemmasB.RelativeSingularCohomology
import Canon.Lemmas.RelativeCohomology.EuclideanFree
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for `AlgebraicTopology.relativeCohomology`

* The relative cochains of `(X, S)` are the cochains that vanish on the singular simplices with
  image in `S` (`mem_relativeCochains_iff`); they form a subcomplex
  (`singularCoboundary_mem_relativeCochains`, `relativeCoboundaries_le_relativeCocycles`), which
  shrinks when `S` grows (`relativeCochains_anti`).
* The forgetful map to the cohomology of `X` (`relativeCohomology_forget`), which is an
  isomorphism for `S` empty (`relativeCohomology_empty_equiv`): relative cohomology modulo the
  empty set is singular cohomology.
* Values: `H^n(X, X) = 0` (`subsingleton_relativeCohomology_univ`); `H^0(X, S) = 0` for a
  path-connected space `X` and a non-empty `S` (`subsingleton_relativeCohomology_zero`);
  `H^0` of a point modulo the empty set is `ℤ`
  (`nonempty_relativeCohomology_unit_empty_equiv_int`) and modulo the point is zero
  (`subsingleton_relativeCohomology_unit_univ`).
* A class that exists only relatively: for two points `a`, `b` of a discrete subset `S` that are
  joined in `X`, the coboundary of a `0`-cochain with different values at `a` and `b` is a
  relative cocycle which is not a relative coboundary (`relativeCohomology_mk_ne_zero`).  Hence
  `H^1(ℝ, {0, 1}; ℤ) ≠ 0` (`not_subsingleton_relativeCohomology_real_pair`), although
  `H^1(ℝ; ℤ) = 0` (`subsingleton_relativeCohomology_real_empty`).
* The value of that group: for a simply connected space `X` with two distinct closed points `a`,
  `b`, evaluation on a path from `a` to `b` is an isomorphism of `H^1(X, {a, b}; A)` onto `A`
  (`relativeCohomology_one_pair_equiv`); so `H^1(ℝ, {0, 1}; ℤ)` is `ℤ`
  (`relativeCohomology_real_pair_equiv_int`), the value that the exact sequence of the pair
  gives.
* The exact sequence of a pair, with the connecting homomorphism on cochains
  (`exists_exact_sequence`), homotopy (`mk_eq_mk_of_homotopy`) and excision
  (`exists_excision_equiv`).
* Values in every degree: `H^n(ℝ^n, ℝ^n ∖ 0; R)` is `R`
  (`nonempty_relativeCohomology_euclidean_equiv`).
* The identity of cochains is an isomorphism onto the relative cohomology that is defined with the
  signed coboundary, for the family with the one member `S`
  (`exists_equiv_relativeSingularCohomology`).
-/

namespace AlgebraicTopology

namespace RelativeCohomologyTest

universe u v w

open CategoryTheory Simplicial Opposite

section General

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The relative cochains of the pair `(X, S)` are the cochains of `X` that vanish on every
singular simplex of `X` with image in `S`. -/
theorem mem_relativeCochains_iff (S : Set X) (n : ℕ) (φ : singularCochain X A n) :
    φ ∈ relativeCochains R X A S n ↔
      ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
        (∀ s, SingularSimplex.toMap σ s ∈ S) → φ σ = 0 := by
  rw [relativeCochains, LinearMap.mem_ker]
  exact singularCochainMap_restrict_eq_zero_iff R

/-- Every cochain is a relative cochain modulo the empty set. -/
theorem relativeCochains_empty (n : ℕ) : relativeCochains R X A ∅ n = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  rw [relativeCochains, LinearMap.mem_ker]
  exact singularCochainMap_restrict_empty R n φ

/-- Only the zero cochain is a relative cochain modulo the whole space. -/
theorem relativeCochains_univ (n : ℕ) : relativeCochains R X A Set.univ n = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [relativeCochains, LinearMap.mem_ker,
    singularCochainMap_restrict_eq_zero_iff_of_forall_mem R Set.mem_univ] at hφ
  exact (Submodule.mem_bot R).2 hφ

/-- A larger subset has fewer relative cochains. -/
theorem relativeCochains_anti {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    relativeCochains R X A T n ≤ relativeCochains R X A S n := by
  intro φ hφ
  rw [mem_relativeCochains_iff] at hφ ⊢
  exact fun σ hσ => hφ σ fun s => h (hσ s)

/-- The coboundary of a relative cochain is a relative cochain: the relative cochains form a
subcomplex. -/
theorem singularCoboundary_mem_relativeCochains (S : Set X) (n : ℕ) {φ : singularCochain X A n}
    (hφ : φ ∈ relativeCochains R X A S n) :
    singularCoboundary R X A n φ ∈ relativeCochains R X A S (n + 1) := by
  rw [relativeCochains, LinearMap.mem_ker] at hφ ⊢
  rw [singularCochainMap_singularCoboundary, hφ, map_zero]

/-- Relative coboundaries are relative cocycles, so that the quotient defining relative
cohomology is the cohomology of the subcomplex of relative cochains. -/
theorem relativeCoboundaries_le_relativeCocycles (S : Set X) (n : ℕ) :
    relativeCoboundaries R X A S n ≤ relativeCocycles R X A S n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨singularCoboundary_mem_relativeCochains R X A S m hψ,
      mem_singularCocycles_iff.2 (singularCoboundary_sq_apply R X A m ψ)⟩

/-- Relative coboundaries are coboundaries of the whole space. -/
theorem relativeCoboundaries_le_singularCoboundaries (S : Set X) (n : ℕ) :
    relativeCoboundaries R X A S n ≤ singularCoboundariesB R X A n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨ψ, -, rfl⟩
    exact ⟨ψ, rfl⟩

/-- The forgetful map from the relative cohomology of `(X, S)` to the cohomology of `X`: the
class of a relative cocycle goes to its class as a cocycle of `X`. -/
theorem relativeCohomology_forget (S : Set X) (n : ℕ) :
    ∃ f : relativeCohomology R X A S n →ₗ[R] singularCohomologyB R X A n,
      ∀ (φ : singularCochain X A n) (h : φ ∈ relativeCocycles R X A S n)
        (h' : φ ∈ singularCocyclesB R X A n),
        f (Submodule.Quotient.mk ⟨φ, h⟩) = Submodule.Quotient.mk ⟨φ, h'⟩ := by
  have hle : relativeCocycles R X A S n ≤ singularCocyclesB R X A n := inf_le_right
  refine ⟨Submodule.mapQ _ _ (Submodule.inclusion hle) ?_, fun φ h h' => rfl⟩
  rintro ⟨φ, hφ⟩ hb
  exact relativeCoboundaries_le_singularCoboundaries R X A S n hb

/-- Relative cohomology modulo the empty set is singular cohomology: the identity of cochains
induces an isomorphism. -/
theorem relativeCohomology_empty_equiv (n : ℕ) :
    ∃ e : relativeCohomology R X A ∅ n ≃ₗ[R] singularCohomologyB R X A n,
      ∀ (φ : singularCochain X A n) (h : φ ∈ relativeCocycles R X A ∅ n)
        (h' : φ ∈ singularCocyclesB R X A n),
        e (Submodule.Quotient.mk ⟨φ, h⟩) = Submodule.Quotient.mk ⟨φ, h'⟩ := by
  have hc : relativeCocycles R X A ∅ n = singularCocyclesB R X A n := by
    rw [relativeCocycles, relativeCochains_empty, top_inf_eq]
  have hb : relativeCoboundaries R X A ∅ n = singularCoboundariesB R X A n := by
    cases n with
    | zero => rfl
    | succ m =>
      change (relativeCochains R X A ∅ m).map (singularCoboundary R X A m) =
        LinearMap.range (singularCoboundary R X A m)
      rw [relativeCochains_empty, Submodule.map_top]
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hc) ?_, fun φ h h' => rfl⟩
  ext ⟨φ, hφ⟩
  constructor
  · rintro ⟨⟨ψ, hψ⟩, hψb, hψφ⟩
    have h1 : ψ = φ := congrArg Subtype.val hψφ
    subst h1
    change ψ ∈ singularCoboundariesB R X A n
    rw [← hb]
    exact hψb
  · intro hφb
    refine ⟨⟨φ, hc ▸ hφ⟩, ?_, rfl⟩
    change φ ∈ relativeCoboundaries R X A ∅ n
    rw [hb]
    exact hφb

/-- The relative cohomology of a space modulo itself vanishes. -/
theorem subsingleton_relativeCohomology_univ (n : ℕ) :
    Subsingleton (relativeCohomology R X A Set.univ n) := by
  have h : Subsingleton (relativeCocycles R X A Set.univ n) := by
    rw [relativeCocycles, relativeCochains_univ, bot_inf_eq]
    infer_instance
  exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)

/-- The relative cohomology in degree `0` of a path-connected space modulo a non-empty subset
vanishes: a relative `0`-cocycle is a constant function that is zero at a point. -/
theorem subsingleton_relativeCohomology_zero [PathConnectedSpace X] {S : Set X}
    (hS : S.Nonempty) : Subsingleton (relativeCohomology R X A S 0) := by
  obtain ⟨x₀, hx₀⟩ := hS
  have h : Subsingleton (relativeCocycles R X A S 0) := by
    refine ⟨fun φ ψ => ?_⟩
    have key : ∀ χ : singularCochain X A 0, χ ∈ relativeCocycles R X A S 0 → χ = 0 := by
      rintro χ ⟨hχ, hχc⟩
      have hχ' : singularCochainMap R A 0 ((ContinuousMap.id X).restrict S) χ = 0 := hχ
      rw [singularCochainMap_restrict_zero_eq_zero_iff] at hχ'
      funext σ
      obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
      rw [(mem_singularCocycles_zero_iff (R := R)).1 hχc a x₀ (PathConnectedSpace.joined a x₀)]
      exact hχ' x₀ hx₀
    exact Subtype.ext ((key φ φ.2).trans (key ψ ψ.2).symm)
  exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)

/-- A class that exists only relatively.  Let `S` be a subset in which points joined by a path
are equal, and let `a`, `b` be points of `S` that are joined by a path in `X`.  If the
`0`-cochain `ψ` has different values at `a` and `b`, then its coboundary is a relative cocycle
of `(X, S)` whose class in `H^1(X, S)` is not zero. -/
theorem relativeCohomology_mk_ne_zero {S : Set X} (hS : ∀ x y : S, Joined x y → x = y) {a b : X}
    (ha : a ∈ S) (hb : b ∈ S) (hab : Joined a b) (ψ : singularCochain X A 0)
    (hψ : ψ (SingularSimplex.vertexAt a) ≠ ψ (SingularSimplex.vertexAt b)) :
    ∃ h : singularCoboundary R X A 0 ψ ∈ relativeCocycles R X A S 1,
      (Submodule.Quotient.mk ⟨singularCoboundary R X A 0 ψ, h⟩ : relativeCohomology R X A S 1) ≠
        0 := by
  have h : singularCoboundary R X A 0 ψ ∈ relativeCocycles R X A S 1 :=
    ⟨LinearMap.mem_ker.2 (singularCochainMap_restrict_singularCoboundary_zero R hS ψ),
      mem_singularCocycles_iff.2 (singularCoboundary_sq_apply R X A 0 ψ)⟩
  refine ⟨h, fun h0 => ?_⟩
  rw [Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨χ, hχ, hδ⟩ : singularCoboundary R X A 0 ψ ∈ relativeCoboundaries R X A S 1 := h0
  exact not_exists_restrict_eq_zero_and_singularCoboundary_eq R ha hb hab ψ hψ
    ⟨χ, LinearMap.mem_ker.1 hχ, hδ⟩

/-- The first relative cohomology of a simply connected space modulo two distinct closed points
`a`, `b` is the module of coefficients: the class of a relative cocycle goes to its value on the
singular simplex of a path from `a` to `b`, whichever the path. -/
theorem relativeCohomology_one_pair_equiv [SimplyConnectedSpace X] [T1Space X] {a b : X}
    (hab : a ≠ b) :
    ∃ e : relativeCohomology R X A {a, b} 1 ≃ₗ[R] A,
      ∀ (φ : singularCochain X A 1) (h : φ ∈ relativeCocycles R X A {a, b} 1) (γ : Path a b),
        e (Submodule.Quotient.mk ⟨φ, h⟩) = φ (SingularSimplex.ofPath γ) := by
  classical
  obtain ⟨γ₀⟩ : Joined a b := PathConnectedSpace.joined a b
  have hS : ∀ x y : ({a, b} : Set X), Joined x y → x = y := by
    have : Finite ({a, b} : Set X) := Set.finite_coe_iff.2 (Set.toFinite _)
    exact fun x y h => eq_of_joined_of_totallyDisconnectedSpace x y h
  -- every cocycle of `X` in degree one is a coboundary
  have hprim : ∀ φ : singularCochain X A 1, φ ∈ singularCocyclesB R X A 1 →
      ∃ ψ : singularCochain X A 0, singularCoboundary R X A 0 ψ = φ := by
    intro φ hφ
    have hsub := subsingleton_singularCohomology_one R X A
    have h0 : @Eq (singularCohomologyB R X A 1) (Submodule.Quotient.mk ⟨φ, hφ⟩) 0 :=
      hsub.elim _ _
    rw [singularCohomologyB.mk_eq_zero_iff] at h0
    exact mem_singularCoboundaries_succ_iff.1 h0
  -- the value of a cocycle on a path from `a` to `b` does not depend on the path
  have hindep : ∀ φ : singularCochain X A 1, φ ∈ singularCocyclesB R X A 1 →
      ∀ γ : Path a b, φ (SingularSimplex.ofPath γ) = φ (SingularSimplex.ofPath γ₀) := by
    intro φ hφ γ
    obtain ⟨ψ, rfl⟩ := hprim φ hφ
    rw [singularCoboundary_zero_ofPath, singularCoboundary_zero_ofPath]
  let ev : relativeCocycles R X A {a, b} 1 →ₗ[R] A :=
    (LinearMap.proj (SingularSimplex.ofPath γ₀)).comp (Submodule.subtype _)
  have hev : ∀ φ : relativeCocycles R X A {a, b} 1, ev φ = φ.1 (SingularSimplex.ofPath γ₀) :=
    fun φ => rfl
  have hker : (relativeCoboundaries R X A {a, b} 1).submoduleOf
      (relativeCocycles R X A {a, b} 1) = LinearMap.ker ev := by
    ext ⟨φ, hφ⟩
    rw [LinearMap.mem_ker, hev]
    constructor
    · rintro ⟨ψ, hψ, hδ⟩
      have hψ' := (singularCochainMap_restrict_zero_eq_zero_iff R).1 (LinearMap.mem_ker.1 hψ)
      change singularCoboundary R X A 0 ψ = φ at hδ
      subst hδ
      change singularCoboundary R X A 0 ψ (SingularSimplex.ofPath γ₀) = 0
      rw [singularCoboundary_zero_ofPath, hψ' a (by simp), hψ' b (by simp), sub_zero]
    · intro h0
      obtain ⟨ψ, rfl⟩ := hprim φ hφ.2
      change singularCoboundary R X A 0 ψ (SingularSimplex.ofPath γ₀) = 0 at h0
      rw [singularCoboundary_zero_ofPath, sub_eq_zero] at h0
      let c : singularCochain X A 0 := fun _ => ψ (SingularSimplex.vertexAt a)
      have hc : singularCoboundary R X A 0 c = 0 :=
        mem_singularCocycles_iff.1 (mem_singularCocycles_zero_iff.2 fun _ _ _ => rfl)
      refine ⟨ψ - c, LinearMap.mem_ker.2 ?_, ?_⟩
      · rw [singularCochainMap_restrict_zero_eq_zero_iff]
        intro x hx
        rcases hx with rfl | hx
        · exact sub_self _
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          change ψ _ - ψ _ = 0
          rw [h0, sub_self]
      · change singularCoboundary R X A 0 (ψ - c) = _
        rw [map_sub, hc, sub_zero]
        rfl
  have hsurj : Function.Surjective ev := by
    intro t
    let ψ : singularCochain X A 0 := fun v => if SingularSimplex.toMap v default = b then t else 0
    have hψa : ψ (SingularSimplex.vertexAt a) = 0 := by
      simp [ψ, SingularSimplex.vertexAt, hab]
    have hψb : ψ (SingularSimplex.vertexAt b) = t := by
      simp [ψ, SingularSimplex.vertexAt]
    have h : singularCoboundary R X A 0 ψ ∈ relativeCocycles R X A {a, b} 1 :=
      ⟨LinearMap.mem_ker.2 (singularCochainMap_restrict_singularCoboundary_zero R hS ψ),
        mem_singularCocycles_iff.2 (singularCoboundary_sq_apply R X A 0 ψ)⟩
    refine ⟨⟨_, h⟩, ?_⟩
    change singularCoboundary R X A 0 ψ (SingularSimplex.ofPath γ₀) = t
    rw [singularCoboundary_zero_ofPath, hψa, hψb, sub_zero]
  refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective ev hsurj),
    fun φ h γ => ?_⟩
  rw [hindep φ h.2 γ]
  rfl

end General

section Axioms

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- **The exact sequences of a pair.**  The relative cochains of `(X, S)`, the cochains of `X` and
those of `S` form a short exact sequence in every degree.  There are homomorphisms
`j : H^m(X, S) → H^m(X)`, which sends the class of a relative cocycle to its class as a cocycle
of `X`, and `δ : H^m(S) → H^(m + 1)(X, S)`, which sends the class of a cocycle of `S` that is the
restriction of a cochain `φ` of `X` to the class of the coboundary of `φ`.  With the restriction
`i^* : H^m(X) → H^m(S)` they form a long exact sequence, and `j` is injective in degree `0`. -/
theorem exists_exact_sequence (S : Set X) :
    (∀ m, Function.Exact (relativeCochains R X A S m).subtype
        (singularCochainMap R A m ((ContinuousMap.id X).restrict S)) ∧
      Function.Surjective (singularCochainMap R A m ((ContinuousMap.id X).restrict S))) ∧
    ∃ (j : ∀ m, relativeCohomology R X A S m →ₗ[R] singularCohomologyB R X A m)
      (δ : ∀ m, singularCohomologyB R S A m →ₗ[R] relativeCohomology R X A S (m + 1)),
      (∀ (m : ℕ) (φ : singularCochain X A m) (h : φ ∈ relativeCocycles R X A S m)
        (h' : φ ∈ singularCocyclesB R X A m),
        j m (Submodule.Quotient.mk ⟨φ, h⟩) = Submodule.Quotient.mk ⟨φ, h'⟩) ∧
      (∀ (m : ℕ) (φ : singularCochain X A m)
        (h : singularCochainMap R A m ((ContinuousMap.id X).restrict S) φ ∈
          singularCocyclesB R S A m)
        (h' : singularCoboundary R X A m φ ∈ relativeCocycles R X A S (m + 1)),
        δ m (Submodule.Quotient.mk ⟨_, h⟩) = Submodule.Quotient.mk ⟨_, h'⟩) ∧
      Function.Injective (j 0) ∧
      ∀ m, Function.Exact (j m) (singularCohomologyB.map R A m ((ContinuousMap.id X).restrict S)) ∧
        Function.Exact (singularCohomologyB.map R A m ((ContinuousMap.id X).restrict S)) (δ m) ∧
        Function.Exact (δ m) (j (m + 1)) := by
  set ι : C(S, X) := (ContinuousMap.id X).restrict S with hιdef
  have hι : Function.Injective ι := restrict_id_injective S
  choose j hj using fun m => relativeCohomology_forget R X A S m
  choose e he using fun m => relativeCohomology_empty_equiv R S A m
  let δ : ∀ m, singularCohomologyB R S A m →ₗ[R] relativeCohomology R X A S (m + 1) := fun m =>
    (relativeCohomology.connecting R A S ∅ m).comp (e m).symm.toLinearMap
  -- the cochains of the subspace that come from cochains of `X`
  have hδ : ∀ (m : ℕ) (φ : singularCochain X A m)
      (h : singularCochainMap R A m ι φ ∈ singularCocyclesB R S A m)
      (h' : singularCoboundary R X A m φ ∈ relativeCocycles R X A S (m + 1)),
      δ m (Submodule.Quotient.mk ⟨_, h⟩) = Submodule.Quotient.mk ⟨_, h'⟩ := by
    intro m φ h h'
    have hr : singularCochainMap R A m ι φ ∈ relativeCocycles R S A ∅ m :=
      ⟨by rw [relativeCochains_empty]; exact Submodule.mem_top, h⟩
    have h1 : (e m).symm (Submodule.Quotient.mk ⟨_, h⟩) = Submodule.Quotient.mk ⟨_, hr⟩ :=
      (LinearEquiv.symm_apply_eq _).2 (he m _ hr h).symm
    change relativeCohomology.connecting R A S ∅ m ((e m).symm (Submodule.Quotient.mk ⟨_, h⟩)) = _
    rw [h1, relativeCohomology.connecting_mk, relativeCohomology.mk_eq_mk_iff]
    refine ⟨singularCochainExtend R A m ι (singularCochainMap R A m ι φ) - φ, ?_, map_sub _ _ _⟩
    exact LinearMap.mem_ker.2
      (by rw [map_sub, singularCochainMap_singularCochainExtend m _ hι, sub_self])
  -- a cochain whose restriction is a cocycle has a relative coboundary
  have hrel : ∀ (m : ℕ) (φ : singularCochain X A m),
      singularCochainMap R A m ι φ ∈ singularCocyclesB R S A m →
        singularCoboundary R X A m φ ∈ relativeCocycles R X A S (m + 1) := fun m φ h =>
    ⟨LinearMap.mem_ker.2
      (by rw [singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 h]),
      mem_singularCocycles_iff.2 (singularCoboundary_sq_apply R X A m φ)⟩
  refine ⟨fun m => ⟨fun φ => ⟨fun h => ⟨⟨φ, LinearMap.mem_ker.2 h⟩, rfl⟩, ?_⟩,
    fun ψ => ⟨_, singularCochainMap_singularCochainExtend m ι hι ψ⟩⟩,
    j, δ, hj, hδ, ?_, fun m => ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩⟩
  · rintro ⟨χ, rfl⟩
    exact LinearMap.mem_ker.1 χ.2
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have h0 : @Eq (singularCohomologyB R X A 0) (Submodule.Quotient.mk ⟨φ, hφ.2⟩) 0 :=
      (hj 0 φ hφ hφ.2).symm.trans hc
    exact (relativeCohomology.mk_eq_zero_iff _).2 (singularCohomologyB.mk_eq_zero_iff.1 h0)
  · -- exactness at the cohomology of `X`
    constructor
    · obtain ⟨⟨ψ, hψ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c
      intro hc
      have hb : singularCochainMap R A m ι ψ ∈ singularCoboundariesB R S A m :=
        singularCohomologyB.mk_eq_zero_iff.1 hc
      obtain ⟨χ, hχ, hχψ⟩ : ∃ χ ∈ singularCoboundariesB R X A m,
          singularCochainMap R A m ι χ = singularCochainMap R A m ι ψ := by
        cases m with
        | zero => exact ⟨0, Submodule.zero_mem _, (map_zero _).trans
            (mem_singularCoboundaries_zero_iff.1 hb).symm⟩
        | succ k =>
          obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1 hb
          refine ⟨singularCoboundary R X A k (singularCochainExtend R A k ι ζ),
            mem_singularCoboundaries_succ_iff.2 ⟨_, rfl⟩, ?_⟩
          rw [singularCochainMap_singularCoboundary,
            singularCochainMap_singularCochainExtend k _ hι, hζ]
      have h : ψ - χ ∈ relativeCocycles R X A S m :=
        ⟨LinearMap.mem_ker.2 (by rw [map_sub, hχψ, sub_self]),
          Submodule.sub_mem _ hψ (mem_singularCocycles_of_mem_singularCoboundaries R X A m hχ)⟩
      refine ⟨Submodule.Quotient.mk ⟨_, h⟩, (hj m _ h h.2).trans
        (singularCohomologyB.mk_eq_mk_iff.2 ?_)⟩
      change ψ - χ - ψ ∈ singularCoboundariesB R X A m
      rw [sub_sub_cancel_left]
      exact Submodule.neg_mem _ hχ
    · rintro ⟨c', rfl⟩
      obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
      rw [hj m φ hφ hφ.2]
      refine singularCohomologyB.mk_eq_zero_iff.2 ?_
      change singularCochainMap R A m ι φ ∈ singularCoboundariesB R S A m
      rw [LinearMap.mem_ker.1 hφ.1]
      exact Submodule.zero_mem _
  · -- exactness at the cohomology of `S`
    constructor
    · obtain ⟨⟨ψ, hψ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c
      intro hc
      obtain ⟨φ, rfl⟩ : ∃ φ, singularCochainMap R A m ι φ = ψ :=
        ⟨_, singularCochainMap_singularCochainExtend m ι hι ψ⟩
      rw [hδ m φ hψ (hrel m φ hψ), relativeCohomology.mk_eq_zero_iff] at hc
      obtain ⟨η, hη, hηφ⟩ := hc
      have h : φ - η ∈ singularCocyclesB R X A m :=
        mem_singularCocycles_iff.2 (by rw [map_sub, sub_eq_zero]; exact hηφ.symm)
      refine ⟨Submodule.Quotient.mk ⟨_, h⟩, congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
      change singularCochainMap R A m ι (φ - η) = singularCochainMap R A m ι φ
      rw [map_sub, LinearMap.mem_ker.1 hη, sub_zero]
    · rintro ⟨c', rfl⟩
      obtain ⟨⟨φ, hφ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c'
      have h : singularCochainMap R A m ι φ ∈ singularCocyclesB R S A m :=
        (singularCocycleMap R A m ι ⟨φ, hφ⟩).2
      refine (hδ m φ h (hrel m φ h)).trans ((relativeCohomology.mk_eq_zero_iff _).2 ?_)
      change singularCoboundary R X A m φ ∈ relativeCoboundaries R X A S (m + 1)
      rw [mem_singularCocycles_iff.1 hφ]
      exact Submodule.zero_mem _
  · -- exactness at the relative cohomology
    constructor
    · obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      intro hc
      have hb : φ ∈ singularCoboundariesB R X A (m + 1) :=
        singularCohomologyB.mk_eq_zero_iff.1 ((hj (m + 1) φ hφ hφ.2).symm.trans hc)
      obtain ⟨η, rfl⟩ := mem_singularCoboundaries_succ_iff.1 hb
      have h : singularCochainMap R A m ι η ∈ singularCocyclesB R S A m :=
        mem_singularCocycles_iff.2
          (by rw [← singularCochainMap_singularCoboundary]; exact LinearMap.mem_ker.1 hφ.1)
      exact ⟨Submodule.Quotient.mk ⟨_, h⟩, hδ m η h hφ⟩
    · rintro ⟨c', rfl⟩
      obtain ⟨⟨ψ, hψ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c'
      obtain ⟨φ, rfl⟩ : ∃ φ, singularCochainMap R A m ι φ = ψ :=
        ⟨_, singularCochainMap_singularCochainExtend m ι hι ψ⟩
      rw [hδ m φ hψ (hrel m φ hψ), hj (m + 1) _ (hrel m φ hψ) (hrel m φ hψ).2]
      exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨φ, rfl⟩)

/-- **Homotopy.**  Two maps of pairs `f, g : (X, S) → (Y, T)` that are joined by a homotopy
through maps of pairs pull every relative cocycle of `(Y, T)` back to relative cocycles of
`(X, S)` with the same class. -/
theorem mk_eq_mk_of_homotopy {Y : Type u} [TopologicalSpace Y] {S : Set X} {T : Set Y} {n : ℕ}
    {f g : C(X, Y)} (H : C(unitInterval × X, Y)) (h0 : ∀ x, H (0, x) = f x)
    (h1 : ∀ x, H (1, x) = g x) (hH : ∀ t, ∀ x ∈ S, H (t, x) ∈ T) (φ : singularCochain Y A n)
    (hφ : φ ∈ relativeCocycles R Y A T n) :
    ∃ (hf : singularCochainMap R A n f φ ∈ relativeCocycles R X A S n)
      (hg : singularCochainMap R A n g φ ∈ relativeCocycles R X A S n),
      (Submodule.Quotient.mk ⟨_, hf⟩ : relativeCohomology R X A S n) =
        Submodule.Quotient.mk ⟨_, hg⟩ := by
  have hf : Set.MapsTo f S T := fun x hx => h0 x ▸ hH 0 x hx
  have hg : Set.MapsTo g S T := fun x hx => h1 x ▸ hH 1 x hx
  exact ⟨(relativeCocycleMap R A n f hf ⟨φ, hφ⟩).2, (relativeCocycleMap R A n g hg ⟨φ, hφ⟩).2,
    LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy R A n hf hg H h0 h1 hH)
      (Submodule.Quotient.mk ⟨φ, hφ⟩)⟩

/-- **Excision.**  If the closure of `U` lies in the interior of `S`, then the restriction of
cochains to the complement of `U` induces an isomorphism of `H^n(X, S)` onto
`H^n(X ∖ U, S ∖ U)`. -/
theorem exists_excision_equiv {S U : Set X} (hU : closure U ⊆ interior S) (n : ℕ) :
    ∃ e : relativeCohomology R X A S n ≃ₗ[R]
        relativeCohomology R ↥Uᶜ A (Subtype.val ⁻¹' S) n,
      ∀ (φ : singularCochain X A n) (h : φ ∈ relativeCocycles R X A S n)
        (h' : singularCochainMap R A n ((ContinuousMap.id X).restrict Uᶜ) φ ∈
          relativeCocycles R ↥Uᶜ A (Subtype.val ⁻¹' S) n),
        e (Submodule.Quotient.mk ⟨φ, h⟩) = Submodule.Quotient.mk ⟨_, h'⟩ := by
  have hm : Set.MapsTo ((ContinuousMap.id X).restrict Uᶜ)
      (((ContinuousMap.id X).restrict Uᶜ) ⁻¹' S) S := fun _ hx => hx
  have hr : Set.range ((ContinuousMap.id X).restrict Uᶜ) = Uᶜ := Subtype.range_coe
  refine ⟨LinearEquiv.ofBijective _ (relativeCohomology.bijective_map_excision R A
    ((ContinuousMap.id X).restrict Uᶜ) Topology.IsEmbedding.subtypeVal S ?_ n hm),
    fun φ h h' => rfl⟩
  rw [hr, interior_compl, Set.union_comm, ← Set.compl_subset_iff_union]
  exact Set.compl_subset_compl.2 hU

/-- **Values in every degree.**  `H^n(ℝ^n, ℝ^n ∖ 0; R)` is the ring `R` of coefficients. -/
theorem nonempty_relativeCohomology_euclidean_equiv (n : ℕ) :
    Nonempty (relativeCohomology R (Fin n → ℝ) R {0}ᶜ n ≃ₗ[R] R) := by
  have h := relativeCohomology.existsUnique_eq_smul_euclideanGenerator R n
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _
    (relativeCohomology.euclideanGenerator R n)) ⟨fun r s hrs => ?_, fun c => ?_⟩).symm⟩
  · exact (h _).unique rfl hrs
  · obtain ⟨r, hr, -⟩ := h c
    exact ⟨r, hr.symm⟩

end Axioms

section Comparison

variable (R : Type u) [CommRing R] (X : Type u) [TopologicalSpace X] (A : Type u) [AddCommGroup A]
  [Module R A]

/-- The relative cohomology that is defined with the signed coboundary, and with the cochains that
vanish on the simplices in the members of a family of subsets, is the same for the family `{S}`: the
class of a relative cocycle goes to the class of the same cochain. -/
theorem exists_equiv_relativeSingularCohomology (S : Set X) (n : ℕ) :
    ∃ e : relativeCohomology R X A S n ≃ₗ[R]
        relativeSingularCohomology R A (TopCat.of X) {S} n,
      ∀ (φ : singularCochain X A n) (h : φ ∈ relativeCocycles R X A S n)
        (h' : φ ∈ relativeSingularCocycles R A (TopCat.of X) {S} n),
        e (Submodule.Quotient.mk ⟨φ, h⟩) = Submodule.Quotient.mk ⟨φ, h'⟩ :=
  ⟨SharedLemmasB.relativeCohomologyEquiv R A X S n, fun _ _ _ => rfl⟩

end Comparison

section Values

/-- The integral cohomology in degree `0` of a point modulo the empty set is `ℤ`. -/
theorem nonempty_relativeCohomology_unit_empty_equiv_int :
    Nonempty (relativeCohomology ℤ Unit ℤ ∅ 0 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e, -⟩ := relativeCohomology_empty_equiv ℤ Unit ℤ 0
  exact ⟨e.trans (singularCohomologyZeroEquivOfPathConnected ℤ Unit ℤ)⟩

/-- The integral cohomology in degree `0` of a point modulo itself vanishes. -/
theorem subsingleton_relativeCohomology_unit_univ :
    Subsingleton (relativeCohomology ℤ Unit ℤ Set.univ 0) :=
  subsingleton_relativeCohomology_univ ℤ Unit ℤ 0

/-- The first integral cohomology of the real line modulo the two points `0` and `1` is not
zero. -/
theorem not_subsingleton_relativeCohomology_real_pair :
    ¬ Subsingleton (relativeCohomology ℤ ℝ ℤ {0, 1} 1) := by
  intro hsub
  have hS : ∀ x y : ({0, 1} : Set ℝ), Joined x y → x = y := by
    have : Finite ({0, 1} : Set ℝ) := Set.finite_coe_iff.2 (Set.toFinite _)
    exact fun x y h => eq_of_joined_of_totallyDisconnectedSpace x y h
  let ψ : singularCochain ℝ ℤ 0 := fun v => if SingularSimplex.toMap v default = 1 then 1 else 0
  have hψ : ψ (SingularSimplex.vertexAt (0 : ℝ)) ≠ ψ (SingularSimplex.vertexAt (1 : ℝ)) := by
    simp [ψ, SingularSimplex.vertexAt]
  obtain ⟨h, hne⟩ := relativeCohomology_mk_ne_zero ℤ ℝ ℤ hS (a := 0) (b := 1)
    (by simp) (by simp) (PathConnectedSpace.joined 0 1) ψ hψ
  exact hne (Subsingleton.elim _ _)

/-- The first integral cohomology of the real line modulo the two points `0` and `1` is `ℤ`: the
class of a relative cocycle goes to its value on the singular simplex of a path from `0` to
`1`. -/
theorem relativeCohomology_real_pair_equiv_int :
    ∃ e : relativeCohomology ℤ ℝ ℤ {0, 1} 1 ≃ₗ[ℤ] ℤ,
      ∀ (φ : singularCochain ℝ ℤ 1) (h : φ ∈ relativeCocycles ℤ ℝ ℤ {0, 1} 1)
        (γ : Path (0 : ℝ) 1), e (Submodule.Quotient.mk ⟨φ, h⟩) = φ (SingularSimplex.ofPath γ) :=
  relativeCohomology_one_pair_equiv ℤ ℝ ℤ zero_ne_one

/-- The first integral cohomology of the real line modulo the empty set vanishes, as the first
cohomology of the line does. -/
theorem subsingleton_relativeCohomology_real_empty :
    Subsingleton (relativeCohomology ℤ ℝ ℤ ∅ 1) := by
  obtain ⟨e, -⟩ := relativeCohomology_empty_equiv ℤ ℝ ℤ 1
  have : Subsingleton (singularCohomologyB ℤ ℝ ℤ 1) :=
    subsingleton_singularCohomology_of_contractibleSpace ℤ ℝ ℤ one_ne_zero
  exact e.injective.subsingleton

end Values

end RelativeCohomologyTest

end AlgebraicTopology
