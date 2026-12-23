/-
Finite families of modules on which an algebra acts as a full product of endomorphism algebras.
-/
import Canon.Lemmas.Unicity.Existence
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Families of modules with a full action

Let `A` be an algebra over a field `k` and `V i` a family of `A`-modules. The action of `A` on
all of them at once is a map of algebras `SimpleFamily.action : A → ∏ i, End_k (V i)`.

## Main results

When the action map is onto:

* `SimpleFamily.isSimpleModule_of_surjective`: every non-zero `V i` is a simple module.
* `SimpleFamily.isEmpty_linearEquiv_of_surjective`: non-zero `V i`, `V j` with `i ≠ j` are not
  isomorphic.

* `SimpleFamily.exists_end_eq_smul_of_surjective`: every endomorphism of `V i` that commutes
  with `A` is a scalar.

For pairwise non-isomorphic simple modules `V i` whose endomorphisms are scalars:

* `SimpleFamily.card_filter_eq_of_linearEquiv_pi`: if two finite products of modules `V i` are
  isomorphic, each `V i` occurs the same number of times in both.

When the action map is bijective, the family is finite and the `V i` have finite dimension:

* `SimpleFamily.isSemisimpleRing_of_bijective`: `A` is a semisimple ring.
* `SimpleFamily.exists_linearEquiv_of_bijective`: every simple `A`-module is isomorphic to one
  of the `V i`.
* `SimpleFamily.exists_linearEquiv_pi_of_bijective`: every finitely generated `A`-module is
  isomorphic to a finite product of modules `V i`.

Criterion, from matrices:

-/

open Module

namespace SimpleFamily

variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]
  {ι : Type*} (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, Module A (V i)] [∀ i, IsScalarTower k A (V i)]

/-- The action of an algebra on a family of modules, as a map of algebras into the product of
the algebras of their linear endomorphisms. -/
def action : A →ₐ[k] Π i, Module.End k (V i) :=
  AlgHom.pi fun i => Algebra.lsmul k k (V i)

variable {k A V}

/-- The action map sends `a` to the family of the maps `v ↦ a • v`. -/
theorem action_apply (a : A) (i : ι) (v : V i) : action k A V a i v = a • v :=
  rfl

section Surjective

/-- If an algebra acts on a family of modules through all families of linear endomorphisms,
each non-zero module of the family is simple. -/
theorem isSimpleModule_of_surjective (h : Function.Surjective (action k A V)) (i : ι)
    [Nontrivial (V i)] : IsSimpleModule A (V i) := by
  classical
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun v hv w => ?_⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hv
  obtain ⟨a, ha⟩ := h (Pi.single i (φ.smulRight w))
  refine ⟨a, ?_⟩
  have := congrArg (fun g : Π i, Module.End k (V i) => g i v) ha
  simpa [action_apply, hφ] using this

/-- If an algebra acts on a family of modules through all families of linear endomorphisms,
two non-zero modules of the family with different indices are not isomorphic. -/
theorem isEmpty_linearEquiv_of_surjective (h : Function.Surjective (action k A V)) {i j : ι}
    (hij : i ≠ j) [Nontrivial (V i)] : IsEmpty (V i ≃ₗ[A] V j) := by
  classical
  refine ⟨fun e => ?_⟩
  obtain ⟨a, ha⟩ := h (Pi.single i 1)
  obtain ⟨v, hv⟩ := exists_ne (0 : V i)
  have h1 : a • v = v := by
    have := congrArg (fun g : Π i, Module.End k (V i) => g i v) ha
    simpa [action_apply] using this
  have h2 : a • e v = 0 := by
    have := congrArg (fun g : Π i, Module.End k (V i) => g j (e v)) ha
    simpa [action_apply, Pi.single_eq_of_ne hij.symm] using this
  rw [← map_smul, h1] at h2
  exact hv (e.map_eq_zero_iff.1 h2)

/-- If an algebra acts on a family of modules through all families of linear endomorphisms,
every endomorphism of a module of the family that commutes with the algebra is a scalar. -/
theorem exists_end_eq_smul_of_surjective (h : Function.Surjective (action k A V)) (i : ι)
    (φ : Module.End A (V i)) : ∃ c : k, ∀ v, φ v = c • v := by
  classical
  rcases subsingleton_or_nontrivial (V i) with hs | hn
  · exact ⟨0, fun v => Subsingleton.elim _ _⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V i)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hv₀
  refine ⟨ψ (φ v₀), fun x => ?_⟩
  obtain ⟨a, ha⟩ := h (Pi.single i (ψ.smulRight x))
  have hact : ∀ y : V i, a • y = ψ y • x := fun y => by
    have := congrArg (fun g : Π i, Module.End k (V i) => g i y) ha
    simpa [action_apply] using this
  calc φ x = φ (a • v₀) := by rw [hact, hψ, one_smul]
    _ = a • φ v₀ := map_smul φ a v₀
    _ = ψ (φ v₀) • x := hact _

end Surjective

section Multiplicity

variable [∀ i, IsSimpleModule A (V i)]

/-- There is no non-zero module map between two non-isomorphic simple modules. -/
theorem subsingleton_linearMap (hV : ∀ i j, i ≠ j → IsEmpty (V i ≃ₗ[A] V j)) {i j : ι}
    (hij : i ≠ j) : Subsingleton (V i →ₗ[A] V j) := by
  have hzero : ∀ f : V i →ₗ[A] V j, f = 0 := fun f => by
    rcases LinearMap.bijective_or_eq_zero f with h | h
    · exact ((hV i j hij).false (LinearEquiv.ofBijective f h)).elim
    · exact h
  exact ⟨fun f g => by rw [hzero f, hzero g]⟩

/-- For pairwise non-isomorphic simple modules whose endomorphisms are scalars, the space of
module maps from one to another has dimension `1` if they are the same and `0` otherwise. -/
theorem finrank_linearMap_eq (hV : ∀ i j, i ≠ j → IsEmpty (V i ≃ₗ[A] V j))
    (hend : ∀ i (φ : Module.End A (V i)), ∃ c : k, ∀ v, φ v = c • v) (i j : ι)
    [Decidable (i = j)] : finrank k (V i →ₗ[A] V j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    have := IsSimpleModule.nontrivial A (V i)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V i)
    have hbij : Function.Bijective (LinearMap.toSpanSingleton k (Module.End A (V i)) 1) := by
      refine ⟨fun c c' hcc' => ?_, fun φ => ?_⟩
      · have := congrArg (fun φ : Module.End A (V i) => φ v₀) hcc'
        simp only [LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
          Module.End.one_apply] at this
        exact smul_left_injective k hv₀ this
      · obtain ⟨c, hc⟩ := hend i φ
        refine ⟨c, LinearMap.ext fun v => ?_⟩
        rw [LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, Module.End.one_apply, hc]
    rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, Module.finrank_self]
  · have := subsingleton_linearMap hV hij
    exact Module.finrank_zero_of_subsingleton

/-- For pairwise non-isomorphic simple modules whose endomorphisms are scalars, the dimension of
the space of module maps from one of them to a finite product of them is the number of factors
equal to it. -/
theorem finrank_linearMap_pi (hV : ∀ i j, i ≠ j → IsEmpty (V i ≃ₗ[A] V j))
    (hend : ∀ i (φ : Module.End A (V i)), ∃ c : k, ∀ v, φ v = c • v) [DecidableEq ι] {n : ℕ}
    (l : Fin n → ι) (i : ι) :
    finrank k (V i →ₗ[A] Π a, V (l a)) = (Finset.univ.filter fun a => i = l a).card := by
  have hfin : ∀ a, Module.Finite k (V i →ₗ[A] V (l a)) := fun a => by
    by_cases hia : i = l a
    · exact Module.finite_of_finrank_eq_succ (n := 0)
        ((finrank_linearMap_eq hV hend i (l a)).trans (if_pos hia))
    · have := subsingleton_linearMap hV hia
      infer_instance
  have e := (LinearEquiv.linearMapPi (R := A) (M₂ := V i) (φ := fun a => V (l a)) k).finrank_eq
  rw [← e, Module.finrank_pi_fintype, Finset.card_filter]
  exact Finset.sum_congr rfl fun a _ => finrank_linearMap_eq hV hend i (l a)

/-- **Uniqueness of multiplicities.** For pairwise non-isomorphic simple modules whose
endomorphisms are scalars, two finite products of them that are isomorphic contain each of them
the same number of times. -/
theorem card_filter_eq_of_linearEquiv_pi (hV : ∀ i j, i ≠ j → IsEmpty (V i ≃ₗ[A] V j))
    (hend : ∀ i (φ : Module.End A (V i)), ∃ c : k, ∀ v, φ v = c • v) [DecidableEq ι] {n n' : ℕ}
    {l : Fin n → ι} {l' : Fin n' → ι} (e : (Π a, V (l a)) ≃ₗ[A] (Π b, V (l' b))) (i : ι) :
    (Finset.univ.filter fun a => i = l a).card = (Finset.univ.filter fun b => i = l' b).card := by
  let E : (V i →ₗ[A] Π a, V (l a)) ≃ₗ[k] (V i →ₗ[A] Π b, V (l' b)) :=
    { toFun := fun f => e.toLinearMap ∘ₗ f
      map_add' := fun f g => LinearMap.comp_add _ _ _
      map_smul' := fun c f => by
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply,
          LinearEquiv.coe_coe]
        exact e.toLinearMap.map_smul_of_tower c (f v)
      invFun := fun g => e.symm.toLinearMap ∘ₗ g
      left_inv := fun f => by
        refine LinearMap.ext fun v => ?_
        simp
      right_inv := fun g => by
        refine LinearMap.ext fun v => ?_
        simp }
  rw [← finrank_linearMap_pi hV hend l i, ← finrank_linearMap_pi hV hend l' i]
  exact E.finrank_eq

end Multiplicity

section Bijective

variable [Finite ι] [∀ i, Module.Finite k (V i)]

/-- An algebra that acts faithfully on a finite family of modules of finite dimension through
all families of linear endomorphisms is a semisimple ring. -/
theorem isSemisimpleRing_of_bijective (h : Function.Bijective (action k A V)) :
    IsSemisimpleRing A := by
  classical
  have : ∀ i, IsSemisimpleRing (Module.End k (V i)) := fun i =>
    (LinearMap.toMatrixAlgEquiv (Module.finBasis k (V i))).symm.toRingEquiv.isSemisimpleRing
  exact (AlgEquiv.ofBijective (action k A V) h).symm.toRingEquiv.isSemisimpleRing

/-- If an algebra acts faithfully on a finite family of modules of finite dimension through all
families of linear endomorphisms, every simple module of the algebra is isomorphic to a module
of the family. -/
theorem exists_linearEquiv_of_bijective (h : Function.Bijective (action k A V)) (W : Type*)
    [AddCommGroup W] [Module A W] [IsSimpleModule A W] : ∃ i, Nonempty (V i ≃ₗ[A] W) := by
  classical
  cases nonempty_fintype ι
  set Φ := AlgEquiv.ofBijective (action k A V) h with hΦ
  have hΦa : ∀ a, Φ a = action k A V a := fun a => rfl
  have := IsSimpleModule.nontrivial A W
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  -- the unit is a sum of operators of rank one
  have hone : (1 : Π i, Module.End k (V i)) = ∑ i, ∑ a,
      Pi.single i ((Module.finBasis k (V i)).coord a |>.smulRight (Module.finBasis k (V i) a)) := by
    funext i
    refine LinearMap.ext fun v => ?_
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [Finset.sum_apply, Pi.one_apply, Module.End.one_apply]
      simp only [Pi.single_eq_same, LinearMap.sum_apply, LinearMap.smulRight_apply,
        Module.Basis.coord_apply]
      exact ((Module.finBasis k (V i)).sum_repr v).symm
    · intro l _ hl
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun a _ => Pi.single_eq_of_ne' hl _
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hw1 : (Φ.symm 1 : A) • w ≠ 0 := by rwa [map_one, one_smul]
  rw [hone, map_sum, Finset.sum_smul] at hw1
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw1
  rw [map_sum, Finset.sum_smul] at hi
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  set β := (Module.finBasis k (V i)).coord a with hβ
  -- the map `u ↦ (the operator x ↦ β x • u) • w`
  let φ : V i →ₗ[A] W :=
    { toFun := fun u => (Φ.symm (Pi.single i (β.smulRight u)) : A) • w
      map_add' := fun u u' => by
        rw [← add_smul, ← map_add, ← Pi.single_add]
        congr 3
        ext x
        simp
      map_smul' := fun b u => by
        rw [RingHom.id_apply, ← mul_smul]
        congr 1
        apply Φ.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same]
          refine LinearMap.ext fun x => ?_
          rw [Module.End.mul_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
            hΦa, action_apply, smul_comm]
        · rw [Pi.mul_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero] }
  have hφ : φ ≠ 0 := fun h => ha (by
    have := congrArg (fun G : V i →ₗ[A] W => G (Module.finBasis k (V i) a)) h
    simpa [φ] using this)
  have : Nontrivial (V i) := ⟨⟨_, 0, (Module.finBasis k (V i)).ne_zero a⟩⟩
  have := isSimpleModule_of_surjective h.2 i
  rcases LinearMap.bijective_or_eq_zero φ with h' | h'
  · exact ⟨i, ⟨LinearEquiv.ofBijective φ h'⟩⟩
  · exact absurd h' hφ

/-- If an algebra acts faithfully on a finite family of modules of finite dimension through all
families of linear endomorphisms, every finitely generated module of the algebra is isomorphic
to a finite product of modules of the family. -/
theorem exists_linearEquiv_pi_of_bijective (h : Function.Bijective (action k A V)) (W : Type*)
    [AddCommGroup W] [Module A W] [Module.Finite A W] :
    ∃ (n : ℕ) (l : Fin n → ι), Nonempty (W ≃ₗ[A] Π j, V (l j)) := by
  classical
  have := isSemisimpleRing_of_bijective h
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A W
  choose l hl using fun j => exists_linearEquiv_of_bijective h (S j)
  exact ⟨n, l, ⟨e.trans (DFinsupp.linearEquivFunOnFintype.trans
    (LinearEquiv.piCongrRight fun j => (hl j).some.symm))⟩⟩

end Bijective

end SimpleFamily
