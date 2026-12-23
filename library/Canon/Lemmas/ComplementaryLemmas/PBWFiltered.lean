/-
The PBW filtration of an enveloping algebra as a filtered module over the Lie algebra.
-/
import Canon.Published2.PBWFiltration
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NoncommRing

/-!
# The PBW filtration as a filtered module

The enveloping algebra `U(L)` of a Lie algebra `L` with its PBW filtration, as a module over `L`:
the steps increase and fill up `U(L)`, left multiplication by `L` raises the degree by one and the
adjoint action keeps it.

## Main results

* `ComplementaryLemmas.PBWFiltered.exists_mem`: the steps fill up the enveloping algebra.
* `ComplementaryLemmas.PBWFiltered.ι_mul_mem`, `ComplementaryLemmas.PBWFiltered.ι_commutator_mem`: left
  multiplication by an element of `L`, and the commutator with it.
* `ComplementaryLemmas.PBWFiltered.map_mem`: the filtration is functorial.
* `ComplementaryLemmas.PBWFiltered.filtration_zero_ne_top`: over a field the scalars are not the whole
  enveloping algebra, unless `L` is zero.
-/

namespace ComplementaryLemmas.PBWFiltered

open UniversalEnvelopingAlgebra Published2.PBWFiltration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The PBW filtration is increasing. -/
theorem monotone : Monotone (filtration R L) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨l, hl, e⟩ => ⟨l, hl.trans h, e⟩

/-- The unit has degree zero. -/
theorem one_mem : (1 : UniversalEnvelopingAlgebra R L) ∈ filtration R L 0 :=
  Submodule.subset_span ⟨[], le_rfl, rfl⟩

/-- An element of the Lie algebra has degree one. -/
theorem ι_mem (x : L) : ι R x ∈ filtration R L 1 :=
  Submodule.subset_span ⟨[x], le_rfl, by simp⟩

/-- Degrees add up in products. -/
theorem mul_mem {p q : ℤ} {u v : UniversalEnvelopingAlgebra R L} (hu : u ∈ filtration R L p)
    (hv : v ∈ filtration R L q) : u * v ∈ filtration R L (p + q) := by
  have h : filtration R L p * filtration R L q ≤ filtration R L (p + q) := by
    rw [filtration, filtration, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨l ++ m, by rw [List.length_append]; omega, by rw [List.map_append, List.prod_append]⟩
  exact h (Submodule.mul_mem_mul hu hv)

/-- Left multiplication by an element of the Lie algebra raises the degree by one. -/
theorem ι_mul_mem (x : L) {p : ℤ} {u : UniversalEnvelopingAlgebra R L}
    (hu : u ∈ filtration R L p) : ι R x * u ∈ filtration R L (p + 1) :=
  add_comm 1 p ▸ mul_mem (ι_mem x) hu

/-- **The steps of the PBW filtration fill up the enveloping algebra.** -/
theorem exists_mem (u : UniversalEnvelopingAlgebra R L) : ∃ p, u ∈ filtration R L p := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom R L t = u := Quotient.mk_surjective u
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact ⟨0, Submodule.smul_mem _ r one_mem⟩
  | ι x => exact ⟨1, ι_mem x⟩
  | mul a b ha hb =>
    obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro ha hb
    exact ⟨p + q, map_mul (mkAlgHom R L) a b ▸ mul_mem hp hq⟩
  | add a b ha hb =>
    obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro ha hb
    exact ⟨max p q, map_add (mkAlgHom R L) a b ▸ add_mem (monotone (le_max_left p q) hp)
      (monotone (le_max_right p q) hq)⟩

/-- The adjoint action of the Lie algebra on its enveloping algebra keeps the degree. -/
theorem ι_commutator_mem (x : L) {p : ℤ} {u : UniversalEnvelopingAlgebra R L}
    (hu : u ∈ filtration R L p) : ι R x * u - u * ι R x ∈ filtration R L p := by
  have key (l : List L) : ι R x * (l.map (ι R)).prod - (l.map (ι R)).prod * ι R x ∈
      filtration R L l.length := by
    induction l with
    | nil => simp
    | cons y l ih =>
      have h : ι R x * ((y :: l).map (ι R)).prod - ((y :: l).map (ι R)).prod * ι R x =
          ((⁅x, y⁆ :: l).map (ι R)).prod +
            ι R y * (ι R x * (l.map (ι R)).prod - (l.map (ι R)).prod * ι R x) := by
        simp only [List.map_cons, List.prod_cons, LieHom.map_lie, Ring.lie_def]
        noncomm_ring
      rw [h, List.length_cons, Nat.cast_succ]
      exact add_mem (Submodule.subset_span ⟨⁅x, y⁆ :: l, by simp, rfl⟩) (ι_mul_mem y ih)
  have h : filtration R L p ≤ (filtration R L p).comap
      (LinearMap.mulLeft R (ι R x) - LinearMap.mulRight R (ι R x)) :=
    Submodule.span_le.2 fun _ ⟨l, hl, hu⟩ => hu ▸ monotone hl (key l)
  exact h hu

/-- **The PBW filtration is functorial**: the map of enveloping algebras induced by a homomorphism
of Lie algebras keeps the degree. -/
theorem map_mem {L' : Type*} [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') {p : ℤ}
    {u : UniversalEnvelopingAlgebra R L} (hu : u ∈ filtration R L p) :
    lift R ((ι R).comp f) u ∈ filtration R L' p := by
  have h : filtration R L p ≤
      (filtration R L' p).comap (lift R ((ι R).comp f)).toLinearMap :=
    Submodule.span_le.2 fun _ ⟨l, hl, hu⟩ => hu ▸ Submodule.subset_span
      ⟨l.map f, by rwa [List.length_map], by
        rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map, List.map_map]
        exact congrArg List.prod
          (List.map_congr_left fun x _ => (lift_ι_apply R ((ι R).comp f) x).symm)⟩
  exact h hu

/-- **Over a field the scalars are not the whole enveloping algebra** of a Lie algebra that is not
zero. -/
theorem filtration_zero_ne_top (k : Type*) [Field k] (L : Type*) [LieRing L] [LieAlgebra k L]
    [Nontrivial L] : filtration k L 0 ≠ ⊤ := fun htop => by
  have hscalar (u : UniversalEnvelopingAlgebra k L) : ∃ c, u = algebraMap k _ c := by
    have hu : u ∈ filtration k L 0 := htop ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨l, hl, rfl⟩ := hu
      obtain rfl := List.length_eq_zero_iff.1 (by omega : l.length = 0)
      exact ⟨1, by simp⟩
    | zero => exact ⟨0, (map_zero _).symm⟩
    | add u v _ _ hu hv =>
      obtain ⟨⟨c, rfl⟩, d, rfl⟩ := And.intro hu hv
      exact ⟨c + d, (map_add _ c d).symm⟩
    | smul r u _ hu =>
      obtain ⟨c, rfl⟩ := hu
      exact ⟨r * c, by rw [map_mul, Algebra.smul_def]⟩
  have hι (x : L) : ι k x = 0 := by
    obtain ⟨c, hc⟩ := hscalar (ι k x)
    have h := congrArg (lift k (0 : L →ₗ⁅k⁆ k)) hc
    rw [lift_ι_apply, AlgHom.commutes, Algebra.algebraMap_self_apply, LieHom.zero_apply] at h
    rw [hc, ← h, map_zero]
  -- so every representation is zero: first the adjoint one, then every linear form
  have hlie (x y : L) : ⁅x, y⁆ = 0 := by
    rw [← LieAlgebra.ad_apply k, ← lift_ι_apply k (LieAlgebra.ad k L) x, hι, map_zero,
      LinearMap.zero_apply]
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hx
  let f : L →ₗ⁅k⁆ k :=
    { φ with
      map_lie' := fun {x y} => by
        change φ ⁅x, y⁆ = ⁅φ x, φ y⁆
        rw [hlie, map_zero, Ring.lie_def, mul_comm, sub_self] }
  refine hφ ?_
  change f x = 0
  rw [← lift_ι_apply k f x, hι, map_zero]

end ComplementaryLemmas.PBWFiltered
