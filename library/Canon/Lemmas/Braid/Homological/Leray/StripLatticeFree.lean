import Canon.Lemmas.Braid.Homological.Leray.StripLattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Tactic.Cases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The lattice of the pairs of strips is free

The lattice `Braid.Leray.stripLattice n` of families indexed by the pairs `k < l` of the `n + 1`
vertical strips of the plane with `n` real punctures, cut out over the ring `Λ` of Laurent
polynomials in `q` and `t` by the equations `F_k = 0` and the congruences `G_k ≡ 0` modulo
`1 - t`, is a free `Λ`-module of rank `n (n - 1) / 2`
(`Braid.Leray.nonempty_linearEquiv_stripLattice`).  This is the linear algebra behind the freeness
of the second homology of the Lawrence–Krammer cover (Bigelow, Theorem 4.1).

## Outline

* A general lemma: if `g : F → G` has a linear section and `δ : G → G` is injective, the
  submodule of `F` that `g` sends into the range of `δ` is isomorphic to `F`
  (`Braid.Leray.nonempty_equiv_comap_range`).
* Bigelow's lattice.  On the free module on the pairs `i < j` of punctures let `L` send the basis
  vector of `(i, j)` to `ε_j - t ε_i` (`Braid.Leray.pairMap`).  Over a domain in which `t ≠ 1` is
  a unit and `w' ≠ 0`, the submodule of the `β` with `w' (1 - t) ∣ L β` is isomorphic to the
  whole module (`Braid.Leray.nonempty_equiv_dvdSubmodule`): for at least three punctures the
  general lemma applies to the map whose coordinate `0` is the sum of the coordinates and whose
  other coordinates are those of `L`, which is onto.
* The lattice of the pairs of strips over a commutative ring, for a unit `q` and an element `t`
  (`Braid.Leray.stripLatticeOf`).  The vectors `ê_{(m, m + 1)}` of the punctures and the second
  differences `ê_{(i, j + 1)} - ê_{(i + 1, j + 1)} - ê_{(i, j)} + ê_{(i + 1, j)}` of the pairs of
  punctures, where `ê_{(a, b)} = q ^ a e_{(a, b)}`, form a basis of the families indexed by the
  pairs of strips (`Braid.Leray.basisMap_bijective`), and in its coordinates `(γ, β)` the lattice
  is given by `1 - t ∣ γ_m` and `(1 + t q) γ_m + (1 - q) L_m β = 0`
  (`Braid.Leray.basisMap_mem_stripLatticeOf_iff`).  If `q - 1` is not a zero divisor modulo
  `(1 + t q) (1 - t)`, the projection to `β` identifies the lattice with Bigelow's lattice
  (`Braid.Leray.nonempty_stripLatticeOf_equiv`).
* Over the ring of Laurent polynomials, `q - 1` is not a zero divisor modulo `(1 + q t) (1 - t)`
  (`Braid.Leray.dvd_of_dvd_mul`): modulo `t - e`, for `e = 1` and `e = -q⁻¹`, every element is
  congruent to its image under the substitution `t ↦ e`, an endomorphism of the domain `Λ`.
-/

namespace Braid

namespace Leray

section General

variable {R : Type*} [Semiring R] {F G : Type*} [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G]

/-- If `g : F → G` has a linear section `s` and `δ : G → G` is injective, then the submodule of
`F` of the elements that `g` sends into the range of `δ` is isomorphic to `F`: the map
`x ↦ x - s (g x) + s (δ (g x))` is injective and has this submodule as its range. -/
theorem nonempty_equiv_comap_range (g : F →ₗ[R] G) (s : G →ₗ[R] F)
    (hs : g ∘ₗ s = LinearMap.id) (δ : G →ₗ[R] G) (hδ : Function.Injective δ) :
    Nonempty (F ≃ₗ[R] (LinearMap.range δ).comap g) := by
  have hs' : ∀ y, g (s y) = y := fun y => LinearMap.congr_fun hs y
  let Ψ : F →ₗ[R] F := LinearMap.id - s ∘ₗ g + s ∘ₗ δ ∘ₗ g
  have hΨ : ∀ x, Ψ x = x - s (g x) + s (δ (g x)) := fun x => rfl
  have hg : ∀ x, g (Ψ x) = δ (g x) := fun x => by
    rw [hΨ, map_add, map_sub, hs', hs', sub_self, zero_add]
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun x hx => ?_
    have h0 : g x = 0 := by
      apply hδ
      rw [← hg, hx, map_zero, map_zero]
    simpa only [hΨ, h0, map_zero, sub_zero, add_zero] using hx
  have hrange : LinearMap.range Ψ = (LinearMap.range δ).comap g := by
    ext y
    rw [Submodule.mem_comap, LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨g x, (hg x).symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨y - s (δ z) + s z, ?_⟩
      have h1 : g (y - s (δ z) + s z) = z := by
        rw [map_add, map_sub, hs', hs', ← hz, sub_self, zero_add]
      rw [hΨ, h1]
      abel
  exact ⟨(LinearEquiv.ofInjective Ψ hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

end General

section PairLattice

variable {Λ : Type*} [CommRing Λ] (t : Λ) (n : ℕ)

/-- The linear map `L : Λ^E → Λ^n`, where `E` is the set of pairs `j < k` of indices below `n`,
that sends the basis vector of the pair `(j, k)` to `ε_k - t ε_j`. -/
noncomputable def pairMap : ({p : Fin n × Fin n // p.1 < p.2} → Λ) →ₗ[Λ] (Fin n → Λ) :=
  Fintype.linearCombination Λ fun p => Pi.single p.1.2 1 - t • Pi.single p.1.1 1

/-- The coordinate `m` of `L β`. -/
theorem pairMap_apply (β : {p : Fin n × Fin n // p.1 < p.2} → Λ) (m : Fin n) :
    pairMap t n β m =
      ∑ p, β p * ((Pi.single p.1.2 1 : Fin n → Λ) m - t * (Pi.single p.1.1 1 : Fin n → Λ) m) := by
  rw [pairMap, Fintype.linearCombination_apply, Finset.sum_apply]
  rfl

/-- The map `L` sends the basis vector of the pair `(j, k)` to `ε_k - t ε_j`. -/
theorem pairMap_single (p : {p : Fin n × Fin n // p.1 < p.2}) :
    pairMap t n (Pi.single p 1) = Pi.single p.1.2 1 - t • Pi.single p.1.1 1 := by
  rw [pairMap, Fintype.linearCombination_apply_single, one_smul]

/-- The coordinates of `L β` add up to `(1 - t) ∑ β`. -/
theorem sum_pairMap (β : {p : Fin n × Fin n // p.1 < p.2} → Λ) :
    ∑ m, pairMap t n β m = (1 - t) * ∑ p, β p := by
  simp only [pairMap_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_pi_single',
    Finset.sum_pi_single', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  ring

/-- The submodule of `Λ^E` of the vectors `β` such that `w` divides every coordinate of
`L β`. -/
noncomputable def dvdSubmodule (w : Λ) : Submodule Λ ({p : Fin n × Fin n // p.1 < p.2} → Λ) :=
  (Submodule.pi Set.univ fun _ : Fin n => Ideal.span {w}).comap (pairMap t n)

/-- A vector `β` lies in `dvdSubmodule t n w` exactly when `w` divides every coordinate of
`L β`. -/
theorem mem_dvdSubmodule {w : Λ} {β : {p : Fin n × Fin n // p.1 < p.2} → Λ} :
    β ∈ dvdSubmodule t n w ↔ ∀ m, w ∣ pairMap t n β m := by
  simp [dvdSubmodule, Submodule.mem_pi, Ideal.mem_span_singleton]

/-- There are no pairs `j < k` of indices below `n ≤ 1`. -/
theorem isEmpty_pair {n : ℕ} (hn : n ≤ 1) : IsEmpty {p : Fin n × Fin n // p.1 < p.2} :=
  ⟨fun p => by
    have h := p.2
    have h1 := p.1.1.isLt
    have h2 := p.1.2.isLt
    rw [Fin.lt_def] at h
    omega⟩

/-- For two punctures, `w` divides the coordinates of `L β` exactly when it divides `β`. -/
theorem dvdSubmodule_two (w : Λ) :
    dvdSubmodule t 2 w = LinearMap.range (w • LinearMap.id :
      ({p : Fin 2 × Fin 2 // p.1 < p.2} → Λ) →ₗ[Λ] ({p : Fin 2 × Fin 2 // p.1 < p.2} → Λ)) := by
  have huniv : (Finset.univ : Finset {p : Fin 2 × Fin 2 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩} := by decide
  ext β
  rw [mem_dvdSubmodule, LinearMap.mem_range]
  constructor
  · intro h
    have h0 := h 1
    rw [pairMap_apply, huniv, Finset.sum_singleton] at h0
    simp only [Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
      mul_zero, sub_zero, mul_one] at h0
    obtain ⟨c, hc⟩ := h0
    refine ⟨fun _ => c, funext fun p => ?_⟩
    have hp : p = ⟨(0, 1), by decide⟩ := by
      have hp' := Finset.mem_univ p
      rw [huniv] at hp'
      exact Finset.mem_singleton.1 hp'
    subst hp
    simp [hc]
  · rintro ⟨c, rfl⟩ m
    rw [pairMap_apply]
    exact Finset.dvd_sum fun p _ => by simp [mul_assoc]

/-- The linear map `Λ^E → Λ^(n+3)` whose coordinate `0` is the sum of the coordinates and whose
other coordinates are those of `L`. -/
noncomputable def auxMap (n : ℕ) :
    ({p : Fin (n + 3) × Fin (n + 3) // p.1 < p.2} → Λ) →ₗ[Λ] (Fin (n + 3) → Λ) :=
  LinearMap.pi fun m =>
    if m = 0 then ∑ p, LinearMap.proj p else LinearMap.proj m ∘ₗ pairMap t (n + 3)

/-- The coordinate `0` of `auxMap` is the sum of the coordinates. -/
theorem auxMap_apply_zero (n : ℕ) (β : {p : Fin (n + 3) × Fin (n + 3) // p.1 < p.2} → Λ) :
    auxMap t n β 0 = ∑ p, β p := by
  simp [auxMap]

/-- The coordinates of `auxMap` other than `0` are those of `L`. -/
theorem auxMap_apply_of_ne (n : ℕ) (β : {p : Fin (n + 3) × Fin (n + 3) // p.1 < p.2} → Λ)
    {m : Fin (n + 3)} (hm : m ≠ 0) : auxMap t n β m = pairMap t (n + 3) β m := by
  simp [auxMap, hm]

/-- The value of `auxMap` at the basis vector of a pair. -/
theorem auxMap_single (n : ℕ) (p : {p : Fin (n + 3) × Fin (n + 3) // p.1 < p.2}) (m : Fin (n + 3)) :
    auxMap t n (Pi.single p 1) m =
      if m = 0 then 1 else
        (Pi.single p.1.2 1 : Fin (n + 3) → Λ) m - t * (Pi.single p.1.1 1 : Fin (n + 3) → Λ) m := by
  by_cases hm : m = 0
  · subst hm
    rw [auxMap_apply_zero, if_pos rfl, Finset.sum_pi_single', if_pos (Finset.mem_univ _)]
  · rw [auxMap_apply_of_ne t n _ hm, if_neg hm, pairMap_single]
    rfl

/-- The map `auxMap` is onto when `t` is a unit. -/
theorem auxMap_surjective (tu : Λˣ) (n : ℕ) : Function.Surjective (auxMap (tu : Λ) n) := by
  have h01 : (0 : Fin (n + 3)) < 1 := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_one]
    exact Nat.zero_lt_one
  have h02 : (0 : Fin (n + 3)) < 2 := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_two]
    exact Nat.zero_lt_two
  have h12 : (1 : Fin (n + 3)) < 2 := by
    rw [Fin.lt_def, Fin.val_one, Fin.val_two]
    exact Nat.one_lt_two
  -- the vector `ε_0` is the image of `σ₀ = e_{01} - t⁻¹ (e_{02} - e_{12})`
  have hσ : auxMap (tu : Λ) n (Pi.single ⟨(0, 1), h01⟩ 1 -
      ((tu⁻¹ : Λˣ) : Λ) • (Pi.single ⟨(0, 2), h02⟩ 1 - Pi.single ⟨(1, 2), h12⟩ 1)) =
        Pi.single 0 1 := by
    funext m
    rw [map_sub, map_smul, map_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, auxMap_single,
      auxMap_single, auxMap_single]
    by_cases hm : m = 0
    · subst hm
      simp
    · simp only [if_neg hm, Pi.single_eq_of_ne hm, smul_eq_mul]
      have e : ((tu⁻¹ : Λˣ) : Λ) * (tu : Λ) = 1 := tu.inv_mul
      linear_combination (-(Pi.single 1 1 : Fin (n + 3) → Λ) m) * e
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← (Pi.basisFun Λ (Fin (n + 3))).span_eq,
    Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  rw [Pi.basisFun_apply]
  by_cases hk : k = 0
  · subst hk
    exact ⟨_, hσ⟩
  · have h0k : (0 : Fin (n + 3)) < k := Fin.pos_iff_ne_zero.2 hk
    refine ⟨Pi.single ⟨(0, k), h0k⟩ 1 - (Pi.single ⟨(0, 1), h01⟩ 1 -
      ((tu⁻¹ : Λˣ) : Λ) • (Pi.single ⟨(0, 2), h02⟩ 1 - Pi.single ⟨(1, 2), h12⟩ 1)), ?_⟩
    rw [map_sub, hσ]
    funext m
    rw [Pi.sub_apply, auxMap_single]
    by_cases hm : m = 0
    · subst hm
      simp [Pi.single_eq_of_ne (Ne.symm hk)]
    · simp only [if_neg hm, Pi.single_eq_of_ne hm]
      ring

/-- Coordinatewise multiplication by the vector `c`. -/
def diagMap {ι : Type*} (c : ι → Λ) : (ι → Λ) →ₗ[Λ] (ι → Λ) :=
  LinearMap.pi fun m => c m • LinearMap.proj m

/-- Over a domain, coordinatewise multiplication by a vector without zero coordinate is
injective. -/
theorem diagMap_injective [IsDomain Λ] {ι : Type*} {c : ι → Λ} (hc : ∀ m, c m ≠ 0) :
    Function.Injective (diagMap c) := fun _ _ h =>
  funext fun m => mul_left_cancel₀ (hc m) (congrFun h m)

/-- The range of `diagMap c` consists of the vectors `y` with `c m ∣ y m` for all `m`. -/
theorem mem_range_diagMap {ι : Type*} {c y : ι → Λ} :
    y ∈ LinearMap.range (diagMap c) ↔ ∀ m, c m ∣ y m := by
  constructor
  · rintro ⟨z, rfl⟩ m
    exact dvd_mul_right _ _
  · intro h
    choose z hz using h
    exact ⟨z, funext fun m => (hz m).symm⟩

/-- For at least three punctures, `w' (1 - t)` divides the coordinates of `L β` exactly when
`w'` divides the sum of the coordinates of `β` and `w' (1 - t)` divides the coordinates of `L β`
other than the first. -/
theorem dvdSubmodule_add_three [IsDomain Λ] (h1 : 1 - t ≠ 0) (w' : Λ) (n : ℕ) :
    dvdSubmodule t (n + 3) (w' * (1 - t)) =
      (LinearMap.range (diagMap fun m : Fin (n + 3) =>
        if m = 0 then w' else w' * (1 - t))).comap (auxMap t n) := by
  ext β
  rw [mem_dvdSubmodule, Submodule.mem_comap, mem_range_diagMap]
  have hsum := sum_pairMap t (n + 3) β
  constructor
  · intro h m
    by_cases hm : m = 0
    · subst hm
      rw [if_pos rfl, auxMap_apply_zero, ← mul_dvd_mul_iff_right h1, mul_comm (∑ p, β p), ← hsum]
      exact Finset.dvd_sum fun m _ => h m
    · rw [if_neg hm, auxMap_apply_of_ne t n β hm]
      exact h m
  · intro h m
    have hne : ∀ k : Fin (n + 3), k ≠ 0 → w' * (1 - t) ∣ pairMap t (n + 3) β k := fun k hk => by
      have hk' := h k
      rwa [if_neg hk, auxMap_apply_of_ne t n β hk] at hk'
    by_cases hm : m = 0
    · subst hm
      have h0 := h 0
      rw [if_pos rfl, auxMap_apply_zero] at h0
      have e : pairMap t (n + 3) β 0 = (1 - t) * ∑ p, β p -
          ∑ k ∈ Finset.univ.erase 0, pairMap t (n + 3) β k := by
        rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 3))),
          add_sub_cancel_right]
      rw [e]
      refine dvd_sub ?_ (Finset.dvd_sum fun k hk => hne k (Finset.ne_of_mem_erase hk))
      rw [mul_comm (1 - t)]
      exact mul_dvd_mul_right h0 _
    · exact hne m hm

/-- The submodule of the `β` such that `w' (1 - t)` divides every coordinate of `L β` is
isomorphic to `Λ^E`, for every number of punctures. -/
theorem nonempty_equiv_dvdSubmodule [IsDomain Λ] (ht : IsUnit t) (h1 : 1 - t ≠ 0) {w' : Λ}
    (hw' : w' ≠ 0) (n : ℕ) :
    Nonempty (({p : Fin n × Fin n // p.1 < p.2} → Λ) ≃ₗ[Λ] dvdSubmodule t n (w' * (1 - t))) := by
  match n with
  | 0 =>
    have := isEmpty_pair (n := 0) (by omega)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | 1 =>
    have := isEmpty_pair (n := 1) le_rfl
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | 2 =>
    rw [dvdSubmodule_two]
    refine ⟨LinearEquiv.ofInjective _ fun y z h => funext fun p => ?_⟩
    exact mul_left_cancel₀ (mul_ne_zero hw' h1) (congrFun h p)
  | n + 3 =>
    obtain ⟨tu, rfl⟩ := ht
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (auxMap (tu : Λ) n) LinearMap.id
      (auxMap_surjective tu n)
    rw [dvdSubmodule_add_three _ h1]
    refine nonempty_equiv_comap_range _ s hs _ (diagMap_injective fun m => ?_)
    by_cases hm : m = 0
    · rwa [if_pos hm]
    · rw [if_neg hm]
      exact mul_ne_zero hw' h1

end PairLattice

section StripForms

variable {Λ : Type*} [CommRing Λ] (q : Λˣ) (t : Λ) (n : ℕ)

/-- The linear forms `F_k` of the strips, for units `q` of a commutative ring: the family `x`
indexed by the pairs of strips is sent to
`k ↦ ∑_{l > k} (1 + t q^{l - k}) x_{kl} - ∑_{j < k} (1 + t q^{k - j}) x_{jk}`. -/
noncomputable def relF : (StripPair n → Λ) →ₗ[Λ] (Fin (n + 1) → Λ) :=
  Fintype.linearCombination Λ fun p : StripPair n =>
    (1 + t * ((q ^ ((p.1.2 : ℤ) - (p.1.1 : ℤ)) : Λˣ) : Λ)) •
      ((Pi.single p.1.1 1 : Fin (n + 1) → Λ) - Pi.single p.1.2 1)

/-- The linear forms `G_k` of the strips, for a unit `q` of a commutative ring: the family `x`
indexed by the pairs of strips is sent to
`k ↦ ∑_{l > k} q^{-k} x_{kl} - ∑_{j < k} q^{-j} x_{jk}`. -/
noncomputable def relG : (StripPair n → Λ) →ₗ[Λ] (Fin (n + 1) → Λ) :=
  Fintype.linearCombination Λ fun p : StripPair n =>
    ((q ^ (-(p.1.1 : ℤ)) : Λˣ) : Λ) • ((Pi.single p.1.1 1 : Fin (n + 1) → Λ) - Pi.single p.1.2 1)

/-- The lattice of the pairs of strips for a unit `q` and an element `t` of a commutative ring:
the families `x` with `F_k x = 0` and `G_k x` divisible by `1 - t` for every strip `k`. -/
noncomputable def stripLatticeOf : Submodule Λ (StripPair n → Λ) :=
  LinearMap.ker (relF q t n) ⊓
    (Submodule.pi Set.univ fun _ : Fin (n + 1) => Ideal.span {1 - t}).comap (relG q n)

/-- A family `x` lies in `stripLatticeOf q t n` exactly when `F_k x = 0` and `1 - t ∣ G_k x` for
every strip `k`. -/
theorem mem_stripLatticeOf {x : StripPair n → Λ} :
    x ∈ stripLatticeOf q t n ↔ relF q t n x = 0 ∧ ∀ k, 1 - t ∣ relG q n x k := by
  simp [stripLatticeOf, Submodule.mem_pi, Ideal.mem_span_singleton]

/-- The value at `k` of the basis vector of `a < N`, with indices compared as natural
numbers. -/
theorem single_mk_apply {N : ℕ} (a : ℕ) (ha : a < N) (k : Fin N) :
    (Pi.single (⟨a, ha⟩ : Fin N) (1 : Λ) : Fin N → Λ) k = if a = (k : ℕ) then 1 else 0 := by
  rw [Pi.single_apply]
  exact if_congr (by rw [Fin.ext_iff, eq_comm]) rfl rfl

/-- The vector `q ^ a e_{(a, b)}` of the pair of strips `a < b ≤ n`, and zero for all other
pairs of natural numbers. -/
noncomputable def stripVec (a b : ℕ) : StripPair n → Λ :=
  if h : a < b ∧ b < n + 1 then
    Pi.single ⟨(⟨a, h.1.trans h.2⟩, ⟨b, h.2⟩), Fin.mk_lt_mk.2 h.1⟩ ((q ^ a : Λˣ) : Λ)
  else 0

/-- The forms `G_k` at the vector `q ^ a e_{(a, b)}`, for `a ≤ b ≤ n`: the difference of the
indicators of `a` and of `b`. -/
theorem relG_stripVec {a b : ℕ} (hab : a ≤ b) (hb : b < n + 1) (k : Fin (n + 1)) :
    relG q n (stripVec q n a b) k =
      (if a = (k : ℕ) then 1 else 0) - (if b = (k : ℕ) then 1 else 0) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [stripVec, dif_neg (fun h => lt_irrefl _ h.1), map_zero, Pi.zero_apply, sub_self]
  · rw [stripVec, dif_pos ⟨hlt, hb⟩, relG, Fintype.linearCombination_apply_single, Pi.smul_apply,
      Pi.smul_apply, Pi.sub_apply, single_mk_apply, single_mk_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    simp

/-- The forms `F_k` at the vector `q ^ a e_{(a, b)}`, for `a ≤ b ≤ n`: the difference of the
indicators of `a` and of `b`, times `q ^ a + t q ^ b`. -/
theorem relF_stripVec {a b : ℕ} (hab : a ≤ b) (hb : b < n + 1) (k : Fin (n + 1)) :
    relF q t n (stripVec q n a b) k =
      (((q ^ a : Λˣ) : Λ) + t * ((q ^ b : Λˣ) : Λ)) *
        ((if a = (k : ℕ) then 1 else 0) - (if b = (k : ℕ) then 1 else 0)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [stripVec, dif_neg (fun h => lt_irrefl _ h.1), map_zero, Pi.zero_apply, sub_self,
      mul_zero]
  · rw [stripVec, dif_pos ⟨hlt, hb⟩, relF, Fintype.linearCombination_apply_single, Pi.smul_apply,
      Pi.smul_apply, Pi.sub_apply, single_mk_apply, single_mk_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    have e : ((q ^ a : Λˣ) : Λ) * ((q ^ ((b : ℤ) - (a : ℤ)) : Λˣ) : Λ) = ((q ^ b : Λˣ) : Λ) := by
      rw [← Units.val_mul, ← zpow_natCast, ← zpow_add, ← zpow_natCast]
      congr 2
      ring
    congr 1
    simp only
    linear_combination t * e

/-- The map `h ↦ (k ↦ h_k - h_{k-1})` from families indexed by the `n` punctures to families
indexed by the `n + 1` strips, where `h_{-1} = h_n = 0`. -/
noncomputable def diffMap : (Fin n → Λ) →ₗ[Λ] (Fin (n + 1) → Λ) :=
  Fintype.linearCombination Λ fun m : Fin n =>
    (Pi.single ⟨m, m.2.trans n.lt_succ_self⟩ 1 : Fin (n + 1) → Λ) -
      Pi.single ⟨m + 1, Nat.succ_lt_succ m.2⟩ 1

/-- The coordinate `k` of `diffMap h`, as a sum over the punctures. -/
theorem diffMap_apply (h : Fin n → Λ) (k : Fin (n + 1)) :
    diffMap n h k = ∑ m : Fin n, h m *
      ((if (m : ℕ) = (k : ℕ) then 1 else 0) - (if (m : ℕ) + 1 = (k : ℕ) then 1 else 0)) := by
  rw [diffMap, Fintype.linearCombination_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Pi.smul_apply, Pi.sub_apply, single_mk_apply, single_mk_apply, smul_eq_mul]

/-- The value of `diffMap` at the strip on the left of the puncture `m` is `h_m - h_{m-1}`. -/
theorem diffMap_apply_castSucc (h : Fin n → Λ) (m : Fin n) :
    diffMap n h ⟨m, m.2.trans n.lt_succ_self⟩ =
      h m - if 0 < (m : ℕ) then h ⟨m - 1, (Nat.sub_le _ _).trans_lt m.2⟩ else 0 := by
  rw [diffMap_apply]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  congr 1
  · rw [Finset.sum_eq_single m (fun m' _ hm' => if_neg fun h' => hm' (Fin.ext h'))
      (fun h' => absurd (Finset.mem_univ m) h'), if_pos rfl]
  · by_cases hm : 0 < (m : ℕ)
    · rw [if_pos hm, Finset.sum_eq_single ⟨m - 1, (Nat.sub_le _ _).trans_lt m.2⟩
        (fun m' _ hm' => if_neg fun h' => hm' (Fin.ext (by
          change (m' : ℕ) + 1 = (m : ℕ) at h'
          change (m' : ℕ) = (m : ℕ) - 1
          omega)))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos (by
          change (m : ℕ) - 1 + 1 = (m : ℕ)
          omega)]
    · rw [if_neg hm]
      exact Finset.sum_eq_zero fun m' _ => if_neg (by omega)

/-- The values of `diffMap h` lie in an ideal exactly when those of `h` do. -/
theorem diffMap_mem_iff (I : Ideal Λ) (h : Fin n → Λ) :
    (∀ k, diffMap n h k ∈ I) ↔ ∀ m, h m ∈ I := by
  constructor
  · intro hk m
    induction' _hm : (m : ℕ) using Nat.strong_induction_on with d ih generalizing m
    have e := diffMap_apply_castSucc n h m
    have e' : h m = diffMap n h ⟨m, m.2.trans n.lt_succ_self⟩ +
        if 0 < (m : ℕ) then h ⟨m - 1, (Nat.sub_le _ _).trans_lt m.2⟩ else 0 := by
      rw [e, sub_add_cancel]
    rw [e']
    refine I.add_mem (hk _) ?_
    by_cases hm0 : 0 < (m : ℕ)
    · rw [if_pos hm0]
      exact ih (m - 1) (by omega) _ rfl
    · rw [if_neg hm0]
      exact I.zero_mem
  · intro hm k
    rw [diffMap_apply]
    exact I.sum_mem fun m _ => I.mul_mem_right _ (hm m)

/-- The vector `q ^ (-2 m) q ^ m e_{(m, m + 1)}` of the puncture `m`. -/
noncomputable def shortVec (m : Fin n) : StripPair n → Λ :=
  ((q ^ (-(2 * (m : ℤ))) : Λˣ) : Λ) • stripVec q n m (m + 1)

/-- The vector of the pair `i < j` of punctures: the second difference
`ê_{(i, j + 1)} - ê_{(i + 1, j + 1)} - ê_{(i, j)} + ê_{(i + 1, j)}` of the vectors
`ê_{(a, b)} = q ^ a e_{(a, b)}`, divided by `q ^ (i + j)`. -/
noncomputable def longVec (e : {p : Fin n × Fin n // p.1 < p.2}) : StripPair n → Λ :=
  ((q ^ (-((e.1.1 : ℤ) + (e.1.2 : ℤ))) : Λˣ) : Λ) •
    (stripVec q n e.1.1 (e.1.2 + 1) - stripVec q n (e.1.1 + 1) (e.1.2 + 1) -
      stripVec q n e.1.1 e.1.2 + stripVec q n (e.1.1 + 1) e.1.2)

/-- The forms `G_k` at the vector of the puncture `m`. -/
theorem relG_shortVec (m : Fin n) (k : Fin (n + 1)) :
    relG q n (shortVec q n m) k = ((q ^ (-(2 * (m : ℤ))) : Λˣ) : Λ) *
      ((if (m : ℕ) = (k : ℕ) then 1 else 0) - (if (m : ℕ) + 1 = (k : ℕ) then 1 else 0)) := by
  rw [shortVec, map_smul, Pi.smul_apply, smul_eq_mul,
    relG_stripVec q n (Nat.le_succ _) (Nat.succ_lt_succ m.2)]

/-- The forms `F_k` at the vector of the puncture `m`. -/
theorem relF_shortVec (m : Fin n) (k : Fin (n + 1)) :
    relF q t n (shortVec q n m) k = ((q ^ (-(m : ℤ)) : Λˣ) : Λ) * (1 + t * q) *
      ((if (m : ℕ) = (k : ℕ) then 1 else 0) - (if (m : ℕ) + 1 = (k : ℕ) then 1 else 0)) := by
  rw [shortVec, map_smul, Pi.smul_apply, smul_eq_mul,
    relF_stripVec q t n (Nat.le_succ _) (Nat.succ_lt_succ m.2), ← mul_assoc]
  congr 1
  have e1 : ((q ^ (-(2 * (m : ℤ))) : Λˣ) : Λ) * ((q ^ (m : ℕ) : Λˣ) : Λ) =
      ((q ^ (-(m : ℤ)) : Λˣ) : Λ) := by
    rw [← Units.val_mul, ← zpow_natCast, ← zpow_add]
    congr 2
    ring
  have e2 : ((q ^ (-(2 * (m : ℤ))) : Λˣ) : Λ) * ((q ^ ((m : ℕ) + 1) : Λˣ) : Λ) =
      ((q ^ (-(m : ℤ)) : Λˣ) : Λ) * q := by
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_add, ← zpow_add_one]
    congr 2
    push_cast
    ring
  linear_combination e1 + t * e2

/-- The forms `G_k` vanish at the vector of a pair of punctures. -/
theorem relG_longVec (e : {p : Fin n × Fin n // p.1 < p.2}) (k : Fin (n + 1)) :
    relG q n (longVec q n e) k = 0 := by
  have hij : (e.1.1 : ℕ) < (e.1.2 : ℕ) := e.2
  have hj : (e.1.2 : ℕ) < n := e.1.2.2
  rw [longVec, map_smul, Pi.smul_apply, map_add, map_sub, map_sub, Pi.add_apply, Pi.sub_apply,
    Pi.sub_apply, relG_stripVec q n (by omega) (by omega), relG_stripVec q n (by omega) (by omega),
    relG_stripVec q n (by omega) (by omega), relG_stripVec q n (by omega) (by omega)]
  simp only [smul_eq_mul]
  ring

/-- The forms `F_k` at the vector of the pair `i < j` of punctures:
`(1 - q) (q ^ (-j) (δ_{j,k} - δ_{j+1,k}) - t q ^ (-i) (δ_{i,k} - δ_{i+1,k}))`. -/
theorem relF_longVec (e : {p : Fin n × Fin n // p.1 < p.2}) (k : Fin (n + 1)) :
    relF q t n (longVec q n e) k = (1 - q) *
      (((q ^ (-(e.1.2 : ℤ)) : Λˣ) : Λ) *
          ((if (e.1.2 : ℕ) = (k : ℕ) then 1 else 0) -
            (if (e.1.2 : ℕ) + 1 = (k : ℕ) then 1 else 0)) -
        t * ((q ^ (-(e.1.1 : ℤ)) : Λˣ) : Λ) *
          ((if (e.1.1 : ℕ) = (k : ℕ) then 1 else 0) -
            (if (e.1.1 : ℕ) + 1 = (k : ℕ) then 1 else 0))) := by
  have hij : (e.1.1 : ℕ) < (e.1.2 : ℕ) := e.2
  have hj : (e.1.2 : ℕ) < n := e.1.2.2
  rw [longVec, map_smul, Pi.smul_apply, map_add, map_sub, map_sub, Pi.add_apply, Pi.sub_apply,
    Pi.sub_apply, relF_stripVec q t n (by omega) (by omega),
    relF_stripVec q t n (by omega) (by omega), relF_stripVec q t n (by omega) (by omega),
    relF_stripVec q t n (by omega) (by omega)]
  simp only [smul_eq_mul]
  have e1 : ((q ^ ((e.1.1 : ℕ) + 1) : Λˣ) : Λ) = ((q ^ (e.1.1 : ℕ) : Λˣ) : Λ) * q := by
    rw [pow_succ, Units.val_mul]
  have e2 : ((q ^ ((e.1.2 : ℕ) + 1) : Λˣ) : Λ) = ((q ^ (e.1.2 : ℕ) : Λˣ) : Λ) * q := by
    rw [pow_succ, Units.val_mul]
  have e3 : ((q ^ (-((e.1.1 : ℤ) + (e.1.2 : ℤ))) : Λˣ) : Λ) * ((q ^ (e.1.1 : ℕ) : Λˣ) : Λ) =
      ((q ^ (-(e.1.2 : ℤ)) : Λˣ) : Λ) := by
    rw [← Units.val_mul, ← zpow_natCast, ← zpow_add]
    congr 2
    ring
  have e4 : ((q ^ (-((e.1.1 : ℤ) + (e.1.2 : ℤ))) : Λˣ) : Λ) * ((q ^ (e.1.2 : ℕ) : Λˣ) : Λ) =
      ((q ^ (-(e.1.1 : ℤ)) : Λˣ) : Λ) := by
    rw [← Units.val_mul, ← zpow_natCast, ← zpow_add]
    congr 2
    ring
  generalize (if (e.1.1 : ℕ) = (k : ℕ) then (1 : Λ) else 0) = Ii
  generalize (if (e.1.1 : ℕ) + 1 = (k : ℕ) then (1 : Λ) else 0) = Ii'
  generalize (if (e.1.2 : ℕ) = (k : ℕ) then (1 : Λ) else 0) = Ij
  generalize (if (e.1.2 : ℕ) + 1 = (k : ℕ) then (1 : Λ) else 0) = Ij'
  linear_combination ((q ^ (-((e.1.1 : ℤ) + (e.1.2 : ℤ))) : Λˣ) : Λ) * (Ij' - Ij) * e1 +
    ((q ^ (-((e.1.1 : ℤ) + (e.1.2 : ℤ))) : Λˣ) : Λ) * t * (Ii - Ii') * e2 +
    (1 - q) * (Ij - Ij') * e3 - (1 - q) * t * (Ii - Ii') * e4

/-- The linear map that sends the basis vector of the puncture `m` to `shortVec m` and the
basis vector of the pair `i < j` of punctures to `longVec (i, j)`. -/
noncomputable def basisMap :
    (Fin n → Λ) × ({p : Fin n × Fin n // p.1 < p.2} → Λ) →ₗ[Λ] (StripPair n → Λ) :=
  (Fintype.linearCombination Λ (shortVec q n)).coprod (Fintype.linearCombination Λ (longVec q n))

/-- In the coordinates `(γ, β)` the forms `G_k` are the differences of the family
`q ^ (-2 m) γ_m`. -/
theorem relG_basisMap (γ : Fin n → Λ) (β : {p : Fin n × Fin n // p.1 < p.2} → Λ) :
    relG q n (basisMap q n (γ, β)) =
      diffMap n fun m => ((q ^ (-(2 * (m : ℤ))) : Λˣ) : Λ) * γ m := by
  funext k
  rw [basisMap, LinearMap.coprod_apply, map_add, Fintype.linearCombination_apply,
    Fintype.linearCombination_apply, map_sum, map_sum, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply, diffMap_apply]
  simp only [map_smul, Pi.smul_apply, relG_shortVec, relG_longVec, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- A sum against the coordinates of a basis vector picks one term. -/
theorem sum_mul_single (g : Fin n → Λ) (j : Fin n) :
    ∑ m, g m * (Pi.single j 1 : Fin n → Λ) m = g j := by
  rw [Finset.sum_eq_single j (fun m _ hm => by rw [Pi.single_eq_of_ne hm, mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one]

/-- In the coordinates `(γ, β)` the forms `F_k` are the differences of the family
`q ^ (-m) ((1 + t q) γ_m + (1 - q) L_m β)`. -/
theorem relF_basisMap (γ : Fin n → Λ) (β : {p : Fin n × Fin n // p.1 < p.2} → Λ) :
    relF q t n (basisMap q n (γ, β)) =
      diffMap n fun m => ((q ^ (-(m : ℤ)) : Λˣ) : Λ) *
        ((1 + t * q) * γ m + (1 - q) * pairMap t n β m) := by
  funext k
  rw [basisMap, LinearMap.coprod_apply, map_add, Fintype.linearCombination_apply,
    Fintype.linearCombination_apply, map_sum, map_sum, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply, diffMap_apply]
  simp only [map_smul, Pi.smul_apply, relF_shortVec, relF_longVec, smul_eq_mul]
  have hB : ∑ e : {p : Fin n × Fin n // p.1 < p.2}, β e * ((1 - q) *
      (((q ^ (-(e.1.2 : ℤ)) : Λˣ) : Λ) *
          ((if (e.1.2 : ℕ) = (k : ℕ) then 1 else 0) -
            (if (e.1.2 : ℕ) + 1 = (k : ℕ) then 1 else 0)) -
        t * ((q ^ (-(e.1.1 : ℤ)) : Λˣ) : Λ) *
          ((if (e.1.1 : ℕ) = (k : ℕ) then 1 else 0) -
            (if (e.1.1 : ℕ) + 1 = (k : ℕ) then 1 else 0)))) =
      ∑ m : Fin n, ((q ^ (-(m : ℤ)) : Λˣ) : Λ) * ((1 - q) * pairMap t n β m) *
        ((if (m : ℕ) = (k : ℕ) then 1 else 0) - (if (m : ℕ) + 1 = (k : ℕ) then 1 else 0)) := by
    simp only [pairMap_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h2 := sum_mul_single n (fun m : Fin n => ((q ^ (-(m : ℤ)) : Λˣ) : Λ) * ((1 - q) * β e) *
      ((if (m : ℕ) = (k : ℕ) then 1 else 0) - (if (m : ℕ) + 1 = (k : ℕ) then 1 else 0))) e.1.2
    have h1 := sum_mul_single n (fun m : Fin n => ((q ^ (-(m : ℤ)) : Λˣ) : Λ) * ((1 - q) * β e) *
      ((if (m : ℕ) = (k : ℕ) then 1 else 0) - (if (m : ℕ) + 1 = (k : ℕ) then 1 else 0))) e.1.1
    trans (((q ^ (-(e.1.2 : ℤ)) : Λˣ) : Λ) * ((1 - q) * β e) *
        ((if (e.1.2 : ℕ) = (k : ℕ) then 1 else 0) -
          (if (e.1.2 : ℕ) + 1 = (k : ℕ) then 1 else 0))) -
      t * (((q ^ (-(e.1.1 : ℤ)) : Λˣ) : Λ) * ((1 - q) * β e) *
        ((if (e.1.1 : ℕ) = (k : ℕ) then 1 else 0) -
          (if (e.1.1 : ℕ) + 1 = (k : ℕ) then 1 else 0)))
    · ring
    · rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
  rw [hB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The vector of a puncture is a value of `basisMap`. -/
theorem shortVec_mem_range (m : Fin n) :
    shortVec q n m ∈ LinearMap.range (basisMap q n) :=
  ⟨(Pi.single m 1, 0), by
    rw [basisMap, LinearMap.coprod_apply, Fintype.linearCombination_apply_single, one_smul,
      map_zero, add_zero]⟩

/-- The vector of a pair of punctures is a value of `basisMap`. -/
theorem longVec_mem_range (e : {p : Fin n × Fin n // p.1 < p.2}) :
    longVec q n e ∈ LinearMap.range (basisMap q n) :=
  ⟨(0, Pi.single e 1), by
    rw [basisMap, LinearMap.coprod_apply, Fintype.linearCombination_apply_single, one_smul,
      map_zero, zero_add]⟩

/-- Every vector `q ^ a e_{(a, b)}` is a combination of the vectors `shortVec` and `longVec`,
by induction on `b - a`. -/
theorem stripVec_mem_range (a b : ℕ) : stripVec q n a b ∈ LinearMap.range (basisMap q n) := by
  induction' hd : b - a using Nat.strong_induction_on with d ih generalizing a b
  by_cases h : a < b ∧ b < n + 1
  swap
  · rw [stripVec, dif_neg h]
    exact zero_mem _
  obtain ⟨hab, hb⟩ := h
  by_cases hb1 : b = a + 1
  · subst hb1
    have ha : a < n := by omega
    have e : stripVec q n a (a + 1) =
        ((q ^ (2 * (a : ℤ)) : Λˣ) : Λ) • shortVec q n ⟨a, ha⟩ := by
      rw [shortVec, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (shortVec_mem_range q n _)
  · have ha : a < b - 1 := by omega
    have hb' : b - 1 < n := by omega
    have hbb : b - 1 + 1 = b := by omega
    have e : stripVec q n a b = ((q ^ ((a : ℤ) + ((b - 1 : ℕ) : ℤ)) : Λˣ) : Λ) •
          longVec q n ⟨(⟨a, ha.trans hb'⟩, ⟨b - 1, hb'⟩), Fin.mk_lt_mk.2 ha⟩ +
        stripVec q n (a + 1) b + stripVec q n a (b - 1) - stripVec q n (a + 1) (b - 1) := by
      rw [longVec, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_smul]
      simp only [hbb]
      abel
    rw [e]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (longVec_mem_range q n _)) (ih _ ?_ _ _ rfl)) (ih _ ?_ _ _ rfl))
      (ih _ ?_ _ _ rfl)
    all_goals omega

/-- The vectors `shortVec m` and `longVec (i, j)` span the families indexed by the pairs of
strips. -/
theorem basisMap_surjective : Function.Surjective (basisMap q n) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← (Pi.basisFun Λ (StripPair n)).span_eq,
    Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  rw [Pi.basisFun_apply]
  have e : (Pi.single p 1 : StripPair n → Λ) =
      ((q ^ (-(p.1.1 : ℤ)) : Λˣ) : Λ) • stripVec q n p.1.1 p.1.2 := by
    rw [stripVec, dif_pos ⟨p.2, p.1.2.2⟩, ← Pi.single_smul, smul_eq_mul, ← Units.val_mul,
      ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  rw [e]
  exact Submodule.smul_mem _ _ (stripVec_mem_range q n _ _)

/-- The number of pairs `j < k` of indices below `n` is the binomial coefficient. -/
theorem card_pair (n : ℕ) : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (j k : Fin n) => j < k),
    Fintype.card_sigma]
  have h : ∀ j : Fin n, Fintype.card {k : Fin n // j < k} = n - 1 - j.val := fun j => by
    rw [Fintype.card_subtype, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id, Nat.choose_two_right]

/-- The vectors `shortVec m` and `longVec (i, j)` form a basis of the families indexed by the
pairs of strips. -/
theorem basisMap_bijective : Function.Bijective (basisMap q n) := by
  have hcard : Fintype.card (StripPair n) =
      Fintype.card (Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}) := by
    rw [Fintype.card_sum, Fintype.card_fin, card_pair, card_pair, Nat.choose_succ_succ',
      Nat.choose_one_right]
  let i : ((Fin n → Λ) × ({p : Fin n × Fin n // p.1 < p.2} → Λ)) ≃ₗ[Λ] (StripPair n → Λ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) {p : Fin n × Fin n // p.1 < p.2} Λ Λ).symm.trans
      (LinearEquiv.funCongrLeft Λ Λ (Fintype.equivOfCardEq hcard))
  exact OrzechProperty.bijective_of_surjective_of_injective i.toLinearMap (basisMap q n)
    i.injective (basisMap_surjective q n)

/-- In the coordinates `(γ, β)` of the basis `shortVec`, `longVec`, the lattice of the pairs of
strips is cut out by the conditions `1 - t ∣ γ_m` and `(1 + t q) γ_m + (1 - q) L_m β = 0`. -/
theorem basisMap_mem_stripLatticeOf_iff (γ : Fin n → Λ)
    (β : {p : Fin n × Fin n // p.1 < p.2} → Λ) :
    basisMap q n (γ, β) ∈ stripLatticeOf q t n ↔
      ∀ m, 1 - t ∣ γ m ∧ (1 + t * q) * γ m + (1 - q) * pairMap t n β m = 0 := by
  rw [mem_stripLatticeOf, relF_basisMap, relG_basisMap]
  have hF := diffMap_mem_iff n (⊥ : Ideal Λ) fun m => ((q ^ (-(m : ℤ)) : Λˣ) : Λ) *
    ((1 + t * q) * γ m + (1 - q) * pairMap t n β m)
  have hG := diffMap_mem_iff n (Ideal.span {1 - t}) fun m =>
    ((q ^ (-(2 * (m : ℤ))) : Λˣ) : Λ) * γ m
  simp only [Ideal.mem_bot, Ideal.mem_span_singleton, Units.mul_right_eq_zero,
    Units.dvd_mul_left] at hF hG
  constructor
  · rintro ⟨h1, h2⟩ m
    exact ⟨hG.1 h2 m, hF.1 (fun k => congrFun h1 k) m⟩
  · intro h
    exact ⟨funext fun k => hF.2 (fun m => (h m).2) k, hG.2 fun m => (h m).1⟩

/-- **The lattice of the pairs of strips is free on the pairs of punctures.**  Let `Λ` be a
domain, `q` and `t` units with `t ≠ 1` and `t q ≠ -1`, such that `q - 1` is not a zero divisor
modulo `(1 + t q) (1 - t)`.  Then the lattice of the pairs of strips is isomorphic to the free
module on the pairs `i < j` of punctures. -/
theorem nonempty_stripLatticeOf_equiv [IsDomain Λ] (ht : IsUnit t) (h1 : 1 - t ≠ 0)
    (h2 : 1 + t * q ≠ 0)
    (h3 : ∀ x, (1 + t * q) * (1 - t) ∣ (q - 1) * x → (1 + t * q) * (1 - t) ∣ x) :
    Nonempty (stripLatticeOf q t n ≃ₗ[Λ] ({p : Fin n × Fin n // p.1 < p.2} → Λ)) := by
  let Ψ := LinearEquiv.ofBijective (basisMap q n) (basisMap_bijective q n)
  have hmem : ∀ (γ : Fin n → Λ) (β : {p : Fin n × Fin n // p.1 < p.2} → Λ),
      (γ, β) ∈ (stripLatticeOf q t n).comap Ψ.toLinearMap ↔
        ∀ m, 1 - t ∣ γ m ∧ (1 + t * q) * γ m + (1 - q) * pairMap t n β m = 0 :=
    fun γ β => basisMap_mem_stripLatticeOf_iff q t n γ β
  have hmaps : ∀ x ∈ (stripLatticeOf q t n).comap Ψ.toLinearMap,
      LinearMap.snd Λ _ _ x ∈ dvdSubmodule t n ((1 + t * q) * (1 - t)) := by
    rintro ⟨γ, β⟩ hx
    rw [hmem] at hx
    rw [LinearMap.snd_apply, mem_dvdSubmodule]
    intro m
    obtain ⟨⟨c, hc⟩, h0⟩ := hx m
    rw [hc] at h0
    exact h3 _ ⟨c, by linear_combination (-1 : Λ) * h0⟩
  obtain ⟨e3⟩ := nonempty_equiv_dvdSubmodule t ht h1 h2 n
  refine ⟨(LinearEquiv.ofSubmodule' Ψ (stripLatticeOf q t n)).symm.trans
    ((LinearEquiv.ofBijective ((LinearMap.snd Λ _ _).restrict hmaps) ⟨?_, ?_⟩).trans e3.symm)⟩
  · rintro ⟨⟨γ, β⟩, hx⟩ ⟨⟨γ', β'⟩, hy⟩ hxy
    have hβ : β = β' := congrArg Subtype.val hxy
    subst hβ
    rw [hmem] at hx hy
    have hγ : γ = γ' := by
      funext m
      exact mul_left_cancel₀ h2 (by linear_combination (hx m).2 - (hy m).2)
    subst hγ
    rfl
  · rintro ⟨β, hβ⟩
    rw [mem_dvdSubmodule] at hβ
    choose c hc using hβ
    refine ⟨⟨((((q : Λ) - 1) * (1 - t)) • c, β), ?_⟩, rfl⟩
    rw [hmem]
    intro m
    refine ⟨⟨(q - 1) * c m, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, hc m]
      ring

end StripForms

section Laurent

open MonoidAlgebra

/-- In a commutative ring, `a - b` divides `a ^ k - b ^ k` for units `a`, `b` and every integer
`k`. -/
theorem sub_dvd_zpow_sub_zpow {R : Type*} [CommRing R] (a b : Rˣ) (k : ℤ) :
    (a : R) - b ∣ ((a ^ k : Rˣ) : R) - ((b ^ k : Rˣ) : R) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact sub_dvd_pow_sub_pow _ _ m
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have e : (((a ^ m)⁻¹ : Rˣ) : R) - (((b ^ m)⁻¹ : Rˣ) : R) =
        (((a ^ m)⁻¹ : Rˣ) : R) * (((b ^ m)⁻¹ : Rˣ) : R) * ((b : R) ^ m - (a : R) ^ m) := by
      have ha : (((a ^ m)⁻¹ : Rˣ) : R) * (a : R) ^ m = 1 := by
        rw [← Units.val_pow_eq_pow_val, Units.inv_mul]
      have hb : (((b ^ m)⁻¹ : Rˣ) : R) * (b : R) ^ m = 1 := by
        rw [← Units.val_pow_eq_pow_val, Units.inv_mul]
      linear_combination (-(((a ^ m)⁻¹ : Rˣ) : R)) * hb + (((b ^ m)⁻¹ : Rˣ) : R) * ha
    rw [e]
    exact Dvd.dvd.mul_left ((dvd_sub_comm).1 (sub_dvd_pow_sub_pow _ _ m)) _

/-- The group elements as units of the group ring. -/
noncomputable def ofUnits :
    Multiplicative (ℤ × ℤ) →* (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))ˣ :=
  (Units.map (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)))).comp toUnits.toMonoidHom

/-- The unit of a group element is that group element of the group ring. -/
theorem val_ofUnits (g : Multiplicative (ℤ × ℤ)) :
    (ofUnits g : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) = MonoidAlgebra.of ℤ _ g :=
  rfl

/-- Every group element is the monomial `q ^ a t ^ b`. -/
theorem ofUnits_eq (g : Multiplicative (ℤ × ℤ)) :
    ofUnits g = ofUnits (Multiplicative.ofAdd (1, 0)) ^ (Multiplicative.toAdd g).1 *
      ofUnits (Multiplicative.ofAdd (0, 1)) ^ (Multiplicative.toAdd g).2 := by
  rw [← map_zpow ofUnits, ← map_zpow ofUnits, ← map_mul ofUnits]
  congr 1
  rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  apply Multiplicative.toAdd.injective
  simp

/-- The monoid homomorphism `q ^ a t ^ b ↦ q ^ a e ^ b` into the group ring, for a unit `e`. -/
noncomputable def monomialHom (e : (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))ˣ) :
    Multiplicative (ℤ × ℤ) →* MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  (Units.coeHom (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))).comp
    { toFun := fun g => ofUnits (Multiplicative.ofAdd (1, 0)) ^ (Multiplicative.toAdd g).1 *
        e ^ (Multiplicative.toAdd g).2
      map_one' := by simp
      map_mul' := fun g h => by simp [zpow_add, mul_mul_mul_comm] }

/-- The ring endomorphism of the group ring that fixes `q` and sends `t` to the unit `e`. -/
noncomputable def substHom (e : (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))ˣ) :
    MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →ₐ[ℤ] MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (Multiplicative (ℤ × ℤ))
    (monomialHom e)

/-- The substitution `t ↦ e` on a group element. -/
theorem substHom_of (e : (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))ˣ)
    (g : Multiplicative (ℤ × ℤ)) :
    substHom e (MonoidAlgebra.of ℤ _ g) =
      ↑(ofUnits (Multiplicative.ofAdd (1, 0)) ^ (Multiplicative.toAdd g).1 *
        e ^ (Multiplicative.toAdd g).2) := by
  rw [substHom, MonoidAlgebra.lift_of]
  rfl

/-- The substitution `t ↦ e` fixes `q`. -/
theorem substHom_q (e : (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))ˣ) :
    substHom e (monomial 1 0) = monomial 1 0 := by
  unfold monomial
  rw [substHom_of]
  simp [val_ofUnits]

/-- The substitution `t ↦ e` sends `t` to `e`. -/
theorem substHom_t (e : (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))ˣ) :
    substHom e (monomial 0 1) = e := by
  unfold monomial
  rw [substHom_of]
  simp

/-- Every element of the group ring is congruent modulo `t - e` to its image under the
substitution `t ↦ e`. -/
theorem sub_dvd_sub_substHom (e : (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))ˣ)
    (x : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    monomial 0 1 - e ∣ x - substHom e x := by
  unfold monomial
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [substHom_of, ← val_ofUnits g, ofUnits_eq g, Units.val_mul, Units.val_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (sub_dvd_zpow_sub_zpow _ e _) _
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hx hy
  | smul r x hx =>
    rw [map_smul, ← smul_sub]
    exact dvd_smul_of_dvd r hx

/-- In the group ring, `q ≠ 1`. -/
theorem monomial_one_zero_sub_one_ne_zero : monomial 1 0 - 1 ≠ 0 := by
  intro h
  have h' : MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) =
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) 1 := by
    rw [map_one]
    exact sub_eq_zero.1 h
  have h'' := congrArg Multiplicative.toAdd (MonoidAlgebra.of_injective h')
  simp at h''

/-- In the group ring, `t ≠ 1`. -/
theorem one_sub_monomial_zero_one_ne_zero : 1 - monomial 0 1 ≠ 0 := by
  intro h
  have h' : MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) =
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) 1 := by
    rw [map_one]
    exact (sub_eq_zero.1 h).symm
  have h'' := congrArg Multiplicative.toAdd (MonoidAlgebra.of_injective h')
  simp at h''

/-- In the group ring, `q t ≠ -1`. -/
theorem one_add_monomial_mul_monomial_ne_zero : 1 + monomial 1 0 * monomial 0 1 ≠ 0 := by
  intro h
  unfold monomial at h
  have h' := congrArg
    (MonoidAlgebra.lift ℤ ℤ (Multiplicative (ℤ × ℤ)) (1 : Multiplicative (ℤ × ℤ) →* ℤ)) h
  rw [map_add, map_mul, map_one, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, map_zero] at h'
  norm_num at h'

/-- If `e` is a unit of the group ring fixed by the substitution `t ↦ e`, then `q - 1` is not a
zero divisor modulo `t - e`. -/
theorem sub_dvd_of_sub_dvd_mul (e : (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))ˣ)
    (he : substHom e e = e) (x : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (h : monomial 0 1 - e ∣ (monomial 1 0 - 1) * x) : monomial 0 1 - e ∣ x := by
  obtain ⟨y, hy⟩ := h
  have h0 := congrArg (substHom e) hy
  rw [map_mul, map_mul, map_sub, map_sub, map_one, substHom_q, substHom_t, he, sub_self,
    zero_mul] at h0
  have hx : substHom e x = 0 :=
    (mul_eq_zero.1 h0).resolve_left monomial_one_zero_sub_one_ne_zero
  have h1 := sub_dvd_sub_substHom e x
  rwa [hx, sub_zero] at h1

/-- In the ring of Laurent polynomials in `q` and `t`, the element `q - 1` is not a zero divisor
modulo `(1 + q t) (1 - t)`. -/
theorem dvd_of_dvd_mul (x : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (h : (1 + monomial 1 0 * monomial 0 1) * (1 - monomial 0 1) ∣ (monomial 1 0 - 1) * x) :
    (1 + monomial 1 0 * monomial 0 1) * (1 - monomial 0 1) ∣ x := by
  -- first `1 - t`
  have hA : 1 - monomial 0 1 ∣ x := by
    have h' : monomial 0 1 - ((1 : (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))ˣ) :
        MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) ∣ (monomial 1 0 - 1) * x := by
      rw [Units.val_one, ← neg_dvd, neg_sub]
      exact dvd_of_mul_left_dvd h
    have h'' := sub_dvd_of_sub_dvd_mul 1 (by rw [Units.val_one, map_one]) x h'
    rwa [Units.val_one, ← neg_dvd, neg_sub] at h''
  obtain ⟨x', rfl⟩ := hA
  -- then `1 + q t = q (t + q⁻¹)`
  have hqq : (ofUnits (Multiplicative.ofAdd (1, 0)) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) =
      monomial 1 0 := rfl
  have hfac : 1 + monomial 1 0 * monomial 0 1 = ↑(ofUnits (Multiplicative.ofAdd (1, 0))) *
      (monomial 0 1 - ↑(-(ofUnits (Multiplicative.ofAdd (1, 0)))⁻¹)) := by
    rw [Units.val_neg, sub_neg_eq_add, mul_add, Units.mul_inv, hqq]
    ring
  have he : substHom (-(ofUnits (Multiplicative.ofAdd (1, 0)))⁻¹)
      ↑(-(ofUnits (Multiplicative.ofAdd (1, 0)))⁻¹) =
        ↑(-(ofUnits (Multiplicative.ofAdd (1, 0)))⁻¹) := by
    have hinv : (↑(ofUnits (Multiplicative.ofAdd (1, 0)))⁻¹ :
        MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) =
          MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (1, 0))⁻¹ := by
      rw [← map_inv ofUnits, val_ofUnits]
    rw [Units.val_neg, map_neg, neg_inj, hinv, substHom_of, ← hinv]
    simp
  have hB : 1 + monomial 1 0 * monomial 0 1 ∣ (monomial 1 0 - 1) * x' := by
    rw [← mul_dvd_mul_iff_right one_sub_monomial_zero_one_ne_zero]
    convert h using 1
    ring
  rw [hfac, Units.mul_left_dvd] at hB
  have hB' := sub_dvd_of_sub_dvd_mul _ he x' hB
  rw [← Units.mul_left_dvd (u := ofUnits (Multiplicative.ofAdd (1, 0))), ← hfac] at hB'
  rw [mul_comm (1 - monomial 0 1) x']
  exact mul_dvd_mul_right hB' _

/-- The monomial `q ^ a t ^ m` as a product of powers of the units `q` and `t`. -/
theorem monomial_eq (a m : ℤ) :
    monomial a m = ↑(ofUnits (Multiplicative.ofAdd (1, 0)) ^ a) *
      ↑(ofUnits (Multiplicative.ofAdd (0, 1)) ^ m) := by
  rw [← Units.val_mul, monomial, ← val_ofUnits, ofUnits_eq (Multiplicative.ofAdd (a, m))]
  rfl

/-- The monomial `q ^ a t` as the product of `t` and of a power of the unit `q`. -/
theorem monomial_one_eq (a : ℤ) :
    monomial a 1 = monomial 0 1 * ↑(ofUnits (Multiplicative.ofAdd (1, 0)) ^ a) := by
  rw [monomial_eq a 1, monomial_eq 0 1, zpow_zero, Units.val_one, one_mul, mul_comm]

/-- The monomial `q ^ a` as a power of the unit `q`. -/
theorem monomial_zero_eq (a : ℤ) :
    monomial a 0 = ↑(ofUnits (Multiplicative.ofAdd (1, 0)) ^ a) := by
  rw [monomial_eq a 0, zpow_zero, Units.val_one, mul_one]

/-- A sum over the pairs of strips as a double sum over the strips. -/
theorem sum_stripPair {n : ℕ} (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (c : Fin (n + 1) → Fin (n + 1) → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    ∑ p : StripPair n, x p * c p.1.1 p.1.2 = ∑ a, ∑ b, c a b * StripPair.extend x a b := by
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter_of_ne (p := fun ab : Fin (n + 1) × Fin (n + 1) => ab.1 < ab.2)
    (fun ab _ hab => by
      by_contra hlt
      exact hab (by rw [StripPair.extend, dif_neg hlt, mul_zero]))]
  rw [Finset.sum_subtype (p := fun ab : Fin (n + 1) × Fin (n + 1) => ab.1 < ab.2)
    (Finset.univ.filter fun ab : Fin (n + 1) × Fin (n + 1) => ab.1 < ab.2)
    (fun ab => by simp) (fun ab => c ab.1 ab.2 * StripPair.extend x ab.1 ab.2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [StripPair.extend, dif_pos p.2, mul_comm]

/-- A sum over the pairs of strips of the terms of the two linear forms of the strip `k`, as a
sum over the strips. -/
theorem sum_stripPair_single {n : ℕ}
    (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (A : Fin (n + 1) → Fin (n + 1) → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (k : Fin (n + 1)) :
    ∑ p : StripPair n, x p * (A p.1.1 p.1.2 *
        ((Pi.single p.1.1 1 : Fin (n + 1) → _) k - (Pi.single p.1.2 1 : Fin (n + 1) → _) k)) =
      ∑ l, (A k l * StripPair.extend x k l - A l k * StripPair.extend x l k) := by
  rw [sum_stripPair x fun a b => A a b *
    ((Pi.single a 1 : Fin (n + 1) → _) k - (Pi.single b 1 : Fin (n + 1) → _) k)]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single k (fun a _ ha => Finset.sum_eq_zero fun b _ => by
      rw [Pi.single_eq_of_ne (Ne.symm ha), mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ k) h)]
    exact Finset.sum_congr rfl fun b _ => by rw [Pi.single_eq_same, mul_one]
  · rw [Finset.sum_comm, Finset.sum_eq_single k (fun b _ hb => Finset.sum_eq_zero fun a _ => by
      rw [Pi.single_eq_of_ne (Ne.symm hb), mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ k) h)]
    exact Finset.sum_congr rfl fun a _ => by rw [Pi.single_eq_same, mul_one]

/-- The form `F_k` of `Braid.Leray.stripRelF` is the form `relF` of the units `q` and `t` of the
ring of Laurent polynomials. -/
theorem stripRelF_eq {n : ℕ} (k : Fin (n + 1))
    (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    stripRelF k x = relF (ofUnits (Multiplicative.ofAdd (1, 0))) (monomial 0 1) n x k := by
  rw [relF, Fintype.linearCombination_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [sum_stripPair_single x (fun a b => 1 + monomial 0 1 *
    ↑(ofUnits (Multiplicative.ofAdd (1, 0)) ^ ((b : ℤ) - (a : ℤ)))) k, stripRelF]
  exact Finset.sum_congr rfl fun l _ => by
    rw [monomial_one_eq ((l : ℤ) - (k : ℤ)), monomial_one_eq ((k : ℤ) - (l : ℤ))]

/-- The form `G_k` of `Braid.Leray.stripRelG` is the form `relG` of the unit `q` of the ring of
Laurent polynomials. -/
theorem stripRelG_eq {n : ℕ} (k : Fin (n + 1))
    (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    stripRelG k x = relG (ofUnits (Multiplicative.ofAdd (1, 0))) n x k := by
  rw [relG, Fintype.linearCombination_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [sum_stripPair_single x (fun a _ =>
    ↑(ofUnits (Multiplicative.ofAdd (1, 0)) ^ (-(a : ℤ)))) k, stripRelG]
  exact Finset.sum_congr rfl fun l _ => by rw [monomial_zero_eq, monomial_zero_eq]

/-- The lattice of the pairs of strips is the lattice `stripLatticeOf` of the units `q` and `t`
of the ring of Laurent polynomials. -/
theorem stripLattice_eq (n : ℕ) :
    stripLattice n = stripLatticeOf (ofUnits (Multiplicative.ofAdd (1, 0))) (monomial 0 1) n := by
  ext x
  rw [mem_stripLattice, mem_stripLatticeOf]
  simp only [stripRelF_eq, stripRelG_eq, Ideal.mem_span_singleton]
  constructor
  · intro h
    exact ⟨funext fun k => (h k).1, fun k => (h k).2⟩
  · rintro ⟨h1, h2⟩ k
    exact ⟨congrFun h1 k, h2 k⟩

/-- **The lattice of the pairs of strips is free of rank `n (n - 1) / 2`** over the ring of
Laurent polynomials in `q` and `t` with integer coefficients. -/
theorem nonempty_linearEquiv_stripLattice (n : ℕ) :
    Nonempty ((Fin (n.choose 2) → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
      ≃ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] stripLattice n) := by
  have h3 : ∀ x : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)),
      (1 + monomial 0 1 * ↑(ofUnits (Multiplicative.ofAdd (1, 0)))) * (1 - monomial 0 1) ∣
        (↑(ofUnits (Multiplicative.ofAdd (1, 0))) - 1) * x →
      (1 + monomial 0 1 * ↑(ofUnits (Multiplicative.ofAdd (1, 0)))) * (1 - monomial 0 1) ∣ x :=
    fun x hx => by
      rw [mul_comm (monomial 0 1)] at hx ⊢
      exact dvd_of_dvd_mul x hx
  have h2 : 1 + monomial 0 1 * ↑(ofUnits (Multiplicative.ofAdd (1, 0))) ≠ 0 := by
    rw [mul_comm]
    exact one_add_monomial_mul_monomial_ne_zero
  obtain ⟨e⟩ := nonempty_stripLatticeOf_equiv (ofUnits (Multiplicative.ofAdd (1, 0)))
    (monomial 0 1) n (ofUnits (Multiplicative.ofAdd (0, 1))).isUnit
    one_sub_monomial_zero_one_ne_zero h2 h3
  rw [stripLattice_eq]
  exact ⟨(LinearEquiv.funCongrLeft _ _ (Fintype.equivFinOfCardEq (card_pair n))).trans e.symm⟩

end Laurent

end Leray

end Braid
