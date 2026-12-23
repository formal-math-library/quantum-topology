import Canon.RepresentationTheory.Modular.SpringerFiber
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

namespace LieSubalgebra

attribute [local instance] LieRing.ofAssociativeRing

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The nilpotent cone `𝒩 ⊆ 𝔤` of a linear Lie algebra `𝔤 ⊆ A` (for `A = 𝔤𝔩(V)` and `𝔤` the Lie
algebra of `G ⊆ GL(V)`): the elements of `𝔤` that are nilpotent in `A`. It is stable under
scaling and under conjugation by units of `A` normalising `𝔤` (the `ℂ^× × G^∨`-action).
See more: Ginzburg, *Perverse sheaves on a loop group and Langlands' duality*, §1.10, unnumbered
  (p. 21, prose, preceding Proposition 1.10.4).
Catalogue: rt-con-nilpotent-cone. -/
def nilpotentCone (𝔤 : LieSubalgebra K A) : Set A :=
  {x | x ∈ 𝔤 ∧ IsNilpotent x}

end LieSubalgebra

namespace LieAlgebra

variable (K : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- `𝔤² = ⊕_{i ≥ 2} 𝔤_i`, for the grading `𝔤_i = ker(ad z − i)` of the grading element `z` (the
differential of the cocharacter attached to the nilpotent `n ∈ 𝔤_2`).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §D.2.4,
  unnumbered, p. 296.
Catalogue: rt-con-vector-bundle-partial-flag-variety-associated-nilpotent-orbi. -/
def gradedAtLeastTwo [CharZero K] (z : L) : Submodule K L :=
  ⨆ n : ℕ, Module.End.eigenspace (ad K L z) ((n : K) + 2)

end LieAlgebra

namespace FlagVariety

variable {G 𝔤 : Type*} [Group G] [MulAction G 𝔤]

/-- The Springer resolution `Ñ = {(gB, x) : x ∈ 𝒩, x ∈ Ad(g)𝔟}`: a nilpotent element together
with a Borel subalgebra containing it; the preimage `p⁻¹(𝒩)` in the Grothendieck–Springer
resolution `𝔤̃`. Here `𝒩` is the nilpotent cone (`LieSubalgebra.nilpotentCone`).
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §10.4.1, unnumbered, p. 341.
Catalogue: rt-con-nilpotent-cone-springer-resolution. -/
def springerResolution (B : Subgroup G) (𝔟 𝒩 : Set 𝔤) : Set (FlagVariety B × 𝔤) :=
  {q | q ∈ grothendieckResolution B 𝔟 ∧ q.2 ∈ 𝒩}

variable (K : Type*) {L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [MulAction G L]

/-- The total space `Õ` of the `G`-bundle over `Y = G/P` with fibre `𝔤²` over the base point:
the pairs `(gP, x)` with `x ∈ Ad(g)𝔤²`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §D.2.4,
  unnumbered, p. 296.
Catalogue: rt-con-vector-bundle-partial-flag-variety-associated-nilpotent-orbi. -/
def orbitBundle (P : Subgroup G) (z : L) : Set (FlagVariety P × L) :=
  grothendieckResolution P (LieAlgebra.gradedAtLeastTwo K z : Set L)

/-- The open `Õ° ⊆ Õ` whose fibre over the base point is the open orbit `𝔤²° = P·n ⊆ 𝔤²`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §D.2.4,
  unnumbered, p. 296.
Catalogue: rt-con-vector-bundle-partial-flag-variety-associated-nilpotent-orbi. -/
def orbitBundleOpen (P : Subgroup G) (z n : L) : Set (FlagVariety P × L) :=
  {q | q ∈ orbitBundle K P z ∧ q.2 ∈ subalgebraAt (MulAction.orbit P n) q.1}

variable {K} in
/-- The map (D.3) `Õ° → O = G·n`, the restriction of the projection `Õ → 𝔤`, `(gP, x) ↦ x`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §D.2.4,
  unnumbered, p. 296.
Catalogue: rt-con-vector-bundle-partial-flag-variety-associated-nilpotent-orbi. -/
def orbitBundleMap {P : Subgroup G} {z n : L} :
    orbitBundleOpen K P z n → MulAction.orbit G n := fun q =>
  ⟨q.1.2, by
    obtain ⟨g, -, p, hp⟩ := q.2.2
    change p • n = g⁻¹ • q.1.2 at hp
    exact ⟨g * p, show (g * p) • n = q.1.2 by
      rw [mul_smul, ← Subgroup.smul_def, hp, smul_inv_smul]⟩⟩

end FlagVariety

/-- A point `(a, v)` of `𝔸¹ × (E − 0)`, `E = K^ι`, the chart of the weighted blow-up for the
weights `d` (on which `𝔾_m` acts anti-diagonally).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §19.4.4,
  unnumbered, p. 200.
Catalogue: rt-con-weighted-blow-up-point. -/
@[ext]
structure WeightedBlowUpChart (K : Type*) {ι : Type*} [Field K] (d : ι → ℕ+) where
  /-- The coordinate `a ∈ 𝔸¹`. -/
  coord : K
  /-- The vector `v ∈ E − 0`. -/
  vec : ι → K
  /-- The vector `v` is nonzero: the chart is `𝔸¹ × (E − 0)`. -/
  vec_ne_zero : vec ≠ 0

namespace WeightedBlowUpChart

variable {K ι : Type*} [Field K] {d : ι → ℕ+}

/-- The anti-diagonal action `t • (a, v) = (t⁻¹a, (t^{d_i} v_i)_i)` of `𝔾_m` on `𝔸¹ × (E − 0)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §19.4.4,
  unnumbered, p. 200.
Catalogue: rt-con-weighted-blow-up-point. -/
instance : MulAction Kˣ (WeightedBlowUpChart K d) where
  smul t x := ⟨(t⁻¹ : Kˣ) * x.coord, fun i => (t : K) ^ (d i : ℕ) * x.vec i, fun h =>
    x.vec_ne_zero (funext fun i => by
      simpa only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', Units.ne_zero, false_and,
        false_or] using congrFun h i)⟩
  one_smul x := WeightedBlowUpChart.ext (by
    change ((1⁻¹ : Kˣ) : K) * x.coord = x.coord
    simp only [inv_one, Units.val_one, one_mul]) (funext fun i => by
    change ((1 : Kˣ) : K) ^ (d i : ℕ) * x.vec i = x.vec i
    simp only [Units.val_one, one_pow, one_mul])
  mul_smul s t x := WeightedBlowUpChart.ext (by
    change (((s * t)⁻¹ : Kˣ) : K) * x.coord = ((s⁻¹ : Kˣ) : K) * (((t⁻¹ : Kˣ) : K) * x.coord)
    simp only [mul_inv_rev, Units.val_mul]; ring) (funext fun i => by
    change ((s * t : Kˣ) : K) ^ (d i : ℕ) * x.vec i =
      (s : K) ^ (d i : ℕ) * ((t : K) ^ (d i : ℕ) * x.vec i)
    rw [Units.val_mul, mul_pow, mul_assoc])

end WeightedBlowUpChart

/-- The stacky weighted blow-up `Tot(E)~_d = (𝔸¹ × (Tot(E) − 0))/𝔾_m` of `E = K^ι` at `0`, by its
groupoid of `K`-points: the action groupoid of the anti-diagonal action (a morphism
`(a, v) → (a', v')` is a `t` with `t • (a, v) = (a', v')`). For `d = (1, …, 1)` it is the blow-up.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §19.4.4,
  unnumbered, p. 200.
Catalogue: rt-con-weighted-blow-up-point. -/
abbrev WeightedBlowUp (K : Type*) {ι : Type*} [Field K] (d : ι → ℕ+) : Type _ :=
  CategoryTheory.ActionCategory Kˣ (WeightedBlowUpChart K d)

namespace WeightedBlowUp

variable {K ι : Type*} [Field K] {d : ι → ℕ+}

/-- The map `p : Tot(E)~_d → Tot(E)` on points, `(a, v) ↦ a · v = (a^{d_i} v_i)_i`, induced by the
`𝔸¹`-action on `Tot(E)`; it is constant on isomorphism classes.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §19.4.4,
  unnumbered, p. 200.
Catalogue: rt-con-weighted-blow-up-point. -/
def toTot (x : WeightedBlowUp K d) : ι → K :=
  fun i => x.back.coord ^ (d i : ℕ) * x.back.vec i

variable (K d) in
/-- The weighted projective space `P(E)_d = (Tot(E) − 0)/𝔾_m`, as the closed substack `{a = 0}` of
`Tot(E)~_d` (the full subgroupoid on the points with `a = 0`; its zero section).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §19.4.4,
  unnumbered, p. 200.
Catalogue: rt-con-weighted-blow-up-point. -/
abbrev ProjectiveZeroSection : Type _ :=
  CategoryTheory.ObjectProperty.FullSubcategory fun x : WeightedBlowUp K d => x.back.coord = 0

variable (K d) in
/-- The projection `q : Tot(E)~_d → P(E)_d`, `(a, v) ↦ (0, v)` on points and `t ↦ t` on
isomorphisms: it makes `Tot(E)~_d` a line bundle over `P(E)_d`, with zero section `P(E)_d`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §19.4.4,
  unnumbered, p. 200.
Catalogue: rt-con-weighted-blow-up-point. -/
def proj : CategoryTheory.Functor (WeightedBlowUp K d) (ProjectiveZeroSection K d) where
  obj x := ⟨CategoryTheory.ActionCategory.objEquiv Kˣ _ ⟨0, x.back.vec, x.back.vec_ne_zero⟩, rfl⟩
  map f := CategoryTheory.ObjectProperty.homMk ⟨f.1, by
    refine WeightedBlowUpChart.ext ?_ ?_
    exacts [mul_zero _, (congrArg WeightedBlowUpChart.vec f.2 :)]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (K d) in
/-- The open complement `Tot(E)~_d − P(E)_d` of the zero section: the full subgroupoid on the
points with `a ≠ 0`. By (19.6), `p` identifies it with `Tot(E) − 0`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §19.4.4,
  unnumbered, p. 200.
Catalogue: rt-con-weighted-blow-up-point. -/
abbrev OpenComplement : Type _ :=
  CategoryTheory.ObjectProperty.FullSubcategory fun x : WeightedBlowUp K d => x.back.coord ≠ 0

variable (K d) in
/-- The open embedding `j̃ : Tot(E)~_d − P(E)_d ↪ Tot(E)~_d`, the inclusion of the full subgroupoid.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
  restricted variation and geometric Langlands theory with nilpotent singular support*, §19.4.4,
  unnumbered, p. 200.
Catalogue: rt-con-weighted-blow-up-point. -/
def OpenComplement.inclusion : CategoryTheory.Functor (OpenComplement K d) (WeightedBlowUp K d) :=
  CategoryTheory.ObjectProperty.ι _

end WeightedBlowUp
