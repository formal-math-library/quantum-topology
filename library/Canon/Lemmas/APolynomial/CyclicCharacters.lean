/-
Characters of a group isomorphic to the infinite cyclic group: the character variety is
irreducible, and the characters restricted to a generator and the unit lift to a line.
-/
import Canon.Lemmas.APolynomial.Examples
import Canon.Lemmas.CharacterVariety.Cyclic

/-!
# Characters of an infinite cyclic group and their lift

For a group `G` with an isomorphism `e` to the infinite cyclic group and an element `m` that `e`
sends to the generator:

* `CharacterVariety.characterSetRestrict`: restriction of characters along a homomorphism;
* `CharacterVariety.irreducibleComponents_of_mulEquiv_int`: the set of characters of `G` is
  irreducible, so it is its only irreducible component;
* `APolynomial.diagRep`, `APolynomial.trace_diagRep`: the diagonal representations of a group
  over the infinite cyclic group, and their traces;
* `APolynomial.setOf_forall_traceFunction_eq_of_mulEquiv_int`: the pairs `(λ, μ)` of nonzero
  numbers for which some character `χ` of `G` has
  `χ (m ^ p * 1 ^ q) = μ ^ p * λ ^ q + (μ ^ p * λ ^ q)⁻¹` for all integers `p` and `q` form the
  line `λ = 1` without its point on the axis `μ = 0`;
* `APolynomial.exists_traceFunction_ne_of_mulEquiv_int`: two characters of `G` differ at `m`.
-/

namespace CharacterVariety

variable {G H : Type*} [Group G] [Group H]

/-- The restriction of characters along a homomorphism of groups `f : G →* H`: a character of
`H` is sent to its composite with `f`, a character of `G`. -/
def characterSetRestrict (f : G →* H) (χ : characterSet H) : characterSet G :=
  ⟨χ.1 ∘ f, by
    obtain ⟨_, ρ, rfl⟩ := χ
    exact ⟨ρ.comp f, rfl⟩⟩

/-- The value of a restricted character. -/
theorem characterSetRestrict_apply (f : G →* H) (χ : characterSet H) (g : G) :
    (characterSetRestrict f χ).1 g = χ.1 (f g) :=
  rfl

/-- Restriction along an isomorphism of groups is a bijection between the sets of characters. -/
theorem characterSetRestrict_mulEquiv_bijective (e : G ≃* H) :
    Function.Bijective (characterSetRestrict e.toMonoidHom) := by
  constructor
  · intro χ ψ h
    apply Subtype.ext
    funext g
    have := congrArg (fun χ : characterSet G => χ.1 (e.symm g)) h
    simpa [characterSetRestrict_apply] using this
  · intro χ
    refine ⟨characterSetRestrict e.symm.toMonoidHom χ, Subtype.ext (funext fun g => ?_)⟩
    simp [characterSetRestrict_apply]

/-- A regular function on the characters of `G`, composed with the restriction along a
homomorphism `f : G →* H`, is a regular function on the characters of `H`. -/
theorem comp_characterSetRestrict_mem (f : G →* H) (a : characterCoordinateRing G) :
    (a : characterSet G → ℂ) ∘ characterSetRestrict f ∈ characterCoordinateRing H := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨g, rfl⟩ := ha
    exact Algebra.subset_adjoin ⟨f g, rfl⟩
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add a b _ _ iha ihb => exact Subalgebra.add_mem _ iha ihb
  | mul a b _ _ iha ihb => exact Subalgebra.mul_mem _ iha ihb

/-- The set of characters of a group isomorphic to the infinite cyclic group is irreducible for
the Zariski topology. -/
theorem isIrreducible_univ_of_mulEquiv_int (e : G ≃* Multiplicative ℤ) :
    @IsIrreducible (characterSet G) (AlgebraicSet.zariskiTopology (characterCoordinateRing G))
      Set.univ := by
  have hbij := characterSetRestrict_mulEquiv_bijective e
  apply AlgebraicSet.isIrreducible_of_infinite
  · have h1 : Infinite (characterSet (Multiplicative ℤ)) :=
      Set.infinite_univ_iff.1 Cyclic.infinite_univ
    have : Infinite (characterSet G) := Infinite.of_injective _ hbij.1
    exact Set.infinite_univ
  · intro a ha
    set a' : characterCoordinateRing (Multiplicative ℤ) :=
      ⟨_, comp_characterSetRestrict_mem e.toMonoidHom a⟩ with ha'
    have hne : a' ≠ 0 := by
      intro h0
      apply ha
      intro χ _
      obtain ⟨ψ, rfl⟩ := hbij.2 χ
      exact congrArg (fun b : characterCoordinateRing (Multiplicative ℤ) =>
        (b : characterSet (Multiplicative ℤ) → ℂ) ψ) h0
    refine ((Cyclic.finite_zeroLocus_of_ne_zero a' hne).image
      (characterSetRestrict e.toMonoidHom)).subset ?_
    rintro χ ⟨-, hχ⟩
    obtain ⟨ψ, rfl⟩ := hbij.2 χ
    refine ⟨ψ, fun b hb => ?_, rfl⟩
    rw [Set.mem_singleton_iff.1 hb]
    exact hχ a (Set.mem_singleton a)

/-- An algebraic set that is irreducible has itself as its only irreducible component. -/
theorem _root_.AlgebraicSet.irreducibleComponents_eq_of_isIrreducible_univ {k V : Type*}
    [Field k] {A : Subalgebra k (V → k)}
    (h : @IsIrreducible V (AlgebraicSet.zariskiTopology A) Set.univ) :
    AlgebraicSet.irreducibleComponents A = {Set.univ} := by
  ext C
  rw [Set.mem_singleton_iff]
  constructor
  · intro hC
    exact Set.eq_univ_of_univ_subset (hC.2 h (Set.subset_univ C))
  · rintro rfl
    exact ⟨h, fun D _ _ => Set.subset_univ D⟩

/-- The set of characters of a group isomorphic to the infinite cyclic group is its only
irreducible component. -/
theorem irreducibleComponents_of_mulEquiv_int (e : G ≃* Multiplicative ℤ) :
    AlgebraicSet.irreducibleComponents (characterCoordinateRing G) = {Set.univ} :=
  AlgebraicSet.irreducibleComponents_eq_of_isIrreducible_univ
    (isIrreducible_univ_of_mulEquiv_int e)

end CharacterVariety

namespace APolynomial

open CharacterVariety SL2Triangular

variable {G : Type*} [Group G]

/-- The representation of a group `G` with a homomorphism `e` to the infinite cyclic group that
sends `g` to the diagonal matrix with entries `u ^ n` and `u ^ (-n)`, where `n` is the integer
`e g`. -/
noncomputable def diagRep (e : G →* Multiplicative ℤ) (u : ℂˣ) :
    G →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  (diag.comp (zpowersHom ℂˣ u)).comp e

/-- The trace of the diagonal representation at an element that `e` sends to `n`. -/
theorem trace_diagRep (e : G →* Multiplicative ℤ) (u : ℂˣ) {g : G} {n : ℤ}
    (hg : e g = Multiplicative.ofAdd n) :
    Matrix.trace (diagRep e u g).1 = (u : ℂ) ^ n + ((u : ℂ) ^ n)⁻¹ := by
  have h : diagRep e u g = diag (u ^ n) := by
    simp [diagRep, hg]
  rw [h, Matrix.trace_fin_two]
  show diagMat (u ^ n) 0 0 + diagMat (u ^ n) 1 1 = _
  rw [diagMat_apply_zero_zero, diagMat_apply_one_one]
  simp

/-- For a group with an isomorphism to the infinite cyclic group that sends `m` to the generator,
the points `v` of the plane with nonzero coordinates for which some character `χ` has
`χ (m ^ p * 1 ^ q) = v 1 ^ p * v 0 ^ q + (v 1 ^ p * v 0 ^ q)⁻¹` for all integers `p` and `q` form
the line `v 0 = 1` without its point on the axis `v 1 = 0`. -/
theorem setOf_forall_traceFunction_eq_of_mulEquiv_int (e : G ≃* Multiplicative ℤ) {m : G}
    (hm : e m = Multiplicative.ofAdd 1) :
    {v : Fin 2 → ℂ | v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ ∃ χ ∈ (Set.univ : Set (characterSet G)), ∀ p q : ℤ,
      traceFunction (m ^ p * (1 : G) ^ q) χ = v 1 ^ p * v 0 ^ q + (v 1 ^ p * v 0 ^ q)⁻¹} =
      {v | v 0 = 1 ∧ v 1 ≠ 0} := by
  ext v
  constructor
  · rintro ⟨h0, h1, ⟨_, ρ, rfl⟩, -, h⟩
    refine ⟨?_, h1⟩
    have h2 := h 0 1
    simp only [traceFunction, character, zpow_zero, mul_one, map_one,
      Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin, one_mul, zpow_one]
      at h2
    have h3 : (v 0 - 1) ^ 2 = 0 := by
      field_simp at h2
      push_cast at h2
      linear_combination -h2
    simpa [sub_eq_zero] using h3
  · rintro ⟨h0, h1⟩
    refine ⟨by rw [h0]; exact one_ne_zero, h1,
      characterMapB (diagRep e.toMonoidHom (Units.mk0 (v 1) h1)), Set.mem_univ _, fun p q => ?_⟩
    show Matrix.trace ((diagRep e.toMonoidHom (Units.mk0 (v 1) h1)) (m ^ p * (1 : G) ^ q)).1 = _
    rw [one_zpow, mul_one, h0, one_zpow, mul_one,
      trace_diagRep e.toMonoidHom _ (g := m ^ p) (n := p) (by simp [hm, ← ofAdd_zsmul])]
    rfl

/-- For a group with an isomorphism to the infinite cyclic group that sends `m` to the generator,
two characters differ at `m`. -/
theorem exists_traceFunction_ne_of_mulEquiv_int (e : G ≃* Multiplicative ℤ) {m : G}
    (hm : e m = Multiplicative.ofAdd 1) :
    ∃ χ ∈ (Set.univ : Set (characterSet G)), ∃ χ' ∈ (Set.univ : Set (characterSet G)),
      ∃ p q : ℤ, traceFunction (m ^ p * (1 : G) ^ q) χ ≠ traceFunction (m ^ p * (1 : G) ^ q) χ' := by
  refine ⟨characterMapB (diagRep e.toMonoidHom 1), Set.mem_univ _,
    characterMapB (diagRep e.toMonoidHom (Units.mk0 2 two_ne_zero)), Set.mem_univ _, 1, 0, ?_⟩
  have h1 := trace_diagRep e.toMonoidHom 1 (g := m) (n := 1) hm
  have h2 := trace_diagRep e.toMonoidHom (Units.mk0 2 two_ne_zero) (g := m) (n := 1) hm
  simp only [traceFunction, characterMapB, character, zpow_one, zpow_zero, mul_one]
  rw [h1, h2]
  norm_num

end APolynomial
