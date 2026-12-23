/-
Tests for pivotal elements, the quantum trace, the quantum dimension, the quantum character and
spherical elements of a Hopf algebra.
-/
import Canon.ColoredJones.StateSum
import Canon.Hopf.QuantumTrace
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.SweedlerRep
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Equiv
import Canon.QuantumGroup.RootDatum
import Canon.RingTheory.HopfAlgebra.Representation
import Mathlib.Algebra.Field.ZMod

/-!
# Tests: pivotal elements, quantum trace, quantum dimension, spherical elements

The models are

* Sweedler's four-dimensional Hopf algebra `H₄` with its group-like element `g`
  (`Hopf.Sweedler`): the antipode is not an involution, `g` is the only pivotal element, the
  two-dimensional indecomposable representation has quantum dimension `0` although its rank
  is `2`, and `(H₄, g)` is spherical;
* the Laurent polynomial Hopf algebra `ℚ[T;T⁻¹]` (the group algebra of `ℤ`): every `T n` is
  pivotal, and `T` is not spherical, since in the character `T ↦ 2` the traces of `T` and of its
  inverse are `2` and `1/2`;
* the ground ring as a Hopf algebra over itself, whose only pivotal element is `1`;
* the quantum group `U_q(𝔤)`: `K_{2ρ}` is pivotal, and in rank one its inverse is not, which
  fixes the direction `S² x = g x g⁻¹` of the conjugation; the Weyl module of dimension `n + 1`
  of quantum `𝔰𝔩₂` has quantum dimension `[n + 1]` at `K`; `K_{2ρ}` is also pivotal in the
  restricted quantum group at a value of the parameter, roots of unity included;
* group algebras, where the pivotal group elements are the central ones, and the balanced
  element of a ribbon Hopf algebra, which is pivotal and spherical.

The quantum dimension is also compared with the tensor product, the dual and the trivial
representation of `Canon.Hopf.Representation`. `quantumTraceB_eq_coloredJones` shows that the
quantum trace of a coloured braid, of which the coloured Jones polynomials are made, is the
quantum trace of this file.
-/

namespace Hopf

namespace QuantumTrace

namespace Sanity

open HopfAlgebra

/-! ### Pivotal elements: general properties -/

section Pivotal

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The antipode of a pivotal element is its two-sided inverse. -/
theorem mul_antipode_eq_one_of_isPivotalElem {g : A} (hg : IsPivotalElem R g) :
    g * antipode R g = 1 ∧ antipode R g * g = 1 :=
  ⟨hg.isGroupLikeElem.mul_antipode_cancel, hg.isGroupLikeElem.antipode_mul_cancel⟩

/-- The pivotal law without inverses: `S (S x) * g = g * x`. -/
theorem antipode_antipode_mul_of_isPivotalElem {g : A} (hg : IsPivotalElem R g) (x : A) :
    antipode R (antipode R x) * g = g * x := by
  rw [hg.antipode_antipode x, mul_assoc, hg.isGroupLikeElem.antipode_mul_cancel, mul_one]

/-- For a unit `u` the predicate reads as in the sources: `Δ u = u ⊗ u` and
`S (S x) = u * x * u⁻¹`. The counit of `u` is then `1` and its antipode is `u⁻¹`. -/
theorem isPivotalElem_unit_iff (u : Aˣ) :
    IsPivotalElem R (u : A) ↔
      Coalgebra.comul (R := R) (u : A) = (u : A) ⊗ₜ[R] (u : A) ∧
        ∀ x : A, antipode R (antipode R x) = u * x * ↑u⁻¹ := by
  have key : IsGroupLikeElem R (u : A) → antipode R (u : A) = ↑u⁻¹ := fun hu =>
    Units.eq_inv_of_mul_eq_one_left hu.mul_antipode_cancel
  constructor
  · intro h
    exact ⟨h.isGroupLikeElem.comul_eq_tmul_self,
      fun x => by rw [h.antipode_antipode x, key h.isGroupLikeElem]⟩
  · rintro ⟨hu, h⟩
    have h1 := Coalgebra.rTensor_counit_comul (R := R) (u : A)
    rw [hu, LinearMap.rTensor_tmul] at h1
    have h2 : Coalgebra.counit (R := R) (u : A) • (u : A) = u := by
      simpa using congrArg (TensorProduct.lid R A) h1
    have h3 : Coalgebra.counit (R := R) (u : A) • (1 : A) = 1 := by
      simpa [smul_mul_assoc] using congrArg (· * (↑u⁻¹ : A)) h2
    have h4 : Coalgebra.counit (R := R) (u : A) = 1 := by
      simpa using congrArg (Coalgebra.counit (R := R)) h3
    have hg : IsGroupLikeElem R (u : A) := ⟨h4, hu⟩
    exact ⟨hg, fun x => by rw [h x, key hg]⟩

/-- The unit is pivotal exactly when the antipode is an involution. -/
theorem isPivotalElem_one_iff_involutive :
    IsPivotalElem R (1 : A) ↔ ∀ x : A, antipode R (antipode R x) = x := by
  constructor
  · intro h x
    simpa using h.antipode_antipode x
  · intro h
    exact ⟨.one, fun x => by simp [h x]⟩

/-- The product of a pivotal element with a central group-like element is pivotal. -/
theorem isPivotalElem_mul_of_central {g h : A} (hg : IsPivotalElem R g)
    (hh : IsGroupLikeElem R h) (hc : ∀ x : A, h * x = x * h) : IsPivotalElem R (g * h) := by
  refine ⟨hg.isGroupLikeElem.mul hh, fun x => ?_⟩
  rw [antipode_mul_antidistrib, hg.antipode_antipode x]
  calc g * x * antipode R g
      = g * (x * (h * antipode R h)) * antipode R g := by
        rw [hh.mul_antipode_cancel, mul_one]
    _ = g * (h * x * antipode R h) * antipode R g := by
        rw [← mul_assoc x h, ← hc x]
    _ = g * h * x * (antipode R h * antipode R g) := by simp only [mul_assoc]

/-- Two pivotal elements differ by a central element: `g * S h` commutes with everything. -/
theorem central_mul_antipode_of_isPivotalElem {g h : A} (hg : IsPivotalElem R g)
    (hh : IsPivotalElem R h) (x : A) :
    g * antipode R h * x = x * (g * antipode R h) := by
  have h1 : g * (antipode R h * x * h) * antipode R g =
      h * (antipode R h * x * h) * antipode R h := by
    rw [← hg.antipode_antipode, ← hh.antipode_antipode]
  have h2 : h * (antipode R h * x * h) * antipode R h = x := by
    simp only [← mul_assoc, hh.isGroupLikeElem.mul_antipode_cancel, one_mul]
    rw [mul_assoc, hh.isGroupLikeElem.mul_antipode_cancel, mul_one]
  calc g * antipode R h * x
      = g * antipode R h * x * (h * (antipode R g * g) * antipode R h) := by
        rw [hg.isGroupLikeElem.antipode_mul_cancel, mul_one,
          hh.isGroupLikeElem.mul_antipode_cancel, mul_one]
    _ = g * (antipode R h * x * h) * antipode R g * (g * antipode R h) := by
        simp only [mul_assoc]
    _ = x * (g * antipode R h) := by rw [h1, h2]

/-- In the ground ring, a Hopf algebra over itself, the only pivotal element is `1`. -/
theorem isPivotalElem_self_iff (r : R) : IsPivotalElem R r ↔ r = 1 :=
  ⟨fun h => isGroupLikeElem_self.mp h.isGroupLikeElem, fun h =>
    ⟨isGroupLikeElem_self.mpr h, fun x => by subst h; simp [CommSemiring.antipode_eq_id]⟩⟩

end Pivotal

section PivotalStructure

variable {R A V W : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Left multiplication by a pivotal element is a pivotal structure on the representations:
`v ↦ (φ ↦ φ (g • v))` is a homomorphism from a representation to its double dual. -/
theorem isRepHom_dualEval_of_isPivotalElem {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom ρ (dualRep (dualRep ρ)) (Module.Dual.eval R V ∘ₗ ρ g) :=
  hg.isRepHom_dualEval ρ

/-- The pivotal structure is monoidal: a pivotal element acts on a tensor product of
representations as `g ⊗ g`. -/
theorem tensorRep_of_isPivotalElem {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    tensorRep ρ σ g = TensorProduct.map (ρ g) (σ g) :=
  tensorRep_of_isGroupLikeElem ρ σ hg.isGroupLikeElem

end PivotalStructure

/-! ### Pivotal elements: Sweedler's algebra and Laurent polynomials -/

section PivotalModels

/-- In Sweedler's Hopf algebra over any commutative ring the generator `g` is pivotal. -/
theorem isPivotalElem_sweedler_g (R : Type*) [CommRing R] :
    IsPivotalElem R (Sweedler.g : Sweedler R) :=
  ⟨Sweedler.isGroupLikeElem_g, Sweedler.antipode_antipode_eq_conj⟩

/-- The algebra `Sweedler ℚ` of these tests is Sweedler's four-dimensional Hopf algebra: it has
rank four and elements `g`, `x` with `g² = 1`, `x² = 0`, `x g = -g x`, `Δ g = g ⊗ g`,
`Δ x = x ⊗ g + 1 ⊗ x`, `S x = g x` and `S (S x) = -x ≠ x`; and there `g` is pivotal. -/
theorem sweedler_relations_and_isPivotalElem_g :
    (Module.finrank ℚ (Sweedler ℚ) = 4 ∧ Sweedler.g * Sweedler.g = (1 : Sweedler ℚ) ∧
      Sweedler.x * Sweedler.x = (0 : Sweedler ℚ) ∧
      Sweedler.x * Sweedler.g = -(Sweedler.g * Sweedler.x : Sweedler ℚ) ∧
      Coalgebra.comul (R := ℚ) (Sweedler.g : Sweedler ℚ) = Sweedler.g ⊗ₜ[ℚ] Sweedler.g ∧
      Coalgebra.comul (R := ℚ) (Sweedler.x : Sweedler ℚ) =
        Sweedler.x ⊗ₜ[ℚ] Sweedler.g + 1 ⊗ₜ[ℚ] Sweedler.x ∧
      antipode ℚ (Sweedler.x : Sweedler ℚ) = Sweedler.g * Sweedler.x ∧
      antipode ℚ (antipode ℚ (Sweedler.x : Sweedler ℚ)) = -Sweedler.x ∧
      (Sweedler.x : Sweedler ℚ) ≠ -Sweedler.x) ∧
    IsPivotalElem ℚ (Sweedler.g : Sweedler ℚ) := by
  refine ⟨⟨?_, Sweedler.g_mul_g, Sweedler.x_mul_x, by simp, Sweedler.comul_g, Sweedler.comul_x,
    by simp, Sweedler.antipode_antipode_x, fun h => ?_⟩, isPivotalElem_sweedler_g ℚ⟩
  · rw [Module.finrank_eq_card_basis Sweedler.basis, Fintype.card_fin]
  · exact Sweedler.antipode_antipode_x_ne (R := ℚ) (by norm_num)
      (Sweedler.antipode_antipode_x.trans h.symm)

/-- In Sweedler's Hopf algebra over `ℚ` the unit is group-like but not pivotal: the antipode is
not an involution. -/
theorem not_isPivotalElem_sweedler_one (a : Sweedler ℚ) (ha : a = 1) : ¬ IsPivotalElem ℚ a := by
  subst ha
  exact fun h => Sweedler.antipode_antipode_x_ne (R := ℚ) (by norm_num)
    (by simpa using h.antipode_antipode Sweedler.x)

/-- In Sweedler's Hopf algebra over `ℚ` the element `-g` is not pivotal, although conjugation by
it is the square of the antipode: it is not group-like. -/
theorem not_isPivotalElem_sweedler_neg_g : ¬ IsPivotalElem ℚ (-Sweedler.g : Sweedler ℚ) := by
  intro h
  have h1 := h.isGroupLikeElem.counit_eq_one
  rw [map_neg, (Sweedler.isGroupLikeElem_g (R := ℚ)).counit_eq_one] at h1
  norm_num at h1

/-- Conjugation by `-g` is nevertheless the square of the antipode of Sweedler's algebra. -/
theorem antipode_antipode_sweedler_neg_g (a : Sweedler ℚ) :
    antipode ℚ (antipode ℚ a) = -Sweedler.g * a * antipode ℚ (-Sweedler.g : Sweedler ℚ) := by
  rw [map_neg, Sweedler.antipode_g, Sweedler.antipode_antipode]
  simp

/-- In Sweedler's Hopf algebra over `ℚ` the generator `g` is the only pivotal element. -/
theorem isPivotalElem_sweedler_iff (h : Sweedler ℚ) : IsPivotalElem ℚ h ↔ h = Sweedler.g :=
  ⟨fun hh => (Sweedler.isGroupLikeElem_and_conj_iff (by norm_num) h).mp
      ⟨hh.isGroupLikeElem, hh.antipode_antipode⟩,
    fun hh => hh ▸ isPivotalElem_sweedler_g ℚ⟩

/-- In the Laurent polynomial Hopf algebra every monomial `T n` is pivotal: a Hopf algebra can
have many pivotal elements. -/
theorem isPivotalElem_laurent_T (n : ℤ) :
    IsPivotalElem ℚ (LaurentPolynomial.T n : LaurentPolynomial ℚ) :=
  ⟨Laurent.isGroupLikeElem_T n, Laurent.antipode_antipode_eq_conj n⟩

end PivotalModels

/-! ### Pivotal elements: the quantum group, ribbon Hopf algebras, group algebras -/

section PivotalQuantumGroup

open QuantumGroup

/-- In the quantum group `U_q(𝔤)` the group-like element `K_μ` is pivotal as soon as the pairing
of `μ` with each simple root `α_i` is `(α_i, α_i) = 2 d_i`, as for the sum `μ = 2ρ` of the
positive roots: conjugation by `K_{2ρ}` is the square of the antipode. -/
theorem isPivotalElem_uq_K {I Λ k : Type*} [AddCommGroup Λ] [Field k] (q : kˣ)
    {C : CartanDatum I} (R : RootDatum C Λ) (μ : Λ)
    (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ)) : IsPivotalElem k (Uq.K k q R μ) :=
  ⟨Uq.isGroupLikeElem_K μ, fun x => by
    rw [Uq.hopfAntipode_K]
    exact Uq.antipode_antipode_eq_conj μ hμ x⟩

/-- In quantum `𝔰𝔩₂`, with torus the root lattice, the generator `K = K_α` is pivotal. -/
theorem isPivotalElem_uq_K_root {I k : Type*} [Unique I] [Field k] (q : kˣ) (C : CartanDatum I) :
    IsPivotalElem k
      (Uq.K k q (RootDatum.rootLattice C) (RootDatum.root (RootDatum.rootLattice C) default)) :=
  isPivotalElem_uq_K q _ _ fun i => by
    rw [Subsingleton.elim i default, RootDatum.pairing_root, C.cartan_diag, mul_comm]

/-- The direction of the conjugation matters: in quantum `𝔰𝔩₂` with `q_i⁴ ≠ 1` the inverse
`K⁻¹` of the pivotal element `K` is group-like, but it is not pivotal. -/
theorem not_isPivotalElem_uq_K_neg_root {I k : Type*} [Unique I] [Field k] (q : kˣ)
    (C : CartanDatum I) (hq : (q ^ C.d default) ^ 4 ≠ 1) :
    ¬ IsPivotalElem k
      (Uq.K k q (RootDatum.rootLattice C)
        (-RootDatum.root (RootDatum.rootLattice C) default)) := fun h =>
  Uq.antipode_antipode_E_ne_conj_K_neg_root q hq default
    (by rw [h.antipode_antipode, Uq.hopfAntipode_K])

/-- Quantum `𝔰𝔩₂` over `ℚ` at `q = 2`: the inverse of `K` is not pivotal. -/
theorem not_isPivotalElem_uq_sl2_K_neg :
    ¬ IsPivotalElem ℚ
      (Uq.K ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1))
        (-RootDatum.root (RootDatum.rootLattice (CartanDatum.typeA 1)) 0)) :=
  not_isPivotalElem_uq_K_neg_root _ _ (by
    rw [Ne, Units.ext_iff]
    norm_num [CartanDatum.typeA, CartanDatum.ofSymm])

/-- In quantum `𝔰𝔩₂` with `q_i⁴ ≠ 1` the unit is not pivotal: the antipode is not an
involution. -/
theorem not_isPivotalElem_uq_one {I k : Type*} [Unique I] [Field k] (q : kˣ)
    (C : CartanDatum I) (hq : (q ^ C.d default) ^ 4 ≠ 1)
    (a : Uq k q (RootDatum.rootLattice C)) (ha : a = 1) : ¬ IsPivotalElem k a := by
  subst ha
  exact fun h => Uq.antipode_antipode_E_ne_rootLattice q hq default
    (by simpa using h.antipode_antipode (Uq.E k q (RootDatum.rootLattice C) default))

/-- Quantum `𝔰𝔩₂`, with torus the root lattice and `q_i⁴ ≠ 1`: its generators `E`, `K = K_α`
and `K' = K_{-α}` satisfy `K K' = 1`, `K E = q_i² E K`, `Δ E = E ⊗ K + 1 ⊗ E`, `S E = -E K'` and
`E ≠ 0`; there `K` is pivotal, and its inverse `K'` is not. -/
theorem uq_relations_and_isPivotalElem_K {I k : Type*} [Unique I] [Field k] (q : kˣ)
    (C : CartanDatum I) (hq : (q ^ C.d default) ^ 4 ≠ 1)
    (E K K' : Uq k q (RootDatum.rootLattice C))
    (hE : E = Uq.E k q (RootDatum.rootLattice C) default)
    (hK : K = Uq.K k q (RootDatum.rootLattice C) (RootDatum.root (RootDatum.rootLattice C) default))
    (hK' : K' = Uq.K k q (RootDatum.rootLattice C)
      (-RootDatum.root (RootDatum.rootLattice C) default)) :
    (K * K' = 1 ∧ K * E = ((q ^ (2 * (C.d default : ℤ)) : kˣ) : k) • (E * K) ∧
      Coalgebra.comul (R := k) E = E ⊗ₜ[k] K + 1 ⊗ₜ[k] E ∧
      antipode k E = -(E * K') ∧ E ≠ 0) ∧
    IsPivotalElem k K ∧ ¬ IsPivotalElem k K' := by
  subst hE hK hK'
  refine ⟨⟨Uq.K_mul_K_neg _, ?_, ?_, Uq.hopfAntipode_E default,
    Uq.E_ne_zero_rootLattice q (Uq.val_sub_val_inv_ne_zero_of_pow_four_ne_one hq) default⟩,
    isPivotalElem_uq_K_root q C, not_isPivotalElem_uq_K_neg_root q C hq⟩
  · rw [Uq.K_mul_E, RootDatum.pairing_root, C.cartan_diag, mul_comm]
  · rw [Uq.comul_apply, Uq.comul_E]

/-- The same at a value of the parameter, roots of unity included: in the restricted quantum
group at a unit `ζ` of a `ℚ`-algebra `B` the group-like element `K_μ` is pivotal as soon as the
pairing of `μ` with each simple root `α_i` is `(α_i, α_i) = 2 d_i`, as for `μ = 2ρ`. -/
theorem isPivotalElem_restrictedUq_K {I Λ B : Type*} [AddCommGroup Λ] [CommRing B] [Algebra ℚ B]
    (ζ : Bˣ) {C : CartanDatum I} (R : RootDatum C Λ) (μ : Λ)
    (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ)) : IsPivotalElem B (RestrictedUq.K R B ζ μ) :=
  RestrictedUq.isPivotalElem_K R B ζ μ hμ

/-- In restricted quantum `𝔰𝔩₂` at any `ζ`, with torus the root lattice, the generator
`K = K_α` is pivotal. -/
theorem isPivotalElem_restrictedUq_K_root {I B : Type*} [Unique I] [CommRing B] [Algebra ℚ B]
    (ζ : Bˣ) (C : CartanDatum I) :
    IsPivotalElem B
      (RestrictedUq.K (RootDatum.rootLattice C) B ζ
        (RootDatum.root (RootDatum.rootLattice C) default)) :=
  isPivotalElem_restrictedUq_K ζ _ _ fun i => by
    rw [Subsingleton.elim i default, RootDatum.pairing_root, C.cartan_diag, mul_comm]

end PivotalQuantumGroup

section PivotalRibbon

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The balanced element `u v⁻¹` of a ribbon Hopf algebra, with Drinfeld element `u` and ribbon
element `v`, is pivotal. -/
theorem isPivotalElem_balancingElement {R : TensorProduct k A A} {v : A}
    (hv : IsRibbonElement k R v) : IsPivotalElem k (balancingElement k R v) :=
  hv.isPivotalElem_balancingElement

end PivotalRibbon

section PivotalGroupAlgebra

/-- In a group algebra a group element is pivotal exactly when it is central. -/
theorem isPivotalElem_monoidAlgebra_of_iff {R G : Type*} [CommSemiring R] [Nontrivial R]
    [Group G] (g : G) : IsPivotalElem R (MonoidAlgebra.of R G g) ↔ ∀ h : G, g * h = h * g :=
  Hopf.isPivotalElem_of_iff g

/-- In the group algebra of the symmetric group on three letters a transposition is group-like
but not pivotal. -/
theorem not_isPivotalElem_monoidAlgebra_swap :
    ¬ IsPivotalElem ℚ (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)) := by
  rw [isPivotalElem_monoidAlgebra_of_iff]
  intro h
  exact absurd (h (Equiv.swap 1 2)) (by decide)

end PivotalGroupAlgebra

/-! ### The quantum trace -/

section Trace

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V]
  [Module R V] [Module.Free R V] [Module.Finite R V]

/-- At the unit the quantum trace is the ordinary trace. -/
theorem quantumTrace_one_eq_trace (ρ : A →ₐ[R] Module.End R V) (f : Module.End R V) :
    quantumTraceB ρ 1 f = LinearMap.trace R V f := by
  simp [quantumTraceB, Module.End.one_eq_id]

/-- The quantum trace is linear in the endomorphism. -/
theorem quantumTrace_smul_add (ρ : A →ₐ[R] Module.End R V) (g : A) (c : R)
    (f f' : Module.End R V) :
    quantumTraceB ρ g (c • f + f') = c * quantumTraceB ρ g f + quantumTraceB ρ g f' := by
  simp [quantumTraceB, LinearMap.comp_add, LinearMap.comp_smul]

/-- The action of `g` may be composed on either side: `Tr (ρ g ∘ f) = Tr (f ∘ ρ g)`. -/
theorem quantumTrace_eq_trace_comp (ρ : A →ₐ[R] Module.End R V) (g : A) (f : Module.End R V) :
    quantumTraceB ρ g f = LinearMap.trace R V (f ∘ₗ ρ g) := by
  rw [quantumTraceB, ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm, Module.End.mul_eq_comp]

/-- In the scalar representation on `Rⁿ` given by a character `χ`, in which `a` acts by `χ a`,
the quantum trace at `g` is the trace scaled by `χ g`. -/
theorem quantumTrace_scalarRep (n : ℕ) (χ : A →ₐ[R] R) (g : A) (f : Module.End R (Fin n → R)) :
    quantumTraceB ((Algebra.ofId R (Module.End R (Fin n → R))).comp χ) g f =
      χ g * LinearMap.trace R (Fin n → R) f :=
  trace_scalarRep_comp n χ g f

end Trace

section TracePivotal

variable {R A V : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] [AddCommMonoid V]
  [Module R V] [Module.Free R V] [Module.Finite R V]

/-- Twisted cyclicity at a pivotal element: moving the action of `a` from the left of `f` to its
right applies the square of the antipode to `a`. -/
theorem quantumTrace_rep_comp_of_isPivotalElem {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) (a : A) (f : Module.End R V) :
    quantumTraceB ρ g (ρ a ∘ₗ f) = quantumTraceB ρ g (f ∘ₗ ρ (antipode R (antipode R a))) := by
  simp only [quantumTraceB, ← Module.End.mul_eq_comp]
  calc LinearMap.trace R V (ρ g * (ρ a * f))
      = LinearMap.trace R V (ρ (antipode R (antipode R a)) * (ρ g * f)) := by
        rw [← mul_assoc, ← map_mul ρ, ← antipode_antipode_mul_of_isPivotalElem hg a, map_mul ρ,
          mul_assoc]
    _ = LinearMap.trace R V ((ρ g * f) * ρ (antipode R (antipode R a))) :=
        LinearMap.trace_mul_comm R _ _
    _ = LinearMap.trace R V (ρ g * (f * ρ (antipode R (antipode R a)))) := by rw [mul_assoc]

end TracePivotal

section TraceModels

variable {R : Type*} [CommRing R]

/-- In the two-dimensional representation of Sweedler's algebra, where `g` acts by
`diag(1, -1)`, the quantum trace at `g` of the endomorphism with matrix `M` is `M₀₀ - M₁₁`,
not the trace `M₀₀ + M₁₁`. -/
theorem quantumTrace_sweedler_rep_g (M : Matrix (Fin 2) (Fin 2) R) :
    quantumTraceB Sweedler.rep (Sweedler.g : Sweedler R) (Matrix.toLin' M) = M 0 0 - M 1 1 := by
  rw [quantumTraceB, Sweedler.rep_eq_toLin', ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
    Sweedler.repMatrix_g]
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

end TraceModels

section TraceBraid

open LaurentPolynomial

/-- The Laurent polynomials in `K` act on the tensor product of the modules of the colours `n`:
`K` multiplies `e_a` by `v ^ (∑ i, (n i - 1 - 2 a i))`, where `v = T ^ 2`. -/
noncomputable def cartanRep {m : ℕ} (n : Fin m → ℕ) :
    (ℤ[T;T⁻¹])[T;T⁻¹] →ₐ[ℤ[T;T⁻¹]] Module.End ℤ[T;T⁻¹] (ColoredJones.states n → ℤ[T;T⁻¹]) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp ((Matrix.diagonalAlgHom _).comp
    (AlgHom.pi fun a => AddMonoidAlgebra.lift _ _ _
      { toFun := fun j => T (j.toAdd * (2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a.1 i : ℤ))))
        map_one' := by simp
        map_mul' := fun j k => by rw [toAdd_mul, add_mul, T_add] }))

/-- The quantum trace of a braid word whose strands come back to their colours is that of its
operator, at the inverse of `K`. -/
theorem quantumTraceB_eq_coloredJones {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : Fin m → ℕ}
    (h : ColoredJones.colourAfter w n = n) :
    quantumTraceB (cartanRep n) (T (-1))
      (Matrix.toLin' (Matrix.of fun b a => ColoredJones.tau w n a.1 b.1)) =
        ColoredJones.quantumTraceB w n := by
  have hK : cartanRep n (T (-1)) = Matrix.toLin' (Matrix.diagonal fun a : ColoredJones.states n =>
      T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a.1 i : ℤ))))) := by
    refine congrArg (fun d => Matrix.toLin' (Matrix.diagonal d)) (funext fun a => ?_)
    refine (AddMonoidAlgebra.lift_single ..).trans ?_
    simp
  rw [quantumTraceB, hK, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, ColoredJones.quantumTraceB, h,
    ← Finset.sum_coe_sort]
  simp [Matrix.trace, Matrix.diagonal_mul, mul_comm]

end TraceBraid

/-! ### The quantum dimension -/

section Dim

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V]
  [Module R V] [Module.Free R V] [Module.Finite R V]

/-- The quantum dimension is the trace of the action of `g`. -/
theorem quantumDim_eq_trace (ρ : A →ₐ[R] Module.End R V) (g : A) :
    quantumDim ρ g = LinearMap.trace R V (ρ g) := by
  rw [quantumDim, quantumTraceB, LinearMap.comp_id]

/-- The quantum dimension of the scalar representation on `Rⁿ` given by a character `χ` is
`n` times `χ g`. -/
theorem quantumDim_scalarRep (n : ℕ) (χ : A →ₐ[R] R) (g : A) :
    quantumDim ((Algebra.ofId R (Module.End R (Fin n → R))).comp χ) g = χ g * n := by
  rw [quantumDim_eq_trace]
  exact trace_scalarRep n χ g

end Dim

section DimRing

variable {R A V W : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup V]
  [Module R V] [Module.Free R V] [Module.Finite R V] [AddCommGroup W]
  [Module R W] [Module.Free R W] [Module.Finite R W]

/-- At the unit the quantum dimension is the rank. -/
theorem quantumDim_one_eq_finrank (ρ : A →ₐ[R] Module.End R V) :
    quantumDim ρ 1 = (Module.finrank R V : R) := by
  simp [quantumDim_eq_trace]

/-- Isomorphic representations have the same quantum traces. -/
theorem quantumTrace_conj (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (e : V ≃ₗ[R] W) (he : ∀ a, σ a = e.conj (ρ a)) (g : A) (f : Module.End R V) :
    quantumTraceB σ g (e.conj f) = quantumTraceB ρ g f := by
  rw [quantumTraceB, he, ← LinearEquiv.conj_comp, LinearMap.trace_conj', quantumTraceB]

/-- The quantum trace is symmetric on maps between representations: for `θ : V → W` that
intertwines the actions of `g` and any `φ : W → V`, the quantum traces of `φ ∘ θ` on `V` and of
`θ ∘ φ` on `W` agree. -/
theorem quantumTrace_comp_comm (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (g : A) (θ : V →ₗ[R] W) (φ : W →ₗ[R] V) (hθ : θ ∘ₗ ρ g = σ g ∘ₗ θ) :
    quantumTraceB ρ g (φ ∘ₗ θ) = quantumTraceB σ g (θ ∘ₗ φ) := by
  rw [quantumTraceB, quantumTraceB, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    ← LinearMap.comp_assoc, hθ, LinearMap.comp_assoc]

/-- Isomorphic representations have the same quantum dimension. -/
theorem quantumDim_conj (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (e : V ≃ₗ[R] W) (he : ∀ a, σ a = e.conj (ρ a)) (g : A) :
    quantumDim σ g = quantumDim ρ g := by
  rw [quantumDim_eq_trace, quantumDim_eq_trace, he, LinearMap.trace_conj']

end DimRing

section DimModels

variable {R : Type*} [CommRing R]

/-- The two-dimensional representation of Sweedler's algebra has quantum dimension `0` at the
pivotal element `g`. -/
theorem quantumDim_sweedler_rep_g : quantumDim Sweedler.rep (Sweedler.g : Sweedler R) = 0 := by
  rw [quantumDim_eq_trace, Sweedler.trace_rep_g]

/-- At the unit the same representation has quantum dimension `2`, its rank. -/
theorem quantumDim_sweedler_rep_one : quantumDim Sweedler.rep (1 : Sweedler R) = 2 := by
  rw [quantumDim_eq_trace, Sweedler.trace_rep_one]

/-- The representation `Sweedler.rep` of these tests is the two-dimensional one in which `g` acts
by `diag(1, -1)` and `x` by the elementary matrix `E₁₂`; at the pivotal element `g` its quantum
dimension is `0`. -/
theorem sweedler_rep_matrices_and_quantumDim_g :
    (Sweedler.rep (Sweedler.g : Sweedler ℚ) = Matrix.toLin' !![1, 0; 0, -1] ∧
      Sweedler.rep (Sweedler.x : Sweedler ℚ) = Matrix.toLin' !![0, 1; 0, 0]) ∧
    quantumDim Sweedler.rep (Sweedler.g : Sweedler ℚ) = 0 :=
  ⟨⟨by rw [Sweedler.rep_eq_toLin', Sweedler.repMatrix_g],
    by rw [Sweedler.rep_eq_toLin', Sweedler.repMatrix_x]⟩, quantumDim_sweedler_rep_g⟩

/-- Sweedler's algebra has a character with `g ↦ -1` and `x ↦ 0`, the sign character; the
quantum dimension at `g` of the one-dimensional representation that it gives is `-1`. -/
theorem quantumDim_sweedler_signChar :
    ∃ χ : Sweedler R →ₐ[R] R, χ Sweedler.g = -1 ∧ χ Sweedler.x = 0 ∧
      quantumDim ((Algebra.ofId R (Module.End R (Fin 1 → R))).comp χ) Sweedler.g = -1 := by
  refine ⟨Sweedler.signChar, by simp, by simp, ?_⟩
  rw [quantumDim_scalarRep]
  simp

/-- The one-dimensional representation in which the algebra acts through the counit has
quantum dimension `1` at every pivotal element. -/
theorem quantumDim_counit_of_isPivotalElem {A : Type*} [Ring A] [HopfAlgebra R A] {g : A}
    (hg : IsPivotalElem R g) :
    quantumDim ((Algebra.ofId R (Module.End R (Fin 1 → R))).comp (Bialgebra.counitAlgHom R A)) g =
      1 := by
  rw [quantumDim_scalarRep]
  simp [hg.isGroupLikeElem.counit_eq_one]

/-- For every unit `u` the Laurent polynomial Hopf algebra has a character with `T ↦ u`; the
quantum dimension at `T n` of the one-dimensional representation that it gives is `u ^ n`. -/
theorem quantumDim_laurent_character (u : Rˣ) (n : ℤ) :
    ∃ χ : LaurentPolynomial R →ₐ[R] R, χ (LaurentPolynomial.T 1) = u ∧
      quantumDim ((Algebra.ofId R (Module.End R (Fin 1 → R))).comp χ) (LaurentPolynomial.T n) =
        ((u ^ n : Rˣ) : R) := by
  refine ⟨Laurent.evalUnit u, by simp, ?_⟩
  rw [quantumDim_scalarRep, Laurent.evalUnit_T]
  simp

end DimModels

section DimQuantumGroup

open QuantumGroup

/-- Quantum `𝔰𝔩₂`, with `q_i² ≠ 1`, has for every `n` a representation of dimension `n + 1` in
which the pivotal element `K` acts by the diagonal matrix with entries `q_i^(n - 2j)`,
`0 ≤ j ≤ n`, the Weyl module; its quantum dimension at `K` is the quantum integer `[n + 1]`. -/
theorem quantumDim_uq_weyl {I k : Type*} [Unique I] [Field k] (q : kˣ) (C : CartanDatum I)
    (n : ℕ) (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0) :
    ∃ ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k (Fin (n + 1) → k),
      ρ (Uq.K k q (RootDatum.rootLattice C) (RootDatum.root (RootDatum.rootLattice C) default)) =
          Matrix.toLin' (Matrix.diagonal fun j : Fin (n + 1) =>
            (((q ^ C.d default) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : kˣ) : k)) ∧
        quantumDim ρ
            (Uq.K k q (RootDatum.rootLattice C)
              (RootDatum.root (RootDatum.rootLattice C) default)) =
          qInt (q ^ C.d default) ((n : ℤ) + 1) := by
  refine ⟨(Matrix.toLinAlgEquiv' : Matrix (Fin (n + 1)) (Fin (n + 1)) k ≃ₐ[k] _).toAlgHom.comp
    (Sl2Weyl.rootLatticeRep q n hv), ?_, ?_⟩
  · rw [AlgHom.comp_apply, Sl2Weyl.rootLatticeRep_K_root]
    rfl
  · rw [quantumDim_eq_trace, AlgHom.comp_apply, Sl2Weyl.rootLatticeRep_K_root]
    exact (Matrix.trace_toLin'_eq _).trans (Sl2Weyl.trace_K _ n)

end DimQuantumGroup

/-! ### Tensor products, duals and the trivial representation -/

section DimTensor

variable {R A V W : Type*} [CommRing R] [Ring A] [Bialgebra R A]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Module.Free R V] [Module.Finite R V] [Module.Free R W] [Module.Finite R W]

/-- The quantum trace at a group-like element is multiplicative over tensor products of
representations. -/
theorem quantumTrace_tensorRep_map (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    {g : A} (hg : IsGroupLikeElem R g) (f : Module.End R V) (h : Module.End R W) :
    quantumTraceB (tensorRep ρ σ) g (TensorProduct.map f h) =
      quantumTraceB ρ g f * quantumTraceB σ g h :=
  Hopf.quantumTrace_tensorRep ρ σ hg f h

/-- The quantum dimension at a group-like element is multiplicative over tensor products of
representations. -/
theorem quantumDim_tensorRep_mul (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    {g : A} (hg : IsGroupLikeElem R g) :
    quantumDim (tensorRep ρ σ) g = quantumDim ρ g * quantumDim σ g :=
  Hopf.quantumDim_tensorRep ρ σ hg

/-- The quantum dimension at `g` of the trivial representation, in which `a` acts on `R` as
multiplication by the counit of `a`, is the counit of `g`. -/
theorem quantumDim_trivialRep_eq_counit (g : A) :
    quantumDim ((Algebra.lmul R R).comp (Bialgebra.counitAlgHom R A)) g =
      Coalgebra.counit (R := R) g :=
  Hopf.quantumDim_trivialRep g

/-- The quantum dimension is additive over direct sums: for the representation on `V × W` in
which `a` acts by `ρ a` on the first summand and by `σ a` on the second, it is the sum of the
quantum dimensions of `ρ` and `σ`. -/
theorem quantumDim_prod_add (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (g : A) :
    quantumDim ((LinearMap.prodMapAlgHom R V W).comp (ρ.prod σ)) g =
      quantumDim ρ g + quantumDim σ g :=
  Hopf.quantumDim_prodRep ρ σ g

/-- The weighted sum of the semisimple case: if `V` is, compatibly with the action of `A`, a
direct sum of modules `S c ⊗ M c` on which `A` acts through representations `σ c` on the `S c`,
and `f` acts through endomorphisms `φ c` of the multiplicity modules `M c`, then the quantum
trace of `f` is the sum over `c` of the quantum dimension of `σ c` times the trace of `φ c`. -/
theorem quantumTrace_eq_sum_quantumDim_mul_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S M : ι → Type*} [∀ c, AddCommGroup (S c)] [∀ c, Module R (S c)]
    [∀ c, Module.Free R (S c)] [∀ c, Module.Finite R (S c)]
    [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)]
    [∀ c, Module.Free R (M c)] [∀ c, Module.Finite R (M c)]
    (ρ : A →ₐ[R] Module.End R V) (σ : ∀ c, A →ₐ[R] Module.End R (S c)) (g : A)
    (e : V ≃ₗ[R] ∀ c, TensorProduct R (S c) (M c))
    (he : ∀ (a : A) (v : V) (c : ι), e (ρ a v) c = (σ c a).rTensor (M c) (e v c))
    (f : Module.End R V) (φ : ∀ c, Module.End R (M c))
    (hf : ∀ (v : V) (c : ι), e (f v) c = (φ c).lTensor (S c) (e v c)) :
    quantumTraceB ρ g f = ∑ c, quantumDim (σ c) g * LinearMap.trace R (M c) (φ c) :=
  Hopf.quantumTrace_eq_sum_of_decomposition ρ σ g e (he g) f φ hf

end DimTensor

section DimDual

variable {R A V : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- The quantum dimension of the dual representation at `g` is that of the representation at
`S g`, the inverse of `g` when `g` is pivotal. -/
theorem quantumDim_dualRep_eq (ρ : A →ₐ[R] Module.End R V) (g : A) :
    quantumDim (dualRep ρ) g = quantumDim ρ (antipode R g) :=
  Hopf.quantumDim_dualRep ρ g

/-- At a spherical element a representation and its dual have the same quantum dimension. -/
theorem quantumDim_dualRep_of_isSphericalElem {w : A} (hw : IsSphericalElem R w)
    (ρ : A →ₐ[R] Module.End R V) : quantumDim (dualRep ρ) w = quantumDim ρ w :=
  hw.quantumDim_dualRep ρ

end DimDual

/-! ### The quantum character -/

section Character

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V]
  [Module R V] [Module.Free R V] [Module.Finite R V]

/-- The quantum character at `x` is the quantum trace of the action of `x`. -/
theorem quantumCharacter_eq_quantumTrace (ρ : A →ₐ[R] Module.End R V) (g x : A) :
    quantumCharacter ρ g x = quantumTraceB ρ g (ρ x) := by
  simp [quantumCharacter, quantumTraceB, Module.End.mul_eq_comp]

/-- At the unit the quantum character is the ordinary character `x ↦ Tr (ρ x)`. -/
theorem quantumCharacter_one_apply (ρ : A →ₐ[R] Module.End R V) (x : A) :
    quantumCharacter ρ 1 x = LinearMap.trace R V (ρ x) := by
  simp [quantumCharacter]

/-- The value of the quantum character at `1` is the quantum dimension. -/
theorem quantumCharacter_one_eq_quantumDim (ρ : A →ₐ[R] Module.End R V) (g : A) :
    quantumCharacter ρ g 1 = quantumDim ρ g := by
  rw [quantumCharacter_eq_quantumTrace, map_one, quantumDim, Module.End.one_eq_id]

/-- In the scalar representation on `Rⁿ` given by a character `χ`, in which `a` acts by `χ a`,
the quantum character at `g` takes the value `n * χ g * χ x` at `x`; for `n = 1` it is the
character `χ` translated by `g`. -/
theorem quantumCharacter_scalarRep (n : ℕ) (χ : A →ₐ[R] R) (g x : A) :
    quantumCharacter ((Algebra.ofId R (Module.End R (Fin n → R))).comp χ) g x =
      n * χ g * χ x := by
  have h : quantumCharacter ((Algebra.ofId R (Module.End R (Fin n → R))).comp χ) g x =
      LinearMap.trace R (Fin n → R) (scalarRep n χ (g * x)) := rfl
  rw [h, trace_scalarRep, map_mul]
  ring

end Character

section CharacterPivotal

variable {R A V : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] [AddCommMonoid V]
  [Module R V] [Module.Free R V] [Module.Finite R V]

/-- The quantum character at a pivotal element takes the same value at `x * y` and at
`y * S (S x)`. -/
theorem quantumCharacter_mul_of_isPivotalElem {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) (x y : A) :
    quantumCharacter ρ g (x * y) = quantumCharacter ρ g (y * antipode R (antipode R x)) := by
  rw [quantumCharacter_eq_quantumTrace, quantumCharacter_eq_quantumTrace, map_mul,
    Module.End.mul_eq_comp, quantumTrace_rep_comp_of_isPivotalElem hg, ← Module.End.mul_eq_comp,
    ← map_mul]

/-- The quantum character at a pivotal element is invariant under the adjoint action:
its value at `∑ x₁ * y * S x₂` is `ε x` times its value at `y`. -/
theorem quantumCharacter_adjoint_of_isPivotalElem {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) (x y : A) :
    quantumCharacter ρ g (LinearMap.mul' R A
        (TensorProduct.map (LinearMap.mulRight R y) (antipode R) (Coalgebra.comul x)))
      = Coalgebra.counit (R := R) x * quantumCharacter ρ g y := by
  have h1 : quantumCharacter ρ g ∘ₗ LinearMap.mul' R A ∘ₗ
        TensorProduct.map (LinearMap.mulRight R y) (antipode R) =
      (quantumCharacter ρ g ∘ₗ LinearMap.mulLeft R y ∘ₗ antipode R) ∘ₗ
        (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A) := by
    ext a b
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.coe_restrictScalars, LinearMap.coe_comp, Function.comp_apply,
      TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [mul_assoc, quantumCharacter_mul_of_isPivotalElem hg, antipode_mul_antidistrib, mul_assoc]
  have h2 := LinearMap.congr_fun h1 (Coalgebra.comul x)
  simp only [LinearMap.coe_comp, Function.comp_apply] at h2
  rw [h2, mul_antipode_rTensor_comul_apply]
  simp [Algebra.algebraMap_eq_smul_one]

end CharacterPivotal

section CharacterTensor

variable {R A V W : Type*} [CommRing R] [Ring A] [Bialgebra R A]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Module.Free R V] [Module.Finite R V] [Module.Free R W] [Module.Finite R W]

/-- The quantum character of a tensor product of representations at a group-like element is the
convolution product of the two quantum characters: its value at `x` is
`∑ χ_V (x₁) * χ_W (x₂)`. -/
theorem quantumCharacter_tensorRep_eq (ρ : A →ₐ[R] Module.End R V)
    (σ : A →ₐ[R] Module.End R W) {g : A} (hg : IsGroupLikeElem R g) (x : A) :
    quantumCharacter (tensorRep ρ σ) g x =
      LinearMap.mul' R R (TensorProduct.map (quantumCharacter ρ g) (quantumCharacter σ g)
        (Coalgebra.comul x)) := by
  have key : ∀ t : TensorProduct R A A,
      LinearMap.trace R (TensorProduct R V W) (Module.endTensorEndAlgHom (R := R) (S := R)
        (A := R) (Algebra.TensorProduct.map ρ σ ((g ⊗ₜ[R] g) * t))) =
      LinearMap.mul' R R (TensorProduct.map (quantumCharacter ρ g) (quantumCharacter σ g) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply]
      exact LinearMap.trace_tensorProduct' _ _
    | add s t hs ht => rw [mul_add, map_add, map_add, map_add, hs, ht, map_add, map_add]
  have h : quantumCharacter (tensorRep ρ σ) g x =
      LinearMap.trace R (TensorProduct R V W) (tensorRep ρ σ (g * x)) := rfl
  rw [h, tensorRep_apply, Bialgebra.comul_mul, hg.comul_eq_tmul_self]
  exact key _

/-- The quantum character is additive over direct sums: for the representation on `V × W` in
which `a` acts by `ρ a` on the first summand and by `σ a` on the second, it is the sum of the
quantum characters of `ρ` and `σ`. -/
theorem quantumCharacter_prod_add (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (g : A) :
    quantumCharacter ((LinearMap.prodMapAlgHom R V W).comp (ρ.prod σ)) g =
      quantumCharacter ρ g + quantumCharacter σ g := by
  ext x
  rw [LinearMap.add_apply, quantumCharacter_eq_quantumTrace, quantumCharacter_eq_quantumTrace,
    quantumCharacter_eq_quantumTrace]
  have h := Hopf.quantumTrace_prodRep ρ σ g (ρ x) (σ x)
  rw [← prodRep_apply] at h
  exact h

end CharacterTensor

section CharacterModels

variable {R : Type*} [CommRing R]

/-- In the two-dimensional representation of Sweedler's algebra the quantum character at `g`
takes the values `0`, `2`, `0`, `0` on the basis `1`, `g`, `x`, `g x`: it is twice the
coordinate along `g`. -/
theorem quantumCharacter_sweedler_rep_g :
    quantumCharacter Sweedler.rep (Sweedler.g : Sweedler R) 1 = 0 ∧
      quantumCharacter Sweedler.rep (Sweedler.g : Sweedler R) Sweedler.g = 2 ∧
      quantumCharacter Sweedler.rep (Sweedler.g : Sweedler R) Sweedler.x = 0 ∧
      quantumCharacter Sweedler.rep (Sweedler.g : Sweedler R) (Sweedler.g * Sweedler.x) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact (Sweedler.trace_rep_g_mul _).trans (by simp)

/-- The quantum character depends on the element at which it is taken: over `ℚ`, in the
two-dimensional representation of Sweedler's algebra, the ordinary character (taken at `1`) has
the value `2` at the unit and the quantum character at the pivotal element `g` the value `0`
there, so the two functionals differ. -/
theorem quantumCharacter_sweedler_rep_one_ne :
    quantumCharacter Sweedler.rep (1 : Sweedler ℚ) ≠
      quantumCharacter Sweedler.rep (Sweedler.g : Sweedler ℚ) := by
  intro h
  have h1 := LinearMap.congr_fun h 1
  rw [quantumCharacter_one_apply, (quantumCharacter_sweedler_rep_g (R := ℚ)).1,
    Sweedler.trace_rep_one] at h1
  norm_num at h1

end CharacterModels

/-! ### Spherical elements -/

section Spherical

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- A pivotal element that is its own inverse is spherical. -/
theorem isSphericalElem_of_mul_self_eq_one {w : A} (hw : IsPivotalElem R w) (h : w * w = 1) :
    IsSphericalElem R w := by
  have hS : antipode R w = w := by
    calc antipode R w = antipode R w * (w * w) := by rw [h, mul_one]
      _ = w := by rw [← mul_assoc, hw.isGroupLikeElem.antipode_mul_cancel, one_mul]
  exact { toIsPivotalElem := hw, quantumTrace_eq := fun n ρ θ _ => by rw [hS] }

/-- When the antipode is an involution the unit is spherical. -/
theorem isSphericalElem_one_of_involutive (h : ∀ x : A, antipode R (antipode R x) = x) :
    IsSphericalElem R (1 : A) :=
  isSphericalElem_of_mul_self_eq_one (isPivotalElem_one_iff_involutive.mpr h) (one_mul 1)

/-- The product of a spherical element with a central group-like involution is spherical. -/
theorem isSphericalElem_mul_of_central {w c : A} (hw : IsSphericalElem R w)
    (hc : IsGroupLikeElem R c) (hcc : ∀ x : A, c * x = x * c) (h : c * c = 1) :
    IsSphericalElem R (w * c) := by
  have hS : antipode R c = c := by
    calc antipode R c = antipode R c * (c * c) := by rw [h, mul_one]
      _ = c := by rw [← mul_assoc, hc.antipode_mul_cancel, one_mul]
  refine { toIsPivotalElem := isPivotalElem_mul_of_central hw.toIsPivotalElem hc hcc,
           quantumTrace_eq := fun n ρ θ hθ => ?_ }
  have h1 := hw.quantumTrace_eq n ρ (ρ c ∘ₗ θ) (fun a => by
    rw [LinearMap.comp_assoc, hθ a, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      ← Module.End.mul_eq_comp (ρ c), ← Module.End.mul_eq_comp (ρ a), ← map_mul, ← map_mul, hcc a])
  rw [antipode_mul_antidistrib, hS, hcc]
  simpa [quantumTraceB, Module.End.mul_eq_comp, LinearMap.comp_assoc] using h1

end Spherical

section SphericalRing

variable {R A V : Type*} [CommRing R] [Ring A] [HopfAlgebra R A] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]

/-- The trace condition of a spherical element holds in every representation on a finite free
module, not only on the modules `Rⁿ`. -/
theorem quantumTrace_eq_of_isSphericalElem {w : A} (hw : IsSphericalElem R w)
    (ρ : A →ₐ[R] Module.End R V) (θ : Module.End R V) (hθ : ∀ a : A, θ ∘ₗ ρ a = ρ a ∘ₗ θ) :
    quantumTraceB ρ w θ = quantumTraceB ρ (antipode R w) θ := by
  classical
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty (V ≃ₗ[R] (Fin n → R)) :=
    ⟨_, ⟨((Module.Free.chooseBasis R V).reindex (Fintype.equivFin _)).equivFun⟩⟩
  let σ : A →ₐ[R] Module.End R (Fin n → R) := (e.conjAlgEquiv R).toAlgHom.comp ρ
  have hσ : ∀ a, σ a = e.conj (ρ a) := fun a => rfl
  have h := hw.quantumTrace_eq n σ (e.conj θ) (fun a => by
    rw [hσ, ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp, hθ a])
  rwa [quantumTrace_conj ρ σ e hσ, quantumTrace_conj ρ σ e hσ] at h

/-- Over a field, and for a unit `w`, the predicate is the definition of a spherical Hopf algebra
`(A, w)` by three conditions: `S (S a) = w a w⁻¹`, `Δ w = w ⊗ w`, and `tr (θ w) = tr (θ w⁻¹)` for
every finite-dimensional module `V` and every endomorphism `θ` of the module `V`. -/
theorem isSphericalElem_unit_iff.{u, v} {k : Type u} {A : Type v} [Field k] [Ring A]
    [HopfAlgebra k A] (w : Aˣ) :
    IsSphericalElem k (w : A) ↔
      (∀ a : A, antipode k (antipode k a) = w * a * ↑w⁻¹) ∧
      Coalgebra.comul (R := k) (w : A) = (w : A) ⊗ₜ[k] (w : A) ∧
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (ρ : A →ₐ[k] Module.End k V) (θ : Module.End k V),
        (∀ a : A, θ ∘ₗ ρ a = ρ a ∘ₗ θ) →
          LinearMap.trace k V (θ ∘ₗ ρ w) = LinearMap.trace k V (θ ∘ₗ ρ ↑w⁻¹) := by
  have key : IsGroupLikeElem k (w : A) → antipode k (w : A) = ↑w⁻¹ := fun hw =>
    Units.eq_inv_of_mul_eq_one_left hw.mul_antipode_cancel
  constructor
  · intro h
    have hp := (isPivotalElem_unit_iff w).1 h.toIsPivotalElem
    refine ⟨hp.2, hp.1, fun V _ _ _ ρ θ hθ => ?_⟩
    have h1 := quantumTrace_eq_of_isSphericalElem h ρ θ hθ
    rwa [quantumTrace_eq_trace_comp, quantumTrace_eq_trace_comp,
      key h.toIsPivotalElem.isGroupLikeElem] at h1
  · rintro ⟨h1, h2, h3⟩
    have hp : IsPivotalElem k (w : A) := (isPivotalElem_unit_iff w).2 ⟨h2, h1⟩
    refine ⟨hp, fun n ρ θ hθ => ?_⟩
    rw [quantumTrace_eq_trace_comp, quantumTrace_eq_trace_comp, key hp.isGroupLikeElem]
    exact h3 (Fin n → k) ρ θ hθ

/-- At a spherical element a representation and its dual have the same quantum dimension:
the traces of `w` and of its inverse agree. -/
theorem quantumDim_antipode_of_isSphericalElem {w : A} (hw : IsSphericalElem R w)
    (ρ : A →ₐ[R] Module.End R V) : quantumDim ρ (antipode R w) = quantumDim ρ w :=
  (quantumTrace_eq_of_isSphericalElem hw ρ LinearMap.id (fun a => by
    rw [LinearMap.id_comp, LinearMap.comp_id])).symm

end SphericalRing

section SphericalModels

/-- Sweedler's Hopf algebra with its generator `g` is spherical, over any commutative ring. -/
theorem isSphericalElem_sweedler_g (R : Type*) [CommRing R] :
    IsSphericalElem R (Sweedler.g : Sweedler R) :=
  isSphericalElem_of_mul_self_eq_one (isPivotalElem_sweedler_g R) Sweedler.g_mul_g

/-- The unit of Sweedler's Hopf algebra over `ℚ` is not spherical: it is not pivotal. -/
theorem not_isSphericalElem_sweedler_one (a : Sweedler ℚ) (ha : a = 1) :
    ¬ IsSphericalElem ℚ a := fun h =>
  not_isPivotalElem_sweedler_one a ha h.toIsPivotalElem

/-- In the Laurent polynomial Hopf algebra over `ℚ` the pivotal element `T` is not spherical:
in the character `T ↦ 2` the traces of `T` and of its inverse are `2` and `1/2`. -/
theorem not_isSphericalElem_laurent_T :
    ¬ IsSphericalElem ℚ (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) := by
  intro h
  have h2 := h.quantumTrace_eq 1
    ((Algebra.ofId ℚ (Module.End ℚ (Fin 1 → ℚ))).comp
      (Laurent.evalUnit (Units.mk0 (2 : ℚ) two_ne_zero))) LinearMap.id
    (fun a => by rw [LinearMap.id_comp, LinearMap.comp_id])
  rw [quantumTrace_scalarRep, quantumTrace_scalarRep, LaurentPolynomial.antipode_T,
    Laurent.evalUnit_T, Laurent.evalUnit_T] at h2
  norm_num at h2

/-- A ribbon Hopf algebra is spherical: the balanced element `u v⁻¹`, with Drinfeld element `u`
and ribbon element `v`, is a spherical element. -/
theorem isSphericalElem_balancingElement {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : TensorProduct k A A} {v : A} (hv : IsRibbonElement k R v) :
    IsSphericalElem k (balancingElement k R v) :=
  hv.isSphericalElem_balancingElement

/-- In a group algebra a central group element of square `1` is spherical; in particular the
unit is: a group algebra is an involutory Hopf algebra. -/
theorem isSphericalElem_monoidAlgebra_of {R G : Type*} [CommSemiring R] [Group G] {g : G}
    (hc : ∀ h : G, g * h = h * g) (h : g * g = 1) : IsSphericalElem R (MonoidAlgebra.of R G g) :=
  Hopf.isSphericalElem_of_of_mul_self hc h

/-- The group algebra over `ℚ` of the symmetric group on three letters, a cocommutative
involutory Hopf algebra, is spherical with the unit group element. -/
theorem isSphericalElem_monoidAlgebra_perm_one :
    IsSphericalElem ℚ (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) 1) :=
  isSphericalElem_monoidAlgebra_of (fun h => by rw [one_mul, mul_one]) (one_mul 1)

/-- Over `𝔽₂` a generator of the cyclic group of order four is spherical in the group algebra,
although it is not its own inverse: on an endomorphism commuting with the action the two traces
differ by the trace of a nilpotent map. -/
theorem isSphericalElem_monoidAlgebra_charTwo :
    IsSphericalElem (ZMod 2)
      (MonoidAlgebra.of (ZMod 2) (Multiplicative (ZMod 4)) (Multiplicative.ofAdd 1)) := by
  have hg := isPivotalElem_of_of_central (R := ZMod 2)
    (g := Multiplicative.ofAdd (1 : ZMod 4)) fun k => mul_comm _ k
  refine { hg with quantumTrace_eq := fun n ρ θ hθ => ?_ }
  set a := MonoidAlgebra.of (ZMod 2) (Multiplicative (ZMod 4)) (Multiplicative.ofAdd 1) with ha
  have h4 : a ^ 4 = 1 := by
    rw [ha, ← map_pow, show (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 by decide, map_one]
  have hb : antipode (ZMod 2) a = a ^ 3 := by
    have := hg.isGroupLikeElem.antipode_mul_cancel
    linear_combination a ^ 3 * this - antipode (ZMod 2) a * h4
  have h2 : (2 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 4))) = 0 := by
    have h : algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 4))) 2 = 2 :=
      map_ofNat _ 2
    rw [← h, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hx : ρ (a - antipode (ZMod 2) a) ^ 2 = 0 := by
    rw [← map_pow, show (a - antipode (ZMod 2) a) ^ 2 = 0 by
      rw [hb]; linear_combination (a ^ 2 - a ^ 4) * h2 + a ^ 2 * h4, map_zero]
  have hc : Commute (ρ (a - antipode (ZMod 2) a)) θ := (hθ _).symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : IsNilpotent (ρ (a - antipode (ZMod 2) a) * θ) :=
    hc.isNilpotent_mul_right ⟨2, hx⟩
  have ht := (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [map_sub, sub_mul, map_sub] at ht
  exact sub_eq_zero.1 ht

/-- Over `ℚ` a generator of the cyclic group of order four is not spherical in the group algebra,
although every character with rational values sends it to a square root of one. -/
theorem not_isSphericalElem_monoidAlgebra_four :
    ¬ IsSphericalElem ℚ
      (MonoidAlgebra.of ℚ (Multiplicative (ZMod 4)) (Multiplicative.ofAdd 1)) := by
  intro h
  let J : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![0, -1; 1, 0]
  have hJ : J ^ 4 = 1 := by
    simp [J, pow_succ, ← Matrix.toLin'_mul, Module.End.mul_eq_comp, Module.End.one_eq_id,
      ← Matrix.toLin'_one, Matrix.one_fin_two]
  let F : Multiplicative (ZMod 4) →* Module.End ℚ (Fin 2 → ℚ) :=
    { toFun := fun a => J ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hJ, pow_add] }
  set a := MonoidAlgebra.of ℚ (Multiplicative (ZMod 4)) (Multiplicative.ofAdd 1) with ha
  have hJa : MonoidAlgebra.lift ℚ (Module.End ℚ (Fin 2 → ℚ)) _ F a = J := by
    rw [ha, MonoidAlgebra.lift_of]; exact pow_one J
  have h1 := h.quantumTrace_eq 2 (MonoidAlgebra.lift ℚ _ _ F) J (fun x => by
    have hc : Commute a x := mul_comm a x
    have := hc.map (MonoidAlgebra.lift ℚ (Module.End ℚ (Fin 2 → ℚ)) _ F)
    rw [hJa] at this; exact this.eq)
  have hb : MonoidAlgebra.lift ℚ (Module.End ℚ (Fin 2 → ℚ)) _ F (antipode ℚ a) * J = 1 := by
    conv_lhs => rw [← hJa, ← map_mul, h.isGroupLikeElem.antipode_mul_cancel, map_one]
  rw [quantumTraceB, quantumTraceB, hJa, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    hb] at h1
  simp [J, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
    Matrix.trace_fin_two] at h1
  norm_num at h1

/-- If a group element is spherical in the group algebra, every character of the group with
values in the ground ring sends it to a square root of `1`. -/
theorem monoidHom_mul_self_of_isSphericalElem {R G : Type*} [CommRing R] [Group G] {g : G}
    (hg : IsSphericalElem R (MonoidAlgebra.of R G g)) (χ : G →* R) : χ g * χ g = 1 :=
  hg.monoidHom_mul_self χ

end SphericalModels

end Sanity

end QuantumTrace

end Hopf

namespace ComplementaryLemmas.PivotalElements

open Hopf HopfAlgebra

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- Over a field the pivotal elements are the elements of the bundled pivotal elements
`HopfAlgebra.PivotalElement`. -/
theorem isPivotalElem_iff_exists_pivotalElement (g : A) :
    IsPivotalElem k g ↔ ∃ p : PivotalElement k A, p.val = g := by
  refine ⟨fun h => ⟨⟨g, h.isGroupLikeElem, h.antipode_antipode⟩, rfl⟩, ?_⟩
  rintro ⟨p, rfl⟩
  exact ⟨p.isGroupLikeElem, p.antipode_antipode⟩

/-- The quantum trace of an endomorphism of a finite-dimensional representation is that of
`HopfAlgebra.FDRep.quantumTrace`. -/
theorem quantumTraceB_eq_quantumTrace (p : PivotalElement k A) {X : HopfAlgebra.FDRep k A}
    (f : X ⟶ X) : quantumTraceB X.ρ p.val f.toLinearMap = HopfAlgebra.FDRep.quantumTrace p f :=
  rfl

end ComplementaryLemmas.PivotalElements
