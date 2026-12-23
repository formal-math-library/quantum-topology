/-
The ring of integral homology 3-spheres under connected sum: tests.
-/
import Canon.HomologySphere.ConnectedSumRing
import Canon.HomologySphere.FreeModule
import Canon.HomologySphere.HomeoClass.Sanity
import Canon.Lemmas.HomologySphere.HomeoClass
import Canon.Lemmas.HomologySphere.SumRing
import Canon.Manifold3.ConnectedSum.Sanity
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests for the ring `ℤ𝓜` of integral homology spheres

`HomologySphere.IsConnectedSumRing R ι` is the characteristic property of the ring `ℤ𝓜`.  A
ring with the property exists exactly when the connected sum is a monoid operation on `𝓜`, and
then the monoid ring of `𝓜` is one.  The tests are of three kinds.

* The helper `HomologySphere.IsSumRing`, the same property for any set with a sum relation, is
  tested on models: monoid rings and the polynomial ring have it; rings with a family that is
  not a basis, or that multiplies by another rule, do not; it determines the ring up to a unique
  isomorphism.
* The helper `HomologySphere.HomeoClass.IsSum`, connected sum on the set `𝓜`: the 3-sphere is a
  unit on both sides, the sum does not depend on the order, the 3-sphere is not a sum of two
  Poincaré homology spheres.
* The ring `ℤ𝓜`: in every ring with the property the 3-sphere gives the unit, the ring is
  commutative, the Poincaré homology sphere does not give the unit; the ring is unique up to a
  unique isomorphism, it is the monoid ring of `𝓜` under connected sum, and its ring
  homomorphisms to a ring `A` are the multiplicative invariants with values in `A`; the ring `ℤ`
  with the values of the augmentation is not it, nor is the ring itself with its basis negated
  or with two basis elements exchanged.

Four tests of the third kind state a fact on a model or on connected sums together with what it
gives in the ring `ℤ𝓜`: the unit (`map_sphere`), the order of the factors (`mul_comm`), the
existence of sums (`exists_isSum`) and a ring of rank one (`not_isConnectedSumRing_int`).
-/

namespace HomologySphere.ConnectedSumRingSanity

open scoped Manifold ContDiff

open Manifold3 Polynomial

universe u

/-! ### Rings of a sum relation -/

/-- Example. The monoid ring `ℤ[G]` of a monoid `G`, with the family of the elements of `G`, is
the ring of the graph of the multiplication of `G`. -/
theorem isSumRing_monoidAlgebra (G : Type*) [Monoid G] :
    IsSumRing (fun x y z : G => x * y = z) (MonoidAlgebra ℤ G) (MonoidAlgebra.of ℤ G) :=
  ⟨⟨MonoidAlgebra.basis G ℤ, by
    funext g
    simp [MonoidAlgebra.basis, MonoidAlgebra.of_apply]⟩, fun x y => ⟨x * y, rfl⟩,
    fun x y z h => by rw [← h, map_mul]⟩

/-- Example. The group ring of the symmetric group on three letters, which is not commutative,
with the family of the permutations: the product of two members of the family is taken in the
order of the sum. -/
theorem isSumRing_monoidAlgebra_perm :
    IsSumRing (fun x y z : Equiv.Perm (Fin 3) => x * y = z)
      (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) (MonoidAlgebra.of ℤ (Equiv.Perm (Fin 3))) :=
  isSumRing_monoidAlgebra _

/-- Example. The polynomial ring `ℤ[X]`, with the family of the powers of `X`, is the ring of
the graph of the addition of natural numbers. -/
theorem isSumRing_polynomial :
    IsSumRing (fun a b c : ℕ => a + b = c) ℤ[X] (fun n => (X : ℤ[X]) ^ n) :=
  ⟨⟨Polynomial.basisMonomials ℤ, by
    funext n
    simp [Polynomial.coe_basisMonomials, Polynomial.X_pow_eq_monomial]⟩, fun a b => ⟨a + b, rfl⟩,
    fun a b c h => (pow_add X a b).symm.trans (congrArg (fun n => (X : ℤ[X]) ^ n) h)⟩

/-- Values. In every ring of the graph of the addition of natural numbers, the member of index
`0` is the unit, every member is a power of the member of index `1`, and the product of the
members of indices `2` and `3` is the member of index `5`. -/
theorem eq_pow_of_isSumRing_nat {R : Type*} [Ring R] {ι : ℕ → R}
    (h : IsSumRing (fun a b c : ℕ => a + b = c) R ι) :
    ι 0 = 1 ∧ (∀ n, ι n = ι 1 ^ n) ∧ ι 2 * ι 3 = ι 5 := by
  have h0 : ι 0 = 1 := h.eq_one fun x => Nat.zero_add x
  refine ⟨h0, fun n => ?_, h.mul_eq 2 3 5 rfl⟩
  induction n with
  | zero => rw [h0, pow_zero]
  | succ n ih => rw [pow_succ, ← ih, h.mul_eq n 1 (n + 1) rfl]

/-- Non-example. The ring `ℤ` with the constant family `1` is not the ring of the graph of the
addition of natural numbers: products follow the sums, but the family is not a basis. -/
theorem not_isSumRing_int :
    ¬ IsSumRing (fun a b c : ℕ => a + b = c) ℤ (fun _ => 1) :=
  fun h => absurd (h.injective (a₁ := 0) (a₂ := 1) rfl) (by norm_num)

/-- Non-example. The polynomial ring `ℤ[X]` with the family of the even powers of `X` is not the
ring of the graph of the addition of natural numbers: products follow the sums and the family is
linearly independent, but it does not span, since `X` is not a combination of even powers. -/
theorem not_isSumRing_polynomial_even :
    ¬ IsSumRing (fun a b c : ℕ => a + b = c) ℤ[X] (fun n => (X : ℤ[X]) ^ (2 * n)) := by
  intro h
  have hX : (X : ℤ[X]) ∈ Submodule.span ℤ (Set.range fun n => (X : ℤ[X]) ^ (2 * n)) := by
    rw [h.span_range]
    exact Submodule.mem_top
  have key : ∀ p ∈ Submodule.span ℤ (Set.range fun n => (X : ℤ[X]) ^ (2 * n)),
      p.eval 1 = p.eval (-1) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨n, rfl⟩ := hp
      simp [pow_mul]
    | zero => simp
    | add p q _ _ hp hq => simp [hp, hq]
    | smul c p _ hp => simp [hp]
  have := key X hX
  norm_num at this

/-- Non-example. The polynomial ring `ℤ[X]` with the family of the powers of `X` is not the ring
of the graph of the multiplication of natural numbers: `X * X` is `X ^ 2`, not `X ^ (1 * 1)`. -/
theorem not_isSumRing_polynomial_mul :
    ¬ IsSumRing (fun a b c : ℕ => a * b = c) ℤ[X] (fun n => (X : ℤ[X]) ^ n) := by
  intro h
  have h1 : (X : ℤ[X]) ^ 1 * X ^ 1 = X ^ 1 := h.mul_eq 1 1 1 rfl
  have h2 := congrArg (Polynomial.eval 2) h1
  norm_num at h2

/-- Non-example. A relation in which a pair has no sum has no ring: the polynomial ring `ℤ[X]`
with the family of the powers of `X` is not the ring of the relation `a + b = c ∧ b = 0` on
natural numbers, although its products follow the relation. -/
theorem not_isSumRing_polynomial_partial :
    ¬ IsSumRing (fun a b c : ℕ => a + b = c ∧ b = 0) ℤ[X] (fun n => (X : ℤ[X]) ^ n) := by
  intro h
  obtain ⟨z, -, hz⟩ := h.exists_sum 0 1
  exact one_ne_zero hz

/-- Non-example. A relation with two sums of one pair has no ring: no ring with a family is the
ring of the relation `a + b = c ∨ c = 0` on natural numbers. -/
theorem not_isSumRing_two_sums {R : Type*} [Ring R] (ι : ℕ → R) :
    ¬ IsSumRing (fun a b c : ℕ => a + b = c ∨ c = 0) R ι :=
  fun h => absurd (h.sum_unique (x := 1) (y := 1) (z := 2) (z' := 0) (Or.inl rfl) (Or.inr rfl))
    (by norm_num)

/-- The family of a ring of a sum relation is closed under products, and the relation is
single-valued. -/
theorem exists_mul_eq {X : Type*} {S : X → X → X → Prop} {R : Type*} [Ring R] {ι : X → R}
    (h : IsSumRing S R ι) :
    (∀ x y, ∃ z, ι x * ι y = ι z) ∧ ∀ x y z z', S x y z → S x y z' → z = z' :=
  ⟨fun x y => (h.exists_mul_eq x y).imp fun _ hz => hz.2, fun _ _ _ _ hz hz' =>
    h.sum_unique hz hz'⟩

/-- Uniqueness. Two rings of the same sum relation are isomorphic, by exactly one ring
isomorphism which carries the family of the first to the family of the second. -/
theorem existsUnique_ringEquiv_of_isSumRing {X : Type*} {S : X → X → X → Prop} {R R' : Type*}
    [Ring R] [Ring R'] {ι : X → R} {ι' : X → R'} (h : IsSumRing S R ι)
    (h' : IsSumRing S R' ι') :
    ∃! φ : R ≃+* R', ∀ x, φ (ι x) = ι' x :=
  h.existsUnique_ringEquiv h'

/-- The ring of the graph of the multiplication of a monoid `G` is the monoid ring: every such
ring is isomorphic to `ℤ[G]` by exactly one isomorphism which carries the family to the
elements of `G`. -/
theorem existsUnique_ringEquiv_monoidAlgebra {G : Type*} [Monoid G] {R : Type*} [Ring R]
    {ι : G → R} (h : IsSumRing (fun x y z : G => x * y = z) R ι) :
    ∃! φ : R ≃+* MonoidAlgebra ℤ G, ∀ g, φ (ι g) = MonoidAlgebra.of ℤ G g :=
  h.existsUnique_ringEquiv (isSumRing_monoidAlgebra G)

/-! ### Connected sums of elements of `𝓜` -/

/-- The element of the 3-sphere is given by the unit sphere of `ℝ⁴` with any orientation. -/
theorem sphere_eq_mk
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    HomeoClass.sphere =
      HomeoClass.mk { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o }
        isIntegralHomologySphere_unitSphere :=
  (HomeoClassSanity.mk_sphere_eq o).symm

/-- The unit law. Every element of `𝓜` is a connected sum of itself and the element of the
3-sphere: a 3-manifold is a connected sum of itself and a 3-sphere. -/
theorem isSum_sphere_right (x : HomeoClass) : HomeoClass.IsSum x HomeoClass.sphere x := by
  obtain ⟨M, hM, rfl⟩ := HomeoClassSanity.exists_mk_eq x
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ⟨M, _, M, hM, isIntegralHomologySphere_unitSphere, hM,
    ConnectedSumTest.isConnectedSum_sphere_right M.orientation (Manifold.sphereOrientation 3),
    rfl, rfl, rfl⟩

/-- Connected sums of elements of `𝓜` do not depend on the order of the summands. -/
theorem isSum_comm {x y z : HomeoClass} (h : HomeoClass.IsSum x y z) : HomeoClass.IsSum y x z := by
  obtain ⟨M, N, P, hM, hN, hP, hs, rfl, rfl, rfl⟩ := h
  exact ⟨N, M, P, hN, hM, hP, ConnectedSumTest.isConnectedSum_symm hs, rfl, rfl, rfl⟩

/-- The unit law on the other side. -/
theorem isSum_sphere_left (x : HomeoClass) : HomeoClass.IsSum HomeoClass.sphere x x :=
  isSum_comm (isSum_sphere_right x)

/-- The 3-sphere is prime. If the element of the 3-sphere is a connected sum of `x` and `y`, then
the integral homology spheres which give `x` are homeomorphic to the 3-sphere, or those which
give `y` are. -/
theorem nonempty_homeomorph_of_isSum_sphere {x y : HomeoClass}
    (h : HomeoClass.IsSum x y HomeoClass.sphere) :
    (∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : IsIntegralHomologySphere (𝓡 3) M.carrier), HomeoClass.mk M hM = x →
        Nonempty (M.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∨
      ∀ (N : BordismB.ClosedOrientedManifold 3)
        (hN : IsIntegralHomologySphere (𝓡 3) N.carrier), HomeoClass.mk N hN = y →
          Nonempty (N.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨M', N', P', hM', hN', hP', hs, rfl, rfl, hP⟩ := h
  obtain ⟨e⟩ := HomeoClass.nonempty_homeomorph_of_mk_eq hP
  have : ConnectedSpace M'.carrier := hM'.2.2.2.2.1
  have : ConnectedSpace N'.carrier := hN'.2.2.2.2.1
  have hset : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 = {x | ‖x‖ = 1} := by
    ext x
    simp
  rcases ConnectedSumTest.nonempty_homeomorph_sphere_three_of_isIrreducible
      (forall_bicollar_exists_ball_of_homeomorph e.symm fun _ hc =>
        exists_ball_of_bicollar_sphere hc) hs with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
  · refine Or.inl fun M hM hx => ?_
    obtain ⟨f⟩ := HomeoClass.nonempty_homeomorph_of_mk_eq hx
    exact ⟨(f.trans g).trans (Homeomorph.setCongr hset.symm)⟩
  · refine Or.inr fun N hN hy => ?_
    obtain ⟨f⟩ := HomeoClass.nonempty_homeomorph_of_mk_eq hy
    exact ⟨(f.trans g).trans (Homeomorph.setCongr hset.symm)⟩

/-- Non-example. The element of the 3-sphere is not a connected sum of two elements of the
Poincaré homology sphere, whatever its orientations. -/
theorem not_isSum_poincare_poincare_sphere (o o' : Manifold.Orientation (𝓡 3) PoincareSphere) :
    ¬ HomeoClass.IsSum
      (HomeoClass.mk { carrier := PoincareSphere, orientation := o }
        isIntegralHomologySphere_poincare)
      (HomeoClass.mk { carrier := PoincareSphere, orientation := o' }
        isIntegralHomologySphere_poincare) HomeoClass.sphere := by
  intro h
  rcases nonempty_homeomorph_of_isSum_sphere h with h1 | h1
  · exact PoincareSphere.not_nonempty_homeomorph_sphere (h1 _ _ rfl)
  · exact PoincareSphere.not_nonempty_homeomorph_sphere (h1 _ _ rfl)

/-! ### The ring of integral homology spheres -/

section Ring

variable {R : Type*} [Ring R] {ι : HomeoClass → R}

/-- The product of the basis elements of two integral homology spheres is the basis element of
each of their connected sums. -/
theorem map_mk_mul_map_mk (h : IsConnectedSumRing R ι) (M N P : BordismB.ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hN : IsIntegralHomologySphere (𝓡 3) N.carrier)
    (hP : IsIntegralHomologySphere (𝓡 3) P.carrier)
    (hs : IsConnectedSum M.orientation N.orientation P.orientation) :
    ι (HomeoClass.mk M hM) * ι (HomeoClass.mk N hN) = ι (HomeoClass.mk P hP) :=
  h.mul_eq _ _ _ ⟨M, N, P, hM, hN, hP, hs, rfl, rfl, rfl⟩

/-- The unit. The 3-sphere is a unit for the connected sum on both sides: every element `x` of
`𝓜` is a connected sum of the element of the 3-sphere and `x`, and of `x` and the element of
the 3-sphere.  So the basis element of the 3-sphere is the unit of every ring of integral
homology spheres. -/
theorem map_sphere :
    (∀ x : HomeoClass, HomeoClass.IsSum HomeoClass.sphere x x ∧
        HomeoClass.IsSum x HomeoClass.sphere x) ∧
      ∀ {R : Type u} [Ring R] {ι : HomeoClass → R},
        IsConnectedSumRing R ι → ι HomeoClass.sphere = 1 :=
  ⟨fun x => ⟨isSum_sphere_left x, isSum_sphere_right x⟩,
    fun h => IsSumRing.eq_one h isSum_sphere_left⟩

/-- The order of the factors. In the ring of a sum relation the product of two members of the
family is taken in the order of the sum: the group ring of the symmetric group on three letters,
which is not commutative, is the ring of the graph of its multiplication.  Connected sums do not
depend on the order of the summands, so every ring of integral homology spheres is
commutative. -/
theorem mul_comm :
    IsSumRing (fun x y z : Equiv.Perm (Fin 3) => x * y = z)
        (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) (MonoidAlgebra.of ℤ (Equiv.Perm (Fin 3))) ∧
      ∀ {R : Type u} [Ring R] {ι : HomeoClass → R},
        IsConnectedSumRing R ι → ∀ a b : R, a * b = b * a :=
  ⟨isSumRing_monoidAlgebra_perm, fun h a b =>
    IsSumRing.mul_comm h (fun _ _ _ => isSum_comm) a b⟩

/-- Every two elements have a sum. A relation in which a pair has no sum has no ring: the
polynomial ring `ℤ[X]` with the powers of `X` is not the ring of the relation `a + b = c ∧ b = 0`
on natural numbers, although its products follow the relation.  If a ring of integral homology
spheres exists, every two elements of `𝓜` have a connected sum in `𝓜`. -/
theorem exists_isSum :
    ¬ IsSumRing (fun a b c : ℕ => a + b = c ∧ b = 0) ℤ[X] (fun n => (X : ℤ[X]) ^ n) ∧
      ∀ {R : Type u} [Ring R] {ι : HomeoClass → R},
        IsConnectedSumRing R ι → ∀ x y, ∃ z, HomeoClass.IsSum x y z :=
  ⟨not_isSumRing_polynomial_partial, fun h => h.exists_sum⟩

/-- Value. The basis element of the Poincaré homology sphere, with any orientation, is not the
unit, and it is its own product with the basis element of the 3-sphere. -/
theorem map_poincare (h : IsConnectedSumRing R ι)
    (o : Manifold.Orientation (𝓡 3) PoincareSphere) :
    ι (HomeoClass.mk { carrier := PoincareSphere, orientation := o }
        isIntegralHomologySphere_poincare) ≠ 1 ∧
      ι HomeoClass.sphere * ι (HomeoClass.mk { carrier := PoincareSphere, orientation := o }
        isIntegralHomologySphere_poincare) =
        ι (HomeoClass.mk { carrier := PoincareSphere, orientation := o }
          isIntegralHomologySphere_poincare) := by
  refine ⟨fun e => ?_, by rw [map_sphere.2 h, one_mul]⟩
  rw [← map_sphere.2 h] at e
  exact HomeoClass.mk_poincare_ne_mk_unitSphere o _ (IsSumRing.injective h e)

/-- If the ring of integral homology spheres exists, connected sums are well defined: two
connected sums of the same two integral homology spheres are related by an
orientation-preserving homeomorphism. -/
theorem exists_homeomorphPreserves (h : IsConnectedSumRing R ι)
    (M N P P' : BordismB.ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hN : IsIntegralHomologySphere (𝓡 3) N.carrier)
    (hP : IsIntegralHomologySphere (𝓡 3) P.carrier)
    (hP' : IsIntegralHomologySphere (𝓡 3) P'.carrier)
    (hs : IsConnectedSum M.orientation N.orientation P.orientation)
    (hs' : IsConnectedSum M.orientation N.orientation P'.orientation) :
    ∃ f : P.carrier ≃ₜ P'.carrier, P.orientation.HomeomorphPreserves P'.orientation f :=
  (HomeoClassSanity.mk_eq_mk_iff P P' hP hP').1
    (IsSumRing.sum_unique h ⟨M, N, P, hM, hN, hP, hs, rfl, rfl, rfl⟩
      ⟨M, N, P', hM, hN, hP', hs', rfl, rfl, rfl⟩)

/-- Uniqueness. Two rings of integral homology spheres are isomorphic, by exactly one ring
isomorphism which carries the basis of the first to the basis of the second. -/
theorem existsUnique_ringEquiv {R' : Type*} [Ring R'] {ι' : HomeoClass → R'}
    (h : IsConnectedSumRing R ι) (h' : IsConnectedSumRing R' ι') :
    ∃! φ : R ≃+* R', ∀ x, φ (ι x) = ι' x :=
  IsSumRing.existsUnique_ringEquiv h h'

/-- The universal property. A multiplicative invariant of integral homology spheres with values
in a ring `A`, that is a function `J` on `𝓜` with value `1` at the 3-sphere which sends
connected sums to products, is the same as a ring homomorphism out of the ring of integral
homology spheres: exactly one ring homomorphism sends each basis element `ι x` to `J x`. -/
theorem existsUnique_ringHom (h : IsConnectedSumRing R ι) {A : Type*} [Ring A]
    (J : HomeoClass → A) (hJ₁ : J HomeoClass.sphere = 1)
    (hJ : ∀ x y z, HomeoClass.IsSum x y z → J x * J y = J z) :
    ∃! φ : R →+* A, ∀ x, φ (ι x) = J x :=
  IsSumRing.existsUnique_ringHom h J hJ (map_sphere.2 h) hJ₁

/-- The augmentation. Exactly one ring homomorphism to `ℤ` sends every basis element to `1`:
it sends a linear combination of integral homology spheres to the sum of its coefficients. -/
theorem existsUnique_augmentation (h : IsConnectedSumRing R ι) :
    ∃! ε : R →+* ℤ, ∀ x, ε (ι x) = 1 :=
  existsUnique_ringHom h (fun _ => 1) rfl fun _ _ _ _ => one_mul 1

/-- Non-example: a ring of rank one. The ring `ℤ` with the constant family `1` is not the ring
of the graph of the addition of natural numbers: its products follow the sums and the family
spans, but it is not a basis.  Nor is it the ring of integral homology spheres, where the family
would be the values of the augmentation: the Poincaré homology sphere and the 3-sphere give two
basis elements. -/
theorem not_isConnectedSumRing_int :
    ¬ IsSumRing (fun a b c : ℕ => a + b = c) ℤ (fun _ => 1) ∧
      ¬ IsConnectedSumRing ℤ (fun _ => 1) := by
  refine ⟨not_isSumRing_int, fun h => ?_⟩
  obtain ⟨o⟩ := nonempty_orientation_poincare
  exact HomeoClass.mk_poincare_ne_mk_unitSphere o (Manifold.sphereOrientation 3)
    (IsSumRing.injective h rfl)

/-- Non-example. The family of a ring of integral homology spheres with its signs changed does
not make the same ring a ring of integral homology spheres: the unit would be the 3-sphere and
its negative. -/
theorem not_isConnectedSumRing_neg (h : IsConnectedSumRing R ι) :
    ¬ IsConnectedSumRing R (fun x => -ι x) := by
  intro h'
  have h1 : ι HomeoClass.sphere = 1 := map_sphere.2 h
  have h2 : -ι HomeoClass.sphere = 1 := map_sphere.2 h'
  obtain ⟨b, hb⟩ := h.exists_basis
  have h3 : (2 : ℤ) • b HomeoClass.sphere = 0 := by
    rw [hb, two_smul]
    nth_rewrite 1 [h1]
    rw [← h2, neg_add_cancel]
  have h4 := congrArg (fun v => b.repr v HomeoClass.sphere) h3
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    map_zero, Finsupp.zero_apply, smul_eq_mul, mul_one] at h4
  exact two_ne_zero h4

open Classical in
/-- Non-example. Exchanging the basis elements of the 3-sphere and of the Poincaré homology
sphere in a ring of integral homology spheres does not give one: the unit is the 3-sphere. -/
theorem not_isConnectedSumRing_swap (h : IsConnectedSumRing R ι)
    (o : Manifold.Orientation (𝓡 3) PoincareSphere) :
    ¬ IsConnectedSumRing R (fun x => ι (Equiv.swap HomeoClass.sphere
      (HomeoClass.mk { carrier := PoincareSphere, orientation := o }
        isIntegralHomologySphere_poincare) x)) := by
  intro h'
  have h2 := map_sphere.2 h'
  rw [Equiv.swap_apply_left] at h2
  exact (map_poincare h o).1 h2

/-- The ring of integral homology spheres is the monoid ring of the monoid of integral homology
spheres under connected sum.  If the ring exists, the set `𝓜` is a commutative monoid in which
the product of two elements is their connected sum and the unit is the 3-sphere, and the ring is
isomorphic to the monoid ring `ℤ[𝓜]` of this monoid by an isomorphism which carries the basis to
the elements of the monoid. -/
theorem exists_commMonoid (h : IsConnectedSumRing R ι) :
    ∃ _ : CommMonoid HomeoClass,
      (∀ x y z, HomeoClass.IsSum x y z ↔ x * y = z) ∧ (1 : HomeoClass) = HomeoClass.sphere ∧
        ∃ φ : R ≃+* MonoidAlgebra ℤ HomeoClass,
          ∀ x, φ (ι x) = MonoidAlgebra.of ℤ HomeoClass x := by
  classical
  choose mul hmul using h.exists_sum
  have hiff : ∀ x y z, HomeoClass.IsSum x y z ↔ mul x y = z := fun x y z =>
    ⟨fun hz => IsSumRing.sum_unique h (hmul x y) hz, fun hz => hz ▸ hmul x y⟩
  have hι : ∀ x y, ι (mul x y) = ι x * ι y := fun x y => (h.mul_eq x y _ (hmul x y)).symm
  let m : CommMonoid HomeoClass :=
    { mul := mul
      mul_assoc := fun x y z => IsSumRing.injective h (by
        change ι (mul (mul x y) z) = ι (mul x (mul y z))
        rw [hι, hι, hι, hι, mul_assoc])
      one := HomeoClass.sphere
      one_mul := fun x => (hiff _ _ _).1 (isSum_sphere_left x)
      mul_one := fun x => (hiff _ _ _).1 (isSum_sphere_right x)
      mul_comm := fun x y => (hiff _ _ _).1 (isSum_comm (hmul y x)) }
  refine ⟨m, hiff, rfl, ?_⟩
  have hS : (fun x y z : HomeoClass => x * y = z) = HomeoClass.IsSum := by
    funext x y z
    exact propext (hiff x y z).symm
  have hA : IsSumRing HomeoClass.IsSum (MonoidAlgebra ℤ HomeoClass)
      (MonoidAlgebra.of ℤ HomeoClass) := hS ▸ isSumRing_monoidAlgebra HomeoClass
  exact (IsSumRing.existsUnique_ringEquiv h hA).exists

/-- Example, given the monoid of integral homology spheres.  If the connected sum is a monoid
operation on `𝓜`, that is if the elements which are connected sums of `x` and `y` are exactly
the product `x * y` of a monoid structure on `𝓜`, then the monoid ring `ℤ[𝓜]` with the elements
of `𝓜` is the ring of integral homology spheres. -/
theorem isConnectedSumRing_monoidAlgebra [Monoid HomeoClass]
    (hS : ∀ x y z, HomeoClass.IsSum x y z ↔ x * y = z) :
    IsConnectedSumRing (MonoidAlgebra ℤ HomeoClass) (MonoidAlgebra.of ℤ HomeoClass) := by
  have hS' : (fun x y z : HomeoClass => x * y = z) = HomeoClass.IsSum := by
    funext x y z
    exact propext (hS x y z).symm
  have h := isSumRing_monoidAlgebra HomeoClass
  rw [hS'] at h
  exact h

/-- Existence.  A ring of integral homology spheres exists exactly when the connected sum is a
monoid operation on `𝓜`. -/
theorem exists_isConnectedSumRing_iff :
    (∃ (A : Type 1) (_ : Ring A) (j : HomeoClass → A), IsConnectedSumRing A j) ↔
      ∃ _ : Monoid HomeoClass, ∀ x y z, HomeoClass.IsSum x y z ↔ x * y = z := by
  constructor
  · rintro ⟨A, _, j, h⟩
    obtain ⟨m, hm, -⟩ := exists_commMonoid h
    exact ⟨m.toMonoid, hm⟩
  · rintro ⟨_, hS⟩
    exact ⟨MonoidAlgebra ℤ HomeoClass, inferInstance, MonoidAlgebra.of ℤ HomeoClass,
      isConnectedSumRing_monoidAlgebra hS⟩

/-- Link with the free module on the homeomorphism classes.  The abelian group of a ring of
integral homology spheres is the group of finite integer combinations of elements of `𝓜`: a
linear isomorphism carries each basis element to the combination with coefficient `1` at its
index and `0` elsewhere. -/
theorem exists_linearEquiv_finsupp (h : IsConnectedSumRing R ι) :
    ∃ e : R ≃ₗ[ℤ] (HomeoClass →₀ ℤ), ∀ x, e (ι x) = Finsupp.single x 1 := by
  obtain ⟨b, hb⟩ := h.exists_basis
  exact ⟨b.repr, fun x => by rw [← hb, b.repr_self]⟩

/-- Link with `HomologySphere.FreeModule`, the free module on the classes of integral homology
spheres under orientation-preserving diffeomorphism.  A linear map of `ℤℳ` onto the abelian
group of a ring of integral homology spheres sends the basis element of the class of each
integral homology sphere to the basis element which that homology sphere gives. -/
theorem exists_linearMap_freeModule (h : IsConnectedSumRing R ι) :
    ∃ f : FreeModule ℤ →ₗ[ℤ] R,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : IsIntegralHomologySphere (𝓡 3) M.carrier),
        f (FreeModule.of ℤ (HomologySphereClass.mk M hM)) = ι (HomeoClass.mk M hM)) ∧
        Function.Surjective f := by
  obtain ⟨G, ⟨hG, hsurj⟩, -⟩ := HomeoClassSanity.existsUnique_map_homologySphereClass
  let f : FreeModule ℤ →ₗ[ℤ] R := Finsupp.linearCombination ℤ fun c => ι (G c)
  have hf : ∀ c, f (FreeModule.of ℤ c) = ι (G c) := fun c => by
    change Finsupp.linearCombination ℤ (fun c => ι (G c)) (Finsupp.single c 1) = ι (G c)
    rw [Finsupp.linearCombination_single, one_smul]
  refine ⟨f, fun M hM => by rw [← hG M hM]; exact hf _, ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← IsSumRing.span_range h, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, rfl⟩ := hsurj x
  exact ⟨FreeModule.of ℤ c, hf c⟩

end Ring

end HomologySphere.ConnectedSumRingSanity
