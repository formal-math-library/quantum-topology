import Canon.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.AlgebraicTopology.IntervalClass
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.AlgebraicTopology.SteenrodSquareBockstein
import Canon.Lemmas.AlgebraicTopology.SteenrodSquareCartan
import Canon.Lemmas.AlgebraicTopology.SteenrodSquareProjective
import Canon.Lemmas.Topology.StableSteenrodInvariance

/-!
# Tests for the Steenrod squares

The properties by which the Steenrod squares are characterised are proved for
`AlgebraicTopology.steenrodSq`: `Sq⁰` is the identity, `Sqⁱ` vanishes on the classes of degree
less than `i` and is the cup square on the classes of degree `i`, the squares are natural for
maps of pairs, they are stable, that is, they commute with the connecting homomorphisms
`Hⁿ(S, T) → Hⁿ⁺¹(X, S)` and with suspension isomorphisms of well-pointed spaces, the Cartan formula
holds, and `Sq¹` is the Bockstein homomorphism of the coefficient sequence
`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`, so that `Sq¹ Sq¹ = 0`.  The values are computed on the pair
`(ℝ, {0, 1})`, whose first cohomology modulo 2 is not zero: there `Sq⁰` is not zero and `Sq²` is.

On the real projective spaces `AlgebraicTopology.RealProjectiveSpace n`, with `x` the generator
of the first cohomology modulo 2, the squares take the values `Sqⁱ xᵏ = (k choose i) xᵏ⁺ⁱ`:
`Sq¹ x = x² ≠ 0` on the projective plane, `Sq¹ x² = 0` with `x² ≠ 0` on the projective space of
dimension `3`, `Sq¹ x³ = x⁴ ≠ 0` and `Sq² x² = x⁴ ≠ 0` in dimension `4`, and
`Sq² x³ = x⁵ ≠ 0` in dimension `5`.  The squares `Sq¹ x³` and `Sq² x³` are neither cup squares
nor values of `Sq⁰`, and `Sq¹ x³ = Sq¹ x ⌣ x² + x ⌣ Sq¹ x²` is an instance of the Cartan formula.
-/

namespace AlgebraicTopology.SteenrodSquareSanity

universe u

section Properties

variable {X : Type u} [TopologicalSpace X]

/-- The square `Sq⁰` is the identity. -/
theorem sq_zero (S : Set X) {n : ℕ} (h : n + 0 = n) : steenrodSq 0 S h = LinearMap.id :=
  steenrodSq_zero S h

/-- The square `Sqⁱ` vanishes on the classes of degree less than `i`. -/
theorem sq_eq_zero_of_lt (S : Set X) {i n m : ℕ} (h : n + i = m) (hi : n < i) :
    steenrodSq i S h = 0 :=
  steenrodSq_eq_zero_of_lt S h hi

/-- On the classes of degree `n` the square `Sqⁿ` is the cup square: the class of a relative
cocycle `u` goes to the class of the cup product of the cochain `u` with itself. -/
theorem sq_self_mk (S : Set X) (n : ℕ) (u : relativeCocycles (ZMod 2) X (ZMod 2) S n) :
    steenrodSq n S rfl (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) n n u.1 u.1,
        cochainCup_self_mem_relativeCocycles u.2⟩ :=
  steenrodSq_self S rfl u

/-- On the classes of degree `n` the square `Sqⁿ` is the cup square: in the cohomology of `X`
the image of `Sqⁿ c` is the cup product of the image of `c` with itself. -/
theorem forget_sq_self (S : Set X) (n : ℕ) (c : relativeCohomology (ZMod 2) X (ZMod 2) S n) :
    relativeCohomology.forget (ZMod 2) X (ZMod 2) S (n + n) (steenrodSq n S rfl c) =
      cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
        (relativeCohomology.forget (ZMod 2) X (ZMod 2) S n c)
        (relativeCohomology.forget (ZMod 2) X (ZMod 2) S n c) :=
  forget_steenrodSq_self S n c

/-- The squares are natural: for a continuous map `f : (X, S) → (Y, T)` of pairs,
`f^* (Sqⁱ c) = Sqⁱ (f^* c)`. -/
theorem naturality {Y : Type u} [TopologicalSpace Y] (i : ℕ) {S : Set X} {T : Set Y}
    {n m : ℕ} (h : n + i = m) (f : C(X, Y)) (hf : Set.MapsTo f S T)
    (c : relativeCohomology (ZMod 2) Y (ZMod 2) T n) :
    relativeCohomology.map (ZMod 2) (ZMod 2) m f hf (steenrodSq i T h c) =
      steenrodSq i S h (relativeCohomology.map (ZMod 2) (ZMod 2) n f hf c) :=
  map_steenrodSq i h f hf c

/-- The squares are stable: for a subspace `S` of `X` and a subset `T` of `S`, with the
connecting homomorphism `δ : Hⁿ(S, T) → Hⁿ⁺¹(X, S)`, one has `Sqⁱ (δ c) = δ (Sqⁱ c)`. -/
theorem stability (i : ℕ) (S : Set X) (T : Set ↥S) {n m : ℕ} (h : n + i = m)
    (h' : n + 1 + i = m + 1) (c : relativeCohomology (ZMod 2) ↥S (ZMod 2) T n) :
    steenrodSq i S h' (relativeCohomology.connecting (ZMod 2) (ZMod 2) S T n c) =
      relativeCohomology.connecting (ZMod 2) (ZMod 2) S T m (steenrodSq i T h c) :=
  steenrodSq_connecting i S T h h' c

/-- The **Cartan formula**: `Sqᵏ (x ⌣ y) = ∑ Sqⁱ x ⌣ Sqʲ y`, the sum over `i + j = k`, in the
direct sum of the cohomology groups. -/
theorem cartan (S : Set X) (k : ℕ) {p q : ℕ} (x : relativeCohomology (ZMod 2) X (ZMod 2) S p)
    (y : relativeCohomology (ZMod 2) X (ZMod 2) S q) :
    DirectSum.of (fun n => relativeCohomology (ZMod 2) X (ZMod 2) S n) (p + q + k)
        (steenrodSq k S rfl (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) x y)) =
      ∑ i ∈ Finset.antidiagonal k,
        DirectSum.of (fun n => relativeCohomology (ZMod 2) X (ZMod 2) S n) (p + i.1 + (q + i.2))
          (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) (steenrodSq i.1 S rfl x)
            (steenrodSq i.2 S rfl y)) :=
  steenrodSq_relativeCupProduct k x y

/-- The squares are stable under suspension: for a well-pointed space `X` there are
isomorphisms, one in each degree `n`, of the cohomology modulo 2 of the reduced suspension of
`X` relative to its base point in degree `n + 1` with the cohomology of `X` relative to its
base point in degree `n`, which commute with all the squares `Sqⁱ`. -/
theorem exists_linearEquiv_suspension_comm_sq (X : PointedTopCat.{u}) (hX : X.IsWellPointed) :
    ∃ e : ∀ n : ℕ, relativeCohomology (ZMod 2) (PointedTopCat.suspension.obj X).right (ZMod 2)
        {(PointedTopCat.suspension.obj X).pt} (n + 1) ≃ₗ[ZMod 2]
          relativeCohomology (ZMod 2) X.right (ZMod 2) {X.pt} n,
      ∀ (i n m : ℕ) (h : n + i = m) (h' : n + 1 + i = m + 1)
        (c : relativeCohomology (ZMod 2) (PointedTopCat.suspension.obj X).right (ZMod 2)
          {(PointedTopCat.suspension.obj X).pt} (n + 1)),
        e m (steenrodSq i {(PointedTopCat.suspension.obj X).pt} h' c) =
          steenrodSq i {X.pt} h (e n c) := by
  obtain ⟨e, he⟩ := relativeCohomology.exists_linearEquiv_suspension (ZMod 2) (ZMod 2) X hX
  exact ⟨e, fun i n m h h' c => he i _ (isStableOperation_steenrodSq i) n m h h' c⟩

end Properties

section Bockstein

variable {X : Type u} [TopologicalSpace X]

/-- The square `Sq¹` is the Bockstein homomorphism of the coefficient sequence
`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`, with the multiplication by `2` and the reduction modulo 2: if `a` is
a relative cochain with values in `ℤ/4` whose coboundary is `2 y` for a cochain `y` modulo 2,
then `Sq¹` sends the class of the reduction of `a` modulo 2 to the class of `y`. -/
theorem sq_one_mk_castHom {S : Set X} {n : ℕ} {a : singularCochain X (ZMod 4) n}
    {y : singularCochain X (ZMod 2) (n + 1)}
    (ha : a ∈ relativeCochains (ZMod 4) X (ZMod 4) S n)
    (h : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) n a σ = 2 * ((y σ).cast : ZMod 4)) :
    steenrodSq 1 S rfl (Submodule.Quotient.mk
        ⟨fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ),
          castHom_comp_mem_relativeCocycles ha h⟩) =
      Submodule.Quotient.mk
        ⟨y, mem_relativeCocycles_of_singularCoboundary_eq_two_mul ha h⟩ :=
  steenrodSq_one_mk_castHom ha h

/-- The Bockstein homomorphism is defined on every class, and `Sq¹` agrees with it there: every
class `c` of degree `n` is the class of the reduction modulo 2 of a relative cochain `a` with
values in `ℤ/4` whose coboundary is `2 y` for a cochain `y` modulo 2, and `Sq¹ c` is the class
of `y`. -/
theorem exists_sq_one_eq (S : Set X) (n : ℕ) (c : relativeCohomology (ZMod 2) X (ZMod 2) S n) :
    ∃ (a : singularCochain X (ZMod 4) n) (ha : a ∈ relativeCochains (ZMod 4) X (ZMod 4) S n)
      (y : singularCochain X (ZMod 2) (n + 1))
      (h : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) n a σ = 2 * ((y σ).cast : ZMod 4)),
      c = Submodule.Quotient.mk
          ⟨fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ),
            castHom_comp_mem_relativeCocycles ha h⟩ ∧
        steenrodSq 1 S rfl c = Submodule.Quotient.mk
          ⟨y, mem_relativeCocycles_of_singularCoboundary_eq_two_mul ha h⟩ :=
  exists_steenrodSq_one_eq S n c

/-- The relation `Sq¹ Sq¹ = 0`: the Bockstein homomorphism squares to zero. -/
theorem sq_one_sq_one (S : Set X) {n m l : ℕ} (h : n + 1 = m) (h' : m + 1 = l)
    (c : relativeCohomology (ZMod 2) X (ZMod 2) S n) :
    steenrodSq 1 S h' (steenrodSq 1 S h c) = 0 :=
  steenrodSq_one_steenrodSq_one S h h' c

end Bockstein

section RealLine

/-- On the first cohomology of the real line relative to the two points `0` and `1` the square
`Sq⁰` is the identity. -/
theorem sq_zero_real (c : relativeCohomology (ZMod 2) ℝ (ZMod 2) {0, 1} 1) :
    steenrodSq 0 ({0, 1} : Set ℝ) (rfl : 1 + 0 = 1) c = c := by
  rw [steenrodSq_zero, LinearMap.id_apply]

/-- The square `Sq⁰` is not zero on the first cohomology of the real line relative to the two
points `0` and `1`. -/
theorem exists_sq_zero_real_ne_zero :
    ∃ c : relativeCohomology (ZMod 2) ℝ (ZMod 2) {0, 1} 1,
      steenrodSq 0 ({0, 1} : Set ℝ) (rfl : 1 + 0 = 1) c ≠ 0 := by
  obtain ⟨c, hc⟩ := relativeCohomology.exists_ne_zero_real (ZMod 2) (ZMod 2)
  exact ⟨c, by rwa [sq_zero_real]⟩

/-- The square `Sq²` vanishes on the first cohomology of the real line relative to the two
points `0` and `1`. -/
theorem sq_two_real (c : relativeCohomology (ZMod 2) ℝ (ZMod 2) {0, 1} 1) :
    steenrodSq 2 ({0, 1} : Set ℝ) (rfl : 1 + 2 = 3) c = 0 := by
  rw [steenrodSq_eq_zero_of_lt _ _ (by decide), LinearMap.zero_apply]

end RealLine

section ProjectiveSpace

/-- On the real projective plane the square `Sq¹` does not vanish on the first cohomology: for
the generator `x` one has `Sq¹ x = x² ≠ 0`. -/
theorem exists_sq_one_projectivePlane_ne_zero :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace 2) (ZMod 2) ∅ 1,
      steenrodSq 1 (∅ : Set (RealProjectiveSpace 2)) (rfl : 1 + 1 = 2) c ≠ 0 :=
  RealProjectiveSpace.exists_steenrodSq_one_ne_zero le_rfl Set.subsingleton_empty

/-- On the real projective space of dimension `3` there is a nonzero class of degree `2` on
which the square `Sq¹` vanishes: `x² ≠ 0` and `Sq¹ x² = 0`. -/
theorem exists_ne_zero_sq_one_eq_zero :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace 3) (ZMod 2) ∅ 2,
      c ≠ 0 ∧ steenrodSq 1 (∅ : Set (RealProjectiveSpace 3)) (rfl : 2 + 1 = 3) c = 0 :=
  RealProjectiveSpace.exists_ne_zero_steenrodSq_one_eq_zero (by decide) Set.subsingleton_empty

/-- On the real projective space of dimension `4` the square `Sq¹` does not vanish on the third
cohomology: `Sq¹ x³ = x⁴ ≠ 0`.  This square is neither `Sq⁰` nor a cup square. -/
theorem exists_sq_one_projectiveSpace_ne_zero :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 3,
      steenrodSq 1 (∅ : Set (RealProjectiveSpace 4)) (rfl : 3 + 1 = 4) c ≠ 0 :=
  RealProjectiveSpace.exists_steenrodSq_one_three_ne_zero le_rfl Set.subsingleton_empty

/-- On the real projective space of dimension `4` there is a class `x` of degree `1` with
`Sq¹ Sq¹ x = 0` and `Sq² Sq¹ x ≠ 0`: `Sq¹ x = x²`, `Sq¹ x² = 0` and `Sq² x² = x⁴ ≠ 0`. -/
theorem exists_sq_one_sq_one_eq_zero_and_sq_two_sq_one_ne_zero :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 1,
      steenrodSq 1 (∅ : Set (RealProjectiveSpace 4)) (rfl : 2 + 1 = 3)
          (steenrodSq 1 ∅ (rfl : 1 + 1 = 2) c) = 0 ∧
        steenrodSq 2 (∅ : Set (RealProjectiveSpace 4)) (rfl : 2 + 2 = 4)
          (steenrodSq 1 ∅ (rfl : 1 + 1 = 2) c) ≠ 0 :=
  RealProjectiveSpace.exists_steenrodSq_one_one_eq_zero_and_two_one_ne_zero le_rfl
    Set.subsingleton_empty

/-- On the real projective space of dimension `5` the square `Sq²` does not vanish on the third
cohomology: `Sq² x³ = x⁵ ≠ 0`.  This square is neither `Sq⁰` nor a cup square. -/
theorem exists_sq_two_projectiveSpace_ne_zero :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace 5) (ZMod 2) ∅ 3,
      steenrodSq 2 (∅ : Set (RealProjectiveSpace 5)) (rfl : 3 + 2 = 5) c ≠ 0 :=
  RealProjectiveSpace.exists_steenrodSq_two_three_ne_zero le_rfl Set.subsingleton_empty

/-- An instance of the Cartan formula `Sq¹ (x ⌣ y) = Sq¹ x ⌣ y + x ⌣ Sq¹ y` on the real
projective space of dimension `4`: there are classes `x`, `y`, `z` of the degrees `1`, `2`, `3`,
the powers of the generator, such that in the cohomology of the space `z` is the cup product of
`x` and `y` and `Sq¹ z = Sq¹ x ⌣ y + x ⌣ Sq¹ y`, where `Sq¹ z ≠ 0`. -/
theorem exists_sq_one_cupProduct_projectiveSpace :
    ∃ (x : relativeCohomology (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 1)
      (y : relativeCohomology (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 2)
      (z : relativeCohomology (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 3),
      relativeCohomology.forget (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 3 z =
          cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
            (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 1 x)
            (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 2 y) ∧
        relativeCohomology.forget (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 4
            (steenrodSq 1 ∅ (rfl : 3 + 1 = 4) z) =
          cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
              (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 2
                (steenrodSq 1 ∅ (rfl : 1 + 1 = 2) x))
              (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 2 y) +
            cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
              (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 1 x)
              (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace 4) (ZMod 2) ∅ 3
                (steenrodSq 1 ∅ (rfl : 2 + 1 = 3) y)) ∧
        steenrodSq 1 (∅ : Set (RealProjectiveSpace 4)) (rfl : 3 + 1 = 4) z ≠ 0 :=
  RealProjectiveSpace.exists_steenrodSq_one_cupProduct le_rfl Set.subsingleton_empty

end ProjectiveSpace

end AlgebraicTopology.SteenrodSquareSanity
