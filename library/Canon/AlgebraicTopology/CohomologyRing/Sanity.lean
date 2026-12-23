import Canon.AlgebraicTopology.CohomologyRing
import Canon.AlgebraicTopology.CupProduct.Sanity
import Canon.AlgebraicTopology.RelativeCohomology.Sanity
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.AlgebraicTopology.IntervalClass
import Canon.Lemmas.AlgebraicTopology.RelativeCupBool
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Tests for the cohomology ring of a space and of a pair

For the cohomology ring `AlgebraicTopology.singularCohomologyRing`:

* the product of two homogeneous elements is their cup product (`of_mul_of`), and on classes of
  cocycles it is given by the front face and back face formula (`of_mk_mul_of_mk`);
* the identity is the class of the cocycle with the value `1` at every point (`one_eq_of_mk`),
  and a scalar `r` goes to the class of the constant cocycle `r` (`algebraMap_eq_of_mk`);
* the ring is graded commutative (`of_mul_of_comm`);
* on a non-empty space the map from the coefficients is injective (`injective_algebraMap`), and
  the ring of a one-point space is the ring of coefficients (`bijective_algebraMap`);
* the integral cohomology ring of the torus is not commutative: it has two elements `a`, `b` with
  `a * b = -(b * a)` and `a * b ≠ b * a` (`exists_torus_mul_ne_comm`), and the product of two of
  its classes of degree one has infinite order (`exists_torus_of_mul_of_infinite_order`).

For the relative cohomology ring `AlgebraicTopology.relativeSingularCohomologyRing`:

* the product of the ring on the direct sum is the bilinear multiplication
  (`relative_mul_eq`);
* the product of two homogeneous elements is their relative cup product (`relative_of_mul_of`),
  given on classes of relative cocycles by the front face and back face formula
  (`relative_of_mk_mul_of_mk`);
* the product is associative (`relative_mul_assoc`) and scalars come out of both factors
  (`relative_smul_mul`);
* the forgetful maps to the cohomology of the space form a multiplicative map (`forgetHom_of`,
  `forget_mul`), bijective modulo the empty set (`bijective_forget_empty`);
* the ring of the two-point space modulo a point has a non-zero idempotent
  (`exists_bool_idempotent`), and its products in degree `0` are the products of the values
  (`relative_of_mk_boolCocycle_mul`);
* the ring of the real line modulo two points has no identity
  (`not_exists_identity_real_pair`), as no product there has a component of degree `1`
  (`mul_apply_one_of_subsingleton`).
-/

namespace AlgebraicTopology.CohomologyRingSanity

universe u w

open DirectSum CategoryTheory Simplicial Opposite

section Absolute

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- The inclusion of the cohomology classes of degree `n` into the cohomology ring. -/
noncomputable def ofDegree (n : ℕ) : singularCohomologyB R X R n →+ singularCohomologyRing R X :=
  DirectSum.of (fun n => singularCohomologyB R X R n) n

variable {R X}

/-- The product of two homogeneous elements of the cohomology ring is their cup product. -/
theorem of_mul_of {k l : ℕ} (α : singularCohomologyB R X R k) (β : singularCohomologyB R X R l) :
    ofDegree R X k α * ofDegree R X l β =
      ofDegree R X (k + l) (cupProductB (LinearMap.mul R R) α β) :=
  DirectSum.of_mul_of α β

/-- The product of the classes of two cocycles `φ`, `ψ` of degrees `k`, `l` is the class of every
cocycle `χ` whose value on a singular `(k + l)`-simplex is the product in `R` of the value of `φ`
on the front `k`-face and the value of `ψ` on the back `l`-face. -/
theorem of_mk_mul_of_mk {k l : ℕ} (φ : singularCocyclesB R X R k) (ψ : singularCocyclesB R X R l)
    (χ : singularCocyclesB R X R (k + l))
    (hχ : ∀ s, (χ : singularCochain X R (k + l)) s =
      (φ : singularCochain X R k)
          ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace k (k + l)).op s) *
        (ψ : singularCochain X R l)
          ((TopCat.toSSet.obj (TopCat.of X)).map (backFace l (k + l)).op s)) :
    ofDegree R X k (Submodule.Quotient.mk φ) * ofDegree R X l (Submodule.Quotient.mk ψ) =
      ofDegree R X (k + l) (Submodule.Quotient.mk χ) := by
  refine (of_mul_of _ _).trans (congrArg _ ?_)
  exact CupProductSanity.mk_cup_mk (LinearMap.mul R R) φ ψ χ (funext hχ)

/-- The identity of the cohomology ring is the class in degree `0` of every cocycle that takes
the value `1` at every point. -/
theorem one_eq_of_mk (u : singularCocyclesB R X R 0)
    (hu : ∀ v, (u : singularCochain X R 0) v = 1) :
    (1 : singularCohomologyRing R X) = ofDegree R X 0 (Submodule.Quotient.mk u) := by
  have : u = constantCocycle R X (1 : R) := Subtype.ext (funext hu)
  rw [this]
  rfl

/-- A scalar `r` goes to the class in degree `0` of every cocycle that takes the value `r` at
every point. -/
theorem algebraMap_eq_of_mk (r : R) (u : singularCocyclesB R X R 0)
    (hu : ∀ v, (u : singularCochain X R 0) v = r) :
    algebraMap R (singularCohomologyRing R X) r = ofDegree R X 0 (Submodule.Quotient.mk u) := by
  rw [Algebra.algebraMap_eq_smul_one]
  refine (congrArg (r • ·) (one_eq_of_mk (constantCocycle R X (1 : R)) fun _ => rfl)).trans ?_
  refine (DirectSum.of_smul (M := fun n => singularCohomologyB R X R n) R 0 r _).symm.trans
    (congrArg _ ?_)
  refine (Submodule.Quotient.mk_smul _ r _).symm.trans (congrArg _ ?_)
  exact Subtype.ext (funext fun v => by simp [hu v])

/-- The cohomology ring is graded commutative: homogeneous elements of degrees `k` and `l`
commute up to the sign `(-1) ^ (k l)`. -/
theorem of_mul_of_comm {k l : ℕ} (α : singularCohomologyB R X R k)
    (β : singularCohomologyB R X R l) :
    ofDegree R X k α * ofDegree R X l β =
      (-1 : ℤ) ^ (k * l) • (ofDegree R X l β * ofDegree R X k α) := by
  have hflip : (LinearMap.mul R R).flip = LinearMap.mul R R :=
    LinearMap.ext fun a => LinearMap.ext fun b => mul_comm b a
  have h := gradedMonoid_mk_cupProductB_comm (LinearMap.mul R R) α β
  rw [hflip] at h
  refine (of_mul_of α β).trans ((DirectSum.of_eq_of_gradedMonoid_eq h).trans ?_)
  refine (map_zsmul (ofDegree R X (l + k)) _ _).trans ?_
  exact congrArg (((-1 : ℤ) ^ (k * l)) • ·) (of_mul_of β α).symm

/-- On a non-empty space the map from `R` to the cohomology ring is injective. -/
theorem injective_algebraMap [Nonempty X] :
    Function.Injective (algebraMap R (singularCohomologyRing R X)) := by
  intro r r' h
  rw [algebraMap_eq_of_mk r (constantCocycle R X r) fun _ => rfl,
    algebraMap_eq_of_mk r' (constantCocycle R X r') fun _ => rfl] at h
  exact mk_constantCocycle_injective
    (DirectSum.of_injective (β := fun n => singularCohomologyB R X R n) 0 h)

/-- The cohomology ring of a one-point space is the ring of coefficients: the map from `R` is
bijective. -/
theorem bijective_algebraMap [Subsingleton X] [Nonempty X] :
    Function.Bijective (algebraMap R (singularCohomologyRing R X)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : PathConnectedSpace X := ⟨⟨x₀⟩, fun x y => Subsingleton.elim x y ▸ Joined.refl x⟩
  refine ⟨injective_algebraMap, fun c => ?_⟩
  induction c using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n a =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
      refine ⟨(φ : singularCochain X R 0) (SingularSimplex.vertexAt x₀), ?_⟩
      refine (algebraMap_eq_of_mk _ (constantCocycle R X _) fun _ => rfl).trans (congrArg _ ?_)
      refine (singularCohomologyZeroEquivOfPathConnected R X R).injective ?_
      rw [singularCohomologyZeroEquivOfPathConnected_mk _ x₀,
        singularCohomologyZeroEquivOfPathConnected_mk _ x₀]
      rfl
    · have := subsingleton_singularCohomology_of_subsingleton R X R hn.ne'
      refine ⟨0, ?_⟩
      rw [map_zero, Subsingleton.elim a 0, map_zero]
      rfl
  | add c₁ c₂ h₁ h₂ =>
    obtain ⟨r₁, rfl⟩ := h₁
    obtain ⟨r₂, rfl⟩ := h₂
    exact ⟨r₁ + r₂, map_add _ _ _⟩

end Absolute

section Torus

/-- The integral cohomology ring of the torus `ℝ/ℤ × ℝ/ℤ` is not commutative: it has two
elements `a`, `b`, of degree one, with `a * b = -(b * a)` and `a * b ≠ b * a`. -/
theorem exists_torus_mul_ne_comm :
    ∃ a b : singularCohomologyRing ℤ (UnitAddCircle × UnitAddCircle),
      a * b = -(b * a) ∧ a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := CupProductSanity.exists_cup_torus_infinite_order
  have hanti := CupProductSanity.cup_anticomm_one a b
  refine ⟨ofDegree ℤ (UnitAddCircle × UnitAddCircle) 1 a,
    ofDegree ℤ (UnitAddCircle × UnitAddCircle) 1 b, ?_, fun h => hab 2 (by norm_num) ?_⟩
  · refine (of_mul_of a b).trans ((congrArg _ hanti).trans ((map_neg _ _).trans ?_))
    exact congrArg Neg.neg (of_mul_of b a).symm
  · have h' := DirectSum.of_injective
      (β := fun n => singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) ℤ n) (1 + 1)
      ((of_mul_of a b).symm.trans (h.trans (of_mul_of b a)))
    rw [← h'] at hanti
    rw [two_zsmul]
    exact eq_neg_iff_add_eq_zero.1 hanti

/-- Value. In the integral cohomology ring of the torus there are two classes `a`, `b` of degree
one whose product has infinite order: no non-zero multiple of `a * b` vanishes.  So products of
classes of positive degree need not vanish. -/
theorem exists_torus_of_mul_of_infinite_order :
    ∃ a b : singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) ℤ 1,
      ∀ k : ℤ, k ≠ 0 →
        k • (ofDegree ℤ (UnitAddCircle × UnitAddCircle) 1 a *
          ofDegree ℤ (UnitAddCircle × UnitAddCircle) 1 b) ≠ 0 := by
  obtain ⟨a, b, hab⟩ := CupProductSanity.exists_cup_torus_infinite_order
  refine ⟨a, b, fun k hk h => hab k hk ?_⟩
  rw [of_mul_of, ← map_zsmul] at h
  exact DirectSum.of_injective
    (β := fun n => singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) ℤ n) (1 + 1)
    (h.trans (map_zero _).symm)

end Torus

section Relative

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The product of the ring without identity on the direct sum is the multiplication of the
relative cohomology ring. -/
theorem relative_mul_eq {S : Set X} (x y : ⨁ n, relativeCohomology R X R S n) :
    x * y = (relativeSingularCohomologyRing R X S).1 x y :=
  rfl

/-- The product of two homogeneous elements of the relative cohomology ring is their relative
cup product. -/
theorem relative_of_mul_of {S : Set X} {k l : ℕ} (α : relativeCohomology R X R S k)
    (β : relativeCohomology R X R S l) :
    DirectSum.of (fun n => relativeCohomology R X R S n) k α *
        DirectSum.of (fun n => relativeCohomology R X R S n) l β =
      DirectSum.of (fun n => relativeCohomology R X R S n) (k + l)
        (relativeCupProduct (LinearMap.mul R R) α β) := by
  let _ := relativeCohomology.gNonUnitalNonAssocSemiring R X S
  exact DirectSum.of_mul_of α β

/-- The product of the classes of two relative cocycles `φ`, `ψ` of degrees `k`, `l` is the class
of every relative cocycle `χ` whose value on a singular `(k + l)`-simplex is the product in `R`
of the value of `φ` on the front `k`-face and the value of `ψ` on the back `l`-face. -/
theorem relative_of_mk_mul_of_mk {S : Set X} {k l : ℕ} (φ : relativeCocycles R X R S k)
    (ψ : relativeCocycles R X R S l) (χ : relativeCocycles R X R S (k + l))
    (hχ : ∀ s, (χ : singularCochain X R (k + l)) s =
      (φ : singularCochain X R k)
          ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace k (k + l)).op s) *
        (ψ : singularCochain X R l)
          ((TopCat.toSSet.obj (TopCat.of X)).map (backFace l (k + l)).op s)) :
    DirectSum.of (fun n => relativeCohomology R X R S n) k (Submodule.Quotient.mk φ) *
        DirectSum.of (fun n => relativeCohomology R X R S n) l (Submodule.Quotient.mk ψ) =
      DirectSum.of (fun n => relativeCohomology R X R S n) (k + l) (Submodule.Quotient.mk χ) := by
  refine (relative_of_mul_of _ _).trans (congrArg _ ?_)
  rw [relativeCupProduct_mk_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => (hχ s).symm))

/-- The relative cohomology ring is associative. -/
theorem relative_mul_assoc {S : Set X} (x y z : ⨁ n, relativeCohomology R X R S n) :
    x * y * z = x * (y * z) :=
  mul_assoc x y z

/-- The relative cohomology ring is an algebra over `R`, possibly without identity: scalars come
out of both factors of a product. -/
theorem relative_smul_mul {S : Set X} (r : R) (x y : ⨁ n, relativeCohomology R X R S n) :
    r • x * y = r • (x * y) ∧ x * r • y = r • (x * y) :=
  ⟨smul_mul_assoc r x y, mul_smul_comm r x y⟩

/-- The forgetful maps `H^n(X, S; R) → H^n(X; R)`, as one additive map from the relative
cohomology ring of `(X, S)` to the cohomology ring of `X`. -/
noncomputable def forgetHom (S : Set X) :
    (⨁ n, relativeCohomology R X R S n) →+ singularCohomologyRing R X :=
  DirectSum.map fun n => (relativeCohomology.forget R X R S n).toAddMonoidHom

/-- The forgetful map takes a homogeneous element to the homogeneous element of the same
degree that is the image of its class under `H^n(X, S; R) → H^n(X; R)`. -/
theorem forgetHom_of (S : Set X) {k : ℕ} (α : relativeCohomology R X R S k) :
    forgetHom S (DirectSum.of (fun n => relativeCohomology R X R S n) k α) =
      ofDegree R X k (relativeCohomology.forget R X R S k α) :=
  DirectSum.map_of _ k α

/-- The forgetful map from the relative cohomology ring of `(X, S)` to the cohomology ring of
`X` is multiplicative. -/
theorem forget_mul (S : Set X) (x y : ⨁ n, relativeCohomology R X R S n) :
    forgetHom S (x * y) = forgetHom S x * forgetHom S y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j b =>
      rw [relative_of_mul_of, forgetHom_of, forgetHom_of, forgetHom_of, of_mul_of]
      refine congrArg _ ?_
      obtain ⟨φ, rfl⟩ := relativeCohomology.exists_mk_eq a
      obtain ⟨ψ, rfl⟩ := relativeCohomology.exists_mk_eq b
      rfl
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]

/-- Modulo the empty set the forgetful map is bijective: the relative cohomology ring of
`(X, ∅)` is the cohomology ring of `X`. -/
theorem bijective_forget_empty : Function.Bijective (forgetHom (R := R) (X := X) ∅) := by
  have h : ∀ n, Function.Bijective (relativeCohomology.forget R X R ∅ n) := fun n => by
    obtain ⟨e, he⟩ := RelativeCohomologyTest.relativeCohomology_empty_equiv R X R n
    have : (relativeCohomology.forget R X R ∅ n : _ → _) = e := funext fun c => by
      obtain ⟨φ, rfl⟩ := relativeCohomology.exists_mk_eq c
      exact (he φ.1 φ.2 φ.2.2).symm
    rw [this]
    exact e.bijective
  exact ⟨(DirectSum.map_injective _).2 fun n => (h n).1,
    (DirectSum.map_surjective _).2 fun n => (h n).2⟩

/-- A relative cohomology ring with a non-zero product: in the ring of the two-point space
modulo a point, with coefficients in a non-zero ring, there is an element `e ≠ 0` with
`e * e = e`. -/
theorem exists_bool_idempotent [Nontrivial R] :
    ∃ e : ⨁ n, relativeCohomology R Bool R {false} n, e ≠ 0 ∧ e * e = e := by
  refine ⟨DirectSum.of (fun n => relativeCohomology R Bool R {false} n) 0
    (Submodule.Quotient.mk (boolCocycle R (1 : R))), fun h => one_ne_zero (α := R) ?_, ?_⟩
  · rw [← mk_boolCocycle_eq_zero_iff (R := R)]
    exact DirectSum.of_injective (β := fun n => relativeCohomology R Bool R {false} n) 0
      (h.trans (map_zero _).symm)
  · refine (relative_of_mul_of _ _).trans (congrArg _ ?_)
    rw [relativeCupProduct_mk_boolCocycle]
    simp

/-- A computed product: in the relative cohomology ring of the two-point space modulo the point
`false`, the class of the cocycle with the value `a` at `true` times the class of the cocycle
with the value `b` at `true` is the class of the cocycle with the value `a * b` at `true`. -/
theorem relative_of_mk_boolCocycle_mul (a b : R) :
    DirectSum.of (fun n => relativeCohomology R Bool R {false} n) 0
          (Submodule.Quotient.mk (boolCocycle R a)) *
        DirectSum.of (fun n => relativeCohomology R Bool R {false} n) 0
          (Submodule.Quotient.mk (boolCocycle R b)) =
      DirectSum.of (fun n => relativeCohomology R Bool R {false} n) 0
        (Submodule.Quotient.mk (boolCocycle R (a * b))) := by
  refine (relative_of_mul_of _ _).trans (congrArg _ ?_)
  rw [relativeCupProduct_mk_boolCocycle]
  rfl

/-- If the relative cohomology of a pair vanishes in degree `0`, no product in its relative
cohomology ring has a component of degree `1`. -/
theorem mul_apply_one_of_subsingleton {S : Set X} [Subsingleton (relativeCohomology R X R S 0)]
    (x y : ⨁ n, relativeCohomology R X R S n) : (x * y) 1 = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j b =>
      rw [relative_of_mul_of]
      by_cases h : i + j = 1
      · have hij : i = 0 ∨ j = 0 := by omega
        rcases hij with rfl | rfl
        · rw [Subsingleton.elim a 0, LinearMap.map_zero₂, map_zero]
          rfl
        · rw [Subsingleton.elim b 0, map_zero, map_zero]
          rfl
      · exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
    | add y₁ y₂ h₁ h₂ => rw [mul_add, DirectSum.add_apply, h₁, h₂, add_zero]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, DirectSum.add_apply, h₁, h₂, add_zero]

/-- A relative cohomology ring without identity: the ring of the real line modulo two points,
with coefficients in a non-zero ring, has no left identity.  Its degree `0` part vanishes and its
degree `1` part does not. -/
theorem not_exists_identity_real_pair [Nontrivial R] :
    ¬ ∃ e : ⨁ n, relativeCohomology R ℝ R ({0, 1} : Set ℝ) n,
      ∀ x : ⨁ n, relativeCohomology R ℝ R ({0, 1} : Set ℝ) n, e * x = x := by
  rintro ⟨e, he⟩
  obtain ⟨c, hc⟩ := relativeCohomology.exists_ne_zero_real R R
  have : Subsingleton (relativeCohomology R ℝ R ({0, 1} : Set ℝ) 0) :=
    RelativeCohomologyTest.subsingleton_relativeCohomology_zero R ℝ R ⟨0, Set.mem_insert 0 {1}⟩
  have h := congrArg (fun x : ⨁ n, relativeCohomology R ℝ R ({0, 1} : Set ℝ) n => x 1)
    (he (DirectSum.of (fun n => relativeCohomology R ℝ R ({0, 1} : Set ℝ) n) 1 c))
  simp only [mul_apply_one_of_subsingleton, DirectSum.of_eq_same] at h
  exact hc h.symm

end Relative

end AlgebraicTopology.CohomologyRingSanity
