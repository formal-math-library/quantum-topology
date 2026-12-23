import Canon.AlgebraicTopology.KTheory.Equivariant
import Canon.AlgebraicTopology.KTheory.Connective.Basic
import Canon.AlgebraicTopology.KTheory.Equivariant.Pin2Sphere
import Canon.RepresentationTheory.Pin2
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Topology.Compactification.OnePoint.Basic

open ComplementaryLemmas DirectSum OnePoint

noncomputable section

universe u

namespace Quaternion

/-- The Pin(2)-equivariant KO-theory of the representation spheres `S^{aH+bR̃}`, for all integers
`a` and `b`.

The groups `KO^0_{Pin(2)}(S^{aH+bR̃})` form a `ℤ × ℤ`-graded commutative ring, and there are
restriction maps along the inclusions of representation spheres, linear over the product.  For
`a, b ≥ 0` the group is the reduced group of virtual equivariant real vector bundles over the
sphere, the product is the tensor product of virtual bundles and the restriction maps restrict
bundles; at `S^0` this is the ring `RO(Pin(2))`.  The Bott classes `b_{2H}` and `b_{8D}` multiply
each group isomorphically onto another one.  By these isomorphisms the groups with `a < 0` or
`b < 0` are determined by the others, so that any two such rings are isomorphic.

That there is such a ring is a theorem, the equivariant Bott periodicity, which the source takes
from the literature.
See more: hopkins-lin-shi-xu-10-8, §6.1, items (I), (II), (IV), (VI).
Catalogue: ht-con-multiplicative-pairing-on-pin-2-equivariant-ko-theory-of-rep. -/
structure Pin2KOTheory where
  /-- The group `KO^0_{Pin(2)}(S^{aH+bR̃})` at the index `(a, b)`. -/
  group : ℤ × ℤ → Type u
  /-- The addition of virtual bundles. -/
  [addCommGroup : ∀ i, AddCommGroup (group i)]
  /-- The tensor-product pairing, commutative, associative and biadditive, with unit
  `1 ∈ KO^0(S^0)`. -/
  [gCommRing : GCommRing group]
  /-- The map `KO^0(S^{bH+dR̃}) → KO^0(S^{aH+cR̃})` induced by the inclusion, `(a, c) ≤ (b, d)`. -/
  res : ∀ {i j : ℤ × ℤ}, i ≤ j → group j →+ group i
  /-- The identity inclusion induces the identity. -/
  res_refl : ∀ {i : ℤ × ℤ} (x : group i), res le_rfl x = x
  /-- Restriction is functorial. -/
  res_res : ∀ {i j k : ℤ × ℤ} (hij : i ≤ j) (hjk : j ≤ k) (x : group k),
    res hij (res hjk x) = res (hij.trans hjk) x
  /-- Restriction is linear over the pairing: `i^*(x) · y = (i ∧ id)^*(x · y)`. -/
  res_mul : ∀ {i j : ℤ × ℤ} (k : ℤ × ℤ) (h : i ≤ j) (h' : i + k ≤ j + k) (x : group j)
    (y : group k), res h' (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (res h x) y
  /-- For `a, b ≥ 0` the group is the reduced group of virtual equivariant real vector bundles over
  the sphere `S^{aH+bR̃}`. -/
  bundles (a b : ℕ) : group (a, b) ≃+ EquivariantKO.reduced (Pin2Sum.infty a b)
  /-- The restriction maps restrict bundles to the smaller sphere. -/
  bundles_res {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) (x : group (c, d)) :
    (bundles a b (res ⟨Int.ofNat_le.2 h, Int.ofNat_le.2 h'⟩ x)).1 =
      EquivariantKO.pullback _ (Pin2Sum.continuous_inclusion h h') (bundles c d x).1
  /-- The product is the tensor product of virtual bundles: the product of classes on `S^V` and
  `S^W`, drawn back along the collapse `S^V × S^W → S^{V ⊕ W}`, is their exterior tensor product. -/
  bundles_mul {a b c d : ℕ} (x : group (a, b)) (y : group (c, d))
    (z : group ((a + c : ℕ), (b + d : ℕ)))
    (h : GradedMonoid.mk _ z = GradedMonoid.mk _ (GradedMonoid.GMul.mul x y)) :
    EquivariantKO.pullback _ Pin2Sum.continuous_smash (bundles (a + c) (b + d) z).1 =
      EquivariantKO.pullback (MulActionHom.fst pin2 _ _) continuous_fst (bundles a b x).1 *
        EquivariantKO.pullback (MulActionHom.snd pin2 _ _) continuous_snd (bundles c d y).1
  /-- `KO^0_{Pin(2)}(S^0) = KO_{Pin(2)}(pt) ≅ RO(Pin(2))` as rings. -/
  zeroEquiv : group 0 ≃+* FDRep.realRepresentationRing pin2
  /-- This isomorphism takes a virtual bundle over `S^0` to its fibre over the origin. -/
  zeroEquiv_bundles {n : ℕ} (ρ : pin2 →* Matrix (Fin n) (Fin n) ℝ) (hρ : Continuous ρ) :
    EquivariantKO.atPoint (Pin2Sum.origin 0 0)
      (bundles 0 0 (zeroEquiv.symm (matrixRepClass ρ hρ))).1 = EquivariantKO.of (.ofRep _ ρ hρ)
  /-- The Bott class `b_{2H} ∈ KO^0_{Pin(2)}(S^{2H})`.
  See more: hopkins-lin-shi-xu-10-8, §6.1, item (IV).
  Catalogue: ht-def-bott-periodicity-class. -/
  bott2H : group (2, 0)
  /-- The Bott class `b_{8D} ∈ KO^0_{Pin(2)}(S^{8R̃})`.
  See more: hopkins-lin-shi-xu-10-8, §6.1, item (IV).
  Catalogue: ht-def-bott-periodicity-class. -/
  bott8D : group (0, 8)
  /-- The restriction `γ(H)² b_{2H}` of `b_{2H}` to `S^0` is `A - 2B - 2D + 2`. -/
  res_bott2H : zeroEquiv (res (i := 0) (Prod.mk_le_mk.2 ⟨by norm_num, le_rfl⟩) bott2H) =
    pin2GenA - 2 * pin2GenB - 2 * pin2GenD + 2
  /-- The restriction `γ(D)⁸ b_{8D}` of `b_{8D}` to `S^0` is `8(1 - D)`. -/
  res_bott8D : zeroEquiv (res (i := 0) (Prod.mk_le_mk.2 ⟨le_rfl, by norm_num⟩) bott8D) =
    8 * (1 - pin2GenD)
  /-- Multiplication by `b_{2H}` is an isomorphism `KO^0(S^{aH+bR̃}) ≅ KO^0(S^{(a+2)H+bR̃})`. -/
  bijective_bott2H : ∀ i, Function.Bijective fun x : group i => GradedMonoid.GMul.mul bott2H x
  /-- Multiplication by `b_{8D}` is an isomorphism `KO^0(S^{aH+bR̃}) ≅ KO^0(S^{aH+(b+8)R̃})`. -/
  bijective_bott8D : ∀ i, Function.Bijective fun x : group i => GradedMonoid.GMul.mul bott8D x

namespace Pin2KOTheory

attribute [instance] addCommGroup gCommRing

variable (E : Pin2KOTheory.{u})

/-- The Euler class `γ(D) ∈ KO^0_{Pin(2)}(S^{-R̃})`: the restriction of `1 ∈ KO^0(S^0)` along
`S^{-R̃} ⊆ S^0`. Multiplication by `γ(D)` is the restriction along `S^{-R̃} ∧ X ⊆ X`.
See more: hopkins-lin-shi-xu-10-8, §6.1, item (III).
Catalogue: ht-def-equivariant-euler-class-2. -/
def eulerD : E.group (0, -1) :=
  E.res (i := (0, -1)) (j := (0, 0)) (Prod.mk_le_mk.2 ⟨le_rfl, by norm_num⟩)
    GradedMonoid.GOne.one

/-- The Euler class `γ(H) ∈ KO^0_{Pin(2)}(S^{-H})`: the restriction of `1 ∈ KO^0(S^0)` along
`S^{-H} ⊆ S^0`. Multiplication by `γ(H)` is the restriction along `S^{-H} ∧ X ⊆ X`.
See more: hopkins-lin-shi-xu-10-8, §6.1, item (III).
Catalogue: ht-def-equivariant-euler-class-2. -/
def eulerH : E.group (-1, 0) :=
  E.res (i := (-1, 0)) (j := (0, 0)) (Prod.mk_le_mk.2 ⟨by norm_num, le_rfl⟩)
    GradedMonoid.GOne.one

end Pin2KOTheory

/-- The unit sphere `S(4kH)` of `4kH = ℍ^{4k}`, with the Euclidean (L²) norm.
See more: hopkins-lin-shi-xu-10-8, §6.2, p. 79, prose.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
abbrev pin2UnitSphere (k : ℕ) : Type :=
  Metric.sphere (0 : PiLp 2 fun _ : Fin (4 * k) => ℍ[ℝ]) 1

/-- The action of Pin(2) on `S(4kH)`, by left multiplication in each coordinate (the
representation `H`). It is isometric, since unit quaternions have norm one.
See more: hopkins-lin-shi-xu-10-8, §6.2, p. 79, prose.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
instance pin2UnitSphere.mulAction (k : ℕ) : MulAction pin2 (pin2UnitSphere k) where
  smul q x := ⟨WithLp.toLp 2 fun m => ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) * x.1 m, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2]
    simp only [CStarRing.norm_coe_unitary_mul]
    rw [← PiLp.norm_eq_of_L2, ← mem_sphere_zero_iff_norm]
    exact x.2⟩
  one_smul x := Subtype.ext (PiLp.ext fun m => one_mul (x.1 m))
  mul_smul q r x := Subtype.ext (PiLp.ext fun m =>
    mul_assoc ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) ((r : unitary ℍ[ℝ]) : ℍ[ℝ]) (x.1 m))

/-- Each element of Pin(2) acts on `S(4kH)` by a continuous map.
See more: hopkins-lin-shi-xu-10-8, §6.2, p. 79, prose.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
instance pin2UnitSphere.continuousConstSMul (k : ℕ) :
    ContinuousConstSMul pin2 (pin2UnitSphere k) where
  continuous_const_smul q := by
    refine continuous_induced_rng.2 ?_
    change Continuous fun x : pin2UnitSphere k =>
      WithLp.toLp 2 fun m => ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) * x.1 m
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => continuous_const.mul
      ((PiLp.continuous_apply 2 _ m).comp continuous_subtype_val))

/-- The representation sphere `S^{nR̃}`: the one-point compactification of `nR̃ = ℝ^n`, based at
`∞`. Pin(2) acts through `R̃` in each coordinate (`Quaternion.pin2SignSphere.mulAction`).
See more: hopkins-lin-shi-xu-10-8, §6.2, p. 79, prose.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
abbrev pin2SignSphere (n : ℕ) : Type :=
  OnePoint (Fin n → ℝ)

/-- The action of Pin(2) on `S^{nR̃}`: `g` acts on `ℝ^n` by the scalar `pin2Sign g = ±1` in each
coordinate (the representation `nR̃`) and fixes `∞`. So `S¹` acts trivially and `jS¹` by `-1`.
See more: hopkins-lin-shi-xu-10-8, §6.2, p. 79, prose.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
instance pin2SignSphere.mulAction (n : ℕ) : MulAction pin2 (pin2SignSphere n) where
  smul g := OnePoint.map fun x m => pin2Sign g (x m)
  one_smul y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe x =>
      show OnePoint.some (fun m => pin2Sign 1 (x m)) = OnePoint.some x
      exact congrArg OnePoint.some (funext fun m => by rw [map_one, Module.End.one_apply])
  mul_smul g h y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe x =>
      show OnePoint.some (fun m => pin2Sign (g * h) (x m)) =
        OnePoint.some (fun m => pin2Sign g (pin2Sign h (x m)))
      exact congrArg OnePoint.some (funext fun m => by rw [map_mul, Module.End.mul_apply])

/-- Each element of Pin(2) acts on `S^{nR̃}` by a homeomorphism, the one-point extension of the
linear automorphism `pin2Sign g` of `ℝ^n`.
See more: hopkins-lin-shi-xu-10-8, §6.2, p. 79, prose.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
instance pin2SignSphere.continuousConstSMul (n : ℕ) :
    ContinuousConstSMul pin2 (pin2SignSphere n) where
  continuous_const_smul g := by
    have hc : ∀ g : pin2, Continuous fun (x : Fin n → ℝ) m => pin2Sign g (x m) := fun g =>
      continuous_pi fun m =>
        (LinearMap.continuous_of_finiteDimensional (pin2Sign g)).comp (continuous_apply m)
    have hinv : ∀ g : pin2, ∀ x : Fin n → ℝ, (fun m => pin2Sign g⁻¹ (pin2Sign g (x m))) = x :=
      fun g x => funext fun m => by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    exact (Homeomorph.onePointCongr (X := Fin n → ℝ) (Y := Fin n → ℝ)
      { toFun := fun x m => pin2Sign g (x m)
        invFun := fun x m => pin2Sign g⁻¹ (x m)
        left_inv := fun x => hinv g x
        right_inv := fun x => by simpa only [inv_inv] using hinv g⁻¹ x
        continuous_toFun := hc g
        continuous_invFun := hc g⁻¹ }).continuous

/-- The collapse map `c^{Pin(2)}_k : S(4kH)_+ → S^0`. It is based and Pin(2)-equivariant, and it
sends all of `S(4kH)` to the non-base point `true`. Here `S^0 = Bool`, based at `false`, and the
added point of `S(4kH)_+ = S(4kH) ⊕ Unit` is the base point.
See more: hopkins-lin-shi-xu-10-8, §6.2, p. 79, prose.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
def pin2Collapse (k : ℕ) : C(pin2UnitSphere k ⊕ Unit, Bool) :=
  ⟨Sum.elim (fun _ => true) fun _ => false, continuous_const.sumElim continuous_const⟩

/-- The inclusion `i : S^0 → S^{nR̃}` of the fixed points `{∞, 0}`. The base point `false` goes to
`∞` and `true` goes to `0`. Here `S^{nR̃}` is `pin2SignSphere n`, the one-point compactification of
`ℝ^n` with Pin(2) acting through `R̃`.
See more: hopkins-lin-shi-xu-10-8, §6.2, p. 79, prose.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
def pin2SphereInclusion (n : ℕ) : C(Bool, pin2SignSphere n) :=
  ⟨fun b => bif b then ((0 : Fin n → ℝ) : OnePoint (Fin n → ℝ)) else ∞,
    continuous_of_discreteTopology⟩

/-- The composite `c_{Pin(2)}(8k+2)_{8k-4} = i ∘ (id ∧ c^{Pin(2)}_k) :
S^{-(8k+2)R̃} ∧ S(4kH)_+ → S^0`, recorded by its `(8k+2)R̃`-fold suspension
`i ∘ c^{Pin(2)}_k : S(4kH)_+ → S^{(8k+2)R̃}`.
See more: hopkins-lin-shi-xu-10-8, §6.2, p. 79, prose.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
def pin2CollapseShifted (k : ℕ) :
    C(pin2UnitSphere k ⊕ Unit, pin2SignSphere (8 * k + 2)) :=
  (pin2SphereInclusion (8 * k + 2)).comp (pin2Collapse k)

end Quaternion

/-- `kE8` for `k ∈ ℤ`: the orthogonal sum of `|k|` copies of the (positive definite) `E8` form
when `k ≥ 0`, and of `|k|` copies of `-E8` when `k < 0`. It is a bilinear form on `ℤ^{8|k|}`, with
Gram matrix `sign(k) · diag(E₈, …, E₈)`.
See more: hopkins-lin-shi-xu-10-8, §1.1, unnumbered, remark following equation (1.1).
Catalogue: ht-not-notation-ke8-for-negative-k. -/
def LinearMap.BilinForm.multipleE8 (k : ℤ) :
    LinearMap.BilinForm ℤ (Fin 8 × Fin k.natAbs → ℤ) :=
  Matrix.toBilin' (k.sign • Matrix.blockDiagonal fun _ : Fin k.natAbs => CartanMatrix.E₈)
