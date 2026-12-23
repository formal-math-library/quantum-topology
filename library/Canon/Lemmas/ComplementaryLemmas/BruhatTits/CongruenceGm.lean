/-
The group schemes of units congruent to one.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# The group schemes of units congruent to one

For an element `c` of a commutative ring `R` the elements `a` of an `R`-algebra for which `1 + ca`
is a unit form a group under `a * b = a + b + cab`. This is a smooth affine group scheme over `R`.
Over a field in which `c` is invertible it is the multiplicative group, by `a ↦ 1 + ca`; its points
over a domain `R` with `c ≠ 0` are the units of `R` that are congruent to `1` modulo `c`.

So the multiplicative group has many smooth models over a discrete valuation ring. If the residue
field has two elements and `c` is a uniformiser, then the model with `c` and the one with `1` in
place of `c` have the same points over the ring itself, although they are different.

## Main definitions

* `ComplementaryLemmas.CongruenceGm`: the coordinate ring `R[X]` with `1 + cX` inverted, a Hopf algebra.
* `ComplementaryLemmas.CongruenceGm.toLaurent`: its map to the Laurent polynomials over `K`, which sends
  `X` to `(T - 1) / c`.

## Main results

* `ComplementaryLemmas.CongruenceGm.smooth`: the coordinate ring is smooth.
* `ComplementaryLemmas.CongruenceGm.bijective`, `ComplementaryLemmas.CongruenceGm.map_comul`,
  `ComplementaryLemmas.CongruenceGm.counit_apply`: the generic fibre is the multiplicative group.
* `ComplementaryLemmas.CongruenceGm.forall_mem_range_iff`: the integral points.
-/

open Polynomial TensorProduct

noncomputable section

namespace ComplementaryLemmas

universe u v w

variable {R : Type u} [CommRing R]

/-- The coordinate ring of the group scheme of the `a` for which `1 + ca` is a unit: the polynomial
ring `R[X]` with `1 + cX` inverted. -/
def CongruenceGm (c : R) : Type u := Localization.Away (1 + C c * X : R[X])

namespace CongruenceGm

variable (c : R)

instance : CommRing (CongruenceGm c) :=
  inferInstanceAs (CommRing (Localization.Away (1 + C c * X : R[X])))

instance : Algebra R[X] (CongruenceGm c) :=
  inferInstanceAs (Algebra R[X] (Localization.Away (1 + C c * X : R[X])))

instance : IsLocalization.Away (1 + C c * X : R[X]) (CongruenceGm c) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (1 + C c * X : R[X])))

instance : Algebra R (CongruenceGm c) :=
  inferInstanceAs (Algebra R (Localization.Away (1 + C c * X : R[X])))

instance : IsScalarTower R R[X] (CongruenceGm c) :=
  inferInstanceAs (IsScalarTower R R[X] (Localization.Away (1 + C c * X : R[X])))

/-- The coordinate `X`. -/
def gen : CongruenceGm c := algebraMap R[X] _ X

/-- The element `1 + cX` is a unit. -/
theorem isUnit_one_add : IsUnit (1 + algebraMap R (CongruenceGm c) c * gen c) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := CongruenceGm c) (1 + C c * X : R[X])
  rwa [map_add, map_one, map_mul, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply] at h

section Points

variable {c} {A : Type v} [CommRing A] [Algebra R A]

/-- The point of the group scheme with values in `A` that belongs to an element `a` for which
`1 + ca` is a unit. -/
def lift (a : A) (h : IsUnit (1 + algebraMap R A c * a)) : CongruenceGm c →ₐ[R] A :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (1 + C c * X : R[X])) (f := aeval a) fun y => by
    obtain ⟨n, hn⟩ := y.2
    rw [← hn, map_pow]
    exact .pow n (by simpa using h)

@[simp]
theorem lift_gen (a : A) (h : IsUnit (1 + algebraMap R A c * a)) : lift a h (gen c) = a := by
  simp [lift, gen]

/-- A point is determined by its value at the coordinate. -/
theorem hom_ext {f g : CongruenceGm c →ₐ[R] A} (h : f (gen c) = g (gen c)) : f = g := by
  refine IsLocalization.algHom_ext (Submonoid.powers (1 + C c * X : R[X])) ?_
  ext
  exact h

/-- Homomorphisms of algebras preserve the condition that `1 + ca` is a unit. -/
theorem isUnit_map {B : Type w} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) {a : A}
    (h : IsUnit (1 + algebraMap R A c * a)) : IsUnit (1 + algebraMap R B c * f a) := by
  simpa using h.map f

/-- The elements `a` for which `1 + ca` is a unit are closed under `a * b = a + b + cab`. -/
theorem isUnit_add {a b : A} (ha : IsUnit (1 + algebraMap R A c * a))
    (hb : IsUnit (1 + algebraMap R A c * b)) :
    IsUnit (1 + algebraMap R A c * (a + b + c • (a * b))) := by
  convert ha.mul hb using 1
  rw [Algebra.smul_def]
  ring

end Points

/-- The comultiplication, with `X ↦ X ⊗ 1 + 1 ⊗ X + c X ⊗ X`. -/
def comulHom : CongruenceGm c →ₐ[R] CongruenceGm c ⊗[R] CongruenceGm c :=
  lift (gen c ⊗ₜ 1 + 1 ⊗ₜ gen c + c • (gen c ⊗ₜ 1 * 1 ⊗ₜ gen c)) <| isUnit_add
    (isUnit_map (Algebra.TensorProduct.includeLeft :
      CongruenceGm c →ₐ[R] CongruenceGm c ⊗[R] CongruenceGm c) (isUnit_one_add c))
    (isUnit_map (Algebra.TensorProduct.includeRight :
      CongruenceGm c →ₐ[R] CongruenceGm c ⊗[R] CongruenceGm c) (isUnit_one_add c))

/-- The counit, with `X ↦ 0`. -/
def counitHom : CongruenceGm c →ₐ[R] R := lift 0 (by simp)

/-- The inverse of `1 + cX`. -/
def invOneAdd : CongruenceGm c := ↑(isUnit_one_add c).unit⁻¹

theorem mul_invOneAdd : (1 + algebraMap R (CongruenceGm c) c * gen c) * invOneAdd c = 1 :=
  (isUnit_one_add c).mul_val_inv

/-- The antipode, with `X ↦ -X / (1 + cX)`. -/
def antipodeHom : CongruenceGm c →ₐ[R] CongruenceGm c :=
  lift (-(gen c * invOneAdd c)) <| by
    refine .of_mul_eq_one (1 + algebraMap R (CongruenceGm c) c * gen c) ?_
    linear_combination (-algebraMap R (CongruenceGm c) c * gen c) * mul_invOneAdd c

instance : Bialgebra R (CongruenceGm c) :=
  .ofAlgHom (comulHom c) (counitHom c)
    (hom_ext <| by
      simp [comulHom, tmul_add, add_tmul, ← smul_tmul', Algebra.TensorProduct.one_def]
      abel)
    (hom_ext <| by simp [comulHom, counitHom])
    (hom_ext <| by simp [comulHom, counitHom])

@[simp]
theorem comul_gen : Coalgebra.comul (R := R) (gen c) =
    gen c ⊗ₜ 1 + 1 ⊗ₜ gen c + c • gen c ⊗ₜ[R] gen c := by
  change comulHom c (gen c) = _
  rw [comulHom, lift_gen, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

@[simp]
theorem counit_gen : Coalgebra.counit (R := R) (gen c) = 0 :=
  lift_gen (A := R) 0 (by simp)

instance : HopfAlgebra R (CongruenceGm c) :=
  .ofAlgHom (antipodeHom c)
    (hom_ext <| by
      simp [antipodeHom, Algebra.smul_def]
      linear_combination (-gen c) * mul_invOneAdd c)
    (hom_ext <| by
      simp [antipodeHom, Algebra.smul_def]
      linear_combination (-gen c) * mul_invOneAdd c)

/-- The group scheme is smooth. -/
theorem smooth : Algebra.Smooth R (CongruenceGm c) :=
  have : Algebra.Smooth R R[X] := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth R[X] (CongruenceGm c) := .of_isLocalization_Away (1 + C c * X : R[X])
  .comp R R[X] (CongruenceGm c)

instance : Module.Flat R (CongruenceGm c) :=
  have : Module.Flat R[X] (CongruenceGm c) :=
    IsLocalization.flat _ (Submonoid.powers (1 + C c * X : R[X]))
  .trans R R[X] (CongruenceGm c)

section Generic

open LaurentPolynomial

variable {c} (K : Type v) [Field K] [Algebra R K]

theorem one_add_mul_inv_smul (hc : algebraMap R K c ≠ 0) :
    1 + algebraMap R K[T;T⁻¹] c * ((algebraMap R K c)⁻¹ • (T 1 - 1)) = T 1 := by
  rw [IsScalarTower.algebraMap_apply R K K[T;T⁻¹], ← Algebra.smul_def, smul_smul,
    mul_inv_cancel₀ hc, one_smul, add_sub_cancel]

/-- The generic fibre: the map to the Laurent polynomials over `K` with `X ↦ (T - 1) / c`. -/
def toLaurent (hc : algebraMap R K c ≠ 0) : CongruenceGm c →ₐ[R] K[T;T⁻¹] :=
  lift ((algebraMap R K c)⁻¹ • (T 1 - 1)) <| by
    rw [one_add_mul_inv_smul K hc]
    exact isUnit_T 1

variable (hc : algebraMap R K c ≠ 0)

theorem toLaurent_gen : toLaurent K hc (gen c) = (algebraMap R K c)⁻¹ • (T 1 - 1) := lift_gen _ _

theorem smul_toLaurent_gen : c • toLaurent K hc (gen c) = T 1 - 1 := by
  rw [toLaurent_gen, ← algebraMap_smul K c, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The map from the Laurent polynomials to the generic fibre with `T ↦ 1 + cX`. -/
def ofLaurent : K[T;T⁻¹] →ₐ[K] K ⊗[R] CongruenceGm c :=
  AddMonoidAlgebra.lift K _ ℤ ((Units.coeHom _).comp (zpowersHom _ (isUnit_map
    (Algebra.TensorProduct.includeRight : CongruenceGm c →ₐ[R] K ⊗[R] CongruenceGm c)
    (isUnit_one_add c)).unit))

theorem ofLaurent_T : ofLaurent (c := c) K (T 1) = 1 + algebraMap R _ c * 1 ⊗ₜ gen c := by
  rw [ofLaurent, T, AddMonoidAlgebra.lift_single]
  simp

/-- The generic fibre is the multiplicative group: the map on coordinate rings is bijective. -/
theorem bijective : Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId K K[T;T⁻¹])
    (toLaurent K hc) fun _ _ => .all _ _) := by
  have h₁ : (ofLaurent K).comp (Algebra.TensorProduct.lift (Algebra.ofId K K[T;T⁻¹])
      (toLaurent K hc) fun _ _ => .all _ _) = AlgHom.id K _ := by
    refine Algebra.TensorProduct.ext (by ext) (hom_ext ?_)
    simp [toLaurent_gen, ofLaurent_T, smul_tmul', inv_mul_cancel₀ hc]
  have h₂ : (Algebra.TensorProduct.lift (Algebra.ofId K K[T;T⁻¹])
      (toLaurent K hc) fun _ _ => .all _ _).comp (ofLaurent K) = AlgHom.id K _ := by
    refine AddMonoidAlgebra.algHom_ext' (MonoidHom.ext_mint ?_) (by ext)
    change Algebra.TensorProduct.lift _ _ (fun _ _ => .all _ _) (ofLaurent K (T 1)) = T 1
    rw [ofLaurent_T, map_add, map_one, map_mul, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
      toLaurent_gen, IsScalarTower.algebraMap_apply R K (K ⊗[R] _), AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply R K K[T;T⁻¹], one_add_mul_inv_smul K hc]
  exact Function.bijective_iff_has_inverse.2
    ⟨ofLaurent K, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩

/-- The map to the Laurent polynomials respects the comultiplications. -/
theorem map_comul (x : CongruenceGm c) : Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (S := K) (A := K[T;T⁻¹]) (B := K[T;T⁻¹])).restrictScalars R)
    ((Algebra.TensorProduct.includeRight (R := K) (A := K[T;T⁻¹])).restrictScalars R)
    (fun _ _ => .all _ _) (Algebra.TensorProduct.map (toLaurent K hc) (toLaurent K hc)
      (Coalgebra.comul x)) = Coalgebra.comul (R := K) (toLaurent K hc x) := by
  refine DFunLike.congr_fun (f := ((Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (S := K) (A := K[T;T⁻¹])
      (B := K[T;T⁻¹])).restrictScalars R)
    ((Algebra.TensorProduct.includeRight (R := K) (A := K[T;T⁻¹])).restrictScalars R)
    (fun _ _ => .all _ _)).comp (Algebra.TensorProduct.map (toLaurent K hc)
      (toLaurent K hc))).comp (Bialgebra.comulAlgHom R (CongruenceGm c)))
    (g := ((Bialgebra.comulAlgHom K K[T;T⁻¹]).restrictScalars R).comp (toLaurent K hc))
    (hom_ext ?_) x
  simp [toLaurent_gen]
  rw [← algebraMap_smul K c, smul_smul, mul_inv_cancel₀ hc, one_smul, ← smul_add, ← smul_add]
  congr 1
  simp only [sub_tmul, tmul_sub, Algebra.TensorProduct.one_def]
  abel

/-- The map to the Laurent polynomials respects the counits. -/
theorem counit_apply (x : CongruenceGm c) : Coalgebra.counit (R := K) (toLaurent K hc x) =
    algebraMap R K (Coalgebra.counit (R := R) x) := by
  refine DFunLike.congr_fun (f := ((Bialgebra.counitAlgHom K K[T;T⁻¹]).restrictScalars R).comp
    (toLaurent K hc)) (g := (Algebra.ofId R K).comp (Bialgebra.counitAlgHom R (CongruenceGm c)))
    (hom_ext ?_) x
  simp [toLaurent_gen]

/-- Over a domain the coordinate ring is a subring of the Laurent polynomials. -/
theorem toLaurent_injective (h : Function.Injective (algebraMap R K)) :
    Function.Injective (toLaurent K hc) := by
  convert (bijective K hc).injective.comp
    (Algebra.TensorProduct.includeRight_injective (R := R) (A := K) (B := CongruenceGm c) h)
  ext
  simp

/-- The integral points of the group scheme are the units congruent to `1` modulo `c`: a point `g`
of the multiplicative group over `K` is integral on the coordinate ring if and only if its
coordinate `g(T)` is `1 + ca` for an element `a` of `R` for which this is a unit of `R`. -/
theorem forall_mem_range_iff (h : Function.Injective (algebraMap R K)) (g : K[T;T⁻¹] →ₐ[K] K) :
    (∀ x, g (toLaurent K hc x) ∈ (algebraMap R K).range) ↔
      ∃ a : R, IsUnit (1 + c * a) ∧ g (T 1) = algebraMap R K (1 + c * a) := by
  have hg : g (T 1) = 1 + algebraMap R K c * g (toLaurent K hc (gen c)) := by
    rw [← Algebra.smul_def, ← AlgHom.map_smul_of_tower, smul_toLaurent_gen, map_sub, map_one,
      add_sub_cancel]
  refine ⟨fun hx => ?_, fun ⟨a, ha, hga⟩ x => ?_⟩
  · obtain ⟨a, ha⟩ := hx (gen c)
    obtain ⟨b, hb⟩ := hx (invOneAdd c)
    refine ⟨a, .of_mul_eq_one b (h ?_), ?_⟩
    · have := congrArg ((g.restrictScalars R).comp (toLaurent K hc)) (mul_invOneAdd c)
      rw [map_mul, map_add, map_one, map_mul, AlgHom.commutes] at this
      simpa [ha, hb] using this
    · rw [hg, ← ha, map_add, map_one, map_mul]
  · refine ⟨lift (A := R) a ha x, ?_⟩
    refine DFunLike.congr_fun (f := (Algebra.ofId R K).comp (lift (A := R) a ha))
      (g := (g.restrictScalars R).comp (toLaurent K hc)) (hom_ext (mul_left_cancel₀ hc ?_)) x
    rw [hga, map_add, map_one, map_mul] at hg
    simpa using add_left_cancel hg

end Generic

end CongruenceGm

end ComplementaryLemmas
