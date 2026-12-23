import Canon.Lemmas.GroupCohomology.TrivialCup
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The cup product in the cohomology of a group with trivial ring coefficients

For a commutative ring `k` on which a group `G` acts trivially, the product of inhomogeneous
cochains, the first factor on the first arguments and the second on the last ones, descends to
the groups `H^n(G, k)` of Mathlib.

## Main definitions

* `groupCohomology.trivialCup p q`: the cup product `H^p(G, k) × H^q(G, k) → H^(p+q)(G, k)`.
-/

universe u

open CategoryTheory

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The product of two cocycles is a cocycle. -/
theorem d_mulAt_iCocycles {p q : ℕ} (z : cocycles (Rep.trivial k G k) p)
    (w : cocycles (Rep.trivial k G k) q) :
    inhomogeneousCochains.d (Rep.trivial k G k) (p + q)
      (TrivialCup.mulAt rfl (iCocycles _ p z) (iCocycles _ q w)) = 0 := by
  refine (TrivialCup.d_mulAt _ _ _).trans ?_
  rw [TrivialCup.d_iCocycles, TrivialCup.d_iCocycles]
  funext x
  show (0 : k) * _ + ((-1 : ℤ) ^ p) • (_ * (0 : k)) = 0
  simp

/-- The product of two cocycles, as a cocycle. -/
noncomputable def cocycleMul {p q : ℕ} (z : cocycles (Rep.trivial k G k) p)
    (w : cocycles (Rep.trivial k G k) q) : cocycles (Rep.trivial k G k) (p + q) :=
  cocyclesMk (A := Rep.trivial k G k) (TrivialCup.mulAt rfl (iCocycles _ p z) (iCocycles _ q w))
    (by exact d_mulAt_iCocycles z w)

/-- The values of the product of two cocycles. -/
theorem iCocycles_cocycleMul {p q : ℕ} (z : cocycles (Rep.trivial k G k) p)
    (w : cocycles (Rep.trivial k G k) q) :
    iCocycles _ (p + q) (cocycleMul z w) =
      TrivialCup.mulAt rfl (iCocycles _ p z) (iCocycles _ q w) :=
  iCocycles_mk _ (d_mulAt_iCocycles z w)

/-- The class of the product of two cocycles, as a bilinear map. -/
noncomputable def cocycleMulClass (p q : ℕ) :
    cocycles (Rep.trivial k G k) p →ₗ[k] cocycles (Rep.trivial k G k) q →ₗ[k]
      groupCohomology (Rep.trivial k G k) (p + q) :=
  LinearMap.mk₂ k (fun z w => π _ _ (cocycleMul z w))
    (fun z z' w => by
      rw [← map_add]
      congr 1
      apply (ModuleCat.mono_iff_injective (iCocycles _ (p + q))).1 inferInstance
      rw [map_add, iCocycles_cocycleMul, iCocycles_cocycleMul, iCocycles_cocycleMul, map_add]
      funext x
      exact add_mul _ _ _)
    (fun r z w => by
      rw [← map_smul]
      congr 1
      apply (ModuleCat.mono_iff_injective (iCocycles _ (p + q))).1 inferInstance
      rw [map_smul, iCocycles_cocycleMul, iCocycles_cocycleMul, map_smul]
      funext x
      exact mul_assoc _ _ _)
    (fun z w w' => by
      rw [← map_add]
      congr 1
      apply (ModuleCat.mono_iff_injective (iCocycles _ (p + q))).1 inferInstance
      rw [map_add, iCocycles_cocycleMul, iCocycles_cocycleMul, iCocycles_cocycleMul, map_add]
      funext x
      exact mul_add _ _ _)
    (fun r z w => by
      rw [← map_smul]
      congr 1
      apply (ModuleCat.mono_iff_injective (iCocycles _ (p + q))).1 inferInstance
      rw [map_smul, iCocycles_cocycleMul, iCocycles_cocycleMul, map_smul]
      funext x
      exact mul_left_comm _ _ _)

/-- The values of a coboundary cocycle. -/
theorem iCocycles_toCocycles {A : Rep k G} {i n : ℕ} (h : (inhomogeneousCochains A).X i) :
    iCocycles A n (toCocycles A i n h) = (inhomogeneousCochains A).d i n h :=
  ConcreteCategory.congr_hom ((inhomogeneousCochains A).toCycles_i i n) h

/-- The differential of the product of a cochain with a cocycle. -/
theorem d_mulAt_toCocycles {p q m n : ℕ} (hm : p + q = m) (hn : p + 1 + q = n)
    (h : (Fin p → G) → k) (w : cocycles (Rep.trivial k G k) q) :
    (inhomogeneousCochains (Rep.trivial k G k)).d m n (TrivialCup.mulAt hm h (iCocycles _ q w)) =
      TrivialCup.mulAt hn ((inhomogeneousCochains (Rep.trivial k G k)).d p (p + 1) h)
        (iCocycles _ q w) := by
  obtain rfl : n = m + 1 := by omega
  rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
  refine (TrivialCup.d_mulAt hm h (iCocycles _ q w)).trans ?_
  rw [TrivialCup.d_iCocycles]
  funext x
  show _ + ((-1 : ℤ) ^ p) • (_ * (0 : k)) = _
  simp [TrivialCup.mulAt]

/-- A product with a coboundary has class zero. -/
theorem π_cocycleMul_toCocycles_left {p q : ℕ}
    (h : (inhomogeneousCochains (Rep.trivial k G k)).X ((ComplexShape.up ℕ).prev p))
    (w : cocycles (Rep.trivial k G k) q) :
    π _ _ (cocycleMul (toCocycles _ _ p h) w) = 0 := by
  cases p with
  | zero =>
    have h0 : toCocycles (Rep.trivial k G k) ((ComplexShape.up ℕ).prev 0) 0 h = 0 := by
      apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
      rw [iCocycles_toCocycles, (inhomogeneousCochains _).shape _ _ (by simp), map_zero]
      rfl
    rw [h0]
    exact LinearMap.map_zero₂ (cocycleMulClass 0 q) w
  | succ p =>
    revert h
    rw [CochainComplex.prev_nat_succ]
    intro h
    rw [TrivialCup.π_eq_zero_iff]
    have hp : (ComplexShape.up ℕ).prev (p + 1 + q) = p + q := by
      rw [show p + 1 + q = p + q + 1 by omega, CochainComplex.prev_nat_succ]
    rw [hp]
    refine ⟨TrivialCup.mulAt rfl h (iCocycles _ q w), ?_⟩
    apply (ModuleCat.mono_iff_injective (iCocycles _ (p + 1 + q))).1 inferInstance
    rw [iCocycles_toCocycles, iCocycles_cocycleMul, iCocycles_toCocycles]
    exact d_mulAt_toCocycles rfl rfl h w

/-- A product with a coboundary on the right has class zero. -/
theorem π_cocycleMul_toCocycles_right {p q : ℕ} (z : cocycles (Rep.trivial k G k) p)
    (h : (inhomogeneousCochains (Rep.trivial k G k)).X ((ComplexShape.up ℕ).prev q)) :
    π _ _ (cocycleMul z (toCocycles _ _ q h)) = 0 := by
  cases q with
  | zero =>
    have h0 : toCocycles (Rep.trivial k G k) ((ComplexShape.up ℕ).prev 0) 0 h = 0 := by
      apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
      rw [iCocycles_toCocycles, (inhomogeneousCochains _).shape _ _ (by simp), map_zero]
      rfl
    rw [h0]
    exact (cocycleMulClass p 0 z).map_zero
  | succ q =>
    revert h
    rw [CochainComplex.prev_nat_succ]
    intro h
    rw [TrivialCup.π_eq_zero_iff]
    have hp : (ComplexShape.up ℕ).prev (p + (q + 1)) = p + q := CochainComplex.prev_nat_succ _
    rw [hp]
    refine ⟨(-1 : ℤ) ^ p • TrivialCup.mulAt rfl (iCocycles _ p z) h, ?_⟩
    apply (ModuleCat.mono_iff_injective (iCocycles _ (p + (q + 1)))).1 inferInstance
    rw [iCocycles_toCocycles, iCocycles_cocycleMul, iCocycles_toCocycles, map_zsmul,
      inhomogeneousCochains.d_def]
    erw [inhomogeneousCochains.d_def]
    erw [TrivialCup.d_mulAt rfl (iCocycles _ p z) h, TrivialCup.d_iCocycles]
    funext x
    show ((-1 : ℤ) ^ p) • ((0 : k) * _ + ((-1 : ℤ) ^ p) • (_ * _)) = _
    rw [zero_mul, zero_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rfl

/-- The **cup product** in the cohomology of the group `G` with coefficients in the commutative
ring `k` with trivial action: the `k`-bilinear map `H^p(G, k) × H^q(G, k) → H^(p+q)(G, k)`
sending the classes of cocycles `f` and `g` to the class of
`(x_1, …, x_(p+q)) ↦ f (x_1, …, x_p) g (x_(p+1), …, x_(p+q))`.

See more: standard textbooks
Convention: on Mathlib's `groupCohomology` of the trivial representation, whose cochains are inhomogeneous; no sign is inserted. -/
noncomputable def trivialCup (p q : ℕ) :
    groupCohomology (Rep.trivial k G k) p →ₗ[k] groupCohomology (Rep.trivial k G k) q →ₗ[k]
      groupCohomology (Rep.trivial k G k) (p + q) :=
  LinearMap.compl₁₂
    (LinearMap.liftQ₂ (LinearMap.ker (π (Rep.trivial k G k) p).hom)
      (LinearMap.ker (π (Rep.trivial k G k) q).hom) (cocycleMulClass p q)
      (fun z hz => by
        obtain ⟨h, rfl⟩ := (TrivialCup.π_eq_zero_iff z).1 hz
        exact LinearMap.ext fun w => π_cocycleMul_toCocycles_left h w)
      (fun w hw => by
        obtain ⟨h, rfl⟩ := (TrivialCup.π_eq_zero_iff w).1 hw
        exact LinearMap.ext fun z => π_cocycleMul_toCocycles_right z h))
    ((π (Rep.trivial k G k) p).hom.quotKerEquivOfSurjective
      fun x => groupCohomology_induction_on x fun y => ⟨y, rfl⟩).symm.toLinearMap
    ((π (Rep.trivial k G k) q).hom.quotKerEquivOfSurjective
      fun x => groupCohomology_induction_on x fun y => ⟨y, rfl⟩).symm.toLinearMap

end groupCohomology
