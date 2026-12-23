import Canon.Lemmas.ComplementaryLemmas.HarishChandra.AbelianPair
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Derivative
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.PowerSeriesUnits

/-!
# The multiplicative group in the group of affine transformations

The affine transformations `x ↦ u x + c` of a commutative algebra `A` form a group with the Lie
algebra of the pairs `(a, b)`, `⁅(a, b), (a', b')⁆ = (0, a b' - a' b)`. The group `Aˣ` of the
transformations `x ↦ u x` acts on it by `Ad u (a, b) = (a, u b)`, and its Lie algebra is the algebra
`A` of the pairs `(a, 0)`. For `A = k⟦t⟧` this is a Harish-Chandra pair with an infinite-dimensional
quotient of Lie algebras.

## Main definitions

All names are in `ComplementaryLemmas`.

* `AffineLie A`: the Lie algebra.
* `affinePair`: the Harish-Chandra pair.
* `affineArcPair`: the pair for the power series over an infinite field.
* `AffineModule M`, `affineGKModule`: the module `M × M` of an `A`-module `M`.
* `affineArcModule`: the case of the power series.
* `arcIdeal`: the pairs of power series divisible by `tⁱ`.
-/

noncomputable section

open HopfAlgebra LieAlgebra PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

variable {k : Type*} [Field k]

/-- The Lie algebra of the affine transformations of `A`: pairs `(a, b)`. -/
def AffineLie (A : Type*) : Type _ := A × A

namespace AffineLie

variable {A : Type*} [CommRing A] [Algebra k A]

instance : AddCommGroup (AffineLie A) := inferInstanceAs (AddCommGroup (A × A))

instance : Module k (AffineLie A) := inferInstanceAs (Module k (A × A))

/-- The bracket `⁅(a, b), (a', b')⁆ = (0, a b' - a' b)`. -/
instance : LieRing (AffineLie A) where
  bracket x y := (0, x.1 * y.2 - y.1 * x.2)
  add_lie x y z := Prod.ext (add_zero 0).symm <| by
    change (x.1 + y.1) * z.2 - z.1 * (x.2 + y.2) = x.1 * z.2 - z.1 * x.2 + (y.1 * z.2 - z.1 * y.2)
    ring
  lie_add x y z := Prod.ext (add_zero 0).symm <| by
    change x.1 * (y.2 + z.2) - (y.1 + z.1) * x.2 = x.1 * y.2 - y.1 * x.2 + (x.1 * z.2 - z.1 * x.2)
    ring
  lie_self x := Prod.ext rfl (sub_self _)
  leibniz_lie x y z := Prod.ext (add_zero 0).symm <| by
    change x.1 * (y.1 * z.2 - z.1 * y.2) - 0 * x.2 =
      0 * z.2 - z.1 * (x.1 * y.2 - y.1 * x.2) + (y.1 * (x.1 * z.2 - z.1 * x.2) - 0 * y.2)
    ring

/-- The value of the bracket. -/
theorem lie_eq (x y : AffineLie A) : ⁅x, y⁆ = ((0, x.1 * y.2 - y.1 * x.2) : A × A) := rfl

instance : LieAlgebra k (AffineLie A) where
  lie_smul c x y := Prod.ext (smul_zero c).symm <| by
    change x.1 * (c • y.2) - (c • y.1) * x.2 = c • (x.1 * y.2 - y.1 * x.2)
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

variable (k A) in
/-- The pairs `(a, 0)`. -/
def torus : LieSubalgebra k (AffineLie A) where
  carrier := {x | x.2 = 0}
  add_mem' {x y} hx hy := by
    change x.2 + y.2 = 0
    rw [show x.2 = 0 from hx, show y.2 = 0 from hy, add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := by
    change c • x.2 = 0
    rw [show x.2 = 0 from hx, smul_zero]
  lie_mem' {x y} hx hy := by
    change x.1 * y.2 - y.1 * x.2 = 0
    rw [show x.2 = 0 from hx, show y.2 = 0 from hy, mul_zero, mul_zero, sub_zero]

variable (k A) in
/-- The pairs `(a, 0)` are the commutative Lie algebra `A`. -/
def torusEquiv : A ≃ₗ⁅k⁆ torus k A where
  toFun a := ⟨(a, 0), rfl⟩
  invFun x := x.1.1
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero 0).symm)
  map_smul' c _ := Subtype.ext (Prod.ext rfl (smul_zero c).symm)
  map_lie' {a b} := Subtype.ext <| Prod.ext
    (by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]; rfl) <| by
      change 0 = a * 0 - b * 0
      rw [mul_zero, mul_zero, sub_zero]
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl x.2.symm)

end AffineLie

section Pair

variable {A : Type*} [CommRing A] [Algebra k A] (S : RegularFunctions k Aˣ)
  (e : PointDerivation k S.Ring ≃ₗ⁅k⁆ A)
  (hS : ∀ x : A, x ≠ 0 → ∃ ℓ : Module.Dual k A, ℓ x ≠ 0 ∧ S.HasDerivative
    (fun u ↦ LinearMap.mulLeft k (u : A)) (fun ξ ↦ LinearMap.mulLeft k (e ξ)) ℓ)

/-- The Harish-Chandra pair of the group `Aˣ` in the group of affine transformations of `A`. -/
def affinePair : HarishChandraPair k (AffineLie A) Aˣ where
  regular := S
  Ad := MonoidHom.toHomUnits
    { toFun u := LinearMap.prodMap LinearMap.id (LinearMap.mulLeft k (u : A))
      map_one' := LinearMap.ext fun x ↦ Prod.ext rfl (one_mul x.2)
      map_mul' u v := LinearMap.ext fun x ↦ Prod.ext rfl (mul_assoc (u : A) v x.2) }
  map_lie u x y := Prod.ext rfl <| by
    change (u : A) * (x.1 * y.2 - y.1 * x.2) = x.1 * (u * y.2) - y.1 * (u * x.2)
    ring
  lieAlgebra := AffineLie.torus k A
  lieEquiv := e.trans (AffineLie.torusEquiv k A)
  lieEquiv_adjoint u ξ := by
    rw [S.adjoint_eq_self]
    exact Prod.ext rfl (mul_zero (u : A)).symm
  exists_hasDerivative x hx := by
    by_cases h : x.2 = 0
    · have h1 : x.1 ≠ 0 := fun h1 ↦ hx (Prod.ext h1 h)
      obtain ⟨ℓ, hℓ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x.1).1 h1)
      exact ⟨ℓ ∘ₗ LinearMap.fst k A A, hℓ, fun y ↦ ⟨algebraMap k S.Ring (ℓ y.1),
        fun u ↦ AlgHom.commutes _ _, fun ξ ↦ (RegularFunctions.toForm_algebraMap ξ _).trans
          (map_zero ℓ).symm⟩⟩
    · obtain ⟨ℓ, hℓ, h'⟩ := hS x.2 h
      refine ⟨ℓ ∘ₗ LinearMap.snd k A A, hℓ, fun y ↦ ?_⟩
      obtain ⟨f, hf, hf'⟩ := h' y.2
      refine ⟨f, hf, fun ξ ↦ (hf' ξ).trans (congrArg ℓ ?_)⟩
      change e ξ * y.2 = e ξ * y.2 - y.1 * 0
      rw [mul_zero, sub_zero]

/-- `Ad u (a, b) = (a, u b)`. -/
theorem affinePair_Ad (u : Aˣ) (x : AffineLie A) :
    ((affinePair S e hS).Ad u : Module.End k (AffineLie A)) x = ((x.1, u * x.2) : A × A) :=
  rfl

end Pair

/-- The space `M × M` of column vectors of length two over an `A`-module `M`. -/
def AffineModule (M : Type*) : Type _ := M × M

section Module

variable {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M]

instance : AddCommGroup (AffineModule M) := inferInstanceAs (AddCommGroup (M × M))

instance : Module k (AffineModule M) := inferInstanceAs (Module k (M × M))

/-- The matrix with rows `(a, b)` and `(0, 0)` acts on column vectors. -/
instance : LieRingModule (AffineLie A) (AffineModule M) where
  bracket x v := (x.1 • v.1 + x.2 • v.2, 0)
  add_lie x y v := Prod.ext (by
    change (x.1 + y.1) • v.1 + (x.2 + y.2) • v.2 = x.1 • v.1 + x.2 • v.2 + (y.1 • v.1 + y.2 • v.2)
    module) (add_zero 0).symm
  lie_add x v w := Prod.ext (by
    change x.1 • (v.1 + w.1) + x.2 • (v.2 + w.2) = x.1 • v.1 + x.2 • v.2 + (x.1 • w.1 + x.2 • w.2)
    module) (add_zero 0).symm
  leibniz_lie x y v := Prod.ext (by
    change x.1 • (y.1 • v.1 + y.2 • v.2) + x.2 • (0 : M) =
      (0 : A) • v.1 + (x.1 * y.2 - y.1 * x.2) • v.2 +
        (y.1 • (x.1 • v.1 + x.2 • v.2) + y.2 • (0 : M))
    module) (add_zero 0).symm

omit [Module k M] [IsScalarTower k A M] [Algebra k A] in
/-- The value of the action. -/
theorem AffineModule.lie_eq (x : AffineLie A) (v : AffineModule M) :
    ⁅x, v⁆ = ((x.1 • v.1 + x.2 • v.2, 0) : M × M) := rfl

instance : LieModule k (AffineLie A) (AffineModule M) where
  smul_lie c x v := Prod.ext (by
    change (c • x.1) • v.1 + (c • x.2) • v.2 = c • (x.1 • v.1 + x.2 • v.2)
    rw [smul_assoc, smul_assoc, smul_add]) (smul_zero c).symm
  lie_smul c x v := Prod.ext (by
    change x.1 • c • v.1 + x.2 • c • v.2 = c • (x.1 • v.1 + x.2 • v.2)
    rw [smul_add, smul_comm x.1 c, smul_comm x.2 c]) (smul_zero c).symm

variable (k A M) in
/-- The units of `A` act on an `A`-module by multiplication. -/
def unitsSMul : Representation k Aˣ M :=
  ((Algebra.lsmul k k M : A →ₐ[k] Module.End k M) : A →* Module.End k M).comp (Units.coeHom A)

/-- An `A`-module `M` on which the units of `A` act algebraically gives the module `M × M` over the
pair of `A`, on which they act by `u (v, w) = (u v, w)`. -/
def affineGKModule {S : RegularFunctions k Aˣ} {e : PointDerivation k S.Ring ≃ₗ⁅k⁆ A}
    {hS : ∀ x : A, x ≠ 0 → ∃ ℓ : Module.Dual k A, ℓ x ≠ 0 ∧ S.HasDerivative
      (fun u ↦ LinearMap.mulLeft k (u : A)) (fun ξ ↦ LinearMap.mulLeft k (e ξ)) ℓ}
    (hM : S.IsAlgebraic (unitsSMul k A M) fun ξ ↦ Algebra.lsmul k k M (e ξ)) :
    (affinePair S e hS).GKModule (AffineModule M) :=
  let ρ : Representation k Aˣ (AffineModule M) :=
    (unitsSMul k A M).prod (Representation.trivial k Aˣ M)
  have h₀ : (fun ξ ↦ LieModule.toEnd k (AffineLie A) (AffineModule M)
      ((affinePair S e hS).lieEquiv ξ)) = fun ξ ↦ (Algebra.lsmul k k M (e ξ)).prodMap 0 :=
    funext fun ξ ↦ LinearMap.ext fun v ↦ Prod.ext
      ((congrArg (e ξ • v.1 + ·) (zero_smul A v.2)).trans (add_zero _)) rfl
  have h := (congrArg (S.IsAlgebraic ρ) h₀).mpr (hM.prod RegularFunctions.isAlgebraic_trivial)
  { rep := ρ
    locallyFinite := h.locallyFinite
    hasDerivative := h.hasDerivative
    rep_lie := fun u x v ↦ Prod.ext (by
      change (u : A) • (x.1 • v.1 + x.2 • v.2) = x.1 • (u : A) • v.1 + ((u : A) * x.2) • v.2
      module) rfl }

end Module

section PowerSeries

variable {M : Type*} [AddCommGroup M] [Module k M] [Module k⟦X⟧ M] [IsScalarTower k k⟦X⟧ M]

/-- On a vector that `tⁿ` kills a power series acts through its first `n` coefficients. -/
theorem smul_eq_sum_coeff {n : ℕ} {v : M} (hv : (X ^ n : k⟦X⟧) • v = 0) (f : k⟦X⟧) :
    f • v = ∑ i : Fin n, coeff i f • (X ^ (i : ℕ) : k⟦X⟧) • v := by
  obtain ⟨g, hg⟩ : X ^ n ∣ f - ∑ i : Fin n, coeff i f • (X ^ (i : ℕ) : k⟦X⟧) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum, Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro i _ hi
      have hi' : m ≠ i := fun h ↦ hi (Fin.ext h.symm)
      simp [coeff_X_pow, hi']
    · simp
  have h : (f - ∑ i : Fin n, coeff i f • (X ^ (i : ℕ) : k⟦X⟧)) • v = 0 := by
    rw [hg, mul_comm, mul_smul, hv, smul_zero]
  rw [sub_smul, sub_eq_zero, Finset.sum_smul] at h
  simpa only [smul_assoc] using h

/-- Invertible power series act algebraically on a module every vector of which is killed by a power
of `t`; the derivative is the action of all power series. -/
theorem isAlgebraic_powerSeriesUnits [Infinite k] (hM : ∀ v : M, ∃ n, (X ^ n : k⟦X⟧) • v = 0) :
    (RegularFunctions.powerSeriesUnits k).IsAlgebraic (unitsSMul k k⟦X⟧ M)
      fun ξ ↦ Algebra.lsmul k k M (RegularFunctions.powerSeriesUnitsLieEquiv ξ) :=
  RegularFunctions.isAlgebraic_iff_forall_exists_sum.2 fun v ↦ by
    obtain ⟨n, hn⟩ := hM v
    refine ⟨n, fun i ↦ RegularFunctions.coeffFunction i, fun i ↦ (X ^ (i : ℕ) : k⟦X⟧) • v,
      fun u ↦ smul_eq_sum_coeff hn u, fun ξ ↦ (smul_eq_sum_coeff hn _).trans ?_⟩
    simp only [RegularFunctions.coeff_powerSeriesUnitsLieEquiv]

variable (k) in
/-- The Harish-Chandra pair of the group of invertible power series in the group of affine
transformations of `k⟦t⟧`. -/
def affineArcPair [Infinite k] : HarishChandraPair k (AffineLie k⟦X⟧) k⟦X⟧ˣ :=
  affinePair (RegularFunctions.powerSeriesUnits k) RegularFunctions.powerSeriesUnitsLieEquiv
    fun x hx ↦ by
      obtain ⟨n, hn⟩ := not_forall.1 (mt (fun h ↦ PowerSeries.ext h : _ → x = 0) hx)
      refine ⟨coeff n, hn, fun y ↦ ⟨∑ p ∈ Finset.antidiagonal n,
        coeff p.2 y • RegularFunctions.coeffFunction p.1, fun u ↦ ?_, fun ξ ↦ ?_⟩⟩
      · rw [LinearMap.mulLeft_apply, coeff_mul, map_sum]
        exact Finset.sum_congr rfl fun p _ ↦ (map_smul _ _ _).trans (mul_comm _ _)
      · rw [LinearMap.mulLeft_apply, coeff_mul, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ (map_smul _ _ _).trans ?_
        rw [RegularFunctions.coeff_powerSeriesUnitsLieEquiv, smul_eq_mul, mul_comm]

/-- The module `M × M` over the pair of the power series, for a module `M` every vector of which is
killed by a power of `t`. -/
def affineArcModule [Infinite k] (hM : ∀ v : M, ∃ n, (X ^ n : k⟦X⟧) • v = 0) :
    (affineArcPair k).GKModule (AffineModule M) :=
  affineGKModule (isAlgebraic_powerSeriesUnits hM)

variable (k) in
/-- The ideal of the pairs of power series divisible by `tⁱ`. -/
def arcIdeal (i : ℕ) : LieIdeal k (AffineLie k⟦X⟧) where
  carrier := {x | X ^ i ∣ x.1 ∧ X ^ i ∣ x.2}
  add_mem' hx hy := ⟨dvd_add hx.1 hy.1, dvd_add hx.2 hy.2⟩
  zero_mem' := ⟨dvd_zero _, dvd_zero _⟩
  smul_mem' c _ hx := ⟨dvd_smul_of_dvd c hx.1, dvd_smul_of_dvd c hx.2⟩
  lie_mem hx := ⟨dvd_zero _, dvd_sub (dvd_mul_of_dvd_right hx.2 _) (dvd_mul_of_dvd_left hx.1 _)⟩

/-- The members of the ideal are the pairs whose first `i` coefficients vanish. -/
theorem mem_arcIdeal {i : ℕ} {x : AffineLie k⟦X⟧} :
    x ∈ arcIdeal k i ↔ ∀ m < i, coeff m x.1 = 0 ∧ coeff m x.2 = 0 := by
  change X ^ i ∣ x.1 ∧ X ^ i ∣ x.2 ↔ _
  rw [X_pow_dvd_iff, X_pow_dvd_iff]
  exact ⟨fun h m hm ↦ ⟨h.1 m hm, h.2 m hm⟩, fun h ↦ ⟨fun m hm ↦ (h m hm).1, fun m hm ↦ (h m hm).2⟩⟩

theorem arcIdeal_antitone : Antitone (arcIdeal k) := fun _ _ hij _ hx ↦
  mem_arcIdeal.2 fun m hm ↦ mem_arcIdeal.1 hx m (hm.trans_le hij)

/-- The ideals have finite codimension. -/
theorem finiteDimensional_quotient_arcIdeal (i : ℕ) :
    FiniteDimensional k (AffineLie k⟦X⟧ ⧸ (arcIdeal k i : Submodule k (AffineLie k⟦X⟧))) := by
  let r : AffineLie k⟦X⟧ →ₗ[k] (Fin i → k × k) := LinearMap.pi fun m ↦
    (coeff (m : ℕ)).prodMap (coeff (m : ℕ))
  have hr : (arcIdeal k i : Submodule k (AffineLie k⟦X⟧)) = LinearMap.ker r := by
    ext x
    refine mem_arcIdeal.trans ⟨fun h ↦ funext fun m ↦ Prod.ext (h m m.2).1 (h m m.2).2,
      fun h m hm ↦ ?_⟩
    have e := congrFun h ⟨m, hm⟩
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  rw [hr]
  exact Module.Finite.equiv r.quotKerEquivRange.symm

/-- The ideals have intersection `0`. -/
theorem iInf_arcIdeal : ⨅ i, arcIdeal k i = ⊥ := eq_bot_iff.2 fun x hx ↦ by
  rw [LieSubmodule.mem_iInf] at hx
  rw [LieSubmodule.mem_bot]
  exact Prod.ext (PowerSeries.ext fun m ↦ (mem_arcIdeal.1 (hx (m + 1)) m m.lt_succ_self).1)
    (PowerSeries.ext fun m ↦ (mem_arcIdeal.1 (hx (m + 1)) m m.lt_succ_self).2)

/-- The Lie algebra is complete for these ideals. -/
theorem exists_forall_sub_mem_arcIdeal {f : ℕ → AffineLie k⟦X⟧}
    (hf : ∀ i j, i ≤ j → f j - f i ∈ arcIdeal k i) : ∃ x, ∀ i, x - f i ∈ arcIdeal k i :=
  ⟨(.mk fun m ↦ coeff m (f (m + 1)).1, .mk fun m ↦ coeff m (f (m + 1)).2),
    fun i ↦ mem_arcIdeal.2 fun m hm ↦ by
      have h := mem_arcIdeal.1 (hf (m + 1) i hm) m m.lt_succ_self
      constructor
      · refine (map_sub (coeff m) _ _).trans ?_
        rw [coeff_mk, ← neg_sub, neg_eq_zero]
        exact (map_sub (coeff m) _ _).symm.trans h.1
      · refine (map_sub (coeff m) _ _).trans ?_
        rw [coeff_mk, ← neg_sub, neg_eq_zero]
        exact (map_sub (coeff m) _ _).symm.trans h.2⟩

end PowerSeries

end ComplementaryLemmas
