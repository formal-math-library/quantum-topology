import Canon.AlgebraicTopology.KTheory.Equivariant.Pin2
import Canon.AlgebraicTopology.KTheory.Equivariant.Pin2Sphere.Sanity
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Module.PUnit

namespace Quaternion

open ComplementaryLemmas DirectSum OnePoint

namespace Pin2KOTheory

/-- `1 · x = x` in a `ℤ × ℤ`-graded ring, as a heterogeneous equation. -/
theorem gOne_mul_heq {A : ℤ × ℤ → Type*} [∀ i, AddCommGroup (A i)] [GCommRing A] {i : ℤ × ℤ}
    (x : A i) : HEq (GradedMonoid.GMul.mul (GradedMonoid.GOne.one : A 0) x) x :=
  (Sigma.mk.inj_iff.1 (GradedMonoid.GMonoid.one_mul (⟨i, x⟩ : GradedMonoid A))).2

/-- γ(D) characterisation, `d - c = 1`, `b = a`: `γ(D) · x = i^*(x)` for `x ∈ KO^0(S^{R̃})`,
`i : S^0 ⊆ S^{R̃}`.
Catalogue: ht-def-equivariant-euler-class-2. -/
theorem eulerD_mul_eq_res (E : Pin2KOTheory) (x : E.group (0, 1)) :
    (GradedMonoid.GMul.mul E.eulerD x : E.group (0, 0)) =
      E.res (i := (0, 0)) (j := (0, 1)) (by norm_num) x := by
  have h1 : (GradedMonoid.GMul.mul (GradedMonoid.GOne.one : E.group (0, 0)) x :
      E.group (0, 1)) = x := eq_of_heq (gOne_mul_heq x)
  have h2 := E.res_mul (i := (0, -1)) (j := (0, 0)) (0, 1) (by norm_num) (by norm_num)
    GradedMonoid.GOne.one x
  rw [h1] at h2
  exact h2.symm

/-- γ(H) characterisation, `b - a = 1`, `d = c`: `γ(H) · x = i^*(x)` for `x ∈ KO^0(S^{H})`,
`i : S^0 ⊆ S^{H}`.
Catalogue: ht-def-equivariant-euler-class-2. -/
theorem eulerH_mul_eq_res (E : Pin2KOTheory) (x : E.group (1, 0)) :
    (GradedMonoid.GMul.mul E.eulerH x : E.group (0, 0)) =
      E.res (i := (0, 0)) (j := (1, 0)) (by norm_num) x := by
  have h1 : (GradedMonoid.GMul.mul (GradedMonoid.GOne.one : E.group (0, 0)) x :
      E.group (1, 0)) = x := eq_of_heq (gOne_mul_heq x)
  have h2 := E.res_mul (i := (-1, 0)) (j := (0, 0)) (1, 0) (by norm_num) (by norm_num)
    GradedMonoid.GOne.one x
  rw [h1] at h2
  exact h2.symm

/-- The source's characterisation at `a = c = -1`, `b = d = 0`: `γ(D) · γ(H)` is the restriction
of `1` along `S^{-H-R̃} ⊆ S^0`.
Catalogue: ht-def-equivariant-euler-class-2. -/
theorem eulerD_mul_eulerH (E : Pin2KOTheory) :
    (GradedMonoid.GMul.mul E.eulerD E.eulerH : E.group (-1, -1)) =
      E.res (i := (-1, -1)) (j := (0, 0)) (by norm_num) GradedMonoid.GOne.one := by
  have h1 : (GradedMonoid.GMul.mul (GradedMonoid.GOne.one : E.group (0, 0)) E.eulerH :
      E.group (-1, 0)) = E.eulerH := eq_of_heq (gOne_mul_heq _)
  have h2 := E.res_mul (i := (0, -1)) (j := (0, 0)) (-1, 0) (by norm_num) (by norm_num)
    GradedMonoid.GOne.one E.eulerH
  rw [h1] at h2
  have h3 : E.res (i := (-1, -1)) (j := (-1, 0)) (by norm_num) E.eulerH =
      E.res (i := (-1, -1)) (j := (0, 0)) (by norm_num) GradedMonoid.GOne.one :=
    E.res_res _ _ _
  exact h2.symm.trans h3

/-- The restriction from the circle `S^{R̃}` to `S^0` is not zero: the fibre of the Möbius bundle
over the origin is `R̃`, and that at infinity is the trivial representation. -/
theorem exists_res_ne_zero (E : Pin2KOTheory) :
    ∃ x : E.group (0, 1), E.res (i := (0, 0)) (j := (0, 1)) (by norm_num) x ≠ 0 := by
  refine ⟨(E.bundles 0 1).symm moebiusClass, fun h => ?_⟩
  have h1 := E.bundles_res (le_refl 0) zero_le_one ((E.bundles 0 1).symm moebiusClass)
  rw [AddEquiv.apply_symm_apply] at h1
  have h2 : (E.bundles 0 0 (0 : E.group (0, 0))).1 = EquivariantKO.pullback _
      (Pin2Sum.continuous_inclusion (le_refl 0) zero_le_one) moebiusClass.1 := h ▸ h1
  have h3 := congrArg (EquivariantKO.character pin2J _ ((Pin2Sum.origin 0 0).2 pin2J)) h2
  rw [map_zero, EquivariantKO.character_pullback] at h3
  have h4 : ∀ (s : RepresentationSphere (Pin2Sum 0 1)) (hs : pin2J • s = s),
      s = (Pin2Sum.origin 0 1).1 → EquivariantKO.character pin2J s hs moebiusClass.1 = -2 := by
    rintro _ _ rfl
    exact character_moebiusClass
  have h5 (m : Fin 1) : (if h : m.1 < 0 then (0 : Fin 0 → ℝ) ⟨m, h⟩ else 0) = 0 :=
    dif_neg (Nat.not_lt_zero _)
  have h6 := h3.trans (h4 _ _ (congrArg OnePoint.some (Prod.ext (funext fun m => m.elim0)
    (funext h5))))
  exact absurd ((map_zero _).symm.trans h6) (by norm_num)

/-- The Euler class `γ(D)` is not zero. -/
theorem eulerD_ne_zero (E : Pin2KOTheory) : E.eulerD ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := E.exists_res_ne_zero
  exact hx ((E.eulerD_mul_eq_res x).symm.trans (by
    rw [h]
    exact GNonUnitalNonAssocSemiring.zero_mul x))

/-- The Euler class `γ(H)` is not zero: the character of `γ(H)² b_{2H} = A - 2B - 2D + 2` at `i`
is not zero. -/
theorem eulerH_ne_zero (E : Pin2KOTheory) : E.eulerH ≠ 0 := fun h => by
  have h1 (x : E.group (1, 0)) : E.res (i := (0, 0)) (j := (1, 0)) (by norm_num) x = 0 :=
    (E.eulerH_mul_eq_res x).symm.trans (by
      rw [h]
      exact GNonUnitalNonAssocSemiring.zero_mul x)
  have h2 := E.res_res (i := (0, 0)) (j := (1, 0)) (k := (2, 0)) (by norm_num) (by norm_num)
    E.bott2H
  have h3 : pin2GenA - 2 * pin2GenB - 2 * pin2GenD + 2 = 0 :=
    E.res_bott2H.symm.trans ((congrArg E.zeroEquiv (h2.symm.trans (h1 _))).trans (map_zero _))
  let χ : FDRep.realRepresentationRing pin2 →+* ℝ := (FDRep.charHom pin2I).comp (Subring.subtype _)
  have hA : χ pin2GenA = -4 := charHom_pin2GenA.2
  have hB : χ pin2GenB ^ 2 = 16 := (map_pow χ pin2GenB 2).symm.trans charHom_pin2GenB_sq_i
  have hD : χ pin2GenD = 1 := by
    refine (FDRep.charHom_of pin2I (FDRep.of pin2Sign)).trans ?_
    change LinearMap.trace ℝ ℝ (pin2Sign pin2I) = 1
    rw [pin2Sign_of_circle pin2I rfl rfl, LinearMap.trace_one, Module.finrank_self, Nat.cast_one]
  have h4 := congrArg χ h3
  simp only [map_add, map_sub, map_mul, map_ofNat, map_zero, hD, hA] at h4
  nlinarith

/-- The pairing is commutative: `x · γ(D) = i^*(x)` too, for `x ∈ KO^0(S^{R̃})`.
Catalogue: ht-con-multiplicative-pairing-on-pin-2-equivariant-ko-theory-of-rep. -/
theorem mul_eulerD_eq_res (E : Pin2KOTheory) (x : E.group (0, 1)) :
    (GradedMonoid.GMul.mul x E.eulerD : E.group (0, 0)) =
      E.res (i := (0, 0)) (j := (0, 1)) (by norm_num) x :=
  eq_of_heq ((Sigma.mk.inj_iff.1 (GradedMonoid.GCommMonoid.mul_comm
    (⟨_, x⟩ : GradedMonoid E.group) ⟨_, E.eulerD⟩)).2.trans (heq_of_eq (eulerD_mul_eq_res E x)))

/-- `b_{2H}` is periodic: every class on `S^{2H}` is `b_{2H} · x` for some `x ∈ KO^0(S^0)`.
Catalogue: ht-def-bott-periodicity-class. -/
theorem exists_bott2H_mul (E : Pin2KOTheory) (y : E.group (2, 0)) :
    ∃ x : E.group (0, 0), (GradedMonoid.GMul.mul E.bott2H x : E.group (2, 0)) = y :=
  (E.bijective_bott2H (0, 0)).2 y

/-- `b_{2H} · x = 0` only for `x = 0`, on `KO^0(S^0)`.
Catalogue: ht-def-bott-periodicity-class. -/
theorem bott2H_mul_eq_zero_iff (E : Pin2KOTheory) (x : E.group (0, 0)) :
    (GradedMonoid.GMul.mul E.bott2H x : E.group (2, 0)) = 0 ↔ x = 0 :=
  ⟨fun h => (E.bijective_bott2H (0, 0)).1
    (h.trans (GNonUnitalNonAssocSemiring.mul_zero E.bott2H).symm),
   fun h => by subst h; exact GNonUnitalNonAssocSemiring.mul_zero _⟩

/-- `b_{8D}` is a unit: some `x ∈ KO^0(S^{-8R̃})` has `b_{8D} · x = 1` (in the graded monoid).
Catalogue: ht-def-bott-periodicity-class. -/
theorem exists_bott8D_mul_eq_one (E : Pin2KOTheory) :
    ∃ x : E.group (0, -8),
      (⟨_, GradedMonoid.GMul.mul E.bott8D x⟩ : GradedMonoid E.group) =
        ⟨0, GradedMonoid.GOne.one⟩ := by
  have h : (0 : ℤ × ℤ) = (0, 8) + (0, -8) := Prod.ext (by norm_num) (by norm_num)
  obtain ⟨x, hx⟩ := (E.bijective_bott8D (0, -8)).2
    (cast (congrArg E.group h) GradedMonoid.GOne.one)
  exact ⟨x, Sigma.ext h.symm ((heq_of_eq hx).trans (cast_heq _ _))⟩

end Pin2KOTheory

/-- The last basis vector `e_{4k-1}` of `ℍ^{4k}`, a point of `S(4kH)` for `k ≥ 1`. -/
noncomputable def spherePoint (k : ℕ) (hk : 1 ≤ k) : pin2UnitSphere k :=
  ⟨PiLp.single 2 (β := fun _ : Fin (4 * k) => ℍ[ℝ]) ⟨4 * k - 1, by omega⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

/-- `-1 ∈ Pin(2)`. -/
noncomputable def pin2NegOne : pin2 :=
  ⟨-1, mem_pin2.2 (Or.inl ⟨by simp [Unitary.coe_neg], by simp [Unitary.coe_neg]⟩)⟩

/-- `S(4kH)` is a Pin(2)-space by left multiplication: `-1` acts as the antipodal map.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem pin2NegOne_smul (k : ℕ) (x : pin2UnitSphere k) :
    ((pin2NegOne • x : pin2UnitSphere k) : PiLp 2 fun _ : Fin (4 * k) => ℍ[ℝ]) = -x.1 := by
  refine PiLp.ext fun m => ?_
  change ((pin2NegOne : unitary ℍ[ℝ]) : ℍ[ℝ]) * x.1 m = _
  simp [pin2NegOne, Unitary.coe_neg]

/-- Degenerate case `k = 0`: `S(0)` is empty, so `c^{Pin(2)}_0` is the base point of `S^0`.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem isEmpty_pin2UnitSphere_zero : IsEmpty (pin2UnitSphere 0) :=
  ⟨fun x => by
    have h := mem_sphere_zero_iff_norm.1 x.2
    have h0 : x.1 = 0 := PiLp.ext fun m => m.elim0
    rw [h0, norm_zero] at h
    exact zero_ne_one h⟩

/-- `c^{Pin(2)}_k` is based: the added point goes to the base point `false` of `S^0`.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem pin2Collapse_basepoint (k : ℕ) : pin2Collapse k (Sum.inr ()) = false := by
  rfl

/-- For `k ≥ 1`, `c^{Pin(2)}_k` is onto `S^0`, so it is not the null map.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem pin2Collapse_surjective (k : ℕ) (hk : 1 ≤ k) : Function.Surjective (pin2Collapse k) := by
  intro b
  cases b
  · exact ⟨Sum.inr (), rfl⟩
  · exact ⟨Sum.inl (spherePoint k hk), rfl⟩

/-- The suspended composite `i ∘ c^{Pin(2)}_k` is based at `∞ ∈ S^{(8k+2)R̃}`.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem pin2CollapseShifted_basepoint (k : ℕ) : pin2CollapseShifted k (Sum.inr ()) = ∞ := by
  rfl

/-- The suspended composite sends `S(4kH)` to the point `0 ≠ ∞` of `S^{(8k+2)R̃}`.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem pin2CollapseShifted_sphere (k : ℕ) (hk : 1 ≤ k) :
    pin2CollapseShifted k (Sum.inl (spherePoint k hk)) ≠ ∞ :=
  OnePoint.coe_ne_infty _

/-- `j ∈ Pin(2)`, an element of the coset `jS¹`. -/
noncomputable def pin2KOJ : pin2 :=
  ⟨⟨show ℍ[ℝ] from ⟨0, 0, 1, 0⟩, by
    have h : normSq (show ℍ[ℝ] from ⟨0, 0, 1, 0⟩) = 1 := by rw [normSq_def']; norm_num
    exact Unitary.mem_iff.2
      ⟨by rw [star_mul_self, h, coe_one], by rw [self_mul_star, h, coe_one]⟩⟩,
    mem_pin2.2 (Or.inr ⟨rfl, rfl⟩)⟩

/-- `c^{Pin(2)}_k` is Pin(2)-equivariant, for the action on `S(4kH)_+ = S(4kH) ⊕ Unit` through
`S(4kH)` (trivial on the added point) and the trivial action on `S^0 = Bool`.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem pin2Collapse_smul (k : ℕ) (g : pin2) (y : pin2UnitSphere k ⊕ Unit) :
    pin2Collapse k (g • y) = pin2Collapse k y := by
  cases y <;> rfl

/-- `i : S^0 → S^{nR̃}` is Pin(2)-equivariant for the trivial action on `S^0`: its image `{∞, 0}`
is fixed by Pin(2).
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem pin2SphereInclusion_smul (n : ℕ) (g : pin2) (b : Bool) :
    g • pin2SphereInclusion n b = pin2SphereInclusion n b := by
  cases b
  · rfl
  · show OnePoint.some (fun m => pin2Sign g ((0 : Fin n → ℝ) m)) = OnePoint.some 0
    exact congrArg OnePoint.some (funext fun m => map_zero (pin2Sign g))

/-- The suspended composite `i ∘ c^{Pin(2)}_k : S(4kH)_+ → S^{(8k+2)R̃}` is Pin(2)-equivariant.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem pin2CollapseShifted_smul (k : ℕ) (g : pin2) (y : pin2UnitSphere k ⊕ Unit) :
    pin2CollapseShifted k (g • y) = g • pin2CollapseShifted k y := by
  change pin2SphereInclusion _ (pin2Collapse k (g • y)) =
    g • pin2SphereInclusion _ (pin2Collapse k y)
  rw [pin2Collapse_smul, pin2SphereInclusion_smul]

/-- `j ∈ Pin(2) \ S¹` acts on `S^{R̃}` by `x ↦ -x`, so `R̃` is not the trivial representation.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem pin2J_smul (x : Fin 1 → ℝ) :
    pin2KOJ • (x : pin2SignSphere 1) = ((-x : Fin 1 → ℝ) : pin2SignSphere 1) := by
  show OnePoint.some (fun m => pin2Sign pin2KOJ (x m)) = OnePoint.some (-x)
  refine congrArg OnePoint.some (funext fun m => ?_)
  simp only [pin2Sign, pin2KOJ, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
    Module.End.one_apply, smul_eq_mul, Pi.neg_apply]
  norm_num

/-- The circle `S¹ ⊆ Pin(2)` (the elements in `ℝ + ℝi`) acts trivially on `S^{nR̃}`.
Catalogue: ht-con-collapse-map-c-pin-2-k-and-its-composite-c-pin-2-8k-2-8k-4. -/
theorem pin2Circle_smul (n : ℕ) (g : pin2) (hJ : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 0)
    (hK : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0) (y : pin2SignSphere n) : g • y = y := by
  have h1 : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 + ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imI ^ 2 = 1 := by
    have h := normSq_eq_norm_mul_self ((g : unitary ℍ[ℝ]) : ℍ[ℝ])
    rw [CStarRing.norm_coe_unitary, mul_one, normSq_def'] at h
    simpa only [hJ, hK, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] using h
  induction y using OnePoint.rec with
  | infty => rfl
  | coe x =>
    show OnePoint.some (fun m => pin2Sign g (x m)) = OnePoint.some x
    refine congrArg OnePoint.some (funext fun m => ?_)
    simp only [pin2Sign, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
      Module.End.one_apply, smul_eq_mul, hJ, hK, h1]
    norm_num

end Quaternion

namespace LinearMap.BilinForm

/-- `(-1)E8 = -E8`: the first basis vector has square `-2`.
Catalogue: ht-not-notation-ke8-for-negative-k. -/
theorem multipleE8_neg_one :
    multipleE8 (-1) (Pi.single (0, ⟨0, by decide⟩) 1) (Pi.single (0, ⟨0, by decide⟩) 1) = -2 := by
  norm_num [multipleE8, Matrix.toBilin'_single, Matrix.blockDiagonal_apply, CartanMatrix.E₈]

/-- `2E8 = E8 ⊕ E8`: the first basis vector of the second copy has square `2`, and it is
orthogonal to the first copy.
Catalogue: ht-not-notation-ke8-for-negative-k. -/
theorem multipleE8_two :
    multipleE8 2 (Pi.single (0, ⟨1, by decide⟩) 1) (Pi.single (0, ⟨1, by decide⟩) 1) = 2 ∧
      multipleE8 2 (Pi.single (0, ⟨0, by decide⟩) 1) (Pi.single (0, ⟨1, by decide⟩) 1) = 0 := by
  have hs : Int.sign 2 = 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [multipleE8, Matrix.toBilin'_single, Matrix.smul_apply, Matrix.blockDiagonal_apply_eq, hs,
      one_smul]
    rfl
  · rw [multipleE8, Matrix.toBilin'_single, Matrix.smul_apply,
      Matrix.blockDiagonal_apply_ne _ _ _ (by decide), smul_zero]

/-- Degenerate case `k = 0`: `0E8` is the zero form on the zero lattice.
Catalogue: ht-not-notation-ke8-for-negative-k. -/
theorem multipleE8_zero (x y : Fin 8 × Fin (Int.natAbs 0) → ℤ) : multipleE8 0 x y = 0 := by
  have h : x = 0 := funext fun p => p.2.elim0
  rw [h, map_zero, LinearMap.zero_apply]

end LinearMap.BilinForm

