import Canon.Algebra.Lie.Duflo
import Canon.Algebra.Lie.Duflo.Widening.AdjointAction
import Canon.Algebra.Lie.Duflo.Widening.JSeriesLine
import Canon.Lemmas.Lie.EnvelopingInjective
import Canon.Lemmas.Lie.TensorPower
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Tests for the adjoint action on the symmetric and the enveloping algebra, and for the series `j`

The series `j (x) = det (sinh (ad x / 2) / (ad x / 2))` is computed on the two-dimensional
non-abelian Lie algebra, where it is `sinh (a/2) / (a/2)`; it is `1` on an abelian Lie algebra and
has constant term `1`. Along the line through a vector `y` it is the determinant of the series in
the matrix of `ad y`, whatever the basis; on three-space with the cross product, which is
metrized by the dot product, it is `(sin (T / 2) / (T / 2)) ^ 2` along an axis.
-/

namespace LieAlgebra.AdjointActionSanity

open DufloWideningAdjoint LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-! ### The action on the symmetric algebra -/

/-- On `S(g)` the action of `x` restricts on `g` to the adjoint map: `ad_x(y) = [x, y]`. -/
theorem adSymmetricAlgebra_apply_ι (x y : L) :
    adSymmetricAlgebra x (SymmetricAlgebra.ι R L y) = SymmetricAlgebra.ι R L ⁅x, y⁆ :=
  adSymmetricAlgebra_ι x y

/-- On `S(g)` the action of `x` obeys the Leibniz rule. -/
theorem adSymmetricAlgebra_mul (x : L) (a b : SymmetricAlgebra R L) :
    adSymmetricAlgebra x (a * b) = a * adSymmetricAlgebra x b + adSymmetricAlgebra x a * b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]

/-- On `S(g)` the action kills the scalars. -/
theorem adSymmetricAlgebra_algebraMap (x : L) (r : R) :
    adSymmetricAlgebra x (algebraMap R (SymmetricAlgebra R L) r) = 0 :=
  Derivation.map_algebraMap _ r

/-- On `S(g)` the action of `x` is the only linear map that is `[x, ·]` on `g` and obeys the
Leibniz rule. -/
theorem adSymmetricAlgebra_unique (x : L) (D : SymmetricAlgebra R L →ₗ[R] SymmetricAlgebra R L)
    (hι : ∀ y, D (SymmetricAlgebra.ι R L y) = SymmetricAlgebra.ι R L ⁅x, y⁆)
    (hmul : ∀ a b, D (a * b) = a * D b + D a * b) (a : SymmetricAlgebra R L) :
    D a = adSymmetricAlgebra x a := by
  have h1 : D 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, one_mul, mul_one] at h
    exact left_eq_add.mp h
  induction a using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [adSymmetricAlgebra_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  | ι y => rw [hι, adSymmetricAlgebra_ι]
  | mul a b ha hb => rw [hmul, ha, hb, adSymmetricAlgebra_mul]
  | add a b ha hb => rw [map_add, ha, hb, map_add]

/-- The actions on `S(g)` make it a module over the Lie algebra: `ad_[x, y] = [ad_x, ad_y]`. -/
theorem adSymmetricAlgebra_lie (x y : L) (a : SymmetricAlgebra R L) :
    adSymmetricAlgebra ⁅x, y⁆ a =
      adSymmetricAlgebra x (adSymmetricAlgebra y a) -
        adSymmetricAlgebra y (adSymmetricAlgebra x a) := by
  rw [LieHom.map_lie, Derivation.commutator_apply]

/-- On `S(g)` the action of `x` on a product of two elements of `g`. -/
theorem adSymmetricAlgebra_ι_mul_ι (x y z : L) :
    adSymmetricAlgebra x (SymmetricAlgebra.ι R L y * SymmetricAlgebra.ι R L z) =
      SymmetricAlgebra.ι R L y * SymmetricAlgebra.ι R L ⁅x, z⁆ +
        SymmetricAlgebra.ι R L ⁅x, y⁆ * SymmetricAlgebra.ι R L z := by
  rw [adSymmetricAlgebra_mul, adSymmetricAlgebra_ι, adSymmetricAlgebra_ι]

/-- For an abelian Lie algebra the action on `S(g)` is zero. -/
theorem adSymmetricAlgebra_eq_zero_of_isLieAbelian [IsLieAbelian L] (x : L)
    (a : SymmetricAlgebra R L) : adSymmetricAlgebra x a = 0 :=
  (adSymmetricAlgebra_unique x 0 (fun y => by rw [trivial_lie_zero, map_zero, LinearMap.zero_apply])
    (fun a b => by simp only [LinearMap.zero_apply, mul_zero, zero_mul, add_zero]) a).symm

/-- For an `sl₂`-triple `(h, e, f)` the quadratic element `h² + 4ef` of `S(g)` is killed by the
actions of `e`, `f` and `h`. -/
theorem adSymmetricAlgebra_sl2_casimir {h e f : L} (ht : IsSl2Triple h e f) :
    adSymmetricAlgebra e (SymmetricAlgebra.ι R L h ^ 2 +
        4 • (SymmetricAlgebra.ι R L e * SymmetricAlgebra.ι R L f)) = 0 ∧
      adSymmetricAlgebra f (SymmetricAlgebra.ι R L h ^ 2 +
        4 • (SymmetricAlgebra.ι R L e * SymmetricAlgebra.ι R L f)) = 0 ∧
      adSymmetricAlgebra h (SymmetricAlgebra.ι R L h ^ 2 +
        4 • (SymmetricAlgebra.ι R L e * SymmetricAlgebra.ι R L f)) = 0 := by
  have heh : ⁅e, h⁆ = -(2 • e) := by rw [← lie_skew, ht.lie_h_e_nsmul]
  have hfh : ⁅f, h⁆ = 2 • f := by rw [← lie_skew, ht.lie_h_f_nsmul, neg_neg]
  have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew, ht.lie_e_f]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, map_nsmul, pow_two, adSymmetricAlgebra_mul, adSymmetricAlgebra_mul,
      adSymmetricAlgebra_ι, adSymmetricAlgebra_ι, adSymmetricAlgebra_ι, heh, lie_self, ht.lie_e_f,
      map_neg, map_nsmul, map_zero]
    ring
  · rw [map_add, map_nsmul, pow_two, adSymmetricAlgebra_mul, adSymmetricAlgebra_mul,
      adSymmetricAlgebra_ι, adSymmetricAlgebra_ι, adSymmetricAlgebra_ι, hfh, lie_self, hfe,
      map_neg, map_nsmul, map_zero]
    ring
  · rw [map_add, map_nsmul, pow_two, adSymmetricAlgebra_mul, adSymmetricAlgebra_mul,
      adSymmetricAlgebra_ι, adSymmetricAlgebra_ι, adSymmetricAlgebra_ι, lie_self,
      ht.lie_h_e_nsmul, ht.lie_h_f_nsmul, map_neg, map_nsmul, map_nsmul, map_zero]
    ring

/-- In `S(sl₂(ℚ))`, a symmetric algebra over a field, `ad_h(e) = 2e` for `h = E₀₀ - E₁₁` and
`e = E₀₁`, and this is not zero. -/
theorem adSymmetricAlgebra_rat_sl_two :
    adSymmetricAlgebra (singleSubSingle (0 : Fin 2) 1 (1 : ℚ))
        (SymmetricAlgebra.ι ℚ _ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ))) =
      2 • SymmetricAlgebra.ι ℚ _ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ)) ∧
    adSymmetricAlgebra (singleSubSingle (0 : Fin 2) 1 (1 : ℚ))
        (SymmetricAlgebra.ι ℚ _ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ))) ≠ 0 := by
  have ht := isSl2Triple (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have h2 : adSymmetricAlgebra (singleSubSingle (0 : Fin 2) 1 (1 : ℚ))
        (SymmetricAlgebra.ι ℚ _ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ))) =
      2 • SymmetricAlgebra.ι ℚ _ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ)) := by
    rw [adSymmetricAlgebra_ι, ht.lie_h_e_nsmul, map_nsmul]
  refine ⟨h2, fun h0 => ?_⟩
  rw [adSymmetricAlgebra_ι, ← map_zero (SymmetricAlgebra.ι ℚ _)] at h0
  have h3 := SymmetricAlgebra.ι_injective ℚ _ h0
  rw [ht.lie_h_e_nsmul] at h3
  have h4 := congrArg (fun x : sl (Fin 2) ℚ => x.val 0 1) h3
  norm_num at h4

/-- The commutator formula of the enveloping algebra does not describe the action on the symmetric
algebra: in `S(sl₂(ℚ))`, `ad_h(e)` is not `he - eh`, which is zero. -/
theorem adSymmetricAlgebra_ne_commutator :
    adSymmetricAlgebra (singleSubSingle (0 : Fin 2) 1 (1 : ℚ))
        (SymmetricAlgebra.ι ℚ _ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ))) ≠
      SymmetricAlgebra.ι ℚ _ (singleSubSingle (0 : Fin 2) 1 (1 : ℚ)) *
          SymmetricAlgebra.ι ℚ _ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ)) -
        SymmetricAlgebra.ι ℚ _ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ)) *
          SymmetricAlgebra.ι ℚ _ (singleSubSingle (0 : Fin 2) 1 (1 : ℚ)) := by
  rw [mul_comm, sub_self]
  exact adSymmetricAlgebra_rat_sl_two.2

/-! ### The action on the universal enveloping algebra -/

/-- On `U(g)` the action of `x` restricts on `g` to the adjoint map: `ad_x(y) = [x, y]`. -/
theorem adUniversalEnvelopingAlgebra_apply_ι (x y : L) :
    adUniversalEnvelopingAlgebra x (UniversalEnvelopingAlgebra.ι R y) =
      UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ :=
  adUniversalEnvelopingAlgebra_ι x y

/-- On `U(g)` the action of `x` is the commutator with `x`: `ad_x(u) = xu - ux`. -/
theorem adUniversalEnvelopingAlgebra_apply (x : L) (u : UniversalEnvelopingAlgebra R L) :
    adUniversalEnvelopingAlgebra x u =
      UniversalEnvelopingAlgebra.ι R x * u - u * UniversalEnvelopingAlgebra.ι R x :=
  rfl

/-- On `U(g)` the action of `x` obeys the Leibniz rule. -/
theorem adUniversalEnvelopingAlgebra_mul (x : L) (u v : UniversalEnvelopingAlgebra R L) :
    adUniversalEnvelopingAlgebra x (u * v) =
      u * adUniversalEnvelopingAlgebra x v + adUniversalEnvelopingAlgebra x u * v := by
  simp only [adUniversalEnvelopingAlgebra_apply]
  noncomm_ring

/-- On `U(g)` the action kills the scalars. -/
theorem adUniversalEnvelopingAlgebra_algebraMap (x : L) (r : R) :
    adUniversalEnvelopingAlgebra x (algebraMap R (UniversalEnvelopingAlgebra R L) r) = 0 := by
  rw [adUniversalEnvelopingAlgebra_apply, Algebra.commutes, sub_self]

/-- On `U(g)` the action of `x` is the only linear map that is `[x, ·]` on `g` and obeys the
Leibniz rule. -/
theorem adUniversalEnvelopingAlgebra_unique (x : L)
    (D : UniversalEnvelopingAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R L)
    (hι : ∀ y, D (UniversalEnvelopingAlgebra.ι R y) = UniversalEnvelopingAlgebra.ι R ⁅x, y⁆)
    (hmul : ∀ u v, D (u * v) = u * D v + D u * v) :
    D = adUniversalEnvelopingAlgebra x := by
  have h1 : D 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, one_mul, mul_one] at h
    exact left_eq_add.mp h
  let C : Subalgebra R (UniversalEnvelopingAlgebra R L) :=
    { carrier := {u | D u = adUniversalEnvelopingAlgebra x u}
      mul_mem' := fun {u v} (hu : D u = _) (hv : D v = _) => by
        change D (u * v) = _
        rw [hmul, hu, hv, adUniversalEnvelopingAlgebra_mul]
      add_mem' := fun {u v} (hu : D u = _) (hv : D v = _) => by
        change D (u + v) = _
        rw [map_add, hu, hv, map_add]
      algebraMap_mem' := fun r => by
        change D _ = _
        rw [adUniversalEnvelopingAlgebra_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, h1,
          smul_zero] }
  ext u
  exact UniversalEnvelopingAlgebra.algHom_mem_of_forall_ι (AlgHom.id R _) C
    (fun y => by
      change D _ = _
      rw [AlgHom.id_apply, hι, adUniversalEnvelopingAlgebra_ι]) u

/-- The actions on `U(g)` make it a module over the Lie algebra: `ad_[x, y] = [ad_x, ad_y]`. -/
theorem adUniversalEnvelopingAlgebra_lie (x y : L) (u : UniversalEnvelopingAlgebra R L) :
    adUniversalEnvelopingAlgebra ⁅x, y⁆ u =
      adUniversalEnvelopingAlgebra x (adUniversalEnvelopingAlgebra y u) -
        adUniversalEnvelopingAlgebra y (adUniversalEnvelopingAlgebra x u) := by
  rw [LieHom.map_lie]
  rfl

/-- For an abelian Lie algebra the action on `U(g)` is zero. -/
theorem adUniversalEnvelopingAlgebra_eq_zero_of_isLieAbelian [IsLieAbelian L] (x : L) :
    (adUniversalEnvelopingAlgebra x : Module.End R (UniversalEnvelopingAlgebra R L)) = 0 :=
  (adUniversalEnvelopingAlgebra_unique x 0
    (fun y => by rw [trivial_lie_zero, map_zero, LinearMap.zero_apply])
    (fun a b => by simp only [LinearMap.zero_apply, mul_zero, zero_mul, add_zero])).symm

/-- For an `sl₂`-triple `(h, e, f)` the Casimir element `h² + 2(ef + fe)` of `U(g)` is killed by
the actions of `e`, `f` and `h`. -/
theorem adUniversalEnvelopingAlgebra_sl2_casimir {h e f : L} (ht : IsSl2Triple h e f) :
    adUniversalEnvelopingAlgebra e
        (UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R h +
          2 • (UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f +
            UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e)) = 0 ∧
      adUniversalEnvelopingAlgebra f
        (UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R h +
          2 • (UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f +
            UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e)) = 0 ∧
      adUniversalEnvelopingAlgebra h
        (UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R h +
          2 • (UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f +
            UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e)) = 0 := by
  have heh : ⁅e, h⁆ = -(2 • e) := by rw [← lie_skew, ht.lie_h_e_nsmul]
  have hfh : ⁅f, h⁆ = 2 • f := by rw [← lie_skew, ht.lie_h_f_nsmul, neg_neg]
  have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew, ht.lie_e_f]
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add, map_nsmul, adUniversalEnvelopingAlgebra_mul, adUniversalEnvelopingAlgebra_ι,
      heh, lie_self, ht.lie_e_f, map_neg, map_zero]
    noncomm_ring
  · simp only [map_add, map_nsmul, adUniversalEnvelopingAlgebra_mul, adUniversalEnvelopingAlgebra_ι,
      hfh, lie_self, hfe, map_neg, map_zero]
    noncomm_ring
  · simp only [map_add, map_nsmul, adUniversalEnvelopingAlgebra_mul, adUniversalEnvelopingAlgebra_ι,
      lie_self, ht.lie_h_e_nsmul, ht.lie_h_f_nsmul, map_neg, map_zero]
    noncomm_ring

/-- In `U(sl₂(ℚ))`, an enveloping algebra over a field, `ad_h(e) = he - eh = 2e` for
`h = E₀₀ - E₁₁` and `e = E₀₁`, and this is not zero. -/
theorem adUniversalEnvelopingAlgebra_rat_sl_two :
    adUniversalEnvelopingAlgebra (singleSubSingle (0 : Fin 2) 1 (1 : ℚ))
        (UniversalEnvelopingAlgebra.ι ℚ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ))) =
      2 • UniversalEnvelopingAlgebra.ι ℚ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ)) ∧
    adUniversalEnvelopingAlgebra (singleSubSingle (0 : Fin 2) 1 (1 : ℚ))
        (UniversalEnvelopingAlgebra.ι ℚ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ))) ≠ 0 := by
  have ht := isSl2Triple (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have h2 : adUniversalEnvelopingAlgebra (singleSubSingle (0 : Fin 2) 1 (1 : ℚ))
        (UniversalEnvelopingAlgebra.ι ℚ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ))) =
      2 • UniversalEnvelopingAlgebra.ι ℚ (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ)) := by
    rw [adUniversalEnvelopingAlgebra_ι, ht.lie_h_e_nsmul, map_nsmul]
  refine ⟨h2, fun h0 => ?_⟩
  rw [adUniversalEnvelopingAlgebra_ι, ← map_zero (UniversalEnvelopingAlgebra.ι ℚ)] at h0
  have h3 := UniversalEnvelopingAlgebra.ι_injective_of_lieSubalgebra (sl (Fin 2) ℚ) h0
  rw [ht.lie_h_e_nsmul] at h3
  have h4 := congrArg (fun x : sl (Fin 2) ℚ => x.val 0 1) h3
  norm_num at h4

/-- The action of `x` on `U(g)` is not left multiplication by `x`: in `U(sl₂(ℚ))` the action of
`h = E₀₀ - E₁₁` kills `1`, while `h · 1 = h` is not zero. -/
theorem adUniversalEnvelopingAlgebra_ne_mulLeft :
    adUniversalEnvelopingAlgebra (singleSubSingle (0 : Fin 2) 1 (1 : ℚ)) ≠
      LinearMap.mulLeft ℚ (UniversalEnvelopingAlgebra.ι ℚ (singleSubSingle (0 : Fin 2) 1 (1 : ℚ)))
      := fun h => by
  have h0 : adUniversalEnvelopingAlgebra (singleSubSingle (0 : Fin 2) 1 (1 : ℚ))
      (1 : UniversalEnvelopingAlgebra ℚ (sl (Fin 2) ℚ)) = 0 := by
    rw [adUniversalEnvelopingAlgebra_apply, mul_one, one_mul, sub_self]
  have h1 := LinearMap.congr_fun h 1
  rw [h0, LinearMap.mulLeft_apply, mul_one, eq_comm,
    ← map_zero (UniversalEnvelopingAlgebra.ι ℚ)] at h1
  exact (isSl2Triple (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)).h_ne_zero
    (UniversalEnvelopingAlgebra.ι_injective_of_lieSubalgebra (sl (Fin 2) ℚ) h1)

end LieAlgebra.AdjointActionSanity

namespace LieAlgebra.JSeriesSanity

open Module

/-- The two-dimensional non-abelian Lie algebra over `K`: a pair `(a, b)` stands for `a x + b y`,
and `[x, y] = y`. -/
def Aff (K : Type*) : Type _ := K × K

namespace Aff

variable {K : Type*} [Field K]

instance : AddCommGroup (Aff K) := inferInstanceAs (AddCommGroup (K × K))

instance : Module K (Aff K) := inferInstanceAs (Module K (K × K))

instance : LieRing (Aff K) where
  bracket u v := ((0 : K), u.1 * v.2 - u.2 * v.1)
  add_lie u v w := Prod.ext (zero_add 0).symm
    (show (u.1 + v.1) * w.2 - (u.2 + v.2) * w.1 = u.1 * w.2 - u.2 * w.1 + (v.1 * w.2 - v.2 * w.1) by
      ring)
  lie_add u v w := Prod.ext (zero_add 0).symm
    (show u.1 * (v.2 + w.2) - u.2 * (v.1 + w.1) = u.1 * v.2 - u.2 * v.1 + (u.1 * w.2 - u.2 * w.1) by
      ring)
  lie_self u := Prod.ext rfl (show u.1 * u.2 - u.2 * u.1 = 0 by ring)
  leibniz_lie u v w := Prod.ext (zero_add 0).symm
    (show u.1 * (v.1 * w.2 - v.2 * w.1) - u.2 * 0 =
      0 * w.2 - (u.1 * v.2 - u.2 * v.1) * w.1 + (v.1 * (u.1 * w.2 - u.2 * w.1) - v.2 * 0) by ring)

instance : LieAlgebra K (Aff K) where
  lie_smul t u v := Prod.ext (mul_zero t).symm
    (show u.1 * (t * v.2) - u.2 * (t * v.1) = t * (u.1 * v.2 - u.2 * v.1) by ring)

/-- The basis `x = (1, 0)`, `y = (0, 1)`. -/
noncomputable def basis (K : Type*) [Field K] : Basis (Fin 2) K (Aff K) := Basis.finTwoProd K

theorem lie_def (u v : Aff K) : ⁅u, v⁆ = ((0 : K), u.1 * v.2 - u.2 * v.1) := rfl

theorem basis_zero : basis K 0 = ((1 : K), (0 : K)) := Basis.finTwoProd_zero K

theorem basis_one : basis K 1 = ((0 : K), (1 : K)) := Basis.finTwoProd_one K

/-- The structure constants in the basis `x, y`: the `x`-coordinate of a bracket is `0` and the
`y`-coordinate of `[(a, b), (c, d)]` is `a d - b c`. -/
theorem structureConstants_basis (i l k : Fin 2) :
    structureConstants (basis K) i l k =
      ![0, (basis K i).1 * (basis K l).2 - (basis K i).2 * (basis K l).1] k :=
  rfl

/-- The bracket of the basis: `[x, y] = y`. -/
theorem lie_basis : ⁅basis K 0, basis K 1⁆ = basis K 1 := by
  rw [lie_def, basis_zero, basis_one]
  exact Prod.ext rfl (by simp)

end Aff

section Value

variable {K : Type*} [Field K]

/-- The matrix of `ad (a x + b y)` on `Aff K` in the basis `x, y`, with `a`, `b` the coordinate
functions `X 0`, `X 1`. -/
theorem adMatrix_aff :
    (Matrix.of fun k l => ∑ i, MvPolynomial.X i *
        MvPolynomial.C (structureConstants (Aff.basis K) i l k) :
      Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) =
      !![0, 0; -MvPolynomial.X 1, MvPolynomial.X 0] := by
  refine Matrix.ext fun k l => ?_
  fin_cases k <;> fin_cases l <;>
    simp [Aff.structureConstants_basis, Aff.basis_zero, Aff.basis_one, Fin.sum_univ_two]

/-- For the matrix `A` with rows `(0, 0)`, `(-b, a)` and any scalars `c n` with `c 0 = 1`, the
determinant of `∑ c n A ^ n` has the coefficient `c n` at `aⁿ`: it is `∑ c n aⁿ`. -/
theorem coeff_det_of_adMatrix (c : ℕ → K) (hc : c 0 = 1)
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K))
    (hA : A = !![0, 0; -MvPolynomial.X 1, MvPolynomial.X 0]) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n)
      (Matrix.det (Matrix.of fun k l α => c α.degree * MvPolynomial.coeff α ((A ^ α.degree) k l) :
        Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 2) K))) = c n := by
  set E : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 2) K) :=
    Matrix.of fun k l α => c α.degree * MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
  have hE : ∀ k l α, MvPowerSeries.coeff α (E k l) =
      c α.degree * MvPolynomial.coeff α ((A ^ α.degree) k l) := fun _ _ _ => rfl
  have hrow : ∀ m, m ≠ 0 → ∀ l, (A ^ m) 0 l = 0 := by
    intro m hm l
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, hA]
    simp
  have h00 : E 0 0 = 1 := by
    ext α
    rw [hE]
    by_cases hα : α = 0
    · subst hα
      simp [hc]
    · have hd : α.degree ≠ 0 := fun h => hα ((Finsupp.degree_eq_zero_iff α).1 h)
      rw [hrow _ hd]
      simp [MvPowerSeries.coeff_one, hα]
  have h01 : E 0 1 = 0 := by
    ext α
    rw [hE]
    by_cases hd : α.degree = 0
    · rw [hd, pow_zero]
      simp
    · rw [hrow _ hd]
      simp
  have hpow : ∀ m, (A ^ m) 1 1 = MvPolynomial.X 0 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, hA]
      simp [pow_succ]
  rw [Matrix.det_fin_two, h00, h01, one_mul, zero_mul, sub_zero, hE, Finsupp.degree_single, hpow,
    MvPolynomial.coeff_X_pow, if_pos rfl, mul_one]

end Value

section Tests

variable {K L ι : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Fintype ι]
  [DecidableEq ι]

/-- `j` begins with `1`: its constant term is `1`. -/
theorem jSeries_constantCoeff (b : Basis ι K L) :
    MvPowerSeries.constantCoeff (jSeries b) = 1 := by
  dsimp only [jSeries]
  set A : Matrix ι ι (MvPolynomial ι K) := Matrix.of fun k l =>
    ∑ i, MvPolynomial.X i * MvPolynomial.C (structureConstants b i l k) with hAdef
  set E : Matrix ι ι (MvPowerSeries ι K) := Matrix.of fun k l α =>
    (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
      MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
  have hE : ∀ k l α, MvPowerSeries.coeff α (E k l) =
      (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
        MvPolynomial.coeff α ((A ^ α.degree) k l) := fun _ _ _ => rfl
  rw [RingHom.map_det, show MvPowerSeries.constantCoeff.mapMatrix E = 1 from ?_, Matrix.det_one]
  ext k l
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    hE]
  by_cases hkl : k = l <;> simp [Matrix.one_apply, hkl]

/-- For an abelian Lie algebra `ad x = 0`, and `j = 1`. -/
theorem jSeries_of_isLieAbelian [IsLieAbelian L] (b : Basis ι K L) : jSeries b = 1 := by
  dsimp only [jSeries]
  set A : Matrix ι ι (MvPolynomial ι K) := Matrix.of fun k l =>
    ∑ i, MvPolynomial.X i * MvPolynomial.C (structureConstants b i l k) with hAdef
  set E : Matrix ι ι (MvPowerSeries ι K) := Matrix.of fun k l α =>
    (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
      MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
  have hE : ∀ k l α, MvPowerSeries.coeff α (E k l) =
      (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
        MvPolynomial.coeff α ((A ^ α.degree) k l) := fun _ _ _ => rfl
  have hA0 : A = 0 := by
    ext k l
    simp [hAdef, structureConstants, trivial_lie_zero]
  rw [show E = 1 from ?_, Matrix.det_one]
  ext k l α
  rw [hE, hA0]
  by_cases hα : α = 0
  · subst hα
    by_cases hkl : k = l <;> simp [Matrix.one_apply, hkl]
  · have hd : α.degree ≠ 0 := fun h => hα ((Finsupp.degree_eq_zero_iff α).1 h)
    by_cases hkl : k = l <;> simp [Matrix.one_apply, hkl, zero_pow hd, MvPowerSeries.coeff_one, hα]

/-- On the two-dimensional non-abelian Lie algebra, where `ad (a x + b y)` has the eigenvalues `0`
and `a`, the series is `j (a x + b y) = sinh (a/2) / (a/2) = 1 + a²/24 + a⁴/1920 + ⋯`: the
coefficients of `a`, `a²` and `a⁴`. -/
theorem jSeries_aff_coeff :
    MvPowerSeries.coeff (Finsupp.single 0 1) (jSeries (Aff.basis ℚ)) = 0 ∧
      MvPowerSeries.coeff (Finsupp.single 0 2) (jSeries (Aff.basis ℚ)) = 1 / 24 ∧
      MvPowerSeries.coeff (Finsupp.single 0 4) (jSeries (Aff.basis ℚ)) = 1 / 1920 := by
  have h := coeff_det_of_adMatrix
    (fun n : ℕ => if Even n then ((2 : ℚ) ^ n * (n + 1).factorial)⁻¹ else 0) (by simp) _
    (adMatrix_aff (K := ℚ))
  refine ⟨(h 1).trans ?_, (h 2).trans ?_, (h 4).trans ?_⟩
  · simp
  · norm_num [Nat.factorial]
  · rw [if_pos (by decide)]
    norm_num [Nat.factorial]

/-- Along the line through a vector `y` the series is
`j (T y) = det (sinh (T ad y / 2) / (T ad y / 2))`: putting `x i * T` for the `i`-th coordinate,
with `x` the coordinates of `y`, gives the determinant of the matrix of power series
`∑ (ad y) ^ (2 n) T ^ (2 n) / (2 ^ (2 n) (2 n + 1)!)`, written in the matrix of `ad y`. -/
theorem jSeries_subst_line (b : Basis ι K L) (y : L) :
    MvPowerSeries.subst
        (fun i => (PowerSeries.C (b.repr y i) * PowerSeries.X : PowerSeries K)) (jSeries b) =
      Matrix.det (Matrix.of fun k l => PowerSeries.mk fun n =>
        (if Even n then ((2 : K) ^ n * (n + 1).factorial)⁻¹ else 0) *
          ((LinearMap.toMatrix b b (ad K L y : Module.End K L)) ^ n) k l) :=
  JSeriesLine.subst_line_jSeries b y

/-- The choice of the basis does no harm. The series of a second basis `b'` is the only power
series that, along the line through each vector `y` and read in the coordinates of `y` for `b'`,
agrees with the series of `b` read in the coordinates of `y` for `b`: the two series are one
function on the Lie algebra, written in two systems of coordinates. -/
theorem jSeries_basis_change (b b' : Basis ι K L) (G : MvPowerSeries ι K) :
    (∀ y : L,
        MvPowerSeries.subst
            (fun i => (PowerSeries.C (b'.repr y i) * PowerSeries.X : PowerSeries K)) G =
          MvPowerSeries.subst
            (fun i => (PowerSeries.C (b.repr y i) * PowerSeries.X : PowerSeries K)) (jSeries b)) ↔
      G = jSeries b' := by
  constructor
  · intro h
    refine JSeriesLine.eq_of_subst_line_eq G (jSeries b') fun x => ?_
    have hx : ⇑(b'.repr (b'.equivFun.symm x)) = x := by
      rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    have h1 : MvPowerSeries.subst (JSeriesLine.line ⇑(b'.repr (b'.equivFun.symm x))) G =
        MvPowerSeries.subst (JSeriesLine.line ⇑(b'.repr (b'.equivFun.symm x))) (jSeries b') :=
      (h (b'.equivFun.symm x)).trans
        (JSeriesLine.subst_line_jSeries_eq b b' (b'.equivFun.symm x))
    rwa [hx] at h1
  · rintro rfl y
    exact JSeriesLine.subst_line_jSeries_eq b' b y

/-- Three-space with the cross product as bracket, the Lie algebra of the rotations, is
metrized: the dot product is a non-degenerate invariant symmetric form on it. There `ad e₃`
generates the rotations about the third axis, with the eigenvalues `0`, `i` and `-i`, and along
that axis `j (T e₃) = (sin (T / 2) / (T / 2)) ^ 2`. -/
theorem jSeries_crossAlgebra_line :
    (∃ B : LinearMap.BilinForm K (JSeriesLine.CrossAlgebra K),
        B.Nondegenerate ∧ B.IsSymm ∧ B.lieInvariant (JSeriesLine.CrossAlgebra K)) ∧
      MvPowerSeries.subst
          (fun i => (PowerSeries.C ((Pi.single 2 1 : Fin 3 → K) i) * PowerSeries.X : PowerSeries K))
          (jSeries (JSeriesLine.CrossAlgebra.basis K)) =
        (PowerSeries.mk fun n =>
          if Even n then (-1 : K) ^ (n / 2) * ((2 : K) ^ n * (n + 1).factorial)⁻¹ else 0) ^ 2 :=
  ⟨JSeriesLine.CrossAlgebra.exists_metric, JSeriesLine.CrossAlgebra.subst_line_jSeries_basis⟩

/-- On the same metrized Lie algebra `j (x) = 1 - |x|² / 12 + |x|⁴ / 360 - ⋯`: the coefficients
of the square and of the fourth power of the third coordinate. -/
theorem jSeries_crossAlgebra_coeff :
    MvPowerSeries.coeff (Finsupp.single 2 2) (jSeries (JSeriesLine.CrossAlgebra.basis K)) =
        -1 / 12 ∧
      MvPowerSeries.coeff (Finsupp.single 2 4) (jSeries (JSeriesLine.CrossAlgebra.basis K)) =
        1 / 360 :=
  JSeriesLine.CrossAlgebra.coeff_jSeries_basis

end Tests

end LieAlgebra.JSeriesSanity
