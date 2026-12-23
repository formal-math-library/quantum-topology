/-
The filtration of the Lie algebra that a cocharacter defines, and its parabolic.
-/
import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell

/-!
# The filtration of the Lie algebra by a cocharacter

For a cocharacter `n` of the torus, the points `g` for which `λ g λ⁻¹` has a limit `g₀` at zero
preserve the filtration of the tangent space by the weights `⟨α, n⟩`, and act on the associated
graded space as `g₀`. With `n = 2ρ̌` this is the Borel subgroup and its filtration of `Lie G`,
whose graded pieces are representations of the torus.

## Main results

* `HopfAlgebra.coord_tangentAdjoint_of_limit`: coordinates of lower weight vanish, and those of
  equal weight are those of the limit.
-/

noncomputable section

open WithConv LaurentPolynomial

universe u

namespace HopfAlgebra

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type*} [AddCommGroup X] {R : Type*} [CommRing R] [Algebra k R]
  {S : Type*} [CommRing S] [Algebra k S]
  {ι : Type*} [Fintype ι] {torus : H →ₐc[k] AddMonoidAlgebra k X}
  {root : ι → X} {u : ι → (H →ₐ[k] Polynomial k)}
  (hu : ∀ i, IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) (root i) (u i))

variable (k R) in
/-- The map `R[z] → R[z, z⁻¹]` over `k`. -/
def toLaurentHom : Polynomial R →ₐ[k] R[T;T⁻¹] :=
  (Polynomial.toLaurentAlg (R := R)).restrictScalars k

/-- The point of the torus over `R[z, z⁻¹]` of a cocharacter. -/
def laurentCharacter (n : X →+ ℤ) : Multiplicative X →* R[T;T⁻¹] where
  toFun x := T (n x.toAdd)
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, map_add, T_add]

/-- A Laurent monomial that is a polynomial has a coefficient zero or an exponent at least zero,
and its value at zero is the coefficient when the exponent is zero. -/
theorem eq_zero_and_eval_zero_of_toLaurent_eq {p : Polynomial R} {n : ℤ} {r : R}
    (h : Polynomial.toLaurent p = T n * C r) :
    (n < 0 → r = 0) ∧ (n = 0 → Polynomial.eval 0 p = r) := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn.le)
    have h' : Polynomial.toLaurent (Polynomial.X ^ m * p) =
        Polynomial.toLaurent (Polynomial.C r) := by
      rw [map_mul, Polynomial.toLaurent_X_pow, h, ← mul_assoc, ← T_add,
        show (m : ℤ) + n = 0 by omega, T_zero, one_mul, Polynomial.toLaurent_C]
    have := congrArg (Polynomial.eval 0) (Polynomial.toLaurent_injective h')
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega),
      zero_mul, Polynomial.eval_C] at this
    exact this.symm
  · subst hn
    rw [T_zero, one_mul, ← Polynomial.toLaurent_C] at h
    rw [Polynomial.toLaurent_injective h, Polynomial.eval_C]

/-- Tangent maps compose. -/
theorem tangentMap_tangentMap {S' : Type*} [CommRing S'] [Algebra k S'] (φ : R →ₐ[k] S)
    (ψ : S →ₐ[k] S') (D : tangentSpace k H R) :
    tangentBaseChange ψ (tangentBaseChange φ D) = tangentBaseChange (ψ.comp φ) D := rfl

/-- The point of the image of a tangent vector. -/
theorem exists_tangentPoint_tangentMap (φ : R →ₐ[k] S) :
    ∃ ψ : DualNumber R →ₐ[k] DualNumber S, (∀ x, (ψ x).fst = φ x.fst ∧ (ψ x).snd = φ x.snd) ∧
      ∀ D : tangentSpace k H R,
        tangentPoint (tangentBaseChange φ D) = pointsMap k H ψ (tangentPoint D) := by
  let ψ : DualNumber R →ₐ[k] DualNumber S := DualNumber.lift
    ⟨((inlAlgHom k S).comp φ, DualNumber.eps), DualNumber.eps_mul_eps, fun _ ↦ Commute.all _ _⟩
  have hψ (x : DualNumber R) : (ψ x).fst = φ x.fst ∧ (ψ x).snd = φ x.snd := by
    constructor <;> simp [ψ, DualNumber.lift_apply_apply]
  refine ⟨ψ, hψ, fun D ↦ Points.toAlgHom_injective (AlgHom.ext fun x ↦ ?_)⟩
  refine TrivSqZeroExt.ext ?_ ?_ <;>
    simp [Points.toAlgHom_pointsMap, toAlgHom_tangentPoint, hψ, tangentBaseChange]

/-- The tangent vector of a root homomorphism is natural in the algebra. -/
theorem IsRootHom.tangentMap_smul_rootTangent {α : X} {v : H →ₐ[k] Polynomial k}
    (hv : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) α v) (φ : R →ₐ[k] S) (r : R) :
    tangentBaseChange φ (r • hv.rootTangent R) = φ r • hv.rootTangent S := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_tangentPoint_tangentMap (H := H) φ
  refine tangentPoint_injective ?_
  rw [hψ', hv.tangentPoint_smul_rootTangent, hv.tangentPoint_smul_rootTangent, pointsMap_rootPoint]
  congr 1
  exact TrivSqZeroExt.ext (by simp [hψ]) (by simp [hψ])

/-- The tangent vectors of the torus are natural in the algebra. -/
theorem tangentMap_torusTangent (φ : R →ₐ[k] S) (c : X →+ R) :
    tangentBaseChange φ (torusTangent torus c) = torusTangent torus ((φ : R →+ S).comp c) := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_tangentPoint_tangentMap (H := H) φ
  refine tangentPoint_injective ?_
  rw [hψ', tangentPoint_torusTangent, tangentPoint_torusTangent, pointsMap_torusPoint]
  congr 1
  ext x <;> simp [hψ]

/-- The decomposition of the tangent space is natural in the algebra. -/
theorem tangentMap_bigCellTangent (φ : R →ₐ[k] S) (c : X →+ R) (a : ι → R) :
    tangentBaseChange φ (bigCellTangent hu (c, a)) =
      bigCellTangent hu ((φ : R →+ S).comp c, φ ∘ a) := by
  rw [bigCellTangent_apply, bigCellTangent_apply, ← tangentMap_torusTangent φ c]
  simp only [Function.comp_apply, ← (hu _).tangentMap_smul_rootTangent φ]
  refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
  simp [tangentBaseChange]

/-- The torus acts on the decomposition by the roots. -/
theorem tangentAdjoint_torusPoint_bigCellTangent (t : Multiplicative X →* R) (c : X →+ R)
    (a : ι → R) :
    tangentAdjoint (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t)
        (bigCellTangent hu (c, a)) =
      bigCellTangent hu (c, fun i ↦ t (Multiplicative.ofAdd (root i)) * a i) := by
  simp [bigCellTangent_apply, map_add, map_sum, map_smul, tangentAdjoint_torusPoint_torusTangent,
    IsRootHom.tangentAdjoint_torusPoint_rootTangent, smul_smul, mul_comm (a _)]

variable (hinj : Function.Injective (bigCellTangent hu :
    (X →+ R[T;T⁻¹]) × (ι → R[T;T⁻¹]) →ₗ[R[T;T⁻¹]] tangentSpace k H R[T;T⁻¹]))

include hinj in
/-- A point `g` with limit `g₀` under the cocharacter `n` lowers no weight of `n`, and on the
part of weight equal to that of its argument it acts as `g₀`. -/
theorem coord_tangentAdjoint_of_limit (n : X →+ ℤ) {g : Points k H R}
    {g' : Points k H (Polynomial R)}
    (hg : pointsMap k H (toLaurentHom k R) g' =
      torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) (laurentCharacter n) *
        pointsMap k H (IsScalarTower.toAlgHom k R R[T;T⁻¹]) g *
        (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) (laurentCharacter n))⁻¹)
    {D : tangentSpace k H R} (w : ℤ)
    (hD : tangentAdjoint (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) (laurentCharacter n))
        (tangentBaseChange (IsScalarTower.toAlgHom k R R[T;T⁻¹]) D) =
      (T w : R[T;T⁻¹]) • tangentBaseChange (IsScalarTower.toAlgHom k R R[T;T⁻¹]) D)
    {c : X →+ R} {a : ι → R} (hE : tangentAdjoint g D = bigCellTangent hu (c, a))
    {c' : X →+ Polynomial R} {a' : ι → Polynomial R}
    (hE' : tangentAdjoint g' (tangentBaseChange (IsScalarTower.toAlgHom k R (Polynomial R)) D) =
      bigCellTangent hu (c', a')) :
    ((0 < w → c = 0) ∧ (w = 0 → ∀ x, Polynomial.eval 0 (c' x) = c x)) ∧
      ∀ j, (n (root j) < w → a j = 0) ∧ (n (root j) = w → Polynomial.eval 0 (a' j) = a j) := by
  set L := IsScalarTower.toAlgHom k R R[T;T⁻¹]
  set lam := torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) (laurentCharacter (R := R) n)
  have hcomp : (toLaurentHom k R).comp (IsScalarTower.toAlgHom k R (Polynomial R)) = L :=
    AlgHom.ext fun r ↦ Polynomial.toLaurent_C r
  have hinv : tangentAdjoint lam⁻¹ (tangentBaseChange L D) = (T (-w) : R[T;T⁻¹]) • tangentBaseChange L D := by
    have h := congrArg (fun E ↦ (T (-w) : R[T;T⁻¹]) • tangentAdjoint lam⁻¹ E) hD
    simp only [map_smul, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul] at h
    rw [← h, ← LinearMap.comp_apply, ← tangentAdjoint_mul, inv_mul_cancel, tangentAdjoint_one,
      LinearMap.id_apply]
  have key := congrArg (tangentBaseChange (toLaurentHom k R)) hE'
  rw [tangentMap_tangentAdjoint, tangentMap_tangentMap, hcomp, hg, tangentAdjoint_mul,
    tangentAdjoint_mul, LinearMap.comp_apply, LinearMap.comp_apply, hinv, map_smul, map_smul,
    ← tangentMap_tangentAdjoint, hE, tangentMap_bigCellTangent, tangentMap_bigCellTangent,
    tangentAdjoint_torusPoint_bigCellTangent, ← map_smul] at key
  have key' := hinj key
  simp only [Prod.smul_mk, Prod.mk.injEq] at key'
  refine ⟨?_, fun j ↦ ?_⟩
  · have hc : ∀ x, Polynomial.toLaurent (c' x) = T (-w) * C (c x) := fun x ↦
      (DFunLike.congr_fun key'.1 x).symm
    refine ⟨fun hw ↦ AddMonoidHom.ext fun x ↦ ?_, fun hw x ↦ ?_⟩
    · exact (eq_zero_and_eval_zero_of_toLaurent_eq (hc x)).1 (by omega)
    · exact (eq_zero_and_eval_zero_of_toLaurent_eq (hc x)).2 (by omega)
  · have hj : Polynomial.toLaurent (a' j) = T (n (root j) - w) * C (a j) := by
      refine (congrFun key'.2 j).symm.trans ?_
      show T (-w) * (T (n (root j)) * C (a j)) = _
      rw [← mul_assoc, ← T_add, neg_add_eq_sub]
    exact ⟨fun h ↦ (eq_zero_and_eval_zero_of_toLaurent_eq hj).1 (by omega),
      fun h ↦ (eq_zero_and_eval_zero_of_toLaurent_eq hj).2 (by omega)⟩

end HopfAlgebra
