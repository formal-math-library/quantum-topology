/-
The Milnor torsions in the group ring which are fixed by the involution `h ↦ h⁻¹`.
-/
import Canon.Lemmas.CWComplex.MilnorTorsionPush

/-!
# The symmetric Milnor torsion

The group ring of `H = H₁(X) / Tors H₁(X)` is a domain, and the Milnor torsions are one orbit of
`± H`.  Two associates by `± h` which are both fixed by `h ↦ h⁻¹` differ by a sign, so if an
element `m` of `ℤ[H]` is a fixed Milnor torsion, the fixed Milnor torsions in `ℤ[H]` are exactly
`m` and `-m`.  Such an `m` exists as soon as a translate of an integral Milnor torsion has the
coefficients of an even function, which is how it arises from the Seiberg-Witten invariants and
their invariance under charge conjugation.

* `MonoidAlgebra.eq_or_eq_neg_of_mapDomain_inv_eq`: the algebra.
* `Topology.CWComplex.IsMilnorTorsion.setOf_symmetric_eq_pair`: the fixed Milnor torsions.
* `Topology.CWComplex.IsMilnorTorsion.exists_symmetric_of_coeff`: the fixed Milnor torsion with
  prescribed coefficients.
-/

open scoped algebraMap

universe u

open CategoryTheory AlgebraicTopology

namespace MonoidAlgebra

variable {H : Type*} [CommGroup H]

/-- The coefficients of the image under `h ↦ h⁻¹`. -/
theorem coeff_mapDomain_inv {R : Type*} [Semiring R] (m : MonoidAlgebra R H) (c : H) :
    (mapDomain (fun h => h⁻¹) m).coeff c = m.coeff c⁻¹ := by
  rw [coeff_mapDomain]
  conv_lhs => rw [← inv_inv c]
  exact Finsupp.mapDomain_apply inv_injective _ _

/-- In the group ring of a torsion-free commutative group, two associates by `± g` which are
both fixed by `h ↦ h⁻¹` differ by a sign. -/
theorem eq_or_eq_neg_of_mapDomain_inv_eq [IsMulTorsionFree H] {m m' : MonoidAlgebra ℤ H}
    (hm : mapDomain (fun h => h⁻¹) m = m) (hm' : mapDomain (fun h => h⁻¹) m' = m') {ε : ℤˣ}
    {g : H} (h : m' = single g (ε : ℤ) * m) : m' = m ∨ m' = -m := by
  have h' : m' = single g⁻¹ (ε : ℤ) * m := by
    conv_lhs => rw [← hm', h]
    exact (map_mul (mapDomainRingHom ℤ (MulEquiv.inv H).toMonoidHom) _ _).trans
      (congrArg₂ (· * ·) mapDomain_single hm)
  rcases eq_or_ne m 0 with rfl | hm0
  · exact Or.inl (by rw [h, mul_zero])
  have hg : g⁻¹ = g :=
    single_left_injective (Units.ne_zero ε) (mul_right_cancel₀ hm0 (h'.symm.trans h))
  have hg1 : g = 1 := pow_left_injective (M := H) two_ne_zero (by
    simp only [pow_two, mul_one]
    conv_lhs => arg 1; rw [← hg]
    exact inv_mul_cancel g)
  subst hg1
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl (by simpa [← one_def] using h)
  · exact Or.inr (by simpa [← one_def] using h)

end MonoidAlgebra

namespace Topology.CWComplex.IsMilnorTorsion

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)] [ConnectedSpace X]

/-- **The symmetric Milnor torsions are `± m`.** -/
theorem setOf_symmetric_eq_pair
    {m : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))}
    (h : IsMilnorTorsion (X := X) (m : FractionRing _))
    (hm : MonoidAlgebra.mapDomain (fun h => h⁻¹) m = m) :
    ({m' | IsMilnorTorsion (X := X) (m' : FractionRing _) ∧
      MonoidAlgebra.mapDomain (fun h => h⁻¹) m' = m'} : Set (MonoidAlgebra ℤ _)) = {m, -m} := by
  ext m'
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h', hm'⟩
    obtain ⟨ε, g, he⟩ := h.exists_eq_mul h'
    refine MonoidAlgebra.eq_or_eq_neg_of_mapDomain_inv_eq (ε := ε) (g := g) hm hm' ?_
    refine IsFractionRing.injective _ _ (he.trans ?_)
    rw [show MonoidAlgebra.single g (ε : ℤ) = ((ε : ℤ) : MonoidAlgebra ℤ _) *
      MonoidAlgebra.of ℤ _ g by
        simp [MonoidAlgebra.intCast_def, MonoidAlgebra.single_mul_single],
      map_mul, map_mul, map_intCast]
  · rintro (rfl | rfl)
    · exact ⟨h, hm⟩
    · refine ⟨?_, ?_⟩
      · have h1 := h.mul (-1) 1
        simpa [← MonoidAlgebra.one_def] using h1
      · exact (map_neg (MonoidAlgebra.mapDomainRingHom ℤ (MulEquiv.inv _).toMonoidHom) _).trans
          (congrArg Neg.neg hm)

/-- **The symmetric Milnor torsion with prescribed coefficients.**  If an even function `f` on
`H` is, up to sign and after an inversion and a translation, the vector of coefficients of an
integral Milnor torsion, then `ℤ[H]` has a symmetric Milnor torsion `m`, unique up to sign, and
`f` is its vector of coefficients up to sign. -/
theorem exists_symmetric_of_coeff
    {x : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))}
    (h : IsMilnorTorsion (X := X) (x : FractionRing _))
    {f : Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) → ℤ}
    (hf : ∀ c, f c⁻¹ = f c) {ε : ℤˣ} {g} (hfx : ∀ c, f c = ε * x.coeff (g * c⁻¹)) :
    ∃ m : MonoidAlgebra ℤ _, ({m' | IsMilnorTorsion (X := X) (m' : FractionRing _) ∧
        MonoidAlgebra.mapDomain (fun h => h⁻¹) m' = m'} : Set (MonoidAlgebra ℤ _)) = {m, -m} ∧
      ∀ c, f c = ε * m.coeff c := by
  have hcoeff : ∀ c, (MonoidAlgebra.of ℤ _ g⁻¹ * x).coeff c = x.coeff (g * c) := fun c => by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, inv_inv, one_mul]
  have hfm : ∀ c, f c = ε * (MonoidAlgebra.of ℤ _ g⁻¹ * x).coeff c := fun c => by
    rw [hcoeff, ← hf, hfx, inv_inv]
  refine ⟨MonoidAlgebra.of ℤ _ g⁻¹ * x, setOf_symmetric_eq_pair ?_ ?_, hfm⟩
  · have h1 := h.mul 1 g⁻¹
    simpa using h1
  · ext c
    rw [MonoidAlgebra.coeff_mapDomain_inv]
    exact mul_left_cancel₀ (Units.ne_zero ε) ((hfm _).symm.trans ((hf c).trans (hfm c)))

end Topology.CWComplex.IsMilnorTorsion
