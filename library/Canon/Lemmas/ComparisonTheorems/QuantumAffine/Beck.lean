/-
Drinfeld's new realisation is the quantum affine algebra with a square root of its central element.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.CentralSqrt
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Generation
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.JimboMap
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Modes.Hom
import Canon.Lemmas.QuantumGroup.GeneratorNonzero

/-!
# The isomorphism of Beck's theorem

There are maps in both directions between the algebra of Drinfeld's new realisation and the quantum
affine algebra with the square root `t`.  They are inverse to each other on the generators.

## Main statements

* `ComparisonTheorems.DrinfeldJimbo.exists_fromDrinfeld`, `exists_toDrinfeld`: the two maps.
* `ComparisonTheorems.DrinfeldJimbo.exists_algEquiv_agree`: the isomorphism.
* `ComparisonTheorems.DrinfeldJimbo.exists_affine_embedding`: the quantum affine algebra embeds in the new
  realisation, which is free over it with basis `1`, `c^{1/2}`.
-/

open QuantumGroup QuantumGroup.QuantumAffine ComparisonTheorems.QuantumAffine FurtherNotions

namespace ComparisonTheorems.DrinfeldJimbo

section Maps

variable {I : Type} [Fintype I] {C : CartanDatum I} {hC : C.IsSimple} {q : ℂˣ}

section Uniqueness

variable {B : Type*} [Ring B] [Algebra ℂ B] {χ : QuantumAffine C q →ₐ[ℂ] B}
  {f g : AffineSqrt hC q →ₐ[ℂ] B} (hf : AgreeOnCommonGenerators χ f)
  (hg : AgreeOnCommonGenerators χ g)
include hf hg

/-- Two maps from the quantum affine algebra with the square root `t` that agree with one map from
the new realisation agree at all monomials in the `k_i^{±1}`. -/
theorem map_K_eq (μ : Option I →₀ ℤ) :
    f (CentralSqrt.of _ (Uq.K ℂ q _ μ)) = g (CentralSqrt.of _ (Uq.K ℂ q _ μ)) := by
  let R := RootDatum.rootLattice (extendedDatum hC)
  let T (f : AffineSqrt hC q →ₐ[ℂ] B) : (Option I →₀ ℤ) →+ Additive Bˣ :=
    { toFun μ := .ofMul (Units.map ((f.comp (CentralSqrt.of _) : Affine hC q →ₐ[ℂ] B) :
        Affine hC q →* B) (torusUnit q R μ))
      map_zero' := congrArg Additive.ofMul (Units.ext (by simp [torusUnit]))
      map_add' μ ν := congrArg Additive.ofMul (Units.ext (by simp [torusUnit, ← Uq.K_mul_K])) }
  let L := (T f).eqLocus (T g)
  have hsome (i : I) : Finsupp.single (some i) 1 ∈ L :=
    congrArg Additive.ofMul (Units.ext ((hf.map_k 1 i).symm.trans (hg.map_k 1 i)))
  have ht := (hf.map_cHalf 1).symm.trans (hg.map_cHalf 1)
  have hδ : nullRoot C ∈ L := congrArg Additive.ofMul (Units.ext (by
    show f (CentralSqrt.of _ (Uq.K ℂ q R (nullRoot C))) =
      g (CentralSqrt.of _ (Uq.K ℂ q R (nullRoot C)))
    rw [← CentralSqrt.t_two, ← one_add_one_eq_two, CentralSqrt.t_add, map_mul, map_mul]
    exact congrArg₂ (· * ·) ht ht))
  have hnone : Finsupp.single none 1 ∈ L := by
    have hn : Finsupp.single none 1 =
        nullRoot C - ∑ i, C.highestRoot i • Finsupp.single (some i) (1 : ℤ) := by
      simp [nullRoot]
    rw [hn]
    exact sub_mem hδ (sum_mem fun i _ => L.zsmul_mem (hsome i) _)
  suffices hμ : μ ∈ L from congrArg (fun y : Additive Bˣ => (y.toMul : B)) hμ
  induction μ using Finsupp.induction_linear with
  | zero => exact zero_mem L
  | add μ ν hμ hν => exact add_mem hμ hν
  | single o n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
    exact L.zsmul_mem (by cases o; exacts [hnone, hsome _]) n

/-- Two maps from the quantum affine algebra with the square root `t` that agree with one map from
the new realisation are equal if they agree at `x_0^±`. -/
theorem algHom_eq (h : ∀ s, f (AffineSqrt.x hC q s none) = g (AffineSqrt.x hC q s none)) :
    f = g := by
  refine AffineSqrt.hom_ext (fun s i => ?_) (fun i => map_K_eq hf hg _)
    ((hf.map_cHalf 1).symm.trans (hg.map_cHalf 1))
  cases i with
  | none => exact h s
  | some i => exact (hf.map_x s i).symm.trans (hg.map_x s i)

end Uniqueness

/-- An endomorphism of the quantum affine algebra with the square root `t` is the identity if it
fixes all generators except `x_0^-`, which it scales: the commutator of `x_0^+` and `x_0^-` is not
zero. -/
theorem algHom_eq_id (hq : ¬ IsOfFinOrder q) {χ : QuantumAffine C q →ₐ[ℂ] AffineSqrt hC q}
    {f : AffineSqrt hC q →ₐ[ℂ] AffineSqrt hC q} (hf : AgreeOnCommonGenerators χ f)
    (hχ : AgreeOnCommonGenerators χ (AlgHom.id ℂ _))
    (hE : f (AffineSqrt.x hC q 1 none) = AffineSqrt.x hC q 1 none) {r : ℂ}
    (hF : f (AffineSqrt.x hC q (-1) none) = r • AffineSqrt.x hC q (-1) none) :
    f = AlgHom.id ℂ _ := by
  let R := RootDatum.rootLattice (extendedDatum hC)
  let ι := CentralSqrt.of (Uq.K ℂ q R (nullRoot C))
  have hy : ι (Uq.E ℂ q R none * Uq.F ℂ q R none - Uq.F ℂ q R none * Uq.E ℂ q R none) ≠ 0 := by
    refine (map_ne_zero_iff _ (CentralSqrt.of_injective (commute_K_nullRoot hC q)
      (torusUnit q R _).isUnit)).2 (Uq.E_mul_F_sub_ne_zero ℂ q R none ?_ fun h => ?_)
    · rw [Units.val_inv_eq_inv_val]
      exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder
        fun h => hq (h.of_pow ((extendedDatum hC).d_pos none).ne')
    · simpa [R, RootDatum.rootLattice] using DFunLike.congr_fun h none
  have h1 : f (ι (Uq.E ℂ q R none * Uq.F ℂ q R none - Uq.F ℂ q R none * Uq.E ℂ q R none)) =
      ι (Uq.E ℂ q R none * Uq.F ℂ q R none - Uq.F ℂ q R none * Uq.E ℂ q R none) := by
    rw [Uq.E_mul_F_sub]
    simp only [map_smul, map_sub]
    exact congrArg₂ (fun x y => _ • (x - y)) (map_K_eq hf hχ _) (map_K_eq hf hχ _)
  have hE' : f (ι (Uq.E ℂ q R none)) = ι (Uq.E ℂ q R none) := hE
  have hF' : f (ι (Uq.F ℂ q R none)) = r • ι (Uq.F ℂ q R none) := hF
  have hr : r = 1 := smul_left_injective ℂ hy (Eq.trans (by
    simp only [map_sub, map_mul, hE', hF', mul_smul_comm, smul_mul_assoc, smul_sub])
    (h1.trans (one_smul ℂ _).symm))
  refine algHom_eq hf hχ fun s => ?_
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact hE
  · rw [hF, hr, one_smul]
    rfl

/-- The null root has the finite weight zero. -/
theorem finiteWeight_nullRoot : C.finiteWeight (nullRoot C) = 0 := by
  classical
  funext i
  simp [CartanDatum.finiteWeight_apply, nullRoot, Finsupp.single_apply]

/-- The coefficient of the null root at the node zero. -/
theorem nullRoot_none : nullRoot C none = 1 := by simp [nullRoot]

variable [DecidableEq I]

/-- The map from the new realisation to the quantum affine algebra with the square root `t`. -/
theorem exists_fromDrinfeld (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) {l : List I} {j : I}
    (hl : IsHighestRootPath C l j) :
    ∃ ψ : QuantumAffine C q →ₐ[ℂ] AffineSqrt hC q,
      AgreeOnCommonGenerators ψ (AlgHom.id ℂ _) ∧ ψ (eZero C q l j) = AffineSqrt.x hC q 1 none ∧
        ∃ c : ℂ, c ≠ 0 ∧ AffineSqrt.x hC q (-1) none = c • ψ (fZero C q l j) := by
  obtain ⟨Ψ, hΨ⟩ := exists_isAffineHom hC.1 hC.2.1 hq hl
  obtain ⟨ψ, hc, hk, hE, hF, he, c, h0, hf⟩ := exists_algHom_of_affine hq hΨ
    (CentralSqrt.of (Uq.K ℂ q (RootDatum.rootLattice (extendedDatum hC)) (nullRoot C)))
    (CentralSqrt.tUnit _) (CentralSqrt.commute_t _ 1) nullRoot_none finiteWeight_nullRoot
    ((pow_two _).trans ((CentralSqrt.t_add _ 1 1).symm.trans (CentralSqrt.t_two _)))
  refine ⟨ψ, ⟨fun s i => hk s i, fun s i => ?_, fun s => ?_⟩, he, c, h0, hf⟩
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact hE i
    · exact hF i
  · rw [hc]
    exact CentralSqrt.tUnit_zpow _ _

/-- The map from the quantum affine algebra with the square root `t` onto the new realisation. -/
theorem exists_toDrinfeld (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) :
    ∃ φ : AffineSqrt hC q →ₐ[ℂ] QuantumAffine C q, Function.Surjective φ ∧
      AgreeOnCommonGenerators (AlgHom.id ℂ _) φ ∧ ∃ (l : List I) (j : I) (a : ℂ),
        IsHighestRootPath C l j ∧ φ (AffineSqrt.x hC q 1 none) = eZero C q l j ∧
          φ (AffineSqrt.x hC q (-1) none) = a • fZero C q l j := by
  obtain ⟨l, j, φ, hφ⟩ := exists_isJimboHom hC.1 hC.2.1 hq
  obtain ⟨a, h0, hf⟩ := hφ.map_F_none
  have hz : (cUnit C q : QuantumAffine C q) ^ 2 = φ (Uq.K ℂ q _ (nullRoot C)) := by
    rw [hφ.map_K, nullRoot_none, finiteWeight_nullRoot, kWeight_zero]
    simp
  have hu (a) : Commute (φ a) (cUnit C q : QuantumAffine C q) := by
    simpa using (commute_cUnit_zpow 1 (φ a)).symm
  let φ' : AffineSqrt hC q →ₐ[ℂ] QuantumAffine C q := CentralSqrt.lift φ (cUnit C q) hu hz
  have hof (a) : φ' (CentralSqrt.of _ a) = φ a := CentralSqrt.lift_of φ (cUnit C q) hu hz a
  have hk (s : ℤˣ) (i : I) : φ' (AffineSqrt.k hC q s (some i)) = k C q s i := by
    refine (hof _).trans ((hφ.map_K _).trans ?_)
    rw [← affineWeight_single, finiteWeight_affineWeight, kWeight_single]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [affineWeight] <;> rfl
  have hx (s : ℤˣ) (i : I) : φ' (AffineSqrt.x hC q s (some i)) = x C q s i 0 := by
    refine (hof _).trans ?_
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hφ.map_E i
    · exact hφ.map_F i
  have ht (s : ℤˣ) : φ' (AffineSqrt.t hC q s) = cHalf C q s := by
    refine (CentralSqrt.lift_t φ (cUnit C q) hu hz s).trans ?_
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> rfl
  have he : φ' (AffineSqrt.x hC q 1 none) = eZero C q l j := (hof _).trans hφ.map_E_none
  have hf : φ' (AffineSqrt.x hC q (-1) none) = a • fZero C q l j := (hof _).trans hf
  refine ⟨φ', fun z => ?_, ⟨fun s i => (hk s i).symm, fun s i => (hx s i).symm,
    fun s => (ht s).symm⟩, l, j, a, hφ.path, he, hf⟩
  exact mem_of_generators (S := φ'.range) hC.1 hC.2.1 hq hφ.path (fun s => ⟨_, ht s⟩)
    (fun s i => ⟨_, hk s i⟩) (fun s i => ⟨_, hx s i⟩) ⟨_, he⟩
    ⟨a⁻¹ • AffineSqrt.x hC q (-1) none, (map_smul φ' _ _).trans (by
      rw [hf, smul_smul, inv_mul_cancel₀ h0, one_smul])⟩ z

end Maps

section Isomorphism

variable {I : Type} [Fintype I] {C : CartanDatum I} (hC : C.IsSimple) {q : ℂˣ}
  (hq : ¬ IsOfFinOrder q)
include hq

/-- **Beck's theorem**: for `q` not a root of unity, the new realisation is isomorphic to the
quantum affine algebra with the square root `t` of `k_δ`, by a map that agrees with the identity on
the generators that the two algebras have in common. -/
theorem exists_algEquiv_agree : ∃ Φ : QuantumAffine C q ≃ₐ[ℂ] AffineSqrt hC q,
    AgreeOnCommonGenerators Φ.toAlgHom (AlgHom.id ℂ _) := by
  classical
  obtain ⟨φ, hφ, hag, l, j, a, hl, he, hf⟩ := exists_toDrinfeld hC hq
  obtain ⟨ψ, hψ, he', c, hc, hf'⟩ := exists_fromDrinfeld hC hq hl
  have hψφ : AgreeOnCommonGenerators ψ (ψ.comp φ) :=
    ⟨fun s i => congrArg ψ (hag.map_k s i), fun s i => congrArg ψ (hag.map_x s i),
      fun s => congrArg ψ (hag.map_cHalf s)⟩
  have h : ψ.comp φ = AlgHom.id ℂ _ := algHom_eq_id hq hψφ hψ ((congrArg ψ he).trans he')
    (r := a * c⁻¹) ((congrArg ψ hf).trans (by
      rw [map_smul, hf', mul_smul, inv_smul_smul₀ hc]))
  exact ⟨AlgEquiv.ofAlgHom ψ φ h (AlgHom.ext fun y => by
    obtain ⟨x, rfl⟩ := hφ y
    exact congrArg φ (DFunLike.congr_fun h x)), hψ⟩

/-- The quantum affine algebra of Drinfeld and Jimbo embeds in the new realisation, with
`k_δ ↦ c`, and every element of the new realisation is in exactly one way `a + b c^{1/2}` with `a`
and `b` in the quantum affine algebra. -/
theorem exists_affine_embedding : ∃ f : Affine hC q →ₐ[ℂ] QuantumAffine C q,
    Function.Injective f ∧
      (∀ i, f (Uq.E ℂ q _ (some i)) = x C q 1 i 0 ∧ f (Uq.F ℂ q _ (some i)) = x C q (-1) i 0 ∧
        f (Uq.K ℂ q _ (Finsupp.single (some i) 1)) = k C q 1 i) ∧
      f (Uq.K ℂ q _ (nullRoot C)) = cHalf C q 1 ^ 2 ∧
      ∀ z, ∃! p : Affine hC q × Affine hC q, z = f p.1 + f p.2 * cHalf C q 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_agree hC hq
  have hu : IsUnit (Uq.K ℂ q (RootDatum.rootLattice (extendedDatum hC)) (nullRoot C)) :=
    Uq.isUnit_K _
  have hz := commute_K_nullRoot hC q
  have ht : Φ (cHalf C q 1) = CentralSqrt.t _ 1 := hΦ.map_cHalf 1
  refine ⟨(Φ.symm : AffineSqrt hC q →ₐ[ℂ] QuantumAffine C q).comp (CentralSqrt.of _),
    Φ.symm.injective.comp (CentralSqrt.of_injective hz hu), fun i => ⟨?_, ?_, ?_⟩, ?_, fun z => ?_⟩
  · exact Φ.symm_apply_eq.2 (hΦ.map_x 1 i).symm
  · exact Φ.symm_apply_eq.2 (((hΦ.map_x (-1) i).trans
      (congrArg (CentralSqrt.of _) (if_neg (by decide)))).symm)
  · exact Φ.symm_apply_eq.2 (hΦ.map_k 1 i).symm
  · refine Φ.symm_apply_eq.2 ((CentralSqrt.t_two _).symm.trans ?_)
    rw [map_pow, ht, pow_two, ← CentralSqrt.t_add, one_add_one_eq_two]
  · have key (a b : Affine hC q) : z = Φ.symm (CentralSqrt.of _ a) + Φ.symm (CentralSqrt.of _ b) *
        cHalf C q 1 ↔ Φ z = CentralSqrt.of _ a + CentralSqrt.of _ b * CentralSqrt.t _ 1 := by
      rw [← Φ.injective.eq_iff, map_add, map_mul, Φ.apply_symm_apply, Φ.apply_symm_apply, ht]
    obtain ⟨a, b, h⟩ := CentralSqrt.exists_add_mul_t hu (Φ z)
    exact ⟨(a, b), (key a b).2 h, fun p hp => Prod.ext_iff.2
      (CentralSqrt.add_mul_t_injective hz hu (((key p.1 p.2).1 hp).symm.trans h))⟩

end Isomorphism

end ComparisonTheorems.DrinfeldJimbo
