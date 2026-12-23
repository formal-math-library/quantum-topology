/-
Lusztig's braid elements are invertible on the finite-dimensional modules of type 1 of the
restricted quantum group, over every field.
-/
import Canon.Lemmas.FurtherTheory.TiltingRibbon.IntegralQuotient
import Canon.Lemmas.Tilting.Linkage.Triangular
import Canon.Lemmas.Tilting.Linkage.WeightShift

/-!
# The R-matrix is triangular over every field

Let `C` be a Cartan datum of finite type, `k` a field of any characteristic and `s` a unit of `k`,
roots of unity included.  On the finite-dimensional modules of type 1 of the restricted quantum
group at `q = s ^ D` conjugation by Lusztig's braid elements fixes the identity, so that the
R-matrix is triangular for the weights of the first factor.

## Main results

* `Checks.BraidElements.braidConjugate_one`: conjugation by the braid elements fixes the identity.
* `Checks.BraidElements.rMatrixAlong_apply_sub_mem`: the R-matrix sends `u ⊗ v`, for `u` of weight
  `a` and `v` of weight `b`, to `q ^ (a, b) u ⊗ v` up to tensors whose first factor has a weight
  above `a`.
-/

namespace Checks.BraidElements

open QuantumGroup QuantumGroup.RestrictedUq TensorProduct FurtherTheory.TiltingRibbon

section BaseChange

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {B₀ : Type*} [CommRing B₀]
  [IsDomain B₀] {s₀ : B₀ˣ} {B : Type*} [CommRing B] {s : Bˣ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {V₀ V : Type*} [AddCommGroup V₀] [Module B₀ V₀]
  [AddCommGroup V] [Module B V]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ V₀}
  {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}

/-- On a base change of a module of type 1 over a domain, at a parameter there that is not a root
of unity, the braid element of an index times the braid element of the exchanged data is `1`. -/
theorem braidElt_mul_braidElt_inv_of_baseChange
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀)
    (b₀ : Module.Basis ι B₀ V₀) (φ : B₀ →+* B) (hs : Units.map (φ : B₀ →* B) s₀ = s)
    (b : Module.Basis ι B V)
    (hb : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ) (i : I) :
    braidElt (qRoot C s i) (fun n => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
        (fun n => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
        (coordProj (weightProj ρ) i) *
      braidElt (qRoot C s i)⁻¹
        (fun n => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
        (fun n => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
        (fun n => coordProj (weightProj ρ) i (-n)) = 1 := by
  obtain ⟨N, hN⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hρ₀ b₀
  have hfin := finite_support_weightProj_of_isDomain hρ₀ b₀
  have hζ : Units.map (φ : B₀ →* B) (s₀ ^ C.index) = s ^ C.index := by rw [map_zpow, hs]
  -- the matrices of the module over the domain, carried along `φ`
  let Φ : Module.End B₀ V₀ →+* Matrix ι ι B :=
    φ.mapMatrix.comp (LinearMap.toMatrixAlgEquiv b₀ : Module.End B₀ V₀ →+* Matrix ι ι B₀)
  have hΦ : ∀ (c : B₀) (a : Module.End B₀ V₀), Φ (c • a) = φ c • Φ a := by
    intro c a
    change (LinearMap.toMatrixAlgEquiv b₀ (c • a)).map φ =
      φ c • (LinearMap.toMatrixAlgEquiv b₀ a).map φ
    rw [map_smul]
    ext j j'
    simp
  have hE : ∀ m, LinearMap.toMatrixAlgEquiv b
        (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i m)) =
      Φ (ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i m)) :=
    fun m => hb ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, m, rfl⟩))⟩
  have hF : ∀ m, LinearMap.toMatrixAlgEquiv b
        (ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i m)) =
      Φ (ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i m)) :=
    fun m => hb ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, m, rfl⟩))⟩
  have hP : ∀ x, LinearMap.toMatrixAlgEquiv b (weightProj ρ x) = Φ (weightProj ρ₀ x) :=
    toMatrixAlgEquiv_weightProj_of_baseChange hζ hb hρ₀
  have hv : Units.map (φ : B₀ →* B) (qRoot C s₀ i) = qRoot C s i := by
    rw [qRoot, qRoot, map_pow, hζ]
  have h1 : LinearMap.toMatrixAlgEquiv b (braidElt (qRoot C s i)
        (fun m => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i m))
        (fun m => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i m))
        (coordProj (weightProj ρ) i)) =
      Φ (braidElt (qRoot C s₀ i)
        (fun m => ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i m))
        (fun m => ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i m))
        (coordProj (weightProj ρ₀) i)) := by
    rw [map_braidElt, ringHom_map_braidElt Φ hΦ (qRoot C s₀ i) _ _ _ N
      (fun m hm => (hN i m hm).1) (fun m hm => (hN i m hm).2), hv]
    simp only [hE, hF, map_coordProj, hP, ringHom_map_coordProj Φ _ hfin]
  have h2 : LinearMap.toMatrixAlgEquiv b (braidElt (qRoot C s i)⁻¹
        (fun m => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i m))
        (fun m => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i m))
        (fun m => coordProj (weightProj ρ) i (-m))) =
      Φ (braidElt (qRoot C s₀ i)⁻¹
        (fun m => ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i m))
        (fun m => ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i m))
        (fun m => coordProj (weightProj ρ₀) i (-m))) := by
    rw [map_braidElt, ringHom_map_braidElt Φ hΦ (qRoot C s₀ i)⁻¹ _ _ _ N
      (fun m hm => (hN i m hm).2) (fun m hm => (hN i m hm).1), map_inv, hv]
    simp only [hE, hF, map_coordProj, hP, ringHom_map_coordProj Φ _ hfin]
  refine (LinearMap.toMatrixAlgEquiv b).injective ?_
  rw [map_mul, h1, h2, ← map_mul, (braidElt_mul_braidElt_inv_of_isDomain hq hρ₀ b₀ i).1, map_one,
    map_one]

end BaseChange

section Field

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {k : Type*} [Field k] {s : kˣ} {U V : Type*} [AddCommGroup U] [Module k U] [Module.Finite k U]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
include hC hρ

/-- **The braid elements are invertible**, on every finite-dimensional module of type 1 over every
field. -/
theorem braidElt_mul_braidElt_inv (i : I) :
    braidElt (qRoot C s i) (fun n => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (coordProj (weightProj ρ) i) *
      braidElt (qRoot C s i)⁻¹
        (fun n => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => coordProj (weightProj ρ) i (-n)) = 1 := by
  obtain ⟨n, π, f, hπ, hf, hfs⟩ := exists_isIntegralBaseChange_surjective hC hρ
  have hrel := isRelatedData_intertwiningPairs hπ.isTypeOne hρ hf
  obtain ⟨N, hN⟩ := hrel.exists_bound
  have h1 := braidElt_mk_braidElt_mem (intertwiningPairs f) (qRoot C s i) (hrel.e_mem i)
    (hrel.f_mem i) (hrel.coordProj_mem i) N (fun m hm => (hN i m hm).1)
    (fun m hm => (hN i m hm).2)
  have h2 := braidElt_mk_braidElt_mem (intertwiningPairs f) (qRoot C s i)⁻¹ (hrel.f_mem i)
    (hrel.e_mem i) (fun m => hrel.coordProj_mem i (-m)) N (fun m hm => (hN i m hm).1.symm)
    (fun m hm => (hN i m hm).2.symm)
  have h3 := (intertwiningPairs f).mul_mem h1 h2
  obtain ⟨m, ρ₀, b, hρ₀, hb⟩ := hπ
  rw [Prod.mk_mul_mk, braidElt_mul_braidElt_inv_of_baseChange
    (parameterUnit_index_pow_ne_one C hC) hρ₀ (Pi.basisFun _ _) (specializationHom k s)
    (map_parameterUnit k s) b hb i, mem_intertwiningPairs] at h3
  refine LinearMap.ext fun u => ?_
  obtain ⟨x, rfl⟩ := hfs u
  have h4 := congrArg (fun g => g x) h3
  simp only [LinearMap.comp_apply, Module.End.one_apply] at h4
  rw [← h4, Module.End.one_apply]

/-- **Conjugation by the braid elements fixes the identity**, on every finite-dimensional module of
type 1 over every field. -/
theorem braidConjugate_one (w : List I) : braidConjugate C s ρ w 1 = 1 :=
  braidConjugate_one_of_forall_mul_eq_one (fun i => braidElt_mul_braidElt_inv hC hρ i) w

include hσ in
/-- **The R-matrix is triangular over every field**: along a reduced word it sends `u ⊗ v`, for `u`
of weight `a` and `v` of weight `b`, to `q ^ (a, b) u ⊗ v` up to tensors whose first factor has a
weight strictly above `a`. -/
theorem rMatrixAlong_apply_sub_mem {w : List I} (hw : C.IsReducedWord w) {a b : I → ℤ} {u : U}
    {v : V} (hu : u ∈ weightSpace ρ a) (hv : v ∈ weightSpace σ b) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (rMatrixAlong C s ρ σ w)
        (u ⊗ₜ[k] v) - ((s ^ C.scaledWeightForm a b : kˣ) : k) • (u ⊗ₜ[k] v) ∈
      higherPart ρ V a := by
  classical
  -- the diagonal factor preserves the higher part
  have hD : ∀ z ∈ higherPart ρ V a, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm x.1 x.2 : kˣ) : k) •
        (weightProj ρ x.1 ⊗ₜ[k] weightProj σ x.2)) z ∈ higherPart ρ V a := by
    intro z hz
    refine finsum_induction (fun Z : Module.End k U ⊗[k] Module.End k V =>
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z z ∈ higherPart ρ V a) ?_ ?_ ?_
    · rw [map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · intro Z Z' hZ hZ'
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hZ hZ'
    · intro x
      rw [map_smul, LinearMap.smul_apply, Module.endTensorEndAlgHom_apply]
      refine Submodule.smul_mem _ _ (map_mem_higherPart (β₀ := 0) le_rfl (fun y u' hu' => ?_) _ hz)
      rw [C.toWeight_zero, add_zero, hρ.weightProj_apply_eq_ite hu']
      split_ifs
      · exact hu'
      · exact Submodule.zero_mem _
  rw [rMatrixAlong, map_mul, Module.End.mul_apply,
    ← endTensorEnd_finsum_weightProj_apply_tmul C s finite_support_weightProj
      finite_support_weightProj (fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) hu
      (hρ.isCompl_weightSpace a) hv (hσ.isCompl_weightSpace b), ← map_sub]
  refine hD _ ((isUnitriangularAbove_list_prod _ fun S hS => ?_).sub_mem u hu v)
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hS
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero_of_fintype
  refine isUnitriangularAbove_finsum_smul_tmul a _ _ _ N (fun t ht => ?_) (coeff_zero _) ?_ ?_
    (β := C.wordRoot w r) (fun i => (CartanDatum.IsReducedWord.wordRoot_nonneg C hw r) i)
    (fun h0 => C.wordRoot_ne_zero w r (DFunLike.coe_injective h0))
    fun t x u hu => braidConjugate_E_apply_mem_weightSpace w r t hu
  · rw [(hN (w.get r) t ht).1, braidConjugate_zero]
  · rw [E_zero, map_one, braidConjugate_one hC hρ]
  · rw [F_zero, map_one, braidConjugate_one hC hσ]

end Field

end Checks.BraidElements
