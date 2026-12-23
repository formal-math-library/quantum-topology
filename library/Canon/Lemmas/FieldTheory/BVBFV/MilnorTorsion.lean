/-
The relative torsion of a polarised manifold as the torsion of its simplicial cochains.
-/
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsionExistence
import Canon.Lemmas.Gauge.MilnorTorsion.Value

/-!
# The relative torsion as Milnor's torsion

Let `K` be a triangulation of class `C¹` of a polarised manifold `M` in which the part `∂₁M` of the
boundary is a union `K₁` of simplices.  Integration over the simplices is an isomorphism from
`H(M, ∂₁M)` onto the cohomology of the complex `C*(K, K₁; ℝ)` of simplicial cochains, and the
torsion `BVBFV.IsRelativeTorsion` is Milnor's torsion of this complex.

## Main definitions

* `BVBFV.simplicialCochains P T`: the complex `C*(K, K₁; ℝ)`.

## Main results

* `BVBFV.exists_deRham_isRelativeTorsion_iff`: the comparison.
-/

open CategoryTheory Manifold.DeRhamPeriods AlgebraicTopology Gauge.IsReidemeisterTorsion
open scoped Manifold ContDiff Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Torsion

universe v

variable {C : CochainComplex (ModuleCat.{v} ℝ) ℕ} {ι κ : ℕ → Type*} [∀ q, Fintype (ι q)]
  [∀ q, DecidableEq (ι q)] {c : ∀ q, Module.Basis (ι q) ℝ (C.X q)}

/-- Milnor's torsion does not depend on the names of the vectors of the bases of the cochains. -/
theorem isMilnorTorsion_reindex {ι' : ℕ → Type*} [∀ q, Fintype (ι' q)] [∀ q, DecidableEq (ι' q)]
    (e : ∀ q, ι q ≃ ι' q) {h : ∀ q, Module.Basis (κ q) ℝ (C.homology q)} {t : ℝ} :
    IsMilnorTorsion C (fun q => (c q).reindex (e q)) h t ↔ IsMilnorTorsion C c h t :=
  ⟨fun H => H.of_abs_det_eq_one (fun q => (e q).symm) fun q => by
    rw [← Module.Basis.coe_reindex, Module.Basis.det_self, abs_one], fun H =>
    H.of_abs_det_eq_one e fun q => by
      rw [Module.Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
        Module.Basis.det_self, abs_one]⟩

variable [∀ q, Fintype (κ q)] [∀ q, DecidableEq (κ q)] {D : ∀ p q, Matrix (ι p) (ι q) ℝ}
  {Z : ∀ q, Matrix (ι q) (κ q) ℝ} {ζ : ∀ q, κ q → C.cycles q}

/-- Linearly independent harmonic cocycles that span the kernel of the Laplacian give a basis of the
cohomology. -/
theorem exists_basis_homology_of_harmonic
    (hD : ∀ p q x, (c p).equivFun (C.d q p x) = D p q *ᵥ (c q).equivFun x)
    (hζ : ∀ q j, (c q).equivFun (C.iCycles q (ζ q j)) = fun i => Z q i j) {q : ℕ}
    (hZ : (D q (q - 1))ᵀ * Z q = 0)
    (hdet : ((D (q + 1) q)ᵀ * D (q + 1) q + D q (q - 1) * (D q (q - 1))ᵀ + Z q * (Z q)ᵀ).det ≠ 0)
    (hγ : ((Z q)ᵀ * Z q).det ≠ 0) :
    ∃ b : Module.Basis (κ q) ℝ (C.homology q), ∀ j, b j = C.homologyπ q (ζ q j) := by
  have hli : LinearIndependent ℝ fun j => C.homologyπ q (ζ q j) := by
    refine Fintype.linearIndependent_iff.2 fun a ha => ?_
    obtain ⟨w, hw⟩ := (cohomologyπ_eq_zero_iff C q (∑ j, a j • ζ q j)).1 (by
      rw [map_sum, ← ha]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _)
    have h1 := equivFun_iCycles_sum hζ q a
    rw [← hw, hD] at h1
    have h2 : ((Z q)ᵀ * Z q) *ᵥ a = 0 := by
      rw [← Matrix.mulVec_mulVec, ← h1, Matrix.mulVec_mulVec, transpose_mul_eq_zero_comm hZ,
        Matrix.zero_mulVec]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hγ h2)
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun j => C.homologyπ q (ζ q j)) := fun y _ => by
    obtain ⟨ξ, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ q)).1 inferInstance y
    set v := (c q).equivFun (C.iCycles q ξ) with hv
    have hAv : D (q + 1) q *ᵥ v = 0 := by
      rw [hv, ← hD, show C.d q (q + 1) (C.iCycles q ξ) = 0 from
        ConcreteCategory.congr_hom (C.iCycles_d q (q + 1)) ξ, map_zero]
    set L := (D (q + 1) q)ᵀ * D (q + 1) q + D q (q - 1) * (D q (q - 1))ᵀ + Z q * (Z q)ᵀ with hL
    have hw : L *ᵥ (L⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
        Matrix.one_mulVec]
    set w := L⁻¹ *ᵥ v
    rw [hL, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at hw
    have hu : (D (q + 1) q)ᵀ *ᵥ (D (q + 1) q *ᵥ w) = 0 := by
      rw [← hw, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_mulVec _ (D (q + 1) q) (D q (q - 1)), mul_eq_zero_of_cochainComplex hD q,
        Matrix.zero_mulVec, add_zero, Matrix.mulVec_mulVec _ (D (q + 1) q) (Z q),
        mul_eq_zero_of_cycles hD hζ q, Matrix.zero_mulVec, add_zero] at hAv
      refine dotProduct_self_eq_zero.1 ?_
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAv,
        dotProduct_zero]
    rw [hu, zero_add] at hw
    have h2 : C.homologyπ q (ξ - ∑ j, ((Z q)ᵀ *ᵥ w) j • ζ q j) = 0 := by
      refine (cohomologyπ_eq_zero_iff C q _).2 ⟨(c (q - 1)).equivFun.symm ((D q (q - 1))ᵀ *ᵥ w),
        (c q).equivFun.injective ?_⟩
      rw [hD, LinearEquiv.apply_symm_apply, map_sub, map_sub, equivFun_iCycles_sum hζ, ← hv, ← hw,
        add_sub_cancel_right]
    rw [map_sub, sub_eq_zero] at h2
    rw [h2, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun j => Module.Basis.mk_apply _ _ j⟩

end Torsion

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n) (T : TriangulationB P.M)

/-- Consecutive coboundaries of the cochains on the simplices outside `∂₁M` compose to zero. -/
theorem constCoboundary_mul_constCoboundary_relativeFaces (q : ℕ) :
    constCoboundary (relativeFaces P T) ℝ (q + 1 + 1) (q + 1) *
      constCoboundary (relativeFaces P T) ℝ (q + 1) q = 0 := by
  have h : (constCoboundary (relativeFaces P T) ℤ (q + 2) (q + 1) *
      constCoboundary (relativeFaces P T) ℤ (q + 1) q).map (Int.castRingHom ℝ) = 0 := by
    rw [T.constCoboundary_mul_constCoboundary (relativeFaces_up T) (relativeFaces_subset T) q,
      Matrix.map_zero _ (map_zero _)]
  rw [Matrix.map_mul] at h
  simpa only [Int.coe_castRingHom, constCoboundary_map] using h

/-- The complex `C*(K, K₁; ℝ)` of **simplicial cochains** of a triangulation `K` of `M` in which
`∂₁M` is a union `K₁` of simplices.  A cochain of degree `q` is a real function on the simplices of
dimension `q` that do not lie in `∂₁M`, and the value of its coboundary on a simplex is the
alternating sum of its values on the faces of this simplex that do not lie in `∂₁M`. -/
def simplicialCochains : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℝ (Face (relativeFaces P T) q → ℝ))
    (fun q => ModuleCat.ofHom ((constCoboundary (relativeFaces P T) ℝ (q + 1) q).submatrix
      (Equiv.prodUnique _ _).symm (Equiv.prodUnique _ _).symm).mulVecLin) fun q => by
      rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, Matrix.submatrix_mul_equiv,
        constCoboundary_mul_constCoboundary_relativeFaces]
      ext
      simp

/-- The basis of the simplicial cochains of degree `q` that is dual to the simplices. -/
def simplexBasis (q : ℕ) :
    Module.Basis (Face (relativeFaces P T) q) ℝ ((simplicialCochains P T).X q) :=
  Pi.basisFun ℝ _

/-- The simplicial cochains in the coordinates of the torsion. -/
def cochainBasis (q : ℕ) :
    Module.Basis (Face (relativeFaces P T) q × Fin 1) ℝ ((simplicialCochains P T).X q) :=
  (simplexBasis P T q).reindex (Equiv.prodUnique _ _).symm

variable {P T}

theorem cochainBasis_equivFun {q : ℕ} (x : (simplicialCochains P T).X q)
    (a : Face (relativeFaces P T) q × Fin 1) :
    (cochainBasis P T q).equivFun x a = (x : Face (relativeFaces P T) q → ℝ) a.1 := by
  rw [cochainBasis, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply]
  rfl

/-- The coboundary in coordinates. -/
theorem cochainBasis_equivFun_d (q : ℕ) (x : (simplicialCochains P T).X q) :
    (cochainBasis P T (q + 1)).equivFun ((simplicialCochains P T).d q (q + 1) x) =
      coboundary (relativeFaces P T) (fun _ _ => 1) (q + 1) q *ᵥ
        (cochainBasis P T q).equivFun x := by
  have hd : (simplicialCochains P T).d q (q + 1) =
      ModuleCat.ofHom ((constCoboundary (relativeFaces P T) ℝ (q + 1) q).submatrix
        (Equiv.prodUnique _ _).symm (Equiv.prodUnique _ _).symm).mulVecLin := by
    simp [simplicialCochains]
  funext a
  rw [cochainBasis_equivFun, hd]
  change ∑ b, constCoboundary (relativeFaces P T) ℝ (q + 1) q (a.1, default) (b, default) *
    (x : Face (relativeFaces P T) q → ℝ) b = ∑ b, _ * _
  refine (Fintype.sum_equiv (Equiv.prodUnique _ _) _ _ fun b => ?_).symm
  rw [cochainBasis_equivFun]
  obtain ⟨a, i⟩ := a
  obtain ⟨b, j⟩ := b
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rfl

section Comparison

variable (hT : T.IsOfClass (𝓡∂ (n + 1)) 1) (hcov : ∀ x ∈ P.incl '' P.aPart,
  ∃ s ∈ faces T, x ∈ T.simplex s ∧ T.simplex s ⊆ P.incl '' P.aPart)

include hT hcov

/-- **Integration over the simplices is an isomorphism on cohomology.** -/
theorem exists_linearEquiv_homology :
    ∃ Φ : ∀ q, P.cohomologyA q ≃ₗ[ℝ] (simplicialCochains P T).homology q,
      ∀ q (α : P.closedA q), ∃ z : (simplicialCochains P T).cycles q,
        (simplicialCochains P T).homologyπ q z = Φ q (P.classA q α) ∧
          ∀ a, (cochainBasis P T q).equivFun ((simplicialCochains P T).iCycles q z) a =
            facePeriod T α.1.1 a.1.1 := by
  have := P.finiteDimensional_cohomologyA
  obtain ⟨Z, hZ, hdet, hper⟩ :=
    exists_harmonic_periods hcov fun q => Module.finBasis ℝ (P.cohomologyA q)
  have hD := equivFun_d_eq_coboundary_mulVec (cochainBasis_equivFun_d (P := P) (T := T))
  have hζ : ∀ q j, ∃ ζ : (simplicialCochains P T).cycles q, (cochainBasis P T q).equivFun
      ((simplicialCochains P T).iCycles q ζ) = fun i => Z q i j := fun q j => by
    obtain ⟨ζ, hζ⟩ := Torsion.exists_cocycle_of_d_eq_zero (simplicialCochains P T)
      (x := (cochainBasis P T q).equivFun.symm fun i => Z q i j)
      ((cochainBasis P T (q + 1)).equivFun.injective (by
        rw [hD, LinearEquiv.apply_symm_apply, map_zero]
        funext i
        exact congrFun (congrFun (hZ q (q + 1)).1 i) j))
    exact ⟨ζ, by rw [hζ, LinearEquiv.apply_symm_apply]⟩
  choose ζ hζ using hζ
  choose b hb using fun q =>
    Torsion.exists_basis_homology_of_harmonic hD hζ (hZ q (q - 1)).2 (hdet q).1 (hdet q).2
  refine ⟨fun q => (Module.finBasis ℝ (P.cohomologyA q)).equiv (b q) (Equiv.refl _),
    fun q α => ?_⟩
  set B := Module.finBasis ℝ (P.cohomologyA q)
  set e := B.equivFun (P.classA q α)
  have he : P.classA q α = ∑ j, e j • B j := (B.sum_equivFun _).symm
  obtain ⟨c, hc⟩ := exists_eq_facePeriod_add hcov (periodsAgree hT) α (w := Z q *ᵥ e) fun a ha => by
    rw [he, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => congrArg (e j * ·) ((hper q j a ha).trans
      (congrArg _ (Module.Basis.map_apply B _ j))))
    simp only [Finsupp.sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
  refine ⟨∑ j, e j • ζ q j - (simplicialCochains P T).toCycles (q - 1) q
    ((cochainBasis P T (q - 1)).equivFun.symm c), ?_, fun a => ?_⟩
  · rw [map_sub, show (simplicialCochains P T).homologyπ q
        ((simplicialCochains P T).toCycles _ q _) = 0
      from ConcreteCategory.congr_hom ((simplicialCochains P T).toCycles_comp_homologyπ _ q) _,
      sub_zero, he, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, ← hb, Module.Basis.equiv_apply, Equiv.refl_apply]
  · rw [map_sub, map_sub, Torsion.equivFun_iCycles_sum hζ,
      show (simplicialCochains P T).iCycles q ((simplicialCochains P T).toCycles (q - 1) q _) = _
      from ConcreteCategory.congr_hom ((simplicialCochains P T).toCycles_i _ q) _, hD,
      LinearEquiv.apply_symm_apply, Pi.sub_apply, hc]
    exact add_sub_cancel_right _ _

/-- **The relative torsion is Milnor's torsion.**  Let `K` be a triangulation of class `C¹` of `M`
in which `∂₁M` is a union `K₁` of simplices.  There is an isomorphism `Φ` from `H(M, ∂₁M)` onto the
cohomology of `C*(K, K₁; ℝ)` that takes the class of a closed form to the class of its integrals
over the simplices.  A number is the relative torsion of `M` in bases `h` of `H(M, ∂₁M)` exactly
when it is Milnor's torsion of `C*(K, K₁; ℝ)` in the bases `Φ h` of the cohomology and the bases of
the cochains that are dual to the simplices. -/
theorem exists_deRham_isRelativeTorsion_iff :
    ∃ Φ : ∀ q, P.cohomologyA q ≃ₗ[ℝ] (simplicialCochains P T).homology q,
      (∀ q (α : P.closedA q), ∃ z : (simplicialCochains P T).cycles q,
        (simplicialCochains P T).homologyπ q z = Φ q (P.classA q α) ∧
          ∀ s, (simplexBasis P T q).equivFun ((simplicialCochains P T).iCycles q z) s =
            facePeriod T α.1.1 s.1) ∧
      ∀ {k : ℕ → ℕ} (h : ∀ q, Module.Basis (Fin (k q)) ℝ (P.cohomologyA q)) (t : ℝ),
        IsRelativeTorsion P h t ↔ Torsion.IsMilnorTorsion (simplicialCochains P T)
          (simplexBasis P T) (fun q => (h q).map (Φ q)) t := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_homology hT hcov
  refine ⟨Φ, fun q α => (hΦ q α).imp fun z hz => ⟨hz.1, fun s => hz.2 (s, 0)⟩, fun {k} h t => ?_⟩
  have hd := cochainBasis_equivFun_d (P := P) (T := T)
  obtain ⟨Z, ζ, h1, h2, h3, h4⟩ := exists_harmonic_cocycles hd fun q => (h q).map (Φ q)
  have hR : IsRelativeTorsion P h (value (relativeFaces P T) (fun _ _ => 1) Z) := by
    refine ⟨T, Z, hT, hcov, fun q => ⟨fun m => h3 q m, fun j => ?_⟩, h4, rfl⟩
    obtain ⟨α, hα⟩ := Submodule.mkQ_surjective _ (h q j)
    obtain ⟨z, hz, hz'⟩ := hΦ q α
    obtain ⟨w, hw⟩ := (Torsion.cohomologyπ_eq_zero_iff _ q (ζ q j - z)).1 (by
      rw [map_sub, h1, hz, sub_eq_zero]
      exact ((h q).map_apply _ j).trans (congrArg _ hα.symm))
    refine ⟨α, hα, (cochainBasis P T (q - 1)).equivFun w, fun a => ?_⟩
    rw [map_sub] at hw
    have h5 := congrFun (congrArg (cochainBasis P T q).equivFun hw) a
    rw [map_sub, h2, equivFun_d_eq_coboundary_mulVec hd, Pi.sub_apply, hz'] at h5
    exact eq_add_of_sub_eq' h5.symm
  rw [← Torsion.isMilnorTorsion_reindex fun q => (Equiv.prodUnique _ (Fin 1)).symm]
  exact Iff.trans ⟨fun h5 => h5.unique hR, fun h5 => h5 ▸ hR⟩
    (isMilnorTorsion_iff_eq_value hd h1 h2 (fun q => (h3 q (q - 1)).2) t).symm

end Comparison

end BVBFV
