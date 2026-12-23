/-
One chart of `GL_n / G` over which the functions have a total integral.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Galois
import Canon.Lemmas.AffineGroup.Cohomological.Retraction
import Mathlib.RingTheory.Localization.InvSubmonoid

/-!
# A chart with a total integral

Let `G ⊆ GL_n` be a closed subgroup with functions `H`.  On the locus where a minor of the
translates of its equations is invertible, the ratios of minors generate invariant functions
`B`, two points with equal ratios differ by a point of `G`, and after inverting one function of
`B` there is a `B`-linear retraction.  Together these give a total integral on a localisation of
the coordinate ring of `GL_n` at a semi-invariant.

## Main results

* `AffineGroup.exists_semiInvariant_totalIntegral`: the chart.
-/

noncomputable section

open TensorProduct Coalgebra MvPolynomial

namespace AffineGroup

variable (d : ℕ) (k : Type*) [Field k]

/-- The coordinate ring of `GL_d` is a domain. -/
theorem isDomain_glCoord : IsDomain (GLCoord d k) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
    (show Matrix.genDet (Fin d) k ≠ 0 from Matrix.det_mvPolynomialX_ne_zero _ _))

/-- The coordinate ring of `GL_d` is finitely generated. -/
theorem finiteType_glCoord : Algebra.FiniteType k (GLCoord d k) :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin d × Fin d) k))
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (Matrix.genDet (Fin d) k)) _)

variable {d k} {H : Type*} [CommRing H] [HopfAlgebra k H] {c : Fin d → Fin d → H}
  (hc : FDComod.IsComatrix (k := k) c)

include hc in
/-- A chart of the orbit space over which the functions have a total integral. -/
theorem exists_semiInvariant_totalIntegral
    (htop : Algebra.adjoin k (Set.range fun p : Fin d × Fin d ↦ c p.1 p.2) = ⊤) :
    ∃ (q : GLCoord d k) (_ : q ≠ 0) (hq : (coordComodule hc).IsSemiInvariant q)
      (φ : H →ₗ[k] Localization.Away q),
        ((isAlgebraCoaction_coordComodule hc).away (Localization.Away q) q hq).IsTotalIntegral
          φ := by
  classical
  obtain ⟨m, b, γ, hli, hγc, hγ, hspan⟩ := exists_stable_equations hc
  obtain ⟨L, hf0⟩ := exists_minor_ne_zero hli
  set f := (translateMinor L b).det with hf
  have hfsemi := isSemiInvariant_det_translateMinor hc hγc hγ L
  have := isDomain_glCoord d k
  have := finiteType_glCoord d k
  have hcoord := isAlgebraCoaction_coordComodule hc
  obtain ⟨A, _, _, _, _, _⟩ : ∃ (A : Type _) (_ : CommRing A) (_ : Algebra (GLCoord d k) A)
      (_ : Algebra k A) (_ : IsScalarTower k (GLCoord d k) A), IsLocalization.Away f A :=
    ⟨Localization.Away f, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k (GLCoord d k))
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers f) _)
  have hPA := hcoord.isAlgebraCoaction_away A f hfsemi
  set PA := hcoord.away A f hfsemi
  let α : GLCoord d k →ₐ[k] A := IsScalarTower.toAlgHom k _ A
  have hαδ : ∀ a, PA.coact (α a) = Algebra.TensorProduct.map α (AlgHom.id k H) (coordCoact hc a) :=
    hcoord.away_coact_algebraMap A f hfsemi
  have hL : IsUnit ((translateMinor L b).map α).det := by
    rw [show ((translateMinor L b).map α).det = α f from (AlgHom.map_det α _).symm]
    exact IsLocalization.Away.algebraMap_isUnit f
  let r : (MvPolynomial (Fin d × Fin d) k →ₗ[k] k) × Fin m → A := fun p ↦
    Matrix.vecMul (fun i ↦ α (translateEntry p.1 (b i))) ((translateMinor L b).map α)⁻¹ p.2
  let B : Subalgebra k A := Algebra.adjoin k (Set.range r)
  have hB : ∀ a ∈ B, PA.coact a = a ⊗ₜ 1 := by
    intro a ha
    have hle : B ≤ hPA.invariantSubalgebra := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨⟨ℓ, j⟩, rfl⟩
      change hPA.algHom (r (ℓ, j)) = r (ℓ, j) ⊗ₜ[k] (1 : H)
      refine map_vecMul_nonsingInv hPA.algHom.toRingHom
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H).toRingHom hL
        ((Matrix.of γ).map (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H)) ?_ ?_ j
      · ext i l
        simp [Matrix.mul_apply, hαδ, translateMinor, coordCoact_translateEntry hc hγ]
      · funext l
        simp [Matrix.vecMul, dotProduct, hαδ, coordCoact_translateEntry hc hγ]
    exact hle ha
  have hrB : ∀ ℓ j, r (ℓ, j) ∈ B := fun ℓ j ↦ Algebra.subset_adjoin ⟨(ℓ, j), rfl⟩
  obtain ⟨θ, hθ⟩ := exists_translationHom hc α B htop hspan L hL hrB hPA hαδ
  have : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
  obtain ⟨g, hg, ε, hε⟩ := Algebra.exists_linearMap_away_map_one B A Subtype.val_injective
  obtain ⟨e, num, hnum⟩ := IsLocalization.Away.surj f (g : A)
  have hαinj : Function.Injective α :=
    IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have hnum0 : num ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hnum
    rcases hnum with h | h
    · exact hg (Subtype.ext h)
    · exact ((IsLocalization.Away.algebraMap_isUnit (S := A) f).pow e).ne_zero h
  have hnum' : α num = (g : A) * α f ^ e := hnum.symm
  have hnumsemi : (coordComodule hc).IsSemiInvariant num := by
    obtain ⟨u, hu, hfu⟩ := hfsemi
    refine ⟨u ^ e, hu.pow e, ?_⟩
    apply Module.Flat.rTensor_preserves_injective_linearMap α.toLinearMap hαinj
    change Algebra.TensorProduct.map α (AlgHom.id k H) (coordCoact hc num) =
      Algebra.TensorProduct.map α (AlgHom.id k H) (num ⊗ₜ _)
    rw [← hαδ, hnum', hPA.coact_mul, hB _ g.2, ← hPA.algHom_apply, map_pow, hPA.algHom_apply,
      hαδ, ← coordComodule_coact hc, hfu, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hnum']
  have hqsemi := hcoord.isSemiInvariant_mul hfsemi hnumsemi
  refine ⟨f * num, mul_ne_zero hf0 hnum0, hqsemi, ?_⟩
  set q := f * num
  suffices h : ∀ (Aq : Type _) [CommRing Aq] [Algebra (GLCoord d k) Aq] [Algebra k Aq]
      [IsScalarTower k (GLCoord d k) Aq] [IsLocalization.Away q Aq],
      ∃ φ : H →ₗ[k] Aq, (hcoord.away Aq q hqsemi).IsTotalIntegral φ from h _
  intro Aq _ _ _ _ _
  have hPq := hcoord.isAlgebraCoaction_away Aq q hqsemi
  have hqu : IsUnit (algebraMap (GLCoord d k) Aq q) := IsLocalization.Away.algebraMap_isUnit q
  have hfu : IsUnit (algebraMap (GLCoord d k) Aq f) :=
    isUnit_of_mul_isUnit_left (map_mul (algebraMap (GLCoord d k) Aq) f num ▸ hqu)
  have hnu : IsUnit (algebraMap (GLCoord d k) Aq num) :=
    isUnit_of_mul_isUnit_right (map_mul (algebraMap (GLCoord d k) Aq) f num ▸ hqu)
  let ω : A →ₐ[k] Aq :=
    IsLocalization.Away.liftAlgHom f (f := IsScalarTower.toAlgHom k (GLCoord d k) Aq) hfu
  have hωα : ω.comp α = IsScalarTower.toAlgHom k (GLCoord d k) Aq := AlgHom.ext fun a ↦ by
    exact IsLocalization.Away.lift_eq (S := A) f hfu a
  have hωeq : PA.IsEquivariant (hcoord.away Aq q hqsemi) ω.toLinearMap := by
    refine hcoord.isEquivariant_away_of_comp A f hfsemi hPq ?_
    rw [hωα]
    exact hcoord.isEquivariant_algebraMap_away Aq q hqsemi
  have hgu : IsUnit (ω (g : A)) := by
    have h : ω ((g : A) * α f ^ e) = ω (α num) := congrArg ω hnum'.symm
    rw [map_mul, ← AlgHom.comp_apply ω α num, hωα] at h
    exact isUnit_of_mul_isUnit_left (y := ω (α f ^ e)) (h ▸ hnu)
  exact hPA.exists_isTotalIntegral_of_retraction B hB θ hθ ε hε hPq ω hωeq hgu

end AffineGroup
