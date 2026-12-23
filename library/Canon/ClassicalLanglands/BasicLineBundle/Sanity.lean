import Canon.ClassicalLanglands.BasicLineBundle
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearKilling
import Canon.Lemmas.Checks.Cases.HyperellipticCurve
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TrivialRepresentation
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.FaithfulComodule
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Supplements.BasicLineBundle.DeterminantRoot
import Canon.Lemmas.Supplements.BasicLineBundle.GenusOne
import Canon.Lemmas.Supplements.BasicLineBundle.NormalisedForm
import Canon.Lemmas.Supplements.BasicLineBundle.UnitaryGroup
import Canon.Lemmas.KTheory.SU2Torus
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpAnnihilator
import Canon.Lemmas.FurtherNotions.NormalisedForm
import Canon.Lemmas.FurtherProofs.BundleQuotient.Doubling
import Canon.Lemmas.FurtherProofs.VerlindeGroup.LineBundle
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lie.CompactForm.Sanity
import Canon.StatementNotions.AmpleGeneratorProduct.Sanity
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for trace forms and basic line bundles

The trace form of a character is the product of its differentials, it is non-zero for the
tautological character of the multiplicative group, and trace forms are symmetric and invariant.
For `SL_n` that of the tautological representation is `tr (X Y)`, and that of the adjoint
representation is the Killing form, `2 n` times as much.

A basic line bundle is a line bundle. For a group with a simple Lie algebra the basic line bundles
are the ample generators of the group of line bundles, and the group determines the form. There is
only one, and its powers are inverse to the determinants of cohomology of the representations whose
trace forms are the multiples of the form. For a commutative group there is one only if the group is
trivial, the structure sheaf. For `SU(2)` there is one on every complex curve, with the form
`tr (x y)`. It is inverse to the determinant of cohomology of the tautological representation, and
the spaces of sections of its powers have the Verlinde numbers as dimensions. On a curve of genus
one no other power of it is a basic line bundle.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace BasicLineBundleSanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The line of a group-like element. -/
def line (a : H) (ha : IsGroupLikeElem k a) : FDComod.{u, u} k H where
  carrier := k
  coact := (TensorProduct.mk k k H).flip a
  coassoc := by
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, ha.comul_eq_tmul_self]
  counit := by
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.lTensor_tmul, ha.counit_eq_one]

/-- The trace form of a character is the product of the values of its differential. -/
theorem traceForm_line (a : H) (ha : IsGroupLikeElem k a) (ξ η : HopfAlgebra.PointDerivation k H) :
    (line a ha).traceForm ξ η =
      HopfAlgebra.PointDerivation.toForm k H ξ a * HopfAlgebra.PointDerivation.toForm k H η a := by
  have h : ∀ ζ, HopfAlgebra.PointDerivation.differential (line a ha) ζ =
      (HopfAlgebra.PointDerivation.toForm k H ζ a • LinearMap.id : k →ₗ[k] k) := fun ζ => by
    apply LinearMap.ext_ring
    show TensorProduct.rid k k
      ((HopfAlgebra.PointDerivation.toForm k H ζ).lTensor k ((1 : k) ⊗ₜ a)) = _
    simp
    exact (mul_one _).symm
  have h2 : ∀ r s : k,
      LinearMap.trace k k (((r • LinearMap.id) ∘ₗ (s • LinearMap.id)) : k →ₗ[k] k) = r * s :=
    fun r s => by simp [LinearMap.comp_smul, LinearMap.trace_id, mul_comm]
  show LinearMap.trace k k (HopfAlgebra.PointDerivation.differential (line a ha) ξ ∘ₗ
    HopfAlgebra.PointDerivation.differential (line a ha) η) = _
  rw [h, h]
  exact h2 _ _

/-- Trace forms are symmetric. -/
theorem traceForm_comm (V : FDComod.{u, u} k H) (ξ η : HopfAlgebra.PointDerivation k H) :
    V.traceForm ξ η = V.traceForm η ξ := by
  show LinearMap.trace k V (HopfAlgebra.PointDerivation.differential V ξ ∘ₗ
    HopfAlgebra.PointDerivation.differential V η) = LinearMap.trace k V
      (HopfAlgebra.PointDerivation.differential V η ∘ₗ HopfAlgebra.PointDerivation.differential V ξ)
  exact LinearMap.trace_mul_comm k _ _

section SpecialLinear

open HopfAlgebra SpecialLinearFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Trace forms are invariant under the bracket. -/
theorem traceForm_lie (V : FDComod.{u, u} k H) (ξ η ζ : PointDerivation k H) :
    V.traceForm ⁅ξ, η⁆ ζ = V.traceForm ξ ⁅η, ζ⁆ :=
  letI := LieRingModule.compLieHom V (PointDerivation.differential V)
  letI := LieModule.compLieHom V (PointDerivation.differential V)
  LieModule.traceForm_apply_lie_apply k (PointDerivation k H) V ξ η ζ

/-- Trace forms are invariant under the adjoint action of the points of the group. -/
theorem traceForm_lieAdjointRepresentation (V : FDComod.{u, u} k H) (g : WithConv (H →ₐ[k] k))
    (ξ η : PointDerivation k H) :
    V.traceForm (lieAdjointRepresentation k H g ξ) (lieAdjointRepresentation k H g η) =
      V.traceForm ξ η :=
  HopfAlgebra.traceForm_lieAdjointRepresentation V g ξ η

/-- The trace form of the adjoint representation is the Killing form. -/
theorem traceForm_adjointComodule [Algebra.FiniteType k H] :
    (adjointComodule k H).traceForm = killingForm k (PointDerivation k H) := by
  have h (ξ : PointDerivation k H) :
      PointDerivation.differential (adjointComodule k H) ξ = LieAlgebra.ad k _ ξ :=
    LinearMap.ext fun η => lieAction_adjointComodule ξ η
  refine LinearMap.ext₂ fun ξ η => ?_
  exact congrArg (LinearMap.trace k (PointDerivation k H)) (congrArg₂ (· ∘ₗ ·) (h ξ) (h η))

/-- The differential of the representation with matrix `c` is given by the derivatives of `c`. -/
theorem differential_ofMatrix {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (ζ : PointDerivation k H) : PointDerivation.differential (FDComod.ofMatrix c hc) ζ =
      Matrix.toLin' (Matrix.of fun i j => PointDerivation.toForm k H ζ (c i j)) := by
  refine (Pi.basisFun k (Fin n)).ext fun j => ?_
  rw [PointDerivation.differential_apply, Pi.basisFun_apply, FDComod.ofMatrix_coact_single]
  ext i
  simp [Pi.single_apply, Matrix.mulVec_single]

/-- The trace form of the representation with matrix `c` is the trace of the product of the
derivatives of `c`. -/
theorem traceForm_ofMatrix {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (ξ η : PointDerivation k H) : (FDComod.ofMatrix c hc).traceForm ξ η =
      ((Matrix.of fun i j => PointDerivation.toForm k H ξ (c i j)) *
        Matrix.of fun i j => PointDerivation.toForm k H η (c i j)).trace := by
  change LinearMap.trace k (Fin n → k) (PointDerivation.differential (FDComod.ofMatrix c hc) ξ ∘ₗ
    PointDerivation.differential (FDComod.ofMatrix c hc) η) = _
  rw [differential_ofMatrix, differential_ofMatrix, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]

/-- The matrix of functions of the tautological representation of the special linear group. -/
theorem isComatrix_entry (n : ℕ) : FDComod.IsComatrix (k := ℂ) (entry ℂ n) :=
  ⟨comulAlg_entry ℂ n, counitAlg_entry ℂ n⟩

/-- The tautological representation of the special linear group. -/
def tautological (n : ℕ) : FDComod.{0, 0} ℂ (SpecialLinearFunctions ℂ n) :=
  FDComod.ofMatrix (entry ℂ n) (isComatrix_entry n)

/-- The trace form of the tautological representation of `SL_n` is `tr (X Y)`. -/
theorem traceForm_tautological {n : ℕ} (ξ η : PointDerivation ℂ (SpecialLinearFunctions ℂ n)) :
    (tautological n).traceForm ξ η = (tangentMatrix ξ * tangentMatrix η).trace :=
  traceForm_ofMatrix (isComatrix_entry n) ξ η

/-- The trace form of the adjoint representation of `SL_n` is `2 n` times that of the tautological
representation. -/
theorem traceForm_adjointComodule_specialLinear (n : ℕ) :
    (adjointComodule ℂ (SpecialLinearFunctions ℂ n)).traceForm =
      (2 * n) • (tautological n).traceForm := by
  refine LinearMap.ext₂ fun ξ η => ?_
  rw [traceForm_adjointComodule, LinearMap.smul_apply, LinearMap.smul_apply,
    traceForm_tautological, nsmul_eq_mul]
  push_cast
  exact ComplexAlgebraicGroup.SpecialLinearLie.killingForm_apply ξ η

/-- On the standard basis `e`, `f`, `h` of the Lie algebra of `SL_2` the trace form of the
tautological representation is `2` at `(h, h)` and `1` at `(e, f)`, and zero at `(e, e)` and
`(h, e)`. -/
theorem exists_traceForm_tautological_two :
    ∃ e f h : PointDerivation ℂ (SpecialLinearFunctions ℂ 2), ⁅e, f⁆ = h ∧
      (tautological 2).traceForm h h = 2 ∧ (tautological 2).traceForm e f = 1 ∧
      (tautological 2).traceForm e e = 0 ∧ (tautological 2).traceForm h e = 0 := by
  obtain ⟨e, he⟩ := exists_tangent (k := ℂ) (M := !![0, 1; 0, 0]) (by simp)
  obtain ⟨f, hf⟩ := exists_tangent (k := ℂ) (M := !![0, 0; 1, 0]) (by simp)
  obtain ⟨h, hh⟩ := exists_tangent (k := ℂ) (M := !![1, 0; 0, -1]) (by simp)
  refine ⟨e, f, h, tangentMatrix_injective ?_, ?_, ?_, ?_, ?_⟩
  · rw [tangentMatrix_lie, he, hf, hh]
    simp
  all_goals
    rw [traceForm_tautological]
    simp only [he, hf, hh]
    norm_num [Matrix.trace_fin_two]

end SpecialLinear

/-- The functions on the multiplicative group. -/
abbrev Laurent : Type := AddMonoidAlgebra ℚ ℤ

/-- The derivative at one. -/
def derivative : HopfAlgebra.PointDerivation ℚ Laurent :=
  HopfAlgebra.PointDerivation.mk
    ((Finsupp.linearCombination ℚ fun n : ℤ => (n : ℚ)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)
    fun a b => by
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
      | single m c =>
        induction b using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
        | single n d =>
          rw [AddMonoidAlgebra.single_mul_single]
          simp [-LaurentPolynomial.single_eq_C_mul_T, -Finsupp.single_mul]
          ring

theorem derivative_single (n : ℤ) :
    HopfAlgebra.PointDerivation.toForm ℚ Laurent derivative (AddMonoidAlgebra.single n 1) = n := by
  simp [derivative, HopfAlgebra.PointDerivation.toForm_mk, -LaurentPolynomial.single_eq_C_mul_T]

/-- The second power of the coordinate is group-like. -/
theorem isGroupLikeElem_weight_two :
    IsGroupLikeElem ℚ (AddMonoidAlgebra.single (2 : ℤ) 1 : Laurent) :=
  ⟨by simp [-LaurentPolynomial.single_eq_C_mul_T],
    by simp [-LaurentPolynomial.single_eq_C_mul_T]⟩

/-- The trace form of the character of weight two of the multiplicative group takes the value
four. -/
theorem traceForm_weight_two :
    (line _ isGroupLikeElem_weight_two).traceForm derivative derivative = 4 := by
  rw [traceForm_line, derivative_single]
  norm_num

section Basic

open MonoidalCategory CartesianMonoidalCategory ClassicalLanglands HopfAlgebra StackModule
  StatementNotions

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {C : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve C.hom] {b : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {L : StackModule
    (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ))))}

/-- A basic line bundle is a line bundle. -/
theorem isLineBundle (hL : Bun.IsBasicLineBundle C b L) : L.IsLineBundle :=
  AmpleGeneratorProductSanity.isLineBundle hL.1

/-- **For a group with a simple Lie algebra** a basic line bundle is an ample generator of the group
of line bundles, and the group is connected. -/
theorem isAmpleGenerator [Algebra.FiniteType ℂ H]
    (hH : LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)) (hL : Bun.IsBasicLineBundle C b L) :
    IsDomain H ∧ IsAmpleGenerator Bun.IsSemistable L :=
  (AmpleGeneratorProductSanity.isProductOfAmpleGenerators_iff_of_isSimple hH).1 hL.1

open Supplements FurtherProofs in
/-- The group determines the form: all basic line bundles for a group, on all curves, go with one
form. -/
theorem form_unique (hL : Bun.IsBasicLineBundle C b L) {C' : Over (Spec (CommRingCat.of ℂ))}
    [IsSmoothProjectiveCurve C'.hom] {b' : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
    {L' : StackModule
      (Bun.toBase (C := C') (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ))))}
    (hL' : Bun.IsBasicLineBundle C' b' L') : b = b' := by
  obtain ⟨-, ⟨T, hT⟩, n, K, ι, _, _, hι⟩ := hL
  obtain ⟨-, ⟨T', hT'⟩, -⟩ := hL'
  have := VerlindeRow.finiteType_of_isComplexification hι
  obtain ⟨_, _, hK⟩ := exists_isSimplyConnectedCompactForm K
  obtain ⟨-, _, -⟩ := CompactFactors.exists_cellDatum_of_isSimplyConnectedCompactForm hK
    (.refl K) hι
  exact eq_of_isLongRootNormalized hT hT'

/-- Without functions other than scalars a group has no tangent vectors. -/
theorem subsingleton_pointDerivation (hH : Function.Surjective (algebraMap ℂ H)) :
    Subsingleton (PointDerivation ℂ H) :=
  ⟨fun ξ η => PointDerivation.ext fun a => by
    obtain ⟨c, rfl⟩ := hH a
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, PointDerivation.toForm_one,
      PointDerivation.toForm_one]⟩

/-- It is the complexification of the trivial group. -/
theorem exists_isComplexification (hH : Function.Surjective (algebraMap ℂ H)) :
    ∃ (n : ℕ) (K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (ι : K →* WithConv (H →ₐ[ℂ] ℂ)),
      CompactSpace K ∧ SimplyConnectedSpace K ∧ IsComplexification ι := by
  let K : Subgroup (Matrix.unitaryGroup (Fin 0) ℂ) := ⊤
  have : Subsingleton K := ⟨fun x y => Subtype.ext (Subtype.ext (Subsingleton.elim _ _))⟩
  let _ : Unique K := ⟨⟨1⟩, fun x => Subsingleton.elim _ _⟩
  have h1 (g : K) (a : H) : ((1 : K →* WithConv (H →ₐ[ℂ] ℂ)) g).ofConv a =
      Coalgebra.counit (R := ℂ) a := rfl
  refine ⟨0, K, 1, inferInstance, inferInstance, ⟨fun a b h => ?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := hH a
    obtain ⟨d, rfl⟩ := hH b
    exact congrArg _ (by simpa [h1] using congrFun h 1)
  · refine Set.Subset.antisymm ?_ fun f _ => ⟨algebraMap ℂ H (f 1), funext fun g => ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨continuous_of_discreteTopology, inferInstance⟩
    · rw [Subsingleton.elim g 1]
      simp

/-- **Commutative groups:** a module on the stack of their bundles is a basic line bundle only if
the group is trivial, and then it is the structure sheaf. -/
theorem isBasicLineBundle_iff_of_isCommMonObj
    [IsCommMonObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ)))] :
    Bun.IsBasicLineBundle C b L ↔
      IsIso (toUnit ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ)))) ∧
      Nonempty (L ≅ const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of ℂ)))) := by
  rw [← AmpleGeneratorProductSanity.isProductOfAmpleGenerators_iff_of_isCommMonObj]
  refine ⟨fun h => h.1, fun h => ?_⟩
  obtain ⟨h₁, -⟩ :=
    (AmpleGeneratorProductSanity.isProductOfAmpleGenerators_iff_of_isCommMonObj L).1 h
  have hH : IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℂ H))) := by
    let u := toUnit ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ)))
    rw [show Spec.map (CommRingCat.ofHom (algebraMap ℂ H)) = u.left ≫ 𝟙 _ from (Over.w u).symm]
    exact IsIso.comp_isIso' (inferInstanceAs (IsIso ((Over.forget _).map u))) inferInstance
  replace hH : Function.Surjective (algebraMap ℂ H) := (isIso_SpecMap_iff.1 hH).2
  have := subsingleton_pointDerivation hH
  exact ⟨h, ⟨⊤, inferInstance, inferInstance, ⟨fun x y => by simp [Subsingleton.elim x y]⟩,
    fun x y z => by simp [Subsingleton.elim y 0], fun I hI => (hI.non_abelian ⟨fun x y =>
      Subsingleton.elim _ _⟩).elim⟩, exists_isComplexification hH⟩

end Basic

section SpecialUnitary

open ClassicalLanglands HopfAlgebra KTheory KTheory.ConjugationTwisting KTheory.SU2Torus LieAlgebra
  LieAlgebra.IsKilling QuantumGroup.CartanDatum Sl2Chevalley SpecialLinear
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `SU(2)` as a group of unitary matrices. -/
def unitaryEquiv : Matrix.specialUnitaryGroup (Fin 2) ℂ ≃ₜ* su where
  toFun g := ⟨⟨g.1, g.2.1⟩, g.2.2⟩
  invFun u := ⟨u.1.1, u.1.2, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A complexification of a group is one of every isomorphic group. -/
theorem isComplexification_comp {K K' A : Type} [Group K] [TopologicalSpace K] [Group K']
    [TopologicalSpace K'] [CommRing A] [HopfAlgebra ℂ A] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)}
    (hι : IsComplexification ι) (e : K' ≃ₜ* K) :
    IsComplexification (ι.comp (e : K' →* K)) := by
  refine ⟨fun f f' h => hι.injective (funext fun g => ?_), Set.ext fun u => ⟨?_, fun hu => ?_⟩⟩
  · have h1 : (ι (e (e.symm g))).ofConv f = (ι (e (e.symm g))).ofConv f' := congrFun h (e.symm g)
    rwa [e.apply_symm_apply] at h1
  · rintro ⟨a, rfl⟩
    exact FurtherProofs.CompactFactors.isRepresentativeFunction_comp
      (hι.range_eq.subset ⟨a, rfl⟩) (q := (e : K' →* K)) e.continuous
  · obtain ⟨a, ha⟩ := hι.range_eq.superset
      (FurtherProofs.CompactFactors.isRepresentativeFunction_comp hu (q := (e.symm : K →* K'))
        e.symm.continuous)
    exact ⟨a, funext fun k => (congrFun ha (e k)).trans (congrArg u (e.symm_apply_apply k))⟩

/-- **For `SU(2)`** every complex curve has one basic line bundle, up to isomorphism. The basic form
is `tr (x y)` on `sl₂`, and on a curve of genus `g` the spaces of sections of the powers have the
Verlinde numbers as dimensions. -/
theorem exists_isBasicLineBundle_su (X : Over (Spec (CommRingCat.of ℂ)))
    [IsSmoothProjectiveCurve X.hom] :
    ∃ g : ℕ, Surface.IsOfType (analyticPoints X) g 0 0 ∧
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℂ A) (_ : Algebra.FiniteType ℂ A)
      (ι : Matrix.specialUnitaryGroup (Fin 2) ℂ →* WithConv (A →ₐ[ℂ] ℂ))
      (η : sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ PointDerivation ℂ A)
      (b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)) (L : StackModule (Bun.toBase (C := X)
        (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))),
      IsComplexification ι ∧ (∀ x y, b (η x) (η y) = (x.1 * y.1).trace) ∧
      Bun.IsBasicLineBundle X b L ∧ (∀ L', Bun.IsBasicLineBundle X b L' → Nonempty (L' ≅ L)) ∧
      ∀ h, (Module.finrank Γ(Spec (CommRingCat.of ℂ), ⊤) (L.tensorPow h).sections : ℂ) =
        Verlinde.number (typeA 1) h g := by
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType
    (CurveField.Complex.Surface (StackVerlinde.Bridge.RationalFunctions X))
  have hg' := hg.of_homeomorph (StackVerlinde.Bridge.surfaceHomeo X)
  have hG : IsSimplyConnectedCompactForm (matrixSubmonoid su) SU2Torus.incl := by
    rw [matrixSubmonoid_su]
    exact CompactFormSanity.isSimplyConnectedCompactForm_specialUnitaryGroup_two
  have : CompactSpace su := isCompact_iff_compactSpace.1 <|
    Topology.IsInducing.subtypeVal.isCompact_iff.2 hG.isCompact
  let e : (Σ _ : Unit, Fin 1) ≃ ↥base.support :=
    (Equiv.sigmaCongrLeft (β := fun _ : Fin 1 => Fin 1) (Equiv.equivPUnit (Fin 1)).symm).trans
      numbering
  have he : IsFactorDecomposition (cartan ℂ) base (fun _ : Unit => typeA 1) e :=
    ⟨fun _ => typeA1_isFiniteType_and_isIndecomposable.1,
      fun _ => typeA1_isFiniteType_and_isIndecomposable.2, fun _ i i' => by
        rw [Subsingleton.elim i' i, RootPairing.pairing_same, Verlinde.TypeA1.cartan_apply]
        norm_num, fun j j' _ _ h => (h (Subsingleton.elim j j')).elim⟩
  obtain ⟨A, _, _, _, ι, η, b, hι, hb, -, L, hL, hL', -, h⟩ :=
    FurtherProofs.VerlindeRow.exists_ampleLineBundle su _ SU2Torus.incl hG (cartan ℂ) base 1
      (typeA 1) e he (fun a ha => by
        obtain ⟨x, hx⟩ := numbering.surjective ⟨a, ha⟩
        have h := coroot_mem_su x
        rwa [hx] at h) g _ hg' X ⟨Homeomorph.refl _⟩
  exact ⟨g, hg', A, _, _, ‹_›, _, η, b, L, isComplexification_comp hι unitaryEquiv,
    LinearMap.congr_fun₂
    (FurtherProofs.CompactFactors.eq_of_isLongRootNormalized hb
      FurtherNotions.isLongRootNormalized_traceForm), hL, hL', fun n => (h n).2⟩

end SpecialUnitary

end BasicLineBundleSanity

namespace Supplements.BasicLineBundle

open BasicLineBundleSanity ClassicalLanglands HopfAlgebra StackModule StatementNotions

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {C : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve C.hom] {b : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {L : StackModule
    (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ))))}

/-- **For a simple simply connected group** the basic line bundles are the ample generators of the
group of line bundles. The compact group may be any one with a faithful unitary representation. -/
theorem isBasicLineBundle_iff_isAmpleGenerator {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [SimplyConnectedSpace K] {n : ℕ} {ρ : K →* Matrix.unitaryGroup (Fin n) ℂ}
    (hρ : Continuous ρ) (hρ' : Function.Injective ρ) {ι : K →* WithConv (H →ₐ[ℂ] ℂ)}
    (hι : IsComplexification ι) (hH : LieAlgebra.IsSimple ℂ (PointDerivation ℂ H))
    {T : LieSubalgebra ℂ (PointDerivation ℂ H)} (hT : T.IsLongRootNormalized b) :
    Bun.IsBasicLineBundle C b L ↔ IsAmpleGenerator Bun.IsSemistable L := by
  obtain ⟨K', κ, _, _, hκ⟩ := exists_unitarySubgroup hρ hρ' hι
  have := FurtherProofs.VerlindeRow.finiteType_of_isComplexification hκ
  have := FurtherProofs.CompactFactors.isDomain_of_isComplexification hκ
  have h := AmpleGeneratorProductSanity.isProductOfAmpleGenerators_iff_of_isSimple (L := L) hH
  exact ⟨fun hL => (h.1 hL.1).2,
    fun hL => ⟨h.2 ⟨this, hL⟩, ⟨T, hT⟩, n, K', κ, inferInstance, inferInstance, hκ⟩⟩

/-- A module that is isomorphic to a basic line bundle is one. -/
theorem of_iso (hL : Bun.IsBasicLineBundle C b L) {M : StackModule
    (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ))))}
    (i : M ≅ L) : Bun.IsBasicLineBundle C b M := by
  obtain ⟨⟨r, A, _, _, _, p, _, N, hp, hN, ⟨e⟩⟩, h⟩ := hL
  exact ⟨⟨r, A, _, _, _, p, _, N, hp, hN, ⟨i ≪≫ e⟩⟩, h⟩

/-- **Uniqueness:** a module is a basic line bundle as soon as it is isomorphic to one, and only
then. -/
theorem isBasicLineBundle_iff_nonempty_iso (hL : Bun.IsBasicLineBundle C b L) {M : StackModule
    (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ))))} :
    Bun.IsBasicLineBundle C b M ↔ Nonempty (M ≅ L) :=
  ⟨fun hM => nonempty_iso_of_isBasicLineBundle hM hL, fun ⟨i⟩ => of_iso hL i⟩

/-- **Determinant bundles are powers of the basic line bundle**: if the trace form of a
representation is `m` times the basic form, then the power `O(m)` of the basic line bundle `O(1)` is
inverse to the normalised determinant of cohomology of the representation. -/
theorem nonempty_tensorPow_tensor_normalisedDet_iso (hL : Bun.IsBasicLineBundle C b L)
    {V : FDComod.{0, 0} ℂ H} {m : ℕ} (hV : V.traceForm = m • b) :
    Nonempty ((L.tensorPow m).tensor
        (Bun.normalisedDet V (Scheme.Modules.structureModule C.left)) ≅
      const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of ℂ)))) :=
  (isDeterminantRoot_of_isBasicLineBundle hL).2 V m hV

open QuantumGroup.CartanDatum in
/-- **Powers of a basic line bundle:** on a curve of genus one, and for `SU(2)`, the power `O(h)` of
the basic line bundle `O(1)` is a basic line bundle only for `h = 1`. -/
theorem exists_isBasicLineBundle_tensorPow_iff : ∃ (X : Over (Spec (CommRingCat.of ℂ)))
    (_ : IsSmoothProjectiveCurve X.hom) (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℂ A)
    (ι : Matrix.specialUnitaryGroup (Fin 2) ℂ →* WithConv (A →ₐ[ℂ] ℂ))
    (b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)) (L : StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))),
      Surface.IsOfType (analyticPoints X) 1 0 0 ∧ IsComplexification ι ∧
      ∀ h, Bun.IsBasicLineBundle X b (L.tensorPow h) ↔ h = 1 := by
  obtain ⟨X, hX, ⟨e⟩⟩ := Checks.HyperellipticCurve.exists_isSmoothProjectiveCurve
    (FloerAnalysis.Diag.Hyperelliptic.isOfType 1)
  obtain ⟨g, hg, A, _, _, _, ι, η, b, L, hι, -, hL, huniq, hs⟩ := exists_isBasicLineBundle_su X
  obtain rfl : g = 1 := (hg.of_homeomorph e).genus_unique
    (FloerAnalysis.Diag.Hyperelliptic.isOfType 1)
  have hL' := isLineBundle hL
  have h1 : Nonempty (L.tensorPow 1 ≅ L) :=
    ((hL'.tensorPow 1).class_eq_iff hL').1 (by rw [hL'.class_tensorPow, pow_one])
  refine ⟨X, hX, A, _, _, ι, b, L, hg, hι, fun h => ⟨fun h' => ?_, ?_⟩⟩
  · obtain ⟨f⟩ := StackModule.nonempty_sections_equiv ((huniq _ h').some ≪≫ h1.some.symm)
    have h₁ := (hs h).symm.trans ((congrArg Nat.cast f.finrank_eq).trans (hs 1))
    rw [number_genus_one, number_genus_one] at h₁
    exact_mod_cast add_right_cancel h₁
  · rintro rfl
    exact of_iso hL h1.some

section SpecialUnitary

open LieAlgebra LieAlgebra.IsKilling LieAlgebra.Sl2Chevalley LieAlgebra.SpecialLinear
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A traceless matrix of size two whose commutator with another one is twice that matrix has square
one. -/
theorem trace_mul_self {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) (hN : N ≠ 0)
    (h : ⁅M, N⁆ = (2 : ℂ) • N) : (M * M).trace = 2 := by
  have hs : M * M = (-M.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.trace_fin_two] at hM
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
    · linear_combination M 0 0 * hM
    · linear_combination M 0 1 * hM
    · linear_combination M 1 0 * hM
    · linear_combination M 1 1 * hM
  rw [Ring.lie_def, sub_eq_iff_eq_add] at h
  have h1 : N * M = -N := by
    have h2 : M * (M * N) = M * M * N := (mul_assoc _ _ _).symm
    rw [h, hs, mul_add, ← mul_assoc, h, add_mul, mul_assoc, hs] at h2
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h] at h2
    have h3 : (4 : ℂ) • (N * M + N) = 0 := by
      rw [← sub_eq_zero.2 h2]
      module
    rw [smul_eq_zero_iff_right (by norm_num)] at h3
    exact eq_neg_of_add_eq_zero_left h3
  have h2 : N * (M * M) = N := by rw [← mul_assoc, h1, neg_mul, h1, neg_neg]
  rw [hs, mul_smul_comm, mul_one] at h2
  have h3 : -M.det = 1 := by
    by_contra h4
    refine hN ((smul_eq_zero_iff_right (sub_ne_zero.2 h4)).1 ?_)
    rw [sub_smul, h2, one_smul, sub_self]
  rw [hs, h3, one_smul, Matrix.trace_one]
  simp

/-- **The tautological representation of `SU(2)`**: the entries of the matrices are functions on the
complexification, and they form a representation with the trace form `tr (x y)`. -/
theorem exists_traceForm_eq {ι : Matrix.specialUnitaryGroup (Fin 2) ℂ →* WithConv (H →ₐ[ℂ] ℂ)}
    (hι : IsComplexification ι) (η : sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ PointDerivation ℂ H) :
    ∃ (c : Fin 2 → Fin 2 → H) (hc : FDComod.IsComatrix (k := ℂ) c),
      (∀ g i j, (ι g).ofConv (c i j) = g.1 i j) ∧
      ∀ x y, (FDComod.ofMatrix c hc).traceForm (η x) (η y) = (x.1 * y.1).trace := by
  let w := Submonoid.inclusion (Matrix.specialUnitaryGroup_le_unitaryGroup (n := Fin 2) (α := ℂ))
  have : CompactSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) := isCompact_iff_compactSpace.1
    CompactFormSanity.isSimplyConnectedCompactForm_specialUnitaryGroup_two.isCompact
  obtain ⟨c₀, hc₀, htop⟩ := BundleQuotient.exists_adjoin_eq_top hι (w := w)
    (continuous_subtype_val.subtype_mk _) (Submonoid.inclusion_injective _)
  let c := c₀ false
  have hval (g) (i j) : (ι g).ofConv (c i j) = g.1 i j := hc₀ g false i j
  have hc : FDComod.IsComatrix (k := ℂ) c := BundleQuotient.isComatrix_of_forall_eq hι
    (ρ := (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype) hval
  refine ⟨c, hc, hval, ?_⟩
  have hinv : Matrix.of (c₀ true) = (Matrix.of c).adjugate := by
    refine Matrix.ext fun i j => hι.injective (funext fun g => (hc₀ g true i j).trans ?_)
    have h1 : (ι g).ofConv.mapMatrix (Matrix.of c) = g.1 := Matrix.ext (hval g)
    have h2 : g.1.adjugate = star g.1 := by
      rw [← Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem g.2.1), Matrix.inv_def,
        show g.1.det = 1 from g.2.2, Ring.inverse_one, one_smul]
    exact (congrFun (congrFun (((ι g).ofConv.map_adjugate _).trans
      ((congrArg _ h1).trans h2)) i) j).symm
  have hadj : Algebra.adjoin ℂ (FDComod.coeffSpan (FDComod.ofMatrix c hc) : Set H) = ⊤ := by
    have hmem (i j) : c i j ∈
        Algebra.adjoin ℂ (FDComod.coeffSpan (FDComod.ofMatrix c hc) : Set H) := by
      refine Algebra.subset_adjoin ?_
      rw [FDComod.coeffSpan_eq_span_of_basis _ (Pi.basisFun ℂ (Fin 2)) c fun j => by
        simpa only [Pi.basisFun_apply] using FDComod.ofMatrix_coact_single c hc j]
      exact Submodule.subset_span ⟨(i, j), rfl⟩
    refine top_le_iff.1 (htop.ge.trans (Algebra.adjoin_le ?_))
    rintro _ ⟨⟨_ | _, i, j⟩, rfl⟩
    · exact hmem i j
    · change c₀ true i j ∈ Algebra.adjoin ℂ _
      rw [show c₀ true i j = _ from congrFun (congrFun hinv i) j, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [hmem]
  let m (ζ : PointDerivation ℂ H) : Matrix (Fin 2) (Fin 2) ℂ :=
    .of fun i j => PointDerivation.toForm ℂ H ζ (c i j)
  have hm (ξ ζ : PointDerivation ℂ H) : m ⁅ξ, ζ⁆ = ⁅m ξ, m ζ⁆ := by
    refine Matrix.toLin'.injective ((differential_ofMatrix hc _).symm.trans
      ((LieHom.map_lie _ ξ ζ).trans ?_))
    rw [differential_ofMatrix hc, differential_ofMatrix hc, Ring.lie_def, Ring.lie_def, map_sub,
      Matrix.toLin'_mul, Matrix.toLin'_mul]
    rfl
  have hm0 {ξ : PointDerivation ℂ H} (h : m ξ = 0) : ξ = 0 :=
    eq_zero_of_action_eq_zero hadj ((differential_ofMatrix hc ξ).trans
      ((congrArg Matrix.toLin' h).trans (map_zero _)))
  have htr (ξ ζ : PointDerivation ℂ H) :
      (FDComod.ofMatrix c hc).traceForm ξ ζ = (m ξ * m ζ).trace := traceForm_ofMatrix hc ξ ζ
  have h2 : (m (η (h ℂ)) * m (η (h ℂ))).trace = 2 := by
    refine trace_mul_self (N := m (η (e ℂ))) ?_ (fun h0 => ?_) ?_
    · rw [← lie_e_f, LieEquiv.map_lie, hm, Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm,
        sub_self]
    · have h1 : e ℂ = 0 := η.injective ((hm0 h0).trans (map_zero η).symm)
      exact h_ne_zero ℂ (by rw [← lie_e_f, h1, zero_lie])
    · rw [← hm, ← LieEquiv.map_lie, lie_h_e, map_smul]
      exact Matrix.ext fun i j => LinearMap.congr_fun (map_smul (PointDerivation.toForm ℂ H) _ _) _
  let B : LinearMap.BilinForm ℂ (sl (Fin 2) ℂ) :=
    (FDComod.ofMatrix c hc).traceForm.compl₁₂ (η : _ →ₗ[ℂ] _) (η : _ →ₗ[ℂ] _)
  have hB : B.lieInvariant (sl (Fin 2) ℂ) := fun x y z => by
    change (FDComod.ofMatrix c hc).traceForm (η ⁅x, y⁆) (η z) =
      -(FDComod.ofMatrix c hc).traceForm (η y) (η ⁅x, z⁆)
    rw [LieEquiv.map_lie, LieEquiv.map_lie, htr, htr, hm, hm, Ring.lie_def, Ring.lie_def, sub_mul,
      mul_sub, Matrix.trace_sub, Matrix.trace_sub, neg_sub, Matrix.mul_assoc (m (η x)),
      Matrix.trace_mul_comm (m (η x)), Matrix.mul_assoc (m (η y)), Matrix.mul_assoc (m (η y))]
  obtain ⟨r, hr⟩ := FurtherProofs.CompactFactors.exists_eq_smul_killingForm hB
  obtain ⟨s, hs⟩ := FurtherProofs.CompactFactors.exists_eq_smul_killingForm
    (lieInvariant_traceForm ℂ)
  have h3 : B (h ℂ) (h ℂ) = traceForm ℂ (h ℂ) (h ℂ) := by
    rw [traceForm_h_h]
    exact (htr _ _).trans h2
  have h4 : B = traceForm ℂ := by
    have h5 : traceForm ℂ (h ℂ) (h ℂ) ≠ 0 := by rw [traceForm_h_h]; norm_num
    rw [hr, hs] at h3 ⊢
    rw [hs] at h5
    rw [mul_right_cancel₀ (right_ne_zero_of_mul h5) h3]
  exact fun x y => LinearMap.congr_fun₂ h4 x y

/-- **For `SU(2)`** the basic line bundle is the inverse of the determinant of cohomology: a line
bundle on the stack of bundles is a basic line bundle exactly when it is inverse to the normalised
determinant of cohomology of the tautological representation. -/
theorem exists_isBasicLineBundle_iff_normalisedDet (X : Over (Spec (CommRingCat.of ℂ)))
    [IsSmoothProjectiveCurve X.hom] :
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℂ A)
      (ι : Matrix.specialUnitaryGroup (Fin 2) ℂ →* WithConv (A →ₐ[ℂ] ℂ))
      (c : Fin 2 → Fin 2 → A) (hc : FDComod.IsComatrix (k := ℂ) c),
      IsComplexification ι ∧ (∀ g i j, (ι g).ofConv (c i j) = g.1 i j) ∧
      ∀ (b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)) (L : StackModule (Bun.toBase (C := X)
        (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))),
        Bun.IsBasicLineBundle X b L ↔ b = (FDComod.ofMatrix c hc).traceForm ∧ L.IsLineBundle ∧
          Nonempty (L.tensor (Bun.normalisedDet (FDComod.ofMatrix c hc)
              (Scheme.Modules.structureModule X.left)) ≅
            const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of ℂ)))) := by
  obtain ⟨-, -, A, _, _, -, ι, η, b₀, L₀, hι, hb₀, h₀, -, -⟩ := exists_isBasicLineBundle_su X
  obtain ⟨c, hc, hval, htr⟩ := exists_traceForm_eq hι η
  obtain rfl : b₀ = (FDComod.ofMatrix c hc).traceForm := LinearMap.ext₂ fun ξ ζ => by
    rw [← η.apply_symm_apply ξ, ← η.apply_symm_apply ζ, hb₀, htr]
  have hdet {b L} (hL : Bun.IsBasicLineBundle X b L) : Nonempty (L.tensor (Bun.normalisedDet
      (FDComod.ofMatrix c hc) (Scheme.Modules.structureModule X.left)) ≅
        const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of ℂ)))) := by
    have hL' := isLineBundle hL
    obtain ⟨i⟩ := ((hL'.tensorPow 1).class_eq_iff hL').1 (by rw [hL'.class_tensorPow, pow_one])
    obtain ⟨j⟩ := nonempty_tensorPow_tensor_normalisedDet_iso hL
      (V := FDComod.ofMatrix c hc) (m := 1) (by rw [one_smul, form_unique hL h₀])
    exact ⟨tensorIsoOfIso i.symm (Iso.refl _) ≪≫ j⟩
  refine ⟨A, _, _, ι, c, hc, hι, hval, fun b L =>
    ⟨fun hL => ⟨form_unique hL h₀, isLineBundle hL, hdet hL⟩, ?_⟩⟩
  rintro ⟨rfl, hL, ⟨i⟩⟩
  have hD := Bun.isLineBundle_normalisedDet (C := X) (FDComod.ofMatrix c hc)
    (isLocallyFreeOfRank_one_structureModule X.left).isVectorBundle
  have hL₀ := isLineBundle h₀
  have h := ((hL.tensor hD).class_eq_iff (hL₀.tensor hD)).2 ⟨i ≪≫ (hdet h₀).some.symm⟩
  rw [IsLineBundle.class_eq_mul _ hL hD (Iso.refl _),
    IsLineBundle.class_eq_mul _ hL₀ hD (Iso.refl _)] at h
  exact of_iso h₀ ((hL.class_eq_iff hL₀).1 (mul_right_cancel h)).some

end SpecialUnitary

end Supplements.BasicLineBundle

end
