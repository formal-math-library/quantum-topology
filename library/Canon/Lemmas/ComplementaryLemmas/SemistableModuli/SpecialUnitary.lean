/-
`SL₂` as the complexification of `SU(2)`.
-/
import Canon.Lemmas.CharacterVariety.UnitaryDensity
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.Gauge.Serre
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.KTheory.SU2Torus
import Canon.Lemmas.MainEquivalence.Groups.SpecialLinear
import Canon.Lemmas.FurtherProofs.BundleQuotient.Doubling
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroupPoints
import Canon.Lie.CompactForm

/-!
# The complexification of `SU(2)`

The matrices of `SU(2)` are dense in `SL₂(ℂ)`, so a regular function is determined by its values
there. The entries of the matrices and of their inverses generate the representative functions.

## Main results

* `ComplementaryLemmas.SemistableLine.isSimplyConnectedCompactForm_su`: the Lie algebra of `SU(2)`.
* `ComplementaryLemmas.SemistableLine.isComplexification_unitaryPoint`: the complexification.
-/

noncomputable section

open HopfAlgebra KTheory.SU2Torus Matrix FurtherProofs.CompactFactors WithConv

namespace ComplementaryLemmas.SemistableLine

/-- The points of `SL₂` that belong to the matrices of `SU(2)`. -/
def unitaryPoint : su →* WithConv (SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) :=
  (Units.coeHom _).comp <| (MulEquiv.ofBijective _
    SatakeTheory.DerivedFoundations.bijective_matrixOfPoint).symm.toMonoidHom.comp
      { toFun u := ⟨u.1.1, u.2⟩
        map_one' := rfl
        map_mul' _ _ := rfl }

/-- The point of a matrix takes the coordinate functions to the entries. -/
theorem unitaryPoint_entry (u : su) (i j : Fin 2) :
    (unitaryPoint u).ofConv (SpecialLinearFunctions.entry ℂ 2 i j) = u.1.1 i j := by
  have h := (MulEquiv.ofBijective _ (SatakeTheory.DerivedFoundations.bijective_matrixOfPoint
    (k := ℂ) (R := ℂ) (n := 2))).apply_symm_apply ⟨u.1.1, u.2⟩
  exact congrFun (congrFun (congrArg Subtype.val h) i) j

/-- **A function on `SL₂` is determined by its values on `SU(2)`.** -/
theorem eq_zero_of_forall_unitaryPoint {f : SpecialLinearFunctions ℂ 2}
    (h : ∀ u, (unitaryPoint u).ofConv f = 0) : f = 0 := by
  have := MainEquivalence.isDomain_specialLinearFunctions ℂ 1
  refine (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ) fun χ ↦ ?_).eq_zero
  let ev (N : SpecialLinearGroup (Fin 2) ℂ) : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ :=
    SpecialLinearFunctions.lift N.1 N.2
  let N : SpecialLinearGroup (Fin 2) ℂ := ⟨χ.mapMatrix (SpecialLinearFunctions.generic ℂ 2), by
    rw [← AlgHom.map_det, SpecialLinearFunctions.det_generic, map_one]⟩
  have hN : χ = ev N := SpecialLinearFunctions.algHom_ext fun i j ↦
    (SpecialLinearFunctions.lift_entry N.1 N.2 i j).symm
  rw [hN]
  refine CharacterVariety.mem_unitaryClosure (fun _ : Unit ↦ N) (fun g ↦ ev (g ()) f)
    (fun g hg ↦ ?_) fun u ↦ ?_
  · obtain ⟨p, rfl⟩ : ∃ p, SpecialLinearFunctions.mk ℂ 2 p = f :=
      Ideal.Quotient.mkₐ_surjective ℂ _ f
    clear h
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h (z : ℂ) : ev (g z ()) (SpecialLinearFunctions.mk ℂ 2 (MvPolynomial.C a)) = a :=
        ((ev (g z ())).comp (SpecialLinearFunctions.mk ℂ 2)).commutes a
      simp only [h]
      exact differentiable_const a
    | add p q hp hq =>
      simp only [map_add]
      exact hp.fun_add hq
    | mul_X p i hp =>
      have h (z : ℂ) : ev (g z ()) (SpecialLinearFunctions.mk ℂ 2 (MvPolynomial.X i)) =
          (g z ()).1 i.1 i.2 := SpecialLinearFunctions.lift_entry _ _ _ _
      simp only [map_mul, h]
      exact hp.fun_mul (hg () i.1 i.2)
  · let v : su := ⟨⟨(u ()).1, (u ()).2.1⟩, (u ()).2.2⟩
    have hv : (unitaryPoint v).ofConv = ev (specialUnitaryGroup.toSpecialLinearGroup (u ())) :=
      SpecialLinearFunctions.algHom_ext fun i j ↦ (unitaryPoint_entry v i j).trans
        (SpecialLinearFunctions.lift_entry _ _ i j).symm
    exact (DFunLike.congr_fun hv f).symm.trans (h v)

/-- `SU(2)` is a simply connected compact form of `sl₂`. -/
theorem isSimplyConnectedCompactForm_su : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm
    (su.toSubmonoid.map (Matrix.unitaryGroup (Fin 2) ℂ).subtype) incl := by
  have h : su.toSubmonoid.map (Matrix.unitaryGroup (Fin 2) ℂ).subtype =
    specialUnitaryGroup (Fin 2) ℂ := matrixSubmonoid_su
  rw [h]
  exact {
    isUnit _ hg := Gauge.isUnit_of_mem_specialUnitaryGroup hg
    isCompact := Gauge.isCompact_specialUnitaryGroup
    simplyConnectedSpace := Gauge.simplyConnectedSpace_specialUnitaryGroup_two
    map_lie _ _ := rfl
    injective := Subtype.val_injective
    range_eq := by
      ext M
      rw [Gauge.mem_span_lieAlgebra_specialUnitaryGroup_two, incl, Submodule.range_subtype]
      rfl }

/-- `SU(2)` is compact. -/
theorem compactSpace_su : CompactSpace su :=
  isCompact_iff_compactSpace.1 <| Topology.IsInducing.subtypeVal.isCompact_iff.2
    isSimplyConnectedCompactForm_su.isCompact

/-- **`SL₂` is the complexification of `SU(2)`.** -/
theorem isComplexification_unitaryPoint : IsComplexification unitaryPoint := by
  have := compactSpace_su
  have hκ := LowDimensionalTopology.Complexification.isComplexification_toPoints
    (ρ := (Matrix.unitaryGroup (Fin 2) ℂ).subtype.comp su.subtype)
    (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) fun g ↦ g.1.2
  set κ := LowDimensionalTopology.Complexification.toPoints
    ((Matrix.unitaryGroup (Fin 2) ℂ).subtype.comp su.subtype)
  obtain ⟨c, hc, htop⟩ := BundleQuotient.exists_adjoin_eq_top hκ
    (w := su.subtype) continuous_subtype_val Subtype.val_injective
  have hc' (g : su) : (κ g).ofConv.mapMatrix (Matrix.of (c false)) = g.1.1 :=
    Matrix.ext fun i j ↦ by simpa using hc g false i j
  have hdet : (Matrix.of (c false)).det = 1 := hκ.injective <| funext fun g ↦ by
    change (κ g).ofConv _ = (κ g).ofConv 1
    rw [AlgHom.map_det, hc', map_one]
    exact g.2
  let φ := SpecialLinearFunctions.lift (k := ℂ) (Matrix.of (c false)) hdet
  have hφ (g : su) : (κ g).ofConv.comp φ = (unitaryPoint g).ofConv :=
    SpecialLinearFunctions.algHom_ext fun i j ↦
      (congrArg (κ g).ofConv (SpecialLinearFunctions.lift_entry _ hdet i j)).trans <|
        (congrFun (congrFun (hc' g) i) j).trans (unitaryPoint_entry g i j).symm
  have hs : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, ← top_le_iff, ← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨⟨b, i, j⟩, rfl⟩
    rcases b with _ | _
    · exact ⟨_, SpecialLinearFunctions.lift_entry _ hdet i j⟩
    · refine ⟨(SpecialLinearFunctions.generic ℂ 2).adjugate i j, hκ.injective <| funext fun g ↦ ?_⟩
      have h₁ : (unitaryPoint g).ofConv.mapMatrix (SpecialLinearFunctions.generic ℂ 2) = g.1.1 :=
        Matrix.ext (unitaryPoint_entry g)
      have h₂ : g.1.1.adjugate = (g⁻¹).1.1 := by
        have h : (g⁻¹).1.1 * g.1.1 = 1 := congrArg (fun u : su ↦ u.1.1) (inv_mul_cancel g)
        rw [← Matrix.inv_eq_left_inv h, Matrix.inv_def, show g.1.1.det = 1 from g.2,
          Ring.inverse_one, one_smul]
      refine (DFunLike.congr_fun (hφ g) _).trans (.trans ?_ (hc g true i j).symm)
      rw [← h₁, ← AlgHom.map_adjugate] at h₂
      exact congrFun (congrFun h₂ i) j
  refine ⟨(injective_iff_map_eq_zero (AlgHom.pi fun g ↦ (unitaryPoint g).ofConv)).2 fun f hf ↦
    eq_zero_of_forall_unitaryPoint (congrFun hf), ?_⟩
  rw [← hκ.range_eq]
  refine Set.ext fun u ↦ ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨φ f, funext fun g ↦ DFunLike.congr_fun (hφ g) f⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨f, rfl⟩ := hs b
    exact ⟨f, funext fun g ↦ (DFunLike.congr_fun (hφ g) f).symm⟩

end ComplementaryLemmas.SemistableLine
