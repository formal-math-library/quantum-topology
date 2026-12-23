/-
A closed field of a finite group on the three-torus with action one quarter.
-/
import Canon.ChernSimons.Classical.Field
import Canon.Lemmas.ChernSimons.CycleInvariance
import Canon.Lemmas.ChernSimons.FiniteLevel.Torus
import Canon.Lemmas.Manifold.SmoothFundamentalCyclePush
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange

/-!
# A closed field with a finite group

The three-torus, charted over the half-space, with multiplication by four as bundle of
`(ℤ / 4) ^ 3`, is a closed field.  At the level of `ChernSimons.FiniteLevel` the cochain has the
value one quarter, modulo the integers, on every classifying map and every fundamental cycle, and
the bundle has no section.

## Main results

* `ChernSimons.FiniteLevel.torusField`
* `ChernSimons.FiniteLevel.coe_cochain_torus`, `ChernSimons.FiniteLevel.coe_cochain_torusField`
* `ChernSimons.FiniteLevel.not_exists_section_torusField`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.FiniteLevel

attribute [local instance] charts lieGroup

/-- On the bundle over the torus the cochain has the value one quarter for every classifying map
and every fundamental cycle. -/
theorem coe_cochain_torus {F : torus.E → bundle.E}
    (hF : F ∈ PrincipalBundle.connectionMaps (I := 𝓡 0) (IP := 𝓘(ℝ, Slots)) (IQ := 𝓡 3)
      (P := bundle) (Q := torus) 0 0)
    {f : FlatTorus 3 → Base} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Slots) ∞ f)
    (hfF : ∀ q : torus.E, f (quad q) = proj (F q))
    (x : SmoothFundamentalCycle (FlatTorus.orientation 3) 3) :
    (data.cochain (pushChain hf 3 x.chain) : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [UniversalData.coe_cochain_pushChain_eq data (hP := isSmooth_torus) isConnection_torus hF hF
    hf hf hfF hfF x ⟨_, ThreeLattice.isFundamentalCycle_sweepCycle⟩]
  exact congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ))) (cochain_sweepCycle hF hf hfF)

/-- The three-torus charted over the half-space. -/
abbrev Torus : Type := OverHalfSpace 3 (FlatTorus 3)

/-- The identity of the torus, changing the model. -/
def torusDiffeo : FlatTorus 3 ≃ₘ⟮𝓡 3, 𝓡∂ 3⟯ Torus :=
  OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞

/-- The bundle `x ↦ 4 x` over the new charts. -/
abbrev torusHalf : PrincipalBundle.{0} Gauge Torus :=
  { E := TorusTotal
    topologicalSpace := inferInstanceAs (TopologicalSpace TorusTotal)
    mulAction := inferInstance
    continuousSMul := torus.continuousSMul
    proj := fun q => torusDiffeo (quad q)
    proj_smul := fun g q => congrArg torusDiffeo (torus.proj_smul g q)
    exists_trivialization := fun b => torus.exists_trivialization b }

/-- The bundle is smooth over the new charts. -/
theorem isSmooth_torusHalf : torusHalf.IsSmooth (𝓡∂ 3) (𝓡 0) (𝓡 3) where
  contMDiff_proj := torusDiffeo.contMDiff.comp isSmooth_torus.contMDiff_proj
  exists_trivialization b := by
    obtain ⟨e, hb, he, hes, het⟩ := isSmooth_torus.exists_trivialization b
    refine ⟨e, hb, he, ?_, ?_⟩
    · exact (torusDiffeo.contMDiff.prodMap contMDiff_id).comp_contMDiffOn hes
    · exact het.comp (torusDiffeo.symm.contMDiff.prodMap contMDiff_id).contMDiffOn fun _ h => h
  contMDiff_smul := isSmooth_torus.contMDiff_smul

/-- The zero form is a connection over the new charts. -/
theorem isConnection_torusHalf :
    torusHalf.IsConnection (𝓡 0) (𝓡 3) isSmooth_torusHalf 0 where
  contMDiff := contMDiff_of_subsingleton
  equivariant _ _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  vertical _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

/-- The empty bundle over the empty surface. -/
abbrev emptyBundle :
    PrincipalBundle.{0} Gauge (BordismB.ClosedOrientedManifold.empty 2).carrier :=
  letI : MulAction Gaugeᵐᵒᵖ Empty :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  { E := Empty
    continuousSMul := ⟨continuous_of_discreteTopology⟩
    proj := fun x => x
    proj_smul := fun _ x => isEmptyElim x
    exists_trivialization := fun x => isEmptyElim x }

/-- The field on the empty surface. -/
def emptySurfaceField : SurfaceField (𝓡 0) Gauge :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Empty := ChartedSpace.empty _ _
  { surface := BordismB.ClosedOrientedManifold.empty 2
    EQ := EuclideanSpace ℝ (Fin 2)
    HQ := EuclideanSpace ℝ (Fin 2)
    IQ := 𝓡 2
    bundle := emptyBundle
    chartedSpaceE := ChartedSpace.empty _ _
    isSmooth := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x.1⟩
    connection := fun x => isEmptyElim x
    isConnection := ⟨fun v => isEmptyElim v.1, fun _ p => isEmptyElim p, fun p => isEmptyElim p⟩ }

instance : IsEmpty emptySurfaceField.surface.carrier := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty emptySurfaceField.bundle.E := inferInstanceAs (IsEmpty Empty)

/-- The field on the closed three-torus. -/
@[reducible] def torusField : ThreeManifoldField (𝓡 0) Gauge :=
  { carrier := Torus
    orientation := OverHalfSpace.orientation 3 (FlatTorus.orientation 3)
    EP := EuclideanSpace ℝ (Fin 3)
    HP := EuclideanSpace ℝ (Fin 3)
    IP := 𝓡 3
    bundle := torusHalf
    isSmooth := isSmooth_torusHalf
    connection := 0
    isConnection := isConnection_torusHalf
    boundary := emptySurfaceField
    incl := fun x => isEmptyElim x
    contMDiff_incl := fun x => isEmptyElim x
    isBoundary := ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
      (Set.range_eq_empty _).trans ModelWithCorners.Boundaryless.boundary_eq_empty.symm,
      fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩
    restriction := fun q => isEmptyElim q
    mem_connectionMaps := ⟨fun q => isEmptyElim q, fun _ q => isEmptyElim q,
      fun q => isEmptyElim q⟩
    proj_restriction := fun q => isEmptyElim q }

/-- The torus over the new charts has a smooth fundamental cycle. -/
theorem nonempty_fundamentalCycle_torusField :
    Nonempty (SmoothFundamentalCycle torusField.orientation 3) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) Torus
  obtain ⟨x, -⟩ := SmoothFundamentalCycle.exists_push_models (n := 2) finrank_euclideanSpace_fin
    ⟨_, ThreeLattice.isFundamentalCycle_sweepCycle⟩ torusDiffeo
    (ModelChange.preserves_equiv _ _ _)
  exact ⟨x⟩

/-- Every classifying map of the field gives every fundamental cycle the value one quarter,
modulo the integers. -/
theorem coe_cochain_torusField
    (F : PrincipalBundle.connectionMaps data.connection torusField.connection)
    {f : Torus → Base} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Slots) ∞ f)
    (hfF : ∀ q, f (torusField.bundle.proj q) = proj (F.1 q))
    (x : SmoothFundamentalCycle torusField.orientation 3) :
    (data.cochain (pushChain hf 3 x.chain) : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)
  obtain ⟨x', hx⟩ := SmoothFundamentalCycle.exists_push_models (n := 2)
    finrank_euclideanSpace_fin x torusDiffeo.symm
    (show (OverHalfSpace.orientation 3 (FlatTorus.orientation 3)).Preserves (FlatTorus.orientation 3) _ from
      ModelChange.preserves_equiv_symm _ _ _)
  refine Eq.trans ?_ (coe_cochain_torus F.2 (f := f ∘ torusDiffeo)
    (hf.comp torusDiffeo.contMDiff) hfF x')
  rw [hx, pushChain_pushChain]
  exact congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ))) (congrArg _
    (pushChain_congr _ _ (fun q => congrArg f (torusDiffeo.apply_symm_apply q).symm) 3 _))

/-- The bundle over the torus has no section: a section less the quotient by four of the
argument would be a continuous, hence constant, element of the group. -/
theorem not_exists_section_torusField :
    ¬ ∃ σ : torusField.carrier → torusField.bundle.E,
      ContMDiff (𝓡∂ 3) torusField.IP ∞ σ ∧ ∀ p, torusField.bundle.proj (σ p) = p := by
  rintro ⟨σ, hσ, hσp⟩
  let d : EuclideanSpace ℝ (Fin 3) → FlatTorus 3 := fun v =>
    TorusTotal.point (σ (torusDiffeo (FlatTorus.proj ((4 : ℝ) • v)))) - FlatTorus.proj v
  have hd : Continuous d :=
    ((show Continuous TorusTotal.point from continuous_id).comp
      (hσ.continuous.comp (torusDiffeo.continuous.comp
        (FlatTorus.continuous_proj.comp (continuous_const_smul _))))).sub FlatTorus.continuous_proj
  have hmem : ∀ v, d v ∈ Set.range shift := fun v => by
    have h : quad (σ (torusDiffeo (FlatTorus.proj ((4 : ℝ) • v)))) =
        quad (TorusTotal.of (FlatTorus.proj v)) :=
      (torusDiffeo.injective (hσp _)).trans (quad_proj v).symm
    obtain ⟨g, hg⟩ := quad_eq_quad_iff.1 h
    exact ⟨g.unop, eq_sub_of_add_eq (congrArg TorusTotal.point hg)⟩
  have : Finite (Set.range shift) := Set.finite_range _
  have hconst := PreconnectedSpace.constant
    (inferInstance : PreconnectedSpace (EuclideanSpace ℝ (Fin 3)))
    (hd.subtype_mk hmem) (x := EuclideanSpace.single (0 : Fin 3) (1 / 4 : ℝ)) (y := 0)
  have e : FlatTorus.proj ((4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 / 4 : ℝ)) =
      FlatTorus.proj ((4 : ℝ) • (0 : EuclideanSpace ℝ (Fin 3))) := by
    rw [smul_zero, ← zero_add ((4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 / 4 : ℝ))]
    convert FlatTorus.proj_add_single_one (0 : EuclideanSpace ℝ (Fin 3)) 0 using 3
    ext i
    simp [Pi.single_apply]
  have h' : d _ = d _ := congrArg Subtype.val hconst
  simp only [d, e, sub_right_inj] at h'
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h' 0
  simp at hn
  have : (4 * n : ℤ) = 1 ∨ (4 * n : ℤ) = -1 := by
    rcases eq_or_eq_neg_of_abs_eq (show |(4 : ℝ) * n| = 1 by rw [← hn]; norm_num) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  omega

end ChernSimons.FiniteLevel

end
