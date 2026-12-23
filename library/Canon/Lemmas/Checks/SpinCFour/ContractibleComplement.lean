/-
Pairs on a four-manifold with a global frame, over a contractible complement.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.NegativeDefiniteFilling.Domain.TubeReading

/-!
# Homologous pairs on a four-manifold with a global frame

On a four-manifold with a positive frame of the whole tangent bundle an almost complex structure is
a family of complex structures of one vector space.  Any two such families with homotopic directions
are joined by a third one.  So two pairs are homologous as soon as their points lie on a compact
one-manifold off which their directions are homotopic, as they are if the complement is
contractible.

## Main results

* `Checks.SpinCFour.exists_isAlmostComplexFamilyOn`: two structures with homotopic directions.
* `Checks.SpinCFour.homologous_of_homotopic`: two pairs with homotopic directions.
* `Checks.SpinCFour.homologous_of_contractibleSpace`: two pairs over a contractible complement.
-/

open Set Metric Module
open FloerAnalysis FloerAnalysis.LoopSurgery
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.SpinCFour

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The direction of a continuous family of complex structures is continuous. -/
theorem continuous_direction {Z : Type*} [TopologicalSpace Z]
    {M : Z → TubeVector →L[ℝ] TubeVector} (hM : Continuous M) (hsq : ∀ z v, M z (M z v) = -v) :
    Continuous fun z => direction (M z) := by
  have hup : Continuous fun z => upright (M z) := ((hM.clm_apply continuous_const).fst).neg
  exact (hup.norm.inv₀ fun z => norm_ne_zero_iff.2 (upright_ne_zero (hsq z))).smul hup

/-- Maps of a contractible space to the sphere are homotopic. -/
theorem homotopic_of_contractibleSpace {Z : Type*} [TopologicalSpace Z] [ContractibleSpace Z]
    (e e' : C(Z, sphere (0 : E3) 1)) : e.Homotopic e' := by
  have : PathConnectedSpace (sphere (0 : E3) 1) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by simp [← finrank_eq_rank]) _ zero_le_one)
  have : Nonempty Z := ⟨(ContractibleSpace.hequiv_unit Z).some.symm ()⟩
  obtain ⟨a, ha⟩ := (id_nullhomotopic Z).comp_right e
  obtain ⟨b, hb⟩ := (id_nullhomotopic Z).comp_right e'
  exact (ha.trans (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined a b))).trans
    hb.symm

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {A : ∀ x : X, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) x}

/-- The structure of a four-manifold with a global frame as a family of positive structures of one
vector space. -/
theorem exists_tubeStructure (hA : IsTubeReading oX (fun x : X => x) A) {U : Set X}
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : IsAlmostComplexFamilyOn oX U fun _ => J) :
    ∃ M : C(U, TubeStructure), (∀ z, (M z).1 = tubeRead (A z) (J z)) ∧
      ∀ z, IsPositiveTubeMap (M z).1 := by
  have hB : IsTubeReading oX (fun z : U => (z : X)) fun z => A z :=
    hA.comp continuous_subtype_val
  have hsq : ∀ z : U, ∀ v, J z (J z v) = -v := fun z => (hJ.2 0 ⟨le_rfl, zero_le_one⟩ z z.2).1
  refine ⟨⟨fun z => ⟨tubeRead (A z) (J z), ContinuousLinearMap.ext fun v => ?_⟩, ?_⟩,
    fun z => rfl, fun z => (hB.isPositiveTubeMap_iff z (hsq z)).2 ?_⟩
  · simpa using hB.tubeRead_sq z (hsq z) v
  · refine Continuous.subtype_mk (continuousOn_univ.1 (hB.continuousOn_tubeRead fun v => ?_)) _
    exact hJ.1.comp (f := fun z : U => ((0 : ℝ), (⟨z, A z v⟩ : TangentBundle (𝓡∂ 4) X)))
      (continuous_const.prodMk
        (hB.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
      fun z _ => ⟨⟨le_rfl, zero_le_one⟩, z.2⟩
  · exact (hJ.2 0 ⟨le_rfl, zero_le_one⟩ z z.2).2

/-- The direction of a structure over a set, in a global frame. -/
theorem exists_direction (hA : IsTubeReading oX (fun x : X => x) A) {U : Set X}
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : IsAlmostComplexFamilyOn oX U fun _ => J) :
    ∃ e : C(U, sphere (0 : E3) 1), ∀ z, (e z : E3) = direction (tubeRead (A z) (J z)) := by
  obtain ⟨M, hM, -⟩ := exists_tubeStructure hA hJ
  have hsq : ∀ z v, (M z).1 ((M z).1 v) = -v := fun z v => by
    simpa using congrArg (fun J : TubeVector →L[ℝ] TubeVector => J v) (M z).2
  exact ⟨⟨fun z => ⟨direction (M z).1, mem_sphere_zero_iff_norm.2 (norm_direction (hsq z))⟩,
    (continuous_direction (continuous_subtype_val.comp M.continuous) hsq).subtype_mk _⟩,
    fun z => congrArg direction (hM z)⟩

/-- **Two structures over a set are joined by a family of structures** if their directions are
homotopic, on a four-manifold with a global frame. -/
theorem exists_isAlmostComplexFamilyOn (hA : IsTubeReading oX (fun x : X => x) A) {U : Set X}
    {J J' : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : IsAlmostComplexFamilyOn oX U fun _ => J)
    (hJ' : IsAlmostComplexFamilyOn oX U fun _ => J') {e e' : C(U, sphere (0 : E3) 1)}
    (he : ∀ z, (e z : E3) = direction (tubeRead (A z) (J z)))
    (he' : ∀ z, (e' z : E3) = direction (tubeRead (A z) (J' z))) (h : e.Homotopic e') :
    ∃ H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn oX U H ∧ ∀ x ∈ U, H 0 x = J x ∧ H 1 x = J' x := by
  obtain ⟨M, hM, hMp⟩ := exists_tubeStructure hA hJ
  obtain ⟨M', hM', hMp'⟩ := exists_tubeStructure hA hJ'
  obtain ⟨F⟩ := (homotopic_standardStructure_direction hMp fun z => hM z ▸ he z).trans
    (((ContinuousMap.Homotopic.refl sphereStructure).comp h).trans
      (homotopic_standardStructure_direction hMp' fun z => hM' z ▸ he' z).symm)
  let G : ℝ × U → TubeVector →L[ℝ] TubeVector := fun p => (F (projIcc 0 1 zero_le_one p.1, p.2)).1
  have hG : Continuous G := continuous_subtype_val.comp (F.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))
  have hGsq : ∀ p v, G p (G p v) = -v := fun p v => by
    simpa using congrArg (fun J : TubeVector →L[ℝ] TubeVector => J v)
      (F (projIcc 0 1 zero_le_one p.1, p.2)).2
  have hG0 : ∀ x : U, G (0, x) = tubeRead (A x) (J x) := fun x => by
    simp only [G, projIcc_left]
    exact (congrArg Subtype.val (F.apply_zero x)).trans (hM x)
  have hG1 : ∀ x : U, G (1, x) = tubeRead (A x) (J' x) := fun x => by
    simp only [G, projIcc_right]
    exact (congrArg Subtype.val (F.apply_one x)).trans (hM' x)
  clear_value G
  classical
  let K : ℝ × X → TubeVector →L[ℝ] TubeVector := fun p =>
    if h : p.2 ∈ U then G (p.1, ⟨p.2, h⟩) else 0
  have hKG : ∀ t, ∀ x : U, K (t, x) = G (t, x) := fun t x => dif_pos x.2
  refine ⟨fun t x => tubeWrite (A x) (K (t, x)), ⟨?_, fun t ht x hx => ⟨?_, ?_⟩⟩,
    fun x hx => ⟨?_, ?_⟩⟩
  · have hK : ContinuousOn K (univ ×ˢ U) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hG.comp (f := fun p : (univ ×ˢ U : Set (ℝ × X)) =>
        (p.1.1, (⟨p.1.2, p.2.2⟩ : U))) (by fun_prop)).congr fun p => ?_
      exact (hKG p.1.1 ⟨p.1.2, p.2.2⟩).symm
    have hg : Continuous fun q : ℝ × TangentBundle (𝓡∂ 4) X => q.2.1 :=
      (FiberBundle.continuous_proj _ _).comp continuous_snd
    intro q hq
    refine (hA.comp hg).continuousWithinAt_tubeWrite (M := fun q => K (q.1, q.2.1))
      (u := fun q => q.2.2) ?_ continuous_snd.continuousWithinAt
    exact (hK (q.1, q.2.1) ⟨trivial, hq.2⟩).comp (f := fun q : ℝ × TangentBundle (𝓡∂ 4) X =>
      (q.1, q.2.1)) (continuous_fst.prodMk hg).continuousWithinAt fun p hp => ⟨trivial, hp.2⟩
  · have := hA.tubeWrite_sq x (hGsq (t, ⟨x, hx⟩))
    rwa [← hKG t ⟨x, hx⟩] at this
  · have hc : IsTubeReading oX (fun _ : ℝ => x) fun _ => A x := hA.comp continuous_const
    have := inducesOrientationAt_of_preconnected (oX := oX) (b := fun _ : ℝ => x)
      (J := fun t => tubeWrite (A x) (G (t, ⟨x, hx⟩))) continuous_const
      (fun t => hA.tubeWrite_sq x (hGsq (t, ⟨x, hx⟩)))
      (fun f t₀ hf => (continuousWithinAt_univ _ _).1 (hc.continuousWithinAt_tubeWrite
        (M := fun t => G (t, ⟨x, hx⟩)) (hG.comp (by fun_prop)).continuousWithinAt
        hf.continuousWithinAt)) (z₀ := 0) ?_ t
    · rw [← hKG t ⟨x, hx⟩] at this
      exact this
    · rw [hG0 ⟨x, hx⟩, hA.tubeWrite_tubeRead x (J x)]
      exact (hJ.2 0 ⟨le_rfl, zero_le_one⟩ x hx).2
  · show tubeWrite (A x) (K (0, x)) = J x
    rw [hKG 0 ⟨x, hx⟩, hG0]
    exact hA.tubeWrite_tubeRead x (J x)
  · show tubeWrite (A x) (K (1, x)) = J' x
    rw [hKG 1 ⟨x, hx⟩, hG1]
    exact hA.tubeWrite_tubeRead x (J' x)

/-- The structure of a pair over a set without its punctures. -/
theorem isAlmostComplexFamilyOn_compl (S : AlmostComplexPair oX) {C : Set X}
    (hC : (S.punctures : Set X) ⊆ C) : IsAlmostComplexFamilyOn oX Cᶜ fun _ => S.J :=
  ⟨S.isAlmostComplex.1.mono (prod_mono le_rfl (preimage_mono (compl_subset_compl.2 hC))),
    fun t ht x hx => S.isAlmostComplex.2 t ht x fun h => hx (hC h)⟩

/-- **Homologous pairs.**  On a four-manifold with a global frame two pairs are homologous when
their points lie on a compact one-manifold off which their directions are homotopic. -/
theorem homologous_of_homotopic (hA : IsTubeReading oX (fun x : X => x) A)
    (S S' : AlmostComplexPair oX) {C : Set X} (hC : IsEmbeddedOneManifold C)
    (hSC : (S.punctures : Set X) ∪ S'.punctures ⊆ C)
    (h : ∀ e e' : C((Cᶜ : Set X), sphere (0 : E3) 1),
      (∀ z, (e z : E3) = direction (tubeRead (A z) (S.J z))) →
      (∀ z, (e' z : E3) = direction (tubeRead (A z) (S'.J z))) → e.Homotopic e') :
    S.Homologous S' := by
  have hS := isAlmostComplexFamilyOn_compl S (subset_union_left.trans hSC)
  have hS' := isAlmostComplexFamilyOn_compl S' (subset_union_right.trans hSC)
  obtain ⟨e, he⟩ := exists_direction hA hS
  obtain ⟨e', he'⟩ := exists_direction hA hS'
  obtain ⟨H, hH, hH'⟩ := exists_isAlmostComplexFamilyOn hA hS hS' he he' (h e e' he he')
  exact ⟨C, H, hC, hSC, hH, hH'⟩

/-- On a four-manifold with a global frame two pairs are homologous when their points lie on a
compact one-manifold with contractible complement. -/
theorem homologous_of_contractibleSpace (hA : IsTubeReading oX (fun x : X => x) A)
    (S S' : AlmostComplexPair oX) {C : Set X} (hC : IsEmbeddedOneManifold C)
    (hSC : (S.punctures : Set X) ∪ S'.punctures ⊆ C) [ContractibleSpace (Cᶜ : Set X)] :
    S.Homologous S' :=
  homologous_of_homotopic hA S S' hC hSC fun e e' _ _ => homotopic_of_contractibleSpace e e'

end Checks.SpinCFour
