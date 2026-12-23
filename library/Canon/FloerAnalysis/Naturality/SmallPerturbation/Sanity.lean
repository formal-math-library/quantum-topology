/-
Tests of changes of the complex structure and the path through regular choices.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.MovingTorus
import Canon.Lemmas.FloerTheory.MovingStructure.InducedMap
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Witness
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.Value
import Canon.Lemmas.FloerAnalysis.BasepointMove
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Canon.Lemmas.FurtherNotions.JoinedChoices.Stages
import Canon.Lemmas.StatementNotions.HatPerturbation.PlaneDiscs

/-!
# Tests for `FloerAnalysis.AreJoinedByRegularChoices`

* For one complex structure every smooth family of regular nearly symmetric paths joins its ends, so
  a generic path of a strongly admissible diagram is joined to itself.
* Being joined is symmetric and transitive, and joined choices are both strongly admissible.  The
  path between them is regular all the way: each of its stages is joined to the start.
* On the torus of the three-sphere the complex structure moves, to one for which the identity of
  the embedded surface is not holomorphic.  The map `[x, i] ↦ [x, i]` induces an isomorphism there,
  which carries the crossing at each level to the crossing at that level.
* The second choices have a nearly symmetric path with regular discs, for the same embedded diagram.
  The path of zero maps is not joined to any, nor are diagrams that differ in the basepoint, and a
  diagram that is only weakly admissible has no joined choices.
* Between the real axis and the unit circle all discs are cut out transversally.  A spike makes the
  bigon fail, and where curves are not tangent even a constant disc fails.
* On the plane the fields `r p • i` depend smoothly on `p` if and only if `r` is smooth.  So the
  complex structure may not jump; nor may it on the way between joined choices.
* The identity of the embedded surface is determined, and for one diagram the map `[x, i] ↦ [x, i]`
  is the identity.  Between joined choices it carries the marked points, the open set and the area
  form to each other: only the complex structure and the path move.
-/

namespace FloerAnalysis.SmallPerturbationSanity

open scoped Manifold ContDiff Polynomial
open HeegaardFloer FurtherTheory

section General

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {f : Flavour}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- Choices that are joined to `(D, J)` are for the same embedded diagram, with a nearly symmetric
path whose discs of index at most one are regular. -/
theorem last_choices (H : AreJoinedByRegularChoices s D J D' J') :
    (∃ h F, AgreeUpToStructure D D' h F) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D'.nearDiagonal D'.metric J' ∧
      HasRegularLowDiscs (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)
        (Subtype.val '' D'.spinGenerators s) J' := by
  obtain ⟨-, E, K, h, F, -, h1, H, -⟩ := H
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
  obtain rfl := eq_of_heq h1
  obtain ⟨ha, hs, hr⟩ := H 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨⟨_, _, ha⟩, hs, hr⟩

/-- Non-example: the path of zero maps is no choice. -/
theorem not_areJoinedByRegularChoices_zero (hg : 0 < D'.genus) :
    ¬ AreJoinedByRegularChoices s D J D' fun _ _ => 0 := fun H => by
  obtain ⟨-, ⟨⟨h, -⟩, -⟩, -⟩ := last_choices H
  have hn : Nonempty (Fin (D'.genus + 1 - 1)) := ⟨⟨0, hg⟩⟩
  have h1 := h 0 ⟨le_rfl, zero_le_one⟩ (SymmetricProductSpace.mk fun _ => D'.basepoint)
    (fun _ => (1 : ℂ))
  have h2 := congrFun (show (0 : Fin (D'.genus + 1 - 1) → ℂ) = -fun _ => (1 : ℂ) from h1) hn.some
  simp at h2

/-- A smooth family of nearly symmetric paths for one complex structure, all of whose discs of
index at most one are regular, joins its ends. -/
theorem areJoinedByRegularChoices_of_paths (hD : D.IsAdmissibleFor Flavour.minus s)
    {K : ℝ → D.StructurePath}
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric (K t))
    (hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasRegularLowDiscs (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) (Subtype.val '' D.spinGenerators s) (K t))
    (hs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent)
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent ∞
      (fun q : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct =>
        (⟨q.2.1, K q.1.1 q.1.2 q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct))
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.univ)) :
    AreJoinedByRegularChoices s D (K 0) D (K 1) := by
  refine ⟨hD, fun _ => D, K, fun _ => Homeomorph.refl D.Surface, fun _ => id, rfl, rfl,
    fun t ht => ⟨⟨⟨rfl, Set.image_id _, Set.image_id _, rfl, ?_, ?_, rfl⟩,
      fun x => (carries_id_iff x x).2 rfl, Set.image_id _, rfl, fun p v w => ?_⟩, hK t ht, hr t ht⟩,
    fun _ _ => ⟨(Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞).isLocalDiffeomorph, fun x =>
      (Diffeomorph.refl 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct ∞).isLocalDiffeomorph x.1⟩,
    ⟨fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ, fun p _ z _ v => ?_, ?_⟩,
    ⟨fun p => K p.1 p.2, fun p _ z _ v => ?_, ?_⟩⟩
  · simp only [Diffeomorph.coe_refl, Set.image_id]
  · simp only [Diffeomorph.coe_refl, Set.image_id]
  · erw [mfderiv_id]
    rfl
  · erw [mfderiv_id]
    rfl
  · exact (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn
  · erw [mfderiv_id]
    rfl
  · exact hs.mono (Set.prod_mono_right (Set.subset_univ _))

/-- A generic path of a strongly admissible diagram is joined to itself. -/
theorem areJoinedByRegularChoices_self (n : FloerVertex X f s)
    (hn : n.diagram.IsAdmissibleFor Flavour.minus s) :
    AreJoinedByRegularChoices s n.diagram n.path n.diagram n.path :=
  areJoinedByRegularChoices_of_paths (K := fun _ => n.path) hn (fun _ _ => n.mem_generic.1)
    (fun _ _ => by
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ φ - - -
      exact n.mem_generic.2.2 ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ φ)
    (n.mem_generic.1.1.2.comp (((contDiff_snd (E := ℝ) (F := ℝ)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ h => ⟨h.1.2, trivial⟩)

/-- Being joined is symmetric. -/
theorem areJoinedByRegularChoices_symm (H : AreJoinedByRegularChoices s D J D' J') :
    AreJoinedByRegularChoices s D' J' D J :=
  FurtherNotions.areJoinedByRegularChoices_symm H

/-- Being joined is transitive. -/
theorem areJoinedByRegularChoices_trans {D'' : AnalyticDiagram X.orientation}
    {J'' : D''.StructurePath} (H : AreJoinedByRegularChoices s D J D' J')
    (H' : AreJoinedByRegularChoices s D' J' D'' J'') : AreJoinedByRegularChoices s D J D'' J'' :=
  FurtherNotions.areJoinedByRegularChoices_trans H H'

/-- Strong admissibility, asked of the first diagram, holds for the last one too: it is the same
embedded diagram. -/
theorem isAdmissibleFor_of_areJoined (H : AreJoinedByRegularChoices s D J D' J') :
    D.IsAdmissibleFor Flavour.minus s ∧ D'.IsAdmissibleFor Flavour.minus s :=
  ⟨H.1, (areJoinedByRegularChoices_symm H).1⟩

/-- The path between joined choices is regular all the way, not only at its ends: each of its stages
is joined to the start. -/
theorem exists_stages (H : AreJoinedByRegularChoices s D J D' J') :
    ∃ (E : ℝ → AnalyticDiagram X.orientation) (K : ∀ t, (E t).StructurePath)
      (h : ∀ t, D.Surface ≃ₜ (E t).Surface) (F : ∀ t, D.SymProduct → (E t).SymProduct),
      (⟨E 0, K 0⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D, J⟩ ∧
      (⟨E 1, K 1⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D', J'⟩ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, AgreeUpToStructure D (E t) (h t) (F t) ∧
        AreJoinedByRegularChoices s D J (E t) (K t)) ∧
      DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (E t).Surface) (fun t => h t)
        (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Set.Icc (0 : ℝ) 1) Set.univ ∧
      DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
        (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
        (Y := fun p => (E p.1).SymProduct) (fun p => F p.1) (fun p => K p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ :=
  FurtherNotions.exists_stages_areJoinedByRegularChoices H

/-- The matching of the generators of one diagram with themselves is the identity. -/
theorem sameGenerators_refl :
    sameGenerators f s (Homeomorph.refl D.Surface) = LinearMap.id := by
  refine (levelMap_pointCoefficient_equiv (Equiv.refl _) (fun x y => ?_) f.levels).trans ?_
  · refine (carries_id_iff x.1.1 y.1.1).trans ⟨fun h => Subtype.ext (Subtype.ext h), ?_⟩
    rintro rfl
    rfl
  · ext
    simp

/-- The identity of the embedded surface is determined. -/
theorem homeomorph_unique {h k : D.Surface ≃ₜ D'.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h)
    (hk : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' k) : h = k :=
  FurtherNotions.eq_of_isImageDiagram hh hk

/-- **The data do not move**: for joined choices the identity of the embedded surface takes the
marked points, the open set and the area form of the one to those of the other. -/
theorem data_eq_of_areJoined (H : AreJoinedByRegularChoices s D J D' J')
    {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h) :
    h '' D.marked = D'.marked ∧
      (∀ x y, Carries h x y → (x ∈ D.nearDiagonal ↔ y ∈ D'.nearDiagonal)) ∧
      ∀ (p : D.Surface) (v w : ℂ),
        D'.metric.inner (h p) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p v))
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p w) = D.metric.inner p (Complex.I * v) w := by
  obtain ⟨⟨k, F, hk, hF, hm, hV, hg⟩, -⟩ := last_choices H
  obtain rfl := homeomorph_unique hk hh
  refine ⟨hm, fun x y hxy => ?_, hg⟩
  obtain ⟨p, σ, rfl, hp⟩ := hF x
  obtain ⟨q, τ, hq, rfl⟩ := hxy
  obtain ⟨ρ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hq
  rw [← hV, Set.mem_preimage, ← hp, (SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨(τ.trans ρ.symm).trans σ.symm, ?_⟩]
  ext
  simp

end General

/-! ### Smooth dependence -/

/-- On the plane the fields `r p • i` depend smoothly on `p` if and only if `r` is smooth. -/
theorem dependsSmoothly_smul_I_iff (r : ℝ → ℝ) (T : Set ℝ) :
    DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun _ => ℂ) (fun _ => id)
      (fun p _ => r p • Complex.I • ContinuousLinearMap.id ℝ ℂ) T Set.univ ↔
      ContDiffOn ℝ ∞ r T := by
  refine ⟨fun ⟨K, hK, h⟩ => ?_, fun h => ⟨fun p _ => r p • Complex.I • ContinuousLinearMap.id ℝ ℂ,
    fun p _ z _ v => by simp, Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2 ⟨?_, ?_⟩⟩⟩
  · have h₁ := (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.1
      (h.comp ((contMDiff_id (I := 𝓘(ℝ, ℝ))).prodMk
        (contMDiff_const (c := (⟨0, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)))).contMDiffOn
          fun t ht => ⟨ht, Set.mem_univ _⟩)).2
    refine (Complex.imCLM.contDiff.comp_contDiffOn h₁.contDiffOn).congr fun t ht => ?_
    have h₂ := hK t ht 0 (Set.mem_univ _) (1 : ℂ)
    rw [mfderiv_id] at h₂
    exact (by simp : r t = (r t • (Complex.I * 1)).im).trans (congrArg Complex.im h₂.symm)
  · exact ((Bundle.contMDiff_proj _).comp contMDiff_snd).contMDiffOn
  · exact (h.contMDiffOn.comp contMDiffOn_fst fun q hq => hq.1).smul
      ((Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ).contMDiff.comp
        ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp contMDiff_snd)).contMDiffOn

/-- Non-example: the complex structure of the plane may not jump to its opposite. -/
theorem not_dependsSmoothly_jump :
    ¬ DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun _ => ℂ) (fun _ => id)
      (fun p _ => (if p = 0 then (1 : ℝ) else -1) • Complex.I • ContinuousLinearMap.id ℝ ℂ)
      (Set.Icc (0 : ℝ) 1) Set.univ := fun h => by
  obtain ⟨p, -, hp⟩ := isPreconnected_Icc.intermediate_value (Set.right_mem_Icc.2 zero_le_one)
    (Set.left_mem_Icc.2 zero_le_one) ((dependsSmoothly_smul_I_iff _ _).1 h).continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by simp)
  by_cases h₀ : p = 0 <;> simp [h₀] at hp

/-- **The fields may not jump**: where the maps are local diffeomorphisms, what is read at a point
is determined and continuous in the parameter. -/
theorem continuousOn_of_dependsSmoothly {P E Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Z]
    [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z] {E' Y : P → Type*} [∀ p, NormedAddCommGroup (E' p)]
    [∀ p, NormedSpace ℝ (E' p)] [∀ p, TopologicalSpace (Y p)] [∀ p, ChartedSpace (E' p) (Y p)]
    {F : ∀ p, Z → Y p}
    {N : ∀ p (y : Y p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y}
    {T : Set P} {A : Set Z} (h : DependsSmoothly (E := E) (E' := E') F N T A) {z : Z} (hz : z ∈ A)
    (hF : ∀ p ∈ T, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E' p) ∞ (F p) z)
    {k : P → TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z}
    (hk : ∀ p ∈ T, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z (k p v) =
      N p (F p z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z v)) : ContinuousOn k T := by
  obtain ⟨K, hK, hs⟩ := h
  have hkK : ∀ p ∈ T, ∀ v, k p v = K p z v := fun p hp v =>
    ((hF p hp).mfderivToContinuousLinearEquiv (by simp)).injective
      ((hk p hp v).trans (hK p hp z hz v).symm)
  have hv : ∀ v, ContinuousOn (fun p => k p v) T := fun v => by
    let e := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) z).continuousLinearEquivAt ℝ z
      (FiberBundle.mem_baseSet_trivializationAt' z)
    have h₁ : ContinuousOn (fun p => (⟨z, K p z v⟩ : TangentBundle 𝓘(ℝ, E) Z)) T :=
      hs.continuousOn.comp (f := fun p => (p, (⟨z, v⟩ : TangentBundle 𝓘(ℝ, E) Z))) (by fun_prop)
        fun p hp => ⟨hp, hz⟩
    refine ContinuousOn.congr (fun p hp => ?_) (hkK · · v)
    have h₂ := ((FiberBundle.continuousWithinAt_totalSpace E _).1 (h₁ p hp)).2
    exact ((e.symm.continuous.continuousAt.comp_continuousWithinAt h₂).congr
      (fun q _ => (e.symm_apply_apply (K q z v)).symm) (e.symm_apply_apply (K p z v)).symm)
  exact continuousOn_clm_apply (E := E) (F := E).2 hv

/-- **The complex structure may not jump** on the way between joined choices: read at a point of the
surface of `D`, it is continuous in `t`. -/
theorem exists_continuousOn_structure {X : BasedThreeManifold}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {D D' : AnalyticDiagram X.orientation}
    {J : D.StructurePath} {J' : D'.StructurePath} (H : AreJoinedByRegularChoices s D J D' J') :
    ∃ (E : ℝ → AnalyticDiagram X.orientation) (h : ∀ t, D.Surface ≃ₜ (E t).Surface),
      E 0 = D ∧ E 1 = D' ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D (E t) (h t)) ∧
      ∀ z (j : ℝ → TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) z (j t v) =
          (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) z v)) → ContinuousOn j (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨-, E, K, h, F, h0, h1, H, hl, hj, -⟩ := H
  exact ⟨E, h, congrArg Sigma.fst h0, congrArg Sigma.fst h1, fun t ht => (H t ht).1.1, fun z j =>
    continuousOn_of_dependsSmoothly hj (Set.mem_univ z) fun t ht => (hl t ht).1 z⟩

/-! ### Discs that are cut out transversally or not -/

section Plane

open PlaneModel FloerTheory.StripExamples StatementNotions.PlaneDiscs RationalAxis

/-- Example: between the real axis and the unit circle all discs are cut out transversally. -/
theorem hasRegularLowDiscs_bigon :
    HasRegularLowDiscs axis arc corners (complexStructurePath (SymmetricProductSpace ℂ 1)) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ - - -
  obtain ⟨e, he⟩ := exists_classEquiv axis arc x y
  obtain ⟨φ, rfl⟩ := e.surjective φ
  have h := realAxisTorus_inter_puncturedCircleTorus.symm.subset
  exact (he φ).2.2.2 (isTransverseClass_bigon (h hx) (h hy) φ)

/-- Non-example: if the axis has a spike at the origin, the bigon, of index one, is not. -/
theorem not_hasRegularLowDiscs_spiked :
    ¬ HasRegularLowDiscs spikedAxis arc corners
      (complexStructurePath (SymmetricProductSpace ℂ 1)) := fun h => by
  obtain ⟨x, hx, y, hy, φ, hμ, -, -, hφ⟩ := exists_bigon
  exact hφ (h x hx y hy φ 1 le_rfl hμ)

/-- Non-example: at the crossing of the imaginary axis and the rational points of the real axis the
constant disc, of index zero, is not cut out transversally. -/
theorem not_hasRegularLowDiscs_constant :
    ¬ HasRegularLowDiscs rationalAxis imaginaryAxis {SymmetricProductSpace.mk 0}
      (complexStructurePath (SymmetricProductSpace ℂ 1)) := fun h => by
  obtain ⟨φ, hμ, -, hφ⟩ := exists_constant
  exact hφ (h _ rfl _ rfl φ 0 zero_le_one hμ)

end Plane

/-! ### Diagrams that are not joined -/

/-- Non-example: a generic path of a diagram that is weakly and not strongly admissible. -/
theorem exists_not_areJoinedByRegularChoices_self :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.hat s),
      ¬ AreJoinedByRegularChoices s n.diagram n.path n.diagram n.path :=
  ⟨_, _, FloerTheory.SphereCircleVertex.radialVertex,
    fun h => FloerTheory.SphereCircleVertex.not_isAdmissibleFor_minus h.1⟩

open ConjugateTorus (cliffordSphere) in
/-- Non-example: diagrams of the three-sphere that differ in the basepoint alone. -/
theorem exists_not_areJoinedByRegularChoices_basepoint :
    ∃ D D' : AnalyticDiagram cliffordSphere.orientation,
      ∀ s J J', ¬ AreJoinedByRegularChoices (X := cliffordSphere) s D J D' J' := by
  obtain ⟨D, D', h, -, -, -, -, hc, -, -, hne⟩ := exists_diagrams_ne_basepoint
  refine ⟨D, D', fun s J J' H => hne ?_⟩
  obtain ⟨⟨k, F, hk, -⟩, -⟩ := last_choices (X := cliffordSphere) H
  rw [← hk.2.2.2.2.2.2]
  exact D'.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hc D.basepoint).trans (congrFun hk.2.2.2.1 D.basepoint).symm)

/-! ### A moving complex structure -/

section Torus

open MovingTorus
open StabilisationExample (baseSphere torusEmbed)
open FloerTheory.StabilisationValue

/-- **The complex structure moves**: on the torus of the three-sphere it goes along a path to one
for which the identity of the embedded surface is not holomorphic. -/
theorem exists_areJoinedByRegularChoices_not_holomorphic
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (D D' : AnalyticDiagram baseSphere.orientation) (J : D.StructurePath)
      (J' : D'.StructurePath), AreJoinedByRegularChoices (X := baseSphere) s D J D' J' ∧
        ∀ h : D.Surface ≃ₜ D'.Surface,
          IsImageDiagram (X := baseSphere) (X' := baseSphere)
            (Diffeomorph.refl (𝓡 3) baseSphere.carrier ∞) D D' h →
          ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := by
  refine ⟨record 0, record 1, recordPath 0, recordPath 1, areJoinedByRegularChoices_record s 1,
    fun h hh => ?_⟩
  rw [homeomorph_unique (X := baseSphere) hh (agreeUpToStructure_record 1).1]
  exact FloerTheory.TorusTwist.not_mdifferentiable_twist (neg_ne_zero.2 one_ne_zero)

/-- The records have a generator of each structure, the crossing of the two circles. -/
theorem nonempty_spinGenerators_record (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)
    (a : ℝ) : Nonempty ((record a).spinGenerators s) := by
  let c : Circle := Circle.exp Real.pi
  let p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk c c
  refine ⟨⟨⟨SymmetricProductSpace.mk p, ⟨p, fun _ => ⟨c, rfl⟩, rfl⟩, p, fun _ => ⟨c, rfl⟩, rfl⟩,
    p, rfl, ?_⟩⟩
  have key : ∀ (α β : Fin 1 → Circle → baseSphere.carrier) (z : baseSphere.carrier)
      (x : Fin 1 → baseSphere.carrier),
      (α = fun i => torusEmbed ∘ TorusSphereMaps.lowerCircle i) →
      (β = fun i => torusEmbed ∘ TorusSphereMaps.upperCircle i) →
      z = torusEmbed (AngleTorus.mk 1 1) → x = torusEmbed ∘ p →
      IsGeneratorSpinClass (record a).lowerBody (record a).upperBody α β z x s := by
    rintro _ _ _ _ rfl rfl rfl rfl
    refine CliffordGradient.isGeneratorSpinClass_of_pos (range_torusEmbed_lowerCircle 0)
      (range_torusEmbed_upperCircle 0) ?_ ?_ ?_ ?_
      ((range_torusEmbed_lowerCircle 0).subset ⟨c, rfl⟩)
      ((range_torusEmbed_upperCircle 0).subset ⟨c, rfl⟩) s <;>
    simp [StabilisationExample.coe_torusEmbed]
  exact key _ _ _ _ (funext fun i => congrArg (torusEmbed ∘ ·) ((isTwist a).lower i))
    (funext fun i => congrArg (torusEmbed ∘ ·) ((isTwist a).upper i))
    (congrArg torusEmbed (isTwist a).basepoint) (congrArg (torusEmbed ∘ ·)
      (funext fun _ => FloerTheory.TorusTwist.twist_eq_self_of_snd a rfl))

/-- No disc of a record is counted. -/
theorem levelCount_record {a : ℝ} (J : (record a).StructurePath) (x y : (record a).Generator)
    (n : ℤ) : levelCount SymmetricProductSpace.mk (Set.range ∘ (record a).lower)
      (Set.range ∘ (record a).upper) (record a).basepoint J (x.1 : (record a).SymProduct) y.1 n =
        0 :=
  levelCount_stabilisedBase J ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ n

/-- **The map of the moving complex structure** that `[x, i] ↦ [x, i]` induces is bijective.  It
carries the class of the crossing at each level to the class of the crossing at that level, which is
not zero. -/
theorem exists_inducesOnHomology_torus (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) (a : ℝ) :
    ∃ (h : (record 0).Surface ≃ₜ (record a).Surface)
        (m : (record 0).homology (recordPath 0) f ((record 0).spinGenerators s) →ₗ[(ZMod 2)[X]]
          (record a).homology (recordPath a) f ((record a).spinGenerators s)),
      IsImageDiagram (X := baseSphere) (X' := baseSphere)
        (Diffeomorph.refl (𝓡 3) baseSphere.carrier ∞) (record 0) (record a) h ∧
      InducesOnHomology (sameGenerators (X := baseSphere) f s h) m ∧ Function.Bijective m ∧
      ∀ (x : (record 0).spinGenerators s) (y : (record a).spinGenerators s) (j : f.levels),
        m (singleClass (fun u v => levelCount_record (recordPath 0) u.1 v.1) x j) =
            singleClass (fun u v => levelCount_record (recordPath a) u.1 v.1) y j ∧
          singleClass (fun u v => levelCount_record (recordPath a) u.1 v.1) y j ≠ 0 := by
  have hc : ∀ (b : ℝ) (x : (record b).spinGenerators s),
      (x.1.1 : SymmetricProductSpace AngleTorus 1) = StabilisedVertex.crossing :=
    fun b x => StabilisedVertex.coe_generator ⟨x.1.1, x.1.2⟩
  have hsub : ∀ b : ℝ, Subsingleton ((record b).spinGenerators s) := fun b =>
    ⟨fun u v => Subtype.ext (Subtype.ext ((hc b u).trans (hc b v).symm))⟩
  have := hsub 0
  have := hsub a
  have hxy : ∀ (x : (record 0).spinGenerators s) (y : (record a).spinGenerators s),
      Carries (FloerTheory.TorusTwist.twistDiffeo a).symm.toHomeomorph x.1.1 y.1.1 := fun x y =>
    ⟨fun _ => AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi), Equiv.refl _, (hc 0 x).symm,
      (congrArg SymmetricProductSpace.mk (funext fun _ =>
        FloerTheory.TorusTwist.twist_eq_self_of_snd (-a) rfl)).trans (hc a y).symm⟩
  obtain ⟨x₀⟩ := nonempty_spinGenerators_record s 0
  obtain ⟨y₀⟩ := nonempty_spinGenerators_record s a
  obtain ⟨m, hm, hb⟩ := FloerTheory.MovingStructure.exists_bijective_inducesOnHomology
    (G := (record 0).spinGenerators s) (G' := (record a).spinGenerators s)
    ⟨fun _ => y₀, fun _ => x₀, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    f.levels (fun u v => levelCount_record (recordPath 0) u.1 v.1)
    (fun u v => levelCount_record (recordPath a) u.1 v.1)
    (c := pointCoefficient fun x y =>
      Carries (FloerTheory.TorusTwist.twistDiffeo a).symm.toHomeomorph x.1.1 y.1.1)
    (congrArg pointCoefficient (funext fun x => funext fun y =>
      propext ⟨fun _ => Subsingleton.elim _ _, fun _ => hxy x y⟩))
  exact ⟨_, m, (agreeUpToStructure_record a).1, hm, hb, fun x y j =>
    ⟨apply_single _ _ hm (hxy x y) (fun _ _ => Subsingleton.elim _ _) j,
      singleClass_ne_zero _ y j⟩⟩

end Torus

end FloerAnalysis.SmallPerturbationSanity
