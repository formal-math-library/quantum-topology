/-
Tests for spin structures on vector bundles.
-/
import Canon.FurtherNotions.Agreement.SpinStructure
import Canon.Lemmas.HigherFusion.FusionTwo.SpinRotation
import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.FurtherNotions.Agreement.SpinProjectivePlane
import Canon.Lemmas.FurtherNotions.SpinReduction.Reflections
import Canon.Lemmas.StringGroup.PathComponents
import Canon.Manifold.SpinStructure.Sanity
import Canon.Models.TangentOrientationChart
import Canon.Topology.FiberBundle.BorelConstruction.Sanity
import Canon.Topology.VectorBundle.Oriented

/-!
# Tests for spin structures on vector bundles

* The isomorphism of a spin structure turns vectors by rotations, and on every fibre it is a linear
  isomorphism of `ℝⁿ`.
* A framing of a vector bundle gives a spin structure.
* A spin structure gives an orientation of the vector bundle, and on the tangent bundle one of the
  manifold.  So the tangent bundle of the Klein bottle has none.
* On the tangent bundle of a connected oriented manifold there are as many as spin structures in
  cohomological form: two on the circle, one on the three-sphere, none on the complex projective
  plane.
-/

namespace FurtherNotions.VectorBundleSpinStructureSanity

open Bundle InnerProductSpace Module MulOpposite PrincipalBundle Topology

universe u

attribute [local instance high] spinVectorAction SemigroupAction.toSMul MulAction.toSemigroupAction

/-- The spin group acts continuously on `ℝⁿ`. -/
theorem continuousSMul_spin (n : ℕ) :
    ContinuousSMul (spin (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)) where
  continuous_smul := by
    have h : Continuous fun x : spin (EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
        ∑ j, x.2 j • spinAd x.1 (EuclideanSpace.single j 1) := by
      refine continuous_finsetSum _ fun j _ => ((PiLp.continuous_apply 2 _ j).comp
        continuous_snd).smul ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      exact ((continuous_apply j).comp ((continuous_apply i).comp
        HigherFusion.continuous_spinMatrix)).comp continuous_fst
    refine h.congr fun x => ?_
    simp only [← map_smul, ← map_sum]
    exact congrArg (spinAd x.1) (by simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x.2)

section General

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The isomorphism of a spin structure turns vectors: `Φ [p · g, v] = Φ [p, g v g⁻¹]`. -/
theorem toBundle_smul (σ : VectorBundleSpinStructure.{u} F E) (p : σ.principal.E)
    (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) (v : EuclideanSpace ℝ (Fin (finrank ℝ F))) :
    σ.toBundle (.mk _ (op g • p, v)) = σ.toBundle (.mk _ (p, spinAd g v)) :=
  congrArg σ.toBundle (BorelConstructionSanity.mk_smul_eq σ.principal p g v)

/-- On the fibre over the image of a point of `P` the isomorphism is a linear isomorphism of
`ℝⁿ`. -/
theorem exists_linearEquiv (σ : VectorBundleSpinStructure.{u} F E) (p : σ.principal.E) :
    ∃ L : EuclideanSpace ℝ (Fin (finrank ℝ F)) ≃ₗ[ℝ] E (σ.principal.proj p),
      ∀ v, σ.toBundle (.mk _ (p, v)) = ⟨σ.principal.proj p, L v⟩ := by
  obtain ⟨L, hL⟩ := σ.isAssociatedIso.2 p
  refine ⟨LinearEquiv.ofBijective L ⟨fun v w h => ?_, fun y => ?_⟩, hL⟩
  · have h1 : σ.toBundle (.mk _ (p, v)) = σ.toBundle (.mk _ (p, w)) := by rw [hL, hL, h]
    exact (BorelConstructionSanity.bijOn_mk_right σ.principal p).injOn trivial trivial
      (σ.isAssociatedIso.1.injective h1)
  · obtain ⟨z, hz⟩ := σ.isAssociatedIso.1.surjective ⟨σ.principal.proj p, y⟩
    obtain ⟨⟨q, w⟩, rfl⟩ := BorelConstructionSanity.surjective_mk σ.principal z
    obtain ⟨L', hL'⟩ := σ.isAssociatedIso.2 q
    have hq : σ.principal.proj q = σ.principal.proj p :=
      congrArg TotalSpace.proj ((hL' w).symm.trans hz)
    have hw : BorelConstruction.mk σ.principal (q, w) ∈ σ.principal.associatedBundle
        (EuclideanSpace ℝ (Fin (finrank ℝ F))) ⁻¹' {σ.principal.proj p} := hq
    obtain ⟨v, -, hv⟩ := (BorelConstructionSanity.bijOn_mk_right σ.principal p).surjOn hw
    refine ⟨v, TotalSpace.mk_inj.1 ((hL v).symm.trans ?_)⟩
    exact (congrArg σ.toBundle hv).trans hz

/-- The orientation of a fibre that a point of `P` over it gives does not depend on the point. -/
theorem orientation_eq (σ : VectorBundleSpinStructure.{u} F E) {x : B} {p q : σ.principal.E}
    (hp : σ.principal.proj p = x) (hq : σ.principal.proj q = x)
    {b c : Basis (Fin (finrank ℝ F)) ℝ (E x)}
    (hb : ∀ i, σ.toBundle (.mk _ (p, EuclideanSpace.single i 1)) = ⟨x, b i⟩)
    (hc : ∀ i, σ.toBundle (.mk _ (q, EuclideanSpace.single i 1)) = ⟨x, c i⟩) :
    b.orientation = c.orientation := by
  subst hp
  obtain ⟨g, rfl⟩ := σ.principal.exists_smul_eq hq.symm
  obtain ⟨L, hL⟩ := exists_linearEquiv σ p
  let S : EuclideanSpace ℝ (Fin (finrank ℝ F)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    LinearEquiv.ofIsUnitDet (v := (EuclideanSpace.basisFun _ ℝ).toBasis)
      (v' := (EuclideanSpace.basisFun _ ℝ).toBasis) (f := spinAd g) (by
        rw [LinearMap.det_toMatrix, SpinReduction.det_spinAd_eq_one]; exact isUnit_one)
  have h1 : b = (EuclideanSpace.basisFun _ ℝ).toBasis.map L := Basis.eq_of_apply_eq fun i =>
    TotalSpace.mk_inj.1 ((hb i).symm.trans (by rw [hL]; simp))
  have h2 : c = ((EuclideanSpace.basisFun _ ℝ).toBasis.map S).map L := Basis.eq_of_apply_eq fun i =>
    TotalSpace.mk_inj.1 ((hc i).symm.trans (by rw [toBundle_smul, hL]; simp [S]))
  rw [h1, h2, Basis.orientation_map, Basis.orientation_map _ L, Basis.orientation_map,
    (Orientation.map_eq_iff_det_pos _ S (by simp)).2 (by
      rw [show ((S : _ →ₗ[ℝ] _)) = spinAd g from rfl, SpinReduction.det_spinAd_eq_one]
      exact one_pos)]

/-- Over every point of the base a spin structure has a basis of the fibre that is the image of the
standard basis of `ℝⁿ`. -/
theorem exists_basis (σ : VectorBundleSpinStructure.{u} F E) (x : B) :
    ∃ b : Basis (Fin (finrank ℝ F)) ℝ (E x), ∃ p, σ.principal.proj p = x ∧
      ∀ i, σ.toBundle (.mk _ (p, EuclideanSpace.single i 1)) = ⟨x, b i⟩ := by
  obtain ⟨p, rfl⟩ := σ.principal.surjective_proj x
  obtain ⟨L, hL⟩ := exists_linearEquiv σ p
  exact ⟨(EuclideanSpace.basisFun _ ℝ).toBasis.map L, p, rfl, fun i => by rw [hL]; simp⟩

/-- Near every point of the base the bundle has a chart in which the isomorphism of a spin structure
is constant: over each point `b` some point `p` of `P` gives the classes `[p, v]` the coordinates
`ι v`. -/
theorem exists_chart (σ : VectorBundleSpinStructure.{u} F E) (b₀ : B) :
    ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), b₀ ∈ e.baseSet ∧
      ∃ ι : EuclideanSpace ℝ (Fin (finrank ℝ F)) ≃L[ℝ] F, ∀ b ∈ e.baseSet, ∃ p,
        σ.principal.proj p = b ∧ ∀ v, e (σ.toBundle (.mk _ (p, v))) = (b, ι v) := by
  have := continuousSMul_spin (finrank ℝ F)
  obtain ⟨t, hb₀, ht⟩ := σ.principal.exists_trivialization b₀
  obtain ⟨T, hT, hTt⟩ := BorelConstructionSanity.exists_trivialization_apply_mk
    (F := EuclideanSpace ℝ (Fin (finrank ℝ F))) t ht
  obtain ⟨ι⟩ : Nonempty (EuclideanSpace ℝ (Fin (finrank ℝ F)) ≃L[ℝ] F) := by
    obtain ⟨p₀, rfl⟩ := σ.principal.surjective_proj b₀
    obtain ⟨L₀, -⟩ := exists_linearEquiv σ p₀
    let K := ((trivializationAt F E (σ.principal.proj p₀)).continuousLinearEquivAt ℝ
      (σ.principal.proj p₀) (FiberBundle.mem_baseSet_trivializationAt F E _)).toLinearEquiv
    exact ⟨(L₀.trans K).toContinuousLinearEquiv⟩
  let Φ := σ.isAssociatedIso.1.homeomorph
  have hproj : σ.principal.associatedBundle (EuclideanSpace ℝ (Fin (finrank ℝ F))) ∘ Φ.symm =
      π F E := funext fun z => by
    obtain ⟨a, rfl⟩ := Φ.surjective z
    obtain ⟨⟨p, v⟩, rfl⟩ := BorelConstructionSanity.surjective_mk σ.principal a
    obtain ⟨L, hL⟩ := exists_linearEquiv σ p
    rw [Function.comp_apply, Φ.symm_apply_apply]
    exact (congrArg TotalSpace.proj (hL v)).symm
  have hcast : ∀ (f : TotalSpace F E → B) (_ : f = π F E) (e : Trivialization F f),
      ∃ e' : Trivialization F (π F E), e'.baseSet = e.baseSet ∧ ∀ z, e' z = e z := by
    rintro _ rfl e
    exact ⟨e, rfl, fun _ => rfl⟩
  obtain ⟨e, he, heT⟩ := hcast _ hproj
    ((T.compHomeomorph Φ.symm).transFiberHomeomorph ι.toHomeomorph)
  have key : ∀ b ∈ e.baseSet, ∃ p, σ.principal.proj p = b ∧
      ∀ v, e (σ.toBundle (.mk _ (p, v))) = (b, ι v) := fun b hb => by
    have hbt : b ∈ t.baseSet := hT ▸ (he ▸ hb)
    refine ⟨t.toOpenPartialHomeomorph.symm (b, 1), t.proj_symm_apply' hbt, fun v => ?_⟩
    have h1 : Φ.symm (σ.toBundle (.mk _ (t.toOpenPartialHomeomorph.symm (b, 1), v))) =
        .mk _ (t.toOpenPartialHomeomorph.symm (b, 1), v) := Φ.symm_apply_apply _
    have h2 := hTt (t.toOpenPartialHomeomorph.symm (b, 1)) v (by rwa [t.proj_symm_apply' hbt])
    rw [t.apply_symm_apply' hbt, t.proj_symm_apply' hbt, one_smul] at h2
    rw [heT]
    exact (congrArg (fun z => ((T z).1, ι (T z).2)) h1).trans (by rw [h2])
  refine ⟨e, ⟨fun b hb => ?_⟩, he ▸ (show b₀ ∈ T.baseSet from hT ▸ hb₀), ι, key⟩
  obtain ⟨p, rfl, hp⟩ := key b hb
  obtain ⟨L, hL⟩ := exists_linearEquiv σ p
  have h : ∀ y, (e ⟨σ.principal.proj p, y⟩).2 = (L.symm.trans ι.toLinearEquiv) y := fun y => by
    obtain ⟨v, rfl⟩ := L.surjective y
    rw [← hL, hp]
    simp
  exact ⟨fun x y => by simp only [h, map_add], fun c x => by simp only [h, map_smul]⟩

/-- **A spin structure on a vector bundle gives an orientation.** -/
theorem existsUnique_orientation (σ : VectorBundleSpinStructure.{u} F E) :
    ∃! o : VectorBundleOrientation F E, σ.Induces o.orientation := by
  choose β q hq hβ using exists_basis σ
  have hb : ∀ p : σ.principal.E, ∃ b : Basis (Fin (finrank ℝ F)) ℝ (E (σ.principal.proj p)),
      b.orientation = (β (σ.principal.proj p)).orientation ∧
        ∀ i, σ.toBundle (.mk _ (p, EuclideanSpace.single i 1)) = ⟨σ.principal.proj p, b i⟩ :=
    fun p => by
      obtain ⟨L, hL⟩ := exists_linearEquiv σ p
      have h : ∀ i, σ.toBundle (.mk _ (p, EuclideanSpace.single i 1)) =
          ⟨σ.principal.proj p, (EuclideanSpace.basisFun _ ℝ).toBasis.map L i⟩ := fun i => by
        rw [hL]; simp
      exact ⟨_, orientation_eq σ rfl (hq _) h (hβ _), h⟩
  refine ⟨⟨fun x => (β x).orientation, fun b₀ => ?_⟩, hb, fun o ho => ?_⟩
  · obtain ⟨e, he, hb₀, ι, h⟩ := exists_chart σ b₀
    refine ⟨e, he, hb₀, (EuclideanSpace.basisFun _ ℝ).toBasis.map ι.toLinearEquiv, fun b hb' => ?_⟩
    obtain ⟨p, rfl, hp⟩ := h b hb'
    obtain ⟨c, hc, hcp⟩ := hb p
    rw [← hc, ← Basis.orientation_map]
    congr 1
    refine Basis.eq_of_apply_eq fun i => ?_
    have h1 := congrArg Prod.snd (hp (EuclideanSpace.single i 1))
    rw [hcp] at h1
    simpa using h1
  · have hext : ∀ x, o.orientation x = (β x).orientation := fun x => by
      obtain ⟨p, rfl⟩ := σ.principal.surjective_proj x
      obtain ⟨c, hc, hcp⟩ := hb p
      obtain ⟨d, hd, hdp⟩ := ho p
      rw [← hd, ← hc]
      exact orientation_eq σ rfl rfl hdp hcp
    obtain ⟨o, _⟩ := o
    simpa using funext hext

end General

section Examples

/-- Example. **A framing of a vector bundle gives a spin structure**, with a global section of `P`
whose frames are the framing. -/
theorem exists_of_framing {B : Type} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (Ψ : B × EuclideanSpace ℝ (Fin (finrank ℝ F)) ≃ₜ TotalSpace F E)
    (hΨ : ∀ b, ∃ L : EuclideanSpace ℝ (Fin (finrank ℝ F)) →ₗ[ℝ] E b, ∀ v, Ψ (b, v) = ⟨b, L v⟩) :
    ∃ (σ : VectorBundleSpinStructure.{0} F E) (s : C(B, σ.principal.E)),
      ∀ b v, σ.toBundle (.mk _ (s b, v)) = Ψ (b, v) := by
  have := isTopologicalGroup_spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))
  have := continuousSMul_spin (finrank ℝ F)
  obtain ⟨h, hh⟩ := BorelConstructionSanity.exists_homeomorph_trivial B
    (spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) (EuclideanSpace ℝ (Fin (finrank ℝ F)))
  refine ⟨⟨PrincipalBundle.trivial B _, Ψ ∘ h, (h.trans Ψ).isHomeomorph, fun p => ?_⟩,
    ⟨fun b => (b, 1), by fun_prop⟩, fun b v => ?_⟩
  · obtain ⟨L, hL⟩ := hΨ p.1
    exact ⟨L ∘ₗ spinAd p.2, fun v => (congrArg Ψ (hh p.1 p.2 v)).trans (hL _)⟩
  · exact congrArg Ψ ((hh b 1 v).trans (by rw [one_smul]))

open scoped Manifold in
/-- A spin structure on the tangent bundle of a manifold gives an orientation of the manifold. -/
theorem exists_manifoldOrientation {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (σ : VectorBundleSpinStructure.{u} V (TangentSpace I : M → Type _)) :
    ∃ o : Manifold.Orientation I M, σ.Induces o.toFun := by
  obtain ⟨o, ho, -⟩ := existsUnique_orientation σ
  let o' : TangentOrientation I M (finrank ℝ V) := ⟨o.orientation, fun x₀ => by
    obtain ⟨e, he, hx₀, ι, h⟩ := exists_chart σ x₀
    refine ⟨e.baseSet, e.open_baseSet.mem_nhds hx₀, fun i x => e.toOpenPartialHomeomorph.symm
      (x, ι (EuclideanSpace.single i 1)), fun i => ?_, true, fun x hx => ?_⟩
    · exact e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun x hx => e.mem_target.2 hx
    · obtain ⟨p, rfl, hp⟩ := h x hx
      obtain ⟨b, hb, hbp⟩ := ho p
      have h1 : ∀ i, e.toOpenPartialHomeomorph.symm
          (σ.principal.proj p, ι (EuclideanSpace.single i 1)) = ⟨σ.principal.proj p, b i⟩ :=
        fun i => by
          rw [← hbp, ← hp]
          exact e.left_inv (e.mem_source.2 (by rw [hbp]; exact hx))
      exact ⟨b, fun i => ⟨congrArg TotalSpace.proj (h1 i),
        (congrArg (fun z : TangentBundle I M => (z.2 : V)) (h1 i)).symm⟩, by simpa using hb⟩⟩
  exact ⟨o'.toChartOrientation, ho⟩

open scoped Manifold in
/-- Non-example. The tangent bundle of the Klein bottle has no spin structure, as the Klein bottle
is not orientable. -/
theorem isEmpty_kleinBottle : IsEmpty (VectorBundleSpinStructure.{u} (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡∂ 2) : Manifold.KleinBottle → Type _)) :=
  ⟨fun σ => Manifold.KleinBottle.not_isOrientable
    ((exists_manifoldOrientation σ).elim fun o _ => ⟨o⟩)⟩

end Examples

section TangentBundle

open Manifold
open scoped ContDiff

universe v w

/-- Agreement. The tangent bundle of a connected oriented manifold has as many spin structures that
give the orientation, up to sameness, as the manifold has spin structures in cohomological form. -/
theorem natCard_eq {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type w}
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {M : Type v} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {o : Manifold.Orientation I M} (p₀ : OrientedFrameBundle o) :
    Nat.card (Quot fun σ σ' : {σ : VectorBundleSpinStructure.{max u v} V
      (TangentSpace I : M → Type _) // σ.Induces o.toFun} => σ.1.Equivalent σ'.1) =
        Nat.card (SpinStructureB o p₀) :=
  (Nat.card_congr
    (VectorBundleSpinStructure.exists_equiv_spinStructureB.{u, v, w, 0} p₀).choose).symm

attribute [local instance] connectedSpace_sphere

/-- Value. The tangent bundle of the circle has exactly two spin structures that give its
orientation. -/
theorem natCard_circle : Nat.card (Quot fun σ σ' :
    {σ : VectorBundleSpinStructure.{0} (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Type _) //
        σ.Induces (sphereOrientation 1).toFun} => σ.1.Equivalent σ'.1) = 2 :=
  (natCard_eq (circleTangentLoop 1)).trans (SpinStructureB.natCard_circle_eq_two _)

/-- Value. The tangent bundle of the three-sphere has exactly one spin structure that gives its
orientation. -/
theorem natCard_sphere_three : Nat.card (Quot fun σ σ' :
    {σ : VectorBundleSpinStructure.{0} (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Type _) //
        σ.Induces (sphereOrientation 3).toFun} => σ.1.Equivalent σ'.1) = 1 := by
  obtain ⟨p₀, -⟩ := OrientedFrameBundle.exists_proj_eq (sphereOrientation 3) (by simp)
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact (natCard_eq p₀).trans (SpinStructureB.natCard_sphere_three _)

/-- Non-example. The complex projective plane is orientable, but its tangent bundle has no spin
structure. -/
theorem isEmpty_projectivePlane : IsEmpty (VectorBundleSpinStructure.{u} (EuclideanSpace ℝ (Fin 4))
    (TangentSpace (𝓡 4) : Kirby.ProjectivePlane → Type _)) :=
  ⟨fun σ => (exists_manifoldOrientation σ).elim σ.not_induces_projectivePlane⟩

end TangentBundle

end FurtherNotions.VectorBundleSpinStructureSanity
