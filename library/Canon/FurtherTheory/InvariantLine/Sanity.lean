/-
Tests of the lines of invariant sections.
-/
import Canon.ChernSimons.Classical.BorderedField.Witnesses.Discs
import Canon.FurtherTheory.InvariantLine
import Canon.Lemmas.ChernSimons.FiniteLevel.Slab
import Canon.Lemmas.FurtherTheory.ChernSimons.InvariantValue
import Canon.Lemmas.FurtherTheory.ChernSimons.LatitudeLines

/-!
# Tests of the lines of invariant sections

* A section of the bundle determines its quotient by the section over the boundary, and two
  sections differ by one map to the group. Over a disc the sections of the product bundle are the
  graphs of smooth maps; the bundle of four tori over the torus has no section.
* For a compact simply connected group and a form with integral periods a section `q` identifies
  the line of invariant sections with the Wess–Zumino–Witten line of the map `r⁻¹∂q`, and the value
  at `q` and an extension of this map is an isometry with the complex numbers.
* For `SU(2)` at level one and the product bundle over the two-sphere the value of an invariant
  section at the latitude sphere of angle `a` is `exp(-2i(a - sin a cos a))`, if that at the
  constant section is one; so a function with the same value at all sections is not invariant.
-/

namespace FurtherTheory.InvariantLineSanity

noncomputable section

open Bundle MulOpposite Manifold ChernSimons BorderedField WessZuminoWitten LieGroup Metric
open Quaternion UnitQuaternion
open scoped Manifold ContDiff Real

section Sections

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W : BorderedField I G}

/-- A section takes different points to different points. -/
theorem injective_section (q : Section W) : Function.Injective q := fun y y' h => by
  rw [← q.proj_toFun y, h, q.proj_toFun y']

/-- A section determines its quotient by the given section over the boundary. -/
theorem section_ext {q q' : Section W} (h : q.toFun = q'.toFun) : q = q' := by
  have hq : q.quotient = q'.quotient := funext fun x => W.bundle.eq_of_smul_eq_smul
    (p := W.boundarySection x) (by rw [← q.toFun_incl, ← q'.toFun_incl, h])
  cases q
  cases q'
  cases h
  cases hq
  rfl

/-- The quotient is smooth. -/
theorem contMDiff_quotient (q : Section W) : ContMDiff (𝓡 1) I ∞ q.quotient :=
  W.isSmooth.contMDiff_of_smul_eq W.contMDiff_boundarySection
    (q.contMDiff_toFun.comp W.contMDiff_incl) fun x => (q.toFun_incl x).symm

/-- Two sections differ by one smooth map to the group, and so do their quotients. -/
theorem existsUnique_gauge (q q' : Section W) :
    ∃! g : W.carrier → G, ContMDiff W.IY I ∞ g ∧ (∀ y, q' y = op (g y) • q y) ∧
      q'.quotient = q.quotient * (g ∘ W.incl) := by
  choose g hg using fun y => W.bundle.exists_smul_eq ((q.proj_toFun y).trans (q'.proj_toFun y).symm)
  have h : ∀ y, q' y = op (g y) • q y := fun y => (hg y).symm
  refine ⟨g, ⟨W.isSmooth.contMDiff_of_smul_eq q.contMDiff_toFun q'.contMDiff_toFun hg, h,
    Section.quotient_mul h⟩, fun g' hg' => funext fun y => ?_⟩
  exact W.bundle.eq_of_smul_eq_smul ((hg'.2.1 y).symm.trans (h y))

/-- A section times a smooth map to the group is a section. -/
theorem exists_gauge_mul (q : Section W) {g : W.carrier → G} (hg : ContMDiff W.IY I ∞ g) :
    ∃ q' : Section W, ∀ y, q' y = op (g y) • q y :=
  ⟨⟨fun y => op (g y) • q y, W.isSmooth.contMDiff_smul.comp (q.contMDiff_toFun.prodMk hg),
    fun y => (W.bundle.proj_smul _ _).trans (q.proj_toFun y), q.quotient * (g ∘ W.incl),
    fun x => by rw [q.toFun_incl, smul_smul, ← op_mul]; rfl⟩, fun _ => rfl⟩

attribute [local instance] PrincipalBundle.rightMulAction
  TrivialisedFields.isManifold_one_closedBall

/-- The graph of a smooth map from the disc to the group is a section of the product bundle, and its
quotient by the section one over the circle is the restriction of the map. -/
theorem exists_graph [IsTopologicalGroup G] {f : ClosedBall 2 → G} (hf : ContMDiff (𝓡∂ 2) I ∞ f) :
    ∃ q : Section (TrivialisedFields.disc I G), (∀ y, q y = (y, f y)) ∧
      q.quotient = f ∘ ClosedBall.sphereInclusion 1 :=
  ⟨⟨fun y => (y, f y), contMDiff_id.prodMk hf, fun _ => rfl, f ∘ ClosedBall.sphereInclusion 1,
    fun _ => Prod.ext rfl (one_mul _).symm⟩, fun _ => rfl, rfl⟩

/-- Every section of the product bundle over the disc is the graph of a smooth map. -/
theorem eq_graph [IsTopologicalGroup G] (q : Section (TrivialisedFields.disc I G)) :
    ∃ f : ClosedBall 2 → G, ContMDiff (𝓡∂ 2) I ∞ f ∧ ∀ y, q y = (y, f y) :=
  ⟨fun y => (q y).2, contMDiff_snd.comp q.contMDiff_toFun, fun y => Prod.ext (q.proj_toFun y) rfl⟩

end Sections

section FiniteGroup

open ChernSimons.FiniteLevel

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup FiniteLevel.cyclicCharts
  FiniteLevel.isManifold_cyclic

/-- The bundle of four tori over the two-torus, a field of `(ℤ / 4)³`. -/
@[reducible] private def slabField : SurfaceField (𝓡 0) Gauge where
  surface := { carrier := FlatTorus 2, orientation := FlatTorus.orientation 2 }
  EQ := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 2)
  HQ := ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 2))
  IQ := (𝓡 0).prod (𝓡 2)
  bundle := slab
  isSmooth := isSmooth_slab
  connection := 0
  isConnection := isConnection_slab

/-- The bundle of four tori over the two-torus has no section: a non-example. -/
theorem isEmpty_section : IsEmpty (Section slabField.toBordered) := by
  refine ⟨fun q => ?_⟩
  let s : FlatTorus 2 → FlatTorus 2 := fun x => (SlabTotal.pair (q x)).2
  have hs : Continuous s := continuous_snd.comp q.contMDiff_toFun.continuous
  have h4 : ∀ x, (4 : ℕ) • s x = x := q.proj_toFun
  let T : Set (FlatTorus 2) := {u | (4 : ℕ) • u = 0}
  have hT : T.Finite := (Set.Finite.pi' fun _ => AddCircle.finite_torsion 1 four_pos).subset
    fun u hu i => congrFun hu i
  have ht : Continuous fun x : FlatTorus 2 => s ((4 : ℕ) • x) - x :=
    (hs.comp (continuous_nsmul 4)).sub continuous_id
  have hc : PreconnectedSpace (FlatTorus 2) :=
    FlatTorus.proj_surjective.denseRange.preconnectedSpace (FlatTorus.contMDiff_proj 0).continuous
  let τ : FlatTorus 2 := fun _ => ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
  have hτ : (4 : ℕ) • τ = 0 := funext fun _ => by
    show (4 : ℕ) • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have h : s ((4 : ℕ) • τ) - τ = s ((4 : ℕ) • 0) - 0 := isPreconnected_univ.constant_of_mapsTo
    hT.isDiscrete ht.continuousOn (fun x _ => show (4 : ℕ) • (s ((4 : ℕ) • x) - x) = 0 by
      rw [smul_sub, h4, sub_self]) (Set.mem_univ τ) (Set.mem_univ 0)
  have h0 : ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [hτ, smul_zero, sub_zero, sub_eq_self] at h
    exact congrFun h 0
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
  have h1 : ((4 * n : ℤ) : ℝ) = (1 : ℤ) := by
    push_cast
    simp at hn
    linarith
  have := Int.cast_injective h1
  omega

end FiniteGroup

section Lines

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : InvariantQuadraticForm I G} [Fact (HasIntegralPeriods I (form P))] {W : BorderedField I G}

/-- A constant gauge transformation does not change the values. -/
theorem value_mul_const (v : InvariantLine W P) {q q' : Section W} {c : G}
    (h : ∀ y, q' y = op c • q y) (Γ : q.Extension) (Γ' : q'.Extension)
    (hΓ : Γ'.1 = fun y => Γ.1 y * c) : v.value q' Γ' = v.value q Γ := by
  obtain ⟨i⟩ := W.nonempty_index
  rw [v.value_eq contMDiff_const h hΓ i.surface, gaugeForm_const, gaugeForm_const, sub_self, phase,
    AddCircle.coe_zero, AddCircle.toCircle_zero, Circle.coe_one, one_mul]

variable [SimplyConnectedSpace G]

omit [FiniteDimensional ℝ E] in
/-- Over a surface every bundle of a simply connected group has a section that extends the given one
over the boundary. -/
theorem exists_quotient_eq_one [IsTopologicalGroup G] (W : BorderedField I G) :
    ∃ q : Section W, q.quotient = 1 := by
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection W
  exact ⟨⟨f, hf, hfp, 1, fun x => by rw [hfi, Pi.one_apply, op_one, one_smul]⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The map `r⁻¹∂q` of every section `q` extends to the surface. -/
theorem nonempty_extension [IsTopologicalGroup G] (q : Section W) : Nonempty q.Extension := by
  obtain ⟨q₀, h₀⟩ := exists_quotient_eq_one W
  choose g hg using fun y => W.bundle.exists_smul_eq ((q₀.proj_toFun y).trans (q.proj_toFun y).symm)
  exact ⟨⟨g, W.isSmooth.contMDiff_of_smul_eq q₀.contMDiff_toFun q.contMDiff_toFun hg, by
    rw [Section.quotient_mul fun y => (hg y).symm, h₀, one_mul]⟩⟩

variable [T2Space G] [CompactSpace G]

/-- The value at a section and an extension is an isometry with the complex numbers. -/
theorem exists_value_equiv {q : Section W} (Γ : q.Extension) :
    ∃ e : InvariantLine W P ≃ₗᵢ[ℂ] ℂ, ∀ v, e v = v.value q Γ :=
  InvariantLine.exists_value_equiv Γ

/-- A section `q` identifies the line of invariant sections with the Wess–Zumino–Witten line of the
map `r⁻¹∂q`. -/
theorem bijective_eval [IsTopologicalGroup G] (q : Section W) :
    Function.Bijective fun v : InvariantLine W P => v.eval q := by
  obtain ⟨Γ⟩ := nonempty_extension q
  obtain ⟨e, he⟩ := exists_value_equiv (P := P) Γ
  refine ⟨fun v w h => e.injective ?_, fun κ => ⟨e.symm (κ.1 Γ), line_ext Γ ?_⟩⟩
  · rw [he, he]
    exact congrArg (fun κ => κ.1 Γ) h
  · exact (he _).symm.trans (e.apply_symm_apply _)

/-- The invariant sections are a line. -/
theorem finrank_invariantLine [IsTopologicalGroup G] :
    Module.finrank ℂ (invariantLine W P) = 1 := by
  have h : Module.finrank ℂ (invariantLine W P) = Module.finrank ℂ (InvariantLine W P) := by
    unfold InvariantLine
    rfl
  rw [h]
  obtain ⟨q, -⟩ := exists_quotient_eq_one W
  obtain ⟨Γ⟩ := nonempty_extension q
  obtain ⟨e, -⟩ := exists_value_equiv (P := P) Γ
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)

end Lines

section Latitude

attribute [local instance] fact_finrank_eq_three_add_one lieGroup_infty_unitSphere
  Quaternion.simplyConnectedSpace_sphere hasIntegralPeriods_levelForm_one
  PrincipalBundle.rightMulAction

/-- On the product field of `SU(2)` on the two-sphere there is an invariant section whose value at
the graph of the latitude sphere of angle `a` and the constant map one is
`exp(-2i(a - sin a cos a))`. -/
theorem exists_value_latitude :
    ∃ v : InvariantLine (sphereField (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)).toBordered (levelForm 1),
      ∀ (a : ℝ) (q : Section (sphereField (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)).toBordered)
        (Γ : q.Extension), (∀ y, q y = (y, latitudeMap a y)) → (Γ.1 = fun _ => 1) →
          v.value q Γ = phase (-((a - Real.sin a * Real.cos a) / π)) := by
  let W := (sphereField (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)).toBordered
  let q₀ : Section W := ⟨fun y => (y, 1), contMDiff_id.prodMk contMDiff_const, fun _ => rfl,
    Empty.elim, fun x => x.elim⟩
  let Γ₀ : q₀.Extension := ⟨fun _ => 1, contMDiff_const, funext fun x => x.elim⟩
  have h₀ : q₀.form = 0 := funext fun y => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact PrincipalBundle.trivializationForm_mfderiv_eq_zero
      (TrivialisedFields.contMDiff_coord (𝓡 3) (𝓡 2) contMDiff_const) (fun _ => mul_one _)
      (q₀.contMDiff_toFun.mdifferentiable (by simp) y) (v 0)
  obtain ⟨v, -, hv⟩ := InvariantLine.exists_value_eq_one (levelForm 1) Γ₀
  refine ⟨v, fun a q Γ hq hΓ => ?_⟩
  let Γ' : q.Extension := ⟨latitudeMap a, contMDiff_latitudeMap a, funext fun x => x.elim⟩
  obtain ⟨i⟩ := W.nonempty_index
  have h1 := v.value_eq (Γ := Γ₀) (Γ' := Γ') (contMDiff_latitudeMap a) (fun y => (hq y).trans
    (Prod.ext rfl (one_mul _).symm)) (one_mul _).symm i.surface
  rw [hv, h₀, gaugeForm_maurerCartan_const, gaugeForm, wedgeOne_zero_left, chainIntegral_zero,
    sub_self, phase, AddCircle.coe_zero, AddCircle.toCircle_zero, Circle.coe_one, one_mul] at h1
  refine (apply_latitudeMap (v.eval q) (Γ₀ := Γ') (Γ₁ := Γ) rfl
    (hΓ.trans latitudeMap_zero.symm)).trans ((congrArg (_ * ·) h1).trans ?_)
  rw [mul_one, Real.sin_zero, zero_mul, sub_zero, zero_div, zero_sub, one_mul]

/-- A function with the same value at all sections and extensions is not invariant, unless it is
zero: a non-example. -/
theorem eq_zero_of_value_eq
    (v : InvariantLine (sphereField (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)).toBordered (levelForm 1))
    (h : ∀ q Γ q' Γ', v.value q Γ = v.value q' Γ') : v = 0 := by
  let W := (sphereField (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)).toBordered
  let q (a : ℝ) : Section W := ⟨fun y => (y, latitudeMap a y),
    contMDiff_id.prodMk (contMDiff_latitudeMap a), fun _ => rfl, Empty.elim, fun x => x.elim⟩
  let Γ (a : ℝ) : (q a).Extension := ⟨fun _ => 1, contMDiff_const, funext fun x => x.elim⟩
  obtain ⟨w, hw⟩ := exists_value_latitude
  obtain ⟨e, he⟩ := exists_value_equiv (P := levelForm 1) (Γ 0)
  have h0 : e w = 1 := by
    refine (he w).trans ((hw 0 (q 0) (Γ 0) (fun _ => rfl) rfl).trans ?_)
    rw [Real.sin_zero, zero_mul, sub_zero, zero_div, neg_zero, phase, AddCircle.coe_zero,
      AddCircle.toCircle_zero, Circle.coe_one]
  have h1 : v = e v • w := e.injective (by rw [map_smul, h0, smul_eq_mul, mul_one])
  have h2 : phase (-(1 / 2)) ≠ 1 := fun h => by
    rw [phase, ← Circle.coe_one, ← AddCircle.toCircle_zero (T := 1)] at h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1
      (AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective h))
    have h3 : ((2 * n : ℤ) : ℝ) = (-1 : ℤ) := by
      push_cast
      simp at hn
      linarith
    have := Int.cast_injective h3
    omega
  have h3 : v.value (q (π / 2)) (Γ (π / 2)) = e v * phase (-(1 / 2)) := by
    refine (congrArg (fun v => v.value (q (π / 2)) (Γ (π / 2))) h1).trans
      (congrArg (e v * ·) ((hw _ _ _ (fun _ => rfl) rfl).trans ?_))
    rw [Real.cos_pi_div_two, mul_zero, sub_zero, div_right_comm, div_self Real.pi_ne_zero]
  rw [h _ _ (q 0) (Γ 0), ← he] at h3
  have h4 : e v = 0 := by
    by_contra h5
    exact h2 (mul_left_cancel₀ h5 (h3.symm.trans (mul_one _).symm))
  exact e.injective (h4.trans (map_zero e).symm)

end Latitude

end

end FurtherTheory.InvariantLineSanity
