import Canon.Geometry.Manifold.ChernSimons.FlatValues.Bridge
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Quaternion

noncomputable section

namespace ChernSimonsBridgeSanity

open Bundle MulOpposite ChernSimons
open scoped Manifold ContDiff

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ι : Type} [Fintype ι]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The gauge action of the constant map `1` fixes every field: `1⁻¹ A 1 + 1⁻¹ d1 = A`.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem gaugeField_one (e : Module.Basis ι ℝ (GroupLieAlgebra I G))
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) :
    gaugeField e (fun _ ↦ (1 : G)) A = A := by
  funext x
  ext u : 1
  have hAd : (fun h : G ↦ (1 : G)⁻¹ * h * (1 : G)⁻¹⁻¹) = id := by funext h; simp
  change basisCoord e (@id E (mfderiv I I (fun h : G ↦ (1 : G)⁻¹ * h * (1 : G)⁻¹⁻¹) 1
      ((basisCoord e).symm (A x u))) +
    @id E (mfderiv I I (fun b : G ↦ (1 : G)⁻¹ * b) 1
      (mfderiv (𝓡 3) I (fun _ : M ↦ (1 : G)) x u))) = A x u
  rw [hAd, mfderiv_const, mfderiv_id]
  change basisCoord e (@id E ((basisCoord e).symm (A x u)) +
    @id E (mfderiv I I (fun b : G ↦ (1 : G)⁻¹ * b) 1 0)) = A x u
  simp only [id]
  rw [map_zero]
  erw [add_zero, ContinuousLinearEquiv.apply_symm_apply]

/-- The gauge action of a constant map `c` is the adjoint action `A ↦ Ad_{c⁻¹} A = c⁻¹ A c`
alone: the term `g⁻¹ dg` vanishes. Over every Lie group; that `Ad_c` in place of `Ad_{c⁻¹}` is
caught is shown at the non-abelian instance `gaugeField_const_quaternion`.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem gaugeField_const (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) (c : G)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (x : M) (u : TangentSpace (𝓡 3) x) :
    gaugeField e (fun _ ↦ c) A x u =
      (basisCoord e)
        (LieGroup.adjoint I G c⁻¹ ((basisCoord e).symm (A x u))) := by
  change basisCoord e (@id E (LieGroup.adjoint I G c⁻¹ ((basisCoord e).symm (A x u))) +
    @id E (mfderiv I I (fun b : G ↦ c⁻¹ * b) c (mfderiv (𝓡 3) I (fun _ : M ↦ c) x u))) = _
  rw [mfderiv_const]
  change basisCoord e (@id E (LieGroup.adjoint I G c⁻¹ ((basisCoord e).symm (A x u))) +
    @id E (mfderiv I I (fun b : G ↦ c⁻¹ * b) c 0)) = _
  simp only [id]
  rw [map_zero]
  erw [add_zero]

variable [IsTopologicalGroup G]

variable (G M) in
/-- `G` acts on `M × G` from the right, by right multiplication on the second factor.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 5 (printed p. 5).
Catalogue: qt-con-connection-on-the-trivial-bundle-as-a-lie-algebra-valued-1-form. -/
@[instance_reducible]
def prodRightAction : MulAction Gᵐᵒᵖ (M × G) where
  smul g q := (q.1, q.2 * g.unop)
  one_smul q := Prod.ext rfl (mul_one q.2)
  mul_smul g h q := Prod.ext rfl (by
    change q.2 * (g * h).unop = q.2 * h.unop * g.unop
    rw [unop_mul, mul_assoc])

attribute [local instance] prodRightAction

variable (G M) in
/-- The trivial principal bundle `M × G → M`, with `G` acting by right multiplication on
the second factor.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 5 (printed p. 5).
Catalogue: qt-con-connection-on-the-trivial-bundle-as-a-lie-algebra-valued-1-form. -/
abbrev prodBundle : PrincipalBundle.{0} G M :=
  { E := M × G
    continuousSMul := ⟨(continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst))⟩
    proj := Prod.fst
    proj_smul := fun _ _ ↦ rfl
    exists_trivialization := fun _ ↦
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (M × G)).toOpenPartialHomeomorph
         baseSet := Set.univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ ↦ rfl }, trivial, fun _ _ _ ↦ rfl⟩ }

/-- The form `pr_G^*θ` on `M × G → M`, `θ` the left Maurer–Cartan form of the Appendix:
`Θ_(x, a)(u, v) = θ_a v = d(L_{a⁻¹})_a v`. That it is a connection is not proved here.
See more: freed-remarks-chern-simons, Appendix, prose before Definition A.1, pdf p. 28
(printed p. 28).
Catalogue: qt-con-connection-on-the-trivial-bundle-as-a-lie-algebra-valued-1-form. -/
def productForm (p : (prodBundle G M).E) :
    TangentSpace ((𝓡 3).prod I) p →L[ℝ] GroupLieAlgebra I G :=
  mfderiv I I (fun b : G ↦ p.2⁻¹ * b) p.2 ∘L mfderiv ((𝓡 3).prod I) I Prod.snd p

/-- The bridge and the gauge action agree: on `M × G` with the form `pr_G^*θ`, the field pulled
back along the graph section `x ↦ (x, γ x)` of a smooth `γ : M → G` is `γ · 0 = γ⁻¹ dγ`, the
gauge transform of the zero field. Catches a bridge that forgets the derivative of the section,
and a gauge action whose derivative term is `dγ` or is not taken through the left Maurer–Cartan
form.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 5–6 (printed p. 5–6).
Catalogue: qt-con-connection-on-the-trivial-bundle-as-a-lie-algebra-valued-1-form. -/
theorem sectionField_graph (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) (γ : M → G)
    (hγ : ContMDiff (𝓡 3) I ∞ γ) :
    sectionField (I' := (𝓡 3).prod I) (P := prodBundle G M) e productForm
      (fun x ↦ (x, γ x)) = gaugeField e γ 0 := by
  funext x
  ext u : 1
  have hs : MDifferentiableAt (𝓡 3) ((𝓡 3).prod I) (fun y : M ↦ (y, γ y)) x :=
    mdifferentiableAt_id.prodMk (hγ.mdifferentiableAt (by simp))
  have hc : mfderiv ((𝓡 3).prod I) I Prod.snd (x, γ x)
      (mfderiv (𝓡 3) ((𝓡 3).prod I) (fun y : M ↦ (y, γ y)) x u) = mfderiv (𝓡 3) I γ x u := by
    rw [← mfderiv_comp_apply_of_eq x mdifferentiableAt_snd hs rfl u]
    rfl
  change basisCoord e (mfderiv I I (fun b : G ↦ (γ x)⁻¹ * b) (γ x)
      (mfderiv ((𝓡 3).prod I) I Prod.snd (x, γ x)
        (mfderiv (𝓡 3) ((𝓡 3).prod I) (fun y : M ↦ (y, γ y)) x u))) =
    basisCoord e (@id E (LieGroup.adjoint I G (γ x)⁻¹ ((basisCoord e).symm (0 : ι → ℝ))) +
      @id E (mfderiv I I (fun b : G ↦ (γ x)⁻¹ * b) (γ x) (mfderiv (𝓡 3) I γ x u)))
  simp only [id]
  rw [hc, map_zero]
  erw [map_zero, zero_add]

/-- The field of the section `x ↦ (x, 1)` of `M × G`, with the form `pr_G^*θ`, is the zero
field: the graph of the constant map `1`, and `1 · 0 = 0`.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 5–6 (printed p. 5–6).
Catalogue: qt-con-connection-on-the-trivial-bundle-as-a-lie-algebra-valued-1-form. -/
theorem sectionField_one (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) :
    sectionField (I' := (𝓡 3).prod I) (P := prodBundle G M) e productForm
      (fun x ↦ (x, (1 : G))) = 0 := by
  have h := sectionField_graph e (fun _ : M ↦ (1 : G)) contMDiff_const
  rw [gaugeField_one] at h
  exact h

end General

section Classes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [LieGroup I (minSmoothness ℝ 3) G] {ι : Type} [Fintype ι]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- `d0 = 0`, the chart-local form of the zero field being the constant `0`.
See more: bar-natan-vassiliev-invariants, §4.1, pdf p. 21 (printed p. 21), prose.
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem dForm_zero (x : M) (u v : TangentSpace (𝓡 3) x) :
    dForm (ι := ι) (fun _ ↦ 0) x u v = 0 := by
  have h : ∀ y, ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ι → ℝ)
      (0 : Fin 1)
      ((0 : TangentSpace (𝓡 3) ((extChartAt (𝓡 3) x).symm y) →L[ℝ] (ι → ℝ)) ∘L
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y) = 0 := fun y ↦ by ext w; rfl
  unfold dForm
  simp only [h, extDeriv, fderiv_const_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp

/-- The zero field is flat, for every basis of `𝔤`.
See more: bar-natan-vassiliev-invariants, §4.1, pdf p. 21 (printed p. 21), prose.
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem isFlatField_zero (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) :
    IsFlatField e (fun _ : M ↦ 0) := by
  have hz : ∀ (x : M) (u : TangentSpace (𝓡 3) x) (a : ι),
      (0 : TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) u a = 0 := fun _ _ _ ↦ rfl
  refine ⟨?_, fun x u v ↦ ?_⟩
  · show ContMDiff (𝓡 3).tangent 𝓘(ℝ, ι → ℝ) ∞ fun _ : TangentBundle (𝓡 3) M ↦ (0 : ι → ℝ)
    exact contMDiff_const
  · funext k
    simp [fieldCurvature, dForm_zero, hz]

/-- The gauge classes of flat fields are not empty: the zero field (the trivial connection) has
a class. (Degenerate: it holds for every `M`.)
See more: freed-remarks-chern-simons, §6, prose before Conjecture 6.4, pdf p. 24 (printed p. 24).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem flatFieldClass_nonempty (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) :
    Nonempty (FlatFieldClass M e) :=
  ⟨FlatFieldClass.mk _ (isFlatField_zero e)⟩

/-- `[g · A] = [A]` for a flat field `A` and a smooth `g : M → G`, when `g · A` is flat. The
flatness of `g · A` is a hypothesis here (`hgA`): that `g · -` keeps flatness is not proved. At
a constant `g` and the zero field it is proved, in `isFlatField_gaugeField_const_zero`
(degenerate: there `g · A = 0`).
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem flatFieldClass_mk_gaugeField (e : Module.Basis ι ℝ (GroupLieAlgebra I G))
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (hA : IsFlatField e A) (g : M → G)
    (hg : ContMDiff (𝓡 3) I ∞ g) (hgA : IsFlatField e (gaugeField e g A)) :
    FlatFieldClass.mk (gaugeField e g A) hgA = FlatFieldClass.mk A hA :=
  (Quot.sound ⟨g, hg, rfl⟩).symm

/-- The gauge transform of the zero field by a constant map is the zero field: the term
`g⁻¹ dg` vanishes on constant maps and `Ad` is linear.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem gaugeField_const_zero (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) (c : G) :
    gaugeField e (fun _ : M ↦ c) 0 = 0 := by
  funext x
  ext u : 1
  rw [gaugeField_const]
  change basisCoord e (LieGroup.adjoint I G c⁻¹ ((basisCoord e).symm 0)) = 0
  rw [map_zero]
  erw [map_zero, map_zero]

/-- The gauge transform `c · 0` of the zero field by a constant map `c` is flat.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem isFlatField_gaugeField_const_zero (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) (c : G) :
    IsFlatField e (gaugeField e (fun _ : M ↦ c) 0) := by
  rw [gaugeField_const_zero]
  exact isFlatField_zero e

/-- The class of `c · 0`, for a constant map `c`, is the class of the zero field, with the
flatness of `c · 0` proved (`isFlatField_gaugeField_const_zero`), not assumed
(degenerate: `c · 0 = 0`).
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem flatFieldClass_mk_const_zero (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) (c : G) :
    FlatFieldClass.mk (gaugeField e (fun _ : M ↦ c) 0) (isFlatField_gaugeField_const_zero e c) =
      FlatFieldClass.mk (fun _ : M ↦ 0) (isFlatField_zero e) :=
  flatFieldClass_mk_gaugeField e (fun _ : M ↦ 0) (isFlatField_zero e) (fun _ : M ↦ c)
    contMDiff_const (isFlatField_gaugeField_const_zero e c)

end Classes

section Circle

open scoped Manifold

/-- The map `γ(x) = exp(i x₀)` of `ℝ³` into `U(1)`; it is smooth. On `ℝ³` it has the
global logarithm `x₀`.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem contMDiff_expCoord :
    ContMDiff (𝓡 3) (𝓡 1) ∞
      fun x : EuclideanSpace ℝ (Fin 3) ↦ Circle.exp (EuclideanSpace.proj (0 : Fin 3) x) :=
  contMDiff_circleExp.comp (contMDiff_iff_contDiff.2
    (ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))

/-- At the named input `G = U(1)`, `M = ℝ³`, `γ(x) = exp(i x₀)`: the field of the graph section
of the product `U(1)`-bundle is `γ⁻¹ dγ`, the gauge transform of the zero field. An instance of
`sectionField_graph`: a property at a named input, not a computed value.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 5–6 (printed p. 5–6).
Catalogue: qt-con-connection-on-the-trivial-bundle-as-a-lie-algebra-valued-1-form. -/
theorem sectionField_expCoord
    (e : Module.Basis (Fin 1) ℝ (GroupLieAlgebra (𝓡 1) Circle)) :
    sectionField (I' := (𝓡 3).prod (𝓡 1))
        (P := prodBundle Circle (EuclideanSpace ℝ (Fin 3))) e productForm
        (fun x ↦ (x, Circle.exp (EuclideanSpace.proj (0 : Fin 3) x))) =
      gaugeField e (fun x ↦ Circle.exp (EuclideanSpace.proj (0 : Fin 3) x)) 0 :=
  sectionField_graph e _ contMDiff_expCoord

end Circle

section Quaternion

open scoped Quaternion

/-- At the named input `G = ℍˣ` (non-abelian, with Lie algebra `ℍ`), the basis `1, i, j, k` of
`ℍ`, the constant map `c = 1 + i` and the field `A = j dx₀` on `ℝ³`: at `∂₀` the gauge transform
`c · A = c⁻¹ A c` has the coordinates `(0, 0, 0, -1)`, that is `(1 + i)⁻¹ j (1 + i) = -k`. A
gauge action by `Ad_c` in place of `Ad_{c⁻¹}` gives `(0, 0, 0, 1)`; a derivative term that does
not vanish on constant maps, or coordinates other than those of the basis, can change the value.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
theorem gaugeField_const_quaternion :
    gaugeField (I := 𝓘(ℝ, ℍ[ℝ])) (M := EuclideanSpace ℝ (Fin 3))
        (QuaternionAlgebra.basisOneIJK (R := ℝ) (-1) 0 (-1) :
          Module.Basis (Fin 4) ℝ (GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ))
        (fun _ ↦ (⟨⟨1, 1, 0, 0⟩, ⟨1 / 2, -1 / 2, 0, 0⟩,
          show (⟨1, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨1 / 2, -1 / 2, 0, 0⟩ = 1 by ext <;> simp <;> norm_num,
          show (⟨1 / 2, -1 / 2, 0, 0⟩ : ℍ[ℝ]) * ⟨1, 1, 0, 0⟩ = 1 by ext <;> simp <;> norm_num⟩ :
            (ℍ[ℝ])ˣ))
        (fun _ ↦ ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 3))
          (![0, 0, 1, 0] : Fin 4 → ℝ))
        0 (EuclideanSpace.single 0 1) = ![0, 0, 0, -1] := by
  set e : Module.Basis (Fin 4) ℝ (GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ) :=
    QuaternionAlgebra.basisOneIJK (R := ℝ) (-1) 0 (-1)
  set c : (ℍ[ℝ])ˣ := ⟨⟨1, 1, 0, 0⟩, ⟨1 / 2, -1 / 2, 0, 0⟩,
    show (⟨1, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨1 / 2, -1 / 2, 0, 0⟩ = 1 by ext <;> simp <;> norm_num,
    show (⟨1 / 2, -1 / 2, 0, 0⟩ : ℍ[ℝ]) * ⟨1, 1, 0, 0⟩ = 1 by ext <;> simp <;> norm_num⟩
  have hc_val : (c : ℍ[ℝ]) = ⟨1, 1, 0, 0⟩ := rfl
  have hc_inv : ((c⁻¹ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨1 / 2, -1 / 2, 0, 0⟩ := rfl
  have hder : ∀ {f : (ℍ[ℝ])ˣ → (ℍ[ℝ])ˣ} {φ : ℍ[ℝ] → ℍ[ℝ]} {φ' : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      (x : (ℍ[ℝ])ˣ), (∀ u, (f u : ℍ[ℝ]) = φ u) → HasFDerivAt φ φ' (x : ℍ[ℝ]) →
        HasMFDerivAt 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) f x φ' := by
    intro f φ φ' x hf hg
    have hfg : (Units.val ∘ f) = φ ∘ Units.val := funext hf
    refine ⟨?_, ?_⟩
    · rw [Units.isOpenEmbedding_val.isInducing.continuousAt_iff, hfg]
      exact hg.continuousAt.comp Units.continuous_val.continuousAt
    have hsymm : ∀ u : (ℍ[ℝ])ˣ, (extChartAt 𝓘(ℝ, ℍ[ℝ]) x).symm (u : ℍ[ℝ]) = u := fun u => by
      rw [extChartAt_coe_symm, Function.comp_apply, modelWithCornersSelf_coe_symm, id]
      exact (chartAt ℍ[ℝ] x).left_inv (by rw [Units.chartAt_source]; trivial)
    have key : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) x f) φ' (x : ℍ[ℝ]) := by
      refine hg.congr_of_eventuallyEq ?_
      filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
      obtain ⟨u, rfl⟩ := hy
      show extChartAt 𝓘(ℝ, ℍ[ℝ]) (f x) (f ((extChartAt 𝓘(ℝ, ℍ[ℝ]) x).symm u)) = φ u
      rw [hsymm]
      exact hf u
    exact key.hasFDerivWithinAt
  have hAd : ∀ (g : (ℍ[ℝ])ˣ) (ξ : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ),
      @id ℍ[ℝ] (LieGroup.adjoint 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ g ξ) =
        (g : ℍ[ℝ]) * @id ℍ[ℝ] ξ * ((g⁻¹ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) := by
    intro g ξ
    have h := hder (f := fun h : (ℍ[ℝ])ˣ ↦ g * h * g⁻¹)
      (φ := ⇑(ContinuousLinearMap.mul ℝ ℍ[ℝ] (g : ℍ[ℝ]) ∘L
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ((g⁻¹ : (ℍ[ℝ])ˣ) : ℍ[ℝ]))) 1
      (fun u ↦ by simp [mul_assoc]) (ContinuousLinearMap.hasFDerivAt _)
    unfold LieGroup.adjoint
    rw [h.mfderiv]
    exact (mul_assoc _ _ _).symm
  have hcoord : ∀ q : ℍ[ℝ], basisCoord e q = ![q.re, q.imI, q.imJ, q.imK] :=
    fun q ↦ QuaternionAlgebra.coe_basisOneIJK_repr (R := ℝ) (-1) 0 (-1) q
  have hj : (basisCoord e).symm (![0, 0, 1, 0] : Fin 4 → ℝ) = (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by
    apply (basisCoord e).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (hcoord ⟨0, 0, 1, 0⟩).symm
  have hu : ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 3))
      (![0, 0, 1, 0] : Fin 4 → ℝ) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        ![0, 0, 1, 0] := by
    simp
  refine (gaugeField_const e c _ 0 _).trans ?_
  show basisCoord e (LieGroup.adjoint 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ c⁻¹ ((basisCoord e).symm
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 3)) (![0, 0, 1, 0] : Fin 4 → ℝ)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))))) = _
  rw [hu, hj]
  refine (congrArg (basisCoord e) (hAd c⁻¹ _)).trans ?_
  rw [inv_inv, hc_inv, hc_val]
  have hprod : (⟨1 / 2, -1 / 2, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ * ⟨1, 1, 0, 0⟩ = ⟨0, 0, 0, -1⟩ := by
    ext <;> simp <;> norm_num
  refine (congrArg (basisCoord e) hprod).trans ?_
  exact hcoord ⟨0, 0, 0, -1⟩

end Quaternion

end ChernSimonsBridgeSanity
