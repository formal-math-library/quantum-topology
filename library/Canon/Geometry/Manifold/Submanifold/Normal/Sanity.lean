import Canon.Geometry.Manifold.Submanifold.Normal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Order.IntermediateValue
import Canon.Aliases.SpaceC

open Bundle Set Topology Manifold
open scoped Manifold ContDiff

namespace SubmanifoldNormalSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The equator `S⁰ ⊂ S¹` (inside `ℝ ⊂ ℂ`) is an embedding; the constant map `S⁰ → S¹`
is not.
Catalogue: ht-def-topological-embedding. -/
theorem isEmbedding_equator_and_not_const :
    IsEmbedding (fun x : Metric.sphere (0 : ℝ) 1 =>
      (⟨(x : ℂ), by
        rw [mem_sphere_zero_iff_norm, Complex.norm_real]
        exact mem_sphere_zero_iff_norm.1 x.2⟩ : Metric.sphere (0 : ℂ) 1)) ∧
    ¬ IsEmbedding (fun _ : Metric.sphere (0 : ℝ) 1 =>
      (⟨1, by simp only [mem_sphere_iff_norm, sub_zero, norm_one]⟩ :
        Metric.sphere (0 : ℂ) 1)) := by
  refine ⟨(Complex.isometry_ofReal.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _, ?_⟩
  intro h
  have := h.injective (a₁ := ⟨1, by simp only [mem_sphere_iff_norm, sub_zero, norm_one]⟩)
    (a₂ := ⟨-1, by simp only [mem_sphere_iff_norm, sub_zero, norm_neg, norm_one]⟩) rfl
  norm_num [Subtype.ext_iff] at this

/-- The line `ℝ` is stably tangentially framed (by `τ_ℝ ⊕ ε⁰ ≅ ℝ × (ℝ × ℝ⁰)`).
Catalogue: ht-def-stable-framing. -/
theorem nonempty_stableTangentialFraming_real :
    Nonempty (StableTangentialFraming 𝓘(ℝ, ℝ) ℝ) :=
  ⟨Quot.mk _ ⟨0, Quotient.mk _
    ⟨(trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) 0).prod
      (Trivial.trivialization ℝ (Fin 0 → ℝ)),
      by simp only [Trivial.trivialization, Trivialization.prod_baseSet,
        TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
        OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source, inter_self],
      inferInstance⟩⟩⟩

/-- The standard orientation of `ℝ`. -/
noncomputable def oR : Orientation ℝ ℝ (Fin 1) := (Module.Basis.singleton (Fin 1) ℝ).orientation

/-- For `id : ℝ → ℝ` with the standard orientations, the induced orientation of the point
`ker id = 0` is the positive one.
Catalogue: ht-con-induced-orientation-on-a-regular-preimage-smooth-case. -/
theorem isInducedOnKer_id_iff
    (oK : Orientation ℝ (LinearMap.ker (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (Fin 0)) :
    Orientation.IsInducedOnKer (k := 0) (m := 1) LinearMap.id oR oR oK ↔
      oK = positiveOrientation := by
  have : Subsingleton (LinearMap.ker (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) :=
    ⟨fun a b => Subtype.ext ((LinearMap.mem_ker.1 a.2).trans (LinearMap.mem_ker.1 b.2).symm)⟩
  constructor
  · intro h
    have := (h (Module.Basis.empty (LinearMap.ker (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
      (Module.Basis.singleton (Fin 1) ℝ) (Module.Basis.singleton (Fin 1) ℝ) (fun i => i.elim0)
      (fun j => by simp only [Nat.reduceAdd, Fin.natAdd_zero, Fin.cast_eq_self,
        Module.Basis.singleton_apply, LinearMap.id_coe, id_eq]) rfl).2 rfl
    rw [← this, Module.Basis.orientation_isEmpty]
  · rintro rfl bK bW bV - hW hWo
    rw [bK.orientation_isEmpty]
    refine iff_of_true rfl ?_
    have hb : bV = bW := Module.Basis.eq_of_apply_eq fun i => by
      have hi : i = Fin.natAdd 0 0 := Subsingleton.elim (α := Fin 1) _ _
      have h0 : (0 : Fin 1) = i := Subsingleton.elim (α := Fin 1) _ _
      exact (congrArg bV hi).trans ((hW 0).trans (congrArg bW h0))
    rw [hb]
    exact hWo

/-- For `id : ℝ → ℝ`, any orientation `o` of `ℝ` on both sides and any `y`, the point `id⁻¹(y)`
gets the positive orientation.
Catalogue: ht-con-induced-orientation-on-a-regular-preimage-smooth-case. -/
theorem isInducedPreimageOrientation_id (o : FormOrientation 𝓘(ℝ, ℝ) ℝ 1) (y : ℝ) :
    IsInducedPreimageOrientation (k := 0) (m := 1) o o (id : ℝ → ℝ) y
      fun _ => positiveOrientation := by
  refine ⟨fun x _ => ⟨mdifferentiableAt_id, by rw [mfderiv_id]; exact fun v => ⟨v, rfl⟩⟩,
    fun x bK bW bV _ hW hWo => ?_⟩
  obtain ⟨x, hx⟩ := x
  have hx' : x = y := hx
  subst hx'
  rw [bK.orientation_isEmpty]
  refine iff_of_true rfl ?_
  have hb : bV = bW := Module.Basis.eq_of_apply_eq fun i => by
    have hi : i = Fin.natAdd 0 0 := Subsingleton.elim (α := Fin 1) _ _
    have h0 : (0 : Fin 1) = i := Subsingleton.elim (α := Fin 1) _ _
    have := hW 0
    rw [mfderiv_id] at this
    exact (congrArg bV hi).trans (this.trans (congrArg bW h0))
  rw [hb]
  exact hWo

/-- Non-instance: at a value that is not regular (`0` for the constant map `ℝ → ℝ`) no
orientation is induced.
Catalogue: ht-con-induced-orientation-on-a-regular-preimage-smooth-case. -/
theorem not_isInducedPreimageOrientation_const (oM : FormOrientation 𝓘(ℝ, ℝ) ℝ (0 + 1))
    (oN : FormOrientation 𝓘(ℝ, ℝ) ℝ 1)
    (oV : ∀ x : (fun _ : ℝ => (0 : ℝ)) ⁻¹' {0}, Orientation ℝ
      (LinearMap.ker (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) (x : ℝ) :
        TangentSpace 𝓘(ℝ, ℝ) (x : ℝ) →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) (Fin 0)) :
    ¬ IsInducedPreimageOrientation oM oN (fun _ : ℝ => (0 : ℝ)) 0 oV := by
  rintro ⟨hreg, -⟩
  obtain ⟨v, hv⟩ := (hreg 0 rfl).2 (1 : ℝ)
  rw [mfderiv_const] at hv
  exact zero_ne_one (α := ℝ) hv

/-- The identity of `ℝ`, from the discrete topology to the usual one, is continuous and injective
but not an embedding: `{0}` is open for the discrete topology and not for the usual one, which is
the topology that the identity induces.
Catalogue: ht-def-topological-embedding. -/
theorem id_discrete_real_not_isEmbedding :
    @Continuous ℝ ℝ ⊥ inferInstance id ∧ Function.Injective (id : ℝ → ℝ) ∧
      ¬ @IsEmbedding ℝ ℝ ⊥ inferInstance id := by
  refine ⟨continuous_bot, Function.injective_id, fun h => ?_⟩
  rcases h with ⟨⟨h1⟩, -⟩
  rw [induced_id] at h1
  have : DiscreteTopology ℝ := ⟨h1.symm⟩
  exact not_isOpen_singleton (0 : ℝ) (isOpen_discrete _)

/-- The inclusion of the open interval `(0, 1)` in `ℝ` is an embedding, although its range is
neither closed in `ℝ` nor all of `ℝ`.
Catalogue: ht-def-topological-embedding. -/
theorem isEmbedding_Ioo_val_not_closed :
    IsEmbedding (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ∧
      ¬ IsClosed (range (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)) ∧
      range (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ≠ univ := by
  refine ⟨IsEmbedding.subtypeVal, fun h => ?_, fun h => ?_⟩
  · rw [Subtype.range_val] at h
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    rw [h.closure_eq] at h0
    exact lt_irrefl 0 h0.1
  · rw [Subtype.range_val] at h
    have h2 : (2 : ℝ) ∈ Ioo (0 : ℝ) 1 := h ▸ mem_univ 2
    exact absurd h2.2 (by norm_num)

end SubmanifoldNormalSanity

namespace AliasAgreement.SpaceC
open Set Topology
open scoped MatrixGroups

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-topological-embedding. -/
theorem isEmbedding_agreement {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) :
    IsEmbedding f ↔ ∃ h : X ≃ₜ range f, ∀ x, (h x : Y) = f x := by
  first
  | exact Aliases.SpaceC.isEmbedding_agreement
      (f := f)
  | exact Aliases.SpaceC.isEmbedding_agreement
      (f := f) ..
  | (apply Aliases.SpaceC.isEmbedding_agreement <;> assumption)

end AliasAgreement.SpaceC
