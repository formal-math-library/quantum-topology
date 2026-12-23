/-
The disjoint union of two fields on three-manifolds.
-/
import Canon.Lemmas.ChernSimons.FieldMapSource
import Canon.Lemmas.ChernSimons.FieldPart
import Canon.Lemmas.ChernSimons.FieldUnionExists
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.OrientedBoundarySumMap

/-!
# The disjoint union of two fields on three-manifolds

Any two fields on compact three-manifolds have a disjoint union, and it is determined up to exactly
one isomorphism.  Its boundary field is the disjoint union of the two boundary fields.

## Main results

* `PrincipalBundle.exists_mem_connectionMaps_of_bijective`: bundle maps on the parts of a bundle.
* `ChernSimons.ThreeManifoldField.exists_isUnion_iff_existsUnique`: the disjoint union.
-/

open Function MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type} [TopologicalSpace B] {P : PrincipalBundle.{0} G B}
  [ChartedSpace HP P.E]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundle.{0} G Y}
  [ChartedSpace HQ Q.E]
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {Y₁ : Type} [TopologicalSpace Y₁]
  {Q₁ : PrincipalBundle.{0} G Y₁} [ChartedSpace H₁ Q₁.E]
  {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {Y₂ : Type} [TopologicalSpace Y₂]
  {Q₂ : PrincipalBundle.{0} G Y₂} [ChartedSpace H₂ Q₂.E]
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {A₁ : ∀ q : Q₁.E, TangentSpace I₁ q →L[ℝ] GroupLieAlgebra I G}
  {A₂ : ∀ q : Q₂.E, TangentSpace I₂ q →L[ℝ] GroupLieAlgebra I G}

/-- Bundle maps on two parts that fill a bundle make up one on the bundle. -/
theorem exists_mem_connectionMaps_of_bijective {ψ₁ : Q₁.E → Q.E} {ψ₂ : Q₂.E → Q.E}
    (h₁ : IsLocalDiffeomorph I₁ IQ ∞ ψ₁) (h₂ : IsLocalDiffeomorph I₂ IQ ∞ ψ₂)
    (hb : Bijective (Sum.elim ψ₁ ψ₂)) (m₁ : ψ₁ ∈ connectionMaps A A₁)
    (m₂ : ψ₂ ∈ connectionMaps A A₂) {F₁ : Q₁.E → P.E} (hF₁ : F₁ ∈ connectionMaps Θ A₁)
    {F₂ : Q₂.E → P.E} (hF₂ : F₂ ∈ connectionMaps Θ A₂) :
    ∃ F ∈ connectionMaps Θ A, F ∘ ψ₁ = F₁ ∧ F ∘ ψ₂ = F₂ := by
  obtain ⟨F, hF, e₁, e₂⟩ := FurtherTheory.exists_contMDiff_comp_eq h₁ h₂ hb hF₁.1 hF₂.1
  have key : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
      [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y' : Type} [TopologicalSpace Y']
      {Q' : PrincipalBundle.{0} G Y'} [ChartedSpace H' Q'.E]
      {A' : ∀ q : Q'.E, TangentSpace I' q →L[ℝ] GroupLieAlgebra I G} {ψ : Q'.E → Q.E},
      IsLocalDiffeomorph I' IQ ∞ ψ → ψ ∈ connectionMaps A A' → F ∘ ψ ∈ connectionMaps Θ A' →
      ∀ q, (∀ g : G, F (op g • ψ q) = op g • F (ψ q)) ∧
        Θ (F (ψ q)) ∘L mfderiv IQ IP F (ψ q) = A (ψ q) := by
    intro E' _ _ H' _ I' Y' _ Q' _ A' ψ hψ hm hFψ q
    refine ⟨fun g => ?_, ContinuousLinearMap.ext fun v => ?_⟩
    · rw [← hm.2.1]
      exact hFψ.2.1 g q
    · obtain ⟨w, rfl⟩ := (hψ.mfderivToContinuousLinearEquiv (by simp) q).surjective v
      have hc : mfderiv I' IP (F ∘ ψ) q = (mfderiv IQ IP F (ψ q)).comp (mfderiv I' IQ ψ q) :=
        mfderiv_comp q (hF.mdifferentiableAt (by simp)) (hm.1.mdifferentiableAt (by simp))
      have e := congrArg (fun L => L w) (hFψ.2.2 q)
      simp only [hc] at e
      exact e.trans (congrArg (fun L => L w) (hm.2.2 q)).symm
  refine ⟨F, ⟨hF, fun g q => ?_, fun q => ?_⟩, e₁, e₂⟩
  · obtain ⟨p | p, rfl⟩ := hb.2 q
    exacts [(key h₁ m₁ (e₁ ▸ hF₁) p).1 g, (key h₂ m₂ (e₂ ▸ hF₂) p).1 g]
  · obtain ⟨p | p, rfl⟩ := hb.2 q
    exacts [(key h₁ m₁ (e₁ ▸ hF₁) p).2, (key h₂ m₂ (e₂ ▸ hF₂) p).2]

end PrincipalBundle

namespace ChernSimons.ThreeManifoldField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Maps of fields with complementary images make a disjoint union. -/
theorem isUnion_iff_isCompl {W₁ W₂ W : ThreeManifoldField I G} (h₁ : Hom W₁ W) (h₂ : Hom W₂ W) :
    IsUnion h₁ h₂ ↔ IsCompl (range h₁.base) (range h₂.base) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, bijective_map_of_isCompl h⟩⟩
  rw [SurfaceField.IsUnion, h₁.range_boundary, h₂.range_boundary]
  exact h.preimage W.incl

/-- The map of bundles of a map of fields is a local diffeomorphism. -/
theorem Hom.isLocalDiffeomorph_map {W' W : ThreeManifoldField I G} (h : Hom W' W) :
    IsLocalDiffeomorph W'.IP W.IP ∞ h.map := by
  obtain ⟨Φ, hΦ⟩ := FurtherTheory.exists_diffeomorph_over_opens W.isSmooth W'.isSmooth
    h.mem_connectionMaps.1 h.mem_connectionMaps.2.1
    (FurtherTheory.diffeomorphClopenImage h.isLocalDiffeomorph h.injective_base) h.proj_map
  rw [show h.map = Subtype.val ∘ Φ from funext fun q => (hΦ q).symm]
  exact fun q => (Φ.isLocalDiffeomorph q).comp _ _ (Manifold.isLocalDiffeomorph_subtype_val _ _)

/-- Two disjoint unions of the same fields have exactly one isomorphism. -/
theorem IsUnion.existsUnique_iso {W₁ W₂ W V : ThreeManifoldField I G} {h₁ : Hom W₁ W}
    {h₂ : Hom W₂ W} (h : IsUnion h₁ h₂) {k₁ : Hom W₁ V} {k₂ : Hom W₂ V} (k : IsUnion k₁ k₂) :
    ∃! φ : Iso W V, φ.map ∘ h₁.map = k₁.map ∧ φ.map ∘ h₂.map = k₂.map := by
  obtain ⟨F, hF, e₁, e₂⟩ := PrincipalBundle.exists_mem_connectionMaps_of_bijective
    h₁.isLocalDiffeomorph_map h₂.isLocalDiffeomorph_map h.2.2 h₁.mem_connectionMaps
    h₂.mem_connectionMaps k₁.mem_connectionMaps k₂.mem_connectionMaps
  obtain ⟨Φ, hΦ, pΦ⟩ := h.exists_diffeomorph
  obtain ⟨Ψ, hΨ, pΨ⟩ := k.exists_diffeomorph
  have hp : ∀ q, V.bundle.proj (F q) = (Φ.symm.trans Ψ) (W.bundle.proj q) := fun q => by
    obtain ⟨p | p, rfl⟩ := h.2.2.2 q
    · have e : W.bundle.proj (h₁.map p) = Φ (.inl (W₁.bundle.proj p)) := by
        rw [hΦ]
        exact h₁.proj_map p
      exact (congrArg V.bundle.proj (congrFun e₁ p)).trans ((k₁.proj_map p).trans (by
        rw [Sum.elim_inl, e, Diffeomorph.coe_trans, comp_apply, Φ.symm_apply_apply, hΨ]
        rfl))
    · have e : W.bundle.proj (h₂.map p) = Φ (.inr (W₂.bundle.proj p)) := by
        rw [hΦ]
        exact h₂.proj_map p
      exact (congrArg V.bundle.proj (congrFun e₂ p)).trans ((k₂.proj_map p).trans (by
        rw [Sum.elim_inr, e, Diffeomorph.coe_trans, comp_apply, Φ.symm_apply_apply, hΨ]
        rfl))
  have ho : W.orientation.Preserves V.orientation (Φ.symm.trans Ψ) :=
    pΨ.comp (pΦ.of_inverse Φ.apply_symm_apply (Φ.mdifferentiable (by simp))
      (Φ.symm.mdifferentiable (by simp))) (Ψ.mdifferentiable (by simp))
      (Φ.symm.mdifferentiable (by simp))
  obtain ⟨φ, ⟨hφb, rfl⟩, hφ⟩ := existsUnique_iso_of_map _ ho hF hp
  refine ⟨φ, ⟨e₁, e₂⟩, fun φ' ⟨e₁', e₂'⟩ => ?_⟩
  have hm : φ'.toHom = φ.toHom := Hom.injective_mapOf <| funext fun q => by
    obtain ⟨p | p, rfl⟩ := h.2.2.2 q
    · exact (congrFun e₁' p).trans (congrFun e₁ p).symm
    · exact (congrFun e₂' p).trans (congrFun e₂ p).symm
  exact hφ φ' ⟨(congrArg Hom.base hm).trans hφb, congrArg Hom.map hm⟩

/-- **The disjoint union of two fields.**  Any two fields `W₁` and `W₂` on three-manifolds have a
disjoint union `W`, and two maps from them to a field `V` make `V` their disjoint union exactly when
there is one isomorphism from `W` to `V`, and only one, that takes the maps to `W` to them. -/
theorem exists_isUnion_iff_existsUnique (W₁ W₂ : ThreeManifoldField I G) :
    ∃ (W : ThreeManifoldField I G) (h₁ : Hom W₁ W) (h₂ : Hom W₂ W), IsUnion h₁ h₂ ∧
      ∀ (V : ThreeManifoldField I G) (k₁ : Hom W₁ V) (k₂ : Hom W₂ V), IsUnion k₁ k₂ ↔
        ∃! φ : Iso W V, φ.map ∘ h₁.map = k₁.map ∧ φ.map ∘ h₂.map = k₂.map := by
  obtain ⟨S, b₁, b₂, hS, -⟩ := SurfaceField.exists_isUnion_iff W₁.boundary W₂.boundary
  obtain ⟨ct₁, hn₁, k₁, k₁'⟩ := FurtherTheory.exists_chartedSpace_total (J := 𝓡∂ 3) W₁.isSmooth
    contMDiff_id contMDiff_id
  obtain ⟨ct₂, hn₂, k₂, k₂'⟩ := FurtherTheory.exists_chartedSpace_total (J := 𝓡∂ 3) W₂.isSmooth
    contMDiff_id contMDiff_id
  let _ := ct₁
  let _ := ct₂
  have := hn₁
  have := hn₂
  obtain ⟨hW, Θ, hΘ, hl, hr⟩ := FurtherTheory.exists_sumConnection W₁.isSmooth W₂.isSmooth
    contMDiff_id contMDiff_id contMDiff_id contMDiff_id k₁ k₁' k₂ k₂' W₁.isConnection
    W₂.isConnection
  obtain ⟨Φ, hΦ, pΦ⟩ := hS.exists_diffeomorph
  obtain ⟨R, hR, r₁, r₂⟩ := PrincipalBundle.exists_mem_connectionMaps_of_bijective
    (FurtherTheory.BorderedField.isLocalDiffeomorph_map b₁.borderedHom)
    (FurtherTheory.BorderedField.isLocalDiffeomorph_map b₂.borderedHom) hS.bijective_map
    b₁.mem_connectionMaps b₂.mem_connectionMaps
    (PrincipalBundle.comp_mem_connectionMaps hl W₁.mem_connectionMaps)
    (PrincipalBundle.comp_mem_connectionMaps hr W₂.mem_connectionMaps)
  let W : ThreeManifoldField I G :=
    { carrier := W₁.carrier ⊕ W₂.carrier
      orientation := W₁.orientation.sum W₂.orientation
      EP := EuclideanSpace ℝ (Fin 3) × E
      HP := ModelProd (EuclideanHalfSpace 3) H
      IP := (𝓡∂ 3).prod I
      bundle := FurtherTheory.sumBundle W₁.bundle W₂.bundle
      isSmooth := hW
      connection := Θ
      isConnection := hΘ
      boundary := S
      incl := Sum.map W₁.incl W₂.incl ∘ Φ.symm
      contMDiff_incl := (W₁.contMDiff_incl.sumMap W₂.contMDiff_incl).comp Φ.symm.contMDiff
      isBoundary := (W₁.isBoundary.sumMap W₂.isBoundary).comp_of_preserves
        (Φ.symm.contMDiff.of_le (by simp)) Φ.symm.toHomeomorph.isEmbedding Φ.symm.surjective
        (pΦ.of_inverse Φ.apply_symm_apply (Φ.mdifferentiable (by simp))
          (Φ.symm.mdifferentiable (by simp)))
      restriction := R
      mem_connectionMaps := hR
      proj_restriction := fun q => by
        obtain ⟨p | p, rfl⟩ := hS.bijective_map.2 q
        · refine (congrArg _ (congrFun r₁ p)).trans
            ((congrArg Sum.inl (W₁.proj_restriction p)).trans ?_)
          rw [comp_apply, Sum.elim_inl, b₁.proj_map, show b₁.base (W₁.boundary.bundle.proj p) =
            Φ (.inl (W₁.boundary.bundle.proj p)) by rw [hΦ]; rfl, Φ.symm_apply_apply]
          rfl
        · refine (congrArg _ (congrFun r₂ p)).trans
            ((congrArg Sum.inr (W₂.proj_restriction p)).trans ?_)
          rw [comp_apply, Sum.elim_inr, b₂.proj_map, show b₂.base (W₂.boundary.bundle.proj p) =
            Φ (.inr (W₂.boundary.bundle.proj p)) by rw [hΦ]; rfl, Φ.symm_apply_apply]
          rfl }
  let h₁ : Hom W₁ W :=
    { base := Sum.inl
      contMDiff_base := .inl
      injective_base := Sum.inl_injective
      preserves := Manifold.Orientation.preserves_inl _ _
      map := Sum.inl
      mem_connectionMaps := hl
      proj_map := fun _ => rfl
      boundary := b₁
      incl_boundary := funext fun x => by
        show Sum.map W₁.incl W₂.incl (Φ.symm (b₁.base x)) = _
        rw [show b₁.base x = Φ (.inl x) by rw [hΦ]; rfl, Φ.symm_apply_apply]
        rfl
      restriction_boundary := r₁ }
  let h₂ : Hom W₂ W :=
    { base := Sum.inr
      contMDiff_base := .inr
      injective_base := Sum.inr_injective
      preserves := Manifold.Orientation.preserves_inr _ _
      map := Sum.inr
      mem_connectionMaps := hr
      proj_map := fun _ => rfl
      boundary := b₂
      incl_boundary := funext fun x => by
        show Sum.map W₁.incl W₂.incl (Φ.symm (b₂.base x)) = _
        rw [show b₂.base x = Φ (.inr x) by rw [hΦ]; rfl, Φ.symm_apply_apply]
        rfl
      restriction_boundary := r₂ }
  have h : IsUnion h₁ h₂ := (isUnion_iff_isCompl _ _).2 isCompl_range_inl_range_inr
  refine ⟨W, h₁, h₂, h, fun V k₁ k₂ => ⟨h.existsUnique_iso, fun ⟨φ, ⟨e₁, e₂⟩, _⟩ => ?_⟩⟩
  have e : ∀ {W' : ThreeManifoldField I G} (h : Hom W' W) (k : Hom W' V), φ.map ∘ h.map = k.map →
      k.base = φ.base ∘ h.base := fun {W'} h k hk => funext fun x => by
    obtain ⟨q, rfl⟩ := W'.bundle.surjective_proj x
    rw [← k.proj_map, ← hk, comp_apply, φ.proj_map, h.proj_map, comp_apply]
  rw [isUnion_iff_isCompl, e h₁ k₁ e₁, e h₂ k₂ e₂, range_comp, range_comp, ← eq_compl_iff_isCompl]
  exact (congrArg (φ.base '' ·) h.1.eq_compl).trans (image_compl_eq φ.base.bijective)

end ChernSimons.ThreeManifoldField
