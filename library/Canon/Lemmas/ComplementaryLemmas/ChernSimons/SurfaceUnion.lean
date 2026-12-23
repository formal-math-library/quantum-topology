/-
Disjoint unions of fields on closed surfaces, as bordered fields.
-/
import Canon.ChernSimons.Classical.BorderedCategory
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedUnion
import Canon.Lemmas.FurtherTheory.ChernSimons.CorrespondenceLaws

/-!
# Disjoint unions of closed surfaces

Maps of surfaces with the bundle maps of a disjoint union of bordered fields have complementary
images, so their Chern–Simons lines have a product. The empty surface is the disjoint union of two
copies of itself, and the field with the opposite orientation is the same as a bordered field.
-/

open ChernSimons FurtherTheory.BorderedField
open scoped Manifold ContDiff

namespace ComplementaryLemmas.SurfaceUnion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Maps of surfaces with the bundle maps of a disjoint union have complementary images. -/
theorem isUnion_of_map_eq {S₁ S₂ S : SurfaceField I G} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S}
    (u : DisjointUnion S₁.toBordered S₂.toBordered S.toBordered) (e₁ : u.mapLeft = h₁.map)
    (e₂ : u.mapRight = h₂.map) : SurfaceField.IsUnion h₁ h₂ := by
  have b₁ : u.homLeft.base = h₁.base := funext (ChernSimons.BorderedField.base_congr
    (W' := S₁.toBordered) (W := S.toBordered) u.homLeft.proj_map h₁.proj_map e₁)
  have b₂ : u.homRight.base = h₂.base := funext (ChernSimons.BorderedField.base_congr
    (W' := S₂.toBordered) (W := S.toBordered) u.homRight.proj_map h₂.proj_map e₂)
  have h := u.isUnion.1
  rwa [b₁, b₂] at h

/-- The empty surface is the disjoint union of two copies of itself. -/
theorem exists_of_isEmpty (S : SurfaceField I G) [IsEmpty S.toBordered.carrier] :
    ∃ (i : S.Hom S) (u : DisjointUnion S.toBordered S.toBordered S.toBordered),
      i.map = id ∧ u.mapLeft = i.map ∧ u.mapRight = i.map := by
  let e : S.toBordered.Iso S.toBordered := CategoryTheory.CategoryStruct.id S.toBordered
  let i : S.Hom S :=
    { base := id
      contMDiff_base := contMDiff_id
      injective_base := Function.injective_id
      preserves := e.preserves
      map := id
      mem_connectionMaps := e.mem_connectionMaps
      proj_map := fun _ => rfl }
  have hu : ChernSimons.BorderedField.IsUnion (isoHom e) (isoHom e) :=
    ⟨⟨Set.disjoint_left.2 fun z => isEmptyElim z,
      codisjoint_iff.2 (Set.ext fun z => isEmptyElim z)⟩, by
        rw [Set.union_self]; exact e.image_boundarySection⟩
  exact ⟨i, DisjointUnion.ofIsUnion hu, rfl, rfl, rfl⟩

/-- The field with the opposite orientation is the same as a bordered field. -/
theorem exists_reverse_iso (S : SurfaceField I G) :
    ∃ h : S.reverse.toBordered.Iso S.toBordered.reverse, h.map = id :=
  let e : S.toBordered.reverse.Iso S.toBordered.reverse :=
    CategoryTheory.CategoryStruct.id S.toBordered.reverse
  ⟨{  base := e.base
      preserves := e.preserves
      map := e.map
      mem_connectionMaps := e.mem_connectionMaps
      proj_map := e.proj_map
      image_boundarySection := by simp [Set.range_eq_empty] }, rfl⟩

variable [FiniteDimensional ℝ E] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}

/-- A product is the product of the Chern–Simons lines of a disjoint union if it goes to that
product. -/
theorem isUnionProduct_of_forall {S₁ S₂ S : SurfaceField I G} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S}
    {L₁ L₂ L : Type} [AddCommGroup L₁] [Module ℂ L₁] [AddCommGroup L₂] [Module ℂ L₂]
    [AddCommGroup L] [Module ℂ L] {f₁ : L₁ ≃ₗ[ℂ] D.line S₁.surface.orientation S₁.connection}
    {f₂ : L₂ ≃ₗ[ℂ] D.line S₂.surface.orientation S₂.connection}
    {f : L ≃ₗ[ℂ] D.line S.surface.orientation S.connection} {m : L₁ →ₗ[ℂ] L₂ →ₗ[ℂ] L}
    (u : DisjointUnion S₁.toBordered S₂.toBordered S.toBordered) (e₁ : u.mapLeft = h₁.map)
    (e₂ : u.mapRight = h₂.map)
    (h : ∀ μ, IsUnionProduct D h₁ h₂ μ → ∀ a b, f (m a b) = μ (f₁ a) (f₂ b)) :
    IsUnionProduct D h₁ h₂
      ((m.compl₁₂ f₁.symm.toLinearMap f₂.symm.toLinearMap).compr₂ f.toLinearMap) := by
  obtain ⟨μ, hμ, -⟩ := ChernSimons.exists_isUnionProduct D (isUnion_of_map_eq u e₁ e₂)
  convert hμ using 1
  refine LinearMap.ext₂ fun s t => (h μ hμ _ _).trans ?_
  rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- A value of a product that goes to the product of the Chern–Simons lines. -/
theorem apply_eq_mul {S₁ S₂ S : SurfaceField I G} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S}
    {L₁ L₂ L : Type} [AddCommGroup L₁] [Module ℂ L₁] [AddCommGroup L₂] [Module ℂ L₂]
    [AddCommGroup L] [Module ℂ L] {f₁ : L₁ ≃ₗ[ℂ] D.line S₁.surface.orientation S₁.connection}
    {f₂ : L₂ ≃ₗ[ℂ] D.line S₂.surface.orientation S₂.connection}
    {f : L ≃ₗ[ℂ] D.line S.surface.orientation S.connection} {m : L₁ →ₗ[ℂ] L₂ →ₗ[ℂ] L}
    (h : IsUnionProduct D h₁ h₂
      ((m.compl₁₂ f₁.symm.toLinearMap f₂.symm.toLinearMap).compr₂ f.toLinearMap)) (a : L₁) (b : L₂)
    {F : PrincipalBundle.connectionMaps D.connection S.connection}
    {F₁ : PrincipalBundle.connectionMaps D.connection S₁.connection}
    {F₂ : PrincipalBundle.connectionMaps D.connection S₂.connection}
    {y : Manifold.SmoothFundamentalCycle S.surface.orientation 2}
    {y₁ : Manifold.SmoothFundamentalCycle S₁.surface.orientation 2}
    {y₂ : Manifold.SmoothFundamentalCycle S₂.surface.orientation 2} (hF₁ : F₁.1 = F.1 ∘ h₁.map)
    (hF₂ : F₂.1 = F.1 ∘ h₂.map) (hy : y.chain = Manifold.pushChain h₁.contMDiff_base 2 y₁.chain +
      Manifold.pushChain h₂.contMDiff_base 2 y₂.chain) :
    (f (m a b)).1 F y = (f₁ a).1 F₁ y₁ * (f₂ b).1 F₂ y₂ := by
  have h' := h.2 (f₁ a) (f₂ b) F F₁ F₂ y y₁ y₂ hF₁ hF₂ hy
  rwa [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h'

/-- The Chern–Simons line of a surface has a reversal. -/
theorem exists_isReversal {S : SurfaceField I G}
    {p : S.reverse.toBordered.Iso S.toBordered.reverse →
      (D.line S.reverse.surface.orientation S.reverse.connection →ₛₗ[starRingEnd ℂ]
        D.line S.surface.orientation S.connection) → Prop}
    (hp : ∀ h Φ, h.map = id → IsReversal D S Φ → p h Φ) :
    ∃ h : S.reverse.toBordered.Iso S.toBordered.reverse, ∃ Φ, h.map = id ∧ IsReversal D S Φ ∧
      p h Φ := by
  obtain ⟨h, hid⟩ := exists_reverse_iso S
  obtain ⟨Φ, hΦ, -⟩ := ChernSimons.exists_isReversal D S
  exact ⟨h, Φ, hid, hΦ, hp h Φ hid hΦ⟩

end ComplementaryLemmas.SurfaceUnion
