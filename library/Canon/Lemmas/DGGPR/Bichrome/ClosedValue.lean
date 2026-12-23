import Canon.Lemmas.DGGPR.Bichrome.Parts
import Canon.Lemmas.DGGPR.ConnectedValue
import Canon.Lemmas.DGGPR.PartMaps

/-!
# The values of closed bichrome cobordisms

## Main results

* `DGGPR.IsRenormalizedValueAt.mapDiffeomorph`: values follow diffeomorphisms.
* `DGGPR.isClosedValue_iff_of_isGluing`: the values of a disjoint union are the products of values
  of its parts.
* `DGGPR.IsClosedValue.unique`: closed cobordisms have at most one value when connected ones do.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe w v u

namespace DGGPR

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i}
  {Λ : 𝟙_ C ⟶ F} {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}

/-- The values of the renormalised invariant follow diffeomorphisms. -/
theorem IsRenormalizedValueAt.mapDiffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'} {T : InManifold (BichromeColour C) o}
    {V : C} {z : k} (h : IsRenormalizedValueAt k θ hF Λ t D δ T V z) (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf : o.Preserves o' f) :
    IsRenormalizedValueAt k θ hF Λ t D δ (T.mapDiffeomorph f hf) V z := by
  obtain ⟨hR, n, L, Tb, φ, G, κ, x, hpres, hred, hx, rfl⟩ := h
  exact ⟨hR, n, L, Tb, _, G, κ, x, hpres.comp_diffeomorph f hf, hred, hx, rfl⟩

variable {M N X : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
  DecoratedSurface.empty}

/-- A connected closed cobordism has the values of its graph carried to another manifold. -/
theorem IsRenormalizedValueAt.isClosedValue_of_diffeomorph
    {T : InManifold (BichromeColour C) X.toDecorated.toBordismB.orientation} {V : C} {z : k}
    (hz : IsRenormalizedValueAt k θ hF Λ t D δ T V z) (hT : X.toDecorated.HasClosedGraph T)
    [ConnectedSpace X.toDecorated.toBordismB.carrier]
    (ψ : M.toDecorated.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      X.toDecorated.toBordismB.carrier)
    (hψ : M.toDecorated.toBordismB.orientation.Preserves X.toDecorated.toBordismB.orientation ψ)
    (hfig : M.toDecorated.graph.figure.map ψ = X.toDecorated.graph.figure) :
    IsClosedValue k θ hF Λ t D δ M (δ ^ M.toDecorated.weight * z) := by
  refine .connected M (ψ.symm.surjective.connectedSpace ψ.symm.continuous)
    (T.mapDiffeomorph ψ.symm hψ.diffeomorph_symm) ?_ V z (hz.mapDiffeomorph ψ.symm _)
  refine (congrArg (BordismFigure.map ψ.symm) hT).trans ?_
  rw [← hfig, BordismFigure.map_map_eq ψ ψ.symm _ (ψ.mdifferentiable (by simp))
    (ψ.symm.mdifferentiable (by simp)), show ψ.symm ∘ ψ = id from funext ψ.symm_apply_apply]
  exact BordismFigure.map_id_eq _

/-- **The values of a disjoint union** are the products of values of its parts. -/
theorem isClosedValue_iff_of_isGluing (hδ : δ ≠ 0)
    (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) {x : k} :
    IsClosedValue k θ hF Λ t D δ X x ↔ ∃ y z, IsClosedValue k θ hF Λ t D δ M y ∧
      IsClosedValue k θ hF Λ t D δ N z ∧ x = y * z := by
  have hE : (DecoratedSurface.empty : DecoratedSurface C).blue = DecoratedSurface.empty :=
    DecoratedSurface.ext_of_isEmpty _ _ rfl
  refine ⟨fun hx => ?_, fun ⟨y, z, hy, hz, e⟩ => e ▸ .union M N X y z hy hz h⟩
  induction hx generalizing M N with
  | empty X hX =>
    obtain ⟨j₁, j₂, -⟩ := id h
    exact ⟨_, _, .empty M ⟨fun x => hX.false (j₁ x)⟩, .empty N ⟨fun x => hX.false (j₂ x)⟩, by
      rw [h.weight_eq_add, zpow_add₀ hδ]⟩
  | connected X hX T hT V z hz =>
    rw [h.weight_eq_add, zpow_add₀ hδ]
    rcases h.exists_diffeomorph hE with ⟨h0, ψ, hψ, hfig⟩ | ⟨h0, ψ, hψ, hfig⟩
    · exact ⟨_, _, .empty M h0, hz.isClosedValue_of_diffeomorph hT ψ hψ hfig, mul_assoc _ _ _⟩
    · exact ⟨_, _, hz.isClosedValue_of_diffeomorph hT ψ hψ hfig, .empty N h0,
        mul_right_comm _ _ _⟩
  | union P Q X y z hP hQ h' ihP ihQ =>
    obtain ⟨A, B, A', B', h₁, h₂, h₃, h₄⟩ := h'.exists_refinement hE h
    obtain ⟨hA, hB⟩ := P.isBichrome.of_isGluing hE h₁
    obtain ⟨hA', hB'⟩ := Q.isBichrome.of_isGluing hE h₂
    obtain ⟨a, b, ha, hb, rfl⟩ := ihP (M := ⟨A, hA⟩) (N := ⟨B, hB⟩) h₁
    obtain ⟨a', b', ha', hb', rfl⟩ := ihQ (M := ⟨A', hA'⟩) (N := ⟨B', hB'⟩) h₂
    exact ⟨_, _, .union _ _ M a a' ha ha' h₃, .union _ _ N b b' hb hb' h₄,
      mul_mul_mul_comm _ _ _ _⟩

/-- **Closed cobordisms have at most one value** when the connected ones do. -/
theorem IsClosedValue.unique (hδ : δ ≠ 0)
    (h : ∀ X : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, ConnectedSpace X.toDecorated.toBordismB.carrier →
      ∀ (T : InManifold (BichromeColour C) X.toDecorated.toBordismB.orientation) (V V' : C)
        (z z' : k), X.toDecorated.HasClosedGraph T → IsRenormalizedValueAt k θ hF Λ t D δ T V z →
          IsRenormalizedValueAt k θ hF Λ t D δ T V' z' → z = z')
    {x y : k} (hx : IsClosedValue k θ hF Λ t D δ X x) (hy : IsClosedValue k θ hF Λ t D δ X y) :
    x = y := by
  induction hx generalizing y with
  | empty X hX => exact ((hy.eq_or_exists hδ).1 hX).symm
  | connected X hX T hT V z hz =>
    obtain ⟨T', V', z', hT', hz', rfl⟩ := (hy.eq_or_exists hδ).2 hX
    obtain rfl : T = T' := InManifold.ext_figure (hT.trans hT'.symm)
    rw [h X hX T V V' z z' hT hz hz']
  | union M N X y z _ _ hX ihM ihN =>
    obtain ⟨y', z', hy', hz', rfl⟩ := (isClosedValue_iff_of_isGluing hδ hX).1 hy
    rw [ihM hy', ihN hz']

end DGGPR

end
