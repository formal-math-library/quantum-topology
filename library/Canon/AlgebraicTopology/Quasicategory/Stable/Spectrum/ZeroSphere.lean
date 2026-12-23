import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.Basepoint
import Canon.Lemmas.SSet.FunctorComplexVertex

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory

noncomputable section

namespace SSet

/-- The discrete simplicial set on the two points `ULift Bool` is a Kan complex: a map from a
standard simplex to a discrete simplicial set is constant, and the faces of a horn all take the
same value, so the constant simplex at that value fills it.
See more: Lurie, Higher Algebra, proof of Proposition 4.8.2.11, pdf p. 721 (the pointed space
`X₊`, here for `X` the point).

Catalogue: ht-con-smash-product-of-pointed-spaces. -/
theorem kanComplex_zeroSphere :
    KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)) := by
  have key : ∀ {m k : ℕ} (θ : ⦋k⦌ ⟶ ⦋m⦌)
      (g : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)),
      yonedaEquiv (SSet.stdSimplex.map θ ≫ g) = yonedaEquiv g := by
    intro m k θ g
    rw [yonedaEquiv_comp]
    conv_lhs => rw [← yonedaEquiv.symm_apply_apply g]
    rfl
  have keyδ : ∀ {m : ℕ} (j : Fin (m + 2))
      (g : Δ[m + 1] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)),
      yonedaEquiv (stdSimplex.δ j ≫ g) = yonedaEquiv g := fun j g => key _ g
  refine KanComplex.iff.2 fun n i f hf => ?_
  have hex : ∃ j₀ : Fin (n + 2), j₀ ≠ i := by
    by_cases hi : i = 0
    · exact ⟨Fin.last _, fun h => absurd (congrArg Fin.val (h.trans hi)) (by simp)⟩
    · exact ⟨0, Ne.symm hi⟩
  obtain ⟨j₀, hj₀⟩ := hex
  let b : ULift.{u} Bool := yonedaEquiv (f j₀ hj₀)
  refine ⟨yonedaEquiv.symm
    (b : ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)) _⦋n + 1⦌), fun j hj => ?_⟩
  apply yonedaEquiv.injective
  rw [keyδ, Equiv.apply_symm_apply]
  cases n with
  | zero =>
    have h1 := j.isLt
    have h2 := j₀.isLt
    have h3 := i.isLt
    have h4 := Fin.val_ne_of_ne hj
    have h5 := Fin.val_ne_of_ne hj₀
    obtain rfl : j = j₀ := Fin.ext (by omega)
    rfl
  | succ n =>
    rw [horn.isCompatible_iff] at hf
    rcases lt_trichotomy j₀ j with h | rfl | h
    · have e := congrArg yonedaEquiv (hf j₀ j hj₀ hj h)
      rwa [keyδ, keyδ] at e
    · rfl
    · have e := congrArg yonedaEquiv (hf j j₀ hj hj₀ h)
      rw [keyδ, keyδ] at e
      exact e.symm

/-- The Kan complex `S⁰ = {false, true}`, the discrete simplicial set on two points, an object
of `Kan` and so a vertex of `S = N_Δ(Kan)`.
See more: Lurie, Higher Algebra, proof of Proposition 4.8.2.11, pdf p. 721.

Catalogue: ht-con-smash-product-of-pointed-spaces. -/
def zeroSphereKan : Kan.{u} :=
  ⟨(Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool), kanComplex_zeroSphere⟩

/-- The edge `Δ⁰ ⟶ S⁰` of `S`, the map of Kan complexes picking the basepoint `false`.
See more: Lurie, Higher Algebra, proof of Proposition 4.8.2.11, pdf p. 721.

Catalogue: ht-con-smash-product-of-pointed-spaces. -/
def zeroSphereEdge : Spc.{u} _⦋1⦌ :=
  strictOfChain (ComposableArrows.mk₁
    (ObjectProperty.homMk (yonedaEquiv.symm (ULift.up false)) : ptK.{u} ⟶ zeroSphereKan.{u}))

/-- The pointed `0`-sphere `S⁰ ∈ S_*`: the edge `Δ⁰ ⟶ S⁰` of `S` (`zeroSphereEdge`), out of the
final vertex `Δ⁰`, as a vertex of `S_*`. This is the object that Lurie, Higher Algebra,
Remark 4.8.2.14 names as the unit object of the smash product symmetric monoidal structure on
`S_*`; that it is a unit is not proved here.
See more: Lurie, Higher Algebra, Remark 4.8.2.14, pdf p. 721.
See more: Lurie, Higher Algebra, proof of Proposition 4.8.2.11, pdf p. 721.

Catalogue: ht-con-smash-product-of-pointed-spaces. -/
def zeroSphere : infinityCategoryOfPointedSpaces.{u} _⦋0⦌ :=
  ⟨diagramVertex (yonedaEquiv.symm zeroSphereEdge.{u}), fun f => by
    rw [simplex_zero_hom_eq_id f, op_id, Functor.map_id_apply]
    have h : (evalAt Spc.{u} (stdSimplex.obj₀Equiv.symm 0)).app _
        (diagramVertex (yonedaEquiv.symm zeroSphereEdge.{u})) = pt.{u} := by
      unfold diagramVertex
      rw [← yonedaEquiv_comp]
      unfold evalAt
      rw [curry_evAt, lift_fst_assoc, yonedaEquiv_comp, yonedaEquiv_const]
      exact vertex_ext _ _ rfl
    show IsHomTerminal Spc.{u} _
    rw [← evalAt_app_eq_homOfVertex_app, h]
    exact isHomTerminal_pt⟩

end SSet
