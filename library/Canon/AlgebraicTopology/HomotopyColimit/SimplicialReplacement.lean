import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Canon.Topology.Category.DeltaGenerated

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.Functor

variable {I : Type u} [SmallCategory I]

/-- The simplicial replacement `srep(D)_n = ⊔_{i₀ ← i₁ ← ⋯ ← iₙ} D(iₙ)` of a diagram of spaces:
`θ : [m] → [n]` sends the summand of a chain `σ` to the summand of `σ ∘ θ` by
`D(iₙ → i_{θ m})`, so `d_j` for `j < n` is the identity on summands and `d_n` applies the last
map of `σ`; `s_j` inserts an identity. It is the two-sided bar construction over `Iᵒᵖ` with
`G = D`, `F = ∗` and the projection `T(v, m) = v`.
See more: Dugger, A primer on homotopy colimits, §4, unnumbered.
Catalogue: ht-con-simplicial-replacement-of-a-diagram. -/
noncomputable def topSimplicialReplacement (D : I ⥤ TopCat.{u}) : SimplicialObject TopCat.{u} :=
  SimplicialObject.twoSidedBar (Functor.const TopCat.{u}) (unopUnop I ⋙ D)
    ((Functor.const Iᵒᵖ).obj (⊤_ TopCat.{u}))

/-- The alternative simplicial replacement `[n] ↦ ⊔_{i₀ → i₁ → ⋯ → iₙ} D(i₀)`, indexed by the
nerve of `I` instead of that of `Iᵒᵖ`: `d_0` applies `D(i₀ → i₁)`, the other faces are the
identity on summands. It is `B_•(∗, I, D)` with the projection `T(v, m) = m`.
See more: Dugger, A primer on homotopy colimits, Remark 4.2, formula (4.3).
Catalogue: ht-con-alternative-simplicial-replacement-indexed-by-chains-i0-i1-i. -/
noncomputable def simplicialReplacement' (D : I ⥤ TopCat.{u}) : SimplicialObject TopCat.{u} :=
  SimplicialObject.twoSidedBar ((Functor.const TopCat.{u}).obj (𝟭 TopCat.{u}))
    ((Functor.const Iᵒᵖ).obj (⊤_ TopCat.{u})) D

end CategoryTheory.Functor

namespace CategoryTheory.SimplicialObject

/-- The natural map `|X| → coeq(d₀, d₁ : X₁ ⇒ X₀)` of a simplicial space: on `X_n × Δⁿ` it
collapses `Δⁿ` and maps `X_n → X_0` by the vertex `0 ∈ [n]`; the vertices of a simplex agree
in the coequalizer, so this is well defined on the coend.
See more: Dugger, A primer on homotopy colimits, §3.7, unnumbered.
Catalogue: ht-con-natural-map-from-the-geometric-realization-of-a-simplicial-s. -/
noncomputable def realizationToCoequalizer (X : SimplicialObject TopCat.{u}) :
    geometricRealization.obj X ⟶ coequalizer (X.δ (n := 0) 0) (X.δ 1) :=
  coend.desc (F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X)
    (fun n ↦ fst _ _ ≫ X.map (SimplexCategory.const ⦋0⦌ n 0).op ≫ coequalizer.π _ _)
    fun i j g ↦ by
      have key (k : Fin (j.len + 1)) :
          X.map (SimplexCategory.const ⦋0⦌ j k).op ≫ coequalizer.π (X.δ (n := 0) 0) (X.δ 1) =
            X.map (SimplexCategory.const ⦋0⦌ j 0).op ≫ coequalizer.π (X.δ (n := 0) 0) (X.δ 1) := by
        let e : ⦋1⦌ ⟶ j := SimplexCategory.mkOfLe (n := j.len) 0 k (Fin.zero_le k)
        rw [show SimplexCategory.const ⦋0⦌ j k = SimplexCategory.δ 0 ≫ e from
            SimplexCategory.Hom.ext_zero_left _ _,
          show SimplexCategory.const ⦋0⦌ j 0 = SimplexCategory.δ 1 ≫ e from
            SimplexCategory.Hom.ext_zero_left _ _, op_comp, op_comp, X.map_comp, X.map_comp,
          Category.assoc, Category.assoc]
        exact congrArg (X.map e.op ≫ ·) (coequalizer.condition (X.δ (n := 0) 0) (X.δ 1))
      dsimp [SimplexCategory.realizationBifunctor]
      rw [whiskerRight_fst_assoc, whiskerLeft_fst_assoc, ← X.map_comp_assoc, ← op_comp,
        SimplexCategory.const_comp, key]

end CategoryTheory.SimplicialObject

namespace CategoryTheory.Functor

variable {I : Type u} [SmallCategory I]

/-- The map `coeq(d₀, d₁ : srep(D)₁ ⇒ srep(D)₀) → colim D`, `colim_i` on the summand `D(i)`:
`d₀` and `d₁` differ on the summand of `σ : i₁ → i₀` by `D(σ)`, which the colimit identifies.
See more: Dugger, A primer on homotopy colimits, §4.10, unnumbered.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
noncomputable def simplicialReplacementToColimit (D : I ⥤ TopCat.{u}) :
    coequalizer (D.topSimplicialReplacement.δ (n := 0) 0)
      (D.topSimplicialReplacement.δ 1) ⟶ colimit D :=
  coequalizer.desc (Limits.Sigma.desc fun σ ↦ colimit.ι D (σ.obj (Fin.last _)).unop)
    (Limits.Sigma.hom_ext _ _ fun σ ↦ by
      dsimp only [SimplicialObject.δ]
      have h {Z W : TopCat.{u}} {β : Type u} (f : β → TopCat.{u}) [HasCoproduct f] (b : β)
          (M : Z ⟶ f b) (p : ∀ b, f b ⟶ W) :
          (M ≫ Limits.Sigma.ι f b) ≫ Limits.Sigma.desc p = M ≫ p b := by
        rw [Category.assoc, Limits.Sigma.ι_desc]
      erw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc_assoc, h, h]
      simp only [Nat.reduceAdd, Fin.reduceLast, Fin.isValue, comp_obj, prod_obj, unopUnop_obj,
        const_obj_obj, uncurry_obj_obj, Quiver.Hom.unop_op, Monotone.functor_obj, homOfLE_leOfHom,
        comp_map, prod_map, unopUnop_map, const_obj_map, uncurry_obj_map, const_map_app,
        Category.comp_id, colimit.w])

/-- The canonical map `hocolim D = |srep(D)| → colim D`, the composite of
`|srep(D)| → coeq(srep(D)₁ ⇒ srep(D)₀)` with `coeq(srep(D)₁ ⇒ srep(D)₀) → colim D`.
See more: Dugger, A primer on homotopy colimits, §4.10, unnumbered.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
noncomputable def hocolimToColimit (D : I ⥤ TopCat.{u}) :
    SimplicialObject.geometricRealization.obj D.topSimplicialReplacement ⟶ colimit D :=
  D.topSimplicialReplacement.realizationToCoequalizer ≫ D.simplicialReplacementToColimit

variable {J : Type u} [SmallCategory J]

/-- The map of simplicial spaces `φ_α : srep(α*X) → srep(X)` induced by `α : I ⥤ J`: the summand
`(α*X)(iₙ) = X(α iₙ)` of a chain `[i₀ ← ⋯ ← iₙ]` goes identically to the summand of
`[α i₀ ← ⋯ ← α iₙ]`.
See more: Dugger, A primer on homotopy colimits, §6.5, unnumbered.
Catalogue: ht-con-natural-map-hocolim-i-x-hocolim-j-x. -/
noncomputable def simplicialReplacementMap (α : I ⥤ J) (X : J ⥤ TopCat.{u}) :
    (α ⋙ X).topSimplicialReplacement ⟶ X.topSimplicialReplacement where
  app n := Limits.Sigma.desc fun σ ↦ Limits.Sigma.ι
    (fun τ : ComposableArrows Jᵒᵖ n.unop.len ↦ X.obj (τ.obj (Fin.last _)).unop) (σ ⋙ α.op)
  naturality n m θ := Limits.Sigma.hom_ext _ _ fun σ ↦ by
    have h {Z W : TopCat.{u}} {β : Type u} (f : β → TopCat.{u}) [HasCoproduct f] (b : β)
      (M : Z ⟶ f b) (p : ∀ b, f b ⟶ W) :
      (M ≫ Limits.Sigma.ι f b) ≫ Limits.Sigma.desc p = M ≫ p b := by
      rw [Category.assoc, Limits.Sigma.ι_desc]
    erw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc_assoc, h, Limits.Sigma.ι_desc]
    rfl

/-- The natural map `φ_α : hocolim_I α*X → hocolim_J X`, the realization of
`simplicialReplacementMap α X`.
See more: Dugger, A primer on homotopy colimits, §6.5, unnumbered.
Catalogue: ht-con-natural-map-hocolim-i-x-hocolim-j-x. -/
noncomputable def hocolimMap (α : I ⥤ J) (X : J ⥤ TopCat.{u}) :
    SimplicialObject.geometricRealization.obj (α ⋙ X).topSimplicialReplacement ⟶
      SimplicialObject.geometricRealization.obj X.topSimplicialReplacement :=
  SimplicialObject.geometricRealization.map (simplicialReplacementMap α X)

end CategoryTheory.Functor

namespace TopCat

/-- A *homotopy decomposition* of `X`: a diagram `D : I ⥤ TopCat` with a map
`f : colimit D ⟶ X` such that the composite `hocolim D ⟶ colimit D ⟶ X` is a weak equivalence,
i.e. a bijection on path components and on `πₙ` for all `n` and all basepoints (read on the
Delta-generated coreflections, which have the same points, paths and spheres).
See more: Dugger, A primer on homotopy colimits, §22, unnumbered.
Catalogue: ht-def-homotopy-decomposition. -/
def IsHomotopyDecomposition {I : Type u} [SmallCategory I] (D : I ⥤ TopCat.{u})
    {X : TopCat.{u}} (f : colimit D ⟶ X) : Prop :=
  DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (D.hocolimToColimit ≫ f))

end TopCat
