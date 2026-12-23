/-
Strong arrows: chains of maps between algebras as algebras in a category of chains.
-/
import Canon.HigherCat.PointedMorita
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Families
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Maps

/-!
# Strong arrows

Let `π` be the rows of a symmetric monoidal `(∞, 1 + m)`-category `C`.  For a simplicial set `K`
and a multi-index `l`, the *strong arrows* of shape `(K, l)` are the maps from `K` to the row `l`,
with the transformations between them whose components at the vertices of `K` are 1-morphisms of
`C`.  For a simplex `K` they form the `(∞, 1)`-category of functors from a walking string of cells
of shape `l` to `C`.  A chain of maps, in the row `l`, between algebras of `C` is the same as an
algebra in the category of strong arrows.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.StrongArrows.strongArrows π K l`: the strong arrows of shape
  `(K, l)`.
* `ComparisonTheorems.TCPresentation.StrongArrows.exists_strongArrows`,
  `ComparisonTheorems.TCPresentation.StrongArrows.exists_rowAlg_of_strongArrows`: the maps from `K` to the
  algebras of the row `l` are the families of strong arrows with composite algebras as values.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation.StrongArrows

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (K : SSet.{u}) (l : Fin m → SimplexCategory)

/-- The *strong arrows* of shape `(K, l)` in the rows `π`: the maps from `K` to the row `l` that are
constant over the pointed finite sets and whose values at the vertices of `K` come from the row at
`(0, …, 0)`, and so do those of the transformations between them.  So an object is a diagram of
shape `K` of cells of shape `l`, and a morphism has a 1-morphism at every vertex of `K` and
invertible cells for the edges of `K`. -/
noncomputable abbrev strongArrows : ((ihom K).obj (𝒱.obj (op l))).Subcomplex :=
  strongMaps (𝒱.map (toZero l).op) (π.app (op l)) K

variable {π K l}

variable {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- The algebras of a row, as maps to the simplicial set containing its power. -/
noncomputable abbrev rowMaps (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    (rowAlg π n k I l : SSet.{u}) ⟶ (ihom (NDelta.over.{u} I)).obj
      ((ihom (gammaUnder.{u}.obj (op k))).obj (𝒱.obj (op l)) ⊗ NDelta.{u} n) :=
  powerMaps (rowAlg π n k I l)

/-- The algebras of a row are algebras in its power. -/
theorem rowAlg_le : rowAlg π n k I l ≤
    DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj (π.app (op l)) n k) :=
  inf_le_left

/-- An algebra of a row, as a map to the simplicial set containing its power. -/
noncomputable abbrev rowValue (b : (rowAlg π n k I l : SSet.{u}) _⦋0⦌) :
    NDelta.over.{u} I ⟶ (ihom (gammaUnder.{u}.obj (op k))).obj (𝒱.obj (op l)) ⊗ NDelta.{u} n :=
  (homVertexEquiv _ _).symm ((rowMaps π n k I l).app _ b)

/-- The image in the row `l` of an algebra of the row at `(0, …, 0)`. -/
noncomputable abbrev degenerate (l : Fin m → SimplexCategory)
    (c : NDelta.over.{u} I ⟶ (deltaPower (π.app (op (zeroIndex m))) n k : SSet.{u})) :
    NDelta.over.{u} I ⟶ (ihom (gammaUnder.{u}.obj (op k))).obj (𝒱.obj (op l)) ⊗ NDelta.{u} n :=
  c ≫ (deltaPower (π.app (op (zeroIndex m))) n k).ι ≫
    (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map (toZero l).op) ▷ NDelta.{u} n

/-- Every algebra of a row comes from a composite algebra of the row at `(0, …, 0)`. -/
theorem exists_degenerate_eq (b : (rowAlg π n k I l : SSet.{u}) _⦋0⦌) :
    ∃ c, DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k) I c ∧
      degenerate l c = rowValue b := by
  obtain ⟨c, hc, e⟩ := (vertex_mem_fullSubcomplex_iff _).1 b.2.2
  refine ⟨(homVertexEquiv _ _).symm c, (vertex_mem_fullSubcomplex_iff _).1 hc.2, ?_⟩
  exact (homVertexEquiv_symm_map_app _ _).symm.trans (congrArg _ e)

/-- A family of maps from `K` to the row `l`, with parameters that belong to the `k`-th power and to
the nerve of the opposite of `Δⁿ_{/I}`, *is a composite algebra at the vertex* `v` of `K` if its
value there is one, of shape `I`, in the `k`-th power of the row at `(0, …, 0)`. -/
def IsCompositeAt (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})
    (F : gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I ⟶ (ihom K).obj (𝒱.obj (op l)))
    (v : K _⦋0⦌) : Prop :=
  ∃ c, DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k) I c ∧
    F ≫ evalVertex (𝒱.obj (op l)) v = MonoidalClosed.uncurry (degenerate l c ≫ fst _ _)

/-- Chains of maps between algebras of a row are algebras of strong arrows. -/
theorem exists_strongArrows (G : K ⟶ (rowAlg π n k I l : SSet.{u})) :
    ∃ M : gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I ⟶ (strongArrows π K l : SSet.{u}),
      M ≫ (strongArrows π K l).ι = family (G ≫ rowMaps π n k I l) ∧
      ∀ v : K _⦋0⦌, IsCompositeAt π (M ≫ (strongArrows π K l).ι) v := by
  have hv (v : K _⦋0⦌) : IsCompositeAt π (family (G ≫ rowMaps π n k I l)) v := by
    obtain ⟨c, hc, e⟩ := exists_degenerate_eq (G.app _ v)
    exact ⟨c, hc, (family_evalVertex _ v).trans
      (congrArg (fun z => MonoidalClosed.uncurry (z ≫ fst _ _)) e.symm)⟩
  have hr : Subcomplex.range (family (G ≫ rowMaps π n k I l)) ≤ strongArrows π K l := by
    refine le_inf ?_ (le_iInf fun v => ?_)
    · have h := family_comp_powerMaps_map rowAlg_le G
      rintro Δ _ ⟨x, rfl⟩
      exact ⟨_, (congrArg (fun φ => φ.app Δ x) h).symm⟩
    · obtain ⟨c, -, h⟩ := hv v
      have e : degenerate l c ≫ fst _ _ = (c ≫ (deltaPower (π.app (op (zeroIndex m))) n k).ι ≫
          fst _ _) ≫ (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map (toZero l).op) := by
        simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
      rw [e, MonoidalClosed.uncurry_natural_right] at h
      rintro Δ _ ⟨x, rfl⟩
      exact ⟨_, (congrArg (fun φ => φ.app Δ x) h).symm⟩
  refine ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ hr, fun v => ?_⟩
  rw [Subcomplex.lift_ι]
  exact hv v

/-- Algebras of strong arrows are chains of maps between algebras of a row, if composite algebras of
the row at `(0, …, 0)` are algebras of this row. -/
theorem exists_rowAlg_of_strongArrows (v₀ : K _⦋0⦌)
    (hπ : ∀ c, DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k) I c →
      ∃ b : (rowAlg π n k I l : SSet.{u}) _⦋0⦌, rowValue b = degenerate l c)
    (M : gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I ⟶ (strongArrows π K l : SSet.{u}))
    (hM : ∀ v : K _⦋0⦌, IsCompositeAt π (M ≫ (strongArrows π K l).ι) v) :
    ∃ G : K ⟶ (rowAlg π n k I l : SSet.{u}),
      G ≫ rowMaps π n k I l = ofFamily (M ≫ (strongArrows π K l).ι) (NDelta.overProj.{u} I) := by
  let A := gammaUnder.{u}.obj (op k)
  let q := π.app (op l)
  let F := M ≫ (strongArrows π K l).ι
  have hM' (v : K _⦋0⦌) : ∃ b : (rowAlg π n k I l : SSet.{u}) _⦋0⦌,
      F ≫ evalVertex _ v = MonoidalClosed.uncurry (rowValue b ≫ fst _ _) := by
    obtain ⟨c, hc, h⟩ := hM v
    obtain ⟨b, hb⟩ := hπ c hc
    exact ⟨b, hb ▸ h⟩
  refine exists_hom_of_family ?_ hM'
  have hb : F ≫ evalVertex _ v₀ ≫ q = A ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n k := by
    obtain ⟨b, hb⟩ := hM' v₀
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hb).trans
      (uncurry_powerMaps_comp rowAlg_le b))
  rw [← hb]
  refine (Category.assoc _ _ _).trans ((congrArg (M ≫ ·)
    (strongMaps.ι_comp_map _ _ v₀)).trans ?_)
  simp only [F, Category.assoc]
  rfl

end ComparisonTheorems.TCPresentation.StrongArrows
