import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.RowSections

/-!
# The levels of the algebras of the rows

At a multi-index, the composite algebras in rows are the chains of sections of the rows whose
vertices are algebras, and restriction along maps of multi-indices keeps the algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {k : SegalGamma}

/-- The chains of sections among all chains of maps to the powers. -/
def sectionsIncl (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) (j : SimplexCategory) :
    (core ((ihom (stdSimplex.{u}.obj j)).obj (rowSections π k I l : SSet.{u})) : SSet.{u}) ⟶
      levelAmbient 𝒱 k I l j :=
  (core _).ι ≫ (ihom _).map (ofSections π k I l ≫ (rowImage π n k I l).ι)

/-- Different chains of sections are different chains of maps to the powers. -/
theorem mono_sectionsIncl (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)
    (j : SimplexCategory) : Mono (sectionsIncl π k I l j) := by
  have := isIso_toSections (π := π) (k := k) (I := I) (l := l)
  have : IsIso (ofSections π k I l) := inferInstanceAs (IsIso (inv (toSections π k I l)))
  have : Mono ((ihom (stdSimplex.{u}.obj j)).map (ofSections π k I l ≫ (rowImage π n k I l).ι)) :=
    inferInstance
  exact mono_comp _ _

/-- A map that factors has its values among those of the second factor. -/
theorem range_comp_le {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Subcomplex.range (f ≫ g) ≤ Subcomplex.range g :=
  (Subcomplex.range_comp _ _).le.trans (Subcomplex.image_le_range _ _)

/-- Among the chains of maps to the powers, the chains of sections are those of algebras. -/
theorem range_sectionsIncl (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)
    (j : SimplexCategory) :
    Subcomplex.range (sectionsIncl π k I l j) = Subcomplex.range (chainsIncl k π I l j) := by
  rw [range_chainsIncl]
  let e := (core ((ihom (stdSimplex.{u}.obj j)).obj (rowImage π n k I l : SSet.{u}))).ι ≫
    (ihom _).map (rowImage π n k I l).ι
  have h₁ : sectionsIncl π k I l j = coreMap ((ihom _).map (ofSections π k I l)) ≫ e := by
    rw [sectionsIncl, CategoryTheory.Functor.map_comp, coreMap_ι_assoc]
  have h₂ : e = coreMap ((ihom _).map (toSections π k I l)) ≫ sectionsIncl π k I l j := by
    rw [h₁, ← Category.assoc, ← coreMap_comp, ← CategoryTheory.Functor.map_comp,
      toSections_ofSections, CategoryTheory.Functor.map_id, coreMap_id, Category.id_comp]
  exact le_antisymm ((congrArg Subcomplex.range h₁).le.trans (range_comp_le _ _))
    ((congrArg Subcomplex.range h₂).le.trans (range_comp_le _ _))

/-- Maps of shapes and of rows keep the algebras. -/
theorem keepsAlgebras (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
      IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
        IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
    (hn : 1 ≤ n) (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)
    (k : SegalGamma) : KeepsAlgebras π n k := fun g w =>
  (Subcomplex.image_comp _ _ _).le.trans ((Subcomplex.image_monotone _
    (image_rowImage_row_le hπ hdeg k _ w)).trans
      (image_rowImage_restrict_le hπ hdeg hn hgood k g _))

end ComparisonTheorems.TCPresentation
