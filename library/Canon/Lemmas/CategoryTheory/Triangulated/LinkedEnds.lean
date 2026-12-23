/-
Morphisms that link the two ends of a triangle.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Morphisms that link the two ends of a triangle

Let `S` be an endofunctor of a pretriangulated category.  An arrow links `A` and `B` if its source
`Y` stands in a triangle `A ⟶ Y ⟶ B`, its target is a copy of `S Y` and the composite
`A ⟶ Y ⟶ S Y ⟶ S B` is an isomorphism.  This passes to isomorphic arrows and through functors
that commute with `S`.  If there are no maps `A ⟶ B` and `A⟦1⟧ ⟶ B` it does not depend on the copy,
and then, in a homological functor that forgets `S`, the image of `A` generates the value at `Y`
under the operator of the arrow.

## Main definitions and results

* `CategoryTheory.Pretriangulated.LinksEnds`
* `CategoryTheory.Pretriangulated.LinksEnds.exists_isIso`
* `CategoryTheory.Pretriangulated.eq_top_of_range_le`
-/

open CategoryTheory Limits

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (S : C ⥤ C)

/-- The arrow links the ends `A` and `B` of a triangle through its source. -/
def LinksEnds (f : Arrow C) (A B : C) : Prop :=
  ∃ (ι : A ⟶ f.left) (π : f.left ⟶ B) (δ : B ⟶ A⟦(1 : ℤ)⟧) (e : f.right ≅ S.obj f.left),
    Triangle.mk ι π δ ∈ distTriang C ∧ IsIso (ι ≫ f.hom ≫ e.hom ≫ S.map π)

variable {S} {f f' : Arrow C} {A A' B B' : C}

/-- Linking passes to isomorphic arrows. -/
theorem LinksEnds.of_iso (h : LinksEnds S f A B) (g : f ≅ f') : LinksEnds S f' A B := by
  obtain ⟨ι, π, δ, e, hT, hi⟩ := h
  refine ⟨ι ≫ g.hom.left, g.inv.left ≫ π, δ,
    (Arrow.rightFunc.mapIso g).symm ≪≫ e ≪≫ S.mapIso (Arrow.leftFunc.mapIso g), ?_, ?_⟩
  · exact isomorphic_distinguished _ hT _ (Triangle.isoMk (Triangle.mk _ _ _) _ (Iso.refl _)
      (Arrow.leftFunc.mapIso g).symm (Iso.refl _)
      (show (ι ≫ g.hom.left) ≫ g.inv.left = 𝟙 A ≫ ι by simp [← Arrow.comp_left])
      (show (g.inv.left ≫ π) ≫ 𝟙 B = g.inv.left ≫ π by simp)
      (show δ ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 A) = 𝟙 B ≫ δ by simp))
  · have hw : g.hom.left ≫ f'.hom = f.hom ≫ g.hom.right := g.hom.w
    convert hi using 1
    show (ι ≫ g.hom.left) ≫ f'.hom ≫ (g.inv.right ≫ e.hom ≫ S.map g.hom.left) ≫
      S.map (g.inv.left ≫ π) = _
    simp only [Category.assoc, reassoc_of% hw]
    rw [← Arrow.comp_right_assoc, g.hom_inv_id, ← S.map_comp, ← Category.assoc g.hom.left,
      ← Arrow.comp_left, g.hom_inv_id]
    simp

/-- Linking passes to isomorphic ends. -/
theorem LinksEnds.of_ends (h : LinksEnds S f A B) (a : A ≅ A') (b : B ≅ B') :
    LinksEnds S f A' B' := by
  obtain ⟨ι, π, δ, e, hT, hi⟩ := h
  refine ⟨a.inv ≫ ι, π ≫ b.hom, b.inv ≫ δ ≫ (shiftFunctor C (1 : ℤ)).map a.hom, e, ?_, ?_⟩
  · exact isomorphic_distinguished _ hT _ (Triangle.isoMk (Triangle.mk _ _ _) _ a.symm
      (Iso.refl _) b.symm
      (show (a.inv ≫ ι) ≫ 𝟙 f.left = a.inv ≫ ι by simp)
      (show (π ≫ b.hom) ≫ b.inv = 𝟙 f.left ≫ π by simp)
      (show (b.inv ≫ δ ≫ (shiftFunctor C (1 : ℤ)).map a.hom) ≫
          (shiftFunctor C (1 : ℤ)).map a.inv = b.inv ≫ δ by
        simp [← Functor.map_comp]))
  · have : IsIso (a.inv ≫ (ι ≫ f.hom ≫ e.hom ≫ S.map π) ≫ S.map b.hom) := inferInstance
    convert this using 1
    simp

/-- A functor that commutes with the endofunctors keeps linking. -/
theorem LinksEnds.map {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (h : LinksEnds S f A B)
    (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] {S' : D ⥤ D} (γ : S ⋙ G ≅ G ⋙ S') :
    LinksEnds S' (G.mapArrow.obj f) (G.obj A) (G.obj B) := by
  obtain ⟨ι, π, δ, e, hT, hi⟩ := h
  refine ⟨G.map ι, G.map π, G.map δ ≫ (G.commShiftIso (1 : ℤ)).hom.app A,
    G.mapIso e ≪≫ γ.app _, G.map_distinguished _ hT, ?_⟩
  have : IsIso (G.map (ι ≫ f.hom ≫ e.hom ≫ S.map π) ≫ γ.hom.app B) := inferInstance
  show IsIso (G.map ι ≫ G.map f.hom ≫ (G.map e.hom ≫ γ.hom.app f.left) ≫ S'.map (G.map π))
  have he : G.map ι ≫ G.map f.hom ≫ (G.map e.hom ≫ γ.hom.app f.left) ≫ S'.map (G.map π) =
      G.map (ι ≫ f.hom ≫ e.hom ≫ S.map π) ≫ γ.hom.app B := by
    simp only [Functor.map_comp, Category.assoc]
    exact congrArg (G.map ι ≫ G.map f.hom ≫ G.map e.hom ≫ ·) (γ.hom.naturality π).symm
  rw [he]
  exact this

/-- **Linking does not depend on the copy** if no maps go from the first end to the second. -/
theorem LinksEnds.exists_isIso [S.Full] [S.Faithful] {Y : C} {D : Y ⟶ S.obj Y}
    (h : LinksEnds S (Arrow.mk D) A B) (h₀ : ∀ u : A ⟶ B, u = 0)
    (h₁ : ∀ u : A⟦(1 : ℤ)⟧ ⟶ B, u = 0) :
    ∃ (ι : A ⟶ Y) (π : Y ⟶ B) (δ : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk ι π δ ∈ distTriang C ∧ IsIso (ι ≫ D ≫ S.map π) := by
  obtain ⟨ι, π, δ, e, hT, hi⟩ : ∃ (ι : A ⟶ Y) (π : Y ⟶ B) (δ : B ⟶ A⟦(1 : ℤ)⟧)
      (e : S.obj Y ≅ S.obj Y), Triangle.mk ι π δ ∈ distTriang C ∧
        IsIso (ι ≫ D ≫ e.hom ≫ S.map π) := h
  refine ⟨ι, π, δ, hT, ?_⟩
  have factor : ∀ φ : Y ⟶ Y, ∃ k : B ⟶ B, φ ≫ π = π ≫ k :=
    fun φ => Triangle.yoneda_exact₂ _ hT _ (h₀ _)
  have cancel : ∀ k : B ⟶ B, π ≫ k = π → k = 𝟙 B := fun k hk => by
    obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ _ hT (k - 𝟙 B)
      (show π ≫ (k - 𝟙 B) = 0 by simp [Preadditive.comp_sub, hk])
    exact sub_eq_zero.1 (hu.trans (by rw [h₁ u]; exact comp_zero))
  let φ : Y ≅ Y := S.preimageIso e
  obtain ⟨k, hk⟩ := factor φ.hom
  obtain ⟨k', hk'⟩ := factor φ.inv
  have : IsIso k := ⟨k', cancel _ (by rw [← reassoc_of% hk, ← hk', φ.hom_inv_id_assoc]),
    cancel _ (by rw [← reassoc_of% hk', ← hk, φ.inv_hom_id_assoc])⟩
  have he : e.hom ≫ S.map π = S.map π ≫ S.map k := by
    rw [← S.map_comp, ← hk, S.map_comp, show S.map φ.hom = e.hom from S.map_preimage _]
  rw [he] at hi
  simp only [← Category.assoc] at hi ⊢
  exact (isIso_comp_right_iff _ (S.map k)).1 hi

/-- **The first end generates.**  A submodule of the value at `Y` that contains the image of `A`
and is closed under the operator of a linking morphism is everything. -/
theorem eq_top_of_range_le {R : Type*} [CommRing R] (H : C ⥤ ModuleCat R) [H.IsHomological]
    (v : S ⋙ H ≅ H) {Y : C} {D : Y ⟶ S.obj Y} {ι : A ⟶ Y} {π : Y ⟶ B} {δ : B ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ι π δ ∈ distTriang C) [IsIso (ι ≫ D ≫ S.map π)]
    (N : Submodule R (H.obj Y)) (hι : LinearMap.range (H.map ι).hom ≤ N)
    (hD : ∀ x ∈ N, (H.map D ≫ v.hom.app Y).hom x ∈ N) : N = ⊤ := by
  have hex := H.map_distinguished_exact _ hT
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have honto : Function.Surjective (H.map (ι ≫ D ≫ S.map π) ≫ v.hom.app B).hom :=
    (asIso (H.map (ι ≫ D ≫ S.map π) ≫ v.hom.app B)).toLinearEquiv.surjective
  have hb : H.map (ι ≫ D ≫ S.map π) ≫ v.hom.app B =
      H.map ι ≫ (H.map D ≫ v.hom.app Y) ≫ H.map π := by
    simp only [H.map_comp, Category.assoc]
    exact congrArg (H.map ι ≫ H.map D ≫ ·) (v.hom.naturality π)
  refine top_unique fun x _ => ?_
  obtain ⟨m, hm⟩ := honto ((H.map π).hom x)
  rw [hb] at hm
  have hy := hD _ (hι ⟨m, rfl⟩)
  obtain ⟨z, hz⟩ := hex (x - (H.map D ≫ v.hom.app Y).hom ((H.map ι).hom m))
    (by
      show (H.map π).hom _ = 0
      rw [map_sub]
      exact sub_eq_zero.2 hm.symm)
  rw [← sub_add_cancel x ((H.map D ≫ v.hom.app Y).hom ((H.map ι).hom m)), ← hz]
  exact N.add_mem (hι ⟨z, rfl⟩) hy

end CategoryTheory.Pretriangulated
