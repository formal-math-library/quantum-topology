/-
Universal arrows to pseudofunctors, in the Duskin nerve.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.UniversalArrow
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.RelativeProduct
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Universal arrows to pseudofunctors

An arrow from an object to a pseudofunctor is universal if composition with it is an equivalence of
groupoids of 1-cells.  Then it is a universal arrow to every map of Duskin nerves that acts on cells
as the pseudofunctor does.

* `ComparisonTheorems.TCPresentation.IsUniversalFor F a`: universal arrows to a pseudofunctor.
* `ComparisonTheorems.TCPresentation.IsOnCells F φ`: maps of Duskin nerves that act as `F`.
* `ComparisonTheorems.TCPresentation.IsUniversalFor.isUniversalOnSimplices`: the theorem.
* `ComparisonTheorems.TCPresentation.fillsBoundaries_duskinNerve`: the other condition of the criterion.
-/

universe u v w w' v₂ w₂ w₂'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B] {C : Type v₂} [Bicategory.{w₂, w₂'} C]

/-- A 1-cell from `c` to the value of the pseudofunctor `F` at `x` is *universal* if composition
with it is an equivalence from the groupoid of 1-cells out of `x` to the groupoid of 1-cells from
`c` to the values of `F`. -/
structure IsUniversalFor (F : Pseudofunctor B C) {c : C} {x : B} (a : c ⟶ F.obj x) : Prop where
  exists_iso {y : B} (b : c ⟶ F.obj y) : ∃ g : x ⟶ y, Nonempty (a ≫ F.map g ≅ b)
  bijective {y : B} (g g' : x ⟶ y) :
    Function.Bijective fun θ : g ≅ g' => whiskerLeftIso a (F.map₂Iso θ)

/-- A family of functions on the simplices of Duskin nerves *acts on cells* as the pseudofunctor
`F`. -/
structure IsOnCells (F : Pseudofunctor B C)
    (φ : ∀ n : ℕ, (duskinNerve B) _⦋n⦌ → (duskinNerve C) _⦋n⦌) : Prop where
  vertex (x : B) : φ 0 (cellVertex x) = cellVertex (F.obj x)
  edge {x y : B} (f : x ⟶ y) : φ 1 (cellEdge f) = cellEdge (F.map f)
  triangle {x y z : B} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (θ : f ≫ g ≅ h) :
    φ 2 (cellTriangle θ) = cellTriangle ((F.mapComp f g).symm ≪≫ F.map₂Iso θ)

variable {F : Pseudofunctor B C} {c : C} {x : B} {a : c ⟶ F.obj x}

/-- The 2-cell on a triangle is determined by a universal arrow. -/
theorem IsUniversalFor.existsUnique_isTetrahedron (ha : IsUniversalFor F a) {y z : B} {g : x ⟶ y}
    {g' : y ⟶ z} {g'' : x ⟶ z} {b : c ⟶ F.obj y} {b' : c ⟶ F.obj z} (θ₃ : a ≫ F.map g ≅ b)
    (θ₁ : b ≫ F.map g' ≅ b') (θ₂ : a ≫ F.map g'' ≅ b') :
    ∃! θ : g ≫ g' ≅ g'', IsTetrahedron θ₃ θ₁ ((F.mapComp g g').symm ≪≫ F.map₂Iso θ) θ₂ := by
  have key : ∀ θ : g ≫ g' ≅ g'',
      IsTetrahedron θ₃ θ₁ ((F.mapComp g g').symm ≪≫ F.map₂Iso θ) θ₂ ↔
        whiskerLeftIso a (F.map₂Iso θ) = whiskerLeftIso a (F.mapComp g g') ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso θ₃ (F.map g') ≪≫ θ₁ ≪≫ θ₂.symm := fun θ => by
    rw [IsTetrahedron, Iso.ext_iff, Iso.trans_hom, whiskerLeft_comp]
    simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    constructor
    · intro h
      rw [reassoc_of% h]
      simp
    · intro h
      rw [h]
      simp
  obtain ⟨θ, hθ⟩ := (ha.bijective (g ≫ g') g'').2 (whiskerLeftIso a (F.mapComp g g') ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso θ₃ (F.map g') ≪≫ θ₁ ≪≫ θ₂.symm)
  exact ⟨θ, (key θ).2 hθ, fun θ' h => (ha.bijective _ _).1 (((key θ').1 h).trans hθ.symm)⟩

/-- **Universal arrows to pseudofunctors are universal in the Duskin nerve.** -/
theorem IsUniversalFor.isUniversalOnSimplices (ha : IsUniversalFor F a)
    {φ : ∀ n : ℕ, (duskinNerve B) _⦋n⦌ → (duskinNerve C) _⦋n⦌} (hφ : IsOnCells F φ) :
    IsUniversalOnSimplices φ (cellVertex x) (cellEdge a) where
  exists_triangle {y f} h₀ h₁ := by
    obtain ⟨y, rfl⟩ := exists_cellVertex_eq y
    obtain ⟨b, rfl⟩ := exists_cellEdge_eq (h₁.trans (δ_one_cellEdge a)) (h₀.trans (hφ.vertex y))
    obtain ⟨g, ⟨θ⟩⟩ := ha.exists_iso b
    obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle θ
    exact ⟨cellEdge g, cellTriangle θ, δ_zero_cellEdge g, δ_one_cellEdge g,
      k₀.trans (hφ.edge g).symm, k₁, k₂⟩
  exists_tetrahedron {g₀ g₁ g₂ t₁ t₂ t₃} hx₁ hx₂ h₀₀ h₁₀ h₁ h₂ h₃ h₁₂ h₁₃ he₂ he₃ := by
    obtain ⟨y, hy⟩ := exists_cellVertex_eq ((duskinNerve B).δ 0 g₂)
    obtain ⟨z, hz⟩ := exists_cellVertex_eq ((duskinNerve B).δ 0 g₁)
    obtain ⟨g, rfl⟩ := exists_cellEdge_eq hx₂ hy.symm
    obtain ⟨g'', rfl⟩ := exists_cellEdge_eq hx₁ hz.symm
    obtain ⟨g', rfl⟩ := exists_cellEdge_eq (h₁₀.symm.trans hy.symm) (h₀₀.symm.trans hz.symm)
    replace h₁ := h₁.trans (hφ.edge g')
    replace h₂ := h₂.trans (hφ.edge g'')
    replace h₃ := h₃.trans (hφ.edge g)
    obtain ⟨b, hb⟩ := exists_cellEdge_eq_δ_one he₃ h₃
    obtain ⟨b', hb'⟩ := exists_cellEdge_eq_δ_one he₂ h₂
    obtain ⟨θ₃, rfl⟩ := exists_cellTriangle_eq he₃ h₃ hb.symm
    obtain ⟨θ₂, rfl⟩ := exists_cellTriangle_eq he₂ h₂ hb'.symm
    obtain ⟨θ₁, rfl⟩ := exists_cellTriangle_eq (h₁₃.symm.trans hb.symm) h₁
      (h₁₂.symm.trans hb'.symm)
    obtain ⟨θ, hθ, -⟩ := ha.existsUnique_isTetrahedron θ₃ θ₁ θ₂
    obtain ⟨T, k₃, k₁, k₀, k₂⟩ := IsTetrahedron.exists_simplex hθ
    obtain ⟨l₂, l₀, l₁⟩ := δ_cellTriangle θ
    exact ⟨cellTriangle θ, T, l₀, l₁, l₂, k₀.trans (hφ.triangle θ).symm, k₁, k₂, k₃⟩
  ext_triangle {t t' T T'} hx he h h₀ h₀' hT := by
    obtain ⟨x', y, z, g, g', g'', θ, rfl⟩ : ∃ (x' y z : B) (g : x' ⟶ y) (g' : y ⟶ z) (g'' : x' ⟶ z)
      (θ : g ≫ g' ≅ g''), cellTriangle θ = t := ⟨_, _, _, _, _, _, _, cellTriangle_comp t⟩
    obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle θ
    obtain rfl := cellVertex_injective
      ((δ_one_cellEdge g).symm.trans ((congrArg ((duskinNerve B).δ 1) k₂).symm.trans hx))
    obtain ⟨θ', rfl⟩ := exists_cellTriangle_eq ((h 2).symm.trans k₂) ((h 0).symm.trans k₀)
      ((h 1).symm.trans k₁)
    obtain ⟨l₂, l₀, l₁⟩ := δ_cellTriangle ((F.mapComp g g').symm ≪≫ F.map₂Iso θ)
    replace h₀ := h₀.trans (hφ.triangle θ)
    -- the edges of the other faces of `T`
    have e₃₀ := (δ_comp_δ_apply (i := 0) (j := 2) (by decide) T).trans
      ((congrArg ((duskinNerve C).δ 2) h₀).trans l₂)
    have e₂₂ := (δ_comp_δ_apply (i := 2) (j := 2) le_rfl T).symm.trans he
    have e₂₀ := (δ_comp_δ_apply (i := 0) (j := 1) (by decide) T).trans
      ((congrArg ((duskinNerve C).δ 1) h₀).trans l₁)
    have e₁₀ := (δ_comp_δ_apply (i := 0) (j := 0) le_rfl T).trans
      ((congrArg ((duskinNerve C).δ 0) h₀).trans l₀)
    obtain ⟨b, hb⟩ := exists_cellEdge_eq_δ_one he e₃₀
    obtain ⟨b', hb'⟩ := exists_cellEdge_eq_δ_one e₂₂ e₂₀
    obtain ⟨θ₃, hθ₃⟩ := exists_cellTriangle_eq he e₃₀ hb.symm
    obtain ⟨θ₂, hθ₂⟩ := exists_cellTriangle_eq e₂₂ e₂₀ hb'.symm
    obtain ⟨θ₁, hθ₁⟩ := exists_cellTriangle_eq
      ((δ_comp_δ_apply (i := 1) (j := 2) (by decide) T).symm.trans hb.symm) e₁₀
      ((δ_comp_δ_apply (i := 1) (j := 1) le_rfl T).symm.trans hb'.symm)
    exact congrArg cellTriangle ((ha.existsUnique_isTetrahedron θ₃ θ₁ θ₂).unique
      (isTetrahedron_of_faces hθ₃.symm hθ₁.symm h₀ hθ₂.symm) (isTetrahedron_of_faces
        ((hT 2).symm.trans hθ₃.symm) ((hT 0).symm.trans hθ₁.symm) (h₀'.trans (hφ.triangle θ'))
        ((hT 1).symm.trans hθ₂.symm)))

/-- The boundaries of simplices of dimension at least four of a Duskin nerve extend. -/
theorem fillsBoundaries_duskinNerve (B : Type v) [Bicategory.{w, w'} B] :
    FillsBoundaries (duskinNerve B) :=
  fun _ hn σ => exists_boundary_extension hn σ

end ComparisonTheorems.TCPresentation
