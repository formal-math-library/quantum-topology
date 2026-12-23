/-
The corolla is initial among the active morphisms of the n-fold simplex category.
-/
import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.TruthValues
import Canon.Lemmas.Quasicategory.NerveArrows
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Active cones over the corolla

There is one active morphism from the corolla to every object of `Δⁿ`.  So every map `f` to
`N((Δⁿ)ᵒᵖ)` all of whose edges are active has a natural transformation to the constant map at the
corolla with active components.

## Main results

* `ComparisonTheorems.CompositeAlgebra.activeHom`: the active morphism from the corolla.
* `ComparisonTheorems.CompositeAlgebra.exists_activeHomotopy`: the natural transformation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ}

/-- The active morphism from the corolla to an object of `Δⁿ`: in each coordinate it sends `0` to
the least and `1` to the greatest element. -/
def activeHom (X : DeltaN.{u} n) : DeltaN.corolla.{u} n ⟶ X :=
  fun k => SimplexCategory.mkOfLe 0 (Fin.last (X.shape k).len) (Fin.zero_le _)

/-- The active morphism from the corolla is active. -/
theorem isActive_activeHom (X : DeltaN.{u} n) : DeltaN.IsActive (activeHom X) :=
  fun _ => ⟨rfl, rfl⟩

/-- Two active morphisms from the corolla to the same object are equal. -/
theorem eq_of_isActive {X : DeltaN.{u} n} {f g : DeltaN.corolla.{u} n ⟶ X}
    (hf : DeltaN.IsActive f) (hg : DeltaN.IsActive g) : f = g := by
  funext k
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  have key : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases key i with rfl | rfl
  · exact (hf k).1.trans (hg k).1.symm
  · exact (hf k).2.trans (hg k).2.symm

/-- Active morphisms compose. -/
theorem isActive_comp {X Y Z : DeltaN.{u} n} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : DeltaN.IsActive f)
    (hg : DeltaN.IsActive g) : DeltaN.IsActive (f ≫ g) := fun k =>
  ⟨(congrArg (g k).toOrderHom (hf k).1).trans (hg k).1,
    (congrArg (g k).toOrderHom (hf k).2).trans (hg k).2⟩

variable (n) in
/-- The active morphisms, in the opposite of `Δⁿ`. -/
def active : MorphismProperty (DeltaN.{u} n)ᵒᵖ := fun _ _ f => DeltaN.IsActive f.unop

instance : (active.{u} n).IsMultiplicative where
  id_mem _ _ := ⟨rfl, rfl⟩
  comp_mem _ _ hf hg := isActive_comp hg hf

/-- The active morphisms to the corolla, in the opposite of `Δⁿ`, are natural for active
morphisms. -/
def activeTransformation : wideSubcategoryInclusion (active.{u} n) ⟶
    (Functor.const _).obj (op (DeltaN.corolla.{u} n)) where
  app X := (activeHom X.obj.unop).op
  naturality _ _ f := Quiver.Hom.unop_inj
    (eq_of_isActive (isActive_comp (isActive_activeHom _) f.property) (isActive_activeHom _))

variable {Y : SSet.{u}}

/-- A map to `N((Δⁿ)ᵒᵖ)` with active edges sends the vertices `i ≤ j` of a simplex to objects
joined by an active morphism. -/
theorem active_map {f : Y ⟶ NDelta.{u} n} (hf : ∀ e, NDelta.IsActiveEdge (f.app _ e))
    {m : SimplexCategoryᵒᵖ} (y : Y.obj m) {i j : Fin (m.unop.len + 1)} (h : i ⟶ j) :
    active n ((f.app m y).map h) := by
  have := hf (Y.map (SimplexCategory.mkOfLe i j (leOfHom h)).op y)
  rw [NatTrans.naturality_apply] at this
  exact this

/-- Two functors to the active morphisms are equal if they agree as functors to the opposite of
`Δⁿ`. -/
theorem active_functor_ext {J : Type*} [Category* J] {F G : J ⥤ WideSubcategory (active.{u} n)}
    (h : F ⋙ wideSubcategoryInclusion _ = G ⋙ wideSubcategoryInclusion _) : F = G := by
  have hobj : ∀ j, F.obj j = G.obj j := fun j =>
    WideSubcategory.ext (congrArg (fun H : J ⥤ (DeltaN.{u} n)ᵒᵖ => H.obj j) h)
  refine CategoryTheory.Functor.ext hobj fun j j' f => ?_
  refine (wideSubcategoryInclusion (active.{u} n)).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- A map to `N((Δⁿ)ᵒᵖ)` with active edges as a map to the nerve of the active morphisms. -/
def toActive (f : Y ⟶ NDelta.{u} n) (hf : ∀ e, NDelta.IsActiveEdge (f.app _ e)) :
    Y ⟶ nerve (WideSubcategory (active.{u} n)) where
  app m := ↾fun y =>
    { obj := fun i => ⟨(f.app m y).obj i⟩
      map := fun h => ⟨(f.app m y).map h, active_map hf y h⟩
      map_id := fun i => by ext; exact (f.app m y).map_id i
      map_comp := fun g h => by ext; exact (f.app m y).map_comp g h }
  naturality m m' θ := by
    ext y
    refine active_functor_ext ?_
    exact NatTrans.naturality_apply f θ y

/-- The functor of the natural transformation to the corolla takes active morphisms as values. -/
theorem active_transformationFunctor {x y : Fin 2 × WideSubcategory (active.{u} n)} (g : x ⟶ y) :
    active n ((transformationFunctor activeTransformation.{u}).map g) := by
  obtain ⟨i, X⟩ := x
  obtain ⟨j, X'⟩ := y
  obtain ⟨h, f⟩ := g
  refine (active.{u} n).comp_mem _ _ ?_ ?_
  · fin_cases i <;> fin_cases j
    · exact (active.{u} n).id_mem _
    · exact isActive_activeHom _
    · exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    · exact (active.{u} n).id_mem _
  · fin_cases j
    · exact f.property
    · exact (active.{u} n).id_mem _

/-- **Active cones over the corolla exist.** Every map `f` to `N((Δⁿ)ᵒᵖ)` with active edges has a
natural transformation to the constant map at the corolla, all of whose edges are active. -/
theorem exists_activeHomotopy (f : Y ⟶ NDelta.{u} n) (hf : ∀ e, NDelta.IsActiveEdge (f.app _ e)) :
    ∃ H : Y ⊗ Δ[1] ⟶ NDelta.{u} n, ι₀ ≫ H = f ∧ ι₁ ≫ H = const (NDelta.corolla n) ∧
      ∀ e, NDelta.IsActiveEdge (H.app _ e) := by
  have h₀ : ι₀ ≫ toActive f hf ▷ Δ[1] ≫ nerveHomotopy activeTransformation.{u} =
      toActive f hf ≫ nerveMap (wideSubcategoryInclusion _) := by
    rw [ι₀_comp_assoc, ι₀_nerveHomotopy]
  have h₁ : ι₁ ≫ toActive f hf ▷ Δ[1] ≫ nerveHomotopy activeTransformation.{u} =
      const (nerveEquiv.symm (op (DeltaN.corolla n))) := by
    rw [ι₁_comp_assoc, ι₁_nerveHomotopy, nerveMap_const]
    exact comp_const _ _
  exact ⟨_, h₀, h₁, fun e => active_transformationFunctor _⟩

/-- An edge of a cylinder that ends over the vertex `0` lies over it. -/
theorem cylinder_edge_eq {e : (Y ⊗ Δ[1] : SSet.{u}) _⦋1⦌}
    (he : (Y ⊗ Δ[1] : SSet.{u}).δ 0 e = ι₀.app _ ((Y ⊗ Δ[1] : SSet.{u}).δ 0 e).1) :
    e = ι₀.app _ e.1 := by
  refine Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_)
  have h1 : e.2 1 = 0 := congrArg (fun w : (Y ⊗ Δ[1] : SSet.{u}) _⦋0⦌ => w.2 0) he
  exact le_antisymm ((stdSimplex.monotone_apply e.2 (Fin.le_last i)).trans h1.le) (Fin.zero_le _)

end ComparisonTheorems.CompositeAlgebra
