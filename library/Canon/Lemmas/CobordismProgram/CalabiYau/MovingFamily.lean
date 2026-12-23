import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.SphereTarget

/-!
# A fixed point that moves along the round discs

The shape of a 2-morphism with unital sides is mapped onto the triangle, its boundary winding
once around the boundary of the triangle.  Labelled by the simplices of a space `R` this gives a
coherent family over `R` of 2-spheres in `CobordismProgram.sphereGammaTarget R`: over each vertex
a 2-morphism from the identity of the unit to itself, and over each edge a path between two of
them.

## Main definitions and results

* `CobordismProgram.place`: the map of the faces of a square onto the triangle.
* `CobordismProgram.movingSpheres R`: the family.
* `CobordismProgram.movingSpheres_boundary`: it is zero over the top and bottom of the square.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord

noncomputable section

namespace CobordismProgram

/-- The faces of a square over the vertices of a triangle: the square itself over the first, and
the boundary going once around. -/
def place : Ends → Ends → Fin 3
  | none, some 1 => 1
  | some 0, some 1 => 1
  | some 1, some 1 => 2
  | _, _ => 0

/-- Faces of faces go to later vertices. -/
theorem place_le {b b' a a' : Ends} (f : b ⟶ b') (g : a ⟶ a') : place b a ≤ place b' a' := by
  cases f with
  | id => cases g with
    | id => exact le_rfl
    | init v =>
      rcases b with _ | j
      · revert v; decide
      · revert j v; decide
  | init j => cases g with
    | id =>
      rcases a with _ | v
      · revert j; decide
      · revert j v; decide
    | init v => revert j v; decide

/-- The vertices of the triangle under a chain of faces. -/
def chainPlace {n : ℕ} (σ : ComposableArrows (Ends × UnitalArrowShape) n) : ⦋n⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => place (σ.obj i).1 (σ.obj i).2.obj.2, fun _ _ h =>
      place_le (σ.map (homOfLE h)).1 (σ.map (homOfLE h)).2.hom.2⟩

variable (R : SSet.{0})

open scoped Classical in
/-- A simplex of `R` over a simplex of the triangle, as a chain of the sphere. -/
def sphereCell {L : SimplexCategoryᵒᵖ} (r : R.obj L) (θ : L.unop ⟶ ⦋2⦌) :
    (R.obj L × SphereSimplex L) →₀ ℤ :=
  if h : Function.Surjective θ.toOrderHom then Finsupp.single (r, ⟨θ, h⟩) 1 else 0

/-- An operator takes the chain of a simplex to that of its image. -/
theorem sphereChains_map_sphereCell {L L' : SimplexCategoryᵒᵖ} (g : L ⟶ L') (r : R.obj L)
    (θ : L.unop ⟶ ⦋2⦌) :
    ((sphereChains R).map g).hom (sphereCell R r θ) = sphereCell R (R.map g r) (g.unop ≫ θ) := by
  by_cases h : Function.Surjective θ.toOrderHom
  · rw [sphereCell, dif_pos h]
    show Finsupp.linearCombination ℤ (sphereGenerator R g) (Finsupp.single (r, ⟨θ, h⟩) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  · have h' : ¬ Function.Surjective (g.unop ≫ θ).toOrderHom := fun e => h fun i =>
      let ⟨j, hj⟩ := e i
      ⟨g.unop.toOrderHom j, hj⟩
    rw [sphereCell, dif_neg h, sphereCell, dif_neg h']
    exact map_zero ((sphereChains R).map g).hom

/-- The value of the family on a chain: over a simplex of `R` and one of the chain, the first
over the image of the second in the triangle. -/
def movingSphere (n : ℕ) (σ : ComposableArrows (Ends × UnitalArrowShape) n) :
    R ⊗ Δ[n] ⊗ Δ[0] ⟶
      (unitalCellIndex ⋙ Functor.uncurry.obj (sphereGammaTarget R)).obj σ.right where
  app L := ↾fun a => fun _ =>
    sphereCell R a.1 (SSet.stdSimplex.objEquiv a.2.1 ≫ chainPlace σ)
  naturality L L' g := ConcreteCategory.hom_ext _ _ fun a => by
    funext i
    exact (sphereChains_map_sphereCell R g a.1
      (SSet.stdSimplex.objEquiv a.2.1 ≫ chainPlace σ)).symm

/-- A map of sphere targets between the two ends of a chain takes the value to zero or to
itself, and it is zero only where the chain misses a vertex of the triangle. -/
theorem movingSphere_map {L : SimplexCategoryᵒᵖ} (w w' : Ends × UnitalArrowShape) (f : w ⟶ w')
    (r : R.obj L) (θ : L.unop ⟶ ⦋2⦌)
    (h : w.2.obj.1 = 0 → w'.2.obj.1 = 1 → ¬ Function.Surjective θ.toOrderHom) :
    ((unitalCellIndex ⋙ Functor.uncurry.obj (sphereGammaTarget R)).map f).app L
        (fun _ => sphereCell R r θ) = fun _ => sphereCell R r θ := by
  funext j
  obtain ⟨b, ⟨g, a⟩, hw⟩ := w
  obtain ⟨b', ⟨g', a'⟩, hw'⟩ := w'
  have hle : g ≤ g' := leOfHom f.2.hom.1
  have hf : (unitalCellIndex.map f).1 =
      (ComposableArrows.mk₁ (SegalGamma.unitHom (1 : ℕ))).map (homOfLE hle) := rfl
  show gammaPush (unitalCellIndex.map f).1.hom.toFun (fun _ => sphereCell R r θ) j = _
  fin_cases g <;> fin_cases g'
  · exact (j : Fin 0).elim0
  · rw [sphereCell, dif_neg (h rfl rfl)]
    exact Finset.sum_eq_zero fun (i : Fin 0) _ => i.elim0
  · exact absurd hle (by decide)
  · rw [hf]
    erw [CategoryTheory.Functor.map_id]
    exact congrFun (gammaPush_id _) j

/-- The places that map to one at `⟨0⟩` lie on one side of the square. -/
theorem side_of_hom {w w' : Ends × UnitalArrowShape} (f : w ⟶ w') (h : w'.2.obj.1 = 0) :
    w.2.obj.2 = w'.2.obj.2 := by
  obtain ⟨b, ⟨g, a⟩, hw⟩ := w
  obtain ⟨b', ⟨g', a'⟩, hw'⟩ := w'
  obtain rfl : g' = 0 := h
  obtain rfl : g = 0 := le_antisymm (leOfHom f.2.hom.1) (Fin.zero_le g)
  rcases a with _ | v
  · simp at hw
  · cases f.2.hom.2
    rfl

/-- A side of the square misses a vertex of the triangle. -/
theorem exists_place_side_ne (a : Ends) (h : a ≠ none) : ∃ i, ∀ b, place b a ≠ i := by
  rcases a with _ | v
  · exact absurd rfl h
  · fin_cases v
    · exact ⟨1, fun b => by rcases b with _ | j; decide; revert j; decide⟩
    · exact ⟨0, fun b => by rcases b with _ | j; decide; revert j; decide⟩

/-- The top and the bottom of the square miss a vertex of the triangle. -/
theorem exists_place_height_ne (j : Fin 2) : ∃ i, ∀ a, place (some j) a ≠ i := by
  fin_cases j
  · exact ⟨2, fun a => by rcases a with _ | v; decide; revert v; decide⟩
  · exact ⟨1, fun a => by rcases a with _ | v; decide; revert v; decide⟩

/-- The family of spheres moving along `R`. -/
def movingSpheres : (coherentNat ((Functor.const (Ends × UnitalArrowShape)).obj R)
    (unitalCellIndex ⋙ Functor.uncurry.obj (sphereGammaTarget R))) _⦋0⦌ :=
  ⟨movingSphere R, fun k n θ σ => by
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun ⟨r, t, u⟩ => ?_)
    show ((unitalCellIndex ⋙ Functor.uncurry.obj (sphereGammaTarget R)).map _).app L
      (fun _ => sphereCell R r (SSet.stdSimplex.objEquiv t ≫ chainPlace ((nerve _).map θ.op σ))) =
        fun _ => sphereCell R r
          (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map θ).app L t) ≫ chainPlace σ)
    refine (movingSphere_map R _ _ _ r _ fun h₀ h₁ hs => ?_).trans ?_
    · obtain ⟨i, hi⟩ := exists_place_side_ne _
        ((((nerve _).map θ.op σ).obj (Fin.last k)).2.property.resolve_left (by
          intro e; exact absurd (h₀.symm.trans e) (by decide)))
      obtain ⟨j, hj⟩ := hs i
      let l : Fin (k + 1) := (SSet.stdSimplex.objEquiv t).toOrderHom j
      refine hi ((((nerve _).map θ.op σ).obj l).1) (Eq.trans ?_ hj)
      exact congrArg (place _) (side_of_hom
        (((nerve _).map θ.op σ).map (homOfLE (Fin.le_last l))) h₀).symm
    · exact congrArg (fun t => fun _ => sphereCell R r t) (SimplexCategory.Hom.ext _ _ rfl)⟩

/-- Over the top and over the bottom of the square the family is zero. -/
theorem movingSpheres_boundary (j : Fin 2) {n : ℕ} (τ : ComposableArrows UnitalArrowShape n)
    {L : SimplexCategoryᵒᵖ} (a : (R ⊗ Δ[n] ⊗ Δ[0] : SSet.{0}).obj L) :
    ((movingSpheres R).1 n (τ ⋙ Prod.sectR (C := Ends) (some j) UnitalArrowShape)).app L a =
      fun _ => 0 := by
  obtain ⟨r, t, u⟩ := a
  funext i
  refine dif_neg fun hs => ?_
  obtain ⟨v, hv⟩ := exists_place_height_ne j
  obtain ⟨l, hl⟩ := hs v
  exact hv _ hl

end CobordismProgram
