import Canon.Lemmas.ComplementaryLemmas.SimplicialHomotopical.Retract
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.IntervalVertices

/-!
# The cobar construction in a simplicial homotopical category

An object of a simplicial homotopical category that represents the cobar constructions of the
mapping spaces into a diagram `F`, at an object `d`, is weakly equivalent to `F(d)`.

## Main results

* `ComplementaryLemmas.weakEquivalences_of_cobarIso`: the canonical map from `F(d)` is a weak equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra Opposite
  Simplicial HigherCat

universe u v w

namespace ComplementaryLemmas

/-- The interval is contractible. -/
theorem isWeakEquivalence_toUnit_cylinder :
    IsWeakEquivalence (toUnit (𝟙_ SSet.{u} ⊗ Δ[1])) := by
  have h : IsWeakEquivalence (𝟙_ SSet.{u} ◁ SSet.stdSimplex.isTerminalObj₀.from Δ[1]) :=
    isWeakEquivalence_stdSimplex_one_from.tensor_left _
  have : IsIso (toUnit (𝟙_ SSet.{u} ⊗ Δ[0])) := by
    rw [toUnit_unique (toUnit (𝟙_ SSet.{u} ⊗ Δ[0])) ((λ_ _).hom ≫
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).hom)]
    infer_instance
  rw [toUnit_unique (toUnit (𝟙_ SSet.{u} ⊗ Δ[1])) (_ ◁ _ ≫ toUnit (𝟙_ SSet.{u} ⊗ Δ[0]))]
  exact h.comp (isWeakEquivalence_of_isIso _)

/-- Evaluation at the identity is natural in the diagram. -/
theorem cobar_map_eval {D : Type} [SmallCategory D] {G G' : D ⥤ SSet.{u}} (β : G ⟶ G') (d : D) :
    (cobar.map β).app d ≫ cobar.eval G' d = cobar.eval G d ≫ β.app d := by
  ext n φ
  exact SSet.yonedaEquiv_comp _ _

/-- The contraction of the value at `d` of the cobar construction onto the value of the diagram. -/
def cobarContraction {D : Type} [SmallCategory D] (G : D ⥤ SSet.{u}) (d : D) :
    (cobar G).obj d ⊗ Δ[1] ⟶ (cobar G).obj d :=
  (corepresented.universalElement.{u} d).coherentNatContraction G

theorem ι₀_cobarContraction {D : Type} [SmallCategory D] (G : D ⥤ SSet.{u}) (d : D) :
    SSet.ι₀ ≫ cobarContraction G d = cobar.eval G d ≫ (cobar.unit G).app d :=
  (corepresented.universalElement.{u} d).ι₀_coherentNatContraction G

theorem ι₁_cobarContraction {D : Type} [SmallCategory D] (G : D ⥤ SSet.{u}) (d : D) :
    SSet.ι₁ ≫ cobarContraction G d = 𝟙 _ :=
  (corepresented.universalElement.{u} d).ι₁_coherentNatContraction G

variable {D : Type} [SmallCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction SSet.{w} M]
  [HomotopicalCategory M] [EnrichedHomotopicalCategory SSet.{w} M]

open EnrichedHomotopicalCategory in
/-- Let `θ` be isomorphisms from the mapping spaces `hom(m, y)` to the values at `d` of the cobar
constructions of the diagrams `hom(m, F)`, natural in `m`. A map `f` from `F(d)` to `y` that
corresponds to the coaugmentations of these constructions is a weak equivalence. -/
theorem weakEquivalences_of_cobarIso {F : D ⥤ M} {d : D} {y : M} (f : F.obj d ⟶ y)
    (θ : ∀ m : M, ((closedModule (V := SSet.{w}) (M := M)).enrichedHom.obj (op m)).obj y ≅
      (cobar (F ⋙ closedModule.enrichedHom.obj (op m))).obj d)
    (natural : ∀ {m m' : M} (g : m ⟶ m'), (closedModule.enrichedHom.map g.op).app y ≫ (θ m).hom =
      (θ m').hom ≫ (cobar.map (Functor.whiskerLeft F (closedModule.enrichedHom.map g.op))).app d)
    (hf : ∀ m : M, (closedModule.enrichedHom.obj (op m)).map f ≫ (θ m).hom =
      (cobar.unit (F ⋙ closedModule.enrichedHom.obj (op m))).app d) :
    weakEquivalences M f := by
  let C := closedModule (V := SSet.{w}) (M := M)
  obtain ⟨r, hr⟩ := (homPoint_bijective C).2
    (homPoint C (𝟙 y) ≫ (θ y).hom ≫ cobar.eval (F ⋙ C.enrichedHom.obj (op y)) d)
  refine weakEquivalences_of_homotopyRetract f r ?_ isWeakEquivalence_toUnit_cylinder
    SSet.ι₀ SSet.ι₁ ((homPoint C (𝟙 y) ≫ (θ y).hom) ▷ Δ[1] ≫
      cobarContraction _ d ≫ (θ y).inv) ?_ ?_
  · apply (homPoint_bijective C).1
    rw [← homPoint_comp_map_op, hr, Category.assoc, Category.assoc]
    have h₁ : cobar.eval (F ⋙ C.enrichedHom.obj (op y)) d ≫
        (C.enrichedHom.map f.op).app (F.obj d) =
      (cobar.map (Functor.whiskerLeft F (C.enrichedHom.map f.op))).app d ≫
        cobar.eval (F ⋙ C.enrichedHom.obj (op (F.obj d))) d :=
      (cobar_map_eval (Functor.whiskerLeft F (C.enrichedHom.map f.op)) d).symm
    rw [h₁, ← reassoc_of% natural f, ← Category.assoc, homPoint_comp_map_op, Category.comp_id,
      ← Category.id_comp f, ← homPoint_comp_map, Category.assoc, reassoc_of% hf (F.obj d),
      cobar.unit_eval]
    exact Category.comp_id _
  · have hu : (C.enrichedHom.obj (op y)).map f =
        (cobar.unit (F ⋙ C.enrichedHom.obj (op y))).app d ≫ (θ y).inv :=
      (Iso.eq_comp_inv _).2 (hf y)
    rw [← homPoint_comp_map, hr, hu, SSet.ι₀_comp_assoc, reassoc_of% ι₀_cobarContraction]
    simp only [Category.assoc]
    rfl
  · rw [SSet.ι₁_comp_assoc, reassoc_of% ι₁_cobarContraction, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

end ComplementaryLemmas
