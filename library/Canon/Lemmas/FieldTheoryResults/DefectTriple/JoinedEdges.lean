/-
Morphisms of families joined to a disjoint union.
-/
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.OperadicNerveUnion

/-!
# Edges joined to disjoint unions

A morphism of families that a path joins to a morphism exhibiting disjoint unions is that
morphism followed by a homotopy equivalence, so its edge of the operadic nerve is coCartesian.

## Main results

* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_edge_of_joined`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory SSet Opposite InfinityCat InfinityCat.OperadicNerve
open CoherentNerve FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- **A morphism joined to one that exhibits disjoint unions gives a coCartesian edge.** -/
theorem isCoCartesianEdge_edge_of_joined {X Y : Fam U hC} {F₀ F : X ⟶ Y}
    (h : ∀ (j : Fin Y.1)
      (inc : ∀ i : {i : Fin X.1 // Fam.Hom.index F₀ i = some j}, X.2 i ⟶ Y.2 j),
      (∀ i : {i : Fin X.1 // Fam.Hom.index F₀ i = some j}, F₀.1 i = Sum.inr ⟨j, inc i⟩) →
        IsDisjointUnion U (fun i : {i : Fin X.1 // Fam.Hom.index F₀ i = some j} => X.2 i)
          (Y.2 j) inc)
    (hj : Joined F₀ F) : IsCoCartesianEdge (proj U hC) (edge F) := by
  have : ∀ A B : Fam U hC, KanComplex (sHom A B) := fun A B =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (A ⟶ B))))
  choose inc hinc using fun (j : Fin Y.1) (i : {i : Fin X.1 // Fam.Hom.index F₀ i = some j}) =>
    Fam.Hom.exists_of_index_eq_some F₀ i.2
  let G := Fam.indexFunctor U hC
  have hG : IsConstantOnEdges G := Fam.isConstantOnEdges_indexFunctor U hC
  have he : IsStrictlyCoCartesian G F₀ := by
    have hF₀ : F₀ = Fam.pushHom X (Fam.Hom.index F₀) Y.2 inc fun j => h j (inc j) (hinc j) := by
      refine Subtype.ext (funext fun i => ?_)
      rcases hi : Fam.Hom.index F₀ i with _ | j
      · rw [Fam.pushHom_apply_of_eq_none X _ Y.2 inc _ hi]
        exact Fam.Hom.eq_inl_of_index_eq_none F₀ hi
      · rw [Fam.pushHom_apply_of_eq_some X _ Y.2 inc _ hi]
        exact hinc j ⟨i, hi⟩
    have := Fam.isStrictlyCoCartesian_pushHom X (Fam.Hom.index F₀) Y.2 inc
      fun j => h j (inc j) (hinc j)
    rwa [← hF₀] at this
  obtain ⟨ε, hε₁, hε₀⟩ : ∃ ε : (sHom X Y) _⦋1⦌,
      (sHom X Y).δ 1 ε = homEquiv' X Y F₀ ∧ (sHom X Y).δ 0 ε = homEquiv' X Y F := by
    rw [Fam.homEquiv'_eq, Fam.homEquiv'_eq]
    exact (exists_edge_toSSet_iff_joined (TopCat.of (X ⟶ Y)) F₀ F).2 hj
  obtain ⟨γ, ⟨hγ, hFγ⟩, -⟩ := he Y (𝟙 _) (op ⦋1⦌) ε
    (over_of_δ_one hG _ ε (by rw [hε₁, Equiv.symm_apply_apply, Category.comp_id]))
  have hface : ∀ k : Fin 2, sComp (constSimplex F₀ (op ⦋0⦌)) ((sHom Y Y).δ k γ) =
      (sHom X Y).δ k ε := fun k => by
    rw [← hFγ]
    refine ((sComp_map (SimplexCategory.δ k).op _ _).trans ?_).symm
    rw [map_constSimplex]
    rfl
  have hγ₁ : (sHom Y Y).δ 1 γ = homEquiv' Y Y (𝟙 Y) :=
    he.eq_of_sComp_eq (hγ.map _)
      ((over_zero_iff G _ _).2 (by rw [Equiv.symm_apply_apply, G.map_id]))
      ((hface 1).trans (hε₁.trans
        ((congrArg (homEquiv' X Y) (Category.comp_id F₀).symm).trans
          (sComp_constSimplex_homEquiv' F₀ (𝟙 Y)).symm)))
  obtain ⟨g, hg⟩ : ∃ g : Y ⟶ Y, homEquiv' Y Y g = (sHom Y Y).δ 0 γ :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  have hF : F₀ ≫ g = F := by
    apply (homEquiv' X Y).injective
    rw [← sComp_constSimplex_homEquiv', hg, hface, hε₀]
  rw [← hF]
  exact isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian G hG (proj U hC)
    (fun _ _ => rfl) _ (he.isHomotopyCoCartesian_comp G hG g (𝟙 Y) γ hγ₁
      (by rw [Category.comp_id, hg]) γ hγ₁ (by rw [Category.id_comp, hg]))

end FieldTheoryResults.DefectTriple

end
