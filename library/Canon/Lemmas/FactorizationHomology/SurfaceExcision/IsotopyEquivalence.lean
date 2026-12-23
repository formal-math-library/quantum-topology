/-
Morphisms of surfaces with an inverse up to isotopy and the equivalences that they give.
-/
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.FactorizationHomology.SingleHom

/-!
# Isotopy inverses give equivalences

A morphism of families with an inverse up to paths of morphisms gives an invertible edge of an
operadic nerve.  An invertible edge that lies over a degenerate edge of the base is naturally
equivalent over the base to the constant edge at its target.  So a map from surfaces to a
simplicial set over the nerve of pointed finite sets takes an embedding with an inverse up to
isotopy to an equivalence.

* `InfinityCat.OperadicNerve.isInvertibleEdge_of_joined`: the invertible edge.
* `InfinityCat.areNaturallyEquivalentOver_const`: the natural equivalence with the constant edge.
* `FactorizationHomology.Surface.IsIsotopyEquivalence g`: the embedding `g` has an inverse up
  to isotopy.
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_const_of_isInvertibleEdge`: functors
  on surfaces take edges that they invert to equivalences.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- An invertible edge that lies over a degenerate edge of the base is equivalent, over the
base, to the constant edge at its target: the transformation is the supremum on the square
followed by the edge. -/
theorem areNaturallyEquivalentOver_const {D S : SSet.{u}} (q : D ⟶ S) [InnerFibration q]
    {x y : D _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge e)
    (hq : yonedaEquiv.symm e.edge ≫ q = SSet.const y ≫ q) :
    AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge) (SSet.const y) := by
  have hy : (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
    rw [← stdSimplex_δ_zero_id, δ_naturality_apply]
    exact (congrArg (D.δ 0) (yonedaEquiv.apply_symm_apply e.edge)).trans e.tgt_eq
  refine areNaturallyEquivalentOver_of_transformation (supSquare ≫ yonedaEquiv.symm e.edge)
    ?_ ?_ ?_ ?_
  · rw [← Category.assoc, ι₀_supSquare, Category.id_comp]
  · rw [← Category.assoc, ι₁_supSquare, const_comp, hy]
  · rw [Category.assoc, hq, const_comp, comp_const, comp_const]
  · exact isInvertibleTransformation_supSquare_comp _
      (isInvertibleEdge_of_edge_eq (f := e) (yonedaEquiv.apply_symm_apply e.edge).symm he)

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- A path from the identity to the composite of two morphisms of families exhibits the
degenerate edge as a composite of their edges. -/
theorem nonempty_compStruct_id {X Y : Fam U hC} (F : X ⟶ Y) (G : Y ⟶ X)
    (h : Joined (F ≫ G) (𝟙 X)) :
    Nonempty (Edge.CompStruct (Edge.mk (edge F) (δ_one_edge F) (δ_zero_edge F))
      (Edge.mk (edge G) (δ_one_edge G) (δ_zero_edge G)) (Edge.id (vertex X))) :=
  ⟨Edge.CompStruct.mk (triangle F G h.symm.somePath) (δ_two_triangle _ _ _)
    (δ_zero_triangle _ _ _) ((δ_one_triangle _ _ _).trans (σ_zero_vertex X).symm)⟩

/-- A morphism of families with an inverse up to paths of morphisms gives an invertible edge. -/
theorem isInvertibleEdge_of_joined {X Y : Fam U hC} (F : X ⟶ Y) (G : Y ⟶ X)
    (hFG : Joined (F ≫ G) (𝟙 X)) (hGF : Joined (G ≫ F) (𝟙 Y)) :
    IsInvertibleEdge (Edge.mk (edge F) (δ_one_edge F) (δ_zero_edge F)) :=
  ⟨Edge.mk (edge G) (δ_one_edge G) (δ_zero_edge G),
    Edge.mk (edge G) (δ_one_edge G) (δ_zero_edge G),
    nonempty_compStruct_id F G hFG, nonempty_compStruct_id G F hGF⟩

/-- An edge between two one-member families over the identity of `⟨1⟩` is the edge of a
morphism with one component. -/
theorem exists_edge_eq_of_proj {M N : C} (e : Edge (pt U hC M) (pt U hC N))
    (he : (proj U hC).app _ e.edge = (NFin.{u + 1}).σ 0 (NFin.pt 1)) :
    ∃ (F : Fam.singleObj U hC M ⟶ Fam.singleObj U hC N) (g : M ⟶ N),
      e.edge = edge F ∧ F.1 0 = Sum.inr ⟨0, g⟩ := by
  obtain ⟨X, Y, G, hG⟩ := exists_edge_eq e.edge
  have hX : X = Fam.singleObj U hC M := vertex_injective
    ((δ_one_edge G).symm.trans ((congrArg ((OperadicNerve U hC).δ 1) hG).symm.trans e.src_eq))
  have hY : Y = Fam.singleObj U hC N := vertex_injective
    ((δ_zero_edge G).symm.trans ((congrArg ((OperadicNerve U hC).δ 0) hG).symm.trans e.tgt_eq))
  subst hX hY
  have h1 : (NFin.{u + 1}).σ 0 (NFin.pt 1) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)) :=
    nerve.σ_zero_nerveEquiv_symm _
  have hi : Fam.Hom.index G = 𝟙 (FinPtd.of.{u + 1} 1) :=
    mk₁_injective ((proj_app_edge G).symm.trans
      ((congrArg ((proj U hC).app _) hG).symm.trans (he.trans h1)))
  obtain ⟨g, hg⟩ := Fam.Hom.exists_of_index_eq_some G (a := 0) (b := 0) (congrFun hi 0)
  exact ⟨G, g, hG, hg⟩

end OperadicNerve

end InfinityCat

namespace FactorizationHomology

open InfinityCat

variable {s : Bool}

/-- An embedding of surfaces *has an inverse up to isotopy* when there is an embedding back
such that both composites are joined to the identities by paths of embeddings. -/
def Surface.IsIsotopyEquivalence {M N : Surface.{u} s} (g : M ⟶ N) : Prop :=
  ∃ l : N ⟶ M, Joined (g ≫ l) (𝟙 M) ∧ Joined (l ≫ g) (𝟙 N)

namespace Mfld2Op

/-- The morphism of one-member families of a composite is the composite of the morphisms. -/
theorem singleHom_comp {S T W : Surface.{u} s} (j : S ⟶ T) (k : T ⟶ W) :
    singleHom j ≫ singleHom k = singleHom (j ≫ k) :=
  rfl

/-- The morphism of one-member families of an identity is the identity. -/
theorem singleHom_id (S : Surface.{u} s) : singleHom (𝟙 S) = 𝟙 _ :=
  Subtype.ext (funext fun i => congrArg (fun j => (Sum.inr ⟨j, 𝟙 S⟩ :
    OperadicNerve.Fam.Component (OperadicNerve.Fam.singleObj (Surface.forget.{u} s)
      (Surface.continuous_comp.{u} s) S) (OperadicNerve.Fam.singleObj _ _ S) i))
    (Subsingleton.elim 0 i))

/-- A path of embeddings gives a path of morphisms of one-member families. -/
theorem joined_singleHom {S T : Surface.{u} s} {j k : S ⟶ T} (h : Joined j k) :
    Joined (singleHom j) (singleHom k) :=
  h.map (OperadicNerve.Fam.Hom.continuous_ofCopies _ (fun (j : S ⟶ T) _ => j)
    (fun j _ => Surface.Hom.injective j) (fun _ i i' h => absurd (Subsingleton.elim i i') h)
    fun _ => continuous_id)

/-- An embedding with an inverse up to isotopy gives an invertible edge between the surfaces. -/
theorem isInvertibleEdge_edge_singleHom {M N : Surface.{u} s} {g : M ⟶ N}
    (hg : Surface.IsIsotopyEquivalence g) :
    IsInvertibleEdge (Edge.mk (OperadicNerve.edge (singleHom g))
      (OperadicNerve.δ_one_edge _) (OperadicNerve.δ_zero_edge _)) := by
  obtain ⟨l, h1, h2⟩ := hg
  refine OperadicNerve.isInvertibleEdge_of_joined _ (singleHom l) ?_ ?_
  · rw [singleHom_comp, ← singleHom_id]
    exact joined_singleHom h1
  · rw [singleHom_comp, ← singleHom_id]
    exact joined_singleHom h2

/-- An edge between surfaces over the identity of `⟨1⟩` is the edge of an embedding. -/
theorem exists_edge_eq_singleHom {M N : Surface.{u} s} (e : Edge (pt M) (pt N))
    (he : yonedaEquiv.symm e.edge ≫ (Mfld2Op.{u} s).2 = SSet.const (pt N) ≫ (Mfld2Op.{u} s).2) :
    ∃ g : M ⟶ N, e.edge = OperadicNerve.edge (singleHom g) := by
  have h := congrArg SSet.yonedaEquiv he
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, const_comp, proj_pt,
    yonedaEquiv_const_edge] at h
  obtain ⟨F, g, hF, hg⟩ := OperadicNerve.exists_edge_eq_of_proj e h
  refine ⟨g, hF.trans (congrArg OperadicNerve.edge (Subtype.ext (funext fun i => ?_)))⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hg

/-- An embedding of surfaces gives an edge between them over the identity of `⟨1⟩`. -/
theorem exists_edge_over_singleHom {M N : Surface.{u} s} (g : M ⟶ N) :
    ∃ e : Edge (pt M) (pt N), e.edge = OperadicNerve.edge (singleHom g) ∧
      yonedaEquiv.symm e.edge ≫ (Mfld2Op.{u} s).2 =
        SSet.const (pt N) ≫ (Mfld2Op.{u} s).2 := by
  refine ⟨Edge.mk (OperadicNerve.edge (singleHom g)) (OperadicNerve.δ_one_edge _)
    (OperadicNerve.δ_zero_edge _), rfl, SSet.yonedaEquiv.injective ?_⟩
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, const_comp, proj_pt, yonedaEquiv_const_edge]
  refine (OperadicNerve.proj_app_edge (singleHom g)).trans
    (Eq.trans ?_ (nerve.σ_zero_nerveEquiv_symm _).symm)
  exact congrArg _ (funext fun i => congrArg some (Subsingleton.elim 0 i))

/-- An edge between surfaces over the identity of `⟨1⟩` that a map over the nerve of pointed
finite sets takes to an invertible edge is taken to an equivalence: its image is equivalent to
the constant edge at the value on the target. -/
theorem areNaturallyEquivalentOver_const_of_isInvertibleEdge {V : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) [InnerFibration q] (G : (Mfld2Op.{u} s).1 ⟶ V)
    (hG : G ≫ q = (Mfld2Op.{u} s).2) {M N : Surface.{u} s} (e : Edge (pt M) (pt N)) (he : IsInvertibleEdge (e.map G))
    (hq : yonedaEquiv.symm e.edge ≫ (Mfld2Op.{u} s).2 = SSet.const (pt N) ≫ (Mfld2Op.{u} s).2) :
    AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge ≫ G) (SSet.const (pt N) ≫ G) := by
  have hedge : yonedaEquiv.symm (e.map G).edge = yonedaEquiv.symm e.edge ≫ G := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [const_comp, ← hedge]
  refine InfinityCat.areNaturallyEquivalentOver_const q (e.map G) he ?_
  rw [hedge, Category.assoc, hG, hq, ← hG, ← Category.assoc, const_comp]

end Mfld2Op

end FactorizationHomology
