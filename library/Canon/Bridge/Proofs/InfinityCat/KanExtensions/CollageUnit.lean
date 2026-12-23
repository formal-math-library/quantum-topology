import Canon.Bridge.Proofs.InfinityCat.KanExtensions.UnitInvertible
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.UnitPrism

/-!
# The unit of a map extended from the source of a collage

Let `K` be a map out of the collage of a fully faithful `f : C ⟶ D` of quasicategories that is
given by colimit cocones at all vertices of `D`.  At the identity of `f c` the prism composing the
unit with the tautological cone has the leg of a colimit cocone, which is invertible, as composite
of the component of the unit at `c` and an identity.  So the unit is invertible.

See more: Lurie, *Higher topos theory*, Propositions 4.3.2.15 and 4.3.3.7.

## Main results

* `InfinityCat.KanExtensions.isInvertibleTransformation_toBase`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open SSet.mapCollage (IsSource inclSource inclBase toBase)

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}} {f : C ⟶ D}

/-- The cone of a slice is degenerate at the identity. -/
theorem commaCone_idVertex (c : C _⦋0⦌) (w : (comma f (f.app _ c)) _⦋0⦌)
    (hw : w.1 = (overVertex.idVertex (f.app _ c), c)) :
    (commaCone f (f.app _ c)).app (op ⦋1⦌) ((comma f (f.app _ c)).σ 0 w, stdSimplex.objMk₁ 1) =
      D.σ 0 (f.app _ c) := by
  have hv : ((baseChange.complex f (overVertex.forget (f.app _ c))).ι ≫ fst _ _).app (op ⦋0⦌) w =
      overVertex.idVertex (f.app _ c) := congrArg Prod.fst hw
  show D.map _ (((baseChange.complex f (overVertex.forget (f.app _ c))).ι ≫ fst _ _).app (op ⦋1⦌)
    ((comma f (f.app _ c)).σ 0 w)).1 = _
  rw [σ_naturality_apply, hv]
  change D.map _ (D.map _ (D.map _ (f.app _ c))) = D.map _ (f.app _ c)
  simp only [← Functor.map_comp_apply]
  exact congrArg (fun g ↦ D.map g (f.app _ c))
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

variable [Quasicategory C] [Quasicategory D] [Quasicategory E]

/-- For a fully faithful `f` a map out of the collage extended at every vertex of the base restricts
back along an invertible transformation. -/
theorem isInvertibleTransformation_toBase (hf : IsFullyFaithful f) (K : mapCollage f ⟶ E)
    (hK : ∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) :
    IsInvertibleTransformation (inclSource f ▷ Δ[1] ≫ toBase f ≫ K) := by
  rw [isInvertibleTransformation_iff_edges]
  intro c
  obtain ⟨σ, h₂, h₀, hk⟩ := exists_unit_comp_commaCone f (hK (f.app _ c))
  let P : SSet.{u} := comma f (f.app _ c)
  let w : P _⦋0⦌ := ⟨(overVertex.idVertex (f.app _ c), c), overVertex.forget_idVertex _⟩
  have hleg := (isInvertibleEdge_iff_isEquivalenceEdge _).1
    (isInvertibleEdge_leg hf c (isColimitCocone_iff_isColimitCylinder.2 hk) w rfl)
  let t : E _⦋2⦌ := σ.app (op ⦋2⦌) (P.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op w,
    stdSimplex.objEquiv.symm (𝟙 _))
  have face : ∀ (i : Fin 3) (k : P ⊗ Δ[1] ⟶ E), P ◁ stdSimplex.δ i ≫ σ = k →
      E.δ i t = k.app (op ⦋1⦌) (P.σ 0 w, stdSimplex.objMk₁ 1) := by
    rintro i k rfl
    refine (δ_naturality_apply σ i _).symm.trans (congrArg (σ.app _) (Prod.ext ?_ ?_))
    · show P.map _ (P.map _ w) = P.map _ w
      rw [← Functor.map_comp_apply]
      exact congrArg (fun g ↦ P.map g w)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    · refine stdSimplex.objEquiv.injective ?_
      ext j : 3
      fin_cases j <;> rfl
  have ht₀ : IsEquivalenceEdge_o (Edge.mk' (E.δ 0 t)) := by
    refine isEquivalenceEdge_of_edge_eq
      (e := Edge.mk' (E.σ 0 ((inclBase f ≫ K).app _ (f.app _ c)))) ?_ (isEquivalenceEdge_σ _)
    refine Eq.trans ?_ (face 0 _ h₀).symm
    show E.σ 0 _ = (inclBase f ≫ K).app _
      ((commaCone f (f.app _ c)).app (op ⦋1⦌) (P.σ 0 w, stdSimplex.objMk₁ 1))
    rw [commaCone_idVertex c w rfl, σ_naturality_apply]
  have ht₁ : IsEquivalenceEdge_o (Edge.mk' (E.δ 1 t)) :=
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (face 1 _ rfl).symm hleg
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (E.δ 2 t)) ?_
    ((Canon.isEquivalenceEdge_triangle t ht₀).2 ht₁)
  refine (face 2 _ h₂).trans ?_
  show (inclSource f ▷ Δ[1] ≫ toBase f ≫ K).app _
    ((commaProj f (f.app _ c)).app (op ⦋1⦌) (P.σ 0 w), stdSimplex.objMk₁ 1) = _
  rw [σ_naturality_apply]
  rfl

end InfinityCat.KanExtensions
