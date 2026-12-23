import Canon.HigherCat.ModelObject
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.InftyNCatPointHom
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Transformations of diagrams in a model and picked objects

An edge of a simplicial set of diagrams is a transformation, whose component at a vertex is the
value of the edge there. A map of complete `n`-fold Segal spaces sends the arrow that picks an
object to the arrow that picks its image, and a natural transformation keeps full dualizability.

## Main results

* `CobordismGeneral.Models.exists_edge_of_transformation`
* `CobordismGeneral.Models.exists_transformation_of_edge`
* `CobordismGeneral.Models.pick_comp_eq`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherCat HigherCat.InftyNCat

namespace CobordismGeneral.Models

variable {K X : SSet.{v}} {p q : K ⟶ X}

/-- The value of an edge of diagrams at a vertex is the component of its transformation. -/
theorem evalAt_yonedaEquiv_curry (H : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) :
    (SSet.evalAt X k).app _ (SSet.yonedaEquiv (curry H)) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [SSet.evalAt, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
    show lift (SSet.const k) (curry H) = lift (SSet.const k) (𝟙 _) ≫ (K ◁ curry H) by
      rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, whiskerLeft_curry_ihom_ev_app]

/-- The section at a vertex of a standard simplex of dimension `0`. -/
theorem lift_id_from_comp_whiskerLeft_δ (i : Fin 2) :
    lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ SSet.stdSimplex.δ i) =
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev)) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, whiskerLeft_snd, lift_snd, SSet.stdSimplex.δ_zero_eq_const, lift_snd_assoc,
      SSet.comp_const]
    rfl
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, whiskerLeft_snd, lift_snd, SSet.stdSimplex.δ_one_eq_const, lift_snd_assoc,
      SSet.comp_const]
    rfl

/-- An edge of diagrams is a transformation between the diagrams that it joins. -/
theorem exists_transformation_of_edge
    (e : SSet.Edge (X := (ihom K).obj X) (SSet.diagramVertex p) (SSet.diagramVertex q)) :
    ∃ H : K ⊗ Δ[1] ⟶ X, SSet.ι₀ ≫ H = p ∧ SSet.ι₁ ≫ H = q ∧
      ∀ k : K _⦋0⦌, (SSet.evalAt X k).app _ e.edge =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) := by
  obtain ⟨H, hH⟩ : ∃ H : K ⊗ Δ[1] ⟶ X, SSet.yonedaEquiv (curry H) = e.edge :=
    ⟨uncurry (SSet.yonedaEquiv.symm e.edge), by rw [curry_uncurry, Equiv.apply_symm_apply]⟩
  have hδ : ∀ (i : Fin 2) (r : K ⟶ X),
      ((ihom K).obj X).δ i e.edge = SSet.diagramVertex r →
        lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev)) ≫ H = r := fun i r hr => by
    have h : (K ◁ SSet.stdSimplex.δ i) ≫ H = fst K Δ[0] ≫ r :=
      curry_injective (SSet.yonedaEquiv.injective
        ((congrArg SSet.yonedaEquiv (curry_natural_left _ H)).trans
          ((SSet.stdSimplex.yonedaEquiv_δ_comp _ i).trans ((congrArg _ hH).trans hr))))
    rw [← lift_id_from_comp_whiskerLeft_δ, Category.assoc, h, lift_fst_assoc, Category.id_comp]
  exact ⟨H, hδ 1 p e.src_eq, hδ 0 q e.tgt_eq, fun k => hH ▸ evalAt_yonedaEquiv_curry H k⟩

/-- A transformation is an edge between the diagrams that it joins. -/
theorem exists_edge_of_transformation (H : K ⊗ Δ[1] ⟶ X) (h₀ : SSet.ι₀ ≫ H = p)
    (h₁ : SSet.ι₁ ≫ H = q) :
    ∃ e : SSet.Edge (X := (ihom K).obj X) (SSet.diagramVertex p) (SSet.diagramVertex q),
      ∀ k : K _⦋0⦌, (SSet.evalAt X k).app _ e.edge =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) := by
  have hδ : ∀ (i : Fin 2) (r : K ⟶ X),
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev)) ≫ H = r →
        ((ihom K).obj X).δ i (SSet.yonedaEquiv (curry H)) = SSet.diagramVertex r := fun i r hr => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, SSet.diagramVertex, ← hr,
      ← lift_id_from_comp_whiskerLeft_δ]
    refine congrArg (fun f => SSet.yonedaEquiv (curry f)) ?_
    rw [Category.assoc, ← Category.assoc (fst K Δ[0]),
      show fst K Δ[0] ≫ lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), Category.id_comp]
  exact ⟨SSet.Edge.mk (SSet.yonedaEquiv (curry H)) (hδ 1 p h₀) (hδ 0 q h₁),
    evalAt_yonedaEquiv_curry H⟩

variable {n : ℕ}

/-- A map of complete `n`-fold Segal spaces sends the arrow that picks an object to the one that
picks its image. -/
theorem pick_comp_eq {A B : InftyNCat.{u} n} (x : A.obj.Obj) (g : A ⟶ B) :
    pick x ≫ g = pick ((g.hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun k => SSet.yonedaEquiv.injective ?_))
  refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans (congrArg
    (fun f : A.obj.obj (op (zeroIndex n)) ⟶ B.obj.obj k => f.app (op ⦋0⦌) x)
    (g.hom.naturality (toZero k.unop).op))

/-- The object of the arrow that picks `x` is `x`. -/
theorem pointValue_pick_eq {A : InftyNCat.{u} n} (x : A.obj.Obj) : pointValue (pick x) = x := by
  have h₀ : toZero (zeroIndex n) = 𝟙 (zeroIndex n) := funext fun i => Subsingleton.elim _ _
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm _) = x
  erw [Equiv.apply_symm_apply, h₀, op_id, A.obj.map_id]
  rfl

/-- A natural transformation sends fully dualizable objects to fully dualizable objects. -/
theorem isFullyDualizable_app {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (θ : A ⟶ A')
    {x : (A.obj (1 : ℕ)).Obj} (h : IsFullyDualizable A x) :
    IsFullyDualizable A' (((θ.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x) := by
  obtain ⟨E, F, d, hE, hd, he⟩ := h
  exact ⟨E, F ≫ θ, d, hE, hd, isEquivalentObj_objMap (θ.app (1 : ℕ)) he⟩

end CobordismGeneral.Models
