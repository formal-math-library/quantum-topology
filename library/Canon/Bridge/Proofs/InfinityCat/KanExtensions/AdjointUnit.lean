import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Adjunction
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Transport
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The units of two left adjoints of restriction

An edge of a quasicategory of functors is the class of a transformation.  For two left adjoints of
restriction along `f : C ⟶ D` the uniqueness of adjoints in homotopy categories gives an invertible
transformation between their values at a functor that carries the one unit to the other.

## Main results

* `InfinityCat.KanExtensions.exists_invertible_comp_unit`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.TwoCells (funSimplex δ_funSimplex exists_funSimplex_eq funSimplex_injective)
open InfinityCat.MapEdge (cls mapVertex mapEdge mapVertex_injective)

universe u

namespace InfinityCat.KanExtensions

variable {C D E K : SSet.{u}}

/-- The simplex of a map of two variables is its transpose. -/
theorem yonedaEquiv_curry_eq_funSimplex {n : ℕ} (a : K ⊗ Δ[n] ⟶ E) :
    (SSet.yonedaEquiv (MonoidalClosed.curry a) : ((ihom K).obj E) _⦋n⦌) = funSimplex a := by
  have h : MonoidalClosed.curry a =
      (SSet.yonedaEquiv.symm (funSimplex a) : Δ[n] ⟶ (ihom K).obj E) :=
    MonoidalClosed.uncurry_injective ((MonoidalClosed.uncurry_curry a).trans
      (uncurry_yonedaEquiv_symm_funSimplex a).symm)
  exact (congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)

/-- The vertex of a functor in the simplicial set of functors. -/
theorem unitHomEquiv_curry' (F : K ⟶ E) :
    ((ihom K).obj E).unitHomEquiv (MonoidalClosed.curry' F) = mapVertex F := by
  apply Functor.functorHom_ext
  intro m p
  rfl

/-- Restriction takes the simplex of a map of two variables to that of its restriction. -/
theorem pre_app_funSimplex (f : C ⟶ D) {n : ℕ} (a : D ⊗ Δ[n] ⟶ E) :
    ((MonoidalClosed.pre f).app E).app (op ⦋n⦌) (funSimplex a) =
      funSimplex (f ▷ Δ[n] ≫ a) := by
  rw [← yonedaEquiv_curry_eq_funSimplex, ← yonedaEquiv_curry_eq_funSimplex,
    ← MonoidalClosed.curry_pre_app]
  exact (SSet.yonedaEquiv_comp _ _).symm

/-- A transformation with the simplex of an edge between two functors goes from the one to the
other. -/
theorem ends_of_funSimplex_eq {a b : K ⟶ E}
    {v w : ((ihom K).obj E) _⦋0⦌} (ha : mapVertex a = v) (hb : mapVertex b = w)
    (e : Edge v w) {h : K ⊗ Δ[1] ⟶ E} (he : funSimplex h = e.edge) :
    ι₀ ≫ h = a ∧ ι₁ ≫ h = b := by
  refine ⟨mapVertex_injective ?_, mapVertex_injective ?_⟩
  · exact ((mapEdge h rfl rfl).src_eq.symm.trans
      ((congrArg (((ihom K).obj E).δ 1) he).trans e.src_eq)).trans ha.symm
  · exact ((mapEdge h rfl rfl).tgt_eq.symm.trans
      ((congrArg (((ihom K).obj E).δ 0) he).trans e.tgt_eq)).trans hb.symm

variable [Quasicategory E]

/-- An equivalence in the quasicategory of functors has invertible components. -/
theorem isInvertibleTransformation_of_funSimplex_eq {v w : ((ihom K).obj E) _⦋0⦌}
    {e : Edge v w} (hiso : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated))
    {h : K ⊗ Δ[1] ⟶ E} (he : funSimplex h = e.edge) : IsInvertibleTransformation h := by
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hiso
  rw [isInvertibleTransformation_iff_edges]
  intro c
  refine isEquivalenceEdge_of_edge_eq ?_ ((isEquivalenceEdge_iff_evalVertex _).1
    (isEquivalenceEdge_of_edge_eq (e' := Edge.mk' (funSimplex h)) he.symm ⟨I⟩) c)
  rw [← yonedaEquiv_curry_eq_funSimplex]
  refine (evalVertex_yonedaEquiv_curry _ _).trans (congrArg (h.app _) (Prod.ext ?_ ?_))
  · exact congrArg (fun g ↦ K.map (Quiver.Hom.op g) c) (Subsingleton.elim _ _)
  · refine stdSimplex.objEquiv.injective ?_
    ext j : 3
    fin_cases j <;> rfl

/-- The values at a functor of two left adjoints of restriction differ by an invertible
transformation that carries the one unit to the other. -/
theorem exists_invertible_comp_unit [Quasicategory C] [Quasicategory D] (f : C ⟶ D)
    {L₀ L : (⟨(ihom C).obj E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(ihom D).obj E, inferInstance⟩}
    (adj₀ : InfinityCat.Adjunction L₀ (restriction f)) (adj : InfinityCat.Adjunction L (restriction f))
    {F : C ⟶ E} {G₀ G : D ⟶ E} (hG₀ : mapVertex G₀ = L₀.hom.app _ (mapVertex F))
    (hG : mapVertex G = L.hom.app _ (mapVertex F)) {η₀ η : C ⊗ Δ[1] ⟶ E}
    (hη₀ : η₀ = MonoidalClosed.uncurry (lift (SSet.const (mapVertex F)) (𝟙 Δ[1]) ≫ adj₀.unit))
    (hη : η = MonoidalClosed.uncurry (lift (SSet.const (mapVertex F)) (𝟙 Δ[1]) ≫ adj.unit))
    (a₀ : ι₀ ≫ η₀ = F) (a₁ : ι₁ ≫ η₀ = f ≫ G₀) (c₀ : ι₀ ≫ η = F) (c₁ : ι₁ ≫ η = f ≫ G) :
    ∃ (θ : D ⊗ Δ[1] ⟶ E) (θ₀ : ι₀ ≫ θ = G₀) (θ₁ : ι₁ ≫ θ = G), IsInvertibleTransformation θ ∧
      cls η₀ a₀ a₁ ≫ cls (f := f ≫ G₀) (g := f ≫ G) (f ▷ Δ[1] ≫ θ)
          (by rw [ι₀_comp_assoc, θ₀]) (by rw [ι₁_comp_assoc, θ₁]) =
        cls η c₀ c₁ := by
  let x := Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom C).obj E)) (mapVertex F)
  let A₀ := adj₀.homotopyCategoryAdjunction
  let A := adj.homotopyCategoryAdjunction
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (E := (ihom D).obj E) ((Adjunction.leftAdjointUniq A₀ A).hom.app x)
  have key := Adjunction.unit_leftAdjointUniq_hom_app A₀ A x
  rw [← he] at key
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff
    (TwoCells.componentEdge (f := 𝟙 _) (g := L₀ ≫ restriction f) adj₀.unit adj₀.ι₀_unit
      adj₀.ι₁_unit (mapVertex F))
    (e.map (restriction f).hom)
    (TwoCells.componentEdge (f := 𝟙 _) (g := L ≫ restriction f) adj.unit adj.ι₀_unit
      adj.ι₁_unit (mapVertex F))).2 key
  obtain ⟨θ, hθ⟩ := exists_funSimplex_eq (X := D) (Y := E) e.edge
  obtain ⟨θ₀, θ₁⟩ := ends_of_funSimplex_eq hG₀ hG e hθ
  obtain ⟨σ, hσ⟩ := exists_funSimplex_eq (X := C) (Y := E) s.simplex
  refine ⟨θ, θ₀, θ₁, isInvertibleTransformation_of_funSimplex_eq (e := e)
    (by rw [he]; exact ((Adjunction.leftAdjointUniq A₀ A).app x).isIso_hom) hθ, (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨σ, funSimplex_injective ?_, funSimplex_injective ?_, funSimplex_injective ?_⟩⟩
  · rw [← δ_funSimplex, hσ, ← yonedaEquiv_curry_eq_funSimplex η₀, hη₀,
      MonoidalClosed.curry_uncurry]
    exact s.d₂
  · rw [← δ_funSimplex, hσ, ← pre_app_funSimplex, hθ]
    exact s.d₀
  · rw [← δ_funSimplex, hσ, ← yonedaEquiv_curry_eq_funSimplex η, hη,
      MonoidalClosed.curry_uncurry]
    exact s.d₁

end InfinityCat.KanExtensions
