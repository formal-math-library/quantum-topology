import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.Fibrant
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.NerveOperad
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.UnderlyingFunctor
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Cartesian

/-!
# The functor to the underlying ∞-categories keeps inert morphisms

The inert maps of operators have units as operations, and these restrict to the identity functors of
the underlying ∞-categories.  So the simplicial functor from the operators of ∞-operads to those of
∞-categories sends inert morphisms to inert morphisms, and its map of operadic nerves is a map of
∞-operads.

## Main results

* `ComplementaryLemmas.InertFunctor.isCoCartesianEdge_functor`: inert morphisms are kept.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat
open SSet.InfinityOperad FurtherNotions.SimplicialOperad ComplementaryLemmas.InertOperators

noncomputable section

namespace ComplementaryLemmas.InertFunctor

attribute [local instance 2000] Classical.decEq

variable {m n : ℕ} {α : Fin m → Option (Fin n)} {pre : Fin n → Fin m}
  (h : ∀ i j, α i = some j ↔ i = pre j)

/-- The members that an inert map sends to `j` are the member `pre j`. -/
def toMember (X : Fin m → CatObj.{u}) (j : Fin n) :
    CatFamily.inputs ⟨m, X⟩ α j ⟶ (X (pre j)).carrier :=
  piSSetProj (X := fun i : {i : Fin m // α i = some j} ↦ (X i.1).carrier) ⟨pre j, (h _ _).2 rfl⟩

/-- This is an isomorphism. -/
theorem isIso_toMember (X : Fin m → CatObj.{u}) (j : Fin n) : IsIso (toMember h X j) := by
  refine ⟨piSSetLift fun i ↦ eqToHom (congrArg (fun k ↦ (X k).carrier) ((h _ _).1 i.2).symm),
    piSSet_hom_ext fun i ↦ ?_, rfl⟩
  obtain ⟨i, hi⟩ := i
  obtain rfl : i = pre j := (h _ _).1 hi
  rfl

/-- An inert map of operators goes to the projections to the members. -/
theorem underlying_map_inertMap (c : Fin m → InfinityOperad.{u}) :
    (CoherentNerve.underlying UnderlyingCategory.functor.{u}).map
      (inertMap (O := simplicialColoredOperad.{u}) h c) =
        CatFamily.homMk ⟨m, fun i ↦ UnderlyingCategory.category (c i)⟩
          ⟨n, fun j ↦ UnderlyingCategory.category (c (pre j))⟩ α
            (toMember h fun i ↦ UnderlyingCategory.category (c i)) := by
  let A : CatFamily.{u} := ⟨m, fun i ↦ UnderlyingCategory.category (c i)⟩
  let B : CatFamily.{u} := ⟨n, fun j ↦ UnderlyingCategory.category (c (pre j))⟩
  have hs (σ : (sHom A B) _⦋0⦌) : (homEquiv' A B).symm σ = σ :=
    (Equiv.symm_apply_eq _).2 ((SSet.unitHomEquiv _).apply_symm_apply σ).symm
  rw [CoherentNerve.underlying_map, homEquiv'_eq]
  refine (hs _).trans (CatFamily.mapObj_ext rfl fun j d f x ↦ ?_)
  exact UnderlyingCategory.evalSimplex_unitMul
    (fun i : ColoredOperad.Tensor.fiber (FinPointed.ofPartial α) j ↦ c i.1) ⟨pre j, (h _ _).2 rfl⟩
      (fun i ↦ Subtype.ext ((h _ _).1 i.2)) f x

/-- The map of coherent nerves of a simplicial functor on the edge of a morphism. -/
theorem mapOfEnriched_app_mk₁ {C D : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    [Category.{u} D] [SimplicialCategory D] (G : EnrichedFunctor SSet.{u} C D) {X Y : C}
    (f : X ⟶ Y) : (CoherentNerve.mapOfEnriched G).app (op ⦋1⦌)
      ((CoherentNerve.ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        (CoherentNerve.ofNerve D).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((CoherentNerve.underlying G).map f)) := by
  have e : (nerveMap (CoherentNerve.underlying G)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ ((CoherentNerve.underlying G).map f) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [← e]
  exact ConcreteCategory.congr_hom (congr_app (CoherentNerve.ofNerve_comp_mapOfEnriched (G := G))
    (op ⦋1⦌)) (ComposableArrows.mk₁ f)

/-- The edge of an inert map of operators goes to a coCartesian edge. -/
theorem isCoCartesianEdge_app_edge (c : Fin m → InfinityOperad.{u}) :
    IsCoCartesianEdge CatInftyTimes.proj.{u}
      ((CoherentNerve.mapOfEnriched UnderlyingCategory.functor.{u}).app _
        (NerveOperad.edge (inertMap (O := simplicialColoredOperad.{u}) h c))) := by
  refine (congrArg (IsCoCartesianEdge CatInftyTimes.proj.{u}) ((mapOfEnriched_app_mk₁ _ _).trans
    (congrArg (fun f ↦ (CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (underlying_map_inertMap h c)))).mpr ?_
  exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ CatFamily.indexFunctor
    CatFamily.isConstantOnEdges_indexFunctor CatInftyTimes.proj (fun _ _ ↦ rfl) _
      (FurtherNotions.CartesianTuples.isStrictlyCoCartesian_homMk
        (X := ⟨m, fun i ↦ UnderlyingCategory.category (c i)⟩)
          (Y := ⟨n, fun j ↦ UnderlyingCategory.category (c (pre j))⟩) α _ (isIso_toMember h _))

/-- Whether a map over a quasicategory keeps a coCartesian edge depends only on the start and the
image of the edge. -/
theorem isCoCartesianEdge_app {X Y S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {q : Y ⟶ S}
    (hp : InnerFibration p) (hq : InnerFibration q) (F : X ⟶ Y) {e₀ e : X _⦋1⦌}
    (h₀ : IsCoCartesianEdge p e₀) (hF : IsCoCartesianEdge q (F.app _ e₀))
    (he : IsCoCartesianEdge p e) (hs : X.δ 1 e = X.δ 1 e₀) (hb : p.app _ e₀ = p.app _ e) :
    IsCoCartesianEdge q (F.app _ e) := by
  obtain ⟨σ, h₂, h₁, hσ⟩ := h₀.exists_two_simplex e hs (S.σ 1 (p.app _ e))
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hb.symm) (δ_comp_σ_self_apply (1 : Fin 2) _)
  have hc : IsCoCartesianEdge p (X.δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle hp σ (h₂ ▸ h₀) (h₁ ▸ he)
  obtain ⟨I⟩ := hc.invStruct_of_degenerate (s := S.δ 0 (p.app _ e)) (by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _)
  rw [← h₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq _ ?_ ?_
  · rw [← δ_naturality_apply, h₂]
    exact hF
  · rw [← δ_naturality_apply]
    exact isCoCartesianEdge_of_isInvertibleEdge hq ((Edge.mk' (X.δ 0 σ)).map F)
      ⟨(I.map F).ofEq rfl⟩

/-- **The functor to the underlying ∞-categories keeps inert morphisms.** -/
theorem isCoCartesianEdge_functor {e : (operadicNerve simplicialColoredOperad.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (operadicNerveProj simplicialColoredOperad.{u}) e)
    (hi : NFin.IsInertEdge ((operadicNerveProj simplicialColoredOperad.{u}).app _ e)) :
    IsCoCartesianEdge CatInftyTimes.proj.{u}
      ((CoherentNerve.mapOfEnriched UnderlyingCategory.functor.{u}).app _ e) := by
  have hO := Fibrant.isFibrant_simplicialColoredOperad.{u}
  have := (NerveOperad.isInfinityOperad_operadicNerveProj hO).1
  have hp : InnerFibration (operadicNerveProj simplicialColoredOperad.{u}) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨⟨m, c⟩, hx⟩ := NerveOperad.exists_vertex_eq
    ((operadicNerve simplicialColoredOperad.{u}).δ 1 e)
  obtain ⟨a, b, α, hα⟩ := ComposableArrows.mk₁_surjective
    ((operadicNerveProj simplicialColoredOperad.{u}).app _ e)
  have ha : NFin.δ 1 (ComposableArrows.mk₁ α) = NFin.pt m := by
    rw [← hα, ← δ_naturality_apply, ← hx]
    exact NerveOperad.proj_vertex _
  obtain rfl : a = FinPtd.of m := congrArg (fun s : ComposableArrows FinPtd.{u + 1} 0 ↦ s.obj 0) ha
  obtain ⟨l⟩ := b
  rw [hα] at hi
  choose pre hpre hpre' using hi
  have h : ∀ i j, α i = some j ↔ i = pre j := fun i j ↦ ⟨hpre' j i, fun h ↦ h ▸ hpre j⟩
  exact isCoCartesianEdge_app hp CatInftyTimes.isCoCartesianFibration_proj.1 _
    (NerveOperad.isCoCartesianEdge_inertMap hO h c) (isCoCartesianEdge_app_edge h c) he
      (hx.symm.trans (NerveOperad.δ_one_edge _).symm) ((NerveOperad.proj_edge _).trans hα.symm)

end ComplementaryLemmas.InertFunctor
