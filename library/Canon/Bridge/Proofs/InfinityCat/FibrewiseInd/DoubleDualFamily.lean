import Canon.Bridge.Proofs.InfinityCat.FibrewiseInd.StraightenedFamily
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.FibrewiseInd.DoubleDual

/-!
# The double dual of a family

For a quasicategory `V`, every coCartesian fibration over a simplicial set maps, preserving
coCartesian edges, to one whose fibres are the double duals `Fun(Fun(X_s, V), V)`, by evaluation on
each fibre, and whose transport functors are restrictions along restrictions.

## Main results

* `InfinityCat.exists_doubleDual_family`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory SSet
open Opposite CoherentNerve InfinityFoundations CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

namespace CatInfty

/-- The functor of an edge between its own ends is its underlying map. -/
theorem functor_mk'_hom (s : CatInfty.{u} _⦋1⦌) :
    (functor (Edge.mk' s)).hom = (mapOf s).hom :=
  congrArg (fun m : obj (CatInfty.{u}.δ 1 s) ⟶ obj (CatInfty.{u}.δ 0 s) => m.hom)
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The functor of an edge with the underlying simplex of a map of infinity-categories. -/
theorem exists_functor_eq_of_edge_eq {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y) {A B : CatObj.{u}}
    (f : A ⟶ B)
    (h : e.edge = (ofNerve CatObj.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    ∃ (hA : (obj x).obj = A.carrier) (hB : B.carrier = (obj y).obj),
      (functor e).hom = eqToHom hA ≫ (show A.carrier ⟶ B.carrier from f) ≫ eqToHom hB := by
  suffices ∀ (s : CatInfty.{u} _⦋1⦌) (x y : CatInfty.{u} _⦋0⦌) (hx : CatInfty.{u}.δ 1 s = x)
      (hy : CatInfty.{u}.δ 0 s = y),
      s = (ofNerve CatObj.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) →
      ∃ (hA : (obj x).obj = A.carrier) (hB : B.carrier = (obj y).obj),
        (functor (Edge.mk s hx hy)).hom =
          eqToHom hA ≫ (show A.carrier ⟶ B.carrier from f) ≫ eqToHom hB from
    this e.edge x y e.src_eq e.tgt_eq h
  rintro s x y rfl rfl rfl
  refine ⟨rfl, rfl, (functor_mk'_hom _).trans ?_⟩
  exact underlying_ofOrderFunctor_map_edgePath (C := CatObj.{u})
    (down.{u} 1 ⋙ ComposableArrows.mk₁ f)
    (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))

/-- The functor of the image of an edge under the double dual is restriction along the
restriction along the functor of the edge. -/
theorem functor_map_doubleDual (V : CatObj.{u}) {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y) :
    (functor (e.map (doubleDual V))).hom =
      (MonoidalClosed.pre ((MonoidalClosed.pre (functor e).hom).app V.carrier)).app V.carrier := by
  suffices ∀ (s : CatInfty.{u} _⦋1⦌) (x y : CatInfty.{u} _⦋0⦌) (hx : CatInfty.{u}.δ 1 s = x)
      (hy : CatInfty.{u}.δ 0 s = y),
      (functor ((Edge.mk s hx hy).map (doubleDual V))).hom =
        (MonoidalClosed.pre ((MonoidalClosed.pre (functor (Edge.mk s hx hy)).hom).app
          V.carrier)).app V.carrier from
    this e.edge x y e.src_eq e.tgt_eq
  rintro s x y rfl rfl
  rw [functor_hom_eq _ (Edge.mk' ((doubleDual V).app _ s)) (δ_naturality_apply (doubleDual V) 1 s)
    (δ_naturality_apply (doubleDual V) 0 s) (Edge.map_edge _ _)]
  simp only [functor_mk'_hom, mapOf_doubleDual]
  exact (Category.id_comp _).trans (Category.comp_id _)

end CatInfty

variable {S X : SSet.{u}}

/-- **The double dual of a family**, with evaluation. -/
theorem exists_doubleDual_family (V : CatObj.{u}) {p : X ⟶ S} (hp : IsCoCartesianFibration p) :
    ∃ (Z : SSet.{u}) (q : Z ⟶ S) (i : X ⟶ Z) (h : i ≫ q = p) (A : S _⦋0⦌ → CatObj.{u})
      (b : ∀ s : S _⦋0⦌, (CatObj.doubleDualObj V (A s)).carrier ⟶ (fibre q s : SSet.{u})),
      IsCoCartesianFibration q ∧
      (∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (i.app _ e)) ∧
      (∀ s, IsEquivalence (b s) ∧ ∃ a : (fibre p s : SSet.{u}) ⟶ (A s).carrier,
        IsEquivalence a ∧
          NatEquiv (fibreMap i h s) (a ≫ toDoubleDual (A s).carrier V.carrier ≫ b s)) ∧
      ∀ (s t : S _⦋0⦌) (e : Edge s t) (P : (fibre q s : SSet.{u}) ⟶ fibre q t),
        IsAssociatedFunctor q e P → ∃ f : (A s).carrier ⟶ (A t).carrier,
          NatEquiv (b s ≫ P)
            ((MonoidalClosed.pre ((MonoidalClosed.pre f).app V.carrier)).app V.carrier ≫ b t) := by
  obtain ⟨Z, q, i, h, F, b, hq, hi, hfib, htr⟩ :=
    exists_family_of_transformation hp (CatInfty.ι₀_comp_evaluation V)
  have h₁ := CatInfty.ι₁_comp_evaluation V
  have hv : ∀ x : CatInfty.{u} _⦋0⦌,
      (ι₁ ≫ CatInfty.evaluation V).app (op ⦋0⦌) x = (CatInfty.doubleDual V).app (op ⦋0⦌) x :=
    fun x => congrArg (fun m : CatInfty.{u} ⟶ CatInfty.{u} => m.app (op ⦋0⦌) x) h₁
  refine ⟨Z, q, i, h, fun s => (CatInfty.obj (F.app _ (ULift.up s)) : SSet.QCat.{u}),
    fun s => eqToHom (congrArg (fun z => (CatInfty.obj z).obj) (hv (F.app _ (ULift.up s))).symm) ≫
      b s, hq, hi, fun s => ⟨?_, ?_⟩, fun s t e P hP => ?_⟩
  · exact (isEquivalence_eqToHom_obj (hv (F.app _ (ULift.up s))).symm).comp (hfib s).1
  · obtain ⟨-, a, ha, hn⟩ := hfib s
    let x := F.app _ (ULift.up s)
    have hedge : (identityComponentEdge (CatInfty.ι₀_comp_evaluation V) x).edge =
        (ofNerve CatObj.{u}).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (CatObj.evaluation V (EnrichedFunctor.obj x ⟨⟨0⟩⟩))) := by
      refine Eq.trans ?_ (CatInfty.evaluation_app_edge V x)
      exact congrArg ((CatInfty.evaluation V).app _)
        (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl))
    obtain ⟨hA, hB, hf⟩ := CatInfty.exists_functor_eq_of_edge_eq _ _ hedge
    refine ⟨a, ha, natEquiv_trans hn ?_⟩
    rw [hf]
    exact ⟨Iso.refl _⟩
  · let x := F.app _ (ULift.up s)
    let y := F.app _ (ULift.up t)
    refine ⟨(CatInfty.functor ((liftedEdge e).map F)).hom, ?_⟩
    have h₂ := natEquiv_comp_left
      (eqToHom (congrArg (fun z => (CatInfty.obj z).obj) (hv x).symm)) (htr s t e P hP)
    rw [CatInfty.functor_hom_eq ((liftedEdge e).map (F ≫ ι₁ ≫ CatInfty.evaluation V))
      (((liftedEdge e).map F).map (CatInfty.doubleDual V)) (hv x) (hv y)
      (congrArg (fun m : CatInfty.{u} ⟶ CatInfty.{u} =>
        m.app (op ⦋1⦌) (F.app _ (ULift.up e.edge))) h₁), CatInfty.functor_map_doubleDual] at h₂
    simp only [Category.assoc] at h₂ ⊢
    exact h₂

end InfinityCat
