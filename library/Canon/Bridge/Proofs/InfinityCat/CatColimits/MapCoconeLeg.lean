import Canon.Bridge.Proofs.InfinityCat.CatColimits.TransportLegs
import Canon.Lemmas.InfinityCat.CatColimits.MapCocone
import Canon.Lemmas.InfinityCat.CompactObjects.Components

/-!
# The legs of the cocone of a map out of the elements

Let `g` be a map out of the elements of a diagram of infinity-categories that inverts the
transport edges.  The functor of the leg at a vertex of its cocone is the restriction of `g` to
the value there.

## Main results

* `InfinityCat.coconeLeg_edge_coconeCylinder`: a leg as a value of the cylinder.
* `InfinityCat.functor_coconeLeg_mapCocone`: the functor of a leg of the cocone of a map.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

/-- The leg of a cocone is the value of its cylinder at the edge over the vertex. -/
theorem coconeLeg_edge_coconeCylinder {K X : SSet.{w}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (x : K _⦋0⦌) : (coconeLeg c x).edge =
      (SSet.coconeCylinder c).app _ (K.σ 0 x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :=
  (SSet.coconeLeg_edge c x).trans (SSet.coconeHomotopy_app c _ _)

variable {L : SSet.{w}} (q : SSet.uliftFunctor.{w + 1, w}.obj L ⟶ CatInfty.{w}) {T : CatObj.{w}}
  (g : catElements q ⟶ T.carrier) (hg : InvertsTransport q g) (k : L _⦋0⦌)

/-- An edge to the target with the value of the cocone of a map at the edge over a vertex has as
functor the restriction of the map to the value. -/
theorem functor_mapCocone_edge
    (e : Edge (q.app (op ⦋0⦌) ⟨k⟩) (CoherentNerve.vertexOf (C := CatObj.{w}) T))
    (he : e.edge = (mapCocone q g hg).app (op ⦋1⦌)
      ((⟨L.σ 0 k⟩ : (SSet.uliftFunctor.{w + 1, w}.obj L) _⦋1⦌),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :
    (CatInfty.functor e).hom = catElements.inclusion q k ≫ g := by
  let s₀ : (Chains (↑(⟨0⟩ : Idx.{w} (op ⦋0⦌)) : WithTop (Idx.{w} (op ⦋0⦌))) ⊤).obj (op ⦋0⦌) :=
    Chains.edge (↑(⟨0⟩ : Idx.{w} (op ⦋0⦌)) : WithTop (Idx.{w} (op ⦋0⦌))) ⊤ le_top _
  let U := coconeOfMap q g hg
  refine (CatInfty.functor_eq_of_sigma e (U.app k ⟨0⟩ s₀) ?_).trans ?_
  · rw [he]
    let σ : (L ⊗ (Δ[1] : SSet.{w})) _⦋1⦌ := (L.σ 0 k, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    let i₀ : Idx.{w} (op ⦋1⦌) := ⟨0⟩
    let i₁ : Idx.{w} (op ⦋1⦌) := ⟨1⟩
    let s₁ : (Chains i₀ i₁).obj (op ⦋0⦌) := Chains.edge i₀ i₁ (Fin.zero_le (1 : Fin 2)) _
    change (⟨_, _, (StrictCocone.glueDiagram (U.comap (fst L Δ[1])) (isBasedAt_constTime L T)
      σ).app i₀ i₁ _ s₁⟩ : Σ A B : CatObj.{w}, (sHom A B).obj (op ⦋0⦌)) = _
    refine (StrictCocone.glueApp_sigma_cut (ε := thr.{w, w} (snd L (Δ[1] : SSet.{w})) σ i₀)
      (ε' := thr.{w, w} (snd L (Δ[1] : SSet.{w})) σ i₁) rfl rfl (Fin.zero_le (1 : Fin 2))
      ((isBasedAt_constTime L T).obj_eq σ i₀)
      ((((SSet.uliftFunctor.{w + 1, w}.map (fst L Δ[1]) ≫ q).app (op ⦋1⦌) ⟨σ⟩).map
        ⟨i₀⟩ ⟨i₁⟩).app _ s₁) _
      (fun hi => (U.comap (fst L Δ[1])).app σ i₀
        (Chains.cut (thr (snd L (Δ[1] : SSet.{w})) σ) hi s₁))
      ?_).trans ?_
    · exact rfl
    · have h : (⟨_, (U.comap (fst L Δ[1])).app σ i₀
          (Chains.cut (thr (snd L (Δ[1] : SSet.{w})) σ) rfl s₁)⟩ :
            Σ A : CatObj.{w}, (sHom A T).obj (op ⦋0⦌)) = ⟨_, U.app k ⟨0⟩ s₀⟩ :=
        (U.app_push (SimplexCategory.σ (0 : Fin 1)).op k i₀ _).trans
          (congrArg (fun s => (⟨_, U.app k ⟨0⟩ s⟩ : Σ A : CatObj.{w}, (sHom A T).obj (op ⦋0⦌)))
            (subsingleton_chains_top _ _ _))
      exact congrArg (fun z : Σ A : CatObj.{w}, (sHom A T).obj (op ⦋0⦌) =>
        (⟨z.1, T, z.2⟩ : Σ A B : CatObj.{w}, (sHom A B).obj (op ⦋0⦌))) h
  · ext d x
    change CatObj.act ((sHom ((coconeValue q k).obj ⟨⟨0⟩⟩) T).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (U.app k ⟨0⟩ s₀)) x = _
    refine (congrArg (CatObj.act · x) (U.app_map k ⟨0⟩ _ s₀).symm).trans ?_
    refine (coconeOfMap_act q g hg k ⟨0⟩ _ x).trans ?_
    exact congrArg (g.app d) (coconeElement_vertex q k ⟨0⟩ _ x x rfl)

/-- **The functor of the leg at a vertex of the cocone of a map out of the elements is the map
restricted to the value**, up to the name of the apex. -/
theorem functor_coconeLeg_mapCocone (c : (coconeSpace q) _⦋0⦌)
    (hc : SSet.coconeCylinder c = mapCocone q g hg)
    (hT : coconeApex c = CoherentNerve.vertexOf (C := CatObj.{w}) T) :
    (CatInfty.functor (coconeLeg c ⟨k⟩)).hom = (catElements.inclusion q k ≫ g) ≫
      eqToHom (congrArg (fun v => (CatInfty.obj v).obj) hT.symm) := by
  have key : ∀ {y : CatInfty.{w} _⦋0⦌} (hy : y = CoherentNerve.vertexOf (C := CatObj.{w}) T)
      (e : Edge (q.app (op ⦋0⦌) ⟨k⟩) y), e.edge = (mapCocone q g hg).app (op ⦋1⦌)
        ((⟨L.σ 0 k⟩ : (SSet.uliftFunctor.{w + 1, w}.obj L) _⦋1⦌),
          stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) →
      (CatInfty.functor e).hom = (catElements.inclusion q k ≫ g) ≫
        eqToHom (congrArg (fun v => (CatInfty.obj v).obj) hy.symm) := by
    rintro y rfl e he
    exact (functor_mapCocone_edge q g hg k e he).trans (Category.comp_id _).symm
  exact key hT _ ((coconeLeg_edge_coconeCylinder c ⟨k⟩).trans (congrArg
    (fun G : SSet.uliftFunctor.{w + 1, w}.obj L ⊗ (Δ[1] : SSet.{w + 1}) ⟶ CatInfty.{w} =>
      G.app (op ⦋1⦌) ((⟨L.σ 0 k⟩ : (SSet.uliftFunctor.{w + 1, w}.obj L) _⦋1⦌),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) hc))

end InfinityCat
