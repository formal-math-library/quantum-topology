import Canon.Bridge.Proofs.InfinityCat.PrLTensor.AlgebraComparison
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnaryEdges
import Canon.Lemmas.InfinityCat.AlgebraConservative

/-!
# Maps of algebras among presentable infinity-categories that are invertible

An edge of the operad of presentable infinity-categories over the identity of `{*, 1}` is
invertible when its functor is an equivalence, so a map of algebras with an equivalence underneath
is invertible.  In particular an equivalence of symmetric monoidal infinity-categories over pointed
finite sets comes from an invertible map of their classifying algebras.

See more: Lurie, *Higher algebra*, Lemma 3.2.2.6.

## Main results

* `InfinityCat.PrLTensor.isInvertibleEdge_of_isEquivalence_algebraFunctor`: the criterion.
* `InfinityCat.PrLTensor.isInvertibleEdge_of_regularComparison`: maps over equivalences.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily

/-- An edge over the identity of `{*, 1}` is invertible when its functor is an equivalence. -/
theorem isInvertibleEdge_of_isEquivalence_toCatInfty {x y : PrLTensor.{w, u} _⦋0⦌}
    (e : Edge x y)
    (he : proj.{w, u}.app (op ⦋1⦌) e.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1))
    (hf : IsEquivalence (CatInfty.functor (e.map toCatInfty)).hom) : IsInvertibleEdge e := by
  obtain ⟨s, rfl, rfl⟩ := e
  obtain ⟨⟨n, C⟩, ⟨m, D⟩, f, rfl⟩ := exists_eq_homEdge s
  have h := (proj_app_edge_ofNerve f).symm.trans he
  obtain rfl : n = 1 := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 0).card) h
  obtain rfl : m = 1 := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 1).card) h
  have h' : ComposableArrows.mk₁ (show FinPtd.of.{u + 1} 1 ⟶ FinPtd.of 1 from
      CatFamily.index f.1) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)) :=
    h.trans (ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      rfl))
  have hidx : CatFamily.index f.1 (0 : Fin 1) = some (0 : Fin 1) := by
    have h'' : (show FinPtd.of.{u + 1} 1 ⟶ FinPtd.of 1 from CatFamily.index f.1) = 𝟙 _ :=
      Arrow.mk_injective (T := FinPtd.{u + 1}) _ _
        (congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => Arrow.mk z.hom) h')
    exact congrFun h'' (0 : Fin 1)
  obtain ⟨X, rfl⟩ : ∃ X, C = fun _ => X :=
    ⟨C 0, funext fun i => congrArg C (Subsingleton.elim (α := Fin 1) i 0)⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, D = fun _ => Y :=
    ⟨D 0, funext fun i => congrArg D (Subsingleton.elim (α := Fin 1) i 0)⟩
  let δ : X.carrier ⟶ piSSet (toCatFamily (single X)).member := piSSetLift fun _ => 𝟙 _
  let π : piSSet (toCatFamily (single Y)).member ⟶ Y.carrier := piSSetProj (0 : Fin 1)
  have : IsIso δ := ⟨piSSetProj (0 : Fin 1), piSSetLift_proj _ _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl⟩
  have : IsIso π := ⟨piSSetLift fun _ => 𝟙 _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl, piSSetLift_proj _ _⟩
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (homEdge f)) rfl
    ((isInvertibleEdge_single_iff f hidx).2 ?_)
  have hp : IsEquivalence (X := (CatFamily.productObj (toCatFamily (single X))).carrier)
      (Y := (CatFamily.productObj (toCatFamily (single Y))).carrier)
      (CatFamily.productHom f.1) :=
    (congrArg (fun r => IsEquivalence r) (mapOf_toCatInfty_homEdge f)).mp hf
  exact (isEquivalence_of_isIso δ).comp (hp.comp (isEquivalence_of_isIso π))

variable {A A' : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}

/-- **A map of algebras with an equivalence underneath is invertible.** -/
theorem isInvertibleEdge_of_isEquivalence_algebraFunctor [IsSymmetricMonoidal proj.{w, u}]
    (h : Edge A A')
    (hh : IsEquivalence (algebraFunctor h)) : IsInvertibleEdge h := by
  refine isInvertibleEdge_operadAlgebras h ?_
  let ι := (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u}).ι
  let e := (h.map ι).map (evalVertex PrLTensor.{w, u} (NFin.pt.{u + 1} 1))
  have he : proj.{w, u}.app (op ⦋1⦌) e.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) :=
    eq_σ_of_mem_fibre (range_evalVertex_le proj.{w, u} (𝟙 NFin.{u + 1}) (NFin.pt.{u + 1} 1)
      (Z := operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u}) inf_le_left _ ⟨h.edge, rfl⟩)
  have hf : IsEquivalence (CatInfty.functor (e.map toCatInfty)).hom := by
    have : ∀ B, Quasicategory (CatInfty.obj (forgetAlgebra.{w, u}.app (op ⦋0⦌) B)).obj :=
      fun B => (CatInfty.obj _).property
    have : ∀ B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌,
        Quasicategory (moduleCategory B (regularModule proj.{w, u} B)) :=
      fun B => (CatInfty.obj _).property
    have hE : h.map forgetAlgebra = e.map toCatInfty := Edge.ext rfl
    have hh' := (isEquivalence_of_isIso (eqToHom (obj_forgetAlgebra A))).comp
      (hh.comp (isEquivalence_of_isIso (eqToHom (obj_forgetAlgebra A').symm)))
    simp only [algebraFunctor, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp] at hh'
    exact hE ▸ hh'
  exact (isInvertibleEdge_iff_edge e).1 (isInvertibleEdge_of_isEquivalence_toCatInfty e he hf)

/-- **A map of classifying algebras over an equivalence over pointed finite sets is invertible.** -/
theorem isInvertibleEdge_of_regularComparison [IsSymmetricMonoidal proj.{w, u}] {X X' : SSet.{u}} {q : X ⟶ NFin.{u}}
    {q' : X' ⟶ NFin.{u}} {c : catElements (algebraDiagram A) ⟶ X}
    {c' : catElements (algebraDiagram A') ⟶ X'}
    (hA : IsClassifyingEquivalence (algebraDiagram A) q c)
    (hA' : IsClassifyingEquivalence (algebraDiagram A') q' c') {g : X ⟶ X'}
    (hg : IsEquivalenceOver q q' g) {h : Edge A A'}
    (hh : AreNaturallyEquivalentOver q' (algebraFunctor h ≫ regularComparison A' c')
      (regularComparison A c ≫ g)) : IsInvertibleEdge h := by
  refine isInvertibleEdge_of_isEquivalence_algebraFunctor h ?_
  have := (isCoCartesianFibration_catElementsProj (algebraDiagram A)).1
  have := (isCoCartesianFibration_catElementsProj (algebraDiagram A')).1
  have := hA.1.1
  have := hA'.1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let α := elements.fibreInclusion CatObj.forget (algebraDiagram A) (NFin.pt.{u} 1) ≫
    fibreMap c hA.2.1 _ ≫ fibreMap g hg.1 _
  let α' := elements.fibreInclusion CatObj.forget (algebraDiagram A') (NFin.pt.{u} 1) ≫
    fibreMap c' hA'.2.1 _
  have hα : IsEquivalence α := (isEquivalence_fibreInclusion _ _).comp
    ((hA.2.isEquivalence_fibreMap _).comp (hg.isEquivalence_fibreMap _))
  have hα' : IsEquivalence α' :=
    (isEquivalence_fibreInclusion _ _).comp (hA'.2.isEquivalence_fibreMap _)
  have hc : regularComparison A' c' ≫ q' = SSet.const (NFin.pt.{u} 1) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hA'.2.1).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
      (comp_const _ _))
  obtain ⟨U, u₀, u₁, hU, hUi⟩ := hh.exists_invertibleTransformation
  have e : AreNaturallyEquivalent (algebraFunctor h ≫ α') α := by
    refine areNaturallyEquivalent_fibre U (u₀.trans ?_) (u₁.trans ?_)
      (hU.trans ((congrArg (fst _ _ ≫ ·) ?_).trans (comp_const _ _))) hUi
    · simp only [α']
      rfl
    · simp only [α]
      rfl
    · rw [Category.assoc, hc, comp_const]
  exact hα'.of_comp_right (hα.of_areNaturallyEquivalent e.symm)

end InfinityCat.PrLTensor
