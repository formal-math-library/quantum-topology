import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.PresentableOperations
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.InfinityCat.UnitalLifts.Classification

/-!
# The unit of an algebra in presentable infinity-categories, read in the diagram

Let `A` be a commutative algebra in the operad of presentable infinity-categories whose unit is
equivalent to an object `x` of `T`.  Then `T` is equivalent to the value of the diagram of `A` at
`{*, 1}`, and an object of the point that is its value at `{*}` goes to the image of `x`.

## Main results

* `InfinityCat.exists_square_functors`: an edge of edges of infinity-categories is a square of
  functors.
* `InfinityCat.PrLTensor.exists_unitValue`
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.CatTransfer

noncomputable section

namespace InfinityCat

/-- Evaluation of a degenerate edge of maps is the map of that vertex. -/
theorem ev_app_σ {B X : SSet.{v}} (a : ((ihom B).obj X) _⦋0⦌) (z : B _⦋1⦌) :
    ((ihom.ev B).app X).app (op ⦋1⦌)
        ((z, ((ihom B).obj X).σ 0 a) : (B ⊗ (ihom B).obj X) _⦋1⦌) =
      ((homVertexEquiv B X).symm a).app _ z := by
  rw [homVertexEquiv_symm_eq_lift_ev]
  exact congrArg (fun t : ((ihom B).obj X) _⦋1⦌ =>
    ((ihom.ev B).app X).app (op ⦋1⦌) ((z, t) : (B ⊗ (ihom B).obj X) _⦋1⦌))
      (const_app_one a z).symm

/-- An invertible edge between two edges of a simplicial set gives, for every map from it to the
infinity-category of infinity-categories, a square of functors with two equivalences. -/
theorem exists_square_functors {X : SSet.{u + 1}} (g : X ⟶ CatInfty.{u})
    {a b : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} {ε : Edge a b} (hε : IsInvertibleEdge ε)
    {a₀ a₁ b₀ b₁ : CatInfty.{u} _⦋0⦌} (ea : Edge a₀ a₁) (eb : Edge b₀ b₁)
    (hea : ea.edge = g.app _
      (((homVertexEquiv _ X).symm a).app _ (intervalEdge 0 1 zero_le_one)))
    (heb : eb.edge = g.app _
      (((homVertexEquiv _ X).symm b).app _ (intervalEdge 0 1 zero_le_one))) :
    ∃ (c₀ : Edge a₀ b₀) (c₁ : Edge a₁ b₁), IsInvertibleEdge c₀ ∧ IsInvertibleEdge c₁ ∧
      AreNaturallyEquivalent ((CatInfty.functor ea).hom ≫ (CatInfty.functor c₁).hom)
        ((CatInfty.functor c₀).hom ≫ (CatInfty.functor eb).hom) := by
  let I : SSet.{u + 1} := Δ[1]
  let Φ : I ⊗ I ⟶ CatInfty.{u} :=
    (I ◁ SSet.yonedaEquiv.symm ε.edge) ≫ (ihom.ev I).app X ≫ g
  let ev : Fin 2 → ((ihom I).obj X ⟶ CatInfty.{u}) := fun i =>
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev I).app X ≫ g
  have h01 : (SSet.yonedaEquiv.symm ε.edge).app (op ⦋1⦌) (intervalEdge 0 1 zero_le_one) = ε.edge := by
    rw [intervalEdge_zero_one]
    exact SSet.yonedaEquiv.apply_symm_apply ε.edge
  have hside : ∀ (i : Fin 2) (c : ((ihom I).obj X) _⦋0⦌),
      (SSet.yonedaEquiv.symm ε.edge).app _ (stdSimplex.obj₀Equiv.symm i) = c →
        Φ.app _ ((intervalEdge 0 1 zero_le_one, intervalEdge i i le_rfl) : (I ⊗ I) _⦋1⦌) =
          g.app _ (((homVertexEquiv _ X).symm c).app _ (intervalEdge 0 1 zero_le_one)) :=
    fun i c hc => by
      refine congrArg (g.app _) (Eq.trans (congrArg (fun t : ((ihom I).obj X) _⦋1⦌ =>
        ((ihom.ev I).app X).app (op ⦋1⦌)
          ((intervalEdge 0 1 zero_le_one, t) : (I ⊗ (ihom I).obj X) _⦋1⦌)) ?_) (ev_app_σ c _))
      rw [← hc, intervalEdge_self]
      exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm ε.edge) _ _
  have hleg : ∀ i : Fin 2,
      Φ.app _ ((intervalEdge i i le_rfl, intervalEdge 0 1 zero_le_one) : (I ⊗ I) _⦋1⦌) =
        (ε.map (ev i)).edge := fun i => by
    exact congrArg₂ (fun (z : I _⦋1⦌) (t : ((ihom I).obj X) _⦋1⦌) =>
      g.app _ (((ihom.ev I).app X).app _ ((z, t) : (I ⊗ (ihom I).obj X) _⦋1⦌)))
        ((intervalEdge_self i).trans (const_app_one (A := (ihom I).obj X) _ ε.edge).symm) h01
  have hev : ∀ (i : Fin 2) (c : ((ihom I).obj X) _⦋0⦌), (ev i).app _ c =
      g.app _ (((homVertexEquiv _ X).symm c).app _ (stdSimplex.obj₀Equiv.symm i)) := fun i c => by
    rw [homVertexEquiv_symm_eq_lift_ev]
    exact congrArg₂ (fun (z : I _⦋0⦌) (t : ((ihom I).obj X) _⦋0⦌) =>
      g.app _ (((ihom.ev I).app X).app _ ((z, t) : (I ⊗ (ihom I).obj X) _⦋0⦌)))
        (const_app_vertex (X := (ihom I).obj X) (stdSimplex.obj₀Equiv.symm i) c)
        (const_app_vertex (X := I) c (stdSimplex.obj₀Equiv.symm i)).symm
  have hends : ∀ {c₀ c₁ : CatInfty.{u} _⦋0⦌} (ec : Edge c₀ c₁) (c : ((ihom I).obj X) _⦋0⦌),
      ec.edge = g.app _ (((homVertexEquiv _ X).symm c).app _ (intervalEdge 0 1 zero_le_one)) →
        (ev 0).app _ c = c₀ ∧ (ev 1).app _ c = c₁ := fun ec c h => by
    obtain ⟨d₁, d₀⟩ := δ_intervalEdge.{u + 1} 0 1 zero_le_one
    refine ⟨?_, ?_⟩
    · rw [hev, ← ec.src_eq, h, ← d₁]
      exact ((δ_naturality_apply g 1 _).symm.trans
        (congrArg (g.app _) (δ_naturality_apply _ 1 _).symm)).symm
    · rw [hev, ← ec.tgt_eq, h, ← d₀]
      exact ((δ_naturality_apply g 0 _).symm.trans
        (congrArg (g.app _) (δ_naturality_apply _ 0 _).symm)).symm
  obtain ⟨ha₀, ha₁⟩ := hends ea a hea
  obtain ⟨hb₀, hb₁⟩ := hends eb b heb
  let c₀ : Edge a₀ b₀ := Edge.mk (ε.map (ev 0)).edge ((ε.map (ev 0)).src_eq.trans ha₀)
    ((ε.map (ev 0)).tgt_eq.trans hb₀)
  let c₁ : Edge a₁ b₁ := Edge.mk (ε.map (ev 1)).edge ((ε.map (ev 1)).src_eq.trans ha₁)
    ((ε.map (ev 1)).tgt_eq.trans hb₁)
  have : Quasicategory (CatInfty.obj b₁).obj := (CatInfty.obj b₁).property
  obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_square Φ (e₀ := ea) (e₁ := c₁) (f₀ := c₀) (f₁ := eb)
    ((hside 0 a (symm_app_vertex ε).1).trans hea.symm) (hleg 1) (hleg 0)
    ((hside 1 b (symm_app_vertex ε).2).trans heb.symm)
  exact ⟨c₀, c₁, isInvertibleEdge_of_edge_eq (f := ε.map (ev 0)) rfl (hε.map (ev 0)),
    isInvertibleEdge_of_edge_eq (f := ε.map (ev 1)) rfl (hε.map (ev 1)),
    (areNaturallyEquivalent_functor_compStruct s).symm.trans
      (areNaturallyEquivalent_functor_compStruct t)⟩

/-- Around a square of functors with a value on one side, an invertible edge between the values on
the other. -/
theorem exists_edge_of_square {Z W₀ W₁ V₀ V₁ : SSet.{u}} [Quasicategory V₁] {a : W₀ ⟶ W₁}
    {b : V₀ ⟶ V₁} {c₀ : W₀ ⟶ V₀} {c₁ : W₁ ⟶ V₁} (hnat : AreNaturallyEquivalent (a ≫ c₁) (c₀ ≫ b))
    {ψ : Z ⟶ W₁} {z : Z _⦋0⦌} {v : W₀ _⦋0⦌} (hv : a.app _ v = ψ.app _ z) :
    ∃ e : Edge (b.app _ (c₀.app _ v)) ((ψ ≫ c₁).app _ z), IsInvertibleEdge e := by
  obtain ⟨e, he⟩ := hnat.symm.exists_edge v
  exact ⟨Edge.mk e.edge e.src_eq (e.tgt_eq.trans (congrArg (c₁.app _) hv)),
    isInvertibleEdge_of_edge_eq (f := e) rfl he⟩

namespace PrLTensor

variable {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T) (x : T _⦋0⦌)

/-- The functor of the edge of an object sends an object of the empty product to that object,
along an equivalence of `T` with the product of the family with the one member `T`. -/
theorem exists_isEquivalence_functor_objectEdge {a₀ a₁ : CatInfty.{u} _⦋0⦌} (e : Edge a₀ a₁)
    (he : e.edge = (inclusion.{w, u} ≫ CatInftyTimes.product).app _ (objectEdge hT x)) :
    ∃ (ψ : T ⟶ (CatInfty.obj a₁).obj) (v : (CatInfty.obj a₀).obj _⦋0⦌),
      IsEquivalence ψ ∧ (CatInfty.functor e).hom.app _ v = ψ.app _ x := by
  obtain ⟨s, hs₁, hs₀⟩ := e
  subst he hs₁ hs₀
  let P : SSet.{u} := piSSet fun _ : Fin 1 => T
  let ψ : T ⟶ P := piSSetLift fun _ => 𝟙 T
  have hψ : IsIso ψ := ⟨piSSetProj 0, piSSetLift_proj _ _, piSSet_hom_ext fun j => by
    rw [Category.assoc, piSSetLift_proj, Category.comp_id, Category.id_comp, Subsingleton.elim j 0]⟩
  refine ⟨ψ, fun i => Fin.elim0 i, isEquivalence_of_isIso ψ, ?_⟩
  change (CatInfty.mapOf (CatInftyTimes.product.app (op ⦋1⦌)
    (inclusion.app _ (objectEdge hT x)))).hom.app _ _ = _
  rw [CatInftyTimes.mapOf_product]
  change (CatFamily.productHom ((CoherentNerve.underlying (EnrichedFunctor.comp SSet
    (CoherentNerve.ofOrderFunctor _) PresentableFamily.subcategory.{w, u}.inclusion)).map
      (CoherentNerve.edgePath _ _
        ((CoherentNerve.up.{u} 1).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).le))).app _ _ = _
  rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_ofOrderFunctor_map_edgePath]
  funext j
  refine Eq.trans (congrArg (fun t => T.map t x) (Subsingleton.elim _ (𝟙 (op ⦋0⦌)))) ?_
  exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id T (op ⦋0⦌)) x

/-- If the unit of an algebra is equivalent to an object `x` of `T`, then `T` is equivalent to the
value of the diagram at `{*, 1}` and the functor of the map from `{*}` takes an object to the
image of `x`, up to an invertible edge. -/
theorem exists_unitValue
    (A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌)
    (h : SSet.VertexIso _ (objectOperation hT x) ((algebraUnit proj.{w, u}).app (op ⦋0⦌) A)) :
    ∃ (ψ : T ⟶
        (CatInfty.obj ((diagram (algebraSection proj A)).app (op ⦋0⦌) ⟨NFin.pt 1⟩)).obj)
      (v : (CatInfty.obj
        ((diagram (algebraSection proj A)).app (op ⦋0⦌) ⟨NFin.pt 0⟩)).obj _⦋0⦌),
      IsEquivalence ψ ∧ ∃ e : Edge
        ((diagramFunctor (algebraSection proj A) (NFin.fold.{u} 0)).app _ v) (ψ.app _ x),
        IsInvertibleEdge e := by
  have := innerFibration_proj.{w, u}
  have : Quasicategory (nullaryOperations proj.{w, u} : SSet.{u + 1}) :=
    quasicategory_fibre ((ihom (Δ[1] : SSet.{u + 1})).map proj.{w, u}) _
  obtain ⟨m⟩ := h
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m.hom
  have hinv : IsInvertibleEdge ε := by
    have : (nullaryOperations proj.{w, u} : SSet.{u + 1}).IsInvertibleEdge ε.edge := by
      rw [isInvertibleEdge_iff_isIso_homMk, hε]
      exact ⟨m.inv, m.hom_inv_id, m.inv_hom_id⟩
    exact (isInvertibleEdge_iff_edge ε).2 this
  let G : PrLTensor.{w, u} ⟶ CatInfty.{u} := inclusion ≫ CatInftyTimes.product
  let eη := (Edge.mk' (objectEdge hT x)).map G
  let eA : Edge ((diagram (algebraSection proj A)).app (op ⦋0⦌) ⟨NFin.pt 0⟩)
      ((diagram (algebraSection proj A)).app (op ⦋0⦌) ⟨NFin.pt 1⟩) :=
    (Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj NFin.{u}) (ULift.up (NFin.fold.{u} 0).edge)
      (congrArg ULift.up (NFin.fold.{u} 0).src_eq)
      (congrArg ULift.up (NFin.fold.{u} 0).tgt_eq)).map (diagram (algebraSection proj A))
  obtain ⟨c₀, c₁, hc₀, hc₁, hnat⟩ := exists_square_functors G
    (hε := hinv.map (nullaryOperations proj.{w, u}).ι) eη eA
    (by
      refine congrArg (G.app _) ?_
      rw [show ((nullaryOperations proj.{w, u}).ι.app (op ⦋0⦌) (objectOperation hT x)) =
        homVertexEquiv _ _ (SSet.yonedaEquiv.symm (objectEdge hT x)) from rfl, Equiv.symm_apply_apply,
        intervalEdge_zero_one]
      exact ((SSet.yonedaEquiv (X := PrLTensor.{w, u})).apply_symm_apply (objectEdge hT x)).symm)
    (by
      refine congrArg (G.app _) ?_
      rw [show ((nullaryOperations proj.{w, u}).ι.app (op ⦋0⦌)
          ((algebraUnit proj.{w, u}).app (op ⦋0⦌) A)) =
        ((MonoidalClosed.pre unitArrow).app _).app _ A.1 from rfl,
        show A.1 = homVertexEquiv _ _ (algebraSection proj A) from
          ((homVertexEquiv _ _).apply_symm_apply _).symm,
        pre_app_vertex, Equiv.symm_apply_apply, intervalEdge_zero_one]
      refine congrArg ((algebraSection proj A).app _) ?_
      exact (ComposableArrows.ext₁ rfl rfl rfl : NFin.ofULift.{u}.app (op ⦋1⦌)
        ⟨(NFin.fold.{u} 0).edge⟩ = (NFin.fold.{u + 1} 0).edge).trans
          ((SSet.yonedaEquiv (X := NFin.{u + 1})).apply_symm_apply (NFin.fold.{u + 1} 0).edge).symm)
  obtain ⟨ψ₀, v₀, hψ₀, hv₀⟩ := exists_isEquivalence_functor_objectEdge hT x eη rfl
  have hψ := IsEquivalence.comp hψ₀ (isEquivalence_functor hc₁)
  have : Quasicategory
      (CatInfty.obj ((diagram (algebraSection proj A)).app (op ⦋0⦌) ⟨NFin.pt 1⟩)).obj :=
    (CatInfty.obj _).property
  have he := exists_edge_of_square hnat hv₀
  exact ⟨ψ₀ ≫ (CatInfty.functor c₁).hom, (CatInfty.functor c₀).hom.app _ v₀, hψ, he⟩

end PrLTensor

end InfinityCat
