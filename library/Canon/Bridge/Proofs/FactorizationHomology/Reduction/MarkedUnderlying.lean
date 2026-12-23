/-
The marked surfaces with their covering embeddings and the underlying ∞-category of `Mkd2Op`.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve
import Canon.Bridge.Proofs.FactorizationHomology.Nerve.UnderTriangle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CoveringSimplices
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSingles
import Canon.Lemmas.InfinityCat.OperadicNerveMapCells

/-!
# The underlying ∞-category of the marked surfaces

The part of `Mkd2Op` over the one-point set is the underlying ∞-category of the operadic nerve of
the marked surfaces with the embeddings that hit every mark.

* `FactorizationHomology.Bridge.markedInclusion`: the forgetful functor of these embeddings.
* `coveredToMarked`: the map of underlying ∞-categories, an isomorphism
  (`isIso_coveredToMarked`).
* `coveredToMarked_underTriangle`: its values at paths.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

/-- The embeddings that hit every mark among all the embeddings of marked surfaces. -/
abbrev markedInclusion : CoveredSurface.{w + 1} ⥤ MarkedPointSurface.{w + 1} where
  obj X := X.marked
  map f := f.1

theorem continuous_markedInclusion_map (X Y : CoveredSurface.{w + 1}) :
    Continuous fun f : X ⟶ Y => markedInclusion.map f :=
  continuous_induced_dom

theorem injective_coveredForget_map :
    ∀ ⦃X Y : CoveredSurface.{w + 1}⦄ (f : X ⟶ Y),
      Function.Injective (CoveredSurface.forget.map f) :=
  fun {_ _} f => injective_markedForget_map f.1

/-- The map of operadic nerves of the embeddings that hit every mark. -/
abbrev coveredNerveMap :
    OperadicNerve CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp ⟶
      OperadicNerve MarkedPointSurface.forget.{w + 1} MarkedPointSurface.continuous_comp :=
  OperadicNerve.nerveMap (U' := MarkedPointSurface.forget.{w + 1})
    (hC' := MarkedPointSurface.continuous_comp.{w + 1}) (hC := CoveredSurface.continuous_comp)
    markedInclusion continuous_markedInclusion_map

/-- The morphism of one-member families of an embedding is that of its marked surfaces. -/
theorem famFunctor_single_map {X Y : CoveredSurface.{w + 1}} (f : X ⟶ Y) :
    (famFunctor (U' := MarkedPointSurface.forget.{w + 1})
        (hC' := MarkedPointSurface.continuous_comp.{w + 1}) (hC := CoveredSurface.continuous_comp)
        markedInclusion).map
      ((Fam.single (U := CoveredSurface.forget) (hC := CoveredSurface.continuous_comp)
        injective_coveredForget_map).map f) = (coveredSingle.map f).1 := by
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- A simplex over the one-point set goes to one. -/
theorem coveredNerveMap_mem_underlying {Δ : SimplexCategoryᵒᵖ}
    {x : (OperadicNerve CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp).obj Δ}
    (hx : x ∈ (underlying (proj _ _)).obj Δ) :
    coveredNerveMap.app Δ x ∈
      (underlying (proj MarkedPointSurface.forget.{w + 1}
        MarkedPointSurface.continuous_comp)).obj Δ := by
  have h := isOver_of_mem_ofSimplex hx
  refine mem_ofSimplex_of_isOver ⟨h.card, fun a b d v t i => ?_⟩
  refine Eq.trans ?_ (h.index a b d v t i)
  change Sum.elim _ _ (mapComponent markedInclusion
    ((Fam.simplexMap ((x.map ⟨a⟩ ⟨b⟩).app d v) t).1 i)) = Sum.elim _ _ _
  rcases (Fam.simplexMap ((x.map ⟨a⟩ ⟨b⟩).app d v) t).1 i with c | ⟨j, f⟩ <;> rfl

/-- Over the one-point set the edges hit every mark. -/
theorem coveredNerveMap_mem_covering {Δ : SimplexCategoryᵒᵖ}
    (x : (underlying (proj CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp) :
      SSet.{w + 2}).obj Δ) :
    coveredNerveMap.app Δ x.1 ∈ Mkd2Op.coveringSubcomplex.obj Δ := by
  intro e
  let y := (underlying (proj CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp) :
    SSet.{w + 2}).map e.op x
  obtain ⟨⟨n, φ⟩, hn⟩ : ∃ Y : Fam CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp,
      family ((OperadicNerve _ _).δ 0 y.1) = Y := ⟨_, rfl⟩
  obtain rfl : n = 1 := by
    have h := (isOver_of_mem_ofSimplex
      (((underlying (proj _ _) : SSet.{w + 2}).δ 0 y).2)).card ⟨0⟩
    exact (congrArg Sigma.fst hn).symm.trans h
  obtain ⟨N, g, hg⟩ := exists_eq_ofNerveUnderlying_app_mk₁ injective_coveredForget_map y (φ 0) (by
    refine (vertex_family _).symm.trans (congrArg vertex (hn.trans ?_))
    exact congrArg (Sigma.mk 1) (funext fun i => congrArg φ (Subsingleton.elim i 0)))
  rw [← NatTrans.naturality_apply coveredNerveMap e.op x.1,
    show (OperadicNerve _ _).map e.op x.1 =
      edge ((Fam.single (U := CoveredSurface.forget) (hC := CoveredSurface.continuous_comp)
        injective_coveredForget_map).map g) from
      (congrArg Subtype.val hg).trans
        (ofNerveUnderlying_app_mk₁ (U := CoveredSurface.forget)
          (hC := CoveredSurface.continuous_comp) injective_coveredForget_map g)]
  refine (congrArg Mkd2Op.EdgeCovers ((nerveMap_edge continuous_markedInclusion_map _).trans
    (congrArg edge (famFunctor_single_map g)))).mpr ?_
  exact (Mkd2Op.edgeCovers_edge_iff _).2 (coveredSingle.map g).2

/-- The map of underlying ∞-categories. -/
def coveredToMarked :
    (underlying (proj CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp) :
      SSet.{w + 2}) ⟶ (underlying (Mkd2Op.{w + 1}).2 : SSet.{w + 2}) where
  app Δ := ↾fun x => ⟨⟨coveredNerveMap.app Δ x.1, coveredNerveMap_mem_covering x⟩,
    coveredNerveMap_mem_underlying x.2⟩
  naturality Δ Δ' g := by
    ext x
    refine Subtype.ext (Subtype.ext ?_)
    exact NatTrans.naturality_apply coveredNerveMap g _

/-- A vertex goes to that of its marked surface. -/
theorem coveredToMarked_vertex (X : CoveredSurface.{w + 1}) :
    coveredToMarked.app (op ⦋0⦌)
        ((ofNerveUnderlying injective_coveredForget_map).app (op ⦋0⦌) (nerveEquiv.symm X)) =
      Mkd2Op.vertex X.marked :=
  Subtype.ext (Subtype.ext rfl)

/-- A path of embeddings as one of morphisms of one-member families. -/
abbrev coveredPath {X Y Z : CoveredSurface.{w + 1}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) :
    Path (coveredSingle.map h).1 ((coveredSingle.map f).1 ≫ (coveredSingle.map g).1) :=
  ((γ.map (continuous_coveredSingle_map X Z)).map continuous_induced_dom).cast rfl
    (congrArg Subtype.val (coveredSingle.map_comp f g)).symm

/-- A triangle goes to that of the morphisms of one-member families and the path. -/
theorem coveredToMarked_underTriangle {X Y Z : CoveredSurface.{w + 1}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {h : X ⟶ Z} (γ : Path h (f ≫ g)) :
    (coveredToMarked.app (op ⦋2⦌) (underTriangle injective_coveredForget_map f g γ)).1.1 =
      OperadicNerve.triangle (coveredSingle.map f).1 (coveredSingle.map g).1 (coveredPath γ) :=
  (nerveMap_triangle continuous_markedInclusion_map _ _ _).trans
    (triangle_congr (famFunctor_single_map f) (famFunctor_single_map g)
      fun t => by exact famFunctor_single_map (γ t))

/-! ### Bijectivity -/

theorem injective_covered_famFunctor_obj :
    Function.Injective (famFunctor (U' := MarkedPointSurface.forget.{w + 1})
      (hC' := MarkedPointSurface.continuous_comp.{w + 1}) (hC := CoveredSurface.continuous_comp)
      markedInclusion).obj := by
  rintro ⟨n, φ⟩ ⟨n', φ'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  exact congrArg (Sigma.mk n) (funext fun i =>
    congrArg CoveredSurface.mk (congrFun (eq_of_heq h) i))

theorem injective_covered_famFunctor_map
    (A B : Fam (markedInclusion.{w} ⋙ MarkedPointSurface.forget.{w + 1})
      CoveredSurface.continuous_comp) :
    Function.Injective fun F : A ⟶ B =>
      (famFunctor (hC' := MarkedPointSurface.continuous_comp.{w + 1}) markedInclusion).map F := by
  refine fun F G h => Subtype.ext (funext fun i => ?_)
  have hi := congrFun (congrArg Subtype.val h) i
  change mapComponent (hC' := MarkedPointSurface.continuous_comp.{w + 1})
    markedInclusion (F.1 i) = mapComponent (hC' := MarkedPointSurface.continuous_comp.{w + 1})
      markedInclusion (G.1 i) at hi
  revert hi
  rcases F.1 i with a | ⟨a, f⟩ <;> rcases G.1 i with b | ⟨b, g⟩ <;> intro hi
  · rfl
  · exact absurd hi (by simp [mapComponent])
  · exact absurd hi (by simp [mapComponent])
  · obtain ⟨rfl, he⟩ := Sigma.mk.inj (Sum.inr.inj hi)
    rw [show f = g from Subtype.ext (eq_of_heq he)]

theorem injective_covered_simplices
    (A B : Fam (markedInclusion.{w} ⋙ MarkedPointSurface.forget.{w + 1})
      CoveredSurface.continuous_comp) (L : SimplexCategoryᵒᵖ) :
    Function.Injective ((TopCat.toSSet.map (TopCat.ofHom
      ⟨_, continuous_famFunctor_map (hC' := MarkedPointSurface.continuous_comp.{w + 1})
        markedInclusion continuous_markedInclusion_map A B⟩)).app L) := by
  intro x y h
  refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun t => ?_)
  exact injective_covered_famFunctor_map A B
    (congrArg (fun z => TopCat.toSSetObjEquiv _ L z t) h)

/-- A marked family of a simplex of morphisms between one-member families keeping the member
and hitting the marks comes from the embeddings that hit every mark. -/
theorem exists_covered_simplex {X Y : MarkedPointSurface.{w + 1}} {L : SimplexCategoryᵒᵖ}
    (g : (SimplicialCategory.sHom
      (Fam.singleObj MarkedPointSurface.forget MarkedPointSurface.continuous_comp X)
      (Fam.singleObj MarkedPointSurface.forget MarkedPointSurface.continuous_comp Y)).obj L)
    (hi : ∀ t, Fam.Hom.index (Fam.simplexMap g t) (0 : Fin 1) = some (0 : Fin 1))
    (hc : ∀ t, CoversMarks (Fam.simplexMap g t)) :
    ∃ f, (TopCat.toSSet.map (TopCat.ofHom
      ⟨_, continuous_famFunctor_map (hC' := MarkedPointSurface.continuous_comp.{w + 1})
        markedInclusion continuous_markedInclusion_map
        (Fam.singleObj (markedInclusion.{w} ⋙ MarkedPointSurface.forget.{w + 1})
          CoveredSurface.continuous_comp ⟨X⟩)
        (Fam.singleObj (markedInclusion.{w} ⋙ MarkedPointSurface.forget.{w + 1})
          CoveredSurface.continuous_comp ⟨Y⟩)⟩)).app L f =
      g := by
  obtain ⟨f, hf⟩ := exists_single_map_eq MarkedPointSurface.forget
    (fun {_ _} f => injective_markedForget_map f) g hi
  let φ : C(stdSimplex ℝ (Fin (L.unop.len + 1)), X ⟶ Y) := Objects.simplexMap f
  have hφ : ∀ t, Fam.simplexMap g t =
      OperadicNerve.singleHom MarkedPointSurface.forget
        (fun {_ _} f => injective_markedForget_map f) (φ t) := fun t => by
    rw [← hf]
    rfl
  have hcov : ∀ t, ∀ q ∈ Y.marks, q ∈ Set.range (MarkedPointSurface.forget.map (φ t)) :=
      fun t => by
    refine (CoveredSurface.coversMarks_singleHom_iff (φ t)).1 ?_
    refine (congrArg CoversMarks ?_).mp (hc t)
    refine (hφ t).trans (Subtype.ext (funext fun i => ?_))
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  let ψ : C(stdSimplex ℝ (Fin (L.unop.len + 1)),
      (⟨X⟩ : CoveredSurface.{w + 1}) ⟶ ⟨Y⟩) :=
    ⟨fun t => ⟨φ t, hcov t⟩,
      (Topology.IsInducing.induced (Subtype.val :
        {g : X ⟶ Y // ∀ q ∈ Y.marks, q ∈ Set.range (MarkedPointSurface.forget.map g)} →
          (X ⟶ Y))).continuous_iff.2 φ.continuous⟩
  refine ⟨(TopCat.toSSetObjEquiv _ L).symm ⟨fun t =>
    (Fam.single (U := markedInclusion.{w} ⋙ MarkedPointSurface.forget.{w + 1})
      (hC := CoveredSurface.continuous_comp) injective_coveredForget_map).map (ψ t),
    (continuous_single_map injective_coveredForget_map _ _).comp ψ.continuous⟩, ?_⟩
  refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun t => ?_)
  refine Eq.trans ?_ (hφ t).symm
  change (famFunctor markedInclusion).map _ = _
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem coversMarks_castHom {X X' Y Y' : Families.{w + 1}} (eX : X = X') (eY : Y = Y')
    {L : SimplexCategoryᵒᵖ} (g : (SimplicialCategory.sHom X Y).obj L)
    (t : stdSimplex ℝ (Fin (L.unop.len + 1))) (h : CoversMarks (Fam.simplexMap g t)) :
    CoversMarks (Fam.simplexMap (SSet.coneSlice.castHom eX eY g) t) := by
  subst eX eY
  exact h

theorem index_castHom {X X' Y Y' : Families.{w + 1}} (eX : X = X') (eY : Y = Y') (hX : X'.1 = 1)
    {L : SimplexCategoryᵒᵖ} (g : (SimplicialCategory.sHom X Y).obj L)
    (t : stdSimplex ℝ (Fin (L.unop.len + 1)))
    (hg : ∀ (i : Fin X.1) (hX : X.1 = 1) (hY : Y.1 = 1),
      Fam.Hom.index (Fam.simplexMap g t) i = some (Fin.cast (hX.trans hY.symm) i))
    (hY : Y'.1 = 1) (i : Fin X'.1) :
    Fam.Hom.index (Fam.simplexMap (SSet.coneSlice.castHom eX eY g) t) i =
      some (Fin.cast (hX.trans hY.symm) i) := by
  subst eX eY
  exact hg i hX hY

/-- Every simplex of `Mkd2Op` over the one-point set comes from the embeddings that hit every
mark. -/
theorem exists_coveredNerveMap_eq {Δ : SimplexCategoryᵒᵖ}
    (τ : (underlying (Mkd2Op.{w + 1}).2 : SSet.{w + 2}).obj Δ) :
    ∃ σ, coveredNerveMap.app Δ σ = τ.1.1 := by
  have h := isOver_of_mem_ofSimplex
    (show τ.1.1 ∈ (underlying (proj MarkedPointSurface.forget.{w + 1}
      MarkedPointSurface.continuous_comp)).obj Δ from τ.2)
  refine CoherentNerve.exists_mapOfEnriched_eq _ injective_covered_simplices τ.1.1
    (fun a => Fam.singleObj (markedInclusion.{w} ⋙ MarkedPointSurface.forget.{w + 1})
      CoveredSurface.continuous_comp
      ⟨(τ.1.1.obj ⟨⟨a⟩⟩).2 (Fin.cast (h.card ⟨a⟩).symm 0)⟩)
    (fun a => singleObj_member MarkedPointSurface.forget _ (h.card ⟨a⟩)) fun a b L p => ?_
  refine exists_covered_simplex _ (fun t => ?_) fun t => ?_
  · exact index_castHom _ _ rfl _ t (fun i _ _ => h.index _ _ L p t i) rfl 0
  · exact coversMarks_castHom _ _ _ t (coversMarks_simplexMap τ.1 _ _ L p t)

instance isIso_coveredToMarked : IsIso coveredToMarked.{w} := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  refine (isIso_iff_bijective _).2 ⟨fun x y e => Subtype.ext ?_, fun τ => ?_⟩
  · exact CoherentNerve.mapOfEnriched_app_injective _ injective_covered_famFunctor_obj
      injective_covered_simplices Δ (congrArg (fun z => z.1.1) e)
  · obtain ⟨σ, hσ⟩ := exists_coveredNerveMap_eq τ
    have hmem : coveredNerveMap.app Δ σ ∈ (underlying (proj MarkedPointSurface.forget.{w + 1}
        MarkedPointSurface.continuous_comp)).obj Δ := hσ ▸ τ.2
    have h := isOver_of_mem_ofSimplex hmem
    refine ⟨⟨σ, mem_ofSimplex_of_isOver ⟨h.card, fun a b d v t i => ?_⟩⟩,
      Subtype.ext (Subtype.ext hσ)⟩
    refine Eq.trans ?_ (h.index a b d v t i)
    change Sum.elim _ _ _ = Sum.elim _ _ (mapComponent markedInclusion
      ((Fam.simplexMap ((σ.map ⟨a⟩ ⟨b⟩).app d v) t).1 i))
    rcases (Fam.simplexMap ((σ.map ⟨a⟩ ⟨b⟩).app d v) t).1 i with c | ⟨j, f⟩ <;> rfl

end FactorizationHomology.Bridge

end
