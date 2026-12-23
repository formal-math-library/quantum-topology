import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.FirstObject
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FirstVertex.Localization
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.InfinityCat.DerivedRectification.SmallHomNerve

/-!
# Functors on the category of simplices descend to the infinity-category of infinity-categories

Let `M` be a functor from the category of simplices of a simplicial set `K` to quasicategories
that sends the operators fixing first vertices to equivalences.  As the first vertex map is the
localisation at these operators, `M` gives a map `Φ` from `K` to the infinity-category of
infinity-categories, unique up to natural equivalence.  Its value at a vertex is that of `M`, and
along an edge it is the inverse of restriction to the first vertex followed by restriction to
the last one.

## Main results

* `InfinityCat.SpanDescent.diagram`: the diagram of `M` on the nerve of its category.
* `InfinityCat.SpanDescent.exists_descent`: the descended map.
* `InfinityCat.SpanDescent.exists_values`, `InfinityCat.SpanDescent.exists_values_inverse`: its
  values at vertices and along edges.
* `InfinityCat.SpanDescent.natEquiv_restrict`, `InfinityCat.SpanDescent.natEquiv_transformation`,
  `InfinityCat.SpanDescent.natEquiv_nerve`: restriction, invariance, and the case of a nerve.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat.SpanDescent

section Edges

variable {K E : SSet.{u}}

/-- The arrow from an edge to its source in the category of simplices. -/
def toSource {x y : K _⦋0⦌} (e : Edge x y) :
    K.elementsMk (op ⦋1⦌) e.edge ⟶ K.elementsMk (op ⦋0⦌) x :=
  ⟨(SimplexCategory.δ (1 : Fin 2)).op, e.src_eq⟩

/-- The arrow from an edge to its target in the category of simplices. -/
def toTarget {x y : K _⦋0⦌} (e : Edge x y) :
    K.elementsMk (op ⦋1⦌) e.edge ⟶ K.elementsMk (op ⦋0⦌) y :=
  ⟨(SimplexCategory.δ (0 : Fin 2)).op, e.tgt_eq⟩

/-- The first vertex of an edge, as a simplex, is its source. -/
theorem firstVertex_edge {x y : K _⦋0⦌} (e : Edge x y) :
    (firstVertex K).app (op ⦋0⦌) (ComposableArrows.mk₀ (K.elementsMk (op ⦋1⦌) e.edge)) = x := by
  refine Eq.trans ?_ e.src_eq
  refine congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => K.map g.op e.edge) ?_
  ext i : 3
  fin_cases i
  rfl

/-- The first vertex map sends the arrow to the source to a degenerate edge. -/
theorem firstVertex_toSource {x y : K _⦋0⦌} (e : Edge x y) :
    (firstVertex K).app (op ⦋1⦌) (ComposableArrows.mk₁ (toSource e)) = (Edge.id x).edge := by
  refine Eq.trans ?_ (congrArg (K.σ 0) e.src_eq)
  refine Eq.trans ?_
    (K.map_comp_apply (SimplexCategory.δ (1 : Fin 2)).op (SimplexCategory.σ (0 : Fin 1)).op e.edge)
  refine congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => K.map g.op e.edge) ?_
  ext i : 3
  fin_cases i <;> rfl

/-- The first vertex map sends the arrow to the target to the edge. -/
theorem firstVertex_toTarget {x y : K _⦋0⦌} (e : Edge x y) :
    (firstVertex K).app (op ⦋1⦌) (ComposableArrows.mk₁ (toTarget e)) = e.edge := by
  refine Eq.trans ?_ (K.map_id_apply (op ⦋1⦌) e.edge)
  refine congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => K.map g.op e.edge) ?_
  ext i : 3
  fin_cases i <;> rfl

/-- The component at a vertex of a transformation from a map read along first vertices, as an
arrow out of its value at the vertex. -/
def vertexArrow {Φ : K ⟶ E} {Ψ : nerve K.Elements ⟶ E} (H : nerve K.Elements ⊗ Δ[1] ⟶ E)
    (h₀ : ι₀ ≫ H = firstVertex K ≫ Φ) (h₁ : ι₁ ≫ H = Ψ) (x : K _⦋0⦌) :
    Edge (Φ.app _ x) (Ψ.app _ (Pair.vertexElement x)) :=
  (MapEdge.component H h₀ h₁ (Pair.vertexElement x)).ofEq
    (congrArg (Φ.app _) (Pair.firstVertex_vertexElement x)) rfl

/-- An invertible transformation from a map read along first vertices has invertible arrows at
vertices, and on an edge it gives the two triangles through the element of the edge. -/
theorem exists_edges_of_transformation [Quasicategory E] {Φ : K ⟶ E} {Ψ : nerve K.Elements ⟶ E}
    (H : nerve K.Elements ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ H = firstVertex K ≫ Φ) (h₁ : ι₁ ≫ H = Ψ)
    (hH : IsInvertibleTransformation H) :
    (∀ x, IsInvertibleEdge (vertexArrow H h₀ h₁ x)) ∧ ∀ {x y : K _⦋0⦌} (e : Edge x y),
      ∃ (w : Edge (Φ.app _ x) (Ψ.app _ (ComposableArrows.mk₀ (K.elementsMk (op ⦋1⦌) e.edge))))
        (d : Edge (Φ.app _ x) (Ψ.app _ (Pair.vertexElement x)))
        (d' : Edge (Φ.app _ x) (Ψ.app _ (Pair.vertexElement y))),
        IsInvertibleEdge w ∧
        Nonempty (Edge.CompStruct w ((nerve.edgeMk (toSource e)).map Ψ) d) ∧
        Nonempty (Edge.CompStruct (Edge.id _) (vertexArrow H h₀ h₁ x) d) ∧
        Nonempty (Edge.CompStruct w ((nerve.edgeMk (toTarget e)).map Ψ) d') ∧
        Nonempty (Edge.CompStruct (e.map Φ) (vertexArrow H h₀ h₁ y) d') := by
  let m := fun z => MapEdge.component H h₀ h₁ z
  refine ⟨fun x => isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
    (hH (Pair.vertexElement x)), fun {x y} e => ?_⟩
  let z : (nerve K.Elements) _⦋0⦌ := ComposableArrows.mk₀ (K.elementsMk (op ⦋1⦌) e.edge)
  have hz : (firstVertex K ≫ Φ).app _ z = Φ.app _ x := congrArg (Φ.app _) (firstVertex_edge e)
  obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_of_homotopy H h₀ h₁ (nerve.edgeMk (toSource e))
  obtain ⟨d', ⟨s'⟩, ⟨t'⟩⟩ := exists_compStruct_of_homotopy H h₀ h₁ (nerve.edgeMk (toTarget e))
  refine ⟨(m z).ofEq hz rfl, d.ofEq hz rfl, d'.ofEq hz rfl,
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH z),
    ⟨Edge.CompStruct.mk t.simplex t.d₂ t.d₀ t.d₁⟩, ⟨Edge.CompStruct.mk s.simplex ?_ s.d₀ s.d₁⟩,
    ⟨Edge.CompStruct.mk t'.simplex t'.d₂ t'.d₀ t'.d₁⟩,
    ⟨Edge.CompStruct.mk s'.simplex ?_ s'.d₀ s'.d₁⟩⟩
  · refine s.d₂.trans ((congrArg (Φ.app _) (firstVertex_toSource e)).trans ?_)
    exact congrArg Edge.edge (Edge.map_id x Φ)
  · exact s'.d₂.trans (congrArg (Φ.app _) (firstVertex_toTarget e))

/-- A map whose composite with the first vertex map is naturally equivalent to `Ψ` has, up to
invertible edges, the values of `Ψ` on vertices, and on an edge the two arrows out of it. -/
theorem exists_edges_of_natEquiv [Quasicategory E] {Φ : K ⟶ E} {Ψ : nerve K.Elements ⟶ E}
    (h : NatEquiv (firstVertex K ≫ Φ) Ψ) :
    ∃ c : ∀ x : K _⦋0⦌, Edge (Φ.app _ x) (Ψ.app _ (Pair.vertexElement x)),
      (∀ x, IsInvertibleEdge (c x)) ∧ ∀ {x y : K _⦋0⦌} (e : Edge x y),
        ∃ (w : Edge (Φ.app _ x) (Ψ.app _ (ComposableArrows.mk₀ (K.elementsMk (op ⦋1⦌) e.edge))))
          (d : Edge (Φ.app _ x) (Ψ.app _ (Pair.vertexElement x)))
          (d' : Edge (Φ.app _ x) (Ψ.app _ (Pair.vertexElement y))),
          IsInvertibleEdge w ∧
          Nonempty (Edge.CompStruct w ((nerve.edgeMk (toSource e)).map Ψ) d) ∧
          Nonempty (Edge.CompStruct (Edge.id _) (c x) d) ∧
          Nonempty (Edge.CompStruct w ((nerve.edgeMk (toTarget e)).map Ψ) d') ∧
          Nonempty (Edge.CompStruct (e.map Φ) (c y) d') := by
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_iff_natEquiv.2 h
  exact ⟨vertexArrow H h₀ h₁, exists_edges_of_transformation H h₀ h₁ hH⟩

end Edges

section Diagram

variable {C : Type (u + 1)} [Category.{v} C]

/-- A functor to simplicial sets with quasicategories as values, as a functor to the simplicial
category of infinity-categories. -/
def catObjFunctor (M : C ⥤ SSet.{u}) (hM : ∀ x, Quasicategory (M.obj x)) : C ⥤ CatObj.{u} where
  obj x := (⟨M.obj x, hM x⟩ : SSet.QCat.{u})
  map f := M.map f
  map_id x := M.map_id x
  map_comp f g := M.map_comp f g

variable {K : SSet.{u + 1}} (M : K.Elements ⥤ SSet.{u}) (hM : ∀ x, Quasicategory (M.obj x))

/-- The diagram of a functor on the category of simplices in the infinity-category of
infinity-categories. -/
def diagram : nerve K.Elements ⟶ CatInfty.{u} :=
  DerivedRectification.nerveMapOfSmallHom.{u, u + 1} (catObjFunctor M hM) ≫
    CoherentNerve.ofNerve CatObj.{u}

/-- An arrow sent to an equivalence goes to an invertible edge of the diagram. -/
theorem isInvertibleEdge_diagram (e : (nerve K.Elements) _⦋1⦌)
    (h : IsEquivalence (M.map (e : ComposableArrows K.Elements 1).hom)) :
    CatInfty.{u}.IsInvertibleEdge ((diagram M hM).app _ e) := by
  have : Quasicategory (SimplicialNerve CatObj.{u}) := Straightening.quasicategory_catInfty
  have he := (isInvertibleEdge_iff_edge _).1
    (CatObj.isInvertibleEdge_ofNerve ((catObjFunctor M hM).map
      (e : ComposableArrows K.Elements 1).hom) h)
  refine Eq.subst (motive := SSet.IsInvertibleEdge CatInfty.{u}) ?_ he
  exact congrArg ((CoherentNerve.ofNerve CatObj.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- **A functor on simplices that inverts the operators fixing first vertices descends.** -/
theorem exists_descent
    (h : ∀ {x y : K.Elements} (f : x ⟶ y),
      f.1.unop.toOrderHom 0 = 0 → IsEquivalence (M.map f)) :
    ∃ Φ : K ⟶ CatInfty.{u}, NatEquiv (firstVertex K ≫ Φ) (diagram M hM) :=
  exists_extension (isLocalizationAt_firstVertex K) Straightening.quasicategory_catInfty _
    fun e he => isInvertibleEdge_diagram M hM e (h _ he)

/-- The functor of the edge of an arrow of the diagram is the map of `M`. -/
theorem functor_diagram_edgeMk {x y : K.Elements} (f : x ⟶ y) :
    (CatInfty.functor ((nerve.edgeMk f).map (diagram M hM))).hom = M.map f := by
  have := (CatTransfer.arrowOfEdge_edge ((nerve.edgeMk f).map (diagram M hM))).symm.trans
    (congrArg Arrow.mk (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} _ ⋙ ComposableArrows.mk₁ f ⋙ catObjFunctor M hM) ⟨0⟩ ⟨1⟩
      (Fin.zero_le (1 : Fin 2))))
  exact Arrow.mk_injective (T := CatObj.{u}) _ _ this

variable {M hM}

/-- **The values of a descended map.** At a vertex it is the value of `M`, and an edge is the
zigzag of `M` through the edge. -/
theorem exists_values {Φ : K ⟶ CatInfty.{u}}
    (hΦ : NatEquiv (firstVertex K ≫ Φ) (diagram M hM)) :
    ∃ c : ∀ x : K _⦋0⦌,
        (CatInfty.obj (Φ.app _ x)).obj ⟶ M.obj (K.elementsMk (op ⦋0⦌) x),
      (∀ x, IsEquivalence (c x)) ∧ ∀ {x y : K _⦋0⦌} (e : Edge x y),
        ∃ w : (CatInfty.obj (Φ.app _ x)).obj ⟶ M.obj (K.elementsMk (op ⦋1⦌) e.edge),
          IsEquivalence w ∧ AreNaturallyEquivalent (w ≫ M.map (toSource e)) (c x) ∧
          AreNaturallyEquivalent (w ≫ M.map (toTarget e))
            ((CatInfty.functor (e.map Φ)).hom ≫ c y) := by
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  obtain ⟨c, hc, he⟩ := exists_edges_of_natEquiv hΦ
  refine ⟨fun x => (CatInfty.functor (c x)).hom,
    fun x => CatTransfer.isEquivalence_functor (hc x), fun {x y} e => ?_⟩
  obtain ⟨w, d, d', hw, ⟨s₁⟩, ⟨s₂⟩, ⟨s₃⟩, ⟨s₄⟩⟩ := he e
  refine ⟨(CatInfty.functor w).hom, CatTransfer.isEquivalence_functor hw, ?_, ?_⟩
  · have h₁ := CatTransfer.areNaturallyEquivalent_functor_compStruct s₁
    have h₂ := CatTransfer.areNaturallyEquivalent_functor_compStruct s₂
    rw [CatTransfer.functor_edgeId, Category.id_comp] at h₂
    replace h₁ := Eq.subst (motive := fun f => AreNaturallyEquivalent _
      ((CatInfty.functor w).hom ≫ f)) (functor_diagram_edgeMk M hM (toSource e)) h₁
    exact areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_trans
      (natEquiv_symm (areNaturallyEquivalent_iff_natEquiv.1 h₁))
      (areNaturallyEquivalent_iff_natEquiv.1 h₂))
  · have h₃ := CatTransfer.areNaturallyEquivalent_functor_compStruct s₃
    have h₄ := CatTransfer.areNaturallyEquivalent_functor_compStruct s₄
    replace h₃ := Eq.subst (motive := fun f => AreNaturallyEquivalent _
      ((CatInfty.functor w).hom ≫ f)) (functor_diagram_edgeMk M hM (toTarget e)) h₃
    exact areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_trans
      (natEquiv_symm (areNaturallyEquivalent_iff_natEquiv.1 h₃))
      (areNaturallyEquivalent_iff_natEquiv.1 h₄))

/-- With a quasi-inverse of restriction to the first vertex, an edge of a descended map is that
inverse followed by restriction to the last vertex. -/
theorem exists_values_inverse {Φ : K ⟶ CatInfty.{u}}
    (hΦ : NatEquiv (firstVertex K ≫ Φ) (diagram M hM)) :
    ∃ c : ∀ x : K _⦋0⦌,
        (CatInfty.obj (Φ.app _ x)).obj ⟶ M.obj (K.elementsMk (op ⦋0⦌) x),
      (∀ x, IsEquivalence (c x)) ∧ ∀ {x y : K _⦋0⦌} (e : Edge x y)
        (s : M.obj (K.elementsMk (op ⦋0⦌) x) ⟶ M.obj (K.elementsMk (op ⦋1⦌) e.edge)),
        AreNaturallyEquivalent (M.map (toSource e) ≫ s) (𝟙 _) →
          AreNaturallyEquivalent ((CatInfty.functor (e.map Φ)).hom ≫ c y)
            (c x ≫ s ≫ M.map (toTarget e)) := by
  obtain ⟨c, hc, he⟩ := exists_values hΦ
  refine ⟨c, hc, fun {x y} e s hs => ?_⟩
  have := hM (K.elementsMk (op ⦋1⦌) e.edge)
  have := hM (K.elementsMk (op ⦋0⦌) y)
  obtain ⟨w, -, h₁, h₂⟩ := he e
  rw [areNaturallyEquivalent_iff_natEquiv] at h₁ h₂ hs ⊢
  have h₃ := natEquiv_comp_right (natEquiv_comp_left w hs) (M.map (toTarget e))
  have h₄ := natEquiv_comp_right h₁ (s ≫ M.map (toTarget e))
  simp only [Category.assoc, Category.comp_id] at h₃ h₄
  exact natEquiv_trans (natEquiv_symm h₂) (natEquiv_trans (natEquiv_symm h₃) h₄)

/-- Descended maps of one functor are naturally equivalent, and restrict along maps of simplicial
sets to descended maps. -/
theorem natEquiv_restrict {K' : SSet.{u + 1}} (f : K' ⟶ K) {Φ : K ⟶ CatInfty.{u}}
    (hΦ : NatEquiv (firstVertex K ≫ Φ) (diagram M hM)) {Φ' : K' ⟶ CatInfty.{u}}
    (hΦ' : NatEquiv (firstVertex K' ≫ Φ')
      (diagram (CategoryOfElements.map f ⋙ M) fun _ => hM _)) :
    NatEquiv Φ' (f ≫ Φ) := by
  have hd : elementsMap f ≫ diagram M hM =
      diagram (CategoryOfElements.map f ⋙ M) fun x => hM _ :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have h := natEquiv_comp_left (elementsMap f) hΦ
  rw [hd, ← Category.assoc, firstVertex_naturality, Category.assoc] at h
  exact natEquiv_of_comp (isLocalizationAt_firstVertex K') Straightening.quasicategory_catInfty
    (natEquiv_trans hΦ' (natEquiv_symm h))

/-- A transformation by equivalences does not change the descended map. -/
theorem natEquiv_transformation {M' : K.Elements ⥤ SSet.{u}}
    {hM' : ∀ x, Quasicategory (M'.obj x)} (α : M ⟶ M') (hα : ∀ x, IsEquivalence (α.app x))
    {Φ Φ' : K ⟶ CatInfty.{u}} (hΦ : NatEquiv (firstVertex K ≫ Φ) (diagram M hM))
    (hΦ' : NatEquiv (firstVertex K ≫ Φ') (diagram M' hM')) : NatEquiv Φ Φ' := by
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  refine natEquiv_of_comp (isLocalizationAt_firstVertex K) Straightening.quasicategory_catInfty
    (natEquiv_trans hΦ (natEquiv_trans ?_ (natEquiv_symm hΦ')))
  let η : catObjFunctor M hM ⟶ catObjFunctor M' hM' :=
    { app := fun x => α.app x
      naturality := fun _ _ f => α.naturality f }
  refine DerivedRectification.natEquiv_nerveMapOfSmallHom_comp
    (T := fun A B g => IsEquivalence (X := A.carrier) (Y := B.carrier) g) (fun e he => ?_) η hα
  refine Eq.subst (motive := SSet.IsInvertibleEdge CatInfty.{u}) ?_
    ((isInvertibleEdge_iff_edge _).1 (CatObj.isInvertibleEdge_ofNerve _ he))
  exact congrArg ((CoherentNerve.ofNerve CatObj.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

end Diagram

/-- Over the nerve of a category, the functor of first objects descends to the nerve. -/
theorem natEquiv_nerve {A : Type (u + 1)} [Category.{u} A] {G : A ⥤ SSet.{u}}
    {hG : ∀ a, Quasicategory (G.obj a)} {Φ : nerve A ⟶ CatInfty.{u}}
    (hΦ : NatEquiv (firstVertex (nerve A) ≫ Φ)
      (diagram (firstObject A ⋙ G) fun _ => hG _)) :
    NatEquiv Φ (nerveMap (catObjFunctor G hG) ≫ CoherentNerve.ofNerve CatObj.{u}) := by
  refine natEquiv_of_comp (isLocalizationAt_firstVertex (nerve A))
    Straightening.quasicategory_catInfty ?_
  convert hΦ using 1
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
  exact congrArg (fun t : ComposableArrows A l.unop.len =>
    (CoherentNerve.ofNerve CatObj.{u}).app l (t ⋙ catObjFunctor G hG)) (comp_firstObject c).symm

end InfinityCat.SpanDescent
