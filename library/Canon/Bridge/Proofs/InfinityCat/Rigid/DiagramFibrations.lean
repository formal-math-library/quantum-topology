import Canon.Bridge.Proofs.InfinityCat.FibrewiseInd.StraightenedFamily
import Canon.Bridge.Proofs.InfinityCat.Rigid.SliceTransport
import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Straightening.InvertibleEdgeOver

/-!
# The fibrations of a diagram of functors

A functor `F` from `S ⊗ K` to `CatInfty` is a diagram of the shape `K` of functors on `S`.  Its
straightening gives coCartesian fibrations over `S`, one for each vertex of `K`, and maps between
them along the edges of `K`, with fibres the values of `F`.

## Main definitions and results

* `InfinityCat.DiagramFibrations`: the fibrations of a diagram, with their maps and fibres.
* `InfinityCat.DiagramFibrations.isEquivalenceOver_map`: a map with invertible values is an
  equivalence over `S`.
* `InfinityCat.exists_diagramFibrations`: every coCartesian fibration is classified by a functor,
  and every diagram has fibrations that are the given one where it restricts to that functor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
open InfinityFoundations CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {S K : SSet.{u}}

/-- The coCartesian fibrations over `S` of a diagram `F` of the shape `K` of functors on `S`: one
for each vertex, maps over `S` along the edges that compose along the triangles, and equivalences
of the values of `F` with the fibres under which `F` gives the transports and the maps of
fibres. -/
structure DiagramFibrations (F : SSet.uliftFunctor.{u + 1, u}.obj (S ⊗ K) ⟶ CatInfty.{u}) where
  /-- The total spaces. -/
  total (k : K _⦋0⦌) : SSet.{u}
  /-- The fibrations. -/
  proj (k : K _⦋0⦌) : total k ⟶ S
  isCoCartesianFibration (k : K _⦋0⦌) : IsCoCartesianFibration (proj k)
  /-- The map along an edge. -/
  map {k l : K _⦋0⦌} (a : Edge k l) : total k ⟶ total l
  map_proj {k l : K _⦋0⦌} (a : Edge k l) : map a ≫ proj l = proj k
  map_preserves {k l : K _⦋0⦌} (a : Edge k l) (e : (total k) _⦋1⦌) :
    IsCoCartesianEdge (proj k) e → IsCoCartesianEdge (proj l) ((map a).app _ e)
  /-- The values of the diagram are the fibres. -/
  value (s : S _⦋0⦌) (k : K _⦋0⦌) :
    (CatInfty.obj (F.app _ (ULift.up ((productSlice S k).app _ s)))).obj ⟶
      (fibre (proj k) s : SSet.{u})
  isEquivalence_value (s : S _⦋0⦌) (k : K _⦋0⦌) : IsEquivalence (value s k)
  /-- The diagram gives the transports of the fibrations. -/
  natEquiv_edge (k : K _⦋0⦌) {s t : S _⦋0⦌} (e : Edge s t)
    (P : (fibre (proj k) s : SSet.{u}) ⟶ (fibre (proj k) t : SSet.{u})) :
    IsAssociatedFunctor (proj k) e P → NatEquiv (value s k ≫ P)
      ((CatInfty.functor ((liftedEdge (e.map (productSlice S k))).map F)).hom ≫ value t k)
  /-- The diagram gives the maps of fibres. -/
  natEquiv_map (s : S _⦋0⦌) {k l : K _⦋0⦌} (a : Edge k l) :
    NatEquiv (value s k ≫ fibreMap (map a) (map_proj a) s)
      ((CatInfty.functor ((liftedEdge (productSliceEdge s a)).map F)).hom ≫ value s l)
  /-- The maps compose along triangles. -/
  map_comp {k l m : K _⦋0⦌} {a : Edge k l} {b : Edge l m} {c : Edge k m}
    (σ : Edge.CompStruct a b c) : AreNaturallyEquivalentOver (proj m) (map a ≫ map b) (map c)

variable {F : SSet.uliftFunctor.{u + 1, u}.obj (S ⊗ K) ⟶ CatInfty.{u}}

/-- A map along an edge with invertible values of the diagram is an equivalence over `S`. -/
theorem DiagramFibrations.isEquivalenceOver_map [Quasicategory S] (D : DiagramFibrations F)
    {k l : K _⦋0⦌} (a : Edge k l)
    (h : ∀ s, IsEquivalence (CatInfty.functor ((liftedEdge (productSliceEdge s a)).map F)).hom) :
    IsEquivalenceOver (D.proj k) (D.proj l) (D.map a) := by
  refine isEquivalenceOver_of_fibreMap (D.isCoCartesianFibration l) (D.isCoCartesianFibration k)
    (D.map_proj a) (D.map_preserves a) fun s => ?_
  have := (D.isCoCartesianFibration k).1
  have := (D.isCoCartesianFibration l).1
  have := (D.isEquivalence_value s k).1
  have := quasicategory_fibre (D.proj l) s
  exact (D.isEquivalence_value s k).of_comp_left
    (((h s).comp (D.isEquivalence_value s l)).of_areNaturallyEquivalent
      (areNaturallyEquivalent_of_natEquiv (natEquiv_symm (D.natEquiv_map s a))))

/-- The fibrations of a diagram from a coCartesian fibration over `S ⊗ K` whose transports are
given by it, with chosen restrictions to the slices. -/
def DiagramFibrations.ofTransports [Quasicategory S] {Y : SSet.{u}} {r : Y ⟶ S ⊗ K}
    (hr : IsCoCartesianFibration r) {W : K _⦋0⦌ → SSet.{u}} {ι : ∀ k, W k ⟶ Y}
    {q : ∀ k, W k ⟶ S} (sq : ∀ k, IsPullback (ι k) (q k) r (productSlice S k))
    (α : ∀ x : (S ⊗ K : SSet.{u}) _⦋0⦌,
      (CatInfty.obj (F.app _ (ULift.up x))).obj ⟶ (fibre r x : SSet.{u}))
    (hα : ∀ x, IsEquivalence (α x))
    (hαe : ∀ (x y : (S ⊗ K : SSet.{u}) _⦋0⦌) (a : Edge x y),
      (∃ P, IsAssociatedFunctor r a P) ∧
        ∀ P, IsAssociatedFunctor r a P → NatEquiv (α x ≫ P)
          ((CatInfty.functor ((liftedEdge a).map F)).hom ≫ α y)) :
    DiagramFibrations F where
  total := W
  proj := q
  isCoCartesianFibration k := hr.of_isPullback (sq k)
  map {k l} a := (exists_sliceTransport hr (sq k) (sq l) a).choose
  map_proj {k l} a := (exists_sliceTransport hr (sq k) (sq l) a).choose_spec.1.comp_eq
  map_preserves {k l} a := (exists_sliceTransport hr (sq k) (sq l) a).choose_spec.2
  value s k := α _ ≫ (fibreIsoOfIsPullback (sq k) s).inv
  isEquivalence_value s k := by
    have := hr.1
    have := (hr.of_isPullback (sq k)).1
    exact (hα _).comp (isEquivalence_of_isIso_map _)
  natEquiv_edge k {s t} e P hP := by
    obtain ⟨⟨P', hP'⟩, hα'⟩ := hαe _ _ (e.map (productSlice S k))
    have hk := hr.of_isPullback (sq k)
    have := hk.1
    obtain ⟨T, hT, hT₀, hT₁⟩ := hP'.of_isPullback (sq k) e
    have huniq := Straightening.natEquiv_comp_of_transformation hk hP hT (β := 𝟙 _)
      (hT₀.trans (Category.id_comp _).symm) hT₁
    rw [Category.id_comp] at huniq
    refine natEquiv_trans (natEquiv_comp_left _ huniq) ?_
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      natEquiv_comp_right (hα' P' hP') (fibreIsoOfIsPullback (sq k) t).inv
  natEquiv_map s {k l} a := by
    obtain ⟨⟨P, hP⟩, hα'⟩ := hαe _ _ (productSliceEdge s a)
    have h₁ := natEquiv_comp_left (α _ ≫ (fibreIsoOfIsPullback (sq k) s).inv) (natEquiv_comp_right
      (natEquiv_sliceTransport_fibre hr (sq k) (sq l)
        (exists_sliceTransport hr (sq k) (sq l) a).choose_spec.1 s P hP)
      (fibreIsoOfIsPullback (sq l) s).inv)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h₁
    have h₂ := natEquiv_comp_right (hα' P hP) (fibreIsoOfIsPullback (sq l) s).inv
    simp only [Category.assoc] at h₂ ⊢
    exact natEquiv_trans (natEquiv_symm h₁) h₂
  map_comp {k l m a b c} σ := areNaturallyEquivalentOver_sliceTransport_comp hr (sq m) σ
    (exists_sliceTransport hr (sq k) (sq l) a).choose_spec.1
    (exists_sliceTransport hr (sq l) (sq m) b).choose_spec.1
    (exists_sliceTransport hr (sq k) (sq m) c).choose_spec.1

/-- **Every coCartesian fibration is classified by a functor, and a diagram of functors has
fibrations that are equivalent to the given one at each vertex where it restricts to that
functor.** -/
theorem exists_diagramFibrations [Quasicategory S] {X : SSet.{u}} {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) :
    ∃ F₀ : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u},
      (∃ α : ∀ s : S _⦋0⦌, (CatInfty.obj (F₀.app _ (ULift.up s))).obj ⟶ (fibre p s : SSet.{u}),
        (∀ s, IsEquivalence (α s)) ∧
        ∀ (s t : S _⦋0⦌) (a : Edge s t) (P : (fibre p s : SSet.{u}) ⟶ fibre p t),
          IsAssociatedFunctor p a P →
            NatEquiv (α s ≫ P) ((CatInfty.functor ((liftedEdge a).map F₀)).hom ≫ α t)) ∧
      ∀ (K : SSet.{u}) (F : SSet.uliftFunctor.{u + 1, u}.obj (S ⊗ K) ⟶ CatInfty.{u}),
        ∃ D : DiagramFibrations F, ∀ k₀ : K _⦋0⦌,
          NatEquiv (SSet.uliftFunctor.{u + 1, u}.map (productSlice S k₀) ≫ F) F₀ →
          ∃ e : X ⟶ D.total k₀, IsEquivalenceOver p (D.proj k₀) e := by
  obtain ⟨E, hE, hnat, -, hdata⟩ := exists_coCartesianStraightening_proved.{u}
  have := InfinityCat.Straightening.quasicategory_catInfty.{u}
  have := Straightening.quasicategory_coCartesianFibrationCategory S
  let v : (coCartesianFibrationCategory S) _⦋0⦌ :=
    (CoherentNerve.ofNerve (coCartesianSubcategory S).Obj).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (⟨Over.mk p, hp⟩ : (coCartesianSubcategory S).Obj))
  obtain ⟨f, i₀, hi₀⟩ := (hE S).exists_invertible_edge v
  obtain ⟨F₀, rfl⟩ : ∃ F₀, SSet.unitHomEquiv _ (MonoidalClosed.curry' F₀) = f :=
    ⟨MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm f), by
      rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]⟩
  obtain ⟨I⟩ := hi₀
  let j : Edge ((E S).app _ (SSet.unitHomEquiv _ (MonoidalClosed.curry' F₀))) v :=
    Edge.mk I.inv.edge (I.inv.src_eq.trans i₀.tgt_eq) (I.inv.tgt_eq.trans i₀.src_eq)
  obtain ⟨α, hα, hαe⟩ := hdata S F₀ v j
    ⟨({ inv := Edge.mk' i₀.edge, homInvId := I.invHomId, invHomId := I.homInvId } :
      I.inv.InvStruct).ofEq rfl⟩
  refine ⟨F₀, ⟨α, hα, fun s t a => (hαe s t a).2⟩, fun K F => ?_⟩
  let w : (coCartesianFibrationCategory (S ⊗ K : SSet.{u})) _⦋0⦌ :=
    (E _).app _ (diagramVertex F)
  have hw : IsCoCartesianFibration (coCartesianFibrationCategory.toOver w).hom :=
    (show (coCartesianSubcategory (S ⊗ K : SSet.{u})).Obj from EnrichedFunctor.obj w ⟨⟨0⟩⟩).2
  have := Straightening.quasicategory_coCartesianFibrationCategory (S ⊗ K : SSet.{u})
  obtain ⟨β, hβ, hβe⟩ := hdata _ F w (Edge.id w) ⟨(Edge.InvStruct.invStructId w).ofEq rfl⟩
  refine ⟨DiagramFibrations.ofTransports hw
    (fun k => isPullback_fibreProduct (productSlice S k) (coCartesianFibrationCategory.toOver w))
    β hβ hβe, fun k₀ hF => ?_⟩
  -- the given fibration is equivalent to the restriction of the family
  obtain ⟨m₀⟩ := SSet.nonempty_hoIso_of_edge i₀
    ⟨Edge.mk I.inv.edge (I.inv.src_eq.trans i₀.tgt_eq) (I.inv.tgt_eq.trans i₀.src_eq),
      Edge.mk I.inv.edge (I.inv.src_eq.trans i₀.tgt_eq) (I.inv.tgt_eq.trans i₀.src_eq),
      ⟨I.homInvId.ofEq rfl rfl (congrArg ((coCartesianFibrationCategory S).σ 0) i₀.src_eq)⟩,
      ⟨I.invHomId.ofEq rfl rfl (congrArg ((coCartesianFibrationCategory S).σ 0) i₀.tgt_eq)⟩⟩
  obtain ⟨m₁⟩ := nonempty_hoIso_map (E S) (a := diagramVertex F₀) (natEquiv_symm hF)
  obtain ⟨m₂⟩ := SSet.nonempty_hoIso_app_of_diagramVertex
    (hnat (S ⊗ K) S (productSlice S k₀)) (diagramVertex F)
  rw [NatTrans.comp_app_apply, pre_app_diagramVertex] at m₂
  obtain ⟨i, hi⟩ := exists_isInvertibleEdge_of_iso (m₀ ≪≫ m₁ ≪≫ m₂)
  obtain ⟨φ, hφ⟩ := Straightening.exists_isEquivalenceOver i ((isInvertibleEdge_iff_edge i).1 hi)
  exact ⟨φ.left, hφ⟩

end InfinityCat
