import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.ChainVertex
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.Evaluation
import Canon.HigherCat.MoritaGammaPresentation
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison

/-!
# The value of an algebra of the first power at the whole grid

The first power of a symmetric monoidal infinity-category maps to it by evaluation at the identity
of `⟨1⟩`.  The value of a chain of algebras of the first power at the whole grid is that of the
first algebra, evaluated there.  An equivalence of two objects of an infinity-category joins them
in the objects of its classifying diagram.

## Main results

* `HigherBord.powerValue`, `HigherBord.powerValue_comp`, `HigherBord.gammaToPower_powerValue`
* `HigherBord.wholeValue_map_deltaPower`
* `InfinityCat.nonempty_edge_classifyingPoint`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open HigherCat (algAmbient initFunctor wholeValue)
open HigherCat.Bridge (chainVertex chainVertex_map)

namespace InfinityCat

variable {A C : SSet.{u}}

/-- Evaluation at a vertex of a family of maps is the restriction of the family to the vertex. -/
theorem comp_valueAtVertex (b : A _⦋0⦌) {W : SSet.{u}} (f : W ⟶ (ihom A).obj C) :
    f ≫ valueAtVertex b C = lift (SSet.const b) (𝟙 W) ≫ MonoidalClosed.uncurry f := by
  rw [valueAtVertex, evAt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_eq, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, whiskerRight_fst, lift_fst]
    exact SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  · rw [Category.assoc, whiskerRight_snd, lift_snd, ← leftUnitor_hom, Iso.inv_hom_id]

/-- The value at a vertex of the map named by a point. -/
theorem app_homVertexEquiv_symm (b : A _⦋0⦌) (w : ((ihom A).obj C) _⦋0⦌) :
    ((InfinityCat.homVertexEquiv A C).symm w).app _ b = (valueAtVertex b C).app _ w := by
  obtain ⟨F, rfl⟩ := (InfinityCat.homVertexEquiv A C).surjective w
  rw [Equiv.symm_apply_apply, evalVertex_app_homVertexEquiv]

/-- The value at a vertex of the map named by the image of a point under a curried map. -/
theorem app_homVertexEquiv_symm_curry {W : SSet.{u}} (g : A ⊗ W ⟶ C) (b : A _⦋0⦌) (c : W _⦋0⦌) :
    ((InfinityCat.homVertexEquiv A C).symm
      ((MonoidalClosed.curry g).app (op ⦋0⦌) c)).app (op ⦋0⦌) b = g.app (op ⦋0⦌) (b, c) := by
  refine (app_homVertexEquiv_symm _ _).trans ?_
  have h := comp_valueAtVertex b (MonoidalClosed.curry g)
  rw [MonoidalClosed.uncurry_curry] at h
  have e : (lift (SSet.const b) (𝟙 W)).app (op ⦋0⦌) c = (b, c) :=
    Prod.ext (InfinityCat.const_app_vertex _ _) rfl
  have e' : (lift (SSet.const b) (𝟙 W) ≫ g).app (op ⦋0⦌) c = g.app (op ⦋0⦌) (b, c) :=
    congrArg (g.app (op ⦋0⦌)) e
  have h₁ : (valueAtVertex b C).app (op ⦋0⦌) ((MonoidalClosed.curry g).app (op ⦋0⦌) c) =
      (MonoidalClosed.curry g ≫ valueAtVertex b C).app (op ⦋0⦌) c := rfl
  have h₂ : (MonoidalClosed.curry g ≫ valueAtVertex b C).app (op ⦋0⦌) c =
      (lift (SSet.const b) (𝟙 W) ≫ g).app (op ⦋0⦌) c := by rw [h]
  exact h₁.trans (h₂.trans e')

/-- The vertex of the point. -/
abbrev zeroVertex : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- Maps out of the point are determined by their value. -/
theorem hom_ext_point {f g : (Δ[0] : SSet.{u}) ⟶ C}
    (h : f.app _ zeroVertex = g.app _ zeroVertex) : f = g := by
  refine SSet.yonedaEquiv.injective ?_
  have e : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) _⦋0⦌) = zeroVertex :=
    stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  show f.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = g.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  rw [e, h]

/-- The vertices lie in the core. -/
theorem vertex_mem_core (v : C _⦋0⦌) : v ∈ (core C).obj (op ⦋0⦌) := fun θ => by
  obtain rfl : θ = SimplexCategory.σ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
  exact isInvertibleEdge_of_edge_eq (f := Edge.id v) rfl (isInvertibleEdge_id v)

variable (C) in
/-- The constant maps out of the point, on the core. -/
noncomputable def classifyingPointMap :
    (core C : SSet.{u}) ⟶ (core ((ihom Δ[0]).obj C) : SSet.{u}) :=
  coreMap (MonoidalClosed.curry (snd Δ[0] C))

/-- An object as an object of the classifying diagram. -/
noncomputable def classifyingPoint (v : C _⦋0⦌) :
    (core ((ihom Δ[0]).obj C) : SSet.{u}) _⦋0⦌ :=
  (classifyingPointMap C).app _ ⟨v, vertex_mem_core v⟩

/-- An object of the classifying diagram has its underlying object as value. -/
theorem classifyingPoint_value (v : C _⦋0⦌) :
    ((InfinityCat.homVertexEquiv Δ[0] C).symm (classifyingPoint v).1).app _ zeroVertex = v :=
  app_homVertexEquiv_symm_curry (snd Δ[0] C) zeroVertex v

/-- An object of the classifying diagram is determined by its value. -/
theorem eq_classifyingPoint (x : (core ((ihom Δ[0]).obj C) : SSet.{u}) _⦋0⦌) :
    x = classifyingPoint
      (((InfinityCat.homVertexEquiv Δ[0] C).symm x.1).app _ zeroVertex) :=
  Subtype.ext ((InfinityCat.homVertexEquiv Δ[0] C).symm.injective
    (hom_ext_point (classifyingPoint_value _).symm))

/-- An equivalence joins two objects in the classifying diagram. -/
theorem nonempty_edge_classifyingPoint {a b : C _⦋0⦌} (e : Edge a b) (he : IsInvertibleEdge e) :
    Nonempty (Edge (classifyingPoint a) (classifyingPoint b)) :=
  ⟨(Edge.mk (X := (core C : SSet.{u})) (x₀ := ⟨a, vertex_mem_core a⟩) (x₁ := ⟨b, vertex_mem_core b⟩)
    ⟨e.edge, mem_core_of_isInvertibleEdge e he⟩ (Subtype.ext e.src_eq)
    (Subtype.ext e.tgt_eq)).map (classifyingPointMap C)⟩

/-- Objects equivalent over a vertex of the base are joined in the classifying diagram of the
fibre. -/
theorem nonempty_edge_of_areNaturallyEquivalentOver {S : SSet.{u}} {q : C ⟶ S} {s : S _⦋0⦌}
    {F G : (Δ[0] : SSet.{u}) ⟶ C} (h : AreNaturallyEquivalentOver q F G)
    (a : (fibre q s : SSet.{u}) _⦋0⦌) (ha : a.1 = F.app _ zeroVertex)
    (hs : q.app _ (F.app _ zeroVertex) = s) :
    ∃ b : (fibre q s : SSet.{u}) _⦋0⦌, b.1 = G.app _ zeroVertex ∧
      Nonempty (Edge (classifyingPoint a) (classifyingPoint b)) := by
  subst hs
  obtain ⟨-, H, h₀, h₁, -, hk⟩ := h
  obtain ⟨e, he, hinv⟩ := hk zeroVertex
  have hδ : ∀ i : Fin 2, C.δ i e.1 = H.app (op ⦋0⦌)
      (zeroVertex, (Δ[1] : SSet.{u}).δ i (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := fun i => by
    rw [he]
    refine (NatTrans.naturality_apply (lift (SSet.const zeroVertex) (𝟙 Δ[1]) ≫ H)
      (SimplexCategory.δ i).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans ?_
    refine congrArg (H.app (op ⦋0⦌)) (Prod.ext ?_ rfl)
    exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  let E := (fibre q (q.app _ (F.app _ zeroVertex)) : SSet.{u})
  have hsrc : E.δ 1 e = a := by
    refine Subtype.ext ((hδ 1).trans (Eq.trans ?_ ha.symm))
    rw [← h₀]
    exact congrArg (H.app (op ⦋0⦌)) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by
      obtain rfl := Fin.fin_one_eq_zero i
      rfl))
  refine ⟨E.δ 0 e, (hδ 0).trans ?_, hsrc ▸ nonempty_edge_classifyingPoint (Edge.mk' e) hinv⟩
  rw [← h₁]
  exact congrArg (H.app (op ⦋0⦌)) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by
      obtain rfl := Fin.fin_one_eq_zero i
      rfl))

end InfinityCat

namespace HigherBord

open InfinityCat InfinityCat.Rectification

variable {n : ℕ} {V : SSet.{u}}

/-- The identity of `⟨1⟩` among the pointed maps out of it. -/
abbrev unitArrow : (gammaUnder.{u}.obj (op (1 : ℕ))) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ))))

/-- The value of a simplex of the first power at the identity of `⟨1⟩`. -/
noncomputable def powerValue (q : V ⟶ NFin.{u}) (n : ℕ) :
    (deltaPower q n (1 : ℕ) : SSet.{u}) ⟶ V :=
  ((deltaPower q n (1 : ℕ)).ι ≫ fst _ _) ≫ valueAtVertex unitArrow V

variable {q : V ⟶ NFin.{u}}

/-- The value at the identity lies over the cells of the grid. -/
theorem powerValue_comp (hq : IsCoCartesianFibration q) :
    powerValue q n ≫ q = deltaPower.proj q n (1 : ℕ) ≫ NDelta.cut.{u} n := by
  let x₀ := Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))
  have hF : Functor.prod' ((Functor.const (DeltaN.{u} n)ᵒᵖ).obj x₀) (𝟭 _) ⋙
      (Under.forget (FinPtd.ofGamma.{u}.obj (1 : ℕ))).prod (DeltaN.cut.{u} n) ⋙ FinPtd.smash =
        DeltaN.cut.{u} n :=
    CategoryTheory.Functor.ext (fun I => ULift.ext _ _ (one_mul _)) fun I I' f =>
      FinPtd.smash_map_one ((DeltaN.cut.{u} n).map f)
  have he : lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 (NDelta.{u} n)) ≫ gammaBase.{u} n (1 : ℕ) =
      NDelta.cut.{u} n :=
    (lift_const_nerveProd_comp (B := (DeltaN.{u} n)ᵒᵖ) _ _).trans (congrArg nerveMap hF)
  have sq : IsPullback (pullback.fst q (NDelta.cut.{u} n)) (pullback.snd q (NDelta.cut.{u} n)) q
      (lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 (NDelta.{u} n)) ≫ gammaBase.{u} n (1 : ℕ)) := by
    rw [he]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨e, hp, hv, -⟩ := hq.exists_evaluation_trivialFibration
    (P := Under (FinPtd.ofGamma.{u}.obj (1 : ℕ))) (g := gammaBase.{u} n (1 : ℕ))
    Under.mkIdInitial sq
  let e' : (deltaPower q n (1 : ℕ) : SSet.{u}) ⟶ pullback q (NDelta.cut.{u} n) := e
  have hp' : e' ≫ pullback.snd q (NDelta.cut.{u} n) = deltaPower.proj q n (1 : ℕ) := hp
  have hv' : e' ≫ pullback.fst q (NDelta.cut.{u} n) = lift (SSet.const unitArrow) (𝟙 _) ≫
    MonoidalClosed.uncurry ((deltaPower q n (1 : ℕ)).ι ≫ fst _ _) := hv
  rw [powerValue, comp_valueAtVertex, ← hv', Category.assoc, pullback.condition,
    ← Category.assoc, hp']

/-- The value at the identity of the section given by slice sections is their value. -/
theorem gammaToPower_powerValue :
    (gammaToPower q n).app (1 : ℕ) ≫ powerValue q n =
      alongToTotal q ((gammaIndex.{u} n).obj (1 : ℕ)) := by
  let m : HigherCat.SegalGamma := (1 : ℕ)
  let x₀ := Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m))
  have hG : (gammaIndex.{u} n).obj m = Functor.prod' ((Functor.const (DeltaN.{u} n)ᵒᵖ).obj x₀)
      (𝟭 _) ⋙ (Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} n) ⋙ FinPtd.smash :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun a b g => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      show FinPtd.smash.map (Prod.mkHom (FinPtd.ofGamma.{u}.map (𝟙 m))
          ((DeltaN.cut.{u} n).map g)) =
        FinPtd.smash.map (Prod.mkHom (𝟙 (FinPtd.ofGamma.{u}.obj m)) ((DeltaN.cut.{u} n).map g))
      exact congrArg FinPtd.smash.map (Prod.ext (FinPtd.ofGamma.{u}.map_id m) rfl)
  refine Eq.trans ?_ (alongToSections_comp_evaluation (e := powerValue q n) (t := 𝟙 V)
    (gammaArrow n m) hG (fun a => FinPtd.smash.map_id _)
    ((Category.comp_id _).trans (comp_valueAtVertex unitArrow _)))
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

/-- The value of a chain of maps into the first power at the whole grid. -/
theorem wholeValue_map_deltaPower {K : Fin (n + 1) → SimplexCategory}
    (w : (((algAmbient n).obj (deltaPower q n (1 : ℕ) : SSet.{u})).obj (op K)) _⦋0⦌) :
    wholeValue (V := V) (K := K)
        ((((algAmbient n).map (deltaPower q n (1 : ℕ)).ι).app (op K)).app (op ⦋0⦌) w) =
      (chainVertex w 0 ≫ powerValue q n).app (op ⦋0⦌)
        (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} ((initFunctor n).obj K))))) :
          (NDelta.over.{u} ((initFunctor n).obj K)) _⦋0⦌) := by
  let z := (((algAmbient n).map (deltaPower q n (1 : ℕ)).ι).app (op K)).app (op ⦋0⦌) w
  have h : (InfinityCat.homVertexEquiv (NDelta.over.{u} ((initFunctor n).obj K)) _).symm
      (((InfinityCat.homVertexEquiv (stdSimplex.{u}.obj (K (Fin.last n))) _).symm z).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = chainVertex w 0 ≫ (deltaPower q n (1 : ℕ)).ι :=
    (congrArg (InfinityCat.homVertexEquiv _ _).symm (app_homVertexEquiv_symm _ z)).trans
      (chainVertex_map _ w 0)
  unfold wholeValue
  refine (congrArg (fun 𝒜 : NDelta.over.{u} ((initFunctor n).obj K) ⟶
      (ihom (gammaUnder.{u}.obj (op (1 : ℕ)))).obj V ⊗ NDelta.{u} n =>
    ((InfinityCat.homVertexEquiv (gammaUnder.{u}.obj (op (1 : ℕ))) V).symm
      (𝒜.app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk (𝟙 _))))).1).app (op ⦋0⦌) unitArrow) h).trans ?_
  exact app_homVertexEquiv_symm _ _

end HigherBord
