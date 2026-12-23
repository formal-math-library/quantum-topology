/-
Tests for fusion tensor cocompleteness.
-/
import Canon.HigherFusion.GappedBoundary.Fus.Sanity
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.ArrowModules
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.ColimitModels
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.LengthModel
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.OrderTensor
import Canon.InfinityCat.StronglyInitial.Sanity
import Canon.Lemmas.FurtherTheory.FusionLoops.RegularEndValue
import Canon.Lemmas.HigherCat.PointGamma
import Canon.Lemmas.HigherFusion.GappedBoundary.AdjunctionReading
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.FullDualizability
import Canon.Lemmas.HigherFusion.GappedBoundary.TriangleModel
import Canon.Lemmas.FurtherNotions.ColimitOfCategories
import Canon.Lemmas.FurtherNotions.FusionAlgebraExample.Fibonacci
import Canon.Lemmas.FurtherNotions.FusionTensor.Intervals

/-!
# Tests for fusion tensor cocompleteness

* Colimit cocones: in a category the colimits of the empty diagram are the initial objects, in an
  order the colimit of two objects is their join, a cocone with two mediating arrows is none, and a
  colimit of one diagram is none of another. Some simplicial objects have no colimit.
* Preserved colimits: in a triangle with two long edges each of the clauses (a), (b) and (c) can
  fail for the empty diagram of an edge, and the loops at the middle vertex satisfy all three. The
  clauses (b) and (c) speak about every arrow out of `y` and into `x`.
* The simplicial object of a diagram on the intervals has the faces that merge two letters and the
  degeneracies that leave one out.
* Fusion algebras: the algebra of a fusion category lies on the unit and is the monad of an arrow
  whose endomorphisms are that fusion category; its arrow is the regular module followed by an arrow
  back, and its product is a whiskered counit. That of vector spaces is the identity monad. In the
  double delooping of the integers a monad with product `-1` is told from the identity monad. That
  every fusion category has an algebra is the first clause of the theorem on boundary theories.
* Module pairs: a left module over the monad tensored with the identity of `y` and a right module at
  the unit, whatever presents the tensor product; in the group with two elements and over the monad
  with product `-1` each condition can fail.
* Bar resolutions: the term `n` is `N ⊗ Φ^{⊗ n} ⊗ M`, and the faces are the two actions and the
  products. Every arrow `f` is a module over vector spaces, resolved by the constant diagram at `f`;
  every left module over a fusion category has a resolution with the regular right module.
* Cocompleteness holds if simplicial objects in the arrows have colimits that composition preserves;
  it gives `Φ ⊠_Φ M`. In the ordered monoid of natural numbers all modules over monads of the unit
  have relative tensor products.
-/

noncomputable section

namespace HigherFusion.FusEmbedding.IsFusionAlgebra

open CategoryTheory Simplicial HigherCat HigherCat.NUpleSimplicialSpace TensorCat

/-- The point of the two-point `Γ`-object given by `true`. -/
abbrev pickTrue : (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const.{0} 3 Δ[0]) ⟶
    (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const.{0} 3 (discrete.obj Bool)) :=
  (Functor.const _).map ((Functor.const _).map (SSet.const (true : Bool)))

/-- The discrete symmetric monoidal 3-category of the group with two elements. -/
abbrev twoGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (gammaConst.{0} 3).obj (AddCommMonCat.of (ZMod 2))

/-- The number of simple objects of a module category, as a label. -/
def rankLabel {Φ : FinTensorCat.{0, 0, 1} ℂ} (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ) : ℕ :=
  rank M.carrier

end HigherFusion.FusEmbedding.IsFusionAlgebra

namespace HigherFusion.FusionTensorTests

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat FusEmbedding.IsFusionTensorCocomplete
  FusEmbedding.IsFusionAlgebra

open CategoryTheory.Limits hiding PreservesColimit

open TensorCat.TCPresentation (homSpaceArrow)

open FurtherTheory.GappedBoundary

open ArrowModules CellStrings ColimitModels LengthModel ModulePairs OrderTensor RegularModules

section Vocabulary

variable {n : ℕ} {S S' X Y : NUpleSimplicialSpace.{0} n}

/-- The restriction of a homotopy coherent map along a map of shapes. -/
abbrev restrict (i : S' ⟶ S) (φ : CoherentMap S X) : CoherentMap S' X :=
  (coherentNat.precomp i X).app (op ⦋0⦌) φ

/-- The image of a homotopy coherent map under a map of spaces. -/
abbrev image (f : X ⟶ Y) (φ : CoherentMap S X) : CoherentMap S Y :=
  (coherentNat.postcomp S f).app (op ⦋0⦌) φ

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The homotopy coherent monads in `C`. -/
abbrev MonadIn : Type := CoherentMap monadShape (C.obj (1 : ℕ))

/-- The homotopy coherent left modules over monads in `C`. -/
abbrev LeftModuleIn : Type := CoherentMap leftModuleShape (C.obj (1 : ℕ))

/-- The homotopy coherent right modules over monads in `C`. -/
abbrev RightModuleIn : Type := CoherentMap rightModuleShape (C.obj (1 : ℕ))

/-- The diagrams on the intervals in the arrows of `C` from `x` to `y`. -/
abbrev BarDiagramIn (x y : (C.obj (1 : ℕ)).Obj) : Type :=
  CoherentMap (chainShape BarIndex) ((C.obj (1 : ℕ)).homSpace x y)

end Vocabulary

/-- A cocone is a colimit cocone on itself. -/
theorem isColimitCocone_id {n : ℕ} {J X : NUpleSimplicialSpace.{0} (n + 1)}
    (c : CoherentMap J X) : IsColimitCocone (𝟙 J) c := fun q => by
  have e : (coherentHom.map (𝟭 _) rfl (𝟙 J) (𝟙 X) :
      coherentHom (𝟭 _) J X ⟶ coherentHom (𝟭 _) J X) = 𝟙 _ := by
    ext k Δ φ
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    dsimp [coherentHom.map, coherentNat.precomp, coherentNat.postcomp, coherentNat.reindex,
      CoherentFamily.precomp, CoherentFamily.postcomp, CoherentFamily.reindex]
    simp
    rfl
  rw [e, homSpaceMap_id]
  exact isDwyerKanEquivalence_id_hom _

open FurtherNotions.FunctorCategorySpace in
/-- In a category the colimit cocones on a diagram, of any shape, are its colimits in the usual
sense. -/
theorem isColimitCocone_iff_isColimit {J C : Type} [SmallCategory J] [SmallCategory C] {F : J ⥤ C}
    (t : Cocone F) :
    IsColimitCocone (functorMap (WithTerminal.incl (C := J)))
      (coherentNat.ofNatTrans (functorMap (coconeFunctor t))) ↔ Nonempty (IsColimit t) :=
  FurtherNotions.FunctorCategorySpace.isColimitCocone_iff_isColimit t

open FurtherNotions.FunctorCategorySpace BoolOrder in
/-- In a category the identity diagram has a colimit only if there is a terminal object. -/
theorem exists_isTerminal_of_isColimitOf_id {J : Type} [SmallCategory J]
    {c : CoherentMap (catSpace (WithTerminal J)) (catSpace J)}
    (h : IsColimitOf (functorMap WithTerminal.incl)
      (coherentNat.ofNatTrans (functorMap (𝟭 J))) c) : ∃ T : J, Nonempty (IsTerminal T) := by
  obtain ⟨h, hc⟩ := h
  obtain ⟨G, rfl⟩ := exists_functorMap_eq c
  rw [isColimitCocone_iff_bijective] at hc
  have e : WithTerminal.incl ⋙ G = 𝟭 J := by
    refine congrArg Cat.Hom.toFunctor (nerveFunctor.{0, 0}.map_injective
      (a₁ := (WithTerminal.incl ⋙ G).toCatHom) (a₂ := (𝟭 J : J ⥤ J).toCatHom) ?_)
    ext l y
    have e := congrArg (fun z => π₀DiscreteEquiv _ (SSet.mapπ₀
      (coherentNat.evalAt (F := catSpace J) (G := catSpace J) (op fun _ => l.unop) y) z)) h
    simp only [SSet.mapπ₀_mk, π₀DiscreteEquiv_mk] at e
    exact e
  let T : J := G.obj .star
  let s (j : J) : G.obj (.of j) ⟶ T := G.map (WithTerminal.starTerminal.from (.of j))
  have hs : ∀ {j k : J} (f : j ⟶ k), G.map (WithTerminal.incl.map f) ≫ s k = s j := fun f =>
    (G.map_comp _ _).symm.trans (congrArg G.map (WithTerminal.starTerminal.hom_ext _ _))
  let φ : 𝟭 J ≅ WithTerminal.incl ⋙ G := eqToIso e.symm
  let u (j : J) : j ⟶ T := φ.hom.app j ≫ s j
  have hu : ∀ {j k : J} (f : j ⟶ k), f ≫ u k = u j := fun {j k} f =>
    (φ.hom.naturality_assoc f (s k)).trans (congrArg (φ.hom.app j ≫ ·) (hs f))
  have hus : ∀ j, s j ≫ u T = s j := fun j =>
    (hu (s j)).trans ((cancel_epi (φ.hom.app j)).1 (hu (φ.hom.app j)))
  let α (m : T ⟶ T) : G ⟶ (Functor.const (WithTerminal J)).obj T :=
    { app := fun X => G.map (WithTerminal.starTerminal.from X) ≫ m
      naturality := fun X Y f => ((G.map_comp_assoc _ _ m).symm.trans (congrArg (G.map · ≫ m)
        (WithTerminal.starTerminal.hom_ext _ _))).trans (Category.comp_id _).symm }
  have hα : α (u T) = α (𝟙 T) := (hc T).1 (by
    ext j
    exact (hus j).trans (Category.comp_id _).symm)
  have hT : u T = 𝟙 T := by simpa [α] using congrArg (fun β => β.app .star) hα
  exact ⟨T, ⟨IsTerminal.ofUniqueHom u fun j f => by rw [← hu f, hT, Category.comp_id]⟩⟩

open FurtherNotions.FunctorCategorySpace BoolOrder in
/-- Simplicial objects need not have colimits: the opposite of the simplex category, as a simplicial
object in itself, has none. -/
theorem not_isColimitOf_simplicialObject
    (c : CoherentMap (catSpace (WithTerminal SimplexCategoryᵒᵖ)) (catSpace SimplexCategoryᵒᵖ)) :
    ¬ IsColimitOf (functorMap WithTerminal.incl)
      (coherentNat.ofNatTrans (functorMap (𝟭 SimplexCategoryᵒᵖ))) c := fun h => by
  obtain ⟨T, ⟨hT⟩⟩ := exists_isTerminal_of_isColimitOf_id h
  exact zero_ne_one (α := Fin 2) (congrArg (fun g => g.unop.toOrderHom 0)
    (hT.hom_ext (SimplexCategory.const T.unop ⦋1⦌ 0).op (SimplexCategory.const T.unop ⦋1⦌ 1).op))

/-- The set `{true, false}` as a 1-uple simplicial space. -/
abbrev boolSpace : NUpleSimplicialSpace.{0} 1 :=
  NUpleSimplicialSpace.const 1 (discrete.obj Bool)

/-- The point, the shape of the cocones on the empty diagram. -/
abbrev pointSpace : NUpleSimplicialSpace.{0} 1 :=
  NUpleSimplicialSpace.const 1 (discrete.obj PUnit)

/-- The empty shape in the point. -/
abbrev emptyIncl : NUpleSimplicialSpace.const 1 (discrete.obj PEmpty) ⟶ pointSpace :=
  (Functor.const _).map (discrete.map (↾PEmpty.elim))

/-- In a set of two elements no element is a colimit of the empty diagram. -/
theorem not_isColimitCocone_empty :
    ¬ IsColimitCocone emptyIncl (constDiagram pointSpace boolSpace true) := fun h => by
  let E₀ := NUpleSimplicialSpace.const.{0} 1 (discrete.obj PEmpty)
  have hsub : Subsingleton (coherentHom (𝟭 _) E₀ boolSpace).Obj := ⟨fun φ ψ =>
    Subtype.ext (funext fun m => funext fun σ => NatTrans.ext (funext fun Δ =>
      ConcreteCategory.hom_ext _ _ fun p => (p.1.1 : PEmpty).elim))⟩
  obtain ⟨c, -⟩ := (h false).bijective_mapπ₀.2 (SSet.π₀.mk (X := _) (cast
    (congrArg (fun t => ((coherentHom (𝟭 _) E₀ boolSpace).homSpace _ t).Obj)
      (hsub.elim _ _)) ((coherentHom (𝟭 _) E₀ boolSpace).idHom _)))
  induction c with | _ a
  let Y := coherentHom (𝟭 _) pointSpace boolSpace
  let one : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)
  let zero : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋0⦌, zeroIndex 0)
  let b : (Y.obj (op one)) _⦋0⦌ := (Y.homSpaceFst _ _ (zeroIndex 0)).app (op ⦋0⦌) a
  let f : SSet.π₀ (Y.obj (op zero)) → Bool := fun s => π₀DiscreteEquiv Bool
    (SSet.mapπ₀ (coherentNat.evalAt (F := pointSpace ⊗
        (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj zero)) (G := boolSpace) (op zero)
      ((PUnit.unit, ULift.up (Quot.mk _ (𝟙 zero))))) s)
  let g : (Y.obj (op one)) _⦋0⦌ → Bool := fun φ =>
    (coherentNat.evalAt (F := pointSpace ⊗
        (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj one)) (G := boolSpace) (op one)
      ((PUnit.unit, ULift.up (Quot.mk _ (𝟙 one))))).app (op ⦋0⦌) φ
  have hv : ∀ v : zero ⟶ one, f (SSet.π₀.mk ((Y.map v.op).app (op ⦋0⦌) b)) = g b := fun v => by
    have e := congrArg (fun t => t.app (op ⦋0⦌) b)
      (coherentNat.evalAt_map (F := pointSpace ⊗
          (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj one)) (G := boolSpace) (d := op one)
        (d' := op zero) v.op (hasConstantPaths_discrete Bool)
        ((PUnit.unit, ULift.up (Quot.mk _ (𝟙 one)))))
    refine Eq.trans ?_ e
    change (coherentNat.precomp _ _ ≫ coherentNat.evalAt (F := pointSpace ⊗
        (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj zero)) (G := boolSpace) (op zero)
      ((PUnit.unit, ULift.up (Quot.mk _ (𝟙 zero))))).app (op ⦋0⦌) b = _
    refine congrArg (fun t => (t : _ ⟶ discrete.obj Bool).app (op ⦋0⦌) b)
      ((coherentNat.precomp_evalAt _ (op zero) _).trans ?_)
    refine congrArg (coherentNat.evalAt (op zero)) (Prod.ext rfl (congrArg ULift.up ?_))
    exact congrArg (Quot.mk _) ((Category.id_comp v).trans (Category.comp_id v).symm)
  have hs := congrArg f (π₀_mk_source_homSpaceFst Y _ _ (zeroIndex 0) a)
  have ht := congrArg f (π₀_mk_target_homSpaceFst Y _ _ (zeroIndex 0) a)
  have key := (hs.symm.trans (hv _)).trans ((hv _).symm.trans ht)
  exact absurd (show true = false from key) (by decide)

section Join

open OrderJoin

/-- In `false ≤ true` the cocone on two objects with tip their join is a colimit cocone, whatever
the two objects are. -/
theorem isColimitCocone_join (a b : Bool) :
    IsColimitCocone (shapeMap twoPointsIncl) (coherentNat.ofNatTrans (ofMonotone (join a b))) :=
  fun q => by
    obtain ⟨t, rfl⟩ : ∃ t, ComposableArrows.mk₀ t = q :=
      ⟨(q : ComposableArrows Bool 0).obj 0, ComposableArrows.ext₀ rfl⟩
    refine isDwyerKanEquivalence_homSpace twoPointsIncl _ _ (join a b) (OrderHom.const _ t)
      (bit_ofMonotone _) (bit_constDiagram t) ?_
    revert a b t
    decide

/-- An upper bound that is not the least one is no colimit of two objects. -/
theorem not_isColimitCocone_upperBound :
    ¬ IsColimitCocone (shapeMap twoPointsIncl) (coherentNat.ofNatTrans
      (ofMonotone ⟨fun p : Cone => decide (p.1 = (true, true)), by decide⟩)) := fun h => by
  let g : Cone →o Bool := ⟨fun p => decide (p.1 = (true, true)), by decide⟩
  let R : diagrams Cone ⟶ diagrams TwoPoints :=
    coherentHom.map (𝟭 _) rfl (shapeMap twoPointsIncl) (𝟙 BoolOrder.orderSpace)
  obtain ⟨hT⟩ := OrderJoin.nonempty_isTerminal_homSpace
    (objMap R (functorObj (coherentNat.ofNatTrans (ofMonotone g))))
    (objMap R (functorObj (constDiagram (shape Cone) BoolOrder.orderSpace
      (ComposableArrows.mk₀ false)))) (g.comp twoPointsIncl) (OrderHom.const _ false)
    (fun p => (bit_restrict _ p _).trans (bit_ofMonotone _ _))
    (fun p => (bit_restrict _ p _).trans (bit_constDiagram _ _)) (by decide)
  obtain ⟨t⟩ := nonempty_vertices_of_isTerminal hT
  obtain ⟨c, -⟩ := (h (ComposableArrows.mk₀ false)).bijective_mapπ₀.2 (SSet.π₀.mk t)
  induction c with | _ a
  exact (OrderJoin.isEmpty_homSpace _ _ (⟨(true, true), by decide⟩ : Cone)
    (bit_ofMonotone g _) (bit_constDiagram false _)).false a

end Join

section TwoCells

/-- A cocone whose mediating arrow is unique but has two endomorphisms is no colimit: the only
object of that 2-category is no colimit of the empty diagram, though arrows out of it and
cocones correspond up to equivalence. -/
theorem not_isColimitCocone_twoCells (x : twoCellSpace.Obj) :
    ¬ IsColimitCocone
      ((Functor.const _).map (discrete.map (↾PEmpty.elim)) :
        NUpleSimplicialSpace.const.{0} 2 (discrete.obj PEmpty) ⟶
          NUpleSimplicialSpace.const 2 (discrete.obj PUnit))
      (constDiagram (NUpleSimplicialSpace.const 2 (discrete.obj PUnit)) twoCellSpace x) :=
  fun h => by
  let S := NUpleSimplicialSpace.const.{0} 2 (discrete.obj PUnit)
  let Y := coherentHom (𝟭 _) S twoCellSpace
  let c : Y.Obj := functorObj (constDiagram S twoCellSpace x)
  let H := Y.homSpace c c
  let i : H.Obj := Y.idHom c
  have hY : ∀ K, HasConstantPaths (Y.obj K) := fun K W Φ => by
    ext Δ w
    exact evalCube_injective K Δ
      (congrArg (fun θ => θ.app Δ w) (hasConstantPaths_discrete _ W (Φ ≫ evalCube K)))
  have hsub : ∀ (M : Fin 2 → SimplexCategory) (j : Fin 2), (M j).len = 0 →
      ∀ a b : (Y.obj (op M)) _⦋0⦌, a = b := fun M j hj a b => evalCube_injective _ _
    ((barSet.eq_zero_of_len_eq_zero hj _).trans (barSet.eq_zero_of_len_eq_zero hj _).symm)
  have hH : ∀ a b : (H.obj (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))) _⦋0⦌, a = b :=
    fun a b => hoPullback.fst_app_injective ((hY _).tensor (hY _)) _ _
      (hsub ((consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋0⦌, zeroIndex 0))) 1 rfl _ _)
  let M : Fin 2 → SimplexCategory := (consFunctor 1).obj (⦋1⦌, BoolOrder.oneIndex)
  let lab := H.homSpaceFst i i (zeroIndex 0) ≫ Y.homSpaceFst c c BoolOrder.oneIndex ≫
    evalCube (op M)
  have hh : ∀ e, ∃ t : (H.homSpace i i).Obj, lab.app (op ⦋0⦌) t = e := fun e => by
    obtain ⟨s, hs⟩ := hoPullback.exists_fst_app_eq
      ((lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op BoolOrder.oneIndex))
      ((lift (Y.objPoint c) (Y.objPoint c)).app (op BoolOrder.oneIndex))
      (coherentNat.ofNatTrans (cellTrans M e))
      (Prod.ext (hsub ((consFunctor 1).obj (⦋0⦌, BoolOrder.oneIndex)) 0 rfl _ _)
        (hsub ((consFunctor 1).obj (⦋0⦌, BoolOrder.oneIndex)) 0 rfl _ _))
    obtain ⟨t, ht⟩ := hoPullback.exists_fst_app_eq
      ((lift (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0)))
      ((lift (H.objPoint i) (H.objPoint i)).app (op (zeroIndex 0))) s
      (Prod.ext (hH _ _) (hH _ _))
    refine ⟨t, (congrArg (fun z => (evalCube (op M)).app (op ⦋0⦌)
      ((Y.homSpaceFst c c BoolOrder.oneIndex).app (op ⦋0⦌) z)) ht).trans ?_⟩
    refine (congrArg ((evalCube (op M)).app (op ⦋0⦌)) hs).trans ?_
    exact (coherentNat.evalAt_ofNatTrans _ _ _).trans
      (congrArg (fun z => z e) ((barSet 2 (ZMod 2)).map_id _))
  obtain ⟨e₁, e₂, he⟩ : ∃ a b : (barSet 2 (ZMod 2)).obj (op M), a ≠ b := by
    have hM : M = fun _ => ⦋1⦌ := funext fun j => by fin_cases j <;> rfl
    rw [hM]
    exact ⟨_, _, (barSet.cubeEquiv (k := 2) (ZMod 2)).symm.injective.ne (zero_ne_one (α := ZMod 2))⟩
  obtain ⟨t₁, h₁⟩ := hh e₁
  obtain ⟨t₂, h₂⟩ := hh e₂
  let R : Y ⟶ coherentHom (𝟭 _) (NUpleSimplicialSpace.const.{0} 2 (discrete.obj PEmpty))
      twoCellSpace :=
    coherentHom.map (𝟭 _) rfl ((Functor.const _).map (discrete.map (↾PEmpty.elim))) (𝟙 _)
  obtain ⟨hT⟩ := nonempty_isTerminal_homSpace_obj _
    (nonempty_isTerminal_homSpace_obj _ nonempty_isTerminal_emptyPairs (objMap R c) (objMap R c))
    (objMap (homSpaceMap R c c) i) (objMap (homSpaceMap R c c) i) (op (zeroIndex 0))
  have hinj := π₀_eq_of_isTerminal R c c (h x) i i hT t₁ t₂
  have key := congrArg (fun z => π₀DiscreteEquiv _ (SSet.mapπ₀ lab z)) hinj
  exact he ((h₁.symm.trans key).trans h₂)

end TwoCells

/-- A colimit of the empty diagram is initial up to homotopy: to every object it has one
transformation, up to homotopy. -/
theorem trans_of_isColimitCocone_empty {X : NUpleSimplicialSpace.{0} 1}
    (c : CoherentMap BoolOrder.pointShape X) (h : IsColimitCocone BoolOrder.emptyToPoint c)
    (q : X.Obj) :
    Nonempty ((coherentHom (𝟭 _) BoolOrder.pointShape X).homSpace (functorObj c)
        (functorObj (constDiagram BoolOrder.pointShape X q))).Obj ∧
      ∀ s t : ((coherentHom (𝟭 _) BoolOrder.pointShape X).homSpace (functorObj c)
        (functorObj (constDiagram BoolOrder.pointShape X q))).Obj,
        SSet.π₀.mk s = SSet.π₀.mk t := by
  let R : coherentHom (𝟭 _) BoolOrder.pointShape X ⟶
      coherentHom (𝟭 _) (NUpleSimplicialSpace.const.{0} 1 (discrete.obj PEmpty)) X :=
    coherentHom.map (𝟭 _) rfl BoolOrder.emptyToPoint (𝟙 X)
  obtain ⟨hT⟩ := nonempty_isTerminal_homSpace_obj _ BoolOrder.nonempty_isTerminal_emptyDiagrams
    (objMap R (functorObj c)) (objMap R (functorObj (constDiagram BoolOrder.pointShape X q)))
    (op (zeroIndex 0))
  obtain ⟨t₀⟩ := nonempty_vertices_of_isTerminal hT
  obtain ⟨d, -⟩ := (h q).bijective_mapπ₀.2 (SSet.π₀.mk t₀)
  refine ⟨?_, fun s t => (h q).bijective_mapπ₀.1 ?_⟩
  · induction d with | _ a => exact ⟨a⟩
  · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _))

/-- Colimits of the empty diagram are unique up to equivalence: between two there are
transformations both ways, and every transformation of one to itself is homotopic to the
identity. -/
theorem colimit_unique_of_isColimitCocone_empty {X : NUpleSimplicialSpace.{0} 1} (a b : X.Obj)
    (ha : IsColimitCocone BoolOrder.emptyToPoint (constDiagram BoolOrder.pointShape X a))
    (hb : IsColimitCocone BoolOrder.emptyToPoint (constDiagram BoolOrder.pointShape X b)) :
    let Y := coherentHom (𝟭 _) BoolOrder.pointShape X
    let a' : Y.Obj := functorObj (constDiagram BoolOrder.pointShape X a)
    let b' : Y.Obj := functorObj (constDiagram BoolOrder.pointShape X b)
    Nonempty (Y.homSpace a' b').Obj ∧ Nonempty (Y.homSpace b' a').Obj ∧
      (∀ s, SSet.π₀.mk s = SSet.π₀.mk (Y.idHom a')) ∧
      ∀ s, SSet.π₀.mk s = SSet.π₀.mk (Y.idHom b') :=
  ⟨(trans_of_isColimitCocone_empty _ ha b).1, (trans_of_isColimitCocone_empty _ hb a).1,
    fun s => (trans_of_isColimitCocone_empty _ ha a).2 s _,
    fun s => (trans_of_isColimitCocone_empty _ hb b).2 s _⟩

section Initial

variable {C : Type} [SmallCategory C]

/-- In a category the colimits of the empty diagram are the initial objects. -/
theorem isColimitCocone_empty_iff_isInitial (x : C) :
    IsColimitCocone BoolOrder.emptyToPoint
      (constDiagram BoolOrder.pointShape (BoolOrder.catSpace C) (ComposableArrows.mk₀ x)) ↔
    Nonempty (IsInitial x) := by
  constructor
  · intro h
    have hom : ∀ q : C, Nonempty (x ⟶ q) := fun q => by
      obtain ⟨t⟩ := (trans_of_isColimitCocone_empty _ h (ComposableArrows.mk₀ q)).1
      exact BoolOrder.nonempty_hom_of_homSpace _ _ (topValue_functorObj x)
        (topValue_functorObj q) t
    refine ⟨IsInitial.ofUniqueHom (fun q => (hom q).some) fun q u => ?_⟩
    let v : x ⟶ q := (hom q).some
    let c := functorObj (constDiagram BoolOrder.pointShape (BoolOrder.catSpace C)
      (ComposableArrows.mk₀ x))
    let c' := functorObj (constDiagram BoolOrder.pointShape (BoolOrder.catSpace C)
      (ComposableArrows.mk₀ q))
    obtain ⟨s, hs⟩ := BoolOrder.exists_transformation c c' u (topValue_functorObj x)
      (topValue_functorObj q)
    obtain ⟨t, ht⟩ := BoolOrder.exists_transformation c c' v (topValue_functorObj x)
      (topValue_functorObj q)
    have key := congrArg (fun z => π₀DiscreteEquiv _ (SSet.mapπ₀
      (NUpleSimplicialSpace.homSpaceFst (BoolOrder.pointDiagrams C) c c' (zeroIndex 0) ≫
        BoolOrder.topValue (op BoolOrder.oneIndex)) z))
      ((trans_of_isColimitCocone_empty _ h (ComposableArrows.mk₀ q)).2 s t)
    have e : ComposableArrows.mk₁ u = ComposableArrows.mk₁ v := (hs.symm.trans key).trans ht
    exact eq_of_heq (congr_arg_heq (fun a : ComposableArrows C 1 => a.hom) e)
  · intro ⟨hI⟩ q
    obtain ⟨b, rfl⟩ : ∃ b, ComposableArrows.mk₀ b = q :=
      ⟨(q : ComposableArrows C 0).obj 0, ComposableArrows.ext₀ rfl⟩
    refine isDwyerKanEquivalence_of_forall_isTerminal _ (fun K => ?_)
      (nonempty_isTerminal_homSpace_obj _ BoolOrder.nonempty_isTerminal_emptyDiagrams _ _)
    obtain rfl : K = op (zeroIndex 0) := Opposite.unop_injective (funext fun i => i.elim0)
    have : Unique (x ⟶ b) := ⟨⟨hI.to b⟩, fun u => hI.hom_ext u _⟩
    exact BoolOrder.nonempty_isTerminal_homSpace_of_unique _ _ x b (topValue_functorObj x)
      (topValue_functorObj b)

open MonoidalCategory in
/-- In the nerve of a category this is the colimit of quasicategories: an object is the colimit of
the empty diagram here exactly when the constant cocone at it, under a simplicial set without
vertices, is a colimit cocone there. -/
theorem isColimitCocone_empty_iff_infinityCat (x : C) (K : SSet.{0}) [IsEmpty (K _⦋0⦌)] :
    IsColimitCocone BoolOrder.emptyToPoint
        (constDiagram BoolOrder.pointShape (BoolOrder.catSpace C) (ComposableArrows.mk₀ x)) ↔
      InfinityCat.IsColimitCocone (SSet.const (nerveEquiv.symm x) : K ⊗ Δ[1] ⟶ nerve C)
        (nerveEquiv.symm x) :=
  (isColimitCocone_empty_iff_isInitial x).trans
    ((InfinityCat.isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).trans
      (InfinityCat.StronglyInitialSanity.isStronglyInitial_nerve_iff x)).symm

/-- In the ordered set `false ≤ true` the initial object `false` is the colimit of the empty
diagram. -/
theorem isColimitCocone_initial :
    IsColimitCocone BoolOrder.emptyToPoint
      (constDiagram BoolOrder.pointShape BoolOrder.orderSpace (ComposableArrows.mk₀ false)) :=
  (isColimitCocone_empty_iff_isInitial false).2
    ⟨IsInitial.ofUniqueHom (fun q => homOfLE (Bool.false_le q)) fun _ _ => Subsingleton.elim _ _⟩

/-- In `false ≤ true` the terminal object is no colimit of the empty diagram. -/
theorem not_isColimitCocone_terminal :
    ¬ IsColimitCocone BoolOrder.emptyToPoint
      (constDiagram BoolOrder.pointShape BoolOrder.orderSpace (ComposableArrows.mk₀ true)) :=
  fun h => ((isColimitCocone_empty_iff_isInitial true).1 h).elim fun hI =>
    absurd (leOfHom (hI.to false)) (by decide)

/-- The group with two elements as a 1-uple simplicial space with discrete levels. -/
abbrev loopSpace₂ : NUpleSimplicialSpace.{0} 1 :=
  BoolOrder.catSpace (SingleObj (Multiplicative (ZMod 2)))

/-- A cocone with two mediating arrows is no colimit, though one mediating arrow exists: in the
group with two elements the only object is no colimit of the empty diagram. -/
theorem not_isColimitCocone_twoLoops (x : loopSpace₂.Obj) :
    ¬ IsColimitCocone emptyIncl (constDiagram pointSpace loopSpace₂ x) := fun h => by
  obtain rfl : ComposableArrows.mk₀ (SingleObj.star (Multiplicative (ZMod 2))) = x :=
    ComposableArrows.ext₀ (Subsingleton.elim (α := SingleObj (Multiplicative (ZMod 2))) _ _)
  obtain ⟨hI⟩ := (isColimitCocone_empty_iff_isInitial _).1 h
  have e : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 :=
    hI.hom_ext (Y := SingleObj.star _) _ _
  exact absurd e (by decide)

end Initial

/-- In a point every cocone is a colimit cocone, in particular on the empty diagram. -/
theorem isColimitCocone_point {n : ℕ} {J J' : NUpleSimplicialSpace.{0} (n + 1)} (i : J ⟶ J')
    (c : CoherentMap J' (NUpleSimplicialSpace.const (n + 1) Δ[0])) : IsColimitCocone i c :=
  isColimitCocone_of_isTerminal (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) i c

/-- A colimit belongs to its own diagram: on the shape of one object the object `true` gives a
colimit cocone, but no colimit of the diagram at `false`. -/
theorem not_isColimitOf_other :
    IsColimitCocone (𝟙 pointSpace) (constDiagram pointSpace boolSpace true) ∧
      ¬ IsColimitOf (𝟙 pointSpace) (constDiagram pointSpace boolSpace false)
        (constDiagram pointSpace boolSpace true) := by
  refine ⟨isColimitCocone_id _, fun ⟨h, _⟩ => ?_⟩
  rw [precomp_constDiagram] at h
  have v := fun b : Bool => congrArg SSet.π₀.mk (cellMap_constDiagram (S := pointSpace)
    (X := boolSpace) b (op (zeroIndex 1)) PUnit.unit)
  have e := congrArg (π₀DiscreteEquiv Bool) ((v true).symm.trans ((congrArg (SSet.mapπ₀
    (coherentNat.evalAt (F := pointSpace) (G := boolSpace) (op (zeroIndex 1)) PUnit.unit)) h).trans
      (v false)))
  exact Bool.false_ne_true e.symm

/-- An operation need not preserve colimits: lifting the colimit of the empty diagram in a point
to `{true, false}` gives no colimit. -/
theorem not_preservesColimit_lift (u : (NUpleSimplicialSpace.const.{0} 1 Δ[0]).Obj)
    (first : boolSpace ⟶ NUpleSimplicialSpace.const.{0} 1 Δ[0]) :
    ¬ PreservesColimit emptyIncl first (𝟙 boolSpace)
      (constDiagram pointSpace (NUpleSimplicialSpace.const.{0} 1 Δ[0]) u) := fun h => by
  have := h (constDiagram pointSpace boolSpace true) (by
    rw [postcomp_constDiagram]
    refine π₀_constDiagram_eq (congrArg SSet.π₀.mk ?_)
    exact SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  rw [postcomp_constDiagram] at this
  exact not_isColimitCocone_empty this

section PreservedColimits

open Triangle LabelledDiagram

/-- The colimits of an empty diagram are all the colimit cocones on it. -/
theorem isColimitOf_empty_iff {X : NUpleSimplicialSpace.{0} 2}
    (D : CoherentMap (NUpleSimplicialSpace.const 2 (discrete.obj PEmpty)) X)
    (c : CoherentMap (ptShape 2) X) :
    IsColimitOf (emptyToPt 2) D c ↔ IsColimitCocone (emptyToPt 2) c :=
  and_iff_right (congrArg SSet.π₀.mk (Subtype.ext (funext fun _ => funext fun _ =>
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p => (p.1 : PEmpty).elim))))

/-- Among the long edges of the triangle the empty diagram has no colimit. -/
theorem not_isColimitCocone_long
    (c : CoherentMap (ptShape 2) (space.homSpace (vertex 0) (vertex 2))) :
    ¬ IsColimitCocone (emptyToPt 2) c := fun h => by
  let φ := homLabel (vertex 0) (vertex 2)
  obtain ⟨β, hβ⟩ : ∃ β : Bool, objMap (label φ) (functorObj c) = β := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := exists_label (!β)
  refine not_isDwyerKanEquivalence_restrict φ _ _ ?_ (h q)
  have e : objMap (label φ) (functorObj (constDiagram (ptShape 2) _ q)) = (!β) := by
    change (coherentNat.postcomp _ φ ≫ coherentNat.evalAt _ _).app (op ⦋0⦌)
      ((coherentNat.precomp (fst _ _) _).app (op ⦋0⦌) (constDiagram (ptShape 2) _ q)) = _
    rw [precomp_constDiagram]
    change (coherentNat.evalAt _ _).app (op ⦋0⦌) ((coherentNat.postcomp _ φ).app (op ⦋0⦌) _) = _
    rw [postcomp_constDiagram, hq]
    exact cellMap_constDiagram _ _ _
  rw [hβ, e]
  change β ≠ !β
  cases β <;> decide

/-- The empty diagrams in the 2-category of arrows from `x` to `y`. -/
abbrev EmptyDiagram (x y : space.Obj) : Type :=
  CoherentMap (NUpleSimplicialSpace.const 2 (discrete.obj PEmpty)) (space.homSpace x y)

/-- In a triangle with two long edges the empty diagram of long edges has no colimit: (a) fails. -/
theorem not_hasPreservedColimit_long (D : EmptyDiagram (vertex 0) (vertex 2)) :
    ¬ HasPreservedColimit space (emptyToPt 2) D :=
  fun ⟨⟨c, _, hc⟩, _⟩ => not_isColimitCocone_long c hc

/-- The empty diagram of the first short edge has a colimit, which composition with the second edge
does not preserve: (b) fails. -/
theorem not_hasPreservedColimit_first (D : EmptyDiagram (vertex 0) (vertex 1)) :
    (∃ c, IsColimitOf (emptyToPt 2) D c) ∧ ¬ HasPreservedColimit space (emptyToPt 2) D := by
  have ht := fun K => nonempty_isTerminal_short 0 1 K (by decide) (by decide) _ _ rfl rfl
  refine ⟨exists_isColimitOf_of_isTerminal ht _ D, fun ⟨⟨c, hc⟩, h⟩ => ?_⟩
  obtain ⟨t⟩ := nonempty_compSpace
  let g := objMap (space.compSecond (vertex 0) (vertex 1) (vertex 2)) t
  let p : (postSpace space (vertex 0) g).Obj := SSet.yonedaEquiv (hoPullback.lift
    (a := SSet.const t) (b := 𝟙 Δ[0]) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.const_comp, Category.id_comp, SSet.yonedaEquiv_const]
      change g = SSet.yonedaEquiv (SSet.const _)
      rw [SSet.yonedaEquiv_const]
      exact (congrArg (fun s => s.app (op ⦋0⦌) g) ((congrArg (space.homSpace _ _).map
        (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _) : (toZero (zeroIndex 2)).op = 𝟙 _)).trans
          ((space.homSpace _ _).map_id _))).symm))
  exact not_isColimitCocone_long _ ((h c hc).1 _ g (constDiagram _ _ p)
    (congrArg SSet.π₀.mk (Subtype.ext (funext fun _ => funext fun _ => (ht _).some.hom_ext _ _))))

/-- The empty diagram of the second short edge has a colimit, which composition with the first edge
does not preserve: (c) fails. -/
theorem not_hasPreservedColimit_second (D : EmptyDiagram (vertex 1) (vertex 2)) :
    (∃ c, IsColimitOf (emptyToPt 2) D c) ∧ ¬ HasPreservedColimit space (emptyToPt 2) D := by
  have ht := fun K => nonempty_isTerminal_short 1 2 K (by decide) (by decide) _ _ rfl rfl
  refine ⟨exists_isColimitOf_of_isTerminal ht _ D, fun ⟨⟨c, hc⟩, h⟩ => ?_⟩
  obtain ⟨t⟩ := nonempty_compSpace
  let k := objMap (space.compFirst (vertex 0) (vertex 1) (vertex 2)) t
  let p : (preSpace space (vertex 2) k).Obj := SSet.yonedaEquiv (hoPullback.lift
    (a := SSet.const t) (b := 𝟙 Δ[0]) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.const_comp, Category.id_comp, SSet.yonedaEquiv_const]
      change k = SSet.yonedaEquiv (SSet.const _)
      rw [SSet.yonedaEquiv_const]
      exact (congrArg (fun s => s.app (op ⦋0⦌) k) ((congrArg (space.homSpace _ _).map
        (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _) : (toZero (zeroIndex 2)).op = 𝟙 _)).trans
          ((space.homSpace _ _).map_id _))).symm))
  exact not_isColimitCocone_long _ ((h c hc).2 _ k (constDiagram _ _ p)
    (congrArg SSet.π₀.mk (Subtype.ext (funext fun _ => funext fun _ => (ht _).some.hom_ext _ _))))

variable {J J' : NUpleSimplicialSpace.{0} 2} {X : NUpleSimplicialSpace.{0} 3} {i : J ⟶ J'}
  {x y : X.Obj} {D : CoherentMap J (X.homSpace x y)}

/-- Where the arrows from `x` to `y` and their composites with other arrows have terminal levels,
every diagram has a preserved colimit. -/
theorem hasPreservedColimit_of_isTerminal
    (ha : ∀ K, Nonempty (IsTerminal ((X.homSpace x y).obj K)))
    (hb : ∀ z, (X.homSpace y z).Obj → ∀ K, Nonempty (IsTerminal ((X.homSpace x z).obj K)))
    (hc : ∀ z, (X.homSpace z x).Obj → ∀ K, Nonempty (IsTerminal ((X.homSpace z y).obj K))) :
    HasPreservedColimit X i D :=
  ⟨exists_isColimitOf_of_isTerminal ha i D, fun _ _ =>
    ⟨fun z g _ _ => isColimitCocone_of_isTerminal (hb z g) _ _,
      fun z k _ _ => isColimitCocone_of_isTerminal (hc z k) _ _⟩⟩

/-- The empty diagram of loops at the middle vertex has a colimit that composition preserves. -/
theorem hasPreservedColimit_middle (D : EmptyDiagram (vertex 1) (vertex 1)) :
    HasPreservedColimit space (emptyToPt 2) D := by
  have hz : ∀ z : space.Obj, ∃ b : Fin 3, vertex b = z := fun z =>
    ⟨(z : ComposableArrows Vertices 0).obj 0, ComposableArrows.ext₀ rfl⟩
  refine hasPreservedColimit_of_isTerminal
    (fun K => nonempty_isTerminal_short 1 1 K le_rfl (by decide) _ _ rfl rfl) (fun z g K => ?_)
    fun z k K => ?_
  · obtain ⟨b, rfl⟩ := hz z
    exact nonempty_isTerminal_short 1 b K (le_of_arrow _ _ g) (fun h => absurd h.1 (by decide))
      _ _ rfl rfl
  · obtain ⟨b, rfl⟩ := hz z
    exact nonempty_isTerminal_short b 1 K (le_of_arrow _ _ k) (fun h => absurd h.2 (by decide))
      _ _ rfl rfl

/-- Clause (b) has content: every arrow `g` out of `y` carries the colimit to a colimit of the
composed diagram. -/
theorem exists_postcomp_colimit (hX : IsCompleteNFoldSegal X) (h : HasPreservedColimit X i D)
    {z : X.Obj} (g : (X.homSpace y z).Obj) :
    ∃ c, IsColimitOf i D c ∧ ∃ l : CoherentMap J' (postSpace X x g),
      SSet.π₀.mk (image (postSpace.witness X x g ≫ X.compFirst x y z) l) = SSet.π₀.mk c ∧
      IsColimitCocone i (image (postSpace.witness X x g ≫ X.compComposite x y z) l) := by
  obtain ⟨⟨c, hc⟩, hp⟩ := h
  obtain ⟨l, hl⟩ := exists_postSpace_lift hX g c
  exact ⟨c, hc, l, hl, (hp c hc).1 z g l hl⟩

/-- Likewise for (c) and every arrow `k` into `x`. -/
theorem exists_precomp_colimit (hX : IsCompleteNFoldSegal X) (h : HasPreservedColimit X i D)
    {z : X.Obj} (k : (X.homSpace z x).Obj) :
    ∃ c, IsColimitOf i D c ∧ ∃ l : CoherentMap J' (preSpace X y k),
      SSet.π₀.mk (image (preSpace.witness X y k ≫ X.compSecond z x y) l) = SSet.π₀.mk c ∧
      IsColimitCocone i (image (preSpace.witness X y k ≫ X.compComposite z x y) l) := by
  obtain ⟨⟨c, hc⟩, hp⟩ := h
  obtain ⟨l, hl⟩ := exists_preSpace_lift hX k c
  exact ⟨c, hc, l, hl, (hp c hc).2 z k l hl⟩

end PreservedColimits

section SimplicialObjects

/-- The category of the intervals is the opposite of the simplex category. -/
theorem isEquivalence_intervals : intervals.IsEquivalence :=
  (CategoryTheory.Equivalence.mk intervals FurtherNotions.simplices
    (eqToIso FurtherNotions.intervals_comp_simplices.symm)
    (eqToIso FurtherNotions.simplices_comp_intervals)).isEquivalence_functor

/-- The `i`-th face merges the letters `i` and `i + 1`. -/
theorem intervals_face {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 3)) :
    (intervals.map (SimplexCategory.δ i).op).toOrderHom a = i.predAbove a :=
  SimplexCategory.II.map'_succAboveOrderEmb i a

/-- The `i`-th degeneracy leaves out the letter `i + 1`. -/
theorem intervals_degeneracy {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 2)) :
    (intervals.map (SimplexCategory.σ i).op).toOrderHom a = i.succ.castSucc.succAbove a :=
  SimplexCategory.II.map'_predAbove i a

/-- The `n`-simplices of the simplicial object of a diagram on the intervals are its value at the
interval of `n + 2` letters. -/
theorem evalAt_simplicialObject {X : NUpleSimplicialSpace.{0} 2}
    (B : CoherentMap (chainShape BarIndex) X) (n : ℕ) :
    (coherentNat.evalAt (F := chainShape SimplexCategoryᵒᵖ) (op (zeroIndex 2))
        (ComposableArrows.mk₀ (op ⦋n⦌))).app (op ⦋0⦌) (simplicialObject B) =
      (coherentNat.evalAt (F := chainShape BarIndex) (op (zeroIndex 2))
        (ComposableArrows.mk₀ (show BarIndex from n))).app (op ⦋0⦌) B := by
  have h : ((chainShapeMap intervals).app (op (zeroIndex 2))).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (op ⦋n⦌)) = ComposableArrows.mk₀ (show BarIndex from n) :=
    ComposableArrows.ext₀ rfl
  exact (congrArg (fun t => t.app (op ⦋0⦌) B)
    (coherentNat.precomp_evalAt (chainShapeMap intervals) (op (zeroIndex 2)) _)).trans
      (congrArg (fun σ => (coherentNat.evalAt (F := chainShape BarIndex) (G := X)
        (op (zeroIndex 2)) σ).app (op ⦋0⦌) B) h)

end SimplicialObjects

section Algebra

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The algebra of a fusion category lives on the unit object. -/
theorem isUnitObj_cellValue_of_isFusionAlgebra {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {α : CoherentMap monadShape (C.obj (1 : ℕ))} (h : E.IsFusionAlgebra Φ α) :
    IsUnitObj C (cellValue α (op (zeroIndex 3)) monadPoint) := by
  obtain ⟨-, a, hu, -, hα⟩ := h
  refine IsUnitObj.of_isEquivalentObj (E.isPart.1.2 _)
    (hu.map (E.incl ≫ E.partι) E.isPart.1.1)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 _) _ _).2 ?_)
  have key := π₀_evalAt_of_eq (S := adjunctionShape) (S' := monadShape) hα (op (zeroIndex 3))
  have key' := key monadPoint
  erw [monadToAdjunction_monadPoint] at key'
  exact key'.symm

/-- A monad on an object that is no unit is the algebra of no fusion category. -/
theorem not_isFusionAlgebra_constDiagram {x : (C.obj (1 : ℕ)).Obj} (hx : ¬ IsUnitObj C x)
    (Φ : FinTensorCat.{0, 0, 1} ℂ) :
    ¬ E.IsFusionAlgebra Φ (constDiagram monadShape (C.obj (1 : ℕ)) x) := fun h => hx <| by
  have h' := isUnitObj_cellValue_of_isFusionAlgebra E h
  erw [cellValue_constDiagram_zero] at h'
  exact h'

/-- The identity monad of the unit is the algebra of vector spaces. -/
theorem exists_isFusionAlgebra_vect : ∃ u : (E.model.obj (1 : ℕ)).Obj, IsUnitObj E.model u ∧
    E.IsFusionAlgebra (FinTensorCat.vect ℂ)
      (constDiagram monadShape (C.obj (1 : ℕ)) (objMap ((E.incl ≫ E.partι).app (1 : ℕ)) u)) := by
  obtain ⟨u, hu⟩ : ∃ u, IsUnitObj E.model u :=
    exists_isUnitObj_of_isSymmetricMonoidal E.model_complete.1
  refine ⟨u, hu, FusTests.isFusionCat_vect, constDiagram adjunctionShape _ u, ?_,
    ⟨FinBimodCat.regular _,
    FusTests.isRegularModule_regular_vect, ?_⟩, ?_⟩
  · erw [cellValue_constDiagram_zero]
    exact hu
  · erw [cellValue_constDiagram]
    erw [FusTests.map_toZero_eq_idArrow, objMap_idArrow]
    have hv : IsUnitObj E.tc _ := hu.map (E.toFus ≫ fusGamma.ι E.pres) E.pres.monoidal.1
    refine isEquivalentObj_trans_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_arrows E.pres.complete) ?_
      (isEquivalentObj_symm (IsEquivalentObj.map _ (E.pres.one_regular _)))
    rw [objMap_homSpaceArrow_idHom,
    ← FusTests.map_toZero_eq_idArrow, ← FusTests.map_toZero_eq_idArrow]
    exact FusTests.isEquivalentObj_degenerate E.pres.complete
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).1
        (hv.isEquivalentObj E.pres.monoidal.1 (E.pres.complete) E.pres.obj_vect)) _
  · rw [precomp_constDiagram, postcomp_constDiagram]

/-- The identity monad of any unit object of `C` is the algebra of vector spaces. -/
theorem isFusionAlgebra_vect_of_isUnitObj {u : (C.obj (1 : ℕ)).Obj} (hu : IsUnitObj C u) :
    E.IsFusionAlgebra (FinTensorCat.vect ℂ) (constDiagram monadShape (C.obj (1 : ℕ)) u) := by
  obtain ⟨v, hv, h⟩ := exists_isFusionAlgebra_vect E
  obtain ⟨hΦ, a, h₁, h₂, h₃⟩ := h
  refine ⟨hΦ, a, h₁, h₂, (π₀_constDiagram_eq ?_).trans h₃⟩
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 _) _ _).1
    (hu.isEquivalentObj E.isPart.1.1 (E.isPart.1.2 _) (hv.map (E.incl ≫ E.partι) E.isPart.1.1))

/-- The identity monad is not the algebra of every fusion category: it is none of the Fibonacci
category, whose regular module no bimodule category composes to the identity. -/
theorem exists_not_isFusionAlgebra_identity (hC : IsFullyDualizableCategory C) :
    ∃ (Φ : FinTensorCat.{0, 0, 1} ℂ) (L : Fin 2 → Φ.carrier), IsFusionCat Φ ∧
      RealisesFusionRules ℂ FusionRules.fibonacci L ∧ ∀ u : (C.obj (1 : ℕ)).Obj,
        ¬ E.IsFusionAlgebra Φ (constDiagram monadShape (C.obj (1 : ℕ)) u) :=
  have ⟨Φ, L, hΦ, hL⟩ := FurtherNotions.FusionAlgebraExample.exists_isFusionCat_fibonacci
  ⟨Φ, L, hΦ, hL, fun u =>
    FurtherNotions.FusionAlgebraExample.not_isFusionAlgebra_constDiagram hC hL u⟩

/-- Vector spaces are an algebra object among the endomorphisms of the unit. -/
theorem isAlgebraObjectAtUnit_vect : E.IsAlgebraObjectAtUnit (FinTensorCat.vect ℂ) :=
  have ⟨_, _, h⟩ := exists_isFusionAlgebra_vect E
  ⟨h.1, _, h⟩

/-- The zero category is no algebra object among the endomorphisms of the unit. -/
theorem not_isAlgebraObjectAtUnit_zero : ¬ E.IsAlgebraObjectAtUnit (FinTensorCat.zero ℂ) :=
  fun h => FusTests.not_isFusionCat_zero h.1

variable {E} {Φ : FinTensorCat.{0, 0, 1} ℂ} {α α' : MonadIn C}

/-- An algebra homotopic to that of a fusion category is one of it. -/
theorem isFusionAlgebra_of_π₀_eq (h : E.IsFusionAlgebra Φ α)
    (e : SSet.π₀.mk α' = SSet.π₀.mk α) : E.IsFusionAlgebra Φ α' := by
  obtain ⟨hΦ, a, h₁, h₂, h₃⟩ := h
  exact ⟨hΦ, a, h₁, h₂, e.trans h₃⟩

/-- The monad `α` is that of a homotopy coherent adjunction with left adjoint `f`. -/
def IsMonadOf {X : NUpleSimplicialSpace.{0} 3} (f : StringOf X 1 arrow)
    (α : CoherentMap monadShape X) : Prop :=
  ∃ a : CoherentMap adjunctionShape X,
    IsEquivalentObj (X.curry _⦋1⦌) f
      (cellValue a (stringIndex 1 arrow) FreeAdjunctionCell.leftAdjoint) ∧
    SSet.π₀.mk α = SSet.π₀.mk (restrict monadToAdjunction a)

/-- An arrow of the fully dualizable part, as an arrow of `C`. -/
def arrowInC {a b : (E.part.obj (1 : ℕ)).Obj} (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) :
    StringOf (C.obj (1 : ℕ)) 1 arrow :=
  objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌)) (objMap (homSpaceArrow _ a b) f)

/-- A fusion category is recovered from its algebra: the algebra of `Φ` is the monad of an arrow
whose endomorphisms under composition are `Φ`, as a monoidal category. -/
theorem exists_endComparisons (h : E.IsFusionAlgebra Φ α) :
    ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj),
      IsMonadOf (arrowInC f) α ∧ Nonempty (EndComparisons _ f Φ.carrier) := by
  obtain ⟨hΦ, a, -, ⟨M, hM, e⟩, hα⟩ := h
  have := hΦ.1
  obtain ⟨x, y, f, hf, c, -⟩ := FurtherTheory.exists_linear_endComparisons_regular E hM
    (p := objMap ((curryMap (E.embedding.toAmbient.app (1 : ℕ))).app (op ⦋1⦌))
      (cellValue a (stringIndex 1 arrow) FreeAdjunctionCell.leftAdjoint))
    ⟨cellValue a (stringIndex 1 arrow) FreeAdjunctionCell.leftAdjoint, e, IsEquivalentObj.refl _ _⟩
  refine ⟨x, y, f, ⟨image ((E.incl ≫ E.partι).app (1 : ℕ)) a, ?_, ?_⟩, ⟨c⟩⟩
  · exact (cellValue_postcomp (C := adjunctionCells) ((E.incl ≫ E.partι).app (1 : ℕ)) a _ _).symm ▸
      hf
  · rw [restrict, precomp_postcomp_app]
    exact hα

/-- So the algebra of a fusion category that is an algebra object at the unit sits on a unit object
and is the monad of an arrow whose endomorphisms are that fusion category. -/
theorem exists_endComparisons_of_isAlgebraObjectAtUnit (h : E.IsAlgebraObjectAtUnit Φ) :
    ∃ (α : MonadIn C) (a b : (E.part.obj (1 : ℕ)).Obj)
      (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj), IsUnitObj C (cellValue α _ monadPoint) ∧
        IsMonadOf (arrowInC f) α ∧ Nonempty (EndComparisons _ f Φ.carrier) :=
  have ⟨_, α, hα⟩ := h
  have ⟨a, b, f, hf, hc⟩ := exists_endComparisons hα
  ⟨α, a, b, f, isUnitObj_cellValue_of_isFusionAlgebra E hα, hf, hc⟩

end Algebra

section Endomorphisms

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- A cell of the model of `Fus`, as a cell of `C`. -/
def cellInC (E : FusEmbedding C) {n : ℕ} {K : Fin 2 → SimplexCategory}
    (c : StringOf (E.model.obj (1 : ℕ)) n K) : StringOf (C.obj (1 : ℕ)) n K :=
  (((E.incl ≫ E.partι).app (1 : ℕ)).app (stringIndex n K)).app (op ⦋0⦌) c

/-- The arrow `l` of the model of `Fus` is a regular module of `Φ`, up to equivalence. -/
def IsRegularArrow (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ)
    (l : StringOf (E.model.obj (1 : ℕ)) 1 arrow) : Prop :=
  IsRegularLabel (X := (E.tc.obj (1 : ℕ)).curry _⦋1⦌)
    (fun M => objMap (homSpaceArrow _ (E.pres.obj (FinTensorCat.vect ℂ)) (E.pres.obj Φ))
      (E.pres.one M))
    (objMap ((curryMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌)) l)

/-- The algebra of `Φ` is the monad `R ∘ L` of its regular module `L`: its arrow is the composite of
`L` and an arrow `R` back, and its product is a 2-morphism `ε` whiskered with `L` and `R`. -/
theorem exists_monadArrow {E : FusEmbedding C} {Φ : FinTensorCat.{0, 0, 1} ℂ} {α : MonadIn C}
    (h : E.IsFusionAlgebra Φ α) :
    ∃ (l r : StringOf (E.model.obj (1 : ℕ)) 1 arrow)
      (ε : StringOf (E.model.obj (1 : ℕ)) 1 twoMorphism),
      IsRegularArrow E Φ l ∧
      IsComposite ![cellInC E l, cellInC E r] (cellValue α _ monadLetter) ∧
      IsComposite ![identityOn (cellInC E l), cellInC E ε, identityOn (cellInC E r)]
        (cellValue α _ monadProduct) := by
  obtain ⟨-, a, -, hl, hα⟩ := h
  let b := image ((E.incl ≫ E.partι).app (1 : ℕ)) a
  have hb : ∀ {n K} (w : adjunctionCells.obj (stringIndex n K)),
      cellValue b (stringIndex n K) w = cellInC E (cellValue a (stringIndex n K) w) := fun w =>
    cellValue_postcomp ((E.incl ≫ E.partι).app (1 : ℕ)) a _ w
  have hm : ∀ {K} (w : (moduleCells {1}).obj (stringIndex 1 K)), SSet.π₀.mk (cellValue α _ w) =
      SSet.π₀.mk (cellValue b _ ((monadToAdjunction.app (stringIndex 1 K)).app (op ⦋0⦌) w)) :=
    fun w => (π₀_evalAt_of_eq (S := adjunctionShape) (S' := monadShape) hα _ w).trans
      (congrArg SSet.π₀.mk (hb _)).symm
  have hi : ∀ w : adjunctionCells.obj (stringIndex 1 arrow),
      SSet.π₀.mk (cellValue b _ (adjunctionCells.map identityIndex w)) =
        SSet.π₀.mk (identityOn (cellInC E (cellValue a _ w))) := fun w =>
    (π₀_cellValue_map b identityIndex w).trans
      (congrArg (fun c => SSet.π₀.mk (identityOn c)) (hb (K := arrow) w))
  refine ⟨cellValue a _ FreeAdjunctionCell.leftAdjoint, cellValue a _ rightAdjointCell,
    cellValue a (stringIndex 1 twoMorphism) counitCell, hl,
    ⟨cellValue b (stringIndex 2 arrow) leftThenRight, fun i => ?_,
      (π₀_edge_cellValue b _ 0 2 _ leftThenRight_composite).trans (hm _).symm⟩,
    cellValue b (stringIndex 3 twoMorphism) whiskeredCounit, fun i => ?_,
    (π₀_edge_cellValue b _ 0 3 _ whiskeredCounit_composite).trans (hm _).symm⟩
  · fin_cases i
    · exact (π₀_edge_cellValue b _ 0 1 _ leftThenRight_first).trans (congrArg SSet.π₀.mk (hb _))
    · exact (π₀_edge_cellValue b _ 1 2 _ leftThenRight_last).trans (congrArg SSet.π₀.mk (hb _))
  · fin_cases i
    · exact (π₀_edge_cellValue b _ 0 1 _ whiskeredCounit_first).trans (hi _)
    · exact (π₀_edge_cellValue b (show adjunctionCells.obj (stringIndex 3 twoMorphism) from
        whiskeredCounit) (v := show adjunctionCells.obj (stringIndex 1 twoMorphism) from counitCell)
          1 2 _ rfl).trans (congrArg SSet.π₀.mk (hb (K := twoMorphism) _))
    · exact (π₀_edge_cellValue b _ 2 3 _ whiskeredCounit_last).trans (hi _)

/-- The product of a monad is a 2-morphism out of the composite of its arrow with itself. -/
theorem π₀_source_monadProduct {X : NUpleSimplicialSpace.{0} 3} (α : CoherentMap monadShape X) :
    SSet.π₀.mk (source (cellValue α _ monadProduct)) =
      SSet.π₀.mk (edge (cellValue α (stringIndex 2 arrow) monadComposite) 0 2) :=
  (π₀_cellValue_map α sourceIndex monadProduct).symm.trans
    ((congrArg (fun w => SSet.π₀.mk (cellValue α _ w)) monadProduct_source).trans
      (π₀_cellValue_map α _ monadComposite))

end Endomorphisms

section AlgebraModels

/-- Algebras at the unit need a symmetric monoidal source, as units do. -/
theorem not_isMonadOfUnit_of_not_isSymmetricMonoidal {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (ι : D ⟶ C) (hD : ¬ IsSymmetricMonoidal D)
    (Left : CoherentMap adjunctionShape (D.obj (1 : ℕ)) → Prop)
    (α : CoherentMap monadShape (C.obj (1 : ℕ))) : ¬ IsMonadOfUnit ι Left α :=
  fun ⟨_, hu, _, _⟩ => hD hu.1

/-- Without a left adjoint of the prescribed kind there is no algebra. -/
theorem not_hasAlgebra_empty : ¬ HasAlgebra (IsMonadOfUnit pickTrue fun _ => False) :=
  fun ⟨_, _, _, h, _⟩ => h

/-- The labels of the regular modules of `Φ` by their number of simple objects are that of `Φ`. -/
theorem isRegularLabel_rankLabel_iff (Φ : FinTensorCat.{0, 0, 1} ℂ) (n : ℕ) :
    IsRegularLabel (X := NUpleSimplicialSpace.const.{0} 2 (discrete.obj ℕ)) (rankLabel (Φ := Φ)) n ↔
      n = rank Φ.carrier := by
  constructor
  · rintro ⟨M, ⟨e, -, he, -⟩, hn⟩
    exact (eq_of_isEquivalentObj_const_discrete hn).trans (rank_eq_of_equivalence e.asEquivalence)
  · rintro rfl
    exact ⟨_, FusTests.isRegularModule_regularFromVect Φ, isEquivalentObj_self _ _⟩

/-- For the spaces graded by the group of order two that number is two: a module category with
another number of simple objects is not regular. -/
theorem isRegularLabel_rankLabel_vecG_iff (n : ℕ) :
    IsRegularLabel (X := NUpleSimplicialSpace.const.{0} 2 (discrete.obj ℕ)) (rankLabel
      (Φ := FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ))) n ↔ n = 2 := by
  refine (isRegularLabel_rankLabel_iff _ n).trans (Eq.congr_right ?_)
  refine (VecG.rank_eq ℂ _).trans ?_
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The algebra lies where the adjunction is sent: not at `false` when the image is `true`. -/
theorem not_isMonadOfUnit_image :
    ¬ IsMonadOfUnit pickTrue (fun _ => True)
      (constDiagram monadShape (NUpleSimplicialSpace.const.{0} 3 (discrete.obj Bool)) false) :=
  fun ⟨a, _, _, h⟩ => by
    have e := congrArg (π₀DiscreteEquiv Bool) (π₀_evalAt_of_eq (S := adjunctionShape)
      (S' := monadShape) (f := pickTrue.app (1 : ℕ)) h (op (zeroIndex 3)) monadPoint)
    erw [cellMap_constDiagram] at e
    exact Bool.false_ne_true e

/-- Some monad on the two points is an algebra at the unit, the constant one at `true`, though not
every monad is one. -/
theorem hasAlgebra_image : HasAlgebra (IsMonadOfUnit pickTrue fun _ => True) := by
  obtain ⟨u⟩ := nonempty_obj_of_isTerminal (NUpleSimplicialSpace.const.{0} 3 Δ[0])
    fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  exact ⟨_, constDiagram adjunctionShape _ u,
    isUnitObj_of_isTerminal _ (isSymmetricMonoidal_const_stdSimplex 3)
      (fun _ _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) _, trivial, rfl⟩

/-- In the two-element group the unit is `0`. -/
theorem eq_zero_of_isUnitObj_twoGamma {z : (twoGamma.obj (1 : ℕ)).Obj} (h : IsUnitObj twoGamma z) :
    z = gammaConst.ofElement 3 _ (0 : ZMod 2) := by
  have e : z = gammaConst.ofElement 3 _ (gammaConst.toElement z) :=
    funext fun i => congrArg z (Subsingleton.elim (α := Fin 1) i 0)
  rw [e] at h ⊢
  rw [(isUnitObj_gammaConst_iff _).1 h]

/-- Components of the discrete objects are the objects. -/
theorem eq_of_π₀_eq_twoGamma {z z' : (twoGamma.obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk z = SSet.π₀.mk z') : z = z' :=
  congrArg (π₀DiscreteEquiv (Fin 1 → ZMod 2)) h

/-- An algebra at the unit sits at the unit: in the group with two elements there is none at `1`,
though every object has identity adjunctions. -/
theorem not_isMonadOfUnit_nonunit :
    ¬ IsMonadOfUnit (𝟙 twoGamma) (fun _ => True)
      (constDiagram monadShape _ (gammaConst.ofElement 3 _ (1 : ZMod 2))) :=
  fun ⟨a, hu, _, h⟩ => by
    have e := π₀_evalAt_of_eq (S := adjunctionShape) (S' := monadShape) h (op (zeroIndex 3))
      monadPoint
    erw [monadToAdjunction_monadPoint] at e
    have e' := (congrArg SSet.π₀.mk (cellValue_constDiagram_zero _ monadPoint)).symm.trans e
    refine absurd (congrFun ((eq_of_π₀_eq_twoGamma e').trans (eq_zero_of_isUnitObj_twoGamma hu)) 0)
      ?_
    exact (show ¬ (1 : ZMod 2) = 0 by decide)

/-- In the group with two elements no algebra at the unit comes from an adjunction that starts at
`1`. -/
theorem not_hasAlgebra_nonunit :
    ¬ HasAlgebra (IsMonadOfUnit (𝟙 twoGamma) fun a =>
      cellValue a (op (zeroIndex 3)) FreeAdjunctionCell.leftAdjointSource =
        gammaConst.ofElement 3 _ (1 : ZMod 2)) :=
  fun ⟨_, _, hu, hl, _⟩ => absurd (congrFun (hl.symm.trans (eq_zero_of_isUnitObj_twoGamma hu)) 0)
    (show ¬ (1 : ZMod 2) = 0 by decide)

/-- The monad of an adjunction in the double delooping of the integers is an algebra at the unit,
with a product that is not trivial. -/
theorem isMonadOfUnit_lengthMonad :
    IsMonadOfUnit (𝟙 WordLength.gamma) (fun a => SSet.π₀.mk a = SSet.π₀.mk lengthAdjunction)
      lengthMonad := by
  refine ⟨lengthAdjunction, isUnitObj_length _, rfl, ?_⟩
  rw [precomp_lengthAdjunction]
  refine congrArg SSet.π₀.mk ?_
  rw [NatTrans.id_app, coherentNat.postcomp_id]
  rfl

/-- An algebra at the unit from that adjunction has its product: the identity monad of the same
object is none, though all monads there sit on the unit. -/
theorem not_isMonadOfUnit_trivialProduct (z : WordLength.space.Obj) :
    ¬ IsMonadOfUnit (𝟙 WordLength.gamma) (fun a => SSet.π₀.mk a = SSet.π₀.mk lengthAdjunction)
      (constDiagram monadShape WordLength.space z) := fun ⟨a, _, ha, hα⟩ => by
  have e : SSet.π₀.mk (constDiagram monadShape WordLength.space z) = SSet.π₀.mk lengthMonad := by
    rw [hα, ← precomp_lengthAdjunction, NatTrans.id_app, coherentNat.postcomp_id]
    exact π₀_precomp_congr monadToAdjunction ha
  have e' := WordLength.label_eq_of_π₀_eq
    (π₀_cellValue_congr e (stringIndex 1 twoMorphism) monadProduct)
  rw [label_constDiagram, label_monadProduct] at e'
  exact absurd e' (by decide)

end AlgebraModels

section RegularMonad

/-- The monad of an adjunction out of the regular left module of `Ψ` is, as a category, `Ψ`: the
endomorphisms of the regular module. -/
theorem nonempty_regularMonad_equivalence {Ψ : TensorCatC ℂ}
    {F : BimodCatC ℂ (TensorCatC.vect ℂ) Ψ} {G : BimodCatC ℂ Ψ (TensorCatC.vect ℂ)}
    (hF : F.IsLeftRegular) (a : BimodCatC.Adjunction F G) :
    Nonempty (a.GF.carrier ≌ Ψ.carrier) := by
  obtain ⟨e, hl, he⟩ := hF
  let m₁ := e.functor.objPreimage (𝟙_ Ψ.carrier)
  let ν : e.functor.obj m₁ ≅ 𝟙_ Ψ.carrier := e.functor.objObjPreimageIso _
  have := isEquivalence_composite_flip_obj e he a.compGF ν
  obtain ⟨g₀, -, -, hg⟩ := exists_regular_adjoint_generator e he a ν
  exact ⟨((a.compGF.functor.functor.flip.obj m₁).asEquivalence.symm.trans
    ((MonoidalRightAction.curriedAction Ψ.carrier G.carrier).flip.obj g₀).asEquivalence.symm)⟩

/-- The regular module of every fusion category, with simple unit or not, is a left adjoint, and
its monad is that fusion category. -/
theorem exists_regularMonad_fusion {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    ∃ (M : BimodCatC ℂ (TensorCatC.vect ℂ) (finToCatC Φ))
      (G : BimodCatC ℂ (finToCatC Φ) (TensorCatC.vect ℂ)) (a : BimodCatC.Adjunction M G),
      M.IsLeftRegular ∧ Nonempty (a.GF.carrier ≌ Φ.carrier) := by
  obtain ⟨M, hM, c, -⟩ := exists_isLeftRegular_adjunctionChain Φ
    (IsMultifusion.isSeparable_of_charZero ℂ Φ.carrier (h := hΦ.1))
  obtain ⟨fw, bw, h₀, adj, adj'⟩ := c
  subst h₀
  exact ⟨_, _, adj 0, hM, nonempty_regularMonad_equivalence hM (adj 0)⟩

/-- Instance with two simple objects: the monad of the regular module of the spaces graded by
the group of order two is that category. -/
theorem exists_regularMonad_vecG :
    ∃ (M : BimodCatC ℂ (TensorCatC.vect ℂ)
        (finToCatC (FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ))))
      (G : BimodCatC ℂ _ (TensorCatC.vect ℂ)) (a : BimodCatC.Adjunction M G),
      M.IsLeftRegular ∧ Nonempty (a.GF.carrier ≌
        (FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)).carrier) :=
  exists_regularMonad_fusion FusTests.isFusionCat_vecG

end RegularMonad

section ModulePairs

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The diagram `ψ` is the tensor product of `φ` with the identity of `y`. -/
def IsTensorProduct {S : NUpleSimplicialSpace.{0} 3} (φ : CoherentMap S (C.obj (1 : ℕ)))
    (y : (C.obj (1 : ℕ)).Obj) (ψ : CoherentMap S (C.obj (1 : ℕ))) : Prop :=
  ∃ P : CoherentMap S (C.obj (2 : ℕ)),
    SSet.π₀.mk (image (C.map (SegalGamma.segalMorphism 2 0)) P) = SSet.π₀.mk φ ∧
    SSet.π₀.mk (image (C.map (SegalGamma.segalMorphism 2 1)) P) =
      SSet.π₀.mk (constDiagram S (C.obj (1 : ℕ)) y) ∧
    SSet.π₀.mk (image (C.map foldMorphism) P) = SSet.π₀.mk ψ

/-- `N` is a right module over `α` among the endomorphisms of the unit. -/
def IsRightModuleAtUnit (α : MonadIn C) (N : RightModuleIn C) : Prop :=
  SSet.π₀.mk (restrict monadToRightModule N) = SSet.π₀.mk α ∧
  ∀ w : (moduleCells {0}ᶜ).obj (op (zeroIndex 3)), IsUnitObj C (cellValue N _ w)

/-- `M` is a left module over `β` in the arrows out of `x`. -/
def IsLeftModuleFrom (β : MonadIn C) (x : (C.obj (1 : ℕ)).Obj) (M : LeftModuleIn C) : Prop :=
  SSet.π₀.mk (restrict monadToLeftModule M) = SSet.π₀.mk β ∧
  ∀ w : (moduleCells {2}ᶜ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
    IsEquivalentObj (C.obj (1 : ℕ)) (cellValue M _ w) x

variable {α β : MonadIn C} {x y : (C.obj (1 : ℕ)).Obj} {M : LeftModuleIn C} {N : RightModuleIn C}

/-- The acting monad is the tensor product with the identity of `y`, whatever presents it: a pair is
a right module over `α` at the unit and a left module over that product. -/
theorem isModulePair_iff_of_isTensorProduct (hC : IsSymmetricMonoidalComplete C)
    (hβ : IsTensorProduct α y β) :
    IsModulePair C α x y M N ↔ IsRightModuleAtUnit α N ∧ IsLeftModuleFrom β x M := by
  obtain ⟨P, p₀, p₁, p₂⟩ := hβ
  constructor
  · rintro ⟨h₁, h₂, ⟨Q, q₀, q₁, q₂⟩, h₄⟩
    exact ⟨⟨h₁, h₂⟩, q₂.symm.trans ((π₀_postcomp_congr _ (π₀_eq_of_segalPair hC.1
      (kanComplex_obj hC) (q₀.trans p₀.symm) (q₁.trans p₁.symm))).trans p₂), h₄⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨h₁, h₂, ⟨P, p₀, p₁, p₂.trans h₃.symm⟩, h₄⟩

/-- In the arrows into a unit object the tensor product is the monad itself: the notion is the plain
one of a left and a right module over one monad. -/
theorem isTensorProduct_of_isUnitObj (hC : IsSymmetricMonoidalComplete C) (hy : IsUnitObj C y) :
    IsTensorProduct α y α := by
  let firstIncl : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![1]
  have h₀ : firstIncl ≫ SegalGamma.segalMorphism 2 0 = 𝟙 _ := SegalGamma.hom_ext (by decide)
  have h₁ : firstIncl ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ) :=
    SegalGamma.hom_ext (by decide)
  have hf : firstIncl ≫ foldMorphism = 𝟙 _ := SegalGamma.hom_ext (by decide)
  let P := image (C.map firstIncl) α
  have p : ∀ (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)), firstIncl ≫ f = 𝟙 _ →
      image (C.map f) P = α := fun f e => by
    rw [image, postcomp_postcomp, ← C.map_comp, e, C.map_id, coherentNat.postcomp_id]
    rfl
  refine ⟨P, congrArg SSet.π₀.mk (p _ h₀), ?_, congrArg SSet.π₀.mk (p _ hf)⟩
  rw [image, postcomp_postcomp, ← C.map_comp, h₁, C.map_comp, ← postcomp_postcomp]
  obtain ⟨-, e, he⟩ := hy
  let T : NUpleSimplicialSpace.{0} 3 := NUpleSimplicialSpace.const 3 Δ[0]
  let toT : C.obj (0 : ℕ) ⟶ T :=
    { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hb := (coherentNat.isWeakEquivalence_postcomp_of_levelwise monadShape
    (fun K => isWeakEquivalence_obj_zero_to_stdSimplex_zero hC.1 K (toT.app K))
    (fun K => kanComplex_obj hC _ K) fun _ => kanComplex_stdSimplex_zero).bijective_mapπ₀.1
  refine (π₀_postcomp_congr _ (hb (a₂ := SSet.π₀.mk (constDiagram monadShape _ e)) ?_)).trans ?_
  · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (Subtype.ext (funext fun _ => funext fun _ =>
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  · rw [postcomp_constDiagram]
    exact π₀_constDiagram_eq ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 he)

/-- The tensor product with the identity of `y` exists and is unique up to homotopy. -/
theorem existsUnique_isTensorProduct (hC : IsSymmetricMonoidalComplete C) (α : MonadIn C)
    (y : (C.obj (1 : ℕ)).Obj) :
    ∃ β, IsTensorProduct α y β ∧ ∀ β', IsTensorProduct α y β' → SSet.π₀.mk β' = SSet.π₀.mk β := by
  obtain ⟨P, p₀, p₁⟩ := exists_segalPair hC.1 (kanComplex_obj hC) α
    (constDiagram monadShape (C.obj (1 : ℕ)) y)
  exact ⟨_, ⟨P, p₀, p₁, rfl⟩, fun β' ⟨Q, q₀, q₁, q₂⟩ => q₂.symm.trans (π₀_postcomp_congr _
    (π₀_eq_of_segalPair hC.1 (kanComplex_obj hC) (q₀.trans p₀.symm) (q₁.trans p₁.symm)))⟩

/-- In a pair the object `0` of the left module is `x` and its object `1` is `y`: it lies in the
arrows from `x` to `y`. -/
theorem isEquivalentObj_leftModule (hC : IsSymmetricMonoidalComplete C)
    (h : IsModulePair C α x y M N) (w : (moduleCells {2}ᶜ).obj (op (zeroIndex 3))) :
    IsEquivalentObj (C.obj (1 : ℕ)) (cellValue M _ w) (if w.1.obj 0 = 0 then x else y) := by
  obtain ⟨hN, hu, ⟨P, p₀, p₁, p₂⟩, hx⟩ := h
  split_ifs with h₀
  · exact hx w h₀
  have eq := fun a b => isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) a b
  have h₁ : w.1.obj 0 = 1 := by
    have := w.2 0
    revert h₀ this
    generalize w.1.obj 0 = o
    fin_cases o <;> simp
  have hw : w = (monadToLeftModule.app (op (zeroIndex 3))).app (op ⦋0⦌) monadPoint :=
    Subtype.ext (cell_ext_zero (funext fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0, h₁]
      exact (monadPoint.2 0).symm))
  have hα : IsUnitObj C (cellValue α (op (zeroIndex 3)) monadPoint) := by
    refine IsUnitObj.of_isEquivalentObj (hC.2 _)
      (hu ((monadToRightModule.app (op (zeroIndex 3))).app (op ⦋0⦌) monadPoint)) ((eq _ _).2 ?_)
    have e := π₀_cellValue_congr hN (op (zeroIndex 3)) monadPoint
    rw [cellValue_precomp] at e
    exact e
  have e := π₀_cellValue_congr p₂ (op (zeroIndex 3)) monadPoint
  rw [cellValue_precomp] at e
  rw [hw]
  exact (eq _ _).2 (e.symm.trans (π₀_cellValue_fold hC p₀ p₁ monadPoint hα))

end ModulePairs

section TwoGamma

/-- The object `1` among the cells of the walking right module. -/
abbrev middlePoint : (moduleCells ({0}ᶜ : Set (Fin 3))).obj (op (zeroIndex 3)) :=
  ⟨monadPoint.1, fun i => by rw [show monadPoint.1.obj i = 1 from monadPoint.2 i]; decide⟩

/-- A module among the endomorphisms of the unit is over an algebra at the unit. -/
theorem not_isModuleData_nonunit (y : (twoGamma.obj (1 : ℕ)).Obj)
    (ν : CoherentMap rightModuleShape (twoGamma.obj (1 : ℕ)))
    (R : CoherentMap rightModuleShape (twoGamma.obj (2 : ℕ)))
    (G : CoherentMap moduleShape (twoGamma.obj (1 : ℕ))) :
    ¬ IsModuleData twoGamma
      (constDiagram monadShape _ (gammaConst.ofElement 3 _ (1 : ZMod 2))) y ν R G :=
  fun ⟨h, hu, _⟩ => by
    have e := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := monadShape)
      (G := twoGamma.obj (1 : ℕ)) (op (zeroIndex 3)) monadPoint)) h
    have e₁ : cellValue ν (op (zeroIndex 3)) middlePoint =
        gammaConst.ofElement 3 _ (1 : ZMod 2) := by
      refine eq_of_π₀_eq_twoGamma (Eq.trans (congrArg SSet.π₀.mk ?_)
        (e.trans (congrArg SSet.π₀.mk (cellValue_constDiagram_zero _ monadPoint))))
      exact (congrArg (fun t => t.app (op ⦋0⦌) ν)
        (coherentNat.precomp_evalAt monadToRightModule (op (zeroIndex 3)) monadPoint)).symm
    exact absurd (congrFun ((eq_zero_of_isUnitObj_twoGamma (hu middlePoint)).symm.trans e₁) 0)
      (show ¬ (0 : ZMod 2) = 1 by decide)

/-- The tensor product with the unit changes nothing: the module part over the identity of `0`
does not sit at `1`. -/
theorem not_isModuleData_shift (α : CoherentMap monadShape (twoGamma.obj (1 : ℕ)))
    (ν : CoherentMap rightModuleShape (twoGamma.obj (1 : ℕ)))
    (R : CoherentMap rightModuleShape (twoGamma.obj (2 : ℕ))) :
    ¬ IsModuleData twoGamma α (gammaConst.ofElement 3 _ (0 : ZMod 2)) ν R
      (constDiagram moduleShape _ (gammaConst.ofElement 3 _ (1 : ZMod 2))) :=
  fun ⟨_, hu, h₀, h₁, h₂⟩ => by
    let p : Fin 2 → ZMod 2 := cellValue R (op (zeroIndex 3)) middlePoint
    have post : ∀ (f : twoGamma.obj (2 : ℕ) ⟶ twoGamma.obj (1 : ℕ))
        (φ : CoherentMap rightModuleShape (twoGamma.obj (1 : ℕ))),
        SSet.π₀.mk ((coherentNat.postcomp rightModuleShape f).app (op ⦋0⦌) R) = SSet.π₀.mk φ →
        objMap f p = cellValue φ (op (zeroIndex 3)) middlePoint := fun f φ e => by
      refine eq_of_π₀_eq_twoGamma (Eq.trans (congrArg SSet.π₀.mk ?_) (congrArg (SSet.mapπ₀
        (coherentNat.evalAt (F := rightModuleShape) (G := twoGamma.obj (1 : ℕ)) (op (zeroIndex 3))
          middlePoint)) e))
      exact (congrArg (fun t => t.app (op ⦋0⦌) R)
        (coherentNat.postcomp_evalAt f (op (zeroIndex 3)) middlePoint)).symm
    have e₀ := congrFun (((gammaConst_map_segalMorphism 2 0 p _ _).symm.trans (post _ _ h₀)).trans
      (eq_zero_of_isUnitObj_twoGamma (hu middlePoint))) 0
    have e₁ := congrFun (((gammaConst_map_segalMorphism 2 1 p _ _).symm.trans (post _ _ h₁)).trans
      (cellValue_constDiagram_zero _ middlePoint)) 0
    rw [precomp_constDiagram] at h₂
    have e₂ := congrFun (((gammaConst_map_fold p _ _).symm.trans (post _ _ h₂)).trans
      (cellValue_constDiagram_zero _ middlePoint)) 0
    change p 0 = 0 at e₀
    change p 1 = 0 at e₁
    change p 0 + p 1 = 1 at e₂
    rw [e₀, e₁] at e₂
    exact absurd e₂ (by decide)

/-- In a left module the object `0` is `x`: in the group with two elements the module constant at
`1` is none in the arrows out of `0`. -/
theorem not_isModulePair_wrongLeft (α : CoherentMap monadShape (twoGamma.obj (1 : ℕ)))
    (y : (twoGamma.obj (1 : ℕ)).Obj) (N : CoherentMap rightModuleShape (twoGamma.obj (1 : ℕ))) :
    ¬ IsModulePair twoGamma α (gammaConst.ofElement 3 _ (0 : ZMod 2)) y
      (constDiagram leftModuleShape _ (gammaConst.ofElement 3 _ (1 : ZMod 2))) N :=
  fun ⟨_, _, _, hx⟩ => by
    let v : (moduleCells ({2}ᶜ : Set (Fin 3))).obj (op (zeroIndex 3)) :=
      ⟨MonadModulesCell.restrict (a := ⦋1⦌) (b := ⦋0⦌) (a' := ⦋0⦌) (b' := ⦋0⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) leftLetter.1, fun i => by fin_cases i; decide⟩
    have e₀ := hx v rfl
    rw [cellValue_constDiagram_zero] at e₀
    exact absurd (congrFun (eq_of_isEquivalentObj_const_discrete e₀) 0)
      (show ¬ (1 : ZMod 2) = 0 by decide)

/-- A right module among the endomorphisms of the unit lies at the unit: in the group with two
elements there is none at `1`, even over the monad at `1`. -/
theorem not_isModulePair_nonunit (x y : (twoGamma.obj (1 : ℕ)).Obj)
    (M : CoherentMap leftModuleShape (twoGamma.obj (1 : ℕ))) :
    ¬ IsModulePair twoGamma (constDiagram monadShape _ (gammaConst.ofElement 3 _ (1 : ZMod 2))) x y
      M (constDiagram rightModuleShape _ (gammaConst.ofElement 3 _ (1 : ZMod 2))) :=
  fun ⟨_, hu, _⟩ => by
    have e := eq_zero_of_isUnitObj_twoGamma (hu middlePoint)
    rw [cellValue_constDiagram_zero] at e
    exact absurd (congrFun e 0) (show ¬ (1 : ZMod 2) = 0 by decide)

/-- The two modules are over one algebra: a right module at the unit of the group with two elements
is none over the monad at `1`. -/
theorem not_isModulePair_otherAlgebra (x y : (twoGamma.obj (1 : ℕ)).Obj)
    (M : CoherentMap leftModuleShape (twoGamma.obj (1 : ℕ))) :
    ¬ IsModulePair twoGamma (constDiagram monadShape _ (gammaConst.ofElement 3 _ (1 : ZMod 2))) x y
      M (constDiagram rightModuleShape _ (gammaConst.ofElement 3 _ (0 : ZMod 2))) :=
  fun ⟨h, _⟩ => by
    rw [precomp_constDiagram] at h
    have e := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := monadShape)
      (G := twoGamma.obj (1 : ℕ)) (op (zeroIndex 3)) monadPoint)) h
    refine absurd (congrFun (eq_of_π₀_eq_twoGamma (((congrArg SSet.π₀.mk
      (cellValue_constDiagram_zero _ monadPoint)).symm.trans e).trans
        (congrArg SSet.π₀.mk (cellValue_constDiagram_zero _ monadPoint)))) 0) ?_
    exact (show ¬ (0 : ZMod 2) = 1 by decide)

/-- A left module in the arrows into `y` is acted on over `y`: in the group with two elements the
module constant at `1` is none in the arrows into `0`, whatever presents the action. -/
theorem not_isModulePair_offTarget :
    ¬ IsModulePair twoGamma (constDiagram monadShape _ (gammaConst.ofElement 3 _ (0 : ZMod 2)))
      (gammaConst.ofElement 3 _ (1 : ZMod 2)) (gammaConst.ofElement 3 _ (0 : ZMod 2))
      (constDiagram leftModuleShape _ (gammaConst.ofElement 3 _ (1 : ZMod 2)))
      (constDiagram rightModuleShape _ (gammaConst.ofElement 3 _ (0 : ZMod 2))) :=
  fun ⟨_, _, ⟨P, h₀, h₁, h₂⟩, _⟩ => by
    let p : Fin 2 → ZMod 2 := cellValue P (op (zeroIndex 3)) monadPoint
    have post : ∀ (f : twoGamma.obj (2 : ℕ) ⟶ twoGamma.obj (1 : ℕ))
        (φ : CoherentMap monadShape (twoGamma.obj (1 : ℕ))),
        SSet.π₀.mk ((coherentNat.postcomp monadShape f).app (op ⦋0⦌) P) = SSet.π₀.mk φ →
        objMap f p = cellValue φ (op (zeroIndex 3)) monadPoint := fun f φ e => by
      refine eq_of_π₀_eq_twoGamma (Eq.trans (congrArg SSet.π₀.mk ?_) (congrArg (SSet.mapπ₀
        (coherentNat.evalAt (F := monadShape) (G := twoGamma.obj (1 : ℕ)) (op (zeroIndex 3))
          monadPoint)) e))
      exact (congrArg (fun t => t.app (op ⦋0⦌) P)
        (coherentNat.postcomp_evalAt f (op (zeroIndex 3)) monadPoint)).symm
    have e₀ := congrFun (((gammaConst_map_segalMorphism 2 0 p _ _).symm.trans (post _ _ h₀)).trans
      (cellValue_constDiagram_zero _ monadPoint)) 0
    have e₁ := congrFun (((gammaConst_map_segalMorphism 2 1 p _ _).symm.trans (post _ _ h₁)).trans
      (cellValue_constDiagram_zero _ monadPoint)) 0
    rw [precomp_constDiagram] at h₂
    have e₂ := congrFun (((gammaConst_map_fold p _ _).symm.trans (post _ _ h₂)).trans
      (cellValue_constDiagram_zero _ monadPoint)) 0
    change p 0 = 0 at e₀
    change p 1 = 0 at e₁
    change p 0 + p 1 = 1 at e₂
    rw [e₀, e₁] at e₂
    exact absurd e₂ (by decide)

end TwoGamma

section LengthPairs

open WordLength

/-- The product acts on the regular modules: on the left one, after the tensor product with the
identity of the one object, by `-1` too. -/
theorem exists_isModulePair_lengthMonad (z : space.Obj) :
    ∃ M, IsModulePair gamma lengthMonad z z M (regularRight lengthMonad) ∧
      label (cellValue M (stringIndex 1 twoMorphism) leftAction) = -1 ∧
      label (cellValue (regularRight lengthMonad) (stringIndex 1 twoMorphism) rightAction) =
        -1 := by
  obtain ⟨P, p₀, p₁⟩ := exists_segalPair isSymmetricMonoidal_gamma kanComplex_gamma lengthMonad
    (constDiagram monadShape space z)
  let β := (coherentNat.postcomp monadShape (gamma.map foldMorphism)).app (op ⦋0⦌) P
  refine ⟨regularLeft β, ⟨congrArg SSet.π₀.mk (precomp_regularRight _),
    fun w => isUnitObj_length _,
    ⟨P, p₀, p₁, congrArg SSet.π₀.mk (precomp_regularLeft β).symm⟩,
    fun w _ => isEquivalentObj_length _ _⟩, ?_, ?_⟩
  · refine (congrArg label ((cellValue_precomp _ β _ leftAction).trans
      (congrArg (cellValue β _) (?_ : _ = monadProduct)))).trans ?_
    · refine Subtype.ext (MonadModulesCell.ext_of_val ?_ rfl fun _ _ _ _ _ _ a b e => ?_)
      · funext i
        rfl
      · obtain rfl : a = b := Fin.ext e
        rfl
    · have e₀ := label_eq_of_π₀_eq (π₀_cellValue_congr p₀ (stringIndex 1 twoMorphism) monadProduct)
      have e₁ := label_eq_of_π₀_eq (π₀_cellValue_congr p₁ (stringIndex 1 twoMorphism) monadProduct)
      rw [cellValue_postcomp] at e₀ e₁
      rw [label_monadProduct] at e₀
      rw [label_constDiagram] at e₁
      rw [show β = _ from rfl, cellValue_postcomp, label_fold, e₀, e₁]
      rfl
  · refine (congrArg label ((cellValue_precomp _ lengthMonad _ rightAction).trans
      (congrArg (cellValue lengthMonad _) (?_ : _ = monadProduct)))).trans label_monadProduct
    refine Subtype.ext (MonadModulesCell.ext_of_val ?_ ?_ ?_)
    · funext i
      rfl
    · funext r i j h
      fin_cases r <;> fin_cases i <;> fin_cases j <;> rfl
    · intro r s h i j h' a b e
      fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
        first
          | exact absurd h (by decide)
          | exact absurd h' (by decide)
          | exact congrArg (min · _) e

/-- Coherence of the action counts: with the trivial action there is no pair, though objects and
arrows are the same. -/
theorem not_isModulePair_trivialRight (z : space.Obj) (M : CoherentMap leftModuleShape space) :
    ¬ IsModulePair gamma lengthMonad z z M (constDiagram rightModuleShape space z) :=
  fun ⟨h, _⟩ => by
    rw [precomp_constDiagram] at h
    have e := label_eq_of_π₀_eq (π₀_cellValue_congr h (stringIndex 1 twoMorphism) monadProduct)
    rw [label_constDiagram, label_monadProduct] at e
    exact absurd e (by decide)

/-- On the left too: the trivial action is none over the monad tensored with the identity. -/
theorem not_isModulePair_trivialLeft (z : space.Obj) (N : CoherentMap rightModuleShape space) :
    ¬ IsModulePair gamma lengthMonad z z (constDiagram leftModuleShape space z) N :=
  fun ⟨_, _, ⟨P, p₀, p₁, p₂⟩, _⟩ => by
    rw [precomp_constDiagram] at p₂
    have e₀ := label_eq_of_π₀_eq (π₀_cellValue_congr p₀ (stringIndex 1 twoMorphism) monadProduct)
    have e₁ := label_eq_of_π₀_eq (π₀_cellValue_congr p₁ (stringIndex 1 twoMorphism) monadProduct)
    have e₂ := label_eq_of_π₀_eq (π₀_cellValue_congr p₂ (stringIndex 1 twoMorphism) monadProduct)
    rw [cellValue_postcomp] at e₀ e₁ e₂
    rw [label_monadProduct] at e₀
    rw [label_constDiagram] at e₁ e₂
    rw [label_fold, e₀, e₁] at e₂
    exact absurd e₂ (by decide)

end LengthPairs

section BarResolutions

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {Φ : FinTensorCat.{0, 0, 1} ℂ} {x y : (C.obj (1 : ℕ)).Obj} {α : MonadIn C}
  {M M' : LeftModuleIn C} {N N' : RightModuleIn C} {B B' : BarDiagramIn C x y}

/-- Every arrow `f` from `x` to `y`, as a left module over vector spaces, has the constant bar
resolution at `f` with the unit as right module. -/
theorem isBarResolution_arrow (E : FusEmbedding C) (f : ((C.obj (1 : ℕ)).homSpace x y).Obj) :
    E.IsBarResolution (FinTensorCat.vect ℂ) x y (arrowLeftModule f) (unitRightModule y)
      (constDiagram _ _ f) :=
  ⟨FusTests.isFusionCat_vect,
    isBarDiagram_arrow E.isPart.1 (fun _ hu => isFusionAlgebra_vect_of_isUnitObj E hu) f⟩

/-- The zero category is not fusion, so has no bar resolutions. -/
theorem not_isBarResolution_zero (E : FusEmbedding C) :
    ¬ E.IsBarResolution (FinTensorCat.zero ℂ) x y M N B :=
  fun h => FusTests.not_isFusionCat_zero h.1

/-- Bar resolutions depend on the modules and the diagram up to homotopy alone. -/
theorem isBarResolution_congr (h : E.IsBarResolution Φ x y M N B)
    (eM : SSet.π₀.mk M' = SSet.π₀.mk M) (eN : SSet.π₀.mk N' = SSet.π₀.mk N)
    (eB : SSet.π₀.mk B' = SSet.π₀.mk B) : E.IsBarResolution Φ x y M' N' B' := by
  obtain ⟨hΦ, α, R, G, hα, ⟨h₁, hu, h₂, h₃, h₄⟩, hM, hx, hB⟩ := h
  refine ⟨hΦ, α, R, G, hα, ⟨?_, fun w => ?_, h₂.trans eN.symm, h₃, h₄⟩, hM.trans eM.symm, hx,
    (π₀_postcomp_congr _ eB).trans hB⟩
  · exact (π₀_precomp_congr monadToRightModule eN).trans h₁
  · exact IsUnitObj.of_isEquivalentObj (E.isPart.1.2 _) (hu w)
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 _) _ _).2
        (π₀_cellValue_congr eN (op (zeroIndex 3)) w).symm)

/-- The modules of a bar resolution are a pair over an algebra of the fusion category. -/
theorem exists_isModulePair_of_isBarResolution (h : E.IsBarResolution Φ x y M N B) :
    ∃ α, E.IsFusionAlgebra Φ α ∧ IsModulePair C α x y M N :=
  have eq := fun a b => isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 (1 : ℕ)) a b
  exists_isModulePair_of_isBarDiagram (fun e hz => (eq _ _).2 (e.trans ((eq _ _).1 hz))) h.2

/-- The term `n` of a bar resolution is `N ⊗ Φ^{⊗ n} ⊗ M`: the composite of the arrow of `M`, `n`
times that of the algebra of `Φ` and that of `N`, the last two tensored with the identity of `y`. -/
theorem isBarResolution_term (h : E.IsBarResolution Φ x y M N B) (n : ℕ) :
    ∃ (α β : MonadIn C) (N' : RightModuleIn C),
      E.IsFusionAlgebra Φ α ∧ IsRightModuleAtUnit α N ∧ IsTensorProduct α y β ∧
      IsTensorProduct N y N' ∧
      IsComposite (Fin.cons (cellValue M _ leftLetter)
        (Fin.snoc (fun _ : Fin n => cellValue β _ monadLetter) (cellValue N' _ rightLetter)))
        (barTerm B n) := by
  obtain ⟨-, α, R, G, hα, ⟨h₁, hu, h₂, h₃, h₄⟩, hM, -, hB⟩ := h
  let s : (moduleCells Set.univ).obj (stringIndex (n + 2) arrow) :=
    ⟨BarShapeTests.moduleString n, fun _ => trivial⟩
  refine ⟨α, restrict monadToRightModule (image (C.map foldMorphism) R),
    image (C.map foldMorphism) R, hα, ⟨h₁, hu⟩,
    ⟨restrict monadToRightModule R, ?_, ?_, ?_⟩, ⟨R, h₂, h₃, rfl⟩, cellValue G _ s, fun i => ?_,
    (π₀_barTerm_eq hB n).symm⟩
  · rw [image, restrict, ← precomp_postcomp_app]
    exact (π₀_precomp_congr _ h₂).trans h₁
  · rw [image, restrict, ← precomp_postcomp_app]
    exact (π₀_precomp_congr _ h₃).trans (congrArg SSet.π₀.mk (precomp_constDiagram _ _))
  · rw [image, restrict, ← precomp_postcomp_app]
  refine Fin.cases ?_ (Fin.lastCases ?_ fun i => ?_) i
  · refine (π₀_edge_cellValue G s 0 1 _
      (v := (leftModuleIncl.app (stringIndex 1 arrow)).app (op ⦋0⦌) leftLetter)
      (Subtype.ext (restrict_moduleString_first n))).trans ?_
    have e := π₀_cellValue_congr hM (stringIndex 1 arrow) leftLetter
    rw [cellValue_precomp] at e
    exact e
  · rw [Fin.cons_succ, Fin.snoc_last]
    refine (π₀_edge_cellValue G s _ _ _
      (v := (rightModuleIncl.app (stringIndex 1 arrow)).app (op ⦋0⦌) rightLetter)
      (Subtype.ext (restrict_moduleString_last n))).trans ?_
    have e := π₀_cellValue_congr h₄ (stringIndex 1 arrow) rightLetter
    rw [cellValue_precomp] at e
    exact e.symm
  · rw [Fin.cons_succ, Fin.snoc_castSucc]
    let v : (moduleCells {0}ᶜ).obj (stringIndex 1 arrow) :=
      (monadToRightModule.app (stringIndex 1 arrow)).app (op ⦋0⦌) monadLetter
    refine (π₀_edge_cellValue G s _ _ _
      (v := (rightModuleIncl.app (stringIndex 1 arrow)).app (op ⦋0⦌) v)
      (Subtype.ext (restrict_moduleString_inner n i))).trans ?_
    have e := π₀_cellValue_congr h₄ (stringIndex 1 arrow) v
    rw [cellValue_precomp] at e
    refine e.symm.trans (congrArg SSet.π₀.mk ?_)
    exact (cellValue_precomp monadToRightModule _ _ monadLetter).symm

/-- A bar resolution sends every chain of faces and degeneracies, in any degree, to the value of one
map out of the two modules at the cell of that chain from `0` to `2`, whose 2-morphisms are the
monotone maps of the letters `M, Φ, …, Φ, N` in that order: so the outer faces are the two actions
and the inner ones the product of `Φ`. -/
theorem isBarResolution_chain (h : E.IsBarResolution Φ x y M N B) :
    ∃ G : CoherentMap moduleShape (C.obj (1 : ℕ)),
      SSet.π₀.mk (restrict leftModuleIncl G) = SSet.π₀.mk M ∧
      IsTensorProduct N y (restrict rightModuleIncl G) ∧
      ∀ (K : Fin 2 → SimplexCategory) (σ : ComposableArrows BarIndex (K 0).len),
        SSet.π₀.mk (barValue B K σ) = SSet.π₀.mk (cellValue G (stringIndex 1 K)
          ⟨BarIndex.toModulesCell σ, fun _ => trivial⟩) := by
  obtain ⟨-, α, R, G, -, ⟨-, -, h₂, h₃, h₄⟩, hM, -, hB⟩ := h
  exact ⟨G, hM, ⟨R, h₂, h₃, h₄⟩, π₀_barValue_eq hB⟩

/-- Every left module over a fusion category, in the arrows between any two objects, has a bar
resolution with the regular right module: the one whose colimit is `Φ ⊠_Φ M`. -/
theorem exists_isBarResolution_regularRight (hα : E.IsFusionAlgebra Φ α)
    (hp : IsModulePair C α x y M (regularRight α)) :
    ∃ B, E.IsBarResolution Φ x y M (regularRight α) B :=
  (exists_isBarDiagram_regularRight E.isPart.1 hα hp).imp fun _ h => ⟨hα.1, h⟩

/-- A fusion category that is an algebra object at the unit is, at every object `y`, a pair of
modules over itself with a bar resolution, the one whose colimit is `Φ ⊠_Φ Φ`. -/
theorem exists_isBarResolution_regular (h : E.IsAlgebraObjectAtUnit Φ) (y : (C.obj (1 : ℕ)).Obj) :
    ∃ (α β : MonadIn C) (B : BarDiagramIn C y y), E.IsFusionAlgebra Φ α ∧ IsTensorProduct α y β ∧
      IsModulePair C α y y (regularLeft β) (regularRight α) ∧
      E.IsBarResolution Φ y y (regularLeft β) (regularRight α) B := by
  obtain ⟨-, α, hα⟩ := h
  obtain ⟨P, p₀, p₁, hp⟩ :=
    exists_isModulePair_regular E.isPart.1 (isUnitObj_cellValue_of_isFusionAlgebra E hα) y
  obtain ⟨B, hB⟩ := exists_isBarResolution_regularRight hα hp
  exact ⟨α, _, B, hα, ⟨P, p₀, p₁, rfl⟩, hp, hB⟩

end BarResolutions

section BarDiagramModels

/-- Right modules in the endomorphisms of the unit need a symmetric monoidal structure. -/
theorem not_isBarDiagram_of_not_isSymmetricMonoidal
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : ¬ IsSymmetricMonoidal C)
    (Alg : CoherentMap monadShape (C.obj (1 : ℕ)) → Prop) (x y : (C.obj (1 : ℕ)).Obj)
    (M : CoherentMap leftModuleShape (C.obj (1 : ℕ)))
    (N : CoherentMap rightModuleShape (C.obj (1 : ℕ)))
    (B : CoherentMap (chainShape BarIndex) ((C.obj (1 : ℕ)).homSpace x y)) :
    ¬ IsBarDiagram C Alg x y M N B :=
  fun ⟨_, _, _, _, ⟨_, hu, _⟩, _⟩ =>
    hC (hu ⟨monadPoint.1,
      fun i => by rw [show monadPoint.1.obj i = 1 from monadPoint.2 i]; decide⟩).1

/-- The modules of a bar diagram are over an algebra of the class `Alg`: in the group with two
elements the monad at `1` alone gives none, as it has no module at the unit. -/
theorem not_isBarDiagram_otherAlgebra (x y : (twoGamma.obj (1 : ℕ)).Obj)
    (M : CoherentMap leftModuleShape (twoGamma.obj (1 : ℕ)))
    (N : CoherentMap rightModuleShape (twoGamma.obj (1 : ℕ)))
    (B : CoherentMap (chainShape BarIndex) ((twoGamma.obj (1 : ℕ)).homSpace x y)) :
    ¬ IsBarDiagram twoGamma
      (fun α => α = constDiagram monadShape _ (gammaConst.ofElement 3 _ (1 : ZMod 2)))
      x y M N B := by
  rintro ⟨_, R, G, rfl, h, -⟩
  exact not_isModuleData_nonunit _ _ _ _ h

/-- A bar diagram is the one of its left module: the value at the object `0` of that module is
`x`, so in the group with two elements the module constant at `1` has none from `0`. -/
theorem not_isBarDiagram_wrongLeft (Alg : CoherentMap monadShape (twoGamma.obj (1 : ℕ)) → Prop)
    (y : (twoGamma.obj (1 : ℕ)).Obj) (N : CoherentMap rightModuleShape (twoGamma.obj (1 : ℕ)))
    (B : CoherentMap (chainShape BarIndex)
      ((twoGamma.obj (1 : ℕ)).homSpace (gammaConst.ofElement 3 _ (0 : ZMod 2)) y)) :
    ¬ IsBarDiagram twoGamma Alg (gammaConst.ofElement 3 _ (0 : ZMod 2)) y
      (constDiagram leftModuleShape _ (gammaConst.ofElement 3 _ (1 : ZMod 2))) N B :=
  fun ⟨_, _, G, _, _, hM, hx, _⟩ => by
    let v : (moduleCells ({2}ᶜ : Set (Fin 3))).obj (op (zeroIndex 3)) :=
      ⟨MonadModulesCell.restrict (a := ⦋1⦌) (b := ⦋0⦌) (a' := ⦋0⦌) (b' := ⦋0⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) leftLetter.1, fun i => by fin_cases i; decide⟩
    have e := π₀_cellValue_congr hM (op (zeroIndex 3)) v
    rw [cellValue_precomp, cellValue_constDiagram_zero] at e
    have e₀ := hx ((leftModuleIncl.app (op (zeroIndex 3))).app (op ⦋0⦌) v) rfl
    rw [eq_of_π₀_eq_twoGamma e] at e₀
    exact absurd (congrFun (eq_of_isEquivalentObj_const_discrete e₀) 0)
      (show ¬ (1 : ZMod 2) = 0 by decide)

open OrderModules in
/-- Two modules that are no identities have a bar resolution: in the ordered monoid `ℕ` the arrow
`0 ≤ 1` is a left module over the monad of the unit and makes a pair with the unit as right module,
and the bar resolution is the constant diagram at that arrow. -/
theorem isBarDiagram_twoModules :
    IsModulePair OrderModules.gamma
        (constDiagram monadShape OrderModules.space (OrderModules.point 1))
        (OrderModules.point 1) (OrderModules.point OrderModules.one)
        (coherentNat.ofNatTrans (leftModuleIncl ≫ moduleTrans))
        (constDiagram rightModuleShape _ (OrderModules.point 1)) ∧
      IsBarDiagram OrderModules.gamma
        (fun α => α = constDiagram monadShape OrderModules.space (OrderModules.point 1))
        (OrderModules.point 1) (OrderModules.point OrderModules.one)
        (coherentNat.ofNatTrans (leftModuleIncl ≫ moduleTrans))
        (constDiagram rightModuleShape _ (OrderModules.point 1))
        (constDiagram (chainShape BarIndex) _ OrderModules.arrow) := by
  constructor
  · refine ⟨?_, fun w => ?_, ⟨constDiagram monadShape _ (pair 1 one), ?_, ?_, ?_⟩, fun w hw => ?_⟩
    · exact congrArg SSet.π₀.mk (precomp_constDiagram _ _)
    · erw [cellValue_constDiagram_zero]
      exact isUnitObj_point_one
    · refine congrArg SSet.π₀.mk ((postcomp_constDiagram _ _).trans ?_)
      exact congrArg (constDiagram _ _) (objMap_segalMorphism_zero_pair _ _)
    · refine congrArg SSet.π₀.mk ((postcomp_constDiagram _ _).trans ?_)
      exact congrArg (constDiagram _ _) (objMap_segalMorphism_one_pair _ _)
    · refine congrArg SSet.π₀.mk (((postcomp_constDiagram _ _).trans (congrArg (constDiagram _ _)
        ((objMap_fold_pair _ _).trans (congrArg OrderModules.point
          (one_mul OrderModules.one))))).trans ?_)
      refine Eq.trans ?_ (coherentNat.precomp_ofNatTrans _ _).symm
      refine congrArg coherentNat.ofNatTrans ?_
      ext K Δ w
      refine OrderHom.ext _ _ (funext fun i => MonoidChain.ext_one ?_)
      have hne : (w.1 : MonadModulesCell _ _).obj i ≠ 0 := by
        rw [w.2 i]
        decide
      exact (MonoidChain.ofList_one_entry one).trans
        ((MonoidChain.ofList_one_entry _).trans (if_neg hne)).symm
    · have e : cellValue (coherentNat.ofNatTrans (leftModuleIncl ≫ moduleTrans))
          (op (zeroIndex 3)) w = OrderModules.point 1 := by
        refine (coherentNat.evalAt_ofNatTrans _ _ _).trans (ext_number ?_)
        exact (MonoidChain.ofList_one_entry _).trans ((if_pos hw).trans (number_point 1).symm)
      rw [e]
      exact isEquivalentObj_self _ _
  · refine ⟨_, constDiagram rightModuleShape _ (pair 1 one),
      coherentNat.ofNatTrans moduleTrans, rfl, ⟨?_, fun w => ?_, ?_, ?_, ?_⟩,
      congrArg SSet.π₀.mk (coherentNat.precomp_ofNatTrans _ _), fun w hw => ?_, ?_⟩
    · exact congrArg SSet.π₀.mk (precomp_constDiagram _ _)
    · erw [cellValue_constDiagram_zero]
      exact isUnitObj_point_one
    · refine congrArg SSet.π₀.mk ((postcomp_constDiagram _ _).trans ?_)
      exact congrArg (constDiagram _ _) (objMap_segalMorphism_zero_pair _ _)
    · refine congrArg SSet.π₀.mk ((postcomp_constDiagram _ _).trans ?_)
      exact congrArg (constDiagram _ _) (objMap_segalMorphism_one_pair _ _)
    · refine congrArg SSet.π₀.mk (((postcomp_constDiagram _ _).trans (congrArg (constDiagram _ _)
        ((objMap_fold_pair _ _).trans (congrArg OrderModules.point
          (one_mul OrderModules.one))))).trans ?_)
      refine Eq.trans ?_ (coherentNat.precomp_ofNatTrans _ _).symm
      refine congrArg coherentNat.ofNatTrans ?_
      ext K Δ w
      refine OrderHom.ext _ _ (funext fun i => MonoidChain.ext_one ?_)
      have hne : (w.1 : MonadModulesCell _ _).obj i ≠ 0 := w.2 i
      exact (MonoidChain.ofList_one_entry one).trans
        ((MonoidChain.ofList_one_entry _).trans (if_neg hne)).symm
    · have e : cellValue (coherentNat.ofNatTrans moduleTrans) (op (zeroIndex 3)) w =
          OrderModules.point 1 := by
        refine (coherentNat.evalAt_ofNatTrans moduleTrans _ _).trans (ext_number ?_)
        exact (MonoidChain.ofList_one_entry _).trans ((if_pos hw).trans (number_point 1).symm)
      rw [e]
      exact isEquivalentObj_self _ _
    · refine congrArg SSet.π₀.mk ((postcomp_constDiagram _ _).trans ?_)
      refine Eq.trans ?_ (coherentNat.precomp_ofNatTrans barIncl
        (Functor.whiskerLeft arrowIndexFunctor moduleTrans)).symm
      refine congrArg coherentNat.ofNatTrans ?_
      ext K Δ σ
      refine OrderHom.ext _ _ (funext fun i => MonoidChain.ext_one ?_)
      exact (exists_arrow.choose_spec i).trans (MonoidChain.ofList_one_entry _).symm

/-- In the ordered monoid `ℕ` all that fusion tensor cocompleteness asks holds for the monads of the
unit: every left and right module have a bar diagram, and its simplicial object has a colimit that
composition preserves. -/
theorem hasPreservedColimit_order {α : MonadIn OrderModules.gamma} {x y : OrderModules.space.Obj}
    {M : LeftModuleIn OrderModules.gamma} {N : RightModuleIn OrderModules.gamma}
    (h : IsModulePair OrderModules.gamma α x y M N) :
    (∃ B, IsBarDiagram OrderModules.gamma (fun _ => True) x y M N B) ∧
      ∀ B : BarDiagramIn OrderModules.gamma x y,
        HasPreservedColimit OrderModules.space (chainShapeMap WithTerminal.incl)
          (simplicialObject B) := by
  have le : ∀ {a b : OrderModules.space.Obj}, (OrderModules.space.homSpace a b).Obj →
      OrderModules.number a ≤ OrderModules.number b := fun f => OrderModules.number_le_of_hom f
  refine ⟨exists_isBarDiagram_order h, fun B => ?_⟩
  have hxy := le ((coherentNat.evalAt (F := chainShape BarIndex) (op (zeroIndex 2))
    (ComposableArrows.mk₀ (show BarIndex from (0 : ℕ)))).app (op ⦋0⦌) B)
  exact hasPreservedColimit_of_isTerminal (nonempty_isTerminal_order hxy)
    (fun z g => nonempty_isTerminal_order (hxy.trans (le g)))
    fun z k => nonempty_isTerminal_order ((le k).trans hxy)

end BarDiagramModels

section LengthBarDiagrams

open WordLength

/-- The regular modules over the monad with product `-1` have a bar diagram. -/
theorem exists_isBarDiagram_lengthMonad (z : space.Obj) :
    ∃ M D, IsBarDiagram gamma (fun α => SSet.π₀.mk α = SSet.π₀.mk lengthMonad) z z M
      (regularRight lengthMonad) D := by
  obtain ⟨P, p₀, p₁⟩ := exists_segalPair isSymmetricMonoidal_gamma kanComplex_gamma lengthMonad
    (constDiagram monadShape space z)
  let r : rightModuleShape ⟶ monadShape :=
    relabel toMiddle monotone_const toMiddle_spec (fun _ _ => rfl)
  let t : moduleShape ⟶ monadShape :=
    relabel toMiddle monotone_const toMiddle_spec (fun _ _ => rfl)
  let G := (coherentNat.precomp t space).app (op ⦋0⦌)
    ((coherentNat.postcomp monadShape (gamma.map foldMorphism)).app (op ⦋0⦌) P)
  have obj : ∀ a b : space.Obj, SSet.π₀.mk a = SSet.π₀.mk b := fun a b =>
    congrArg SSet.π₀.mk (subsingleton_obj.elim a b)
  obtain ⟨D, hD⟩ := exists_barPart_lift (kanComplex_gamma _) (x := z) (y := z) G
    (fun _ _ => obj _ _) fun _ _ => obj _ _
  refine ⟨(coherentNat.precomp leftModuleIncl space).app (op ⦋0⦌) G, D, lengthMonad,
    (coherentNat.precomp r _).app (op ⦋0⦌) P, G, rfl,
    ⟨congrArg SSet.π₀.mk (precomp_regularRight _), fun w => isUnitObj_length _,
      ?_, ?_, ?_⟩, rfl, fun w _ => isEquivalentObj_length _ _, hD⟩
  · rw [← precomp_postcomp_app]
    exact π₀_precomp_congr r p₀
  · rw [← precomp_postcomp_app]
    exact (π₀_precomp_congr r p₁).trans (congrArg SSet.π₀.mk (precomp_constDiagram _ _))
  · rw [← precomp_postcomp_app, show G = _ from rfl, precomp_precomp]
    exact congrArg SSet.π₀.mk (congrArg (fun i => (coherentNat.precomp i space).app (op ⦋0⦌)
      ((coherentNat.postcomp monadShape (gamma.map foldMorphism)).app (op ⦋0⦌) P))
      (incl_relabel _ _ _ _ _).symm)

/-- In any bar diagram the last face acts on the right module: it has the label of the action. -/
theorem label_lastFace_of_isBarDiagram {Alg : CoherentMap monadShape space → Prop}
    {x y : space.Obj} {M : CoherentMap leftModuleShape space}
    {N : CoherentMap rightModuleShape space}
    {B : CoherentMap (chainShape BarIndex) (space.homSpace x y)}
    (h : IsBarDiagram gamma Alg x y M N B) :
    label (barValue B twoMorphism
        (ComposableArrows.mk₁ (intervals.map (SimplexCategory.δ (1 : Fin 2)).op))) =
      label (cellValue N (stringIndex 1 twoMorphism) rightAction) := by
  obtain ⟨α, R, G, -, ⟨-, -, h₀, h₁, h₂⟩, -, -, hD⟩ := h
  have hf : intervals.map (SimplexCategory.δ (1 : Fin 2)).op = rightFace :=
    BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun a =>
      (intervals_face 1 a).trans (by fin_cases a <;> rfl)))
  rw [hf]
  refine (label_eq_of_π₀_eq (π₀_barValue_eq hD _ _)).trans ?_
  let w : (moduleCells Set.univ).obj (stringIndex 2 twoMorphism) :=
    ⟨rightActionString, fun _ => trivial⟩
  have hw : (moduleCells Set.univ).map (edgeIndex twoMorphism 0 2 (by decide)) w =
      ⟨BarIndex.toModulesCell (ComposableArrows.mk₁ rightFace), fun _ => trivial⟩ := by
    refine Subtype.ext (MonadModulesCell.ext_of_val ?_ ?_ ?_)
    · funext i
      fin_cases i <;> rfl
    · funext r i j h
      fin_cases r <;> fin_cases i <;> fin_cases j <;> rfl
    · intro r s h i j h' a b e'
      obtain rfl | hne := eq_or_ne r s
      · rw [MonadModulesCell.map_refl]
        exact e'.trans (congrArg Fin.val (MonadModulesCell.map_refl _ r i j h' b).symm)
      · fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
          first
            | exact absurd rfl hne
            | exact absurd h (by decide)
            | exact absurd h' (by decide)
            | exact absurd a.isLt (Nat.not_lt_zero _)
            | exact congrArg (min · _) e'
  have eF : (moduleCells Set.univ).map (edgeIndex twoMorphism 0 1 (by decide)) w =
      (moduleCells Set.univ).map identityIndex ⟨leftLetter.1, fun _ => trivial⟩ := by
    refine Subtype.ext (MonadModulesCell.ext_of_val ?_ ?_ ?_)
    · funext i
      fin_cases i <;> rfl
    · funext r i j h
      fin_cases r <;> fin_cases i <;> fin_cases j <;> rfl
    · intro r s h i j h' a b e'
      fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
        first
          | exact absurd h (by decide)
          | exact absurd h' (by decide)
          | exact (Nat.min_eq_left (Nat.le_sub_one_of_lt a.isLt)).trans e'
  have e₂ := label_eq_of_π₀_eq (π₀_cellValue_congr h₂ (stringIndex 1 twoMorphism) rightAction)
  have e₀ := label_eq_of_π₀_eq (π₀_cellValue_congr h₀ (stringIndex 1 twoMorphism) rightAction)
  have e₁ := label_eq_of_π₀_eq (π₀_cellValue_congr h₁ (stringIndex 1 twoMorphism) rightAction)
  rw [cellValue_postcomp] at e₀ e₁ e₂
  rw [label_constDiagram] at e₁
  rw [label_fold, e₀, e₁, cellValue_precomp, add_zero] at e₂
  have eS : (moduleCells Set.univ).map (edgeIndex twoMorphism 1 2 (by decide)) w =
      (rightModuleIncl.app (stringIndex 1 twoMorphism)).app (op ⦋0⦌) rightAction := rfl
  have k₀ := label_eq_of_π₀_eq (π₀_edge_cellValue G w 0 2 (by decide) hw)
  have k₁ := label_eq_of_π₀_eq (π₀_edge_cellValue G w 0 1 (by decide) eF)
  have k₂ := label_eq_of_π₀_eq (π₀_edge_cellValue G w 1 2 (by decide) eS)
  have k₃ := label_eq_of_π₀_eq (π₀_cellValue_map G identityIndex
    (⟨leftLetter.1, fun _ => trivial⟩ : (moduleCells Set.univ).obj (stringIndex 1 arrow)))
  refine k₀.symm.trans ((label_edge _).trans ?_)
  rw [k₁, k₂, k₃, ← e₂]
  exact (congrArg (· + _) (label_identityOn _)).trans (zero_add _)

/-- The module data fix the faces: the constant diagram, whatever its arrow, is no bar diagram of
the regular modules over the monad with product `-1`, which have one. -/
theorem not_isBarDiagram_constDiagram {Alg : CoherentMap monadShape space → Prop} (z : space.Obj)
    (M : CoherentMap leftModuleShape space) (f : (space.homSpace z z).Obj) :
    ¬ IsBarDiagram gamma Alg z z M (regularRight lengthMonad)
      (constDiagram (chainShape BarIndex) (space.homSpace z z) f) := fun h => by
  have e := label_lastFace_of_isBarDiagram h
  obtain ⟨-, -, -, hN⟩ := exists_isModulePair_lengthMonad z
  rw [hN, barValue_constDiagram] at e
  exact absurd ((label_identityOn _).symm.trans e) (by decide)

end LengthBarDiagrams

section Cocompleteness

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {Φ : FinTensorCat.{0, 0, 1} ℂ} {x y z : (C.obj (1 : ℕ)).Obj} {α : MonadIn C}
  {M : LeftModuleIn C} {N : RightModuleIn C} {B : BarDiagramIn C x y}

/-- The inclusion of the shape of simplicial objects in that of their cocones. -/
abbrev coconeShape : chainShape SimplexCategoryᵒᵖ ⟶ chainShape (WithTerminal SimplexCategoryᵒᵖ) :=
  chainShapeMap WithTerminal.incl

/-- The hypothesis of Remark 1.26 suffices: the simplicial objects in the arrows between any two
objects have colimits, which composition preserves. -/
theorem isFusionTensorCocomplete_of_forall (E : FusEmbedding C)
    (h : ∀ (x y : (C.obj (1 : ℕ)).Obj)
      (D : CoherentMap (chainShape SimplexCategoryᵒᵖ) ((C.obj (1 : ℕ)).homSpace x y)),
      HasPreservedColimit (C.obj (1 : ℕ)) coconeShape D) :
    E.IsFusionTensorCocomplete :=
  ⟨E.isPart.1, fun _ _ _ _ _ _ _ _ _ _ _ => h _ _ _⟩

/-- Cocompleteness gives every bar resolution a preserved colimit: the modules are over an algebra
of the fusion category. -/
theorem hasPreservedColimit_of_isBarResolution (h : E.IsFusionTensorCocomplete)
    (hB : E.IsBarResolution Φ x y M N B) :
    HasPreservedColimit (C.obj (1 : ℕ)) coconeShape (simplicialObject B) :=
  have ⟨_, hα, hp⟩ := exists_isModulePair_of_isBarResolution hB
  h.2 _ hα.1 _ _ _ _ _ _ hα hp hB

/-- So `Φ ⊠_Φ M` exists for every left module `M` over a fusion category. -/
theorem exists_regularTensorProduct (h : E.IsFusionTensorCocomplete) (hα : E.IsFusionAlgebra Φ α)
    (hp : IsModulePair C α x y M (regularRight α)) :
    ∃ B : BarDiagramIn C x y, E.IsBarResolution Φ x y M (regularRight α) B ∧
      ∃ c, IsColimitOf coconeShape (simplicialObject B) c :=
  have ⟨B, hB⟩ := exists_isBarResolution_regularRight hα hp
  ⟨B, hB, (hasPreservedColimit_of_isBarResolution h hB).1⟩

/-- Over vector spaces cocompleteness is about the constant simplicial objects: they have preserved
colimits. -/
theorem hasPreservedColimit_constDiagram (h : E.IsFusionTensorCocomplete)
    (f : ((C.obj (1 : ℕ)).homSpace x y).Obj) :
    HasPreservedColimit (C.obj (1 : ℕ)) coconeShape
      (constDiagram (chainShape SimplexCategoryᵒᵖ) _ f) :=
  precomp_constDiagram (chainShapeMap intervals) f ▸
    hasPreservedColimit_of_isBarResolution h (isBarResolution_arrow E f)

end Cocompleteness

end HigherFusion.FusionTensorTests

end
