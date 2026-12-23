import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Ingressive
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.InfinityCat.TwistedArrow.Symmetry
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Opposite diagrams of pairs

The mapping objects of the simplicial category of pairs are Kan complexes, so restricting families
over `⦋n⦌ᵒᵖ ⋆ ⦋n⦌` to either half is a trivial fibration of mapping objects.  Hence every diagram of
pairs is the opposite of a diagram and has an opposite.

## Main results

* `ComplementaryLemmas.kanComplex_pairHom`
* `ComplementaryLemmas.exists_isOppositeDiagram`, `ComplementaryLemmas.exists_isOppositeDiagram_left`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat

namespace ComplementaryLemmas

variable (P Q : Pair.{u})

/-- The functor that a vertex of a simplex of the space of functors is. -/
noncomputable abbrev vertexFunctor {P Q : Pair.{u}} {d : SimplexCategoryᵒᵖ}
    (σ : (sHom (pairCategory.obj P) (pairCategory.obj Q)).obj d) (v : ⦋0⦌ ⟶ d.unop) :
    P.carrier ⟶ Q.carrier :=
  (homEquiv' (pairCategory.obj P) (pairCategory.obj Q)).symm ((sHom _ _).map v.op σ)

/-- The functors at two vertices of a simplex of the space of functors are naturally equivalent. -/
theorem areNaturallyEquivalent_vertexFunctor {P Q : Pair.{u}} {d : SimplexCategoryᵒᵖ}
    (σ : (sHom (pairCategory.obj P) (pairCategory.obj Q)).obj d) {v w : ⦋0⦌ ⟶ d.unop}
    (h : v.toOrderHom 0 ≤ w.toOrderHom 0) :
    AreNaturallyEquivalent (vertexFunctor σ v) (vertexFunctor σ w) := by
  refine CatTransfer.areNaturallyEquivalent_of_edge (X := pairCategory.obj P)
    (Y := pairCategory.obj Q) ((sHom _ _).map (SimplexCategory.mkOfLe _ _ h).op σ) ?_ ?_
  · rw [Equiv.apply_symm_apply]
    refine
      (Functor.map_comp_apply (sHom (pairCategory.obj P) (pairCategory.obj Q)) _ _ σ).symm.trans ?_
    exact congrArg (fun φ => (sHom _ _).map (Quiver.Hom.op φ) σ)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl)))
  · rw [Equiv.apply_symm_apply]
    refine
      (Functor.map_comp_apply (sHom (pairCategory.obj P) (pairCategory.obj Q)) _ _ σ).symm.trans ?_
    exact congrArg (fun φ => (sHom _ _).map (Quiver.Hom.op φ) σ)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl)))

/-- The functors of pairs form a union of components of the space of functors. -/
theorem isComponentwise_pairHom : (pairCategory.hom P Q).IsComponentwise := by
  intro d σ θ h v a ha
  have := Q.quasicategory
  have hθ : Q.ingressive.mem ((vertexFunctor σ θ.unop).app _ a) := h (𝟙 _) a ha
  change Q.ingressive.mem ((vertexFunctor σ v).app _ a)
  rcases le_total (v.toOrderHom 0) (θ.unop.toOrderHom 0) with hl | hl
  · exact (ingressive_app_iff _ (areNaturallyEquivalent_vertexFunctor σ hl) a).2 hθ
  · exact (ingressive_app_iff _ (areNaturallyEquivalent_vertexFunctor σ hl) a).1 hθ

/-- The space of functors of pairs is a Kan complex. -/
instance kanComplex_pairHom : KanComplex (pairCategory.hom P Q : SSet.{u}) := by
  have := P.quasicategory
  have := Q.quasicategory
  have : KanComplex (sHom (pairCategory.obj P) (pairCategory.obj Q) : SSet.{u}) :=
    kanComplex_core_of_innerHorns (sHom P.carrier Q.carrier)
  exact (isComponentwise_pairHom P Q).kanComplex

/-- Restricting families of functors of pairs over `⦋n⦌ᵒᵖ ⋆ ⦋n⦌` to `⦋n⦌` is a trivial fibration. -/
theorem rlp_target : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
    (CoherentNerve.mapOfEnriched (TwistedMaps.target pairCategory.{u}.Obj)) :=
  CoherentNerve.rlp_monomorphisms_mapOfEnriched _ Function.surjective_id fun X Y =>
    @SSet.TwistedArrow.rlp_target _ (kanComplex_pairHom X Y)

/-- A map to the target of a trivial fibration lifts. -/
theorem exists_lift_of_rlp {K X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f) (F : K ⟶ Y) :
    ∃ H : K ⟶ X, H ≫ f = F := by
  have := hf (⊥ : K.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : K.Subcomplex).ι f F :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- **Every diagram of pairs has an opposite.** -/
theorem exists_isOppositeDiagram {K : SSet.{u + 1}} (F : K ⟶ PairInfty.{u}) :
    ∃ G, IsOppositeDiagram F G := by
  obtain ⟨H, hH⟩ := exists_lift_of_rlp rlp_target F
  exact ⟨_, H, hH, rfl⟩

/-! ### Opposites of families -/

/-- The opposite of a family of maps is what the family does, read backwards. -/
theorem opMaps_app {A B : SSet.{u}} {d c : SimplexCategoryᵒᵖ} (x : (sHom A B).op.obj d)
    (f : d ⟶ c) (a : A.op.obj c) :
    ((opMaps A B).app d x).app c f a =
      opObjEquiv.symm ((opObjEquiv x).app (op c.unop) (SimplexCategory.rev.map f.unop).op
        (opObjEquiv a)) :=
  rfl

/-- Maps of opposites are opposites of maps, in families. -/
instance isIso_opMaps (A B : SSet.{u}) : IsIso (opMaps A B) := by
  have : ∀ d, IsIso ((opMaps A B).app d) := fun d => (isIso_iff_bijective _).2 ⟨fun x y h => ?_,
    fun z => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · refine opObjEquiv.injective (Functor.functorHom_ext fun c f => ?_)
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    have := congrArg (fun w : (sHom A.op B.op).obj d =>
      opObjEquiv (w.app c (SimplexCategory.rev.map f.unop).op (opObjEquiv.symm a))) h
    simp only [opMaps_app, SimplexCategory.rev_map_rev_map, Quiver.Hom.unop_op,
      Equiv.apply_symm_apply] at this
    exact this
  · let x : (sHom A B).obj d :=
      { app := fun c f => ↾fun a => opObjEquiv (z.app c (SimplexCategory.rev.map f.unop).op
          (opObjEquiv.symm a))
        naturality := fun {c c'} φ f => by
          refine ConcreteCategory.hom_ext _ _ fun a => ?_
          have h := ConcreteCategory.congr_hom (z.naturality (SimplexCategory.rev.map φ.unop).op
            (SimplexCategory.rev.map f.unop).op) (opObjEquiv.symm a)
          have hA : A.op.map (SimplexCategory.rev.map φ.unop).op (opObjEquiv.symm a) =
              opObjEquiv.symm (A.map φ a) := by
            rw [op_map, Quiver.Hom.unop_op, SimplexCategory.rev_map_rev_map]
            rfl
          have hB : ∀ b, B.op.map (SimplexCategory.rev.map φ.unop).op b =
              opObjEquiv.symm (B.map φ (opObjEquiv b)) := fun b => by
            rw [op_map, Quiver.Hom.unop_op, SimplexCategory.rev_map_rev_map]
            rfl
          have hf : (SimplexCategory.rev.map (f ≫ φ).unop).op =
              (SimplexCategory.rev.map f.unop).op ≫ (SimplexCategory.rev.map φ.unop).op := by
            rw [unop_comp, Functor.map_comp, op_comp]
          change opObjEquiv (z.app c' (SimplexCategory.rev.map (f ≫ φ).unop).op
            (opObjEquiv.symm (A.map φ a))) = B.map φ (opObjEquiv (z.app c
              (SimplexCategory.rev.map f.unop).op (opObjEquiv.symm a)))
          rw [hf, ← hA]
          exact (congrArg opObjEquiv h).trans (congrArg opObjEquiv (hB _)) }
    refine ⟨opObjEquiv.symm x, Functor.functorHom_ext fun c f => ?_⟩
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    refine (opMaps_app (opObjEquiv.symm x) f a).trans ?_
    change z.app c (SimplexCategory.rev.map (SimplexCategory.rev.map f.unop)).op a = z.app c f a
    rw [SimplexCategory.rev_map_rev_map, Quiver.Hom.op_unop]

/-- A family of maps is invertible if its opposite is. -/
theorem opObjEquiv_mem_core {A B : SSet.{u}} {d : SimplexCategoryᵒᵖ} {y : (sHom A B).op.obj d}
    (hy : (opMaps A B).app d y ∈ (core (sHom A.op B.op)).obj d) :
    opObjEquiv y ∈ (core (sHom A B)).obj d := fun e => by
  let i : sHom A.op B.op ⟶ (sHom A B).op := inv (opMaps _ _)
  have he := (hy (SimplexCategory.rev.map e)).map i
  refine (isInvertibleEdge_opEdge_iff (Edge.mk' _)).1 (isInvertibleEdge_of_edge_eq ?_ he)
  have hi : i.app d ((opMaps A B).app d y) = y :=
    congrArg (fun φ : (sHom A B).op ⟶ _ => φ.app d y) (IsIso.hom_inv_id (opMaps A B))
  refine ((NatTrans.naturality_apply i (SimplexCategory.rev.map e).op _).trans
    (congrArg ((sHom A B).op.map (SimplexCategory.rev.map e).op) hi)).trans ?_
  exact congrArg (fun φ => opObjEquiv.symm ((sHom A B).map (Quiver.Hom.op φ) (opObjEquiv y)))
    (SimplexCategory.rev_map_rev_map e)

/-- Functors of opposite pairs are opposites of functors of pairs, in families. -/
instance isIso_pairOpMaps : IsIso (pairOpMaps P Q) := by
  have : ∀ d, IsIso ((pairOpMaps P Q).app d) := fun d => (isIso_iff_bijective _).2
    ⟨fun x y h => ?_, fun ⟨⟨z, hz⟩, hz'⟩ => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · have h' := ((isIso_iff_bijective ((opMaps P.carrier Q.carrier).app d)).1 inferInstance).1
      (congrArg (fun w => w.1.1) h)
    exact opObjEquiv.injective (Subtype.ext (Subtype.ext (congrArg opObjEquiv h')))
  · obtain ⟨y, rfl⟩ := ((isIso_iff_bijective ((opMaps P.carrier Q.carrier).app d)).1
      inferInstance).2 z
    have hy := opObjEquiv_mem_core hz
    refine ⟨opObjEquiv.symm ⟨⟨opObjEquiv y, hy⟩, fun v a ha => ?_⟩, rfl⟩
    exact (congrArg (fun v' => Q.ingressive.mem ((vertexFunctor (P := P) (Q := Q)
      ⟨opObjEquiv y, hy⟩ v').app _ a)) (SimplexCategory.rev_map_rev_map v)).mp
        (hz' (SimplexCategory.rev.map v) (opObjEquiv.symm a) ha)

/-- An edge whose opposite is an equivalence is an equivalence, and conversely. -/
theorem isEquivalenceEdge_op_iff {C : SSet.{u}} [C.Quasicategory] (e : C.op _⦋1⦌) :
    IsEquivalenceEdge e ↔ IsEquivalenceEdge (opObjEquiv e) := by
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  refine ⟨isEquivalenceEdge_op, fun h => (isInvertibleEdge_iff_isIso_homMk (Edge.mk' e)).1 ?_⟩
  let f := Edge.mk' (opObjEquiv e)
  exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_of_edge_eq (f := opEdge f) rfl
    ((isInvertibleEdge_opEdge_iff f).2 ((isInvertibleEdge_iff_edge f).2
      ((isInvertibleEdge_iff_isIso_homMk f).2 h))))

/-- Pairs with the same underlying infinity-category and the same ingressive edges are equal. -/
theorem pair_ext {P Q : Pair.{u}} (h : P.carrier = Q.carrier)
    (hm : ∀ a b, a ≍ b → (P.ingressive.mem a ↔ Q.ingressive.mem b)) : P = Q := by
  obtain ⟨X, hX, ⟨I, _, _⟩⟩ := P
  obtain ⟨Y, hY, ⟨J, _, _⟩⟩ := Q
  obtain rfl : X = Y := h
  obtain rfl : I = J := funext fun e => propext (hm e e HEq.rfl)
  rfl

/-- The opposite of the opposite of a simplicial set is the simplicial set. -/
theorem op_op (X : SSet.{u}) : X.op.op = X :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq <|
    congrArg (fun φ => X.map (Quiver.Hom.op φ)) (SimplexCategory.rev_map_rev_map f.unop)

/-- The opposite of the opposite of a pair is the pair. -/
theorem pairOp_pairOp (P : Pair.{u}) : pairOp (pairOp P) = P :=
  pair_ext (op_op P.carrier) fun a b h => by
    obtain rfl : (show P.carrier _⦋1⦌ from a) = b := eq_of_heq h
    exact Iff.rfl

/-- Passing to opposites is a trivial fibration. -/
theorem rlp_opposite : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
    (CoherentNerve.mapOfEnriched TwistedMaps.opposite.{u}) :=
  CoherentNerve.rlp_monomorphisms_mapOfEnriched _ (fun P => ⟨pairOp P, pairOp_pairOp P⟩)
    fun X Y => by
      have hi : IsIso (pairOpMaps X Y) := isIso_pairOpMaps X Y
      have h := ((MorphismProperty.monomorphisms SSet.{u}).rlp.cancel_right_of_respectsIso
        (twistedDiagonal _ ≫ fst _ _) (pairOpMaps X Y)).2
          (@SSet.TwistedArrow.rlp_source _ (kanComplex_pairHom X Y))
      rw [Category.assoc] at h
      exact h

/-- **Every diagram of pairs is the opposite of one.** -/
theorem exists_isOppositeDiagram_left {K : SSet.{u + 1}} (G : K ⟶ PairInfty.{u}) :
    ∃ F, IsOppositeDiagram F G := by
  obtain ⟨H, hH⟩ := exists_lift_of_rlp rlp_opposite G
  exact ⟨_, H, rfl, hH⟩

end ComplementaryLemmas
