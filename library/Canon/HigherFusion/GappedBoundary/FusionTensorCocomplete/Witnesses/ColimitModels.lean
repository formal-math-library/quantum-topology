import Canon.HigherCat.CompositionFunctor.Sanity
import Canon.HigherCat.HomotopyFiberProduct.Sanity
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.ModulePairs
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.LevelwiseTerminal
import Canon.Lemmas.HigherFusion.GappedBoundary.LabelledColimit
import Canon.Lemmas.HigherFusion.GappedBoundary.OrderColimit
import Canon.Lemmas.HigherFusion.GappedBoundary.OrderJoin
import Mathlib.Data.ZMod.Basic

/-!
# Diagrams in small spaces and lifts to composition witnesses

Values of diagrams in `false ≤ true`, in a category and in the 2-category with one arrow and two
endomorphisms of it, diagrams in spaces with terminal levels, and lifts of diagrams of arrows to
their composites with a given arrow.

## Main results

* `HigherFusion.ColimitModels.exists_isColimitOf_of_isTerminal`: in a space with terminal levels
  every diagram has a colimit.
* `HigherFusion.ColimitModels.exists_postSpace_lift`,
  `HigherFusion.ColimitModels.exists_preSpace_lift`: lifts to composition witnesses.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

open CategoryTheory.Limits (IsTerminal PullbackCone)

noncomputable section

namespace HigherFusion.ColimitModels

open ModulePairs

open FusEmbedding.IsFusionTensorCocomplete (postSpace preSpace)

section Join

open OrderJoin

/-- The constant diagram at `t` has value `t` at every element. -/
theorem bit_constDiagram {P : Type} [Preorder P] (t : Bool) (p : P) :
    bit p (functorObj (constDiagram (shape P) BoolOrder.orderSpace (ComposableArrows.mk₀ t))) =
      t := by
  refine (congrArg (fun c : ComposableArrows Bool 0 => c.obj 0) ((congrArg (fun θ => θ.app (op ⦋0⦌)
    (constDiagram (shape P) BoolOrder.orderSpace (ComposableArrows.mk₀ t)))
      (coherentNat.precomp_evalAt
        (fst (shape P) (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj (zeroIndex 1)))
          (G := BoolOrder.orderSpace) (op (zeroIndex 1)) (topCell p (op (zeroIndex 1))))).trans
    ((coherentNat.evalAt_ofNatTrans _ _ _).trans ?_))).trans
      (rfl : (ComposableArrows.mk₀ t).obj 0 = t)
  change (SSet.stdSimplex.isTerminalObj₀.from _ ≫
    SSet.const ((BoolOrder.orderSpace.map (toZero (zeroIndex 1)).op).app (op ⦋0⦌)
      (ComposableArrows.mk₀ t))).app (op ⦋0⦌) _ = _
  rw [SSet.comp_const]
  refine (const_app_zero_eq _ _).trans ?_
  exact ComposableArrows.ext₀ rfl

end Join

section TwoCells

/-- Diagrams on the empty shape in any 2-uple simplicial space form a point. -/
theorem nonempty_isTerminal_emptyPairs {X : NUpleSimplicialSpace.{0} 2}
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    Nonempty (IsTerminal ((coherentHom (𝟭 _)
      (NUpleSimplicialSpace.const 2 (discrete.obj PEmpty)) X).obj K)) := by
  refine ⟨IsTerminal.ofUniqueHom (fun W =>
    { app := fun Δ => ↾fun _ => ⟨fun n σ =>
        { app := fun Δ' => ↾fun p => (p.1.1 : PEmpty).elim
          naturality := fun _ _ _ => by ext p; exact (p.1.1 : PEmpty).elim }, fun _ _ _ _ => by
        ext Δ' p; exact (p.1.1 : PEmpty).elim⟩
      naturality := fun _ _ _ => by
        ext; exact Subtype.ext (funext fun n => funext fun σ => by
          ext Δ' p; exact (p.1.1 : PEmpty).elim) }) fun W m => ?_⟩
  ext Δ w
  exact Subtype.ext (funext fun n => funext fun σ => by
    ext Δ' p; exact (p.1.1 : PEmpty).elim)

/-- The 2-category with one object, one arrow and two endomorphisms of that arrow. -/
abbrev twoCellSpace : NUpleSimplicialSpace.{0} 2 := barSet 2 (ZMod 2) ⋙ discrete

/-- The value of a diagram on the point there at the top cell. -/
abbrev evalCube (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (coherentHom (𝟭 _) (NUpleSimplicialSpace.const 2 (discrete.obj PUnit)) twoCellSpace).obj K ⟶
      twoCellSpace.obj K :=
  coherentNat.evalAt (F := NUpleSimplicialSpace.const 2 (discrete.obj PUnit) ⊗
      (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 2).obj K.unop))
    (G := twoCellSpace) K ((PUnit.unit, ULift.up (Quot.mk _ (𝟙 K.unop))))

/-- A diagram on the point there is determined by its value at the top cell. -/
theorem evalCube_injective (K : (Fin 2 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((evalCube K).app Δ) := by
  refine evalAt_injective_of_discrete
    (F := NUpleSimplicialSpace.const 2 (discrete.obj PUnit) ⊗
      (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 2).obj K.unop))
    (Q := barSet 2 (ZMod 2)) _ (fun d x => ?_) Δ
  obtain ⟨u, ⟨f⟩⟩ := x
  induction f using Quot.ind with | _ f
  exact ⟨f.op, Prod.ext rfl (congrArg ULift.up (congrArg (Quot.mk _) (Category.comp_id f)))⟩

/-- The transformation of point diagrams given by a cell. -/
def cellTrans (M : Fin 2 → SimplexCategory) (e : (barSet 2 (ZMod 2)).obj (op M)) :
    NUpleSimplicialSpace.const 2 (discrete.obj PUnit) ⊗
      (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 2).obj M) ⟶ twoCellSpace where
  app d := snd _ _ ≫ (discrete.map
    (↾fun c : ULift.{0} (Quot (CellRel (l := d.unop) (k := M))) =>
      Quot.lift (fun f => (barSet 2 (ZMod 2)).map f.op e) (fun f g h => by
        obtain ⟨i, hi, a, ha⟩ := h
        refine Subtype.ext (funext fun p => funext fun q => ?_)
        have hz : ∀ u : d.unop ⟶ M, u i = (d.unop i).const (M i) a →
            e.1 (GridVertex.map u p) (GridVertex.map u q) = 0 := fun u hu =>
          e.2.1 _ _ ⟨i, le_of_eq (by
            change (u i).toOrderHom (q i) = (u i).toOrderHom (p i)
            rw [hu]; rfl)⟩
        exact (hz f ha).trans (hz g ((hi i le_rfl).symm.trans ha)).symm) c.down) :
      ((NUpleSimplicialSpace.cell.{0} 2).obj M).obj d ⟶ twoCellSpace.obj d)
  naturality d d' v := by
    ext Δ ⟨u, ⟨c⟩⟩
    induction c using Quot.ind with | _ f
    exact congrArg (fun t => t e) ((barSet 2 (ZMod 2)).map_comp f.op v)

/-- If a map is an equivalence on the arrows between two objects and its target has only one
2-morphism between the images of two of them, then the two have one component of 2-morphisms. -/
theorem π₀_eq_of_isTerminal {X Y : NUpleSimplicialSpace.{0} 2} (R : X ⟶ Y) (a b : X.Obj)
    (h : IsDwyerKanEquivalence (homSpaceMap R a b)) (i j : (X.homSpace a b).Obj)
    (hT : IsTerminal (((Y.homSpace (objMap R a) (objMap R b)).homSpace
      (objMap (homSpaceMap R a b) i) (objMap (homSpaceMap R a b) j)).obj (op (zeroIndex 0))))
    (s t : ((X.homSpace a b).homSpace i j).Obj) : SSet.π₀.mk s = SSet.π₀.mk t :=
  (h.2 i j).bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ s).trans
    ((congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _))).trans
      (SSet.mapπ₀_mk _ t).symm))

end TwoCells

section Category

variable {C : Type} [SmallCategory C]

/-- The constant diagram at an object of a category has that object as value. -/
theorem topValue_functorObj (x : C) :
    (BoolOrder.topValue (op (zeroIndex 1))).app (op ⦋0⦌)
      (functorObj (constDiagram BoolOrder.pointShape (BoolOrder.catSpace C)
        (ComposableArrows.mk₀ x))) = ComposableArrows.mk₀ x := by
  refine (congrArg (fun θ => θ.app (op ⦋0⦌) (constDiagram BoolOrder.pointShape
    (BoolOrder.catSpace C) (ComposableArrows.mk₀ x))) (coherentNat.precomp_evalAt
      (fst BoolOrder.pointShape (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj (zeroIndex 1)))
        (G := BoolOrder.catSpace C) (op (zeroIndex 1))
          ((PUnit.unit, ULift.up (Quot.mk _ (𝟙 (zeroIndex 1))))))).trans ?_
  refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
  change (SSet.stdSimplex.isTerminalObj₀.from _ ≫
    SSet.const (((BoolOrder.catSpace C).map (toZero (zeroIndex 1)).op).app (op ⦋0⦌)
      (ComposableArrows.mk₀ x))).app (op ⦋0⦌) _ = _
  rw [SSet.comp_const]
  refine (const_app_zero_eq _ _).trans ?_
  have h : (toZero (zeroIndex 1)).op = 𝟙 (op (zeroIndex 1)) :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  exact congrArg (fun t => t.app (op ⦋0⦌) (ComposableArrows.mk₀ x))
    ((congrArg (BoolOrder.catSpace C).map h).trans ((BoolOrder.catSpace C).map_id _))

end Category

/-- In a space with terminal levels every cocone is a colimit cocone. -/
theorem isColimitCocone_of_isTerminal {n : ℕ} {J J' X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) (i : J ⟶ J') (c : CoherentMap J' X) :
    IsColimitCocone i c :=
  fun _ => isDwyerKanEquivalence_of_forall_isTerminal _
    (nonempty_isTerminal_homSpace_obj _ (LabelledDiagram.nonempty_isTerminal_diagrams hX J') _ _)
    (nonempty_isTerminal_homSpace_obj _ (LabelledDiagram.nonempty_isTerminal_diagrams hX J) _ _)

/-- In a space with terminal levels every diagram has a colimit. -/
theorem exists_isColimitOf_of_isTerminal {n : ℕ} {J J' X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) (i : J ⟶ J') (D : CoherentMap J X) :
    ∃ c, IsColimitOf i D c :=
  have ⟨q⟩ := nonempty_obj_of_isTerminal _ hX
  ⟨constDiagram J' _ q, congrArg SSet.π₀.mk (Subtype.ext (funext fun _ => funext fun _ =>
    (hX _).some.hom_ext _ _)), isColimitCocone_of_isTerminal hX _ _⟩

/-- The fibre of `f : W ⟶ B` projects to `A` by a weak homotopy equivalence when `(a, f)` is
one from `W` to `A ⊗ B`. -/
theorem isWeakEquivalence_fst_comp {W A B : SSet.{0}} [SSet.KanComplex W] [SSet.KanComplex A]
    [SSet.KanComplex B] {a : W ⟶ A} {f : W ⟶ B} (h : IsWeakEquivalence (lift a f))
    (c : Δ[0] ⟶ B) : IsWeakEquivalence (hoPullback.fst f c ≫ a) := by
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_tensor A B
  have := fibration_snd A B
  let t : A ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from A
  have sq : IsPullback (lift (𝟙 A) (t ≫ c)) t (snd A B) c := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ fst A B)
      (fun s => ?_) (fun s => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩⟩
    · ext : 1
      · simp
      · have e : (s.fst ≫ fst A B) ≫ t = s.snd := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [Category.assoc, lift_snd, ← Category.assoc, e, s.condition]
    · intro s m h₁ h₂
      have := congrArg (· ≫ fst A B) h₁
      simpa using this
  have hs := isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left sq
  have hm := isWeakEquivalence_hoPullback_map (f' := f) (g' := c) (f := snd A B) (g := c)
    h (isWeakEquivalence_id Δ[0]) (by simp) (by simp)
  have hp : IsWeakEquivalence (hoPullback.fst (snd A B) c ≫ fst A B) :=
    IsWeakEquivalence.of_comp_left hs (by
      rw [← Category.assoc, hoPullback.lift_fst, lift_fst]
      exact isWeakEquivalence_id A)
  have := hm.comp hp
  rwa [← Category.assoc, hoPullback.map_fst, Category.assoc, lift_fst] at this

section Lifts

variable {n : ℕ} {J : NUpleSimplicialSpace.{0} n} {X : NUpleSimplicialSpace.{0} (n + 1)}
  {x y z : X.Obj}

/-- The levels of spaces of composition witnesses are Kan complexes. -/
theorem kanComplex_compSpace_obj (kX : ∀ M, SSet.KanComplex (X.obj M)) (x y z : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((X.compSpace x y z).obj K) := by
  have : SSet.KanComplex ((X.curry _⦋2⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌)).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
    (Δ[0] : SSet.{0})).obj K) := kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback _ _

/-- A diagram of first arrows lifts to one of witnesses with given second arrow. -/
theorem exists_postSpace_lift (h : IsCompleteNFoldSegal X) (g : (X.homSpace y z).Obj)
    (c : CoherentMap J (X.homSpace x y)) :
    ∃ l, SSet.π₀.mk ((coherentNat.postcomp J
      (postSpace.witness X x g ≫ X.compFirst x y z)).app (op ⦋0⦌) l) = SSet.π₀.mk c := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => h.1.1.kanComplex_obj 0 M.unop
  have hA := kanComplex_homSpace_obj kX x y
  have hB := kanComplex_homSpace_obj kX y z
  have hW := kanComplex_compSpace_obj kX x y z
  have hP : ∀ K, SSet.KanComplex ((postSpace X x g).obj K) := fun K =>
    have := hW K
    have := hB K
    have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{0})).obj K) := kanComplex_stdSimplex_zero
    kanComplex_hoPullback _ _
  have he : ∀ K, IsWeakEquivalence ((postSpace.witness X x g ≫ X.compFirst x y z).app K) :=
    fun K =>
    have := hA K
    have := hB K
    have := hW K
    isWeakEquivalence_fst_comp (a := (X.compFirst x y z).app K) (f := (X.compSecond x y z).app K)
      (CompositionFunctorSanity.levelwiseWeakEquivalences_compEdges h x y z K) _
  obtain ⟨l, hl⟩ := (coherentNat.isWeakEquivalence_postcomp_of_levelwise J he hP
    hA).bijective_mapπ₀.2 (SSet.π₀.mk c)
  induction l with | _ l
  exact ⟨l, hl⟩

/-- A diagram of second arrows lifts to one of witnesses with given first arrow. -/
theorem exists_preSpace_lift (h : IsCompleteNFoldSegal X) (k : (X.homSpace z x).Obj)
    (c : CoherentMap J (X.homSpace x y)) :
    ∃ l, SSet.π₀.mk ((coherentNat.postcomp J
      (preSpace.witness X y k ≫ X.compSecond z x y)).app (op ⦋0⦌) l) = SSet.π₀.mk c := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => h.1.1.kanComplex_obj 0 M.unop
  have hA := kanComplex_homSpace_obj kX z x
  have hB := kanComplex_homSpace_obj kX x y
  have hW := kanComplex_compSpace_obj kX z x y
  have hP : ∀ K, SSet.KanComplex ((preSpace X y k).obj K) := fun K =>
    have := hW K
    have := hA K
    have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{0})).obj K) := kanComplex_stdSimplex_zero
    kanComplex_hoPullback _ _
  have he : ∀ K, IsWeakEquivalence ((preSpace.witness X y k ≫ X.compSecond z x y).app K) :=
    fun K => by
    have := hA K
    have := hB K
    have := hW K
    refine isWeakEquivalence_fst_comp ?_ _
    have := (CompositionFunctorSanity.levelwiseWeakEquivalences_compEdges h z x y K).comp
      (isWeakEquivalence_of_isIso (β_ ((X.homSpace z x).obj K) ((X.homSpace x y).obj K)).hom)
    erw [lift_braiding_hom] at this
    exact this
  obtain ⟨l, hl⟩ := (coherentNat.isWeakEquivalence_postcomp_of_levelwise J he hP
    hB).bijective_mapπ₀.2 (SSet.π₀.mk c)
  induction l with | _ l
  exact ⟨l, hl⟩

end Lifts

end HigherFusion.ColimitModels
