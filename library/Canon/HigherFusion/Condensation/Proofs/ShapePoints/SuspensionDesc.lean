import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Arrows

/-!
# Maps out of a suspension

A map into the strict morphisms from `a` to `b` of an (n+1)-uple simplicial space extends to a map
out of the suspension that sends the two objects to `a` and `b`: a simplex over a constant map to
`⦋1⦌` goes to the degenerate image of an end, any other one to the image of its simplex along that
map.

## Main definitions and results

* `HigherFusion.Condensation.suspensionDesc`
* `HigherFusion.Condensation.suspensionDesc_suspendedPoint`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (homι)

namespace HigherFusion.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {P : NUpleSimplicialSpace.{u} n}
variable {K K' : Fin (n + 1) → SimplexCategory} {a b : X.Obj}

/-- A map to `⦋1⦌` in the first entry, keeping the others. -/
def spread (c : K 0 ⟶ ⦋1⦌) : K ⟶ (consFunctor n).obj (⦋1⦌, restIndex K) :=
  Fin.cases (motive := fun i => K i ⟶ (consFunctor n).obj (⦋1⦌, restIndex K) i) c fun _ => 𝟙 _

/-- Collapsing the first entry, keeping the others. -/
def collapseFirst (K : Fin (n + 1) → SimplexCategory) :
    K ⟶ (consFunctor n).obj (⦋0⦌, restIndex K) :=
  Fin.cases (motive := fun i => K i ⟶ (consFunctor n).obj (⦋0⦌, restIndex K) i)
    (SimplexCategory.const _ _ 0) fun _ => 𝟙 _

/-- A morphism of multi-indices moves past the map to `⦋1⦌`. -/
theorem comp_spread (f : K' ⟶ K) (c : K 0 ⟶ ⦋1⦌) :
    f ≫ spread c = spread (f 0 ≫ c) ≫
      (consFunctor n).map ((𝟙 ⦋1⦌, restHom f) : (⦋1⦌, restIndex K') ⟶ (⦋1⦌, restIndex K)) := by
  funext i
  induction i using Fin.cases with
  | zero => exact (Category.comp_id (f 0 ≫ c)).symm
  | succ i => exact (Category.comp_id (f i.succ)).trans (Category.id_comp (f i.succ)).symm

/-- A constant map to `⦋1⦌` factors through the collapse of the first entry. -/
theorem spread_of_isConstantMap {c : K 0 ⟶ ⦋1⦌} (hc : IsConstantMap c) :
    spread c = collapseFirst K ≫ (consFunctor n).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ (c.toOrderHom 0), 𝟙 _) :
        (⦋0⦌, restIndex K) ⟶ (⦋1⦌, restIndex K)) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p => ?_))
    exact le_antisymm ((c.toOrderHom.monotone (Fin.le_last p)).trans hc.ge)
      (c.toOrderHom.monotone (Fin.zero_le p))
  | succ i => exact (Category.comp_id (𝟙 (K i.succ))).symm

/-- The value at an end: the degenerate image of the end. -/
def endValue (a b : X.Obj) (K : Fin (n + 1) → SimplexCategory) (j : SimplexCategoryᵒᵖ)
    (v : Fin 2) : (X.obj (op K)).obj j :=
  (X.obj (op K)).map (SimplexCategory.const j.unop ⦋0⦌ 0).op
    ((X.map (toZero K).op).app (op ⦋0⦌) (![a, b] v))

/-- A structure map carries the value at an end to the value at that end. -/
theorem map_endValue (f : K' ⟶ K) (j : SimplexCategoryᵒᵖ) (v : Fin 2) :
    (X.map f.op).app j (endValue a b K j v) = endValue a b K' j v := by
  refine (NatTrans.naturality_apply (X.map f.op) _ _).trans ?_
  refine congrArg ((X.obj (op K')).map _) ?_
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) _ = _
  rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (f ≫ toZero K) (toZero K')]

/-- The strict morphisms in the slice of `curry`. -/
def arrowsOf (g : P ⟶ Canon.MultiSimplicialSpace.Hom a b) : P ⟶ X.curry _⦋1⦌ :=
  g ≫ homι a b ≫ (sliceIso X).hom.app (op ⦋1⦌)

/-- An end of a strict morphism is the corresponding object. -/
theorem arrowsOf_end (g : P ⟶ Canon.MultiSimplicialSpace.Hom a b) (v : Fin 2) :
    arrowsOf g ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op =
      toTerminal P ≫ X.objPoint (![a, b] v) := by
  have w := congrArg (g ≫ ·) (homι_sliceIso_ends a b)
  rw [← Category.assoc g (toTerminal _), hom_const_point_ext (g ≫ toTerminal _) (toTerminal P)] at w
  fin_cases v
  · simpa [arrowsOf] using congrArg (· ≫ fst _ _) w
  · simpa [arrowsOf] using congrArg (· ≫ snd _ _) w

/-- The value on a simplex of the suspension. -/
def suspensionDescValue (g : P ⟶ Canon.MultiSimplicialSpace.Hom a b) {j : SimplexCategoryᵒᵖ}
    (p : SuspensionSimplex P K j) : (X.obj (op K)).obj j :=
  p.1.2.elim (endValue a b K j (p.1.1.down.toOrderHom 0)) fun z =>
    (X.map (spread p.1.1.down).op).app j (((arrowsOf g).app (op (restIndex K))).app j z)

/-- Over a constant map to `⦋1⦌` the image of a strict morphism is an end. -/
theorem map_spread_arrowsOf (g : P ⟶ Canon.MultiSimplicialSpace.Hom a b) {c : K 0 ⟶ ⦋1⦌}
    (hc : IsConstantMap c) {j : SimplexCategoryᵒᵖ} (z : (P.obj (op (restIndex K))).obj j) :
    (X.map (spread c).op).app j (((arrowsOf g).app (op (restIndex K))).app j z) =
      endValue a b K j (c.toOrderHom 0) := by
  rw [spread_of_isConstantMap hc, op_comp, X.map_comp]
  change (X.map _).app j ((arrowsOf g ≫ X.curry.map _).app (op (restIndex K)) |>.app j z) = _
  refine (congrArg (fun t : P ⟶ X.curry _⦋0⦌ =>
    (X.map (collapseFirst K).op).app j ((t.app (op (restIndex K))).app j z))
      (arrowsOf_end g (c.toOrderHom 0))).trans ?_
  exact map_endValue (collapseFirst K) j _

/-- The map out of the suspension given by a map into strict morphisms. -/
def suspensionDesc (g : P ⟶ Canon.MultiSimplicialSpace.Hom a b) : suspension.obj P ⟶ X where
  app K :=
    { app := fun j => ↾suspensionDescValue g
      naturality := fun j j' θ => by
        ext ⟨⟨⟨c⟩, z⟩, hp⟩
        cases z with
        | none =>
          change (X.obj (op K.unop)).map _ _ = (X.obj (op K.unop)).map θ
            ((X.obj (op K.unop)).map _ _)
          rw [← Functor.map_comp_apply]
          exact congrArg (fun t => (X.obj (op K.unop)).map t _) (Quiver.Hom.unop_inj
            (Subsingleton.elim _ _))
        | some z =>
          change (X.map (spread c).op).app j' (((arrowsOf g).app _).app j'
            ((P.obj (op (restIndex K.unop))).map θ z)) =
            (X.obj (op K.unop)).map θ ((X.map (spread c).op).app j _)
          rw [NatTrans.naturality_apply ((arrowsOf g).app _) θ z]
          exact NatTrans.naturality_apply (X.map (spread c).op) θ _ }
  naturality K K' f := by
    ext j ⟨⟨⟨c⟩, z⟩, hp⟩
    change suspensionDescValue g (SuspensionSimplex.mapIndex f.unop ⟨(⟨c⟩, z), hp⟩) =
      (X.map f).app j (suspensionDescValue g ⟨(⟨c⟩, z), hp⟩)
    cases z with
    | none =>
      have hc : IsConstantMap c := hp.1 rfl
      refine Eq.trans ?_ (map_endValue f.unop j _).symm
      change Option.elim (if _ then none else none) _ _ = _
      rw [ite_self]
      refine congrArg (endValue a b K'.unop j) ?_
      exact le_antisymm ((c.toOrderHom.monotone (Fin.le_last _)).trans hc.ge)
        (c.toOrderHom.monotone (Fin.zero_le _))
    | some z =>
      have e : (X.map f).app j ((X.map (spread c).op).app j
            (((arrowsOf g).app (op (restIndex K.unop))).app j z)) =
          (X.map (spread (f.unop 0 ≫ c)).op).app j
            (((arrowsOf g).app (op (restIndex K'.unop))).app j
            ((P.map (restHom f.unop).op).app j z)) := by
        have h := congrArg (fun t => t.app j z) ((arrowsOf g).naturality (restHom f.unop).op)
        refine Eq.trans ?_ (congrArg ((X.map (spread (f.unop 0 ≫ c)).op).app j) h).symm
        change (X.map (spread c).op ≫ X.map f).app j _ = (X.map _ ≫ X.map _).app j _
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg (fun t => (X.map t).app j _) (congrArg Quiver.Hom.op (comp_spread f.unop c))
      refine Eq.trans ?_ e.symm
      by_cases h : IsConstantMap (f.unop 0 ≫ c)
      · change Option.elim (if _ then none else _) _ _ = _
        rw [if_pos h]
        exact (map_spread_arrowsOf g h _).symm
      · change Option.elim (if _ then none else _) _ _ = _
        rw [if_neg h]
        rfl

/-- A suspended point goes to its strict morphism. -/
theorem suspensionDesc_suspendedPoint (g : P ⟶ Canon.MultiSimplicialSpace.Hom a b) (p : P.Obj) :
    ((suspensionDesc g).app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint p) =
      (((sliceIso X).hom.app (op ⦋1⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) (objMap g p).1 := by
  have h : spread (K := firstIndex n ⦋1⦌) (𝟙 ⦋1⦌) = 𝟙 _ := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  change (X.map (spread (K := firstIndex n ⦋1⦌) (𝟙 ⦋1⦌)).op).app (op ⦋0⦌)
    (((sliceIso X).hom.app (op ⦋1⦌)).app (op (zeroIndex n)) |>.app (op ⦋0⦌) (objMap g p).1) = _
  exact (congrArg (fun t : firstIndex n ⦋1⦌ ⟶ firstIndex n ⦋1⦌ =>
    (X.map t.op).app (op ⦋0⦌) _) h).trans (congrArg (fun t : X.obj _ ⟶ X.obj _ =>
      t.app (op ⦋0⦌) _) (X.map_id _))

end HigherFusion.Condensation
