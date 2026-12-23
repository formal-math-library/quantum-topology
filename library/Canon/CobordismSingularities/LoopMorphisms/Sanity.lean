import Canon.CobordismProgram.UnitSourceArrows
import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.CobordismSingularities.LoopClass
import Canon.Lemmas.CobordismSingularities.LoopEvaluation
import Canon.Lemmas.CobordismSingularities.LoopFibres
import Canon.Lemmas.CobordismSingularities.LoopingLink
import Canon.Lemmas.CobordismSingularities.LoopingSource
import Canon.Lemmas.CobordismSingularities.LoopingUnit
import Canon.Lemmas.HigherCat.BarGamma
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.GammaSmashLeftUnit
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Tests for the objects and arrows of loopings at the unit

* With no looping the space of objects is, up to weak equivalence, the space of objects of `C⟨1⟩`.
* With a target with only constant paths a cell is the value of a point of a looped space exactly
  when its boundary is trivial.
* In the natural numbers with addition and order the arrows out of the unit are the `0 ≤ b`, and
  the target of such an arrow is `b`.
* Regarded as a 2-category with only identity 2-morphisms, the closed 1-morphisms of the natural
  numbers are `0 ≤ 0` alone, and so are the arrows out of the unit of its looping: both ends of
  the looped direction count.
* For a functor given by a natural transformation the evaluation at a cell has that cell's image
  as value.
* In a looping of the delooped natural numbers an arrow out of the unit has trivial start as
  well: the start counts in every looping.
* In every codimension the target of an arrow out of the unit is the face at the vertex `1` of
  the direction `i`.
* The unit is a closed `i`-morphism with the unit as value.
* In the delooping of the natural numbers along one of two looped directions, constant in the
  other, the only closed 2-morphism is the zero one: every looped direction counts.
* A loop gives a point of its own: in classifying spaces of `ℤ/2` some closed 1-morphism, and
  some arrow out of the unit of the looping, has the value of a strict natural map and lies in
  the component of none.
* The looping as a whole is a functor of `(⟨m⟩, K)` whose values are cells of `C⟨m⟩`, naturally in
  both, and with no looping it is `C`; the loops of the delooped natural numbers are all `m`-tuples
  of naturals, which the fold map adds.
* At every `(⟨m⟩, K)` the looping is weakly equivalent over the cells of `C` to the `k`-fold
  looping of `C` at an object of `C⟨0⟩`; so is, at `⟨1⟩`, its space of objects, and at `⟨0⟩` it is
  contractible.
* The looping of a symmetric monoidal complete n-fold Segal space is one again, in the remaining
  directions.
* The arrows out of the unit are the homotopy fibre over the unit of the source map of the
  1-morphisms of the looping.
* With no looping the arrows out of the unit map to the 1-morphisms with source identified with
  the unit, by value and the two paths, and the evaluations at a cell agree under this map.
-/

namespace CobordismSingularities.LoopMorphismsSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

universe u

variable {n : ℕ}

/-- The identity of the multi-index with the point `1` of `⟨1⟩`, a vertex of a pointed cell in
which the identity does not go to the unit. -/
noncomputable abbrev generator {c : Fin n → SimplexCategory} (B : UnitPart c) (hB : ¬ B.Mem (𝟙 c)) :
    ((pointedCellDiagram.{u} B).obj (((1 : ℕ), op c) : SegalGamma × _)) _⦋0⦌ :=
  ULift.up ⟨(𝟙 c, (1 : Fin 2)), fun h => absurd h hB⟩

/-- The cell under a point of a looped space. -/
noncomputable abbrev value {c : Fin n → SimplexCategory} (B : UnitPart c) (hB : ¬ B.Mem (𝟙 c))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    coherentNat (pointedCellDiagram.{u} B) (Functor.uncurry.obj C) ⟶
      (C.obj (1 : ℕ)).obj (op c) :=
  coherentNat.evalAt (G := Functor.uncurry.obj C) (((1 : ℕ), op c) : SegalGamma × _)
    (generator B hB)

/-- The identity does not go to the unit among the objects of a looping. -/
theorem not_looped_id (i : Fin n) :
    ¬ (UnitPart.looped i.val (morphismIndex n i.val)).Mem (𝟙 _) := by
  rintro ⟨d, hd, a, ha⟩
  have h1 : 0 < (morphismIndex n i.val d).len := by
    rw [morphismIndex_of_lt hd]
    exact Nat.one_pos
  exact Fin.ne_of_val_ne (i := (0 : Fin ((morphismIndex n i.val d).len + 1)))
    (j := ⟨1, Nat.succ_lt_succ h1⟩) zero_ne_one ((ha 0).trans (ha ⟨1, Nat.succ_lt_succ h1⟩).symm)

/-- The identity does not go to the unit among the arrows out of the unit of a looping. -/
theorem not_outOfUnit_id (i : Fin n) :
    ¬ (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).Mem (𝟙 _) := by
  have h1 : ∀ d : Fin n, d.val < i.val + 1 → 0 < (morphismIndex n (i.val + 1) d).len := fun d hd =>
    by rw [morphismIndex_of_lt hd]; exact Nat.one_pos
  rintro (⟨d, hd, a, ha⟩ | h)
  · exact Fin.ne_of_val_ne (i := (0 : Fin ((morphismIndex n (i.val + 1) d).len + 1)))
      (j := ⟨1, Nat.succ_lt_succ (h1 d (Nat.lt_succ_of_lt hd))⟩) zero_ne_one
      ((ha 0).trans (ha _).symm)
  · exact Nat.one_ne_zero (congrArg Fin.val
      (h ⟨1, Nat.succ_lt_succ (h1 i (Nat.lt_succ_self _))⟩))

/-- With an empty part going to the unit, taking the value is a weak homotopy equivalence. -/
theorem isWeakEquivalence_value_of_forall_not_mem {c : Fin n → SimplexCategory} (B : UnitPart c)
    (hB : ∀ ⦃l⦄ (φ : l ⟶ c), ¬ B.Mem φ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    IsWeakEquivalence (value B (hB (𝟙 c)) C) := by
  classical
  let w : UniversalElement (pointedCell B ⋙ uliftFunctor.{u, 0})
      (((1 : ℕ), op c) : SegalGamma × _) :=
    { elt := ULift.up ⟨(𝟙 _, (1 : Fin 2)), fun h => absurd h (hB _)⟩
      arrow := fun {X} p => Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => p.down.1.2) p.down.1.1.op
      map_arrow := fun {X} p => ULift.ext _ _ (Subtype.ext (Prod.ext (Category.comp_id _)
        (if_neg (hB _))))
      arrow_map := fun {X} g => by
        refine Prod.ext (SegalGamma.hom_ext fun t => ?_)
          (Quiver.Hom.unop_inj (Category.comp_id g.2.unop))
        induction t using Fin.cases with
        | zero => exact g.1.hom.map_point.symm
        | succ t =>
          obtain rfl : t = 0 := Subsingleton.elim _ _
          exact if_neg (hB _) }
  exact w.isWeakEquivalence_evalAt (Functor.uncurry.obj C)

/-- With no looping, the space of objects is the space of objects of `C⟨1⟩`: taking the value is a
weak homotopy equivalence. -/
theorem isWeakEquivalence_value_zero (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    IsWeakEquivalence (X := loopObjects (0 : Fin (n + 1)) C)
      (value _ (not_looped_id (0 : Fin (n + 1))) C) :=
  isWeakEquivalence_value_of_forall_not_mem
    (UnitPart.looped (0 : Fin (n + 1)).val (morphismIndex (n + 1) (0 : Fin (n + 1)).val))
    (fun _ _ ⟨_, hd, _⟩ => absurd hd (Nat.not_lt_zero _)) C

/-- The value of the evaluation at a cell, at a functor given by a natural transformation, is
the image of the cell. -/
theorem value_eval_ofNatTrans {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ C)
    {c : Fin n → SimplexCategory} (B : UnitPart c) (hB : ¬ B.Mem (𝟙 c))
    (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) (hp : B.IsTrivialOn p) :
    (value B hB C).app _ ((B.eval p hp C).app _ (symmMonoidalFun.ofNatTrans F)) =
      ((F.app (1 : ℕ)).app (op c)).app _ p := by
  refine (congrArg (fun t => (value B hB C).app _ t)
    (coherentNat.precomp_ofNatTrans _ _)).trans ?_
  refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
  refine congrArg (fun t => ((F.app (1 : ℕ)).app (op c)).app _ t) ?_
  change ((A.obj (1 : ℕ)).obj (op c)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    (((A.map (SegalGamma.ofFun (m := 1) fun _ => (1 : Fin 2))).app (op c)).app _
      (((A.obj (1 : ℕ)).map (𝟙 c).op).app _ p)) = p
  have h1 : SegalGamma.ofFun (m := 1) (fun _ => (1 : Fin 2)) = 𝟙 _ :=
    SegalGamma.hom_ext fun t => by fin_cases t <;> rfl
  have h2 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [h1, h2, A.map_id, op_id, op_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- With a target with only constant paths, a cell is the value of a point of a looped space
exactly when its boundary is trivial. -/
theorem exists_value_iff (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hC : ∀ (m : SegalGamma) K, HasConstantPaths ((C.obj m).obj K))
    {c : Fin n → SimplexCategory} (B : UnitPart c) (hB : ¬ B.Mem (𝟙 c))
    (f : ((C.obj (1 : ℕ)).obj (op c)) _⦋0⦌) :
    (∃ v, (value B hB C).app _ v = f) ↔ B.IsTrivialOn f := by
  constructor
  · rintro ⟨v, rfl⟩ l φ hφ
    let D := pointedCellDiagram.{u} B
    let G := Functor.uncurry.obj C
    let g : (((1 : ℕ), op c) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
        (((1 : ℕ), op l) : SegalGamma × _) := Prod.mkHom (𝟙 _) φ.op
    let z : (((1 : ℕ), op l) : SegalGamma × _) ⟶ ((1 : ℕ), op l) :=
      Prod.mkHom (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0) (𝟙 _)
    have hg := congrArg (fun t => t.app (op ⦋0⦌) v)
      (coherentNat.evalAt_map (F := D) (G := G) g (hC _ _) (generator B hB))
    have hz := congrArg (fun t => t.app (op ⦋0⦌) v)
      (coherentNat.evalAt_map (F := D) (G := G) z (hC _ _) ((D.map g).app _ (generator B hB)))
    have hfix : (D.map z).app _ ((D.map g).app _ (generator B hB)) =
        (D.map g).app _ (generator B hB) := by
      classical
      have e : 𝟙 l ≫ φ ≫ 𝟙 c = φ ≫ 𝟙 c := Category.id_comp _
      refine ULift.ext _ _ (Subtype.ext (Prod.ext e ?_))
      exact (if_pos (e.symm ▸ (Category.comp_id φ).symm ▸ hφ)).trans
        (if_pos ((Category.comp_id φ).symm ▸ hφ)).symm
    rw [hfix] at hz
    have hGg : G.map g = (C.obj (1 : ℕ)).map φ.op := by
      show (C.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _ = _
      rw [C.map_id]
      exact Category.id_comp _
    have hGz : G.map z = (C.map (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0)).app _ := by
      show _ ≫ (C.obj (1 : ℕ)).map (𝟙 _) = _
      rw [CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [hGg] at hg
    rw [hGz] at hz
    exact ((congrArg (fun t => ((C.map (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0)).app _).app
      _ t) hg.symm).trans hz.symm).trans hg
  · intro hf
    exact ⟨coherentNat.ofNatTrans (B.cellNat f hf), by
      refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
      change ((C.obj (1 : ℕ)).obj (op c)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (((C.map (SegalGamma.ofFun (m := 1) fun _ => (1 : Fin 2))).app (op c)).app _
          (((C.obj (1 : ℕ)).map (𝟙 c).op).app _ f)) = f
      have h1 : SegalGamma.ofFun (m := 1) (fun _ => (1 : Fin 2)) = 𝟙 _ :=
        SegalGamma.hom_ext fun t => by fin_cases t <;> rfl
      have h2 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
      rw [h1, h2, C.map_id, op_id, op_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      rfl⟩

/-- At a functor given by a natural transformation the value at a closed cell is its image. -/
theorem value_loopObjectsEval_ofNatTrans {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⟶ C) (i : Fin n) (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌)
    (hp : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn p) :
    (value _ (not_looped_id i) C).app _
        ((loopObjectsEval i p hp C).app _ (symmMonoidalFun.ofNatTrans F) :
          (loopObjects i C) _⦋0⦌) =
      ((F.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ p :=
  value_eval_ofNatTrans F _ _ p hp

/-- With a target with only constant paths the closed `i`-morphisms are the cells with trivial
boundary in the looped directions. -/
theorem exists_loopObject_iff (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hC : ∀ (m : SegalGamma) K, HasConstantPaths ((C.obj m).obj K)) (i : Fin n)
    (f : ((C.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌) :
    (∃ v : (loopObjects i C) _⦋0⦌, (value _ (not_looped_id i) C).app _ v = f) ↔
      (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn f :=
  exists_value_iff C hC _ _ f

/-- With a target with only constant paths the arrows out of the unit are the cells with trivial
boundary in the looped directions and trivial start. -/
theorem exists_loopUnitArrow_iff (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hC : ∀ (m : SegalGamma) K, HasConstantPaths ((C.obj m).obj K)) (i : Fin n)
    (f : ((C.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌) :
    (∃ v : (loopUnitArrows i C) _⦋0⦌, (value _ (not_outOfUnit_id i) C).app _ v = f) ↔
      (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn f :=
  exists_value_iff C hC _ _ f

/-- The unit, as a closed `i`-morphism, has the unit as value. -/
theorem value_unitLoop (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i : Fin n) :
    (LoopFibres.unitLoop i C : _ ⟶ loopObjects i C) ≫ value _ (not_looped_id i) C =
      (C.map LoopFibres.unitHom).app (op (morphismIndex n i.val)) :=
  LoopFibres.unitLoop_evalAt i C

/-- **The target, in every codimension.**  At a functor given by a natural transformation `F` the
value at an arrow out of the unit has as target the image of the face at the vertex `1` of the
direction `i`. -/
theorem value_loopTarget_ofNatTrans {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ C)
    (i : Fin n) (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌)
    (hp : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn p) :
    (value _ (not_looped_id i) C).app _ ((loopTarget i C).app _
        ((loopUnitArrowsEval i p hp C).app _ (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _
        (((A.obj (1 : ℕ)).map (targetHom i).op).app _ p) := by
  have e := congrArg (fun t => t.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F))
    (loopUnitArrowsEval_comp_loopTarget i p hp C)
  refine (congrArg (fun t => (value _ (not_looped_id i) C).app _ t) e).trans ?_
  exact value_eval_ofNatTrans F _ _ _ _

/-- With a target with only constant paths the value of the target of any arrow out of the unit
is the face at the vertex `1` of its value. -/
theorem value_loopTarget (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hC : ∀ (m : SegalGamma) K, HasConstantPaths ((C.obj m).obj K)) (i : Fin n)
    (v : (loopUnitArrows i C) _⦋0⦌) :
    (value _ (not_looped_id i) C).app _ ((loopTarget i C).app _ v) =
      ((C.obj (1 : ℕ)).map (targetHom i).op).app _
        ((value _ (not_outOfUnit_id i) C).app _ v) := by
  let g : (((1 : ℕ), op (morphismIndex n (i.val + 1))) :
      SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), op (morphismIndex n i.val)) :=
    Prod.mkHom (𝟙 _) (targetHom i).op
  let D := pointedCellDiagram.{u} (UnitPart.outOfUnit i (morphismIndex n (i.val + 1)))
  have hz : (D.map g).app (op ⦋0⦌) (generator _ (not_outOfUnit_id i)) =
      ULift.up ⟨(𝟙 _ ≫ targetHom i, (1 : Fin 2)), fun h =>
        absurd ((outOfUnit_comp_targetHom i _).1 h) (not_looped_id i)⟩ := by
    classical
    have e : (targetHom i ≫ 𝟙 _) = 𝟙 _ ≫ targetHom i :=
      (Category.comp_id _).trans (Category.id_comp _).symm
    exact ULift.ext _ _ (Subtype.ext (Prod.ext e (if_neg fun h =>
      not_looped_id i ((outOfUnit_comp_targetHom i _).1 (e ▸ h)))))
  have hG : (Functor.uncurry.obj C).map g = (C.obj (1 : ℕ)).map (targetHom i).op := by
    show (C.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _ = _
    rw [C.map_id]
    exact Category.id_comp _
  have hg := congrArg (fun t => t.app (op ⦋0⦌) v)
    (coherentNat.evalAt_map (F := D) (G := Functor.uncurry.obj C) g (hC _ _)
      (generator _ (not_outOfUnit_id i)))
  rw [hz, hG] at hg
  have key : loopTarget i C ≫ value _ (not_looped_id i) C =
      coherentNat.evalAt (G := Functor.uncurry.obj C)
        (((1 : ℕ), op (morphismIndex n i.val)) : SegalGamma × _)
        (ULift.up ⟨(𝟙 _ ≫ targetHom i, (1 : Fin 2)), fun h =>
          absurd ((outOfUnit_comp_targetHom i _).1 h) (not_looped_id i)⟩) :=
    coherentNat.precomp_evalAt _ _ _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌)) v).trans hg

/-- The natural numbers with addition, as a symmetric monoidal category with an arrow from `a`
to `b` when `a ≤ b`. -/
abbrev natArrows : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 := orderedGamma (Multiplicative ℕ)

/-- The natural numbers as a symmetric monoidal 2-category with only identity 2-morphisms. -/
abbrev natTwo : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  natArrows ⋙ (Functor.whiskeringLeft _ _ _).obj (initFunctor 1).op

/-- The chain of one element. -/
abbrev chain (a : ℕ) : MonoidChain (Multiplicative ℕ) 1 :=
  MonoidChain.ofList [Multiplicative.ofAdd a] 1

/-- The inequality `a ≤ b` between chains of one element. -/
theorem chain_le {a b : ℕ} (h : a ≤ b) : chain a ≤ chain b := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [MonoidChain.ofList_apply, h]

/-- The arrow `a ≤ b`. -/
def natArrow (a b : ℕ) (h : a ≤ b) :
    ((natArrows.obj (1 : ℕ)).obj (op (morphismIndex 1 ((0 : Fin 1).val + 1)))) _⦋0⦌ :=
  orderNerve.edge (chain a) (chain b) (chain_le h)

/-- The zero morphism of `⟨1⟩` sends a chain of one element to the chain of `1`. -/
theorem push_zero (x : MonoidChain (Multiplicative ℕ) 1) :
    MonoidChain.pushHom (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0).hom.toFun x = chain 0 := by
  refine MonoidChain.ext_one ?_
  rw [MonoidChain.ofList_one_entry]
  rfl

/-- The element of the chain of `a` is `a`. -/
theorem chain_injective : Function.Injective chain := fun a b h => by
  have h1 := congrArg (fun c => c.1 0 1) h
  simp only [MonoidChain.ofList_one_entry] at h1
  exact congrArg Multiplicative.toAdd h1

/-- **Example and non-example.**  In the ordered natural numbers the arrows out of the unit are
the inequalities `0 ≤ b`. -/
theorem exists_unitArrow_natArrow_iff (a b : ℕ) (h : a ≤ b) :
    (∃ v : (loopUnitArrows (0 : Fin 1) natArrows) _⦋0⦌,
      (value _ (not_outOfUnit_id (0 : Fin 1)) natArrows).app _ v = natArrow a b h) ↔ a = 0 := by
  refine (exists_value_iff natArrows (fun _ _ => hasConstantPaths_discrete _) _ _ _).trans ?_
  constructor
  · intro H
    have h0 := H (fun _ => SimplexCategory.const _ _ 0 :
      zeroIndex 1 ⟶ morphismIndex 1 ((0 : Fin 1).val + 1)) (Or.inr fun _ => rfl)
    have h1 := congrArg (fun c : Fin 1 →o MonoidChain (Multiplicative ℕ) 1 => c 0) h0
    change MonoidChain.pushHom _ (chain a) = chain a at h1
    rw [push_zero] at h1
    exact chain_injective h1.symm
  · rintro rfl l φ (⟨d, hd, -⟩ | hφ)
    · exact absurd hd (Nat.not_lt_zero _)
    · refine OrderHom.ext _ _ (funext fun x => ?_)
      show MonoidChain.pushHom _ (if (φ 0).toOrderHom x = 0 then chain 0 else chain b) =
        if (φ 0).toOrderHom x = 0 then chain 0 else chain b
      rw [if_pos (hφ x), push_zero]

/-- **The closed 0-morphisms of the natural numbers are not all connected**: `0` and `1` are
apart. -/
theorem not_isWeakEquivalence_toUnit_loopObjects_natArrows :
    ¬ IsWeakEquivalence (toUnit (loopObjects (0 : Fin 1) natArrows)) := fun h => by
  have hv := isWeakEquivalence_value_zero natArrows
  have hu : IsWeakEquivalence
      (toUnit ((natArrows.obj (1 : ℕ)).obj (op (morphismIndex 1 (0 : Fin 1).val)))) :=
    IsWeakEquivalence.of_comp_left hv (by convert h using 1; exact comp_toUnit _)
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff _).1 hu
  have h1 : chain 0 = chain 1 := congrArg orderNerve.pt
    ((u.uniq (orderNerve.vertex (chain 0))).trans (u.uniq (orderNerve.vertex (chain 1))).symm)
  exact absurd (chain_injective h1) zero_ne_one

/-- The target of the arrow out of the unit `0 ≤ b` is `b`. -/
theorem loopTarget_natArrow (b : ℕ)
    (hp : (UnitPart.outOfUnit (0 : Fin 1) (morphismIndex 1 ((0 : Fin 1).val + 1))).IsTrivialOn
      (natArrow 0 b (Nat.zero_le b))) :
    (value _ (not_looped_id (0 : Fin 1)) natArrows).app _
        ((loopTarget (0 : Fin 1) natArrows).app _
          ((loopUnitArrowsEval (0 : Fin 1) _ hp natArrows).app _
            (symmMonoidalFun.ofNatTrans (𝟙 natArrows)))) =
      orderNerve.vertex (chain b) := by
  have e := congrArg (fun t => t.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 natArrows)))
    (loopUnitArrowsEval_comp_loopTarget (0 : Fin 1) _ hp natArrows)
  refine (congrArg (fun t => (value _ (not_looped_id (0 : Fin 1)) natArrows).app _ t) e).trans ?_
  refine (value_eval_ofNatTrans (𝟙 natArrows) _ _ _ _).trans ?_
  refine OrderHom.ext _ _ (funext fun x => ?_)
  show (if (targetHom (0 : Fin 1) 0).toOrderHom x = 0 then chain 0 else chain b) = chain b
  refine if_neg fun h => ?_
  exact absurd ((targetHom_self_val (0 : Fin 1) x).symm.trans (congrArg Fin.val h)) one_ne_zero

/-- The arrow `a ≤ b` as a 1-morphism of the 2-category. -/
def twoArrow (a b : ℕ) (h : a ≤ b) :
    ((natTwo.obj (1 : ℕ)).obj (op (morphismIndex 2 (1 : Fin 2).val))) _⦋0⦌ :=
  orderNerve.edge (chain a) (chain b) (chain_le h)

/-- **Example and non-example.**  In that 2-category the closed 1-morphisms are `0 ≤ 0` alone:
both the source and the target of a looped direction go to the unit. -/
theorem exists_loopObject_twoArrow_iff (a b : ℕ) (h : a ≤ b) :
    (∃ v : (loopObjects (1 : Fin 2) natTwo) _⦋0⦌,
      (value _ (not_looped_id (1 : Fin 2)) natTwo).app _ v = twoArrow a b h) ↔ a = 0 ∧ b = 0 := by
  refine (exists_value_iff natTwo (fun _ _ => hasConstantPaths_discrete _) _ _ _).trans ?_
  constructor
  · intro H
    let e : Fin 2 → (zeroIndex 2 ⟶ morphismIndex 2 (1 : Fin 2).val) :=
      fun v => Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        fun _ => SimplexCategory.const ⦋0⦌ _ 0
    have hv : ∀ v : Fin 2, chain 0 = if v = 0 then chain a else chain b := fun v => by
      have h0 := H (e v) ⟨0, Nat.one_pos, v, fun _ => rfl⟩
      have h1 := congrArg (fun c : Fin 1 →o MonoidChain (Multiplicative ℕ) 1 => c 0) h0
      change MonoidChain.pushHom _ (if v = 0 then chain a else chain b) =
        if v = 0 then chain a else chain b at h1
      rwa [push_zero] at h1
    exact ⟨chain_injective (hv 0).symm, chain_injective (hv 1).symm⟩
  · rintro ⟨rfl, rfl⟩ l φ -
    refine OrderHom.ext _ _ (funext fun x => ?_)
    show MonoidChain.pushHom _ (if (φ 0).toOrderHom x = 0 then chain 0 else chain 0) =
      if (φ 0).toOrderHom x = 0 then chain 0 else chain 0
    rw [ite_self, push_zero]

section Delooping

/-- The delooping of the natural numbers with its arrows in the direction `d` of three, constant
in the other directions. -/
abbrev natLoop (d : Fin 3) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  gammaMonoid.obj
    ((Functor.pi' fun _ : Fin 1 => Pi.eval (fun _ : Fin 3 => SimplexCategory) d).op ⋙
      (barMon 1).obj (AddCommMonCat.of ℕ))

/-- **Every looped direction counts.**  A cell of multi-index `(1, 1, 0)` of that delooping, `d`
one of the first two directions, is the value of a closed 2-morphism exactly when it is zero: its
faces in the other looped direction are the cell itself, which has to go to the unit too. -/
theorem exists_loopObject_natLoop_iff (d : Fin 3) (hd : d.val < 2)
    (f : (((natLoop d).obj (1 : ℕ)).obj (op (morphismIndex 3 (2 : Fin 3).val))) _⦋0⦌) :
    (∃ v : (loopObjects (2 : Fin 3) (natLoop d)) _⦋0⦌,
      (value _ (not_looped_id (2 : Fin 3)) (natLoop d)).app _ v = f) ↔ f = fun _ => 0 := by
  refine (exists_value_iff (natLoop d) (fun _ _ => hasConstantPaths_discrete _) _ _ f).trans ?_
  constructor
  · intro H
    obtain ⟨d', hd', hne⟩ : ∃ d' : Fin 3, d'.val < 2 ∧ d' ≠ d :=
      if h : d = 0 then ⟨1, Nat.one_lt_two, by subst h; decide⟩ else ⟨0, Nat.two_pos, Ne.symm h⟩
    let φ : morphismIndex 3 (2 : Fin 3).val ⟶ morphismIndex 3 (2 : Fin 3).val :=
      fun e => if e = d' then SimplexCategory.const _ _ 0 else 𝟙 _
    have hφ : φ d = 𝟙 _ := if_neg hne.symm
    have h0 := H φ ⟨d', hd', 0, fun x => by simp [φ]; rfl⟩
    have hr : (((natLoop d).obj (1 : ℕ)).map φ.op).app _ f = f := by
      funext a
      change boxSubmonoid.comap (fun _ : Fin 1 => φ d) (f a) = f a
      rw [hφ]
      rfl
    rw [hr] at h0
    refine h0.symm.trans ?_
    funext a
    change gammaPush _ f a = 0
    exact Finset.sum_eq_zero fun t _ => if_neg fun h => (Fin.succ_ne_zero a) h.symm
  · rintro rfl l φ -
    funext a
    change gammaPush _ (fun t => boxSubmonoid.comap _ ((fun _ => 0) t)) a = boxSubmonoid.comap _ 0
    simp [gammaPush, map_zero]

/-- **The start counts in every looping.**  A cell of multi-index `(1, 1, 0)` of the delooping
along the first direction is the value of an arrow out of the unit of the looping in that
direction exactly when it is zero: it is the degenerate arrow on itself, so its start is itself. -/
theorem exists_loopUnitArrow_natLoop_iff
    (f : (((natLoop 0).obj (1 : ℕ)).obj (op (morphismIndex 3 ((1 : Fin 3).val + 1)))) _⦋0⦌) :
    (∃ v : (loopUnitArrows (1 : Fin 3) (natLoop 0)) _⦋0⦌,
      (value _ (not_outOfUnit_id (1 : Fin 3)) (natLoop 0)).app _ v = f) ↔ f = fun _ => 0 := by
  refine (exists_value_iff (natLoop 0) (fun _ _ => hasConstantPaths_discrete _) _ _ f).trans ?_
  constructor
  · intro H
    let φ : morphismIndex 3 ((1 : Fin 3).val + 1) ⟶ morphismIndex 3 ((1 : Fin 3).val + 1) :=
      fun e => if e = 1 then SimplexCategory.const _ _ 0 else 𝟙 _
    have h0 := H φ (Or.inr fun x => by simp [φ])
    have hr : (((natLoop 0).obj (1 : ℕ)).map φ.op).app _ f = f := by
      funext a
      change boxSubmonoid.comap (fun _ : Fin 1 => φ 0) (f a) = f a
      rw [show φ 0 = 𝟙 _ from if_neg (by decide)]
      rfl
    rw [hr] at h0
    refine h0.symm.trans ?_
    funext a
    change gammaPush _ f a = 0
    exact Finset.sum_eq_zero fun t _ => if_neg fun h => (Fin.succ_ne_zero a) h.symm
  · rintro rfl l φ -
    funext a
    change gammaPush _ (fun t => boxSubmonoid.comap _ ((fun _ => 0) t)) a = boxSubmonoid.comap _ 0
    simp [gammaPush, map_zero]

end Delooping

section WholeLooping

/-- The identity of `(1, …, 1, K)` does not go to the unit in the looping. -/
theorem not_looped_loopCell_id (i : ℕ) (K : Fin (n - i) → SimplexCategory) :
    ¬ (UnitPart.looped i (loopCell i K)).Mem (𝟙 _) :=
  fun ⟨_, hd, hc⟩ => LoopFibres.not_const_id (dif_pos hd) hc

/-- Smashing with the identity written in at `⟨1⟩` is smashing. -/
theorem smashUnital_eq : smashUnital = SegalGamma.smashRight :=
  CategoryTheory.Functor.ext (fun m => (smashUnital_obj_eq m).symm) fun _ _ g => by
    simp [smashUnital, Functor.copyObj]

/-- `⟨1⟩ ∧ ⟨m⟩` is `⟨m⟩`. -/
theorem smashUnital_obj_one (m : SegalGamma) : (smashUnital.obj m).obj (1 : ℕ) = m := by
  rw [smashUnital_eq]
  exact Nat.one_mul m

/-- `⟨0⟩ ∧ ⟨m⟩` is `⟨0⟩`. -/
theorem smashUnital_obj_zero (m : SegalGamma) : (smashUnital.obj m).obj (0 : ℕ) = (0 : ℕ) := by
  rw [smashUnital_eq]
  exact Nat.zero_mul m

/-- Smashing `⟨1⟩` with a morphism is the morphism. -/
theorem smashUnital_map_app_one {m m' : SegalGamma} (g : m ⟶ m') :
    (smashUnital.map g).app (1 : ℕ) ≫ eqToHom (smashUnital_obj_one m') =
      eqToHom (smashUnital_obj_one m) ≫ g := by
  have h : ∀ (F : SegalGamma ⥤ SegalGamma ⥤ SegalGamma), F = SegalGamma.smashRight →
      ∀ (e : (F.obj m).obj (1 : ℕ) = m) (e' : (F.obj m').obj (1 : ℕ) = m'),
      (F.map g).app (1 : ℕ) ≫ eqToHom e' = eqToHom e ≫ g := by
    rintro F rfl e e'
    have v : ∀ (j : ℕ), SegalGamma.oneSmashRightIso.hom.app j =
        eqToHom (show @Eq SegalGamma (1 * j : ℕ) j from Nat.one_mul j) :=
      fun j => SegalGamma.hom_ext fun x => Fin.ext
        ((SegalGamma.oneSmashRightIso_hom_app_hom_toFun_val j x).trans
          (SegalGamma.eqToHom_hom_toFun_val (Nat.one_mul j) x).symm)
    have key := SegalGamma.smashRight_map_app_one_comp_oneSmashRightIso_hom_app g
    rw [v, v] at key
    exact key
  exact h _ smashUnital_eq _ _

/-- The cell under a point of the looping at `(⟨m⟩, K)`: a cell of `C⟨m⟩` of multi-index
`(1, …, 1, K)`. -/
noncomputable def loopingValue (i : Fin (n + 1)) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (m : SegalGamma) (K : Fin (n - i.val) → SimplexCategory) :
    ((loopingAtUnit i C).obj m).obj (op K) ⟶ (C.obj m).obj (op (loopCell i.val K)) :=
  value _ (not_looped_loopCell_id i.val K) (smashUnital.obj m ⋙ C) ≫
    (eqToHom (congrArg C.obj (smashUnital_obj_one m))).app (op (loopCell i.val K))

/-- **The value of the looping at a morphism of `Γ` is that of `C`.**  So the looping multiplies
by the multiplication of `C`. -/
theorem map_loopingValue (i : Fin (n + 1)) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {m m' : SegalGamma} (g : m ⟶ m') (K : Fin (n - i.val) → SimplexCategory) :
    ((loopingAtUnit i C).map g).app (op K) ≫ loopingValue i C m' K =
      loopingValue i C m K ≫ (C.map g).app (op (loopCell i.val K)) := by
  have h : C.map ((smashUnital.map g).app (1 : ℕ)) ≫
        eqToHom (congrArg C.obj (smashUnital_obj_one m')) =
      eqToHom (congrArg C.obj (smashUnital_obj_one m)) ≫ C.map g := by
    rw [← eqToHom_map C (smashUnital_obj_one m'), ← eqToHom_map C (smashUnital_obj_one m),
      ← C.map_comp, ← C.map_comp, smashUnital_map_app_one]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (coherentNat.postcomp_evalAt _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (congrArg (fun t => t.app (op (loopCell i.val K))) h)

/-- **The value of the looping at a map of multi-indices is that of `C`**, in the last
directions. -/
theorem map_loopingValue_index (i : Fin (n + 1)) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (m : SegalGamma) (hC : ∀ K, HasConstantPaths ((C.obj m).obj K))
    {K K' : Fin (n - i.val) → SimplexCategory} (f : K ⟶ K')
    (v : (((loopingAtUnit i C).obj m).obj (op K')) _⦋0⦌) :
    (loopingValue i C m K).app _ ((((loopingAtUnit i C).obj m).map f.op).app _ v) =
      ((C.obj m).map (loopCellHom i.val f).op).app _ ((loopingValue i C m K').app _ v) := by
  let D := (loopedCells.{u} i.val).obj K'
  let g : (((1 : ℕ), op (loopCell i.val K')) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
      ((1 : ℕ), op (loopCell i.val K)) := Prod.mkHom (𝟙 _) (loopCellHom i.val f).op
  let F := smashUnital.obj m ⋙ C
  have hF : HasConstantPaths ((Functor.uncurry.obj F).obj
      (((1 : ℕ), op (loopCell i.val K)) : SegalGamma × _)) := by
    show HasConstantPaths ((C.obj ((smashUnital.obj m).obj (1 : ℕ))).obj _)
    rw [smashUnital_obj_one]
    exact hC _
  have hg := congrArg (fun t => t.app (op ⦋0⦌) v)
    (coherentNat.evalAt_map (F := D) (G := Functor.uncurry.obj F) g hF
      (generator _ (not_looped_loopCell_id i.val K')))
  have hz : (D.map g).app (op ⦋0⦌) (generator _ (not_looped_loopCell_id i.val K')) =
      (((loopedCells.{u} i.val).map f).app
          (((1 : ℕ), op (loopCell i.val K)) : SegalGamma × _)).app (op ⦋0⦌)
            (generator _ (not_looped_loopCell_id i.val K)) := by
    classical
    have e : loopCellHom i.val f ≫ 𝟙 _ = 𝟙 _ ≫ loopCellHom i.val f :=
      (Category.comp_id _).trans (Category.id_comp _).symm
    exact ULift.ext _ _ (Subtype.ext (Prod.ext e (if_neg fun h =>
      not_looped_loopCell_id i.val K ((looped_comp_loopCellHom i.val f (𝟙 _)).1 (e ▸ h)))))
  rw [hz] at hg
  have hG : (Functor.uncurry.obj F).map g = (F.obj (1 : ℕ)).map (loopCellHom i.val f).op := by
    show (F.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _ = _
    rw [F.map_id]
    exact Category.id_comp _
  rw [hG] at hg
  have hp := congrArg (fun t => t.app (op ⦋0⦌) v)
    (coherentNat.precomp_evalAt (G := Functor.uncurry.obj F) ((loopedCells.{u} i.val).map f)
      (((1 : ℕ), op (loopCell i.val K)) : SegalGamma × _)
      (generator _ (not_looped_loopCell_id i.val K)))
  refine (congrArg (fun t => ((eqToHom (congrArg C.obj (smashUnital_obj_one m))).app _).app _ t)
    (hp.trans hg)).trans ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) ((value _ (not_looped_loopCell_id i.val K') F).app _ v))
    ((eqToHom (congrArg C.obj (smashUnital_obj_one m))).naturality (loopCellHom i.val f).op)

/-- **The looping of no directions is the object itself**: at every `(⟨m⟩, K)` taking the value is
a weak homotopy equivalence. -/
theorem isWeakEquivalence_loopingValue_zero (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (m : SegalGamma) (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (loopingValue (0 : Fin (n + 1)) C m K) :=
  have := fun c => (inferInstance : IsIso ((eqToHom (congrArg C.obj (smashUnital_obj_one m))).app
    (op c)))
  (isWeakEquivalence_value_of_forall_not_mem (UnitPart.looped 0 (loopCell (n := n) 0 K))
    (fun _ _ ⟨_, hd, _⟩ => absurd hd (Nat.not_lt_zero _)) (smashUnital.obj m ⋙ C)).comp
    (@isWeakEquivalence_of_isIso _ _ _ (this _))

/-- A morphism through a copy of `⟨0⟩` sends everything to the base point. -/
theorem comp_eq_zero_of_factor {x z y : SegalGamma} (hz : z = (0 : ℕ)) (a : x ⟶ z) (b : z ⟶ y) :
    a ≫ b = SegalGamma.ofFun (m := x) (m' := y) fun _ => 0 := by
  subst hz
  refine SegalGamma.hom_ext fun j => ?_
  show b.hom.toFun (a.hom.toFun j) = _
  rw [Subsingleton.elim (α := Fin 1) (a.hom.toFun j) 0, b.hom.map_point]
  induction j using Fin.cases <;> rfl

/-- Smashing `⟨1⟩` with the map to the base point gives the map to the base point. -/
theorem smashUnital_obj_map_zero (m : SegalGamma) :
    (smashUnital.obj m).map (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0) ≫
        eqToHom (smashUnital_obj_one m) =
      eqToHom (smashUnital_obj_one m) ≫ SegalGamma.ofFun (m := m) (m' := m) fun _ => 0 := by
  let a : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun fun _ => 0
  have h : SegalGamma.ofFun (m := 1) (m' := 1) (fun _ => 0) = a ≫ SegalGamma.unitHom (1 : ℕ) :=
    SegalGamma.hom_ext fun j => by induction j using Fin.cases <;> rfl
  rw [h, Functor.map_comp, Category.assoc,
    comp_eq_zero_of_factor (smashUnital_obj_zero m)]
  let o : m ⟶ (0 : ℕ) := SegalGamma.ofFun fun _ => 0
  rw [← comp_eq_zero_of_factor (x := m) rfl o (SegalGamma.unitHom m), ← Category.assoc]
  exact (comp_eq_zero_of_factor rfl _ _).symm

/-- **With a target with only constant paths the looping at `(⟨m⟩, K)` consists of the cells of
`C⟨m⟩` whose looped boundary is at the unit.** -/
theorem exists_loopingValue_iff (i : Fin (n + 1)) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hC : ∀ (m : SegalGamma) K, HasConstantPaths ((C.obj m).obj K)) (m : SegalGamma)
    (K : Fin (n - i.val) → SimplexCategory)
    (f : ((C.obj m).obj (op (loopCell i.val K))) _⦋0⦌) :
    (∃ v, (loopingValue i C m K).app _ v = f) ↔
      ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ loopCell i.val K),
        (UnitPart.looped i.val (loopCell i.val K)).Mem φ →
          ((C.map (SegalGamma.ofFun (m := m) (m' := m) fun _ => 0)).app (op l)).app _
              (((C.obj m).map φ.op).app _ f) = ((C.obj m).map φ.op).app _ f := by
  let F := smashUnital.obj m ⋙ C
  let hF : ∀ (j : SegalGamma) K, HasConstantPaths ((F.obj j).obj K) := fun j => hC _
  have gen : ∀ (x : SegalGamma) (ex : x = m) (z : x ⟶ x)
      (_ : z ≫ eqToHom ex = eqToHom ex ≫ SegalGamma.ofFun (m := m) (m' := m) fun _ => 0)
      (g : ((C.obj x).obj (op (loopCell i.val K))) _⦋0⦌),
      (∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ loopCell i.val K),
          (UnitPart.looped i.val (loopCell i.val K)).Mem φ →
            ((C.map z).app (op l)).app _ (((C.obj x).map φ.op).app _ g) =
              ((C.obj x).map φ.op).app _ g) ↔
        ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ loopCell i.val K),
          (UnitPart.looped i.val (loopCell i.val K)).Mem φ →
            ((C.map (SegalGamma.ofFun (m := m) (m' := m) fun _ => 0)).app (op l)).app _
              (((C.obj m).map φ.op).app _
                (((eqToHom (congrArg C.obj ex)).app _).app _ g)) =
            ((C.obj m).map φ.op).app _ (((eqToHom (congrArg C.obj ex)).app _).app _ g) := by
    rintro x rfl z hz g
    rw [eqToHom_refl, Category.comp_id, Category.id_comp] at hz
    subst hz
    exact Iff.rfl
  constructor
  · rintro ⟨v, rfl⟩
    exact (gen _ (smashUnital_obj_one m) _ (smashUnital_obj_map_zero m) _).1
      ((exists_value_iff F hF _ (not_looped_loopCell_id i.val K) _).1 ⟨v, rfl⟩)
  · intro hf
    obtain ⟨g, rfl⟩ : ∃ g, ((eqToHom (congrArg C.obj (smashUnital_obj_one m))).app _).app _ g = f :=
      ⟨((eqToHom (congrArg C.obj (smashUnital_obj_one m).symm)).app _).app _ f, by
        have e : ∀ (x : SegalGamma) (ex : x = m),
            ((eqToHom (congrArg C.obj ex)).app _).app (op ⦋0⦌)
              (((eqToHom (congrArg C.obj ex.symm)).app (op (loopCell i.val K))).app _ f) = f := by
          rintro x rfl
          rfl
        exact e _ (smashUnital_obj_one m)⟩
    obtain ⟨v, hv⟩ := (exists_value_iff F hF _ (not_looped_loopCell_id i.val K) g).2
      ((gen _ (smashUnital_obj_one m) _ (smashUnital_obj_map_zero m) g).2 hf)
    exact ⟨v, congrArg
      (fun t => ((eqToHom (congrArg C.obj (smashUnital_obj_one m))).app _).app _ t) hv⟩

/-- A box function restricted along a map that is constant in the direction of its grid is
zero. -/
theorem comap_const_eq_zero {l c : Fin 3 → SimplexCategory} (φ : l ⟶ c) (d : Fin 3)
    (h : ∃ a, ∀ x, (φ d).toOrderHom x = a)
    (b : boxSubmonoid ℕ fun _ : Fin 1 => c d) :
    boxSubmonoid.comap (fun _ : Fin 1 => φ d) b = 0 := by
  obtain ⟨a, ha⟩ := h
  refine Subtype.ext (funext fun p => funext fun q => b.2.1 _ _ ⟨0, ?_⟩)
  exact ((ha _).trans (ha _).symm).le

/-- **The loops of the delooping of the natural numbers are the natural numbers**: at every
`⟨m⟩` each `m`-tuple of cells along the looped direction is the value of a point. -/
theorem exists_loopingValue_natLoop (m : ℕ)
    (f : (((natLoop 0).obj m).obj (op (loopCell (n := 3) 1 (zeroIndex 2)))) _⦋0⦌) :
    ∃ v, (loopingValue (1 : Fin 4) (natLoop 0) m (zeroIndex 2)).app _ v = f := by
  refine (exists_loopingValue_iff (1 : Fin 4) (natLoop 0)
    (fun _ _ => hasConstantPaths_discrete _) m (zeroIndex 2) f).2 fun l φ ⟨d, hd, hc⟩ => ?_
  obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
  have hz : (((natLoop 0).obj m).map φ.op).app _ f = fun _ => 0 :=
    funext fun a => comap_const_eq_zero φ 0 hc (f a)
  rw [hz]
  funext a
  change gammaPush _ (fun _ => 0) a = 0
  simp [gammaPush]

/-- **The looping adds.**  The fold map of `⟨2⟩` onto `⟨1⟩` takes the point of two loops of the
delooping of the natural numbers to a point whose value is their sum. -/
theorem exists_loopingValue_fold
    (f : (((natLoop 0).obj (2 : ℕ)).obj (op (loopCell (n := 3) 1 (zeroIndex 2)))) _⦋0⦌) :
    ∃ v, (loopingValue (1 : Fin 4) (natLoop 0) (2 : ℕ) (zeroIndex 2)).app _ v = f ∧
      (loopingValue (1 : Fin 4) (natLoop 0) (1 : ℕ) (zeroIndex 2)).app _
          ((((loopingAtUnit (1 : Fin 4) (natLoop 0)).map
            (SegalGamma.ofFun (m := 2) (m' := 1) fun _ => 1)).app (op (zeroIndex 2))).app _ v) =
        fun _ => f 0 + f 1 := by
  obtain ⟨v, hv⟩ := exists_loopingValue_natLoop 2 f
  refine ⟨v, hv, ?_⟩
  refine (congrArg (fun t => t.app (op ⦋0⦌) v) (map_loopingValue (1 : Fin 4) (natLoop 0)
    (SegalGamma.ofFun (m := 2) (m' := 1) fun _ => 1) (zeroIndex 2))).trans ?_
  refine (congrArg (fun t => ((natLoop 0).map _).app _ |>.app _ t) hv).trans ?_
  funext a
  obtain rfl : a = 0 := Subsingleton.elim _ _
  change ∑ t : Fin 2, (if (1 : Fin 2) = (1 : Fin 2) then f t else 0) = f 0 + f 1
  simp only [↓reduceIte]
  exact Fin.sum_univ_two f

/-- The multi-index `(1, …, 1, K)` with `k` entries `1` put in front one at a time. -/
theorem loopIndex_apply : ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory) (d : Fin (n + k)),
    NUpleSimplicialSpace.loopIndex k K d =
      if h : d.val < k then ⦋1⦌ else K ⟨d.val - k, by omega⟩
  | 0, _, K, d => by
    rw [dif_neg (Nat.not_lt_zero _)]
    rfl
  | k + 1, n, K, d => by
    induction d using Fin.cases with
    | zero =>
      rw [dif_pos (show ((0 : Fin (n + k + 1)) : ℕ) < k + 1 from k.succ_pos)]
      rfl
    | succ d =>
      refine (loopIndex_apply k K d).trans ?_
      simp only [Fin.val_succ, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]

/-- The cell of the looping has the entries `1` in front, as has that of the iterated looping. -/
theorem loopCell_eq_loopIndex {k : ℕ} (K : Fin n → SimplexCategory) :
    loopCell (n := n + k) k (fun j => K (Fin.cast (Nat.add_sub_cancel n k) j)) =
      NUpleSimplicialSpace.loopIndex k K :=
  funext fun d => (loopIndex_apply k K d).symm

/-- **The looping is Calaque–Scheimbauer's iterated looping at the unit.**  For levels that are
Kan and contractible at `⟨0⟩`, at every `(⟨m⟩, K)` the looping and the `k`-fold looping of `C⟨m⟩`
at the image of an object of `C⟨0⟩`, whichever it is, map to one space by weak equivalences, and
the cells under corresponding points agree. -/
theorem exists_weakEquivalences_loopGamma {k : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (cA : ∀ K, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj K)))
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) (K : Fin n → SimplexCategory) :
    ∃ (L : SSet.{u}) (p : L ⟶ (A.obj m).obj (op (NUpleSimplicialSpace.loopIndex k K)))
      (a : ((loopingAtUnit ⟨k, by omega⟩ A).obj m).obj
          (op fun j => K (Fin.cast (Nat.add_sub_cancel n k) j)) ⟶ L)
      (b : ((loopGamma k A e).obj m).obj (op K) ⟶ L),
      IsWeakEquivalence a ∧ IsWeakEquivalence b ∧
        a ≫ p = loopingValue ⟨k, by omega⟩ A m _ ≫
          eqToHom (congrArg (fun c => (A.obj m).obj (op c)) (loopCell_eq_loopIndex K)) ∧
        b ≫ p = NUpleSimplicialSpace.iteratedLooping.toCell k (A.obj m) (gammaBase A e m) K := by
  let F := smashUnital.obj m ⋙ A
  let e' : (F.obj (0 : ℕ)).Obj :=
    NUpleSimplicialSpace.objMap (eqToHom (congrArg A.obj (smashUnital_obj_zero m).symm)) e
  have cF : ∀ K, IsWeakEquivalence (toUnit ((F.obj (0 : ℕ)).obj K)) := fun K => by
    show IsWeakEquivalence (toUnit ((A.obj ((smashUnital.obj m).obj (0 : ℕ))).obj K))
    rw [smashUnital_obj_zero]
    exact cA K
  obtain ⟨L, p, a, b, ha, hb, hpa, hpb⟩ := LoopingLink.exists_pointedCell_cospan F
    (fun _ => kA _) cF e' K (loopCell_eq_loopIndex K) (not_looped_loopCell_id k _)
  have key : ∀ (x y : SegalGamma) (hx : x = (0 : ℕ)) (hy : y = m) (f : x ⟶ y)
      (p : L ⟶ (A.obj y).obj (op (NUpleSimplicialSpace.loopIndex k K)))
      (b : (NUpleSimplicialSpace.iteratedLooping k (A.obj y) (NUpleSimplicialSpace.objMap (A.map f)
        (NUpleSimplicialSpace.objMap (eqToHom (congrArg A.obj hx.symm)) e))).obj (op K) ⟶ L),
      IsWeakEquivalence b → b ≫ p = NUpleSimplicialSpace.iteratedLooping.toCell k (A.obj y) _ K →
      ∃ b' : ((loopGamma k A e).obj m).obj (op K) ⟶ L, IsWeakEquivalence b' ∧
        b' ≫ p ≫ (eqToHom (congrArg A.obj hy)).app _ =
          NUpleSimplicialSpace.iteratedLooping.toCell k (A.obj m) (gammaBase A e m) K := by
    rintro x y rfl rfl f p b hb h
    obtain rfl := SegalGamma.hom_zero_ext f (SegalGamma.unitHom y)
    exact ⟨b, hb, (congrArg (b ≫ ·) (Category.comp_id p)).trans h⟩
  obtain ⟨b', hb', hpb'⟩ :=
    key _ _ (smashUnital_obj_zero m) (smashUnital_obj_one m) _ p b hb hpb
  refine ⟨L, p ≫ (eqToHom (congrArg A.obj (smashUnital_obj_one m))).app _, a, b', ha, hb', ?_,
    hpb'⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hpa).trans ?_)
  have push : ∀ {c c' : Fin (n + k) → SimplexCategory} (ec : c = c') {P Q : NUpleSimplicialSpace.{u}
      (n + k)} (η : P ⟶ Q),
      eqToHom (congrArg (fun t => P.obj (op t)) ec) ≫ η.app (op c') =
        η.app (op c) ≫ eqToHom (congrArg (fun t => Q.obj (op t)) ec) := by
    rintro c c' rfl P Q η
    simp
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (push (loopCell_eq_loopIndex K) _)).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The looping of a `Γ`-object with Kan levels, contractible at `⟨0⟩`, is contractible at `⟨0⟩`,
as a symmetric monoidal category is: it is weakly equivalent to that of `loopGamma`, whose value
at `⟨0⟩` is. -/
theorem isWeakEquivalence_toUnit_loopingAtUnit_zero {k : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (hA : IsSymmetricMonoidal A)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (e : (A.obj (0 : ℕ)).Obj) (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (toUnit (((loopingAtUnit ⟨k, by omega⟩ A).obj (0 : ℕ)).obj
      (op fun j => K (Fin.cast (Nat.add_sub_cancel n k) j)))) := by
  obtain ⟨L, _, a, b, ha, hb, -, -⟩ := exists_weakEquivalences_loopGamma A kA
    hA.isWeakEquivalence_toUnit_obj_zero e (0 : ℕ) K
  have hz := (hA.loopGamma e).isWeakEquivalence_toUnit_obj_zero (op K)
  have hL : IsWeakEquivalence (toUnit L) := IsWeakEquivalence.of_comp_left hb
    (by rwa [comp_toUnit])
  rw [show toUnit _ = a ≫ toUnit L from (comp_toUnit a).symm]
  exact ha.comp hL

/-- **The objects of the looping are those of Calaque–Scheimbauer's looping at the unit**, over
the cells of multi-index `(1, …, 1, 0, …, 0)` of `A⟨1⟩`. -/
theorem exists_weakEquivalences_loopObjects {k : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + k))
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (cA : ∀ K, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj K)))
    (e : (A.obj (0 : ℕ)).Obj) :
    ∃ (L : SSet.{u})
      (p : L ⟶ (A.obj (1 : ℕ)).obj (op (NUpleSimplicialSpace.loopIndex k (zeroIndex (n + 1)))))
      (a : loopObjects ⟨k, by omega⟩ A ⟶ L)
      (b : ((loopGamma k A e).obj (1 : ℕ)).obj (op (zeroIndex (n + 1))) ⟶ L)
      (he : NUpleSimplicialSpace.loopIndex k (zeroIndex (n + 1)) = morphismIndex (n + 1 + k) k),
      IsWeakEquivalence a ∧ IsWeakEquivalence b ∧
        a ≫ p ≫ eqToHom (congrArg (fun t => (A.obj (1 : ℕ)).obj (op t)) he) =
          value _ (not_looped_id ⟨k, by omega⟩) A ∧
        b ≫ p = NUpleSimplicialSpace.iteratedLooping.toCell k (A.obj (1 : ℕ))
          (gammaBase A e (1 : ℕ)) (zeroIndex (n + 1)) := by
  obtain ⟨L, p, he, a, b, ha, hb, hpa, hpb⟩ := LoopingLink.exists_loopObjects_cospan A kA cA e
  refine ⟨L, p, a, b, he, ha, hb, ?_, hpb⟩
  rw [← Category.assoc, hpa]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans
    (eqToHom_refl _ rfl))).trans (Category.comp_id _))

/-- **The looping is symmetric monoidal.**  That of a symmetric monoidal complete `(n + k)`-fold
Segal space with Kan levels is a symmetric monoidal complete n-fold Segal space in the directions
that are not looped. -/
theorem isSymmetricMonoidalComplete_looping {k : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (hA : IsSymmetricMonoidalComplete A)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) (e : (A.obj (0 : ℕ)).Obj) :
    IsSymmetricMonoidalComplete (loopingAtUnit ⟨k, by omega⟩ A ⋙
      (Functor.whiskeringLeft _ _ _).obj (Functor.pi' fun j : Fin (n + k - k) =>
        Pi.eval (fun _ : Fin n => SimplexCategory) (j.cast (Nat.add_sub_cancel n k))).op) :=
  isSymmetricMonoidalComplete_loopingAtUnit A hA kA e

/-- **The arrows out of the unit are the homotopy fibre over the unit of the source map of the
looping.**  For Kan levels, contractible at `⟨0⟩`, they are weakly equivalent to the homotopy
fibre product of the map that takes the source of a 1-morphism of `loopingAtUnit i C` at `⟨1⟩`
with the map from the contractible space at `⟨0⟩` to `loopObjects i C`. -/
theorem isWeakEquivalence_sourceFibre (i : Fin n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (cC : ∀ K, IsWeakEquivalence (toUnit ((C.obj (0 : ℕ)).obj K))) :
    ∃ f : loopUnitArrows i C ⟶ hoPullback (Z := loopObjects i C)
        (((loopingAtUnit i.castSucc C).obj (1 : ℕ)).map
          (LoopingSource.loopSource i : zeroIndex (n - i.val) ⟶ morphismIndex (n - i.val) 1).op)
        (LoopingSource.zeroToObjects i C),
      IsWeakEquivalence f ∧ IsWeakEquivalence (toUnit (LoopingSource.zeroObjects i C)) :=
  ⟨LoopingSource.toSourceFibre i C, LoopingSource.isWeakEquivalence_toSourceFibre i C kC,
    LoopingSource.isWeakEquivalence_toUnit_zeroObjects i C cC⟩

end WholeLooping

section LoopClass

open LoopClass

/-- The levels of the classifying spaces have one vertex, which is so trivially bounded. -/
theorem subsingleton_vertexLoops (m : SegalGamma) (K : (Fin 2 → SimplexCategory)ᵒᵖ)
    (x y : ((vertexLoops.obj m).obj K) _⦋0⦌) : x = y :=
  (nerveEquiv (C := SingleObj
    (Multiplicative (Fin ((K.unop 1).len + 1) → Fin m → ZMod 2)))).injective rfl

/-- The vertex over a cell. -/
noncomputable def loopsVertex (c : Fin 2 → SimplexCategory) :
    ((vertexLoops.obj (1 : ℕ)).obj (op c)) _⦋0⦌ :=
  (nerveEquiv (C := SingleObj (Multiplicative (Fin ((c 1).len + 1) → Fin 1 → ZMod 2)))).symm
    (SingleObj.star _)

/-- The vertex `v` of the looped direction of the cell of the 1-morphisms. -/
def loopEnd (v : Fin 2) : zeroIndex 2 ⟶ morphismIndex 2 (1 : Fin 2).val :=
  fun d => Fin.cases (motive := fun d => zeroIndex 2 d ⟶ morphismIndex 2 (1 : Fin 2).val d)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (fun _ => SimplexCategory.const ⦋0⦌ _ 0) d

/-- **A loop gives a closed 1-morphism of its own.**  In the classifying spaces some closed
1-morphism has the value of a strict natural map and lies in the component of none: the paths from
its two ends to the unit differ by the loop. -/
theorem exists_loopObject_vertexLoops :
    ∃ v : (loopObjects (1 : Fin 2) vertexLoops) _⦋0⦌,
      (∃ η, (value _ (not_looped_id (1 : Fin 2)) vertexLoops).app _ v =
        (value _ (not_looped_id (1 : Fin 2)) vertexLoops).app _ (coherentNat.ofNatTrans η)) ∧
      ∀ η, SSet.π₀.mk v ≠ SSet.π₀.mk
        (coherentNat.ofNatTrans η : (loopObjects (1 : Fin 2) vertexLoops) _⦋0⦌) := by
  let B := UnitPart.looped (1 : Fin 2).val (morphismIndex 2 (1 : Fin 2).val)
  obtain ⟨v, hv⟩ := exists_π₀_mk_ne_ofNatTrans B (fun _ => False)
    (fun _ _ => (or_iff_left fun h => h 0).symm) (not_looped_id (1 : Fin 2)) loopEnd
    (fun _ => rfl) rfl id
  exact ⟨v, ⟨B.cellNat (loopsVertex _) fun _ _ _ => subsingleton_vertexLoops _ _ _ _,
    subsingleton_vertexLoops _ _ _ _⟩, hv⟩

/-- **A loop gives an arrow out of the unit of its own.**  In the classifying spaces some arrow out
of the unit of the looping has the value of a strict natural map and lies in the component of
none: the paths from the ends of its target to the unit differ by the loop. -/
theorem exists_loopUnitArrow_vertexLoops :
    ∃ v : (loopUnitArrows (1 : Fin 2) vertexLoops) _⦋0⦌,
      (∃ η, (value _ (not_outOfUnit_id (1 : Fin 2)) vertexLoops).app _ v =
        (value _ (not_outOfUnit_id (1 : Fin 2)) vertexLoops).app _ (coherentNat.ofNatTrans η)) ∧
      ∀ η, SSet.π₀.mk v ≠ SSet.π₀.mk
        (coherentNat.ofNatTrans η : (loopUnitArrows (1 : Fin 2) vertexLoops) _⦋0⦌) := by
  let B := UnitPart.outOfUnit (1 : Fin 2) (morphismIndex 2 ((1 : Fin 2).val + 1))
  obtain ⟨v, hv⟩ := exists_π₀_mk_ne_ofNatTrans B (fun z => z = 0) (fun _ _ => Iff.rfl)
    (not_outOfUnit_id (1 : Fin 2)) (fun v => loopEnd v ≫ targetHom (1 : Fin 2))
    (fun v => (targetHom_ne_val (show (0 : Fin 2) ≠ 1 by decide) _).trans rfl) rfl
    (fun h => one_ne_zero ((targetHom_self_val (1 : Fin 2) _).symm.trans (congrArg Fin.val h)))
  exact ⟨v, ⟨B.cellNat (loopsVertex _) fun _ _ _ => subsingleton_vertexLoops _ _ _ _,
    subsingleton_vertexLoops _ _ _ _⟩, hv⟩

end LoopClass

section UnitSource

open CobordismProgram

/-- The multi-index of 1-morphisms is the one of `(0 + 1)`-morphisms. -/
def arrowHom (n : ℕ) : arrowIndex n ⟶ morphismIndex (n + 1) ((0 : Fin (n + 1)).val + 1) :=
  fun d => Fin.cases (motive := fun d => arrowIndex n d ⟶
      morphismIndex (n + 1) ((0 : Fin (n + 1)).val + 1) d)
    (𝟙 ⦋1⦌) (fun _ => SimplexCategory.const _ _ 0) d

/-- The 1-morphism of the pointed cell of the arrows out of the unit. -/
noncomputable def arrowVertex (n : ℕ) :
    ((pointedCellDiagram.{u} (UnitPart.outOfUnit (0 : Fin (n + 1))
      (morphismIndex (n + 1) ((0 : Fin (n + 1)).val + 1)))).obj
      (((1 : ℕ), op (arrowIndex n)) : SegalGamma × _)) _⦋0⦌ :=
  ULift.up ⟨(arrowHom n, (1 : Fin 2)), by
    rintro (⟨d, hd, -⟩ | h)
    · exact absurd hd (Nat.not_lt_zero _)
    · exact absurd (congrArg Fin.val (h (1 : Fin 2))) one_ne_zero⟩

/-- The unit of the pointed cell of the arrows out of the unit: its start, at the base point. -/
noncomputable def unitVertex (n : ℕ) :
    ((pointedCellDiagram.{u} (UnitPart.outOfUnit (0 : Fin (n + 1))
      (morphismIndex (n + 1) ((0 : Fin (n + 1)).val + 1)))).obj
      (((0 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _)) _⦋0⦌ :=
  ULift.up ⟨(CobordismProgram.sourceHom n ≫ arrowHom n, (0 : Fin 1)), fun _ => rfl⟩

/-- The start of the 1-morphism is the image of the unit. -/
theorem map_sourceArrow_arrowVertex (n : ℕ) :
    ((pointedCellDiagram.{u} (UnitPart.outOfUnit (0 : Fin (n + 1)) _)).map (sourceArrow n)).app _
        (arrowVertex n) =
      ((pointedCellDiagram.{u} (UnitPart.outOfUnit (0 : Fin (n + 1)) _)).map (unitArrow n)).app _
        (unitVertex n) := by
  classical
  refine ULift.ext _ _ (Subtype.ext (Prod.ext (Category.id_comp _).symm ?_))
  exact (if_pos (Or.inr fun _ => rfl)).trans (if_pos (Or.inr fun _ => rfl)).symm

/-- The comparison with the 1-morphisms with source identified with the unit: the value at the
1-morphism, the value at the unit, and the paths on the two arrows to the start. -/
noncomputable def toUnitSource (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    loopUnitArrows (0 : Fin (n + 1)) C ⟶ unitSourceArrows C :=
  hoPullback.mk
    (coherentNat.evalAt (G := Functor.uncurry.obj C)
      (((1 : ℕ), op (arrowIndex n)) : SegalGamma × _) (arrowVertex n))
    (hoPullback.mk
      (coherentNat.evalAt (G := Functor.uncurry.obj C)
        (((0 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _) (unitVertex n))
      (coherentNat.evalAt (G := Functor.uncurry.obj C)
        (((1 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _)
        (((pointedCellDiagram.{u} _).map (sourceArrow n)).app _ (arrowVertex n)))
      (evalEdge (G := Functor.uncurry.obj C) (unitArrow n) (unitVertex n))
      ((congrArg (_ ≫ ·) (uncurry_map_unitArrow C).symm).trans
        (evalEdge_ev_zero (unitArrow n) (unitVertex n)).symm)
      ((Category.comp_id _).trans
        ((congrArg (coherentNat.evalAt _) (map_sourceArrow_arrowVertex n)).trans
          (evalEdge_ev_one (unitArrow n) (unitVertex n)).symm)))
    (evalEdge (G := Functor.uncurry.obj C) (sourceArrow n) (arrowVertex n))
    ((congrArg (_ ≫ ·) (uncurry_map_sourceArrow C).symm).trans
      (evalEdge_ev_zero (sourceArrow n) (arrowVertex n)).symm)
    ((hoPullback.mk_snd _ _ _ _ _).trans (evalEdge_ev_one (sourceArrow n) (arrowVertex n)).symm)

/-- Evaluation on an arrow after precomposition is evaluation at the image vertex. -/
theorem precomp_evalEdge {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}} (α : F' ⟶ F)
    {d d' : D} (a : d ⟶ d') (x : F'.obj d _⦋0⦌) :
    coherentNat.precomp α G ≫ evalEdge (G := G) a x = evalEdge a ((α.app d).app _ x) := by
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
  ext q ⟨t, φ⟩
  exact congrArg
    (fun y => (φ.1 1 (ComposableArrows.mk₁ a)).app q
      (y, (t, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop))))
    (NatTrans.naturality_apply (α.app d) ((SimplexCategory.const q.unop ⦋0⦌ 0).op) x)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- The image of the 1-morphism of the pointed cell is the cell. -/
theorem cellNat_arrowVertex
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex (n + 1) ((0 : Fin (n + 1)).val + 1)))) _⦋0⦌)
    (hp : (UnitPart.outOfUnit (0 : Fin (n + 1)) _).IsTrivialOn p) :
    ((lift ((UnitPart.outOfUnit (0 : Fin (n + 1)) _).cellNat p hp) (toPointCell _)).app
        (((1 : ℕ), op (arrowIndex n)) : SegalGamma × _)).app _ (arrowVertex n) =
      withCell (((A.obj (1 : ℕ)).map (arrowHom n).op).app _ p) := by
  refine Prod.ext ?_ rfl
  change ((A.obj (1 : ℕ)).obj (op (arrowIndex n))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    (((A.map (SegalGamma.ofFun (m := 1) fun _ => (1 : Fin 2))).app _).app _
      (((A.obj (1 : ℕ)).map (arrowHom n).op).app _ p)) = _
  have h1 : SegalGamma.ofFun (m := 1) (fun _ => (1 : Fin 2)) = 𝟙 _ :=
    SegalGamma.hom_ext fun t => by fin_cases t <;> rfl
  have h2 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [h1, h2, A.map_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The evaluations at a cell agree: followed by the comparison, the evaluation at the cell is the
evaluation of `CobordismProgram.unitSourceEval` at it, for some object of `A⟨0⟩` as its start. -/
theorem loopUnitArrowsEval_comp_toUnitSource
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex (n + 1) ((0 : Fin (n + 1)).val + 1)))) _⦋0⦌)
    (hp : (UnitPart.outOfUnit (0 : Fin (n + 1)) _).IsTrivialOn p)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    ∃ (q : (A.obj (0 : ℕ)).Obj)
      (h : (sourceMap (A.obj (1 : ℕ))).app _ (((A.obj (1 : ℕ)).map (arrowHom n).op).app _ p) =
        (unitMap A).app _ q),
      loopUnitArrowsEval (0 : Fin (n + 1)) p hp C ≫ toUnitSource n C =
        unitSourceEval C (((A.obj (1 : ℕ)).map (arrowHom n).op).app _ p) q h := by
  let Φ := lift ((UnitPart.outOfUnit (0 : Fin (n + 1)) _).cellNat p hp) (toPointCell _)
  have hx1 := cellNat_arrowVertex p hp
  have hx0 : (Φ.app (((0 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _)).app _ (unitVertex n) =
      withCell ((Φ.app (((0 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _)).app _
        (unitVertex n)).1 :=
    Prod.ext rfl (congrArg (fun t => ULift.up (Quot.mk _ t))
      (funext fun _ => Subsingleton.elim _ _))
  have nat : ∀ {d d' : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ} (a : d ⟶ d') x,
      (Φ.app d').app (op ⦋0⦌) (((pointedCellDiagram.{u} _).map a).app _ x) =
        ((objectsDiagram A).map a).app _ ((Φ.app d).app _ x) := fun a x =>
    congrArg (fun t => t.app (op ⦋0⦌) x) (Φ.naturality a)
  have h2 : ((objectsDiagram A).map (sourceArrow n)).app _
      (withCell (((A.obj (1 : ℕ)).map (arrowHom n).op).app _ p)) =
      ((objectsDiagram A).map (unitArrow n)).app _ (withCell
        ((Φ.app (((0 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _)).app _ (unitVertex n)).1) := by
    rw [← hx1, ← hx0]
    exact (nat (sourceArrow n) _).symm.trans ((congrArg (fun t => (Φ.app _).app _ t)
      (map_sourceArrow_arrowVertex n)).trans (nat (unitArrow n) _))
  have h : (sourceMap (A.obj (1 : ℕ))).app _ (((A.obj (1 : ℕ)).map (arrowHom n).op).app _ p) =
      (unitMap A).app _ ((Φ.app (((0 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _)).app _
        (unitVertex n)).1 := by
    have h3 := congrArg Prod.fst h2
    change (((Functor.uncurry.obj A).map (sourceArrow n)).app _ _) =
      ((Functor.uncurry.obj A).map (unitArrow n)).app _ _ at h3
    rwa [uncurry_map_sourceArrow, uncurry_map_unitArrow] at h3
  refine ⟨_, h, ?_⟩
  have evalAt_comp : ∀ d x, loopUnitArrowsEval (0 : Fin (n + 1)) p hp C ≫
      coherentNat.evalAt (G := Functor.uncurry.obj C) d x =
        coherentNat.evalAt d ((Φ.app d).app _ x) := fun d x => by
    ext Δ φ
    exact congrArg SSet.yonedaEquiv (CoherentFamily.evalAt_precomp Φ d x φ.1)
  have evalEdge_comp : ∀ {d d'} (a : d ⟶ d') x, loopUnitArrowsEval (0 : Fin (n + 1)) p hp C ≫
      evalEdge (G := Functor.uncurry.obj C) a x = evalEdge a ((Φ.app d).app _ x) := fun a x =>
    precomp_evalEdge Φ a x
  rw [toUnitSource, unitSourceEval]
  refine (hoPullback.comp_mk _ _ _ _ _ _).trans ?_
  congr 1
  · exact (evalAt_comp _ _).trans (congrArg _ hx1)
  · refine (hoPullback.comp_mk _ _ _ _ _ _).trans ?_
    congr 1
    · exact (evalAt_comp _ _).trans (congrArg _ hx0)
    · exact (evalAt_comp _ _).trans (congrArg _ ((nat (sourceArrow n) _).trans
        (congrArg (fun t => ((objectsDiagram A).map (sourceArrow n)).app _ t) hx1)))
    · exact (evalEdge_comp _ _).trans (congrArg _ hx0)
  · exact (evalEdge_comp _ _).trans (congrArg _ hx1)

end UnitSource

end CobordismSingularities.LoopMorphismsSanity
