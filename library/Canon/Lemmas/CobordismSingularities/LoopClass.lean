import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.CobordismSingularities.GroupNerveTarget
import Canon.Lemmas.HigherCat.DeloopGamma
import Mathlib.Data.ZMod.Basic

/-!
# Classes of loops in the classifying spaces of the groups of functions on vertices

At a multi-index the group is the tuples of functions to `ℤ/2` on the vertices of the second
direction.  A point of a looping of its classifying space over a cell carries an element of `ℤ/2`,
read on the paths from two faces at opposite ends of the looped direction to the unit.  It is
constant on path components and `0` at the strict natural maps, and a cocycle makes it `1`.

## Main definitions and results

* `CobordismSingularities.LoopClass.vertexLoops`: the classifying spaces, as a `Γ`-object.
* `CobordismSingularities.LoopClass.exists_π₀_mk_ne_ofNatTrans`: a point in the component of no
  strict natural map.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace CobordismSingularities.LoopClass

open GroupNerveTarget

/-- The push-forward of tuples along a pointed map, as an additive homomorphism. -/
noncomputable def pushAdd {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) :
    (Fin m → ZMod 2) →+ (Fin k → ZMod 2) where
  toFun := gammaPush f
  map_zero' := congrArg Multiplicative.toAdd (map_one (gammaPushHom (M := ZMod 2) f))
  map_add' a b := congrArg Multiplicative.toAdd
    (map_mul (gammaPushHom (M := ZMod 2) f) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))

/-- The groups of tuples of functions to `ℤ/2` on the vertices of the second direction. -/
noncomputable def vertexMonoids : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ MonCat.{0} where
  obj m :=
    { obj := fun K => MonCat.of (Multiplicative (Fin ((K.unop 1).len + 1) → Fin m → ZMod 2))
      map := fun w => MonCat.ofHom (AddMonoidHom.toMultiplicative
        { toFun := fun s y => s ((w.unop 1).toOrderHom y)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }) }
  map f :=
    { app := fun K => MonCat.ofHom (AddMonoidHom.toMultiplicative
        ((pushAdd f.hom.toFun).compLeft (Fin ((K.unop 1).len + 1))))
      naturality := fun _ _ _ => rfl }
  map_id m := by
    refine NatTrans.ext (funext fun K => MonCat.hom_ext (MonoidHom.ext fun s => ?_))
    exact funext fun y => gammaPush_id
      (Multiplicative.toAdd (α := Fin ((K.unop 1).len + 1) → Fin m → ZMod 2) s y)
  map_comp {m _ _} f g := by
    refine NatTrans.ext (funext fun K => MonCat.hom_ext (MonoidHom.ext fun s => ?_))
    exact funext fun y => (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point
      (Multiplicative.toAdd (α := Fin ((K.unop 1).len + 1) → Fin m → ZMod 2) s y)).symm

/-- Their classifying spaces: constant in the first direction, with one copy of `B(ℤ/2)` for every
vertex of the second. -/
noncomputable abbrev vertexLoops : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  vertexMonoids ⋙ (Functor.whiskeringRight _ _ _).obj (MonCat.toCat ⋙ nerveFunctor)

/-- The diagram of the monoids. -/
noncomputable abbrev monoids : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ ⥤ MonCat.{0} :=
  Functor.uncurry.obj vertexMonoids

/-- The comparison of the diagram of nerves with the target. -/
noncomputable def toVertexLoops : target monoids ⟶ Functor.uncurry.obj vertexLoops where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans
    (((MonCat.toCat ⋙ nerveFunctor).map_comp _ _).trans (Category.id_comp _).symm)

/-- The comparison of the target with the diagram of nerves. -/
noncomputable def ofVertexLoops : Functor.uncurry.obj vertexLoops ⟶ target monoids where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans
    ((((MonCat.toCat ⋙ nerveFunctor).map_comp _ _).symm).trans (Category.id_comp _).symm)

/-- The tuple with the entry `1` at `j`, and none for the base point. -/
def unitTuple {m : ℕ} (j : Fin (m + 1)) : Fin m → ZMod 2 :=
  gammaPush (fun x : Fin 2 => if x = 0 then 0 else j) fun _ => 1

/-- Pointed maps carry these tuples to these tuples. -/
theorem gammaPush_unitTuple {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (hg : g 0 = 0)
    (j : Fin (m + 1)) : gammaPush g (unitTuple j) = unitTuple (g j) := by
  refine (gammaPush_comp _ g hg _).trans (congrArg (fun t => gammaPush t _) (funext fun x => ?_))
  fin_cases x <;> simp [hg]

variable {c : Fin 2 → SimplexCategory}

/-- The morphisms into a cell on its side at the vertex `1` of the looped direction. -/
def OnEnd {l : Fin 2 → SimplexCategory} (φ : l ⟶ c) : Prop :=
  ∀ x, ((φ 0).toOrderHom x).val = 1

/-- A morphism on a side is in the boundary of the looping. -/
theorem looped_of_onEnd {l : Fin 2 → SimplexCategory} {φ : l ⟶ c} (h : OnEnd φ) :
    (UnitPart.looped 1 c).Mem φ :=
  ⟨0, Nat.one_pos, (φ 0).toOrderHom 0, fun x => Fin.ext ((h x).trans (h 0).symm)⟩

/-- A morphism in the boundary of the looping of which one vertex is on the side is on it. -/
theorem onEnd_of_looped {l l' : Fin 2 → SimplexCategory} {w : l' ⟶ l} {φ : l ⟶ c}
    (hφ : (UnitPart.looped 1 c).Mem φ) (h : OnEnd (w ≫ φ)) : OnEnd φ := by
  obtain ⟨q, hq, a, ha⟩ := hφ
  obtain rfl : q = 0 := Fin.ext (Nat.lt_one_iff.1 hq)
  intro y
  rw [ha y]
  exact (congrArg Fin.val (ha ((w 0).toOrderHom 0)).symm).trans (h 0)

variable (B : UnitPart c) (S : Fin ((c 1).len + 1) → Prop)
  (hB : ∀ ⦃l : Fin 2 → SimplexCategory⦄ (φ : l ⟶ c),
    B.Mem φ ↔ (UnitPart.looped 1 c).Mem φ ∨ ∀ z, S ((φ 1).toOrderHom z))

open scoped Classical in
/-- The cocycle of the loop: the generator on the arrows that carry the interior to the side at
the vertex `1`, at the vertices outside `S`. -/
noncomputable def loopCocycle : Cocycle (pointedCell B ⋙ uliftFunctor.{0, 0}) monoids where
  elt {d d'} a x :=
    Multiplicative.ofAdd (α := Fin ((d'.2.unop 1).len + 1) → Fin d'.1 → ZMod 2) fun y =>
      if ¬ ((UnitPart.looped 1 c).Mem x.down.1.1 ∨
            S ((x.down.1.1 1).toOrderHom ((a.2.unop 1).toOrderHom y))) ∧
          OnEnd (a.2.unop ≫ x.down.1.1) then
        unitTuple (a.1.hom.toFun x.down.1.2) else 0
  id d x := congrArg Multiplicative.ofAdd (funext fun y =>
    if_neg fun h => h.1 (Or.inl (looped_of_onEnd ((Category.id_comp x.down.1.1) ▸ h.2))))
  comp {d d' d''} α β x := by
    rcases x with ⟨⟨⟨φ, j⟩, hj⟩⟩
    refine congrArg Multiplicative.ofAdd (funext fun y => ?_)
    let z := (α.2.unop 1).toOrderHom ((β.2.unop 1).toOrderHom y)
    change (if ¬ ((UnitPart.looped 1 c).Mem φ ∨ S ((φ 1).toOrderHom z)) ∧
        OnEnd ((α ≫ β).2.unop ≫ φ) then unitTuple ((α ≫ β).1.hom.toFun j) else 0) =
      (if ¬ ((UnitPart.looped 1 c).Mem (α.2.unop ≫ φ) ∨ S ((φ 1).toOrderHom z)) ∧
          OnEnd (β.2.unop ≫ α.2.unop ≫ φ) then
        unitTuple (β.1.hom.toFun (if B.Mem (α.2.unop ≫ φ) then 0 else α.1.hom.toFun j)) else 0) +
      gammaPush β.1.hom.toFun (if ¬ ((UnitPart.looped 1 c).Mem φ ∨ S ((φ 1).toOrderHom z)) ∧
          OnEnd (α.2.unop ≫ φ) then unitTuple (α.1.hom.toFun j) else 0)
    have h0 : gammaPush (M := ZMod 2) β.1.hom.toFun 0 = 0 := by
      funext t
      simp [gammaPush]
    rw [show (α ≫ β).2.unop ≫ φ = β.2.unop ≫ α.2.unop ≫ φ from Category.assoc _ _ _]
    by_cases hS : S ((φ 1).toOrderHom z)
    · simp [hS, h0]
    by_cases hφ : (UnitPart.looped 1 c).Mem φ
    · have hφ' := (UnitPart.looped 1 c).comp α.2.unop hφ
      simp [hφ, hφ', h0]
    by_cases h1 : OnEnd (α.2.unop ≫ φ)
    · have h2 : OnEnd (β.2.unop ≫ α.2.unop ≫ φ) := fun x => h1 _
      simp only [hS, hφ, h1, h2, looped_of_onEnd h1, or_false, not_false_eq_true, and_self,
        if_true, not_true_eq_false, false_and, if_false, zero_add]
      exact (gammaPush_unitTuple _ β.1.hom.map_point _).symm
    by_cases hL : (UnitPart.looped 1 c).Mem (α.2.unop ≫ φ)
    · have h2 : ¬ OnEnd (β.2.unop ≫ α.2.unop ≫ φ) := fun h => h1 (onEnd_of_looped hL h)
      simp [h1, h2, h0]
    have hBL : ¬ B.Mem (α.2.unop ≫ φ) := fun h =>
      ((hB _).1 h).elim hL fun h => hS (h ((β.2.unop 1).toOrderHom y))
    simp only [hS, hφ, h1, hL, hBL, or_self, not_false_eq_true, true_and, and_false, if_false,
      h0, add_zero]
    rfl

/-- The entry at the one vertex of a tuple of one function. -/
noncomputable def entry :
    monoids.obj (((1 : ℕ), op (zeroIndex 2)) : SegalGamma × _) →* Multiplicative (ZMod 2) where
  toFun s :=
    Multiplicative.ofAdd
      (Multiplicative.toAdd (α := Fin 1 → Fin 1 → ZMod 2) s (0 : Fin 1) (0 : Fin 1))
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The image of the unit in `⟨1⟩`. -/
abbrev baseArrow : (((0 : ℕ), op (zeroIndex 2)) : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) ⟶
    ((1 : ℕ), op (zeroIndex 2)) :=
  Prod.mkHom (SegalGamma.ofFun Fin.elim0) (𝟙 _)

/-- The restriction of a cell to one of its vertices. -/
abbrev vertexArrow (e : zeroIndex 2 ⟶ c) :
    (((1 : ℕ), op c) : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), op (zeroIndex 2)) :=
  Prod.mkHom (𝟙 _) e.op

include hB in
/-- A point over the classifying spaces that is in the component of no strict natural map, for a
part that holds the boundary of the looping and what maps into `S`, and two opposite vertices of
the looped direction over one vertex outside `S`. -/
theorem exists_π₀_mk_ne_ofNatTrans (hid : ¬ B.Mem (𝟙 c)) (e : Fin 2 → (zeroIndex 2 ⟶ c))
    (he : ∀ v, ((e v 0).toOrderHom 0).val = v.val) (he' : e 1 1 = e 0 1)
    (hS : ¬ S ((e 1 1).toOrderHom 0)) :
    ∃ v : (coherentNat (pointedCellDiagram.{0} B) (Functor.uncurry.obj vertexLoops)) _⦋0⦌,
      ∀ η : pointedCellDiagram.{0} B ⟶ Functor.uncurry.obj vertexLoops,
        SSet.π₀.mk v ≠ SSet.π₀.mk (coherentNat.ofNatTrans η) := by
  classical
  obtain ⟨w, hw⟩ := exists_edgeElt_eq (loopCocycle B S hB)
  refine ⟨(coherentNat.postcomp _ toVertexLoops).app _ w, fun η h => ?_⟩
  have h' := congrArg (SSet.mapπ₀ (coherentNat.postcomp (pointedCellDiagram.{0} B) ofVertexLoops)) h
  change SSet.π₀.mk _ = SSet.π₀.mk _ at h'
  rw [coherentNat.postcomp_ofNatTrans] at h'
  have hret : toVertexLoops ≫ ofVertexLoops = 𝟙 _ := by
    ext X : 2
    exact Category.id_comp _
  have hw' : (coherentNat.postcomp (pointedCellDiagram.{0} B) ofVertexLoops).app _
      ((coherentNat.postcomp _ toVertexLoops).app _ w) = w :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((coherentNat.postcomp_comp _ toVertexLoops ofVertexLoops).symm.trans
        ((congrArg (coherentNat.postcomp _) hret).trans (coherentNat.postcomp_id _ _)))
      (op ⦋0⦌)) w :)
  rw [hw'] at h'
  have hmem : ∀ v, (UnitPart.looped 1 c).Mem (e v) := fun v =>
    ⟨0, Nat.one_pos, (e v 0).toOrderHom 0,
      fun (x : Fin 1) => congrArg (e v 0).toOrderHom (Subsingleton.elim x 0)⟩
  let g : (pointedCell B ⋙ uliftFunctor.{0, 0}).obj
      (((1 : ℕ), op c) : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) :=
    ULift.up ⟨(𝟙 c, (1 : Fin 2)), fun h => absurd h hid⟩
  let y : Fin 2 → (pointedCell B ⋙ uliftFunctor.{0, 0}).obj
      (((0 : ℕ), op (zeroIndex 2)) : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) :=
    fun v => ULift.up ⟨(e v, (0 : Fin 1)), fun _ => rfl⟩
  have hy : ∀ v, (pointedCell B ⋙ uliftFunctor.{0, 0}).map (vertexArrow (e v)) g =
      (pointedCell B ⋙ uliftFunctor.{0, 0}).map baseArrow (y v) := fun v => by
    refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))
    · show e v ≫ 𝟙 c = 𝟙 (zeroIndex 2) ≫ e v
      rw [Category.comp_id, Category.id_comp]
    exact (if_pos ((Category.comp_id (e v)).symm ▸ (hB (e v)).2 (Or.inl (hmem v)))).trans
      (if_pos ((Category.id_comp (e v)).symm ▸ (hB (e v)).2 (Or.inl (hmem v)))).symm
  have hβ : ∀ s, entry (monoids.map baseArrow s) = 1 := fun s => by
    refine congrArg Multiplicative.ofAdd ?_
    show gammaPush (M := ZMod 2) (m := 0) (k := 1) baseArrow.1.hom.toFun
      (Multiplicative.toAdd (α := Fin 1 → Fin 0 → ZMod 2) s (0 : Fin 1)) (0 : Fin 1) = 0
    exact Finset.sum_eq_zero fun q _ => q.elim0
  have hα : ∀ s, entry (monoids.map (vertexArrow (e 1)) s) =
      entry (monoids.map (vertexArrow (e 0)) s) := fun s => by
    refine congrArg Multiplicative.ofAdd ?_
    let t : Fin ((c 1).len + 1) → Fin 1 → ZMod 2 :=
      Multiplicative.toAdd (α := Fin ((c 1).len + 1) → Fin 1 → ZMod 2) s
    show gammaPush (M := ZMod 2) (m := 1) (k := 1) (vertexArrow (e 1)).1.hom.toFun
        (t ((e 1 1).toOrderHom 0)) (0 : Fin 1) =
      gammaPush (M := ZMod 2) (m := 1) (k := 1) (vertexArrow (e 0)).1.hom.toFun
        (t ((e 0 1).toOrderHom 0)) (0 : Fin 1)
    rw [he']
  have hc : pairClass (fun v => vertexArrow (e v)) baseArrow g y entry w = 0 :=
    (pairClass_eq_of_π₀ (P := monoids) (fun v => vertexArrow (e v)) baseArrow g y entry hy hβ hα
      h').trans (pairClass_ofNatTrans _ _ _ _ _ _)
  have hbase : ∀ v, entry (edgeElt (F := source (pointedCell B ⋙ uliftFunctor.{0, 0})) baseArrow
      (y v) w) = 1 := fun v => by
    rw [hw]
    exact congrArg Multiplicative.ofAdd
      ((congrFun (if_neg fun h => h.1 (Or.inl (hmem v))) (0 : Fin 1)).trans rfl)
  have hgen : ∀ v, entry (edgeElt (F := source (pointedCell B ⋙ uliftFunctor.{0, 0}))
      (vertexArrow (e v)) g w) = Multiplicative.ofAdd (if v = 1 then 1 else 0) := fun v => by
    rw [hw]
    refine congrArg Multiplicative.ofAdd ?_
    show (if ¬ ((UnitPart.looped 1 c).Mem (𝟙 c) ∨ S ((e v 1).toOrderHom 0)) ∧
      OnEnd (e v ≫ 𝟙 c) then unitTuple ((vertexArrow (e v)).1.hom.toFun (1 : Fin 2)) else
        (0 : Fin 1 → ZMod 2)) (0 : Fin 1) = _
    rw [Category.comp_id]
    fin_cases v
    · rw [if_neg fun h => absurd ((he 0).symm.trans (h.2 0)) (by decide)]
      rfl
    · rw [if_pos ⟨fun h => h.elim (fun h => hid ((hB _).2 (Or.inl h))) hS,
        fun (x : Fin 1) => (Subsingleton.elim x 0).symm ▸ he 1⟩]
      rfl
  rw [pairClass, map_mul entry, map_mul entry, map_mul entry, hgen, hgen, hbase, hbase] at hc
  exact absurd hc (by decide)

end CobordismSingularities.LoopClass
