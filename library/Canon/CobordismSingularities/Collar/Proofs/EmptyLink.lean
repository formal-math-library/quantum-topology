import Canon.CobordismSingularities.Collar.Proofs.WallMap
import Canon.CobordismSingularities.Proofs.Assembly.Collapse

/-!
# The collar part of an empty link

When a link is empty the product with it forgets a bordism with free boundary and keeps its wall.
The square of the framed bordisms of dimension `m + 1`, the bordisms with free boundary, the
empty ones and the framed bordisms of dimension `m` is cocartesian for a target as soon as the
target sees closed `i`-morphisms, arrows out of the unit and closed `(i + 1)`-morphisms as
these three diagrams, the last through the wall of the middle one.

## Main definitions

* `CobordismSingularities.Collar.inclTo V h`: the inclusion into a part of the bordisms with free
  boundary that contains the included framed bordisms.
* `CobordismSingularities.Collar.wallCell`, `wallCellHom`: the wall of an arrow out of the unit as
  a closed cell one level higher.

## Main results

* `CobordismSingularities.Collar.isCocartesianFor_wallMap`: the square.
* `CobordismSingularities.Collar.isCocartesianFor_wallMap_of_cells`: from three cells.
-/

open CategoryTheory Simplicial Opposite Limits Bundle HigherBord CobordismLow CobordismLow.Local
open HigherCat hiding toPoint
open CobordismProgram.Retract (IsEquivFor toPoint point point_hom_ext collapse collapseMap
  inl_collapseMap inr_collapseMap)
open CobordismSingularities.Test (bdryDiagram)

noncomputable section

namespace CobordismSingularities.Collar

variable {m d : ℕ}

/-- A part of the bordisms with free boundary contains the included framed bordisms. -/
def ContainsFramed (V : Sub (bdryDiagram m d)) : Prop :=
  ∀ ⦃U : Index d⦄ ⦃L : SimplexCategoryᵒᵖ⦄
    (p : ((Functor.uncurry.obj (PBordFrGamma (m + 1) d)).obj U).obj L),
    V.Mem (((Functor.uncurry.map (PBordFrBdryGamma.inclusion m d)).app U).app L p)

/-- The inclusion into such a part. -/
def inclTo (V : Sub (bdryDiagram m d)) (h : ContainsFramed V) :
    Functor.uncurry.obj (PBordFrGamma (m + 1) d) ⟶ V.toDiagram :=
  Sub.lift (Functor.uncurry.map (PBordFrBdryGamma.inclusion m d)) V fun p => h p

/-- It is a monomorphism. -/
instance mono_inclTo (V : Sub (bdryDiagram m d)) (h : ContainsFramed V) : Mono (inclTo V h) := by
  have : ∀ U, Mono ((inclTo V h).app U) := fun U => by
    have : ∀ L, Mono (((inclTo V h).app U).app L) := fun L =>
      (mono_iff_injective _).2 fun p p' e => by
        have e'' : ((p.1.1, fun β => GraphInf.shift 1 '' p.1.2 β) :
            (∀ i : Fin d, IntSimplex (U.2.unop i).len L.unop.len) × _) =
              (p'.1.1, fun β => GraphInf.shift 1 '' p'.1.2 β) :=
          congrArg Subtype.val (congrArg Subtype.val (congrArg Subtype.val e))
        refine Subtype.ext (Prod.ext (congrArg Prod.fst e'' :) (funext fun β => ?_))
        exact Set.image_injective.2 (GraphInf.shift_injective 1)
          (congrFun (congrArg Prod.snd e'' :) β)
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The square commutes. -/
theorem inclTo_wallMap (V : Sub (bdryDiagram m d)) (h : ContainsFramed V) :
    toEmptyTuples m d ≫ (emptyTuples m d).ι = inclTo V h ≫ V.ι ≫ wallMap m d := by
  rw [toEmptyTuples_ι, inclTo, ← Category.assoc (Sub.lift _ _ _), Sub.lift_ι]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}

/-- Every target sees the empty bordisms as the point, so collapsing them changes nothing. -/
theorem isEquivFor_inl_collapse_emptyTuples (hC : IsTarget C) :
    IsEquivFor C (pushout.inl (emptyTuples m d).ι (toPoint (emptyTuples m d).toDiagram)) :=
  (isCocartesianFor_of_isPushout hC
      (IsPushout.of_hasPushout (emptyTuples m d).ι (toPoint _)).flip).flip.isEquivFor_right
    (.of_isLocal (isLocal_toPoint_emptyTuples m d) hC)

/-- Collapsing the framed bordisms, as maps to the collapsed empty ones. -/
abbrev wallCollapse (V : Sub (bdryDiagram m d)) (h : ContainsFramed V) :
    collapse (inclTo V h) ⟶ collapse (emptyTuples m d).ι :=
  collapseMap (toEmptyTuples m d) (V.ι ≫ wallMap m d) (inclTo_wallMap V h).symm

/-- The square is cocartesian exactly when collapsing compares the bordisms with free boundary
with the framed bordisms of one dimension less. -/
theorem isCocartesianFor_wallMap_iff (hC : IsTarget C) (V : Sub (bdryDiagram m d))
    (h : ContainsFramed V) :
    IsCocartesianFor C (toEmptyTuples m d) (inclTo V h) (emptyTuples m d).ι
        (V.ι ≫ wallMap m d) ↔ IsEquivFor C (wallCollapse V h) := by
  have hid (X : Diagram d) : IsEquivFor C (𝟙 X) := .of_isLocal (isLocal_of_isIso _) hC
  refine (isCocartesianFor_iff_of_isEquivFor (α := 𝟙 _) (β := toPoint _) (ν := 𝟙 _)
    (δ := pushout.inl (emptyTuples m d).ι (toPoint _)) (t' := toPoint _) (l' := inclTo V h)
    (r' := pushout.inr (emptyTuples m d).ι (toPoint _))
    (b' := (V.ι ≫ wallMap m d) ≫ pushout.inl (emptyTuples m d).ι (toPoint _))
    (hid _) (.of_isLocal (isLocal_toPoint_emptyTuples m d) hC) (hid _)
    (isEquivFor_inl_collapse_emptyTuples hC) (point_hom_ext _ _) (by simp) pushout.condition
    (by simp) (inclTo_wallMap V h) ?_).trans ?_
  · rw [← Category.assoc, ← inclTo_wallMap V h, Category.assoc, pushout.condition,
      ← Category.assoc]
    exact congrArg (· ≫ pushout.inr (emptyTuples m d).ι (toPoint _)) (point_hom_ext _ _)
  · exact isCocartesianFor_iff_isEquivFor_gap hC
      (IsPushout.of_hasPushout (inclTo V h) (toPoint _)).flip (wallCollapse V h)
      (inr_collapseMap _) (inl_collapseMap _)

/-! ### The cells -/

/-- What comes from a part of a diagram lies in it. -/
theorem mem_of_comp_eq {F X Y : Diagram d} {S : Sub F} {f : X ⟶ Y} {τ : Y ⟶ F}
    {ρ : X ⟶ S.toDiagram} (e : f ≫ τ = ρ ≫ S.ι) (U : Index d) (L : SimplexCategoryᵒᵖ)
    (u : (X.obj U).obj L) : S.Mem ((τ.app U).app L ((f.app U).app L u)) := by
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e U) L) u
  simp only [NatTrans.comp_app, types_comp_apply] at e'
  exact (congrArg S.Mem e').mpr ((ρ.app U).app L u).2

/-- Forgetting all members of a tuple empties it. -/
theorem mem_emptyTuples_forgetArrow {c l : Fin d → SimplexCategory} (φ : l ⟶ c)
    {L : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj (PBordFrGamma m d)).obj (topIndex c)).obj L) :
    (emptyTuples m d).Mem
      (((Functor.uncurry.obj (PBordFrGamma m d)).map (forgetArrow φ)).app L p) := by
  intro β
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz.1
  exact Fin.succ_ne_zero β (Set.mem_iUnion.1 hβ').1.symm

/-- A closed cell is trivial on a part where its members are empty. -/
theorem mem_trivialCells_of_emptyTuples {c : Fin d → SimplexCategory} {B : UnitPart c}
    {L : SimplexCategoryᵒᵖ}
    {p : ((Functor.uncurry.obj (PBordFrGamma m d)).obj (topIndex c)).obj L}
    (h : ∀ ⦃l : Fin d → SimplexCategory⦄ (φ : l ⟶ c), B.Mem φ → (emptyTuples m d).Mem
      (((Functor.uncurry.obj (PBordFrGamma m d)).map (partArrow φ)).app L p)) :
    p ∈ (B.trivialCells (Functor.uncurry.obj (PBordFrGamma m d))).obj L := fun _ φ hφ =>
  Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) (funext fun β =>
    (mem_emptyTuples_forgetArrow φ p β).trans (h φ hφ β).symm))

/-- A map out of the cell all of whose faces go to the unit lands in the empty bordisms. -/
theorem range_full_emptyTuples {c : Fin d → SimplexCategory}
    (σ : pointedCellDiagram.{0} (UnitPart.full c) ⟶ Functor.uncurry.obj (PBordFrGamma m d))
    ⦃U : Index d⦄ ⦃L : SimplexCategoryᵒᵖ⦄
    (z : ((pointedCellDiagram.{0} (UnitPart.full c)).obj U).obj L) :
    (emptyTuples m d).Mem ((σ.app U).app L z) := by
  classical
  let U₀ : Index d := Index.mk 0 U.2.unop
  let a : U₀ ⟶ U := (SegalGamma.unitHom U.1, 𝟙 _)
  have hz : ((pointedCellDiagram.{0} (UnitPart.full c)).map a).app L
      (ULift.up ⟨(z.down.1.1, 0), fun _ => rfl⟩) = z :=
    ULift.ext _ _ (Subtype.ext (Prod.ext (Category.id_comp _)
      ((if_pos trivial).trans (z.down.2 trivial).symm)))
  intro β
  have e := congrArg ((σ.app U).app L) hz
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app (σ.naturality a) L)
    (ULift.up ⟨(z.down.1.1, 0), fun _ => rfl⟩ :
      ((pointedCellDiagram.{0} (UnitPart.full c)).obj U₀).obj L)
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have hx' := (congrArg (fun v : ((Functor.uncurry.obj (PBordFrGamma m d)).obj U).obj L => v.1.2 β)
    (e.symm.trans e')).subset hx
  change x ∈ _ at hx'
  obtain ⟨β', -⟩ := Set.mem_iUnion.1 hx'.1
  exact β'.elim0

variable {V : Sub (bdryDiagram m d)} {h : ContainsFramed V} {i : Fin d}
  {p : pointedCellDiagram.{0} (UnitPart.looped i.val (morphismIndex d i.val)) ⟶
    Functor.uncurry.obj (PBordFrGamma (m + 1) d)}
  {q : pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex d (i.val + 1))) ⟶ V.toDiagram}

/-- The square of the wall, from cells that the target sees as the three diagrams. -/
theorem isCocartesianFor_wallMap (hC : IsTarget C) (w : targetCells i ≫ q = p ≫ inclTo V h)
    (hp : IsEquivFor C p) (hq : IsEquivFor C q)
    {σ : pointedCellDiagram.{0} (UnitPart.looped (i.val + 1) (morphismIndex d (i.val + 1))) ⟶
      Functor.uncurry.obj (PBordFrGamma m d)}
    (hσ : IsEquivFor C σ) (e : collapseArrow i ≫ σ = q ≫ V.ι ≫ wallMap m d) :
    IsCocartesianFor C (toEmptyTuples m d) (inclTo V h) (emptyTuples m d).ι
      (V.ι ≫ wallMap m d) := by
  refine (isCocartesianFor_wallMap_iff hC V h).2
    ((isEquivFor_comp_closedToCollapse_iff hC w hp hq _).1 ?_)
  have key : closedToCollapse i w ≫ wallCollapse V h =
      σ ≫ pushout.inl (emptyTuples m d).ι (toPoint _) := by
    refine (isPushout_collapseArrow i).hom_ext ?_ ?_
    · rw [reassoc_of% collapseTarget_closedToCollapse w, inr_collapseMap]
      let ψ : pointedCellDiagram.{0} (UnitPart.full (morphismIndex d i.val)) ⟶
          (emptyTuples m d).toDiagram :=
        Sub.lift (collapseTarget i ≫ σ) (emptyTuples m d) fun z =>
          range_full_emptyTuples (collapseTarget i ≫ σ) z
      have hψ : ψ ≫ (emptyTuples m d).ι = collapseTarget i ≫ σ := Sub.lift_ι _ _ _
      rw [← reassoc_of% hψ, pushout.condition, ← Category.assoc]
      exact congrArg (· ≫ pushout.inr (emptyTuples m d).ι (toPoint _)) (point_hom_ext _ _)
    · rw [reassoc_of% collapseArrow_closedToCollapse w, inl_collapseMap, reassoc_of% e]
      simp only [Category.assoc]
  rw [key]
  exact hσ.comp (isEquivFor_inl_collapse_emptyTuples hC)

/-- The top cell of the closed morphisms is not in their boundary. -/
theorem not_looped_morphismIndex_id (N j : ℕ) :
    ¬ (UnitPart.looped j (morphismIndex N j)).Mem (𝟙 _) := by
  rintro ⟨e, he, a, ha⟩
  have hlen : (morphismIndex N j e).len = 1 := by
    rw [morphismIndex_of_lt he, SimplexCategory.len_mk]
  exact absurd (congrArg Fin.val ((ha (Fin.last _)).trans (ha 0).symm)) (by
    show ¬ ((Fin.last _ : Fin ((morphismIndex N j e).len + 1)).val = 0)
    rw [Fin.val_last, hlen]
    exact one_ne_zero)

/-- The top element of an arrow out of the unit goes to that of the closed cell. -/
theorem collapseArrow_top (i : Fin d) :
    ((collapseArrow i).app (topIndex (morphismIndex d (i.val + 1)))).app (op ⦋0⦌)
        (UnitPart.top (UnitPart.outOfUnit i (morphismIndex d (i.val + 1)))) =
      UnitPart.top (UnitPart.looped (i.val + 1) (morphismIndex d (i.val + 1))) := by
  classical
  have hnot := not_looped_morphismIndex_id d (i.val + 1)
  have hnot' : ¬ (UnitPart.outOfUnit i (morphismIndex d (i.val + 1))).Mem (𝟙 _) := fun hh =>
    hnot (looped_succ_of_outOfUnit i _ hh)
  refine congrArg ULift.up (Subtype.ext (Prod.ext (Category.comp_id _) ?_))
  show (if _ then 0 else if (UnitPart.outOfUnit i _).Mem (𝟙 _) then (0 : Fin 2) else 1) =
    if (UnitPart.looped (i.val + 1) _).Mem (𝟙 _) then 0 else 1
  rw [if_neg hnot', if_neg hnot]
  exact if_neg (by rwa [Category.comp_id])

/-- The wall of an arrow out of the unit, as a cell. -/
def wallCell
    (q : pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex d (i.val + 1))) ⟶
      V.toDiagram) :
    ((Functor.uncurry.obj (PBordFrGamma m d)).obj (topIndex (morphismIndex d (i.val + 1)))) _⦋0⦌ :=
  ((wallMap m d).app _).app _ ((q.app _).app (op ⦋0⦌) (UnitPart.top _)).1

/-- The wall of an arrow out of the unit whose target is off the hyperplane is a closed cell. -/
theorem wallCell_mem (w : targetCells i ≫ q = p ≫ inclTo V h) :
    wallCell q ∈ ((UnitPart.looped (i.val + 1) (morphismIndex d (i.val + 1))).trivialCells
      (Functor.uncurry.obj (PBordFrGamma m d))).obj (op ⦋0⦌) := by
  classical
  refine mem_trivialCells_of_emptyTuples fun l φ hφ => ?_
  let τ := q ≫ V.ι ≫ wallMap m d
  by_cases hout : (UnitPart.outOfUnit i (morphismIndex d (i.val + 1))).Mem φ
  · have hm := UnitPart.app_top_mem τ φ hout
    intro β
    exact ((congrArg (fun u : ((Functor.uncurry.obj (PBordFrGamma m d)).obj (topIndex l)) _⦋0⦌ =>
      u.1.2 β) hm).symm).trans (mem_emptyTuples_forgetArrow φ _ β)
  · obtain ⟨e, he, b, hb⟩ := hφ
    have hei : e = i := by
      by_contra hne
      have hne' : e.val ≠ i.val := fun hh => hne (Fin.ext hh)
      exact hout (Or.inl ⟨e, by omega, b, hb⟩)
    subst hei
    have h1 : ∀ x, ((φ e).toOrderHom x).val = 1 := fun x => by
      have hl : (morphismIndex d (e.val + 1) e).len = 1 := by
        rw [morphismIndex_of_lt (Nat.lt_succ_self e.val)]
      rw [hb x]
      have h₁ := b.isLt
      have h₂ : b.val ≠ 0 := fun h0 => hout (Or.inr fun y => (hb y).trans (Fin.ext h0))
      omega
    obtain ⟨ψ, rfl⟩ := exists_comp_targetHom e φ h1
    let u : ((pointedCellDiagram.{0} (UnitPart.looped e.val (morphismIndex d e.val))).obj
        (topIndex l)) _⦋0⦌ :=
      ((pointedCellDiagram.{0} _).map (partArrow ψ)).app _ (UnitPart.top _)
    have hu : ((targetCells e).app (topIndex l)).app (op ⦋0⦌) u =
        ((pointedCellDiagram.{0} _).map (partArrow (ψ ≫ targetHom e))).app (op ⦋0⦌)
          (UnitPart.top _) := by
      refine congrArg ULift.up (Subtype.ext (Prod.ext ?_ ?_))
      · show (ψ ≫ 𝟙 _) ≫ targetHom e = (ψ ≫ targetHom e) ≫ 𝟙 _
        rw [Category.comp_id, Category.comp_id]
      · show (if (UnitPart.looped e.val (morphismIndex d e.val)).Mem (ψ ≫ 𝟙 _) then (0 : Fin 2)
            else if (UnitPart.looped e.val (morphismIndex d e.val)).Mem (𝟙 _) then 0 else 1) =
          if (UnitPart.outOfUnit e (morphismIndex d (e.val + 1))).Mem ((ψ ≫ targetHom e) ≫ 𝟙 _)
            then 0 else if (UnitPart.outOfUnit e (morphismIndex d (e.val + 1))).Mem (𝟙 _) then 0
              else 1
        have hB : ¬ (UnitPart.looped e.val (morphismIndex d e.val)).Mem ψ := fun hh =>
          hout ((outOfUnit_comp_targetHom e ψ).2 hh)
        have hB' : ¬ (UnitPart.looped e.val (morphismIndex d e.val)).Mem (𝟙 _) := fun hh =>
          hB (Category.comp_id ψ ▸ (UnitPart.looped e.val _).comp ψ hh)
        have hC' : ¬ (UnitPart.outOfUnit e (morphismIndex d (e.val + 1))).Mem (𝟙 _) := fun hh =>
          hout (Category.comp_id (ψ ≫ targetHom e) ▸
            (UnitPart.outOfUnit e (morphismIndex d (e.val + 1))).comp (ψ ≫ targetHom e) hh)
        rw [Category.comp_id, Category.comp_id, if_neg hB, if_neg hB', if_neg hout, if_neg hC']
    have hval : ((Functor.uncurry.obj (PBordFrGamma m d)).map (partArrow (ψ ≫ targetHom e))).app _
        (wallCell q) = (τ.app (topIndex l)).app (op ⦋0⦌)
          (((targetCells e).app (topIndex l)).app (op ⦋0⦌) u) := by
      rw [hu]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (τ.naturality _) _) _).symm
    rw [hval]
    have hw : targetCells e ≫ τ = (p ≫ toEmptyTuples m d) ≫ (emptyTuples m d).ι := by
      simp only [τ, reassoc_of% w, ← inclTo_wallMap V h, Category.assoc]
    exact mem_of_comp_eq hw _ _ u

/-- The wall of an arrow out of the unit, as a map out of the closed cell one level higher. -/
def wallCellHom (w : targetCells i ≫ q = p ≫ inclTo V h) :
    pointedCellDiagram.{0} (UnitPart.looped (i.val + 1) (morphismIndex d (i.val + 1))) ⟶
      Functor.uncurry.obj (PBordFrGamma m d) :=
  UnitPart.cellHom _ (wallCell q) (wallCell_mem w)

/-- On arrows out of the unit it is the wall. -/
theorem collapseArrow_wallCellHom (w : targetCells i ≫ q = p ≫ inclTo V h) :
    collapseArrow i ≫ wallCellHom w = q ≫ V.ι ≫ wallMap m d := by
  refine UnitPart.hom_ext ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply]
  rw [collapseArrow_top]
  refine (UnitPart.cellHom_app_top (wallCell q) (wallCell_mem w)).trans ?_
  simp only [wallCell, NatTrans.comp_app, types_comp_apply]
  rfl

/-- **The collar part of an empty link.**  Cells which a target sees as the framed bordisms of
dimension `m + 1` and as the bordisms with free boundary, the wall of the latter being seen as the
framed bordisms of dimension `m`, make the square of the wall cocartesian. -/
theorem isCocartesianFor_wallMap_of_cells (hC : IsTarget C)
    (w : targetCells i ≫ q = p ≫ inclTo V h) (hp : IsEquivFor C p) (hq : IsEquivFor C q)
    (hσ : IsEquivFor C (wallCellHom w)) :
    IsCocartesianFor C (toEmptyTuples m d) (inclTo V h) (emptyTuples m d).ι
      (V.ι ≫ wallMap m d) :=
  isCocartesianFor_wallMap hC w hp hq hσ (collapseArrow_wallCellHom w)

end CobordismSingularities.Collar
