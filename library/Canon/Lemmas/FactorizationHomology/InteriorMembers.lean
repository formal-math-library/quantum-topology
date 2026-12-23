/-
The members without boundary of families of marked surfaces.
-/
import Canon.FactorizationHomology.MarkedPointSurface
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveMapCells
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant
import Canon.Lemmas.FactorizationHomology.OrthantBoundary

/-!
# The members without boundary

Keeping of a family of marked surfaces the members without boundary gives a second map to pointed
finite sets, equal to the first one on discs.

* `InfinityCat.PropFam.falseMembers`: the members with false value;
* `FactorizationHomology.Mkd2Op.interiorMembers`: the map.
* `FactorizationHomology.Mkd2Op.ι_comp_interiorMembers`: on discs it is the structure map.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace InfinityCat.PropFam

open Classical in
/-- The false members of a family. -/
def falseSet (X : PropFam.{u}) : Finset (Fin X.card) :=
  Finset.univ.filter fun a => ¬ X.mem a

open Classical in
theorem mem_falseSet {X : PropFam.{u}} {a : Fin X.card} : a ∈ falseSet X ↔ ¬ X.mem a := by
  simp [falseSet]

/-- The numbering of the false members in their order. -/
def falseIso (X : PropFam.{u}) : Fin (falseSet X).card ≃o (falseSet X : Finset (Fin X.card)) :=
  (falseSet X).orderIsoOfFin rfl

open Classical in
/-- The number of a false member, and no number for a true one. -/
def falsePos (X : PropFam.{u}) (b : Fin X.card) : Option (Fin (falseSet X).card) :=
  if h : b ∈ falseSet X then some ((falseIso X).symm ⟨b, h⟩) else none

theorem falsePos_eq_some {X : PropFam.{u}} (a : Fin (falseSet X).card) :
    falsePos X (falseIso X a).1 = some a := by
  rw [falsePos, dif_pos (falseIso X a).2]
  exact congrArg some ((falseIso X).symm_apply_apply a)

/-- The false members, as a functor to pointed finite sets: a morphism is restricted to them. -/
def falseMembers : PropFam.{u} ⥤ FinPtd.{u} where
  obj X := FinPtd.of (falseSet X).card
  map {X Y} f := fun a => (f.1 (falseIso X a).1).bind (falsePos Y)
  map_id X := funext fun a => falsePos_eq_some a
  map_comp {X Y Z} f g := funext fun a => by
    change ((f.1 _).bind g.1).bind (falsePos Z) =
      ((f.1 _).bind (falsePos Y)).bind fun b => (g.1 (falseIso Y b).1).bind (falsePos Z)
    rcases hb : f.1 (falseIso X a).1 with _ | b
    · rfl
    · by_cases hY : b ∈ falseSet Y
      · simp [falsePos, hY]
      · rcases hc : g.1 b with _ | c
        · simp [falsePos, hY, hc]
        · have hc' : c ∉ falseSet Z := fun h =>
            mem_falseSet.1 h (g.2 b c hc (not_not.1 fun h' => hY (mem_falseSet.2 h')))
          simp [falsePos, hY, hc, hc']

/-- The members are those of the family when all are false. -/
theorem falseIso_val {X : PropFam.{u}} (h : ∀ a, ¬ X.mem a)
    (hc : (falseSet X).card = X.card) (a : Fin (falseSet X).card) :
    (falseIso X a).1 = Fin.cast hc a := by
  have key := Finset.orderEmbOfFin_unique (s := falseSet X) rfl (f := fun a => Fin.cast hc a)
    (fun a => mem_falseSet.2 (h _)) fun _ _ h' => h'
  exact ((congrFun key a).trans ((falseSet X).coe_orderIsoOfFin_apply rfl a).symm).symm

/-- A chain of families with false members only is sent to its index chain. -/
theorem comp_falseMembers {J : Type*} [Category J] (F : J ⥤ PropFam.{u})
    (h : ∀ j a, ¬ (F.obj j).mem a) : F ⋙ falseMembers = F ⋙ index := by
  have hc : ∀ j, (falseSet (F.obj j)).card = (F.obj j).card := fun j => by
    rw [Finset.eq_univ_iff_forall.2 fun a => mem_falseSet.2 (h j a), Finset.card_univ,
      Fintype.card_fin]
  have cast : ∀ {m n : ℕ} (e : m = n) (a : Fin m),
      eqToHom (congrArg FinPtd.of.{u} e) a = some (Fin.cast e a) := by
    rintro m n rfl a
    rfl
  refine CategoryTheory.Functor.ext (fun j => congrArg FinPtd.of.{u} (hc j)) fun i j f => ?_
  refine funext fun (a : Fin (falseSet (F.obj i)).card) => ?_
  change ((F.map f).1 (falseIso (F.obj i) a).1).bind (falsePos (F.obj j)) =
    (eqToHom (congrArg FinPtd.of.{u} (hc i)) a).bind fun b => ((F.map f).1 b).bind
      (eqToHom (congrArg FinPtd.of.{u} (hc j).symm))
  rw [cast (hc i) a, falseIso_val (h i) (hc i)]
  refine congrArg (Option.bind _) (funext fun b => ?_)
  rw [cast (hc j).symm b]
  refine Eq.trans ?_ (falsePos_eq_some (X := F.obj j) (Fin.cast (hc j).symm b))
  rw [falseIso_val (h j) (hc j)]
  rfl

end InfinityCat.PropFam

namespace FactorizationHomology.Mkd2Op

open MarkedPointSurface

/-- Having a boundary point is inherited along morphisms of marked surfaces. -/
theorem hasBoundary_of_hom ⦃X Y : MarkedPointSurface.{u}⦄ (f : X ⟶ Y)
    (h : ∃ x : X.surface, X.surface.corners.IsBoundaryPoint x) :
    ∃ y : Y.surface, Y.surface.corners.IsBoundaryPoint y :=
  Surface.exists_isBoundaryPoint_of_hom f.1 h

/-- The map to pointed finite sets that keeps the members without boundary. -/
def interiorMembers : (Mkd2Op.{u}).1 ⟶ NFin.{u + 1} :=
  coveringSubcomplex.ι ≫
    OperadicNerve.ofInvariant (fun X => ∃ x : X.surface, X.surface.corners.IsBoundaryPoint x)
      hasBoundary_of_hom ≫ CategoryTheory.nerveMap PropFam.falseMembers

/-- A disjoint union of discs has no boundary point. -/
theorem not_hasBoundary_of_isDiskUnion {S : MarkedPointSurface.{u}} (h : IsDiskUnion S)
    (x : S.surface) : ¬ S.surface.corners.IsBoundaryPoint x := by
  obtain ⟨k, P, φ, hP, -, hcover⟩ := h
  obtain ⟨a, y, rfl⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
  intro hy
  have hy' := (Surface.Hom.isBoundaryPoint_iff (φ a).1 y).1 hy
  revert y
  rcases hP a with e | e <;> revert e <;> generalize φ a = f <;> generalize P a = Q at * <;>
    rintro rfl y - hy' <;> exact ModelDisk.not_isBoundaryPoint_orthant_empty y hy'

/-- On a simplex of families without boundary the map is the structure map. -/
theorem interiorMembers_app_of_forall {m : ℕ} (x : (Mkd2Op.{u}).1 _⦋m⦌)
    (hx : ∀ (v : ⦋0⦌ ⟶ ⦋m⦌) (i : Fin (family ((OperadicNerve _ _).map v.op x.1)).1)
      (p : ((family ((OperadicNerve _ _).map v.op x.1)).2 i).surface),
        ¬ ((family ((OperadicNerve _ _).map v.op x.1)).2 i).surface.corners.IsBoundaryPoint p) :
    interiorMembers.app _ x = (Mkd2Op.{u}).2.app _ x := by
  refine PropFam.comp_falseMembers _ fun j a => ?_
  let v : ⦋0⦌ ⟶ ⦋m⦌ := SimplexCategory.const ⦋0⦌ ⦋m⦌ j
  let P : MarkedPointSurface.{u} → Prop :=
    fun X => ∃ x : X.surface, X.surface.corners.IsBoundaryPoint x
  let y := (OperadicNerve MarkedPointSurface.forget.{u}
    MarkedPointSurface.continuous_comp.{u}).map v.op x.1
  have hv : ((OperadicNerve.ofInvariant P hasBoundary_of_hom).app _ x.1).obj j =
      PropFam.of fun i => P ((family y).2 i) := by
    refine Eq.trans ?_ ((congrArg (fun G : ComposableArrows PropFam.{u + 1} 0 => G.obj 0)
      ((congrArg ((OperadicNerve.ofInvariant P hasBoundary_of_hom).app _)
        (OperadicNerve.vertex_family y).symm).trans (ofInvariant_app_vertex P _ (family y)))))
    exact congrArg (fun G : ComposableArrows PropFam.{u + 1} 0 => G.obj 0)
      (NatTrans.naturality_apply (OperadicNerve.ofInvariant P hasBoundary_of_hom) v.op x.1).symm
  have key : ∀ Z : PropFam.{u + 1}, (Z = PropFam.of fun i => P ((family y).2 i)) →
      ∀ a, ¬ Z.mem a := by
    rintro _ rfl a ⟨p, hp⟩
    exact hx v a p hp
  exact key _ hv a

/-- On discs the map is the structure map. -/
theorem ι_comp_interiorMembers :
    (Disk2MkdOp.{u}).ι ≫ interiorMembers = (Disk2MkdOp.{u}).ι ≫ (Mkd2Op.{u}).2 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact interiorMembers_app_of_forall (m := d.unop.len) x.1
    fun v i p => not_hasBoundary_of_isDiskUnion (x.2 v i) p

/-- A surface with a boundary point is sent to the empty pointed set. -/
theorem interiorMembers_app_vertex_of_hasBoundary (S : MarkedPointSurface.{u})
    (hS : ∃ x : S.surface, S.surface.corners.IsBoundaryPoint x) :
    interiorMembers.app _ (Mkd2Op.vertex S).1 = NFin.pt.{u + 1} 0 := by
  have h : (OperadicNerve.ofInvariant (fun X : MarkedPointSurface.{u} =>
      ∃ x : X.surface, X.surface.corners.IsBoundaryPoint x) hasBoundary_of_hom).app _
        (Mkd2Op.vertex S).1.1 = _ :=
    (congrArg _ (OperadicNerve.pt_eq_vertex S)).trans (ofInvariant_app_vertex _ _ _)
  refine (congrArg (fun G => G ⋙ PropFam.falseMembers) h).trans ?_
  refine ComposableArrows.ext₀ (congrArg FinPtd.of.{u + 1} (Finset.card_eq_zero.2
    (Finset.eq_empty_iff_forall_notMem.2 fun a ha => PropFam.mem_falseSet.1 ha hS)))

end FactorizationHomology.Mkd2Op

end
