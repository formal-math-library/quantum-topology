/-
Families of manifolds with structures from their values on members.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.Lemmas.Checks.CollarAlgebra.Elements
import Canon.Lemmas.Topology.Conical.FamilyThreads

/-!
# Families of manifolds with structures from their values on members

A map from the nerve of a category to the families of objects over singular manifolds, lying over
the families of a diagram of members, is the same as a map on the elements to the objects, lying
over the members.

## Main definitions and results

* `Checks.CollarAlgebra.MemberDiagram.IsMembers a x v`: the map `x` to families has the families of
  `a` and the value `v` on members.
* `Checks.CollarAlgebra.MemberDiagram.exists_members`,
  `Checks.CollarAlgebra.MemberDiagram.exists_isMembers`: each of the two determines the other.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
open InfinityCat (FinPtd)
open BManifold (alongMembers Members)
open Topology.SnglrFam (HomSimplex)

noncomputable section

namespace Checks.CollarAlgebra

variable {D D' : Type 1} [Category.{0} D] [Category.{0} D'] {I : D ⥤ FinPtd.{1}}

namespace MemberDiagram

variable (a : MemberDiagram I)

/-- The families of the members with a chosen member. -/
def toPt : Element I ⥤ SnglrFamPt where
  obj X := ⟨a.toFam.obj X.base, X.idx⟩
  map f := ⟨a.toFam.map f.1, f.2⟩
  map_id X := Subtype.ext (a.toFam.map_id X.base)
  map_comp f g := Subtype.ext (a.toFam.map_comp f.1 g.1)

/-- The chains of families of the members. -/
def base : nerve D ⟶ snglrTensorNerve :=
  nerveMap a.toFam ≫ CoherentNerve.ofNerve SnglrFam

/-- The chains of families with a chosen member. -/
def mark : nerve (Element I) ⟶ snglrMarkedNerve :=
  nerveMap a.toPt ≫ CoherentNerve.ofNerve SnglrFamPt

/-- The families under the chains with a chosen member. -/
theorem forget_mark :
    a.mark ≫ snglrMarkedNerve.forget = nerveMap (Element.forget I) ≫ a.base := by
  ext n c
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d σ
  rfl

/-- The chosen members of the chains of elements. -/
theorem member_mark :
    a.mark ≫ snglrMarkedNerve.member =
      nerveMap a.functor ≫ CoherentNerve.ofNerve SnglrInfty := by
  ext n c
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d σ
  rfl

end MemberDiagram

section Marks

variable {n : SimplexCategoryᵒᵖ}

/-- A simplex of families with a member at each vertex that its embeddings carry to one another is
a simplex of families with a chosen member. -/
def pointed (σ : snglrTensorNerve.obj n) (o : ∀ i, Fin (σ.obj ⟨i⟩).card)
    (ho : ∀ i j d (w : (CoherentNerve.Chains i j).obj d),
      HomSimplex.index ((σ.map ⟨i⟩ ⟨j⟩).app d w) (o i) = some (o j)) :
    snglrMarkedNerve.obj n where
  obj i := ⟨σ.obj i, o i.as⟩
  map i j :=
    { app := fun d => ↾fun w => ⟨(σ.map i j).app d w, ho i.as j.as d w⟩
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun w =>
        Subtype.ext (NatTrans.naturality_apply (σ.map i j) θ w) }
  map_id i := by
    ext d w
    refine Subtype.ext ?_
    exact ConcreteCategory.congr_hom (congr_app (σ.map_id i) d) w
  map_comp i j k := by
    ext d w
    refine Subtype.ext ?_
    exact ConcreteCategory.congr_hom (congr_app (σ.map_comp i j k) d) w

/-- Every simplex of families with a chosen member is of this form. -/
theorem exists_pointed_eq (σ : snglrTensorNerve.obj n) (m : snglrMarkedNerve.obj n)
    (h : snglrMarkedNerve.forget.app n m = σ) : ∃ o ho, pointed σ o ho = m := by
  subst h
  exact ⟨fun i => (m.obj ⟨i⟩).idx, fun i j d w => ((m.map ⟨i⟩ ⟨j⟩).app d w).2, rfl⟩

end Marks

namespace MemberDiagram

variable (a : MemberDiagram I)

/-- The simplices of marked families over the chains of families of the members are the chains of
elements. -/
theorem exists_mark_eq {n : SimplexCategoryᵒᵖ} (k : (nerve D).obj n)
    (m : snglrMarkedNerve.obj n) (h : snglrMarkedNerve.forget.app n m = a.base.app n k) :
    ∃ c, (nerveMap (Element.forget I)).app n c = k ∧ a.mark.app n c = m := by
  obtain ⟨o, ho, rfl⟩ := exists_pointed_eq _ m h
  let c : ComposableArrows (Element I) n.unop.len :=
    { obj := fun v => ⟨k.obj v, o ⟨v⟩⟩
      map := fun {v w} g => ⟨k.map g, ho ⟨v⟩ ⟨w⟩ (op ⦋0⦌)
        (CoherentNerve.Chains.edge (J := ULift.{0} (Fin (n.unop.len + 1))) ⟨v⟩ ⟨w⟩ (leOfHom g) _)⟩
      map_id := fun v => Subtype.ext (k.map_id v)
      map_comp := fun f g => Subtype.ext (k.map_comp f g) }
  refine ⟨c, rfl, ?_⟩
  rfl

/-- A chain of elements is determined by its objects and its families with a chosen member. -/
theorem eq_of_mark_eq {n : SimplexCategoryᵒᵖ} {c c' : (nerve (Element I)).obj n}
    (h : (nerveMap (Element.forget I)).app n c = (nerveMap (Element.forget I)).app n c')
    (h' : a.mark.app n c = a.mark.app n c') : c = c' := by
  have hobj : ∀ v, c.obj v = c'.obj v := fun v => by
    have key : ∀ X X' : Element I, X.base = X'.base → a.toPt.obj X = a.toPt.obj X' → X = X' := by
      rintro ⟨X, i⟩ ⟨X', i'⟩ e e'
      obtain rfl : X = X' := e
      obtain rfl : i = i' := eq_of_heq (Sigma.mk.inj e').2
      rfl
    exact key _ _ (Functor.congr_obj h v)
      (Functor.congr_obj (CoherentNerve.ofNerve_app_injective SnglrFamPt n h') v)
  refine CategoryTheory.Functor.ext hobj fun v w g => Subtype.ext ?_
  refine (Functor.congr_hom h g).trans ?_
  change _ = (Element.forget I).map (eqToHom _ ≫ c'.map g ≫ eqToHom _)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

variable {E : SSet.{1}} {f : E ⟶ snglrNerve}

/-- The map `x` to families of objects of `E` has the families of the members of the diagram, and
`v` is its value on members. -/
structure IsMembers (x : nerve D ⟶ alongMembers snglrMarkedNerve.forget
    snglrMarkedNerve.member f) (v : nerve (Element I) ⟶ E) : Prop where
  base : x ≫ alongMembers.toBase _ _ f = a.base
  lift : ∀ {n : SimplexCategoryᵒᵖ} (c : (nerve (Element I)).obj n)
    (h : snglrMarkedNerve.forget.app n (a.mark.app n c) = snglrTensorNerve.map (𝟙 n)
      (Members.base (x.app n ((nerveMap (Element.forget I)).app n c)))),
    Members.lift (x.app n ((nerveMap (Element.forget I)).app n c)) (𝟙 n) (a.mark.app n c) h =
      v.app n c

variable {a} {x x' : nerve D ⟶ alongMembers snglrMarkedNerve.forget
  snglrMarkedNerve.member f} {v : nerve (Element I) ⟶ E}

/-- The values restrict along functors. -/
theorem IsMembers.comp (h : a.IsMembers x v) (F : D' ⥤ D) :
    (a.comp F).IsMembers (nerveMap F ≫ x) (nerveMap (Element.map I F) ≫ v) where
  base := congrArg (fun t => nerveMap F ≫ t) h.base
  lift c hc := h.lift ((nerveMap (Element.map I F)).app _ c) hc

/-- The family under a value of a map to families. -/
theorem base_app (hx : x ≫ alongMembers.toBase _ _ f = a.base) {n : SimplexCategoryᵒᵖ}
    (w : (nerve D).obj n) : Members.base (x.app n w) = a.base.app n w :=
  (ConcreteCategory.congr_hom (congr_app hx n) w :)

/-- The chosen member of a chain of elements is one of its family. -/
theorem forget_mark_app (hx : x ≫ alongMembers.toBase _ _ f = a.base) {n : SimplexCategoryᵒᵖ}
    (c : (nerve (Element I)).obj n) :
    snglrMarkedNerve.forget.app n (a.mark.app n c) = snglrTensorNerve.map (𝟙 n)
      (Members.base (x.app n ((nerveMap (Element.forget I)).app n c))) :=
  (ConcreteCategory.congr_hom (congr_app a.forget_mark n) c).trans
    ((base_app hx _).symm.trans (Members.map_id_base _).symm)

/-- The value of a map to families at a face of a chain and a member of it. -/
theorem IsMembers.lift_eq (hx : a.IsMembers x v) {n l : SimplexCategoryᵒᵖ} (w : (nerve D).obj n)
    (θ : n ⟶ l) (m : snglrMarkedNerve.obj l)
    (e : snglrMarkedNerve.forget.app l m =
      snglrTensorNerve.map θ (Members.base (x.app n w)))
    (c : (nerve (Element I)).obj l)
    (hc : (nerveMap (Element.forget I)).app l c = (nerve D).map θ w) (hm : a.mark.app l c = m) :
    Members.lift (x.app n w) θ m e = v.app l c := by
  have key : ∀ (w' : (nerve D).obj l) (_ : w' = (nerve D).map θ w)
      (hy : snglrMarkedNerve.forget.app l m =
        snglrTensorNerve.map (𝟙 l) (Members.base (x.app l w'))),
      Members.lift (x.app n w) θ m e = Members.lift (x.app l w') (𝟙 l) m hy := by
    rintro _ rfl hy
    have key' : ∀ (y : Members snglrMarkedNerve.forget snglrMarkedNerve.member f l)
        (hy : snglrMarkedNerve.forget.app l m = snglrTensorNerve.map (𝟙 l) y.base),
        y = Members.restrict θ (x.app n w) →
          Members.lift (x.app n w) θ m e = y.lift (𝟙 l) m hy := by
      rintro _ hy rfl
      exact Members.lift_congr _ (Category.comp_id θ).symm _ _ _
    exact key' _ _ (NatTrans.naturality_apply x θ w)
  subst hm
  exact (key _ hc (forget_mark_app hx.base c)).trans (hx.lift c _)

/-- A map to families is determined by its value on members. -/
theorem IsMembers.unique (h : a.IsMembers x v) (h' : a.IsMembers x' v) : x = x' := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun w => ?_
  refine Members.ext' (ConcreteCategory.congr_hom (congr_app (h.base.trans h'.base.symm) n) w :)
    fun l θ m e e' => ?_
  obtain ⟨c, hc, hm⟩ := a.exists_mark_eq ((nerve D).map θ w) m (e.trans
    ((congrArg (snglrTensorNerve.map θ) (base_app h.base w)).trans
      (NatTrans.naturality_apply a.base θ w).symm))
  exact (h.lift_eq w θ m e c hc hm).trans (h'.lift_eq w θ m e' c hc hm).symm

/-- The value on members lies over the members. -/
theorem IsMembers.over (h : a.IsMembers x v) :
    v ≫ f = nerveMap a.functor ≫ CoherentNerve.ofNerve SnglrInfty := by
  rw [← member_mark]
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun c => ?_
  exact (congrArg (f.app n) (h.lift c (forget_mark_app h.base c))).symm.trans (Members.over _ _ _ _)

/-- A map over the families of the members of a diagram has a value on members. -/
theorem exists_members (hx : x ≫ alongMembers.toBase _ _ f = a.base) :
    ∃ v, a.IsMembers x v := by
  let v : nerve (Element I) ⟶ E :=
    { app := fun n => ↾fun c => Members.lift (x.app n ((nerveMap (Element.forget I)).app n c))
        (𝟙 n) (a.mark.app n c) (forget_mark_app hx c)
      naturality := fun n l θ => by
        refine ConcreteCategory.hom_ext _ _ fun c => ?_
        let w := (nerveMap (Element.forget I)).app n c
        have key : ∀ (y : Members snglrMarkedNerve.forget snglrMarkedNerve.member f l)
            (m : snglrMarkedNerve.obj l)
            (hy : snglrMarkedNerve.forget.app l m = snglrTensorNerve.map (𝟙 l) y.base),
            y = Members.restrict θ (x.app n w) → m = snglrMarkedNerve.map θ (a.mark.app n c) →
              y.lift (𝟙 l) m hy = E.map θ
                (Members.lift (x.app n w) (𝟙 n) (a.mark.app n c) (forget_mark_app hx c)) := by
          rintro _ _ hy rfl rfl
          rw [← Members.natural (x.app n w) (𝟙 n) θ (a.mark.app n c) _ (hy.trans (by
            rw [Category.id_comp]
            exact (Functor.map_id_apply _ _ _)))]
          exact Members.lift_congr _ ((Category.comp_id θ).trans (Category.id_comp θ).symm) _ _ _
        exact key _ _ _ (NatTrans.naturality_apply x θ w) (NatTrans.naturality_apply a.mark θ c) }
  exact ⟨v, hx, fun c h => rfl⟩

/-- Every map on the elements over the members of a diagram is the value on members of a map to
families. -/
theorem exists_isMembers (a : MemberDiagram I) (v : nerve (Element I) ⟶ E)
    (hv : v ≫ f = nerveMap a.functor ≫ CoherentNerve.ofNerve SnglrInfty) :
    ∃ x : nerve D ⟶ alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f,
      a.IsMembers x v := by
  have hc : ∀ {n l : SimplexCategoryᵒᵖ} (w : (nerve D).obj n) (θ : n ⟶ l)
      (m : snglrMarkedNerve.obj l) (_ : snglrMarkedNerve.forget.app l m =
        snglrTensorNerve.map θ (a.base.app n w)),
      ∃ c, (nerveMap (Element.forget I)).app l c = (nerve D).map θ w ∧ a.mark.app l c = m :=
    fun w θ m h => a.exists_mark_eq _ m (h.trans (NatTrans.naturality_apply a.base θ w).symm)
  choose c hc hm using @hc
  let x : nerve D ⟶ alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f :=
    { app := fun n => ↾fun w => ⟨a.base.app n w, fun l θ m h => v.app l (c w θ m h),
        fun k l θ η m h h' => by
          refine Eq.trans ?_ (NatTrans.naturality_apply v η _)
          refine congrArg (v.app l) (a.eq_of_mark_eq ?_ ?_)
          · refine (hc w (θ ≫ η) _ h').trans ?_
            refine Eq.trans ?_ (NatTrans.naturality_apply (nerveMap (Element.forget I)) η _).symm
            rw [hc w θ m h]
            exact Functor.map_comp_apply (nerve D) θ η w
          · refine (hm w (θ ≫ η) _ h').trans ?_
            exact ((NatTrans.naturality_apply a.mark η _).trans
              (congrArg (snglrMarkedNerve.map η) (hm w θ m h))).symm,
        fun l θ m h => by
          refine (ConcreteCategory.congr_hom (congr_app (hv.trans a.member_mark.symm) l) _).trans ?_
          exact congrArg (snglrMarkedNerve.member.app l) (hm w θ m h)⟩
      naturality := fun n l η => by
        refine ConcreteCategory.hom_ext _ _ fun w => Members.ext' ?_ fun k θ m e e' => ?_
        · exact NatTrans.naturality_apply a.base η w
        · refine congrArg (v.app k) (a.eq_of_mark_eq ?_ ?_)
          · refine (hc _ θ m e).trans (Eq.trans ?_ (hc w (η ≫ θ) m _).symm)
            exact (Functor.map_comp_apply (nerve D) η θ w).symm
          · exact (hm _ θ m e).trans (hm w (η ≫ θ) m _).symm }
  refine ⟨x, rfl, fun {n} b h => congrArg (v.app n) (a.eq_of_mark_eq ?_ ?_)⟩
  · exact (hc _ (𝟙 n) _ h).trans (Functor.map_id_apply _ _ _)
  · exact hm _ (𝟙 n) _ h

end MemberDiagram

end Checks.CollarAlgebra
