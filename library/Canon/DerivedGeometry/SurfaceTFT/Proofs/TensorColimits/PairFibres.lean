import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SymmetricMonoidal
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.PairNerve
import Canon.Lemmas.InfinityCat.CoherentApexNerve

/-!
# The two fibres of the correspondence of pairs

Over the second vertex of the interval the correspondence of pairs with a fixed member is the
underlying quasicategory of the operad of presentable quasicategories.  Over the first it maps to
the fibre over two points, with second member constantly the fixed one, and taking the first
member is an isomorphism to the underlying quasicategory.

## Main results

* `FieldTheoryResults.SurfaceTFT.PairCategory.isIso_toSingle`
* `FieldTheoryResults.SurfaceTFT.PairCategory.isIso_toPair_comp_memberFunctor`
* `FieldTheoryResults.SurfaceTFT.PairCategory.toPair_comp_memberFunctor_one`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat InfinityCat.PresentableFamily

noncomputable section

namespace FieldTheoryResults.SurfaceTFT.PairCategory

variable (V : PresentableObj.{w, u})

/-- The vertex of a side. -/
abbrev sideVertex (s : Fin 2) : (nerve Side.{u}) _⦋0⦌ :=
  nerveEquiv.symm ⟨s⟩

/-- The objects of a simplex in the fibre over a side are on that side. -/
theorem sideOf_obj_of_mem_fibre {s : Fin 2} {d : SimplexCategoryᵒᵖ}
    (S : (fibre (toInterval V) (sideVertex s) : SSet.{u + 1}).obj d)
    (a : ULift.{u} (Fin (d.unop.len + 1))) : sideOf (S.1.obj ⟨a⟩) = ⟨s⟩ := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 S.2
  exact (congrArg (fun F : ComposableArrows Side.{u} d.unop.len => F.obj a.down) hf).symm

/-- The index maps between pairs are identities. -/
theorem index_eq_some_of_pair {A B : PresentableObj.{w, u}} {d : SimplexCategoryᵒᵖ}
    (v : ((subcategory V).hom (.inl A) (.inl B) : SSet.{u}).obj d) (i : Fin 2) :
    v.1.1.1 i = some i := by
  fin_cases i
  · exact v.2.1
  · exact (bind_keepIndex_eq_some_iff (v.1.1.1 (1 : Fin 2)) (1 : Fin 2) (0 : Fin 1)).1
      (congrFun (congrArg (fun t => t.1.1) v.2.2) (1 : Fin 2))

/-- An object on the first side is a pair. -/
theorem exists_eq_inl {x : (subcategory V).Obj} (h : sideOf x = ⟨0⟩) : ∃ A, x = Sum.inl A := by
  rcases x with A | A
  · exact ⟨A, rfl⟩
  · exact absurd (congrArg ULift.down h) (show (1 : Fin 2) ≠ 0 by decide)

/-- An object on the second side is a family with one member. -/
theorem exists_eq_inr {x : (subcategory V).Obj} (h : sideOf x = ⟨1⟩) : ∃ A, x = Sum.inr A := by
  rcases x with A | A
  · exact absurd (congrArg ULift.down h) (show (0 : Fin 2) ≠ 1 by decide)
  · exact ⟨A, rfl⟩

/-- The number of members on a side. -/
theorem card_familyOf {x : (subcategory V).Obj} :
    (sideOf x = ⟨0⟩ → (familyOf V x).1 = 2) ∧ (sideOf x = ⟨1⟩ → (familyOf V x).1 = 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨A, rfl⟩ := exists_eq_inl V h
    rfl
  · obtain ⟨A, rfl⟩ := exists_eq_inr V h
    rfl

/-- A simplex over the first vertex maps to a simplex over two points. -/
theorem isOver_two {d : SimplexCategoryᵒᵖ}
    (S : (fibre (toInterval V) (sideVertex 0) : SSet.{u + 1}).obj d) :
    IsOver 2 ((toOperad V).app d S.1) := by
  refine ⟨fun a => (card_familyOf V).1 (sideOf_obj_of_mem_fibre V S a), fun a b d' v i => ?_⟩
  have key : ∀ (x y : (subcategory V).Obj) (hx : sideOf x = ⟨0⟩) (hy : sideOf y = ⟨0⟩)
      (w : ((subcategory V).hom x y : SSet.{u}).obj d') (i : Fin (familyOf V x).1),
      w.1.1.1 i = some (Fin.cast (((card_familyOf V).1 hx).trans
        ((card_familyOf V).1 hy).symm) i) := by
    intro x y hx hy w i
    obtain ⟨A, rfl⟩ := exists_eq_inl V hx
    obtain ⟨B, rfl⟩ := exists_eq_inl V hy
    exact index_eq_some_of_pair V w i
  exact key _ _ (sideOf_obj_of_mem_fibre V S a) (sideOf_obj_of_mem_fibre V S b)
    ((S.1.map ⟨a⟩ ⟨b⟩).app d' v) i

/-- A simplex over the second vertex maps to a simplex over one point. -/
theorem isOver_one {d : SimplexCategoryᵒᵖ}
    (S : (fibre (toInterval V) (sideVertex 1) : SSet.{u + 1}).obj d) :
    IsOver 1 ((toOperad V).app d S.1) := by
  refine ⟨fun a => (card_familyOf V).2 (sideOf_obj_of_mem_fibre V S a), fun a b d' v i => ?_⟩
  have key : ∀ (x y : (subcategory V).Obj) (hx : sideOf x = ⟨1⟩) (hy : sideOf y = ⟨1⟩)
      (w : ((subcategory V).hom x y : SSet.{u}).obj d') (i : Fin (familyOf V x).1),
      w.1.1.1 i = some (Fin.cast (((card_familyOf V).2 hx).trans
        ((card_familyOf V).2 hy).symm) i) := by
    intro x y hx hy w i
    obtain ⟨A, rfl⟩ := exists_eq_inr V hx
    obtain ⟨B, rfl⟩ := exists_eq_inr V hy
    change w.1.1.1 (i : Fin 1) = some (i : Fin 1)
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact w.2
  exact key _ _ (sideOf_obj_of_mem_fibre V S a) (sideOf_obj_of_mem_fibre V S b)
    ((S.1.map ⟨a⟩ ⟨b⟩).app d' v) i

/-- The fibre over the first vertex in the fibre over two points. -/
def toPair : (fibre (toInterval V) (sideVertex 0) : SSet.{u + 1}) ⟶
    fibre PrLTensor.proj.{w, u} (NFin.pt.{u + 1} 2) :=
  Subcomplex.lift ((fibre (toInterval V) (sideVertex 0)).ι ≫ toOperad V) (by
    rintro d _ ⟨S, rfl⟩
    exact mem_ofSimplex_of_isOver (isOver_two V S))

/-- The fibre over the second vertex in the underlying quasicategory. -/
def toSingle : (fibre (toInterval V) (sideVertex 1) : SSet.{u + 1}) ⟶
    fibre PrLTensor.proj.{w, u} (NFin.pt.{u + 1} 1) :=
  Subcomplex.lift ((fibre (toInterval V) (sideVertex 1)).ι ≫ toOperad V) (by
    rintro d _ ⟨S, rfl⟩
    exact mem_ofSimplex_of_isOver (isOver_one V S))

/-- A simplex with objects on one side lies in the fibre over that side. -/
theorem mem_fibre_of_sideOf {s : Fin 2} {d : SimplexCategoryᵒᵖ} (S : (Correspondence V).obj d)
    (h : ∀ a, sideOf (S.obj ⟨a⟩) = ⟨s⟩) :
    S ∈ (fibre (toInterval V) (sideVertex s)).obj d := by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const d.unop ⦋0⦌ 0, ?_⟩
  exact CategoryTheory.Functor.ext (fun i => (h ⟨i⟩).symm) fun _ _ _ =>
      side_hom_subsingleton.elim _ _

/-- The fibre over the second vertex is the underlying quasicategory. -/
theorem isIso_toSingle : IsIso (toSingle V) := by
  have : ∀ d, IsIso ((toSingle V).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun S T h => Subtype.ext (toOperad_app_injective V d (congrArg Subtype.val h)),
      fun τ => ?_⟩
    have hτ := isOver_of_mem_ofSimplex τ.2
    have key : ∀ {d' : SimplexCategoryᵒᵖ} (X Y X' Y' : PresentableFamily.subcategory.{w, u}.Obj)
        (hX : X = X') (hY : Y = Y') (w : (sHom X Y).obj d'),
        (∀ i, ∃ j, w.1.1 i = some j) → ∀ i, ∃ j, (CoherentNerve.sCast hX hY w).1.1 i = some j := by
      rintro d' X Y _ _ rfl rfl w hw
      exact hw
    have hobj := fun a => eq_single_of_fst_eq_one _ (hτ.card a)
    have hval : ∀ a b d' s, IsMember V (.inr ((τ.1.obj ⟨a⟩).2 (Fin.cast (hτ.card a).symm 0)))
        (.inr ((τ.1.obj ⟨b⟩).2 (Fin.cast (hτ.card b).symm 0))) d'
        (CoherentNerve.sCast (hobj a) (hobj b) ((τ.1.map ⟨a⟩ ⟨b⟩).app d' s)) := fun a b d' s => by
      obtain ⟨j, hj⟩ := key _ _ _ _ (hobj a) (hobj b) ((τ.1.map ⟨a⟩ ⟨b⟩).app d' s)
        (fun i => ⟨_, hτ.index a b d' s i⟩) (0 : Fin 1)
      exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0))
    obtain ⟨T, hTobj, hT⟩ := CoherentNerve.exists_comp_eq_with_obj
      (G := (subcategory V).inclusion) (inclusion_map_injective V) τ.1
      (fun a => Sum.inr ((τ.1.obj ⟨a⟩).2 (Fin.cast (hτ.card a).symm 0))) hobj
      (fun a b d' s => ⟨⟨_, hval a b d' s⟩, rfl⟩)
    exact ⟨⟨T, mem_fibre_of_sideOf V T fun a => congrArg sideOf (hTobj a)⟩, Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

/-- The constant vertex of the fixed member, in the underlying quasicategory. -/
def fixedVertex : (fibre PrLTensor.proj.{w, u} (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨PrLTensor.object (fun _ : Fin 1 => V),
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩

/-- The values of the constant simplex at the vertex of the fixed member. -/
theorem object_map_app {d' : SimplexCategoryᵒᵖ}
    (w : (CoherentNerve.Chains (ULift.up.{u} (0 : Fin 1)) (ULift.up 0)).obj d') :
    ((PrLTensor.object.{w, u} fun _ : Fin 1 => V).map ⟨ULift.up.{u} (0 : Fin 1)⟩
        ⟨ULift.up (0 : Fin 1)⟩).app d' w = CoherentNerve.sId (single V) d' := by
  rw [show w = CoherentNerve.Chains.id (ULift.up.{u} (0 : Fin 1)) d' from
    CoherentNerve.Chains.ext fun i => Set.ext fun t => iff_of_true
      ((Subsingleton.elim (α := ULift.{u} (Fin 1)) t ⟨0⟩).symm ▸ (w.obj i).left)
      ((Subsingleton.elim (α := ULift.{u} (Fin 1)) t ⟨0⟩).symm ▸
        ((CoherentNerve.Chains.id (ULift.up.{u} (0 : Fin 1)) d').obj i).left)]
  exact CoherentNerve.map_app_id (PrLTensor.object.{w, u} fun _ : Fin 1 => V) ⟨0⟩ d'

/-- The member simplices of a pair with fixed second member, at that member, are constant. -/
theorem memberSimplex_one {d : SimplexCategoryᵒᵖ}
    (S : (fibre (toInterval V) (sideVertex 0) : SSet.{u + 1}).obj d) :
    memberSimplex (isOver_two V S) (1 : Fin 2) =
      PrLTensor.{w, u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (PrLTensor.object fun _ : Fin 1 => V) := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' v => ?_
  have key : ∀ (x y : (subcategory V).Obj) (hx : sideOf x = ⟨0⟩) (hy : sideOf y = ⟨0⟩)
      (w : ((subcategory V).hom x y : SSet.{u}).obj d'),
      (⟨single ((familyOf V x).2 (Fin.cast ((card_familyOf V).1 hx).symm 1)),
        single ((familyOf V y).2 (Fin.cast ((card_familyOf V).1 hy).symm 1)),
        CoherentNerve.sComp (CoherentNerve.constSimplex
          (memberIncl (familyOf V x) (Fin.cast ((card_familyOf V).1 hx).symm 1)) d')
          (CoherentNerve.sComp w.1 (CoherentNerve.constSimplex
            (memberHom (familyOf V y) (Fin.cast ((card_familyOf V).1 hy).symm 1)) d'))⟩ :
          Σ X Y : PresentableFamily.subcategory.{w, u}.Obj, (sHom X Y).obj d') =
        ⟨single V, single V, CoherentNerve.sId (single V) d'⟩ := by
    intro x y hx hy w
    obtain ⟨A, rfl⟩ := exists_eq_inl V hx
    obtain ⟨B, rfl⟩ := exists_eq_inl V hy
    change (⟨single V, single V, CoherentNerve.sComp
      (CoherentNerve.constSimplex (memberIncl (pair V A) (1 : Fin 2)) d')
      (CoherentNerve.sComp w.1 (CoherentNerve.constSimplex (tail V B) d'))⟩ :
        Σ X Y : PresentableFamily.subcategory.{w, u}.Obj, (sHom X Y).obj d') = _
    exact congrArg (fun t => (⟨single V, single V, t⟩ :
        Σ X Y : PresentableFamily.subcategory.{w, u}.Obj, (sHom X Y).obj d'))
      ((congrArg (CoherentNerve.sComp _) w.2.2).trans
        ((CoherentNerve.sComp_constSimplex _ _ _).trans
          ((congrArg (CoherentNerve.constSimplex · d')
            (memberIncl_comp_memberHom (pair V A) (1 : Fin 2))).trans
              (CoherentNerve.constSimplex_id _ _))))
  refine (key _ _ (sideOf_obj_of_mem_fibre V S a) (sideOf_obj_of_mem_fibre V S b)
    ((S.1.map ⟨a⟩ ⟨b⟩).app d' v)).trans ?_
  exact (congrArg (fun t => (⟨single V, single V, t⟩ :
    Σ X Y : PresentableFamily.subcategory.{w, u}.Obj, (sHom X Y).obj d'))
      (object_map_app V (CoherentNerve.Chains.push
        (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap v))).symm

/-- The second member of the fibre over the first vertex is the fixed one. -/
theorem toPair_comp_memberFunctor_one :
    toPair V ≫ PrLTensor.memberFunctor 2 (1 : Fin 2) = SSet.const (fixedVertex V) := by
  ext d S
  exact Subtype.ext (memberSimplex_one V S)

/-- The fibre over the first vertex is the underlying quasicategory, by the first member. -/
theorem isIso_toPair_comp_memberFunctor :
    IsIso (toPair V ≫ PrLTensor.memberFunctor 2 (0 : Fin 2)) := by
  have : ∀ d, IsIso ((toPair V ≫ PrLTensor.memberFunctor 2 (0 : Fin 2)).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun S T h => Subtype.ext (toOperad_app_injective V d
      (eq_of_memberSimplex_eq (isOver_two V S) (isOver_two V T) fun i => ?_)), fun τ => ?_⟩
    · fin_cases i
      · exact congrArg Subtype.val h
      · exact (memberSimplex_one V S).trans (memberSimplex_one V T).symm
    let c : PrLTensor.{w, u}.obj d := PrLTensor.{w, u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (PrLTensor.object fun _ : Fin 1 => V)
    have hc : IsOver 1 c := isOver_comap (isOver_of_mem_ofSimplex (fixedVertex V).2)
      (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap
    obtain ⟨σ, hσ, hσm⟩ := exists_memberSimplex_eq ![τ.1, c] (fun i => by
      fin_cases i
      · exact isOver_of_mem_ofSimplex τ.2
      · exact hc)
    have hobj : ∀ a, σ.obj ⟨a⟩ =
        pair V ((σ.obj ⟨a⟩).2 (Fin.cast (hσ.card a).symm 0)) := fun a => by
      have e := congrArg (fun F : PrLTensor.{w, u}.obj d => F.obj ⟨a⟩) (hσm 1)
      have hV : (σ.obj ⟨a⟩).2 (Fin.cast (hσ.card a).symm 1) = V :=
        congrFun (eq_of_heq (Sigma.mk.inj e).2) (0 : Fin 1)
      revert hV
      generalize σ.obj ⟨a⟩ = x, hσ.card a = hx
      obtain ⟨k, M⟩ := x
      change k = 2 at hx
      subst hx
      intro hV
      refine congrArg (Sigma.mk 2) (funext fun i => ?_)
      fin_cases i
      · rfl
      · exact hV
    have hval : ∀ a b d' s, IsMember V (.inl ((σ.obj ⟨a⟩).2 (Fin.cast (hσ.card a).symm 0)))
        (.inl ((σ.obj ⟨b⟩).2 (Fin.cast (hσ.card b).symm 0))) d'
        (CoherentNerve.sCast (hobj a) (hobj b) ((σ.map ⟨a⟩ ⟨b⟩).app d' s)) := by
      intro a b d' s
      have e := congrArg (fun F : PrLTensor.{w, u}.obj d =>
        (⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d' s⟩ :
          Σ X Y : PresentableFamily.subcategory.{w, u}.Obj, (sHom X Y).obj d')) (hσm 1)
      have e' : _ = (⟨single V, single V, CoherentNerve.sId (single V) d'⟩ :
          Σ X Y : PresentableFamily.subcategory.{w, u}.Obj, (sHom X Y).obj d') :=
        e.trans (congrArg (fun t => (⟨single V, single V, t⟩ :
          Σ X Y : PresentableFamily.subcategory.{w, u}.Obj, (sHom X Y).obj d'))
              (object_map_app V (CoherentNerve.Chains.push
            (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap s)))
      have gen : ∀ (x y : PresentableFamily.subcategory.{w, u}.Obj) (w : (sHom x y).obj d')
          (hx : x.1 = 2) (hy : y.1 = 2) (A B : PresentableObj.{w, u})
          (hX : x = pair V A) (hY : y = pair V B),
          (∀ i, w.1.1 i = some (Fin.cast (hx.trans hy.symm) i)) →
          (⟨single (x.2 (Fin.cast hx.symm 1)), single (y.2 (Fin.cast hy.symm 1)),
            CoherentNerve.sComp (CoherentNerve.constSimplex
              (memberIncl x (Fin.cast hx.symm 1)) d') (CoherentNerve.sComp w
              (CoherentNerve.constSimplex (memberHom y (Fin.cast hy.symm 1)) d'))⟩ :
              Σ X Y : PresentableFamily.subcategory.{w, u}.Obj, (sHom X Y).obj d') =
            ⟨single V, single V, CoherentNerve.sId (single V) d'⟩ →
          IsMember V (.inl A) (.inl B) d' (CoherentNerve.sCast hX hY w) := by
        rintro x y w hx hy A B rfl rfl hw he
        refine ⟨hw (0 : Fin 2), ?_⟩
        have he' : CoherentNerve.sComp
            (CoherentNerve.constSimplex (memberIncl (pair V A) (1 : Fin 2)) d')
            (CoherentNerve.sComp w (CoherentNerve.constSimplex (tail V B) d')) =
              CoherentNerve.sId (single V) d' :=
          eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj he).2)).2
        have hw1 : ∀ k : Fin 2, w.1.1 k = some (1 : Fin 2) ↔ k = 1 := fun k =>
          (Iff.of_eq (congrArg (· = some (1 : Fin 2)) (hw k))).trans Option.some_inj
        refine Eq.trans (sComp_memberHom_absorb w (1 : Fin 2) (1 : Fin 2) hw1).symm ?_
        rw [← CoherentNerve.sComp_constSimplex, CoherentNerve.sComp_assoc]
        exact (congrArg (CoherentNerve.sComp _) he').trans (CoherentNerve.sComp_id _)
      exact gen _ _ _ (hσ.card a) (hσ.card b) _ _ (hobj a) (hobj b) (hσ.index a b d' s) e'
    obtain ⟨T, hTobj, hT⟩ := CoherentNerve.exists_comp_eq_with_obj
      (G := (subcategory V).inclusion) (inclusion_map_injective V) σ
      (fun a => Sum.inl ((σ.obj ⟨a⟩).2 (Fin.cast (hσ.card a).symm 0))) hobj
      (fun a b d' s => ⟨⟨_, hval a b d' s⟩, rfl⟩)
    refine ⟨⟨T, mem_fibre_of_sideOf V T fun a => congrArg sideOf (hTobj a)⟩, Subtype.ext ?_⟩
    subst hT
    exact hσm 0
  exact NatIso.isIso_of_isIso_app _

end FieldTheoryResults.SurfaceTFT.PairCategory
