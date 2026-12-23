/-
The value at a small surface classifies the cocones at its one-member family.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FamilyColimit

/-!
# The one-member family of a small surface

For a small surface the category of a member, with its cocone at the one-member family, is
classified by cocontinuous linear functors: the cocones with legs linear in every member are
their composites with the cocone, and so are the maps of these cocones.

* `FamPseudo.exists_factor_member`: cocones.
* `FamPseudo.member_ext`, `FamPseudo.exists_member_map`: maps of cocones.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor OperadicNerve Surface

namespace DiskFunctor.PathCocone

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} {F : DiskFunctor hC P} {M : C} {A B : Type*} [Category A] [Category B]

/-- A transformation of functors out of the vertex gives a map of the composed cocones. -/
def postcompCoconeMap (G : F.SliceCocone M A) {Φ Ψ : A ⥤ B} (η : Φ ⟶ Ψ) :
    postcompCocone G Φ ⟶ postcompCocone G Ψ where
  app D f := Functor.whiskerLeft (G.leg D f) η
  comm {D D'} a f' f w := NatTrans.ext (funext fun x => by
    change η.app _ ≫ Ψ.map _ ≫ 𝟙 _ = (Φ.map _ ≫ 𝟙 _) ≫ η.app _
    exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (η.naturality _).symm).trans
      (congrArg (· ≫ _) (Category.comp_id _).symm))

/-- Isomorphic cocones with actions are isomorphic on strict factorisations. -/
def coconeIso {G G' : F.PathCocone M A} (e : G ≅ G') : G.cocone ≅ G'.cocone where
  hom := e.hom.hom
  inv := e.inv.hom
  hom_inv_id := congrArg Hom.hom e.hom_inv_id
  inv_hom_id := congrArg Hom.hom e.inv_hom_id

end DiskFunctor.PathCocone

namespace FamPseudo

open DiskFunctor.PathCocone

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} {U : Surface.{w + 1} false}
  (mU : V.Member U)

theorem inertHom_surfSingle : inertHom (surfSingle U) (0 : Fin 1) = 𝟙 (surfSingle U) := by
  have h₁ : Fam.Hom.index (inertHom (surfSingle U) (0 : Fin 1)) = some := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact index_inertHom_self _ _
  refine hom_ext_slots (h₁.trans (funext fun _ => rfl)) fun i j hF hG => ?_
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (slot_inertHom _ _ _).trans (slot_id _).symm

/-- The category of the member as the product over the one-member family. -/
abbrev diagValue : mU.value.carrier ⥤ (valueFam (X := surfSingle U) fun _ => mU).total :=
  Functor.pi' fun _ => 𝟭 _

/-- The only coordinate. -/
abbrev evalValue : (valueFam (X := surfSingle U) fun _ => mU).total ⥤ mU.value.carrier :=
  Pi.eval (fun i => (valueFam (X := surfSingle U) fun _ => mU).cat i) (0 : Fin 1)

/-- The cocone of the one-member family, in its only coordinate, is that of the member. -/
def familyCoconeSingleIso :
    (familyCocone (X := surfSingle U) fun _ => mU).postcomp (evalValue mU) ≅ mU.lift :=
  piEval (fun _ : Fin 1 => mU.lift.precomp (inertHom (surfSingle U) _)) 0 ≪≫
    eqToIso (congrArg mU.lift.precomp inertHom_surfSingle) ≪≫ precompId mU.lift

variable [Small.{w} U] (hV : V.HasProjections) {E : Pr.{w, w, w + 1} k}

include hV in
/-- Cocones with legs linear in every member factor through the member. -/
theorem exists_factor_member (S : V.diskFunctor.SliceCocone (surfSingle U) E.carrier)
    (hS : ∀ (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle U),
      IsMultiOn (fun i => Fam.Hom.index f i = some (0 : Fin 1)) (S.leg D f)) :
    ∃ G : mU.value.carrier ⥤ E.carrier, Canon.IsCocontinuousLinear k G ∧
      Nonempty (postcompCocone mU.lift.cocone G ≅ S) := by
  have : ∀ l, Small.{w} ((surfSingle U).2 l) := fun _ => inferInstanceAs (Small.{w} U)
  obtain ⟨G, hG, ⟨i⟩⟩ := exists_factor_cocone hV (X := surfSingle U) (fun _ => mU)
    (((famReps (surfSingle U)).restriction V.diskFunctor E.carrier).obj S) fun j =>
      (hS ((famReps (surfSingle U)).obj j) ((famReps (surfSingle U)).incl j)).isCocontinuousMultilinear
        fun i => (congrFun (index_memberwise
          fun l => (discReps ((surfSingle U).2 l)).incl (j l)) i).trans
            (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  obtain ⟨x⟩ : Nonempty (valueFam (X := surfSingle U) fun _ => mU).total :=
    ⟨fun _ => (nonempty_carrier mU.value).some⟩
  have hd : diagValue mU = single x (0 : Fin 1) := Functor.pi_ext _ _ fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (single_comp_eval_self x _).symm
  obtain ⟨h₁, h₂, h₃⟩ := hG (0 : Fin 1) x
  refine ⟨diagValue mU ⋙ G, hd ▸ ⟨h₁, h₂, h₃⟩, ⟨?_ ≪≫
    ((famReps (surfSingle U)).restriction V.diskFunctor E.carrier).preimageIso
      (X := ((familyCocone (X := surfSingle U) fun _ => mU).postcomp G).cocone) i⟩⟩
  let θ : evalValue mU ⋙ diagValue mU ≅ 𝟭 _ := eqToIso (Functor.pi_ext _ _ fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl)
  exact coconeIso (postcompMapIso (familyCoconeSingleIso mU).symm (diagValue mU ⋙ G) ≪≫
    postcompComp _ _ _ ≪≫ whiskerIso _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight θ G ≪≫ Functor.leftUnitor G))

variable {G G' : mU.value.carrier ⥤ E.carrier} (hG : Canon.IsCocontinuousLinear k G)
  (hG' : Canon.IsCocontinuousLinear k G')

omit [Small.{w} U] in
include hG in
theorem isMultilinear_evalValue_comp : IsCocontinuousMultilinear k (evalValue mU ⋙ G) :=
  PrOp.Fam.isCocontinuousMultilinear_eval_comp G ⟨hG.additive, hG.linear, hG.preservesColimits⟩

include hV hG hG' in
/-- Transformations that agree at the objects of the legs are equal. -/
theorem member_ext {η η' : G ⟶ G'}
    (h : ∀ D f x, η.app ((mU.lift.cocone.leg D f).obj x) =
      η'.app ((mU.lift.cocone.leg D f).obj x)) : η = η' := by
  have : ∀ l, Small.{w} ((surfSingle U).2 l) := fun _ => inferInstanceAs (Small.{w} U)
  have key : Functor.whiskerLeft (evalValue mU) η = Functor.whiskerLeft (evalValue mU) η' :=
    (bijective_interpret hV (X := surfSingle U) (fun _ => mU) (isMultilinear_evalValue_comp mU hG) (isMultilinear_evalValue_comp mU hG')).1
      (NatTrans.ext (funext fun φ => h _ _ _))
  exact NatTrans.ext (funext fun y => NatTrans.congr_app key ((diagValue mU).obj y))

include hV hG hG' in
/-- Maps of the composed cocones come from transformations. -/
theorem exists_member_map
    (m : postcompCocone mU.lift.cocone G ⟶ postcompCocone mU.lift.cocone G') :
    ∃ η : G ⟶ G', postcompCoconeMap mU.lift.cocone η = m := by
  have : ∀ l, Small.{w} ((surfSingle U).2 l) := fun _ => inferInstanceAs (Small.{w} U)
  let m₁ := familyCocone (X := surfSingle U) fun _ => mU
  let R := (famReps (surfSingle U)).restriction V.diskFunctor E.carrier
  let ι := inertHom (surfSingle U) (0 : Fin 1)
  let m' : postcompCocone m₁.cocone (evalValue mU ⋙ G) ⟶
      postcompCocone m₁.cocone (evalValue mU ⋙ G') :=
    { app := fun D f => { app := fun x => (m.app D (f ≫ ι)).app x
                          naturality := fun _ _ u => (m.app D (f ≫ ι)).naturality u }
      comm := fun {D D'} a f' f w => NatTrans.ext (funext fun x =>
        NatTrans.congr_app (m.comm a (f' ≫ ι) (f ≫ ι) (by rw [← w, Category.assoc])) x) }
  obtain ⟨t, ht⟩ := (bijective_interpret hV (X := surfSingle U) (fun _ => mU) (isMultilinear_evalValue_comp mU hG)
    (isMultilinear_evalValue_comp mU hG')).2 ((interpretPostcomp hV (famCocone (X := surfSingle U) fun _ => mU) (evalValue mU ⋙ G)).inv ≫
      interpretMap hV (R.map m') ≫
        (interpretPostcomp hV (famCocone (X := surfSingle U) fun _ => mU) (evalValue mU ⋙ G')).hom)
  let η : G ⟶ G' := Functor.whiskerLeft (diagValue mU) t
  have hη : ∀ z, t.app z = η.app ((evalValue mU).obj z) := fun z => by
    let u : (diagValue mU).obj ((evalValue mU).obj z) ⟶ z := fun i =>
      eqToHom (by obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl)
    have hn := t.naturality u
    change G.map (u 0) ≫ t.app z = η.app _ ≫ G'.map (u 0) at hn
    exact id_paste (G := G) (G' := G') (a := (evalValue mU).obj z) (u := u (0 : Fin 1)) rfl hn
  refine ⟨η, R.map_injective (DiskFunctor.Representatives.Cocone.hom_ext fun j =>
    NatTrans.ext (funext fun x => ?_))⟩
  have h := (hη _).symm.trans
    ((NatTrans.congr_app ht (tuple j x)).trans ((Category.id_comp _).trans (Category.comp_id _)))
  exact at_eq (f' := (famReps (surfSingle U)).incl j ≫ ι)
    ((congrArg (_ ≫ ·) inertHom_surfSingle).trans (Category.comp_id _)) h
where
  id_paste {G G' : mU.value.carrier ⥤ E.carrier} {a : mU.value.carrier} {u : a ⟶ a}
      {p q : G.obj a ⟶ G'.obj a} (hu : u = 𝟙 a) (h : G.map u ≫ p = q ≫ G'.map u) : p = q := by
    subst hu
    simpa using h
  at_eq {G G' : mU.value.carrier ⥤ E.carrier}
      {m : postcompCocone mU.lift.cocone G ⟶ postcompCocone mU.lift.cocone G'} {η : G ⟶ G'}
      {D : DiskFam.{w}} {f f' : D.1 ⟶ surfSingle U} (e : f' = f) {x : (V.obj D).total}
      (h : η.app ((mU.lift.cocone.leg D f').obj x) = (m.app D f').app x) :
      η.app ((mU.lift.cocone.leg D f).obj x) = (m.app D f).app x := by
    subst e
    exact h

end FamPseudo

end FactorizationHomology.Bridge

end
