import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.ComponentCategory
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.TensorFunctor
import Canon.Lemmas.PrOperad.CellMap.Order
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepPresentable
import Canon.Lemmas.PrOperad.Multilinear

/-!
# Representations of powers as a pseudofunctor on families of sets of components

A family of finite sets goes to the family of the categories of representations of the powers of
`G = Spec H`, a morphism to restriction along the maps of components followed by the tensor
product over each fibre, and a composite to the isomorphism that fixes pure tensors.

* `FactorizationHomology.Bridge.repFam`, `repHom`, `repCell`: the three pieces;
* `repCell_app_pureTensor`: the value of the isomorphism on pure tensors.
-/

universe w

open CategoryTheory Limits TensorProduct PrTensor PrTensor.PrOp.Fam
open Canon (AlgebraicRep groupFunctorPi groupFunctorPiMap affineGroupPoints)
open Canon.AlgebraicRep (restrict listTensor listTensorMap listTensorFunctor pureTensor)

noncomputable section

namespace FactorizationHomology.Bridge

/-- The tensor product over a list of isomorphisms. -/
def listTensorIso {k : Type w} [CommRing k] {G : CommAlgCat.{w} k ⥤ GrpCat.{w}} {ι : Type*}
    {X Y : ι → AlgebraicRep G} (e : ∀ i, X i ≅ Y i) (l : List ι) :
    listTensor X l ≅ listTensor Y l :=
  (listTensorFunctor G l).mapIso (Pi.isoMk e)

/-- Restricting twice is restricting along the composite, with the same vectors. -/
def restrictCompIso {k : Type w} [CommRing k] {G₁ G₂ G₃ : CommAlgCat.{w} k ⥤ GrpCat.{w}}
    (β : G₃ ⟶ G₂) (α : G₂ ⟶ G₁) {γ : G₃ ⟶ G₁} (h : γ = β ≫ α) (V : AlgebraicRep G₁) :
    (restrict β).obj ((restrict α).obj V) ≅ (restrict γ).obj V :=
  Canon.AlgebraicRep.isoMk (LinearEquiv.refl k V.module) fun R g z => by
    subst h
    have e : LinearMap.lTensor (↑R) (LinearEquiv.refl k V.module).toLinearMap = LinearMap.id :=
      LinearMap.lTensor_id _ _
    exact (LinearMap.congr_fun e _).trans (congrArg (((restrict (β ≫ α)).obj V).action R g)
      (LinearMap.congr_fun e z).symm)

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- The power of the group of points indexed by the components of a member. -/
abbrev memberGroup (X : CompFam.{w}) (i : Fin X.card) : CommAlgCat.{w} k ⥤ GrpCat.{w} :=
  groupFunctorPi k (affineGroupPoints k H) (X.comp i)

/-- The representations of the powers indexed by the members, as a family. -/
def repFam (X : CompFam.{w}) : PrOp.Fam.{w} k :=
  ⟨X.card, fun i =>
    haveI := X.finite i
    haveI := Canon.AlgebraicRep.isLocallyPresentable_groupFunctorPi k H (X.comp i)
    ⟨AlgebraicRep (memberGroup k H X i)⟩⟩

variable {X Y Z : CompFam.{w}}

/-- The map of powers of a member that is kept. -/
abbrev memberMap (f : X ⟶ Y) {j : Fin Y.card} (i : {i // f.index i = some j}) :
    memberGroup k H Y j ⟶ memberGroup k H X i.1 :=
  groupFunctorPiMap (affineGroupPoints k H) (f.map i.1 j i.2)

/-- The factors of the value at a member of the target. -/
abbrev factor (f : X ⟶ Y) (x : (repFam k H X).total) (j : Fin Y.card)
    (i : {i // f.index i = some j}) : AlgebraicRep (memberGroup k H Y j) :=
  (restrict (memberMap k H f i)).obj (x i.1)

/-- The coordinate at a member of the target: restrictions, tensored over the fibre. -/
def repCoord (f : X ⟶ Y) (j : Fin Y.card) :
    (∀ i : {i // f.index i = some j}, (repFam k H X).cat i.1) ⥤ (repFam k H Y).cat j :=
  Functor.pi' (fun i => Pi.eval (fun i : {i // f.index i = some j} => (repFam k H X).cat i.1) i ⋙
    restrict (memberMap k H f i)) ⋙ listTensorFunctor _ (CompFam.fibreList f j)

theorem isCocontinuousMultilinear_repCoord (f : X ⟶ Y) (j : Fin Y.card) :
    IsCocontinuousMultilinear k (repCoord k H f j) := fun i x => by
  refine Canon.AlgebraicRep.cocontinuous_listTensorFunctor
    (fun n => (PrTensor.single x i ⋙
      Pi.eval (fun i : {i // f.index i = some j} => (repFam k H X).cat i.1) n) ⋙
        restrict (memberMap k H f n)) i ?_ ?_ ?_ (fun n hn => ?_) _
    (CompFam.nodup_fibreList f j) (CompFam.mem_fibreList f j i)
  · rw [single_comp_eval_self]
    exact inferInstanceAs (restrict (memberMap k H f i)).Additive
  · rw [single_comp_eval_self]
    exact inferInstanceAs ((restrict (memberMap k H f i)).Linear k)
  · rw [single_comp_eval_self]
    exact inferInstanceAs (PreservesColimitsOfSize.{w, w} (restrict (memberMap k H f i)))
  · exact ⟨_, (congrArg (· ⋙ restrict _) (single_comp_eval_of_ne x (Ne.symm hn))).trans
      (const_comp_eq _ _)⟩

/-- The morphism of families of a morphism of families of sets of components. -/
def repHom (f : X ⟶ Y) : repFam k H X ⟶ repFam k H Y :=
  Hom.mk' f.index (repCoord k H f) (isCocontinuousMultilinear_repCoord k H f)

/-- A choice of vectors for the fibre of a composite, at the members over a middle index. -/
abbrev middleVectors (f : X ⟶ Y) (g : Y ⟶ Z) (x : (repFam k H X).total) {l : Fin Z.card}
    (v : ∀ i, (factor k H (f ≫ g) x l i).module) (j : {j // g.index j = some l}) :
    ∀ i, (factor k H f x j.1 i).module :=
  fun i => v (CompFam.fibreComp f g j i)

theorem exists_cellIso (f : X ⟶ Y) (g : Y ⟶ Z) (x : (repFam k H X).total) (l : Fin Z.card) :
    ∃ e : listTensor (factor k H (f ≫ g) x l) (CompFam.fibreList (f ≫ g) l) ≅
        listTensor (factor k H g ((Hom.functor (repHom k H f)).obj x) l) (CompFam.fibreList g l),
      ∀ v, e.hom.hom (pureTensor v (CompFam.fibreList (f ≫ g) l)) =
        pureTensor (X := factor k H g ((Hom.functor (repHom k H f)).obj x) l)
          (fun j => pureTensor (middleVectors k H f g x v j) (CompFam.fibreList f j.1))
          (CompFam.fibreList g l) := by
  choose r hr using fun j : {j // g.index j = some l} => Canon.AlgebraicRep.exists_iso_restrict
    (memberMap k H g j) (factor k H f x j.1) (CompFam.fibreList f j.1)
  have hmap : ∀ (j : {j // g.index j = some l}) (i : {i // f.index i = some j.1}),
      memberMap k H (f ≫ g) (CompFam.fibreComp f g j i) =
        memberMap k H g j ≫ memberMap k H f i := fun j i => by
    have h : (f ≫ g).map i.1 l (CompFam.fibreComp f g j i).2 =
        g.map j.1 l j.2 ∘ f.map i.1 j.1 i.2 :=
      funext fun y => CompFam.Hom.comp_map f g _ i.2 j.2 y
    change groupFunctorPiMap _ ((f ≫ g).map i.1 l (CompFam.fibreComp f g j i).2) = _
    rw [h]
    rfl
  choose c hc using fun j : {j // g.index j = some l} => Canon.AlgebraicRep.exists_iso_reindex
    (factor k H (f ≫ g) x l) (CompFam.fibreComp f g j) (CompFam.fibreList f j.1)
  obtain ⟨a, ha⟩ := Canon.AlgebraicRep.exists_iso_flatMap (factor k H (f ≫ g) x l)
    (fun j : {j // g.index j = some l} => (CompFam.fibreList f j.1).map (CompFam.fibreComp f g j))
    (CompFam.fibreList g l)
  obtain ⟨p, hp⟩ := Canon.AlgebraicRep.exists_iso_of_perm (factor k H (f ≫ g) x l)
    (CompFam.perm_flatMap_fibreList f g l)
  let s : ∀ j, factor k H g ((Hom.functor (repHom k H f)).obj x) l j ≅
      listTensor (factor k H (f ≫ g) x l)
        ((CompFam.fibreList f j.1).map (CompFam.fibreComp f g j)) := fun j =>
    r j ≪≫ listTensorIso (fun i => restrictCompIso (memberMap k H g j) (memberMap k H f i)
      (hmap j i) (x i.1)) (CompFam.fibreList f j.1) ≪≫ c j
  refine ⟨(listTensorIso s _ ≪≫ a ≪≫ p).symm, fun v => Canon.AlgebraicRep.inv_hom_of_eq _ ?_⟩
  have hs : ∀ j, (s j).hom.hom (pureTensor (middleVectors k H f g x v j)
      (CompFam.fibreList f j.1)) =
      pureTensor v ((CompFam.fibreList f j.1).map (CompFam.fibreComp f g j)) := fun j => by
    refine (congrArg (fun z => (c j).hom.hom ((listTensorMap (fun i => (restrictCompIso
      (memberMap k H g j) (memberMap k H f i) (hmap j i) (x i.1)).hom) _).hom z))
        (hr j _)).trans ?_
    refine (congrArg (c j).hom.hom (Canon.AlgebraicRep.listTensorMap_pureTensor _ _ _)).trans ?_
    exact hc j v
  change p.hom.hom (a.hom.hom ((listTensorMap (fun j => (s j).hom) _).hom _)) = _
  refine (congrArg (fun z => p.hom.hom (a.hom.hom z))
    (Canon.AlgebraicRep.listTensorMap_pureTensor _ _ _)).trans ?_
  refine (congrArg (fun z => p.hom.hom (a.hom.hom (pureTensor z (CompFam.fibreList g l))))
    (funext hs)).trans ?_
  exact (congrArg p.hom.hom (ha v)).trans (hp v)

/-- The isomorphism of a composite at an object. -/
def cellIso (f : X ⟶ Y) (g : Y ⟶ Z) (x : (repFam k H X).total) (l : Fin Z.card) :=
  (exists_cellIso k H f g x l).choose

theorem cellIso_pureTensor (f : X ⟶ Y) (g : Y ⟶ Z) (x : (repFam k H X).total) (l : Fin Z.card)
    (v : ∀ i, (factor k H (f ≫ g) x l i).module) :
    (cellIso k H f g x l).hom.hom (pureTensor v (CompFam.fibreList (f ≫ g) l)) =
      pureTensor (X := factor k H g ((Hom.functor (repHom k H f)).obj x) l)
        (fun j => pureTensor (middleVectors k H f g x v j) (CompFam.fibreList f j.1))
        (CompFam.fibreList g l) :=
  (exists_cellIso k H f g x l).choose_spec v

theorem repHom_map_pureTensor (f : X ⟶ Y) {x y : (repFam k H X).total} (u : x ⟶ y)
    (j : Fin Y.card) (v : ∀ i, (factor k H f x j i).module) :
    ((Hom.functor (repHom k H f)).map u j).hom (pureTensor v (CompFam.fibreList f j)) =
      pureTensor (X := factor k H f y j) (fun i => (u i.1).hom (v i))
        (CompFam.fibreList f j) :=
  Canon.AlgebraicRep.listTensorMap_pureTensor _ _ _

/-- The isomorphism from the morphism of a composite to the composite of the morphisms. -/
def repCell (f : X ⟶ Y) (g : Y ⟶ Z) : repHom k H (f ≫ g) ⟶ repHom k H f ≫ repHom k H g :=
  ⟨NatIso.ofComponents (fun x => Pi.isoMk fun l => cellIso k H f g x l) fun {x y} u =>
    funext fun l => Canon.AlgebraicRep.listTensor_hom_ext (CompFam.nodup_fibreList _ l) fun v => by
      change (cellIso k H f g y l).hom.hom (((Hom.functor (repHom k H (f ≫ g))).map u l).hom _) =
        ((Hom.functor (repHom k H g)).map ((Hom.functor (repHom k H f)).map u) l).hom
          ((cellIso k H f g x l).hom.hom _)
      refine (congrArg (cellIso k H f g y l).hom.hom
        (repHom_map_pureTensor k H (f ≫ g) u l v)).trans
        ((cellIso_pureTensor k H f g y l _).trans ?_)
      refine Eq.symm ((congrArg ((Hom.functor (repHom k H g)).map
        ((Hom.functor (repHom k H f)).map u) l).hom (cellIso_pureTensor k H f g x l v)).trans
          ((repHom_map_pureTensor k H g _ l _).trans ?_))
      exact congrArg (fun z => pureTensor z (CompFam.fibreList g l))
        (funext fun j => repHom_map_pureTensor k H f u j.1 _),
    funext fun o => by
      cases o with
      | none => rfl
      | some i => rfl⟩

/-- The isomorphism of a composite regroups pure tensors. -/
theorem repCell_app_pureTensor (f : X ⟶ Y) (g : Y ⟶ Z) (x : (repFam k H X).total) (l : Fin Z.card)
    (v : ∀ i, (factor k H (f ≫ g) x l i).module) :
    (cellApp (repCell k H f g) x l).hom (pureTensor v (CompFam.fibreList (f ≫ g) l)) =
      pureTensor (X := factor k H g ((Hom.functor (repHom k H f)).obj x) l)
        (fun j => pureTensor (middleVectors k H f g x v j) (CompFam.fibreList f j.1))
        (CompFam.fibreList g l) :=
  cellIso_pureTensor k H f g x l v

end FactorizationHomology.Bridge

end
