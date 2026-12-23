import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.RepFamily
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.PseudoData

/-!
# Coherence of the representations of powers

* `FactorizationHomology.Bridge.pureAt`: the pure tensor at a member of the target of a choice
  of vectors at the members of the source;
* `FactorizationHomology.Bridge.repPseudo`: the coherent data on families of sets of components.
-/

universe w

open CategoryTheory Limits TensorProduct PrTensor PrTensor.PrOp.Fam
open Canon (AlgebraicRep groupFunctorPi groupFunctorPiMap affineGroupPoints)
open Canon.AlgebraicRep (restrict listTensor pureTensor)

noncomputable section

namespace FactorizationHomology.Bridge

/-- The tensor product over a list with one member. -/
theorem exists_iso_of_eq_singleton {k : Type w} [CommRing k]
    {G : CommAlgCat.{w} k ⥤ GrpCat.{w}} {ι : Type*} (X : ι → AlgebraicRep G) {l : List ι} {a : ι}
    (h : l = [a]) : ∃ e : listTensor X l ≅ X a, ∀ v, e.hom.hom (pureTensor v l) = v a := by
  subst h
  exact ⟨Iso.refl _, fun _ => rfl⟩

/-- Restriction along a map equal to the identity keeps a representation, vectors included. -/
def restrictIdIso {k : Type w} [CommRing k] {G : CommAlgCat.{w} k ⥤ GrpCat.{w}} {α : G ⟶ G}
    (h : α = 𝟙 G) (V : AlgebraicRep G) : (restrict α).obj V ≅ V :=
  Canon.AlgebraicRep.isoMk (LinearEquiv.refl k V.module) fun R g z => by
    subst h
    have e : LinearMap.lTensor (↑R) (LinearEquiv.refl k V.module).toLinearMap = LinearMap.id :=
      LinearMap.lTensor_id _ _
    exact (LinearMap.congr_fun e _).trans
      (congrArg (V.action R g) (LinearMap.congr_fun e z).symm)

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]
variable {X Y Z : CompFam.{w}}

/-- The pure tensor at a member of the target, of vectors at the members of the source. -/
abbrev pureAt (f : X ⟶ Y) (x : (repFam k H X).total) (v : ∀ i, (x i).module) (j : Fin Y.card) :
    (listTensor (factor k H f x j) (CompFam.fibreList f j)).module :=
  pureTensor (X := factor k H f x j) (fun i => v i.1) (CompFam.fibreList f j)

/-- Maps out of a value are determined by the pure tensors. -/
theorem repHom_hom_ext (f : X ⟶ Y) (x : (repFam k H X).total) (j : Fin Y.card)
    {W : AlgebraicRep (memberGroup k H Y j)}
    {a b : listTensor (factor k H f x j) (CompFam.fibreList f j) ⟶ W}
    (h : ∀ v, a.hom (pureAt k H f x v j) = b.hom (pureAt k H f x v j)) : a = b := by
  refine Canon.AlgebraicRep.listTensor_hom_ext (CompFam.nodup_fibreList f j) fun v => ?_
  classical
  let v' : ∀ i, (x i).module := fun i => if h : f.index i = some j then v ⟨i, h⟩ else 0
  have hv : v = fun i : {i // f.index i = some j} => v' i.1 :=
    funext fun i => Eq.symm (dif_pos i.2 : v' i.1 = v i)
  rw [hv]
  exact h v'

/-- The isomorphism of a composite, for any name of the composite. -/
def repCellOf {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (H' : f ≫ g = h) :
    repHom k H h ⟶ repHom k H f ≫ repHom k H g :=
  eqToHom (congrArg (repHom k H) H'.symm) ≫ repCell k H f g

/-- The isomorphism of a composite regroups the vectors. -/
theorem repCellOf_pureAt {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (H' : f ≫ g = h)
    (x : (repFam k H X).total) (v : ∀ i, (x i).module) (l : Fin Z.card) :
    (cellApp (repCellOf k H H') x l).hom (pureAt k H h x v l) =
      pureAt k H g ((Hom.functor (repHom k H f)).obj x) (pureAt k H f x v) l := by
  subst H'
  exact repCell_app_pureTensor k H f g x l fun i => v i.1

theorem repHom_map_pureAt (f : X ⟶ Y) {x y : (repFam k H X).total} (u : x ⟶ y)
    (v : ∀ i, (x i).module) (j : Fin Y.card) :
    ((Hom.functor (repHom k H f)).map u j).hom (pureAt k H f x v j) =
      pureAt k H f y (fun i => (u i).hom (v i)) j :=
  repHom_map_pureTensor k H f u j _

theorem fibreList_id (l : Fin X.card) : CompFam.fibreList (𝟙 X) l = [⟨l, rfl⟩] := by
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (CompFam.nodup_fibreList _ _)
    (List.nodup_singleton _)).2 fun a => ⟨fun _ => ?_, fun _ => CompFam.mem_fibreList _ _ a⟩)
  exact List.mem_singleton.2 (Subtype.ext (Option.some_injective _ a.2))

theorem exists_unitIso (x : (repFam k H X).total) (l : Fin X.card) :
    ∃ e : listTensor (factor k H (𝟙 X) x l) (CompFam.fibreList (𝟙 X) l) ≅ x l,
      ∀ v : ∀ i, (x i).module, e.hom.hom (pureAt k H (𝟙 X) x v l) = v l := by
  obtain ⟨e, he⟩ := exists_iso_of_eq_singleton (factor k H (𝟙 X) x l) (fibreList_id l)
  exact ⟨e ≪≫ restrictIdIso (α := memberMap k H (𝟙 X) (⟨l, rfl⟩ :
    {i // (𝟙 X : X ⟶ X).index i = some l})) rfl (x l), fun v => he fun i => v i.1⟩

/-- The isomorphism of an identity at an object. -/
def unitIso (x : (repFam k H X).total) (l : Fin X.card) :
    listTensor (factor k H (𝟙 X) x l) (CompFam.fibreList (𝟙 X) l) ≅ x l :=
  (exists_unitIso k H x l).choose

theorem unitIso_pureAt (x : (repFam k H X).total) (l : Fin X.card) (v : ∀ i, (x i).module) :
    (unitIso k H x l).hom.hom (pureAt k H (𝟙 X) x v l) = v l :=
  (exists_unitIso k H x l).choose_spec v

/-- The isomorphism of an identity. -/
def repUnit (X : CompFam.{w}) : repHom k H (𝟙 X) ⟶ 𝟙 (repFam k H X) :=
  ⟨NatIso.ofComponents (fun x => Pi.isoMk fun l => unitIso k H x l) fun {x y} u =>
    funext fun l => repHom_hom_ext k H (𝟙 X) x l fun v => by
      refine (congrArg (unitIso k H y l).hom.hom (repHom_map_pureAt k H (𝟙 X) u v l)).trans
        ((unitIso_pureAt k H y l _).trans ?_)
      exact (congrArg (u l).hom (unitIso_pureAt k H x l v)).symm,
    funext fun o => by
      cases o with
      | none => rfl
      | some i => rfl⟩

theorem repUnit_pureAt (x : (repFam k H X).total) (v : ∀ i, (x i).module) (l : Fin X.card) :
    (cellApp (repUnit k H X) x l).hom (pureAt k H (𝟙 X) x v l) = v l :=
  unitIso_pureAt k H x l v

theorem repPseudo_cocycle {W X Y Z : CompFam.{w}} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    {fg : W ⟶ Y} {gh : X ⟶ Z} {fgh : W ⟶ Z} (h₃ : f ≫ g = fg) (h₀ : g ≫ h = gh)
    (h₁ : fg ≫ h = fgh) (h₂ : f ≫ gh = fgh) (x : (repFam k H W).total) :
    cellApp (repCellOf k H h₁) x ≫
        (Hom.functor (repHom k H h)).map (cellApp (repCellOf k H h₃) x) =
      cellApp (repCellOf k H h₂) x ≫
        cellApp (repCellOf k H h₀) ((Hom.functor (repHom k H f)).obj x) :=
  funext fun l => repHom_hom_ext k H fgh x l fun v => by
    refine (congrArg ((Hom.functor (repHom k H h)).map (cellApp (repCellOf k H h₃) x) l).hom
      (repCellOf_pureAt k H h₁ x v l)).trans ?_
    refine (repHom_map_pureAt k H h _ _ l).trans ?_
    refine Eq.symm ((congrArg (cellApp (repCellOf k H h₀) _ l).hom
      (repCellOf_pureAt k H h₂ x v l)).trans ?_)
    refine (repCellOf_pureAt k H h₀ _ _ l).trans (congrArg (pureAt k H h _ · l) ?_)
    exact funext fun m => (repCellOf_pureAt k H h₃ x v m).symm

/-- Representations of powers, with their regrouping isomorphisms. -/
def repPseudo : PseudoData k CompFam.{w} where
  obj := repFam k H
  map f := repHom k H f
  cell H' := repCellOf k H H'
  unit X := repUnit k H X
  cell_unit X x := funext fun l => repHom_hom_ext k H (𝟙 X) x l fun v => by
    refine (congrArg ((Hom.functor (repHom k H (𝟙 X))).map (cellApp (repUnit k H X) x) l).hom
      (repCellOf_pureAt k H _ x v l)).trans ?_
    refine (repHom_map_pureAt k H (𝟙 X) _ _ l).trans ?_
    exact congrArg (pureAt k H (𝟙 X) x · l) (funext fun m => repUnit_pureAt k H x v m)
  cocycle := repPseudo_cocycle k H

end FactorizationHomology.Bridge

end
