/-
Restriction along maps of factors and the tensor products over fibres.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.PowerTensor

/-!
# Restriction of powers is the tensor product over fibres

Let a map `σ : J → K` of variables lie over a map `c : I → I'` of the factors of two powers of
`G = Spec H`.  For a functor that tensors comodules over the fibres of `σ`, with named pure
tensors, restriction along `c` after the universal functor of `J` is the universal functor of `K`
after this functor, by one isomorphism that regroups the pure tensors.

## Main definitions

* `FactorizationHomology.Bridge.IsFibreTensor`: functors that tensor over the fibres of a map.

## Main results

* `FactorizationHomology.Bridge.exists_squareIso`: the isomorphism.
-/

universe w

open CategoryTheory Limits PrTensor
open Canon (AlgebraicRep groupFunctorPi groupFunctorPiMap affineGroupPoints)
open Canon.AlgebraicRep (restrict listTensor pureTensor powerEval)

noncomputable section

namespace FactorizationHomology.Bridge

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

variable {J K : Type}

/-- A functor that tensors comodules over the fibres of `σ`, with pure tensors `p`. -/
structure IsFibreTensor (σ : J → K)
    (T : (J → Comod.{w, w, w} k H) ⥤ (K → Comod.{w, w, w} k H))
    (p : ∀ x : J → Comod.{w, w, w} k H, (∀ j, (x j).carrier) → ∀ i, (T.obj x i).carrier) :
    Prop where
  /-- Pure tensors are natural. -/
  map_pure : ∀ {x y : J → Comod.{w, w, w} k H} (u : x ⟶ y) (v : ∀ j, (x j).carrier) (i : K),
    Comod.Hom.toLinearMap (T.map u i) (p x v i) =
      p y (fun j => Comod.Hom.toLinearMap (u j) (v j)) i
  /-- A value is the tensor product over the fibre. -/
  exists_iso : ∀ i : K, ∃ lf : List {j // σ j = i}, lf.Nodup ∧ (∀ j, j ∈ lf) ∧
    ∀ x : J → Comod.{w, w, w} k H,
      ∃ e : listTensor (fun j : {j // σ j = i} => (comodToRep k H).obj (x j.1)) lf ≅
          (comodToRep k H).obj (T.obj x i),
        ∀ v : ∀ j, (x j).carrier,
          e.hom.hom (pureTensor (X := fun j : {j // σ j = i} => (comodToRep k H).obj (x j.1))
            (fun j => v j.1) lf) = p x v i

variable {k H} {σ : J → K} {T : (J → Comod.{w, w, w} k H) ⥤ (K → Comod.{w, w, w} k H)}
  {p : ∀ x : J → Comod.{w, w, w} k H, (∀ j, (x j).carrier) → ∀ i, (T.obj x i).carrier}

/-- A value of a fibre tensor functor, seen in the power through its factor. -/
theorem exists_fibreIso {I' : Type w} (e' : K → I') (hT : IsFibreTensor k H σ T p)
    (x : J → Comod.{w, w, w} k H) (i : K) :
    ∃ L : List J, L.Nodup ∧ (∀ j, j ∈ L ↔ σ j = i) ∧
      ∃ f : listTensor (fun j => powerFactor k H (fun j => e' (σ j)) x j) L ≅
          powerFactor k H e' (T.obj x) i,
        ∀ v : ∀ j, (x j).carrier,
          f.hom.hom (pureTensor (X := fun j => powerFactor k H (fun j => e' (σ j)) x j) v L) =
            p x v i := by
  obtain ⟨lf, hlf, hlfmem, hiso⟩ := hT.exists_iso i
  obtain ⟨te, hte⟩ := hiso x
  refine ⟨lf.map Subtype.val, hlf.map Subtype.val_injective, fun j => ⟨fun hj => ?_,
    fun hj => List.mem_map.2 ⟨⟨j, hj⟩, hlfmem _, rfl⟩⟩, ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hj
    exact a.2
  obtain ⟨r, hr⟩ := Canon.AlgebraicRep.exists_iso_reindex
    (fun j => powerFactor k H (fun j => e' (σ j)) x j) (Subtype.val : {j // σ j = i} → J) lf
  obtain ⟨u, hu⟩ := Canon.AlgebraicRep.exists_iso_restrict
    (powerEval (affineGroupPoints k H) I' (e' i))
    (fun j : {j // σ j = i} => (comodToRep k H).obj (x j.1)) lf
  have key : ∀ g : {j // σ j = i} → I', g = (fun _ => e' i) →
      ∃ E : listTensor (powerFactor k H g fun a => x a.1) lf ≅ powerFactor k H e' (T.obj x) i,
        ∀ v : ∀ j, (x j).carrier,
          E.hom.hom (pureTensor (X := powerFactor k H g fun a => x a.1) (fun a => v a.1) lf) =
            p x v i := by
    rintro g rfl
    refine ⟨u.symm ≪≫ (restrict (powerEval (affineGroupPoints k H) I' (e' i))).mapIso te,
      fun v => ?_⟩
    exact (congrArg te.hom.hom
      (Canon.AlgebraicRep.inv_hom_of_eq u (hu fun j => v j.1))).trans (hte v)
  obtain ⟨E, hE⟩ := key (fun a => e' (σ a.1)) (funext fun a => congrArg e' a.2)
  exact ⟨r.symm ≪≫ E, fun v =>
    (congrArg E.hom.hom (Canon.AlgebraicRep.inv_hom_of_eq r (hr v))).trans (hE v)⟩

/-- Restriction along the map of factors regroups the tensor product over the fibres, at one
object. -/
theorem exists_squareIso_app [DecidableEq J] {I I' : Type w} {e : J → I} {e' : K → I'}
    {c : I → I'} (hT : IsFibreTensor k H σ T p) (hc : ∀ j, c (e j) = e' (σ j)) {l : List J}
    {l' : List K} (hl : l.Nodup) (hmem : ∀ j, j ∈ l) (hl' : l'.Nodup) (hmem' : ∀ i, i ∈ l')
    (x : J → Comod.{w, w, w} k H) :
    ∃ E : (restrict (groupFunctorPiMap (affineGroupPoints k H) c)).obj
        (listTensor (powerFactor k H e x) l) ≅ listTensor (powerFactor k H e' (T.obj x)) l',
      ∀ v, E.hom.hom (pureTensor (X := powerFactor k H e x) v l) =
        pureTensor (X := powerFactor k H e' (T.obj x)) (p x v) l' := by
  choose L hL hLmem hiso using exists_fibreIso e' hT x
  choose f hf using hiso
  let Z : J → AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) I') :=
    fun j => powerFactor k H (fun j => e' (σ j)) x j
  obtain ⟨s, hs⟩ := Canon.AlgebraicRep.exists_iso_restrict
    (groupFunctorPiMap (affineGroupPoints k H) c) (powerFactor k H e x) l
  let q := listTensorIso (fun j => restrictCompIso (groupFunctorPiMap (affineGroupPoints k H) c)
    (powerEval (affineGroupPoints k H) I (e j))
    (γ := powerEval (affineGroupPoints k H) I' (e' (σ j))) (by rw [← hc]; rfl)
    ((comodToRep k H).obj (x j))) l
  obtain ⟨π, hπ⟩ := Canon.AlgebraicRep.exists_iso_of_perm Z (show l.Perm (l'.flatMap L) from
    (List.perm_ext_iff_of_nodup hl (List.nodup_flatMap.2
      ⟨fun i _ => hL i, hl'.imp fun {a b} hab j hja hjb =>
        hab (((hLmem a j).1 hja).symm.trans ((hLmem b j).1 hjb))⟩)).2 fun j =>
      ⟨fun _ => List.mem_flatMap.2 ⟨σ j, hmem' _, (hLmem _ j).2 rfl⟩, fun _ => hmem j⟩)
  obtain ⟨a, ha⟩ := Canon.AlgebraicRep.exists_iso_flatMap Z L l'
  refine ⟨s ≪≫ q ≪≫ π ≪≫ a.symm ≪≫ listTensorIso f l', fun v => ?_⟩
  refine (congrArg (fun z => (listTensorIso f l').hom.hom (a.inv.hom (π.hom.hom (q.hom.hom z))))
    (hs v)).trans ?_
  refine (congrArg (fun z => (listTensorIso f l').hom.hom (a.inv.hom (π.hom.hom z)))
    (Canon.AlgebraicRep.listTensorMap_pureTensor _ _ _)).trans ?_
  refine (congrArg (fun z => (listTensorIso f l').hom.hom (a.inv.hom z)) (hπ v)).trans ?_
  refine (congrArg (listTensorIso f l').hom.hom (Canon.AlgebraicRep.inv_hom_of_eq a (ha v))).trans
    ((Canon.AlgebraicRep.listTensorMap_pureTensor _ _ _).trans ?_)
  exact congrArg (pureTensor (X := powerFactor k H e' (T.obj x)) · l')
    (funext fun i => hf i v)

/-- Restriction along the map of factors regroups the tensor product over the fibres. -/
theorem exists_squareIso [DecidableEq J] {I I' : Type w} {e : J → I} {e' : K → I'} {c : I → I'}
    (hT : IsFibreTensor k H σ T p) (hc : ∀ j, c (e j) = e' (σ j)) {l : List J} {l' : List K}
    (hl : l.Nodup) (hmem : ∀ j, j ∈ l) (hl' : l'.Nodup) (hmem' : ∀ i, i ∈ l') :
    ∃ θ : powerTensor k H e l ⋙ restrict (groupFunctorPiMap (affineGroupPoints k H) c) ≅
        T ⋙ powerTensor k H e' l',
      ∀ x v, (θ.hom.app x).hom (powerPure k H e l x v) =
        powerPure k H e' l' (T.obj x) (p x v) := by
  refine exists_natIso_of_pure
    (F := powerTensor k H e l ⋙ restrict (groupFunctorPiMap (affineGroupPoints k H) c))
    (F' := T ⋙ powerTensor k H e' l') (V := fun x => ∀ j, (x j).carrier)
    (fun x v => powerPure k H e l x v) (fun x v => powerPure k H e' l' (T.obj x) (p x v))
    (fun x W a b h => Canon.AlgebraicRep.hom_ext
      (Canon.AlgebraicRep.linearMap_ext_pureTensor (X := powerFactor k H e x) hl h))
    (fun {x y} u v => ⟨fun j => Comod.Hom.toLinearMap (u j) (v j),
      powerTensor_map_pure k H e l u v,
      (powerTensor_map_pure k H e' l' (T.map u) (p x v)).trans
        (congrArg (powerPure k H e' l' (T.obj y)) (funext fun i => hT.map_pure u v i))⟩)
    fun x => exists_squareIso_app hT hc hl hmem hl' hmem' x

end FactorizationHomology.Bridge

end
