import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepTensor

/-!
# Tensor products of representations over finite ordered sets of factors

For representations `X i` of a group functor and a list `l` of indices, `listTensor X l` is the
tensor product of the `X i`, `i ∈ l`, bracketed to the right, with the trivial representation for
the empty list and `X i` itself for a list with one member.  An isomorphism between two of these
is pinned down by its values on pure tensors, so regrouping and reordering are coherent.

* `Canon.AlgebraicRep.listTensor`, `Canon.AlgebraicRep.pureTensor`;
* `Canon.AlgebraicRep.listTensor_hom_ext`: a map out of it is determined by pure tensors;
* `Canon.AlgebraicRep.exists_iso_of_perm`, `Canon.AlgebraicRep.exists_iso_flatMap`: reordering
  and regrouping.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace Canon.AlgebraicRep

universe u v

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {ι : Type v}

/-- The tensor product of the representations at the members of a list, bracketed to the
right. -/
def listTensor (X : ι → AlgebraicRep G) : List ι → AlgebraicRep G
  | [] => trivial G (ModuleCat.of k k)
  | [i] => X i
  | i :: j :: l => tensor (X i) (listTensor X (j :: l))

/-- The pure tensor of a choice of vectors. -/
def pureTensor {X : ι → AlgebraicRep G} (x : ∀ i, (X i).module) :
    ∀ l : List ι, (listTensor X l).module
  | [] => (1 : k)
  | [i] => x i
  | i :: j :: l => (x i ⊗ₜ[k] pureTensor x (j :: l) : (X i).module ⊗[k] _)

theorem pureTensor_congr {X : ι → AlgebraicRep G} {x y : ∀ i, (X i).module} :
    ∀ {l : List ι}, (∀ i ∈ l, x i = y i) → pureTensor x l = pureTensor y l
  | [], _ => rfl
  | [i], h => h i (List.mem_singleton_self i)
  | i :: _ :: _, h => congrArg₂ (fun a b => (a ⊗ₜ[k] b : (X i).module ⊗[k] _))
      (h i (List.mem_cons_self)) (pureTensor_congr fun m hm => h m (List.mem_cons_of_mem i hm))

/-- A map out of a tensor product over a list without repetitions is determined by its values on
pure tensors. -/
theorem linearMap_ext_pureTensor [DecidableEq ι] {X : ι → AlgebraicRep G} {W : Type u}
    [AddCommGroup W] [Module k W] : ∀ {l : List ι}, l.Nodup →
      ∀ {f g : (listTensor X l).module →ₗ[k] W},
        (∀ x, f (pureTensor x l) = g (pureTensor x l)) → f = g
  | [], _, f, g, h => LinearMap.ext_ring (h fun i => 0)
  | [i], _, f, g, h => LinearMap.ext fun a => by
      change (X i).module at a
      have := h (Function.update (fun i => (0 : (X i).module)) i a)
      change f (Function.update (fun i => (0 : (X i).module)) i a i) =
        g (Function.update (fun i => (0 : (X i).module)) i a i) at this
      rwa [Function.update_self] at this
  | i :: j :: l, hl, f, g, h => by
      refine TensorProduct.ext (LinearMap.ext fun a => linearMap_ext_pureTensor
        (List.nodup_cons.1 hl).2 fun x => ?_)
      have := h (Function.update x i a)
      change f (Function.update x i a i ⊗ₜ[k] pureTensor (Function.update x i a) (j :: l)) =
        g (Function.update x i a i ⊗ₜ[k] pureTensor (Function.update x i a) (j :: l)) at this
      rwa [Function.update_self, pureTensor_congr (l := j :: l) fun m hm =>
        Function.update_of_ne (fun e : m = i => (List.nodup_cons.1 hl).1 (e ▸ hm)) a x] at this

/-- Maps of representations out of a tensor product over a list without repetitions agree when
they agree on pure tensors. -/
theorem listTensor_hom_ext [DecidableEq ι] {X : ι → AlgebraicRep G} {W : AlgebraicRep G}
    {l : List ι} (hl : l.Nodup) {f g : listTensor X l ⟶ W}
    (h : ∀ x, f.hom (pureTensor x l) = g.hom (pureTensor x l)) : f = g :=
  hom_ext (linearMap_ext_pureTensor hl h)

/-- The map of tensor products over a list given by maps of the factors. -/
def listTensorMap {X Y : ι → AlgebraicRep G} (f : ∀ i, X i ⟶ Y i) :
    ∀ l : List ι, listTensor X l ⟶ listTensor Y l
  | [] => 𝟙 _
  | [i] => f i
  | i :: j :: l => tensorMap (f i) (listTensorMap f (j :: l))

@[simp]
theorem listTensorMap_pureTensor {X Y : ι → AlgebraicRep G} (f : ∀ i, X i ⟶ Y i)
    (x : ∀ i, (X i).module) : ∀ l : List ι,
      (listTensorMap f l).hom (pureTensor x l) = pureTensor (fun i => (f i).hom (x i)) l
  | [] => rfl
  | [_] => rfl
  | i :: j :: l => congrArg (fun b => ((f i).hom (x i) ⊗ₜ[k] b : (Y i).module ⊗[k] _))
      (listTensorMap_pureTensor f x (j :: l))

theorem listTensorMap_id (X : ι → AlgebraicRep G) :
    ∀ l : List ι, listTensorMap (fun i => 𝟙 (X i)) l = 𝟙 (listTensor X l)
  | [] => rfl
  | [_] => rfl
  | i :: j :: l => by
      change tensorMap _ _ = _
      rw [listTensorMap_id X (j :: l)]
      exact hom_ext TensorProduct.map_id

theorem listTensorMap_comp {X Y Z : ι → AlgebraicRep G} (f : ∀ i, X i ⟶ Y i)
    (g : ∀ i, Y i ⟶ Z i) : ∀ l : List ι,
      listTensorMap (fun i => f i ≫ g i) l = listTensorMap f l ≫ listTensorMap g l
  | [] => rfl
  | [_] => rfl
  | i :: j :: l => by
      change tensorMap _ _ = tensorMap _ _ ≫ tensorMap _ _
      rw [listTensorMap_comp f g (j :: l)]
      exact hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The tensor product of two isomorphisms. -/
def tensorIso {V V' W W' : AlgebraicRep G} (e : V ≅ V') (f : W ≅ W') :
    tensor V W ≅ tensor V' W' where
  hom := tensorMap e.hom f.hom
  inv := tensorMap e.inv f.inv
  hom_inv_id := hom_ext (TensorProduct.ext' fun a b => congrArg₂ (fun p q => p ⊗ₜ[k] q)
    (LinearMap.congr_fun (congrArg Hom.hom e.hom_inv_id) a)
    (LinearMap.congr_fun (congrArg Hom.hom f.hom_inv_id) b))
  inv_hom_id := hom_ext (TensorProduct.ext' fun a b => congrArg₂ (fun p q => p ⊗ₜ[k] q)
    (LinearMap.congr_fun (congrArg Hom.hom e.inv_hom_id) a)
    (LinearMap.congr_fun (congrArg Hom.hom f.inv_hom_id) b))

@[simp]
theorem tensorIso_hom_tmul {V V' W W' : AlgebraicRep G} (e : V ≅ V') (f : W ≅ W')
    (a : V.module) (b : W.module) :
    (tensorIso e f).hom.hom (a ⊗ₜ[k] b : V.module ⊗[k] W.module) =
      e.hom.hom a ⊗ₜ[k] f.hom.hom b :=
  rfl

/-- An isomorphism of representations undoes its values. -/
theorem inv_hom_of_eq {V W : AlgebraicRep G} (e : V ≅ W) {a : V.module} {b : W.module}
    (h : e.hom.hom a = b) : e.inv.hom b = a :=
  h ▸ LinearMap.congr_fun (congrArg Hom.hom e.hom_inv_id) a

/-- Restriction commutes with tensor products over lists and fixes pure tensors. -/
theorem exists_iso_restrict {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : H ⟶ G)
    (X : ι → AlgebraicRep G) : ∀ l : List ι,
      ∃ e : (restrict α).obj (listTensor X l) ≅ listTensor (fun i => (restrict α).obj (X i)) l,
        ∀ x, e.hom.hom (pureTensor x l) =
          pureTensor (X := fun i => (restrict α).obj (X i)) x l
  | [] => ⟨Iso.refl _, fun _ => rfl⟩
  | [_] => ⟨Iso.refl _, fun _ => rfl⟩
  | i :: j :: l => by
    obtain ⟨e, he⟩ := exists_iso_restrict α X (j :: l)
    exact ⟨tensorIso (V := (restrict α).obj (X i)) (Iso.refl _) e,
      fun x => congrArg (fun z => (x i ⊗ₜ[k] z : (X i).module ⊗[k] _)) (he x)⟩

/-- Renaming the indices does not change the tensor product over a list. -/
theorem exists_iso_reindex {κ : Type*} (X : ι → AlgebraicRep G) (f : κ → ι) : ∀ l : List κ,
    ∃ e : listTensor (fun j => X (f j)) l ≅ listTensor X (l.map f),
      ∀ x, e.hom.hom (pureTensor (X := fun j => X (f j)) (fun j => x (f j)) l) =
        pureTensor x (l.map f)
  | [] => ⟨Iso.refl _, fun _ => rfl⟩
  | [_] => ⟨Iso.refl _, fun _ => rfl⟩
  | i :: j :: l => by
    obtain ⟨e, he⟩ := exists_iso_reindex X f (j :: l)
    exact ⟨tensorIso (Iso.refl _) e,
      fun x => congrArg (fun z => (x (f i) ⊗ₜ[k] z : (X (f i)).module ⊗[k] _)) (he x)⟩

/-- The first factor split off. -/
theorem exists_iso_cons (X : ι → AlgebraicRep G) (i : ι) : ∀ l : List ι,
    ∃ e : listTensor X (i :: l) ≅ tensor (X i) (listTensor X l),
      ∀ x, e.hom.hom (pureTensor x (i :: l)) = (x i ⊗ₜ[k] pureTensor x l : (X i).module ⊗[k] _)
  | [] => ⟨(tensorComm (X i) (trivial G (ModuleCat.of k k)) ≪≫ tensorLeftUnit (X i)).symm,
      fun x => by
        change (TensorProduct.comm k _ _).symm ((TensorProduct.lid k _).symm (x i)) = _
        rfl⟩
  | _ :: _ => ⟨Iso.refl _, fun _ => rfl⟩

/-- A list concatenated from two is tensored as the product of the two parts. -/
theorem exists_iso_append (X : ι → AlgebraicRep G) : ∀ l m : List ι,
    ∃ e : listTensor X (l ++ m) ≅ tensor (listTensor X l) (listTensor X m),
      ∀ x, e.hom.hom (pureTensor x (l ++ m)) =
        (pureTensor x l ⊗ₜ[k] pureTensor x m :
          (listTensor X l).module ⊗[k] (listTensor X m).module)
  | [], m => ⟨(tensorLeftUnit _).symm, fun _ => TensorProduct.lid_symm_apply _⟩
  | i :: l, m => by
    obtain ⟨e, he⟩ := exists_iso_append X l m
    obtain ⟨c, hc⟩ := exists_iso_cons X i (l ++ m)
    obtain ⟨c', hc'⟩ := exists_iso_cons X i l
    refine ⟨c ≪≫ tensorIso (Iso.refl _) e ≪≫ (tensorAssoc _ _ _).symm ≪≫
      tensorIso c'.symm (Iso.refl _), fun x => ?_⟩
    refine (congrArg (fun z => (tensorIso c'.symm (Iso.refl _)).hom.hom
      ((tensorAssoc _ _ _).inv.hom ((tensorIso (Iso.refl _) e).hom.hom z))) (hc x)).trans ?_
    refine (congrArg (fun z => (tensorIso c'.symm (Iso.refl _)).hom.hom
      ((tensorAssoc _ _ _).inv.hom (x i ⊗ₜ[k] z))) (he x)).trans ?_
    exact congrArg (· ⊗ₜ[k] pureTensor x m) (inv_hom_of_eq c' (hc' x))

/-- Lists that differ by a permutation have isomorphic tensor products, preserving pure
tensors. -/
theorem exists_iso_of_perm (X : ι → AlgebraicRep G) {l l' : List ι} (h : l.Perm l') :
    ∃ e : listTensor X l ≅ listTensor X l',
      ∀ x, e.hom.hom (pureTensor x l) = pureTensor x l' := by
  induction h with
  | nil => exact ⟨Iso.refl _, fun _ => rfl⟩
  | @cons i l l' _ ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨c, hc⟩ := exists_iso_cons X i l
    obtain ⟨c', hc'⟩ := exists_iso_cons X i l'
    refine ⟨c ≪≫ tensorIso (Iso.refl _) e ≪≫ c'.symm, fun x => ?_⟩
    refine (congrArg (fun z => c'.inv.hom ((tensorIso (Iso.refl _) e).hom.hom z)) (hc x)).trans ?_
    refine (congrArg (fun z => c'.inv.hom (x i ⊗ₜ[k] z)) (he x)).trans ?_
    exact inv_hom_of_eq c' (hc' x)
  | swap a b l =>
    obtain ⟨c, hc⟩ := exists_iso_append X [b, a] l
    obtain ⟨c', hc'⟩ := exists_iso_append X [a, b] l
    refine ⟨c ≪≫ tensorIso (tensorComm (V := X b) (W := X a)) (Iso.refl _) ≪≫ c'.symm,
      fun x => ?_⟩
    refine (congrArg (fun z => c'.inv.hom
      ((tensorIso (tensorComm (V := X b) (W := X a)) (Iso.refl _)).hom.hom z)) (hc x)).trans ?_
    exact inv_hom_of_eq c' (hc' x)
  | trans _ _ ih ih' =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := ih'
    exact ⟨e ≪≫ e', fun x => (congrArg e'.hom.hom (he x)).trans (he' x)⟩

/-- A tensor product of tensor products is the one over the concatenated list. -/
theorem exists_iso_flatMap {κ : Type*} (X : ι → AlgebraicRep G) (L : κ → List ι) :
    ∀ l : List κ, ∃ e : listTensor (fun j => listTensor X (L j)) l ≅ listTensor X (l.flatMap L),
      ∀ x, e.hom.hom (pureTensor (X := fun j => listTensor X (L j))
        (fun j => pureTensor x (L j)) l) = pureTensor x (l.flatMap L)
  | [] => ⟨Iso.refl _, fun _ => rfl⟩
  | j :: l => by
    obtain ⟨e, he⟩ := exists_iso_flatMap X L l
    obtain ⟨c, hc⟩ := exists_iso_cons (fun j => listTensor X (L j)) j l
    obtain ⟨a, ha⟩ := exists_iso_append X (L j) (l.flatMap L)
    refine ⟨c ≪≫ tensorIso (Iso.refl _) e ≪≫ a.symm, fun x => ?_⟩
    refine (congrArg (fun z => a.inv.hom ((tensorIso (Iso.refl _) e).hom.hom z)) (hc _)).trans ?_
    refine (congrArg (fun z => a.inv.hom (pureTensor x (L j) ⊗ₜ[k] z)) (he x)).trans ?_
    exact inv_hom_of_eq a (ha x)

end Canon.AlgebraicRep

end
