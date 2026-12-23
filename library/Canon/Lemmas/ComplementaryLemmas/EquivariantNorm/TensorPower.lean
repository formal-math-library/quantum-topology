import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Monoidal
import Mathlib.CategoryTheory.SingleObj

/-!
# The permutations of a tensor power of a rational vector space

A group that permutes `n` places acts on the `n`-tuples `(V, …, V)` and on the tensor powers
`V ⊗ ⋯ ⊗ V` of vector spaces over `ℚ`, naturally in `V`.

## Main definitions

* `ComplementaryLemmas.EquivariantNorm.copies`: the tuple `(V, …, V)` with the permutations of its places.
* `ComplementaryLemmas.EquivariantNorm.tensorPower`: the tensor power with the permutations of its factors.
* `ComplementaryLemmas.EquivariantNorm.toTensorPower`: the tensor product of the members of a tuple.
-/

open CategoryTheory PiTensorProduct
open InfinityCat FoundationalLemmas.TensorPresentable.RatVect
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.EquivariantNorm

variable {G : Type 1} [Group G] {n : ℕ} (ρ : G →* Equiv.Perm (Fin n))

/-- The only place that goes to `j`. -/
abbrev placeBefore (g : G) (j : Fin n) : Over (fun i => some (ρ g i)) j :=
  ⟨(ρ g).symm j, congrArg some ((ρ g).apply_symm_apply j)⟩

theorem eq_placeBefore (g : G) (j : Fin n) (i : Over (fun i => some (ρ g i)) j) :
    i = placeBefore ρ g j :=
  Subtype.ext ((ρ g).eq_symm_apply.2 (Option.some.inj i.2))

/-- The tuple `(V, …, V)` with the permutations of its places. -/
def copies : SingleObj G × Vect ⥤ Fam where
  obj p := ⟨n, fun _ => p.2⟩
  map f := ⟨fun i => some (ρ f.1 i), fun j => ofUnique _ (eq_placeBefore ρ f.1 j) f.2.hom⟩
  map_id p := hom_ext (funext fun i => congrArg (fun e : Equiv.Perm (Fin n) => some (e i))
    (map_one ρ)) fun j (x : Over (fun i => some (ρ 1 i)) j → p.2) => congrArg x
      (eq_placeBefore ρ 1 j ⟨j, by simp⟩).symm
  map_comp f g := hom_ext (funext fun i => congrArg (fun e : Equiv.Perm (Fin n) => some (e i))
    (map_mul ρ _ _)) fun j x => congrArg (fun i => (g.2.hom (f.2.hom (x i))))
      (eq_placeBefore ρ (g.1 * f.1) j _).symm

theorem isUniversal_copies_map {p p' : SingleObj G × Vect} (f : p ⟶ p')
    (hf : Function.Bijective f.2.hom) : ((copies ρ).map f).IsUniversal := fun j =>
  bijective_lift_ofUnique _ (eq_placeBefore ρ f.1 j) hf

/-- The permutation of the factors of a tensor power together with a linear map on each factor. -/
def permuteMap {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (e : Equiv.Perm (Fin n)) (f : V →ₗ[ℚ] W) : (⨂[ℚ] _ : Fin n, V) →ₗ[ℚ] ⨂[ℚ] _ : Fin n, W :=
  (reindex ℚ (fun _ => W) e).toLinearMap.comp (PiTensorProduct.map fun _ => f)

theorem permuteMap_tprod {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (e : Equiv.Perm (Fin n)) (f : V →ₗ[ℚ] W) (x : Fin n → V) :
    permuteMap e f (tprod ℚ x) = tprod ℚ fun i => f (x (e.symm i)) :=
  (congrArg (reindex ℚ (fun _ => W) e) (map_tprod _ x)).trans (reindex_tprod e _)

/-- The tensor power `V ⊗ ⋯ ⊗ V` with the permutations of its factors. -/
def tensorPower : SingleObj G × Vect ⥤ Vect where
  obj p := ModuleCat.of ℚ (⨂[ℚ] _ : Fin n, p.2)
  map f := ModuleCat.ofHom (permuteMap (ρ f.1) f.2.hom)
  map_id p := ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext fun x => by
    refine (permuteMap_tprod _ _ x).trans ?_
    rw [show ρ (𝟙 p : p ⟶ p).1 = 1 from map_one ρ]
    rfl))
  map_comp f g := ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext fun x => by
    refine (permuteMap_tprod _ _ x).trans ?_
    rw [show ρ (f ≫ g).1 = ρ g.1 * ρ f.1 from map_mul ρ _ _]
    exact ((congrArg (permuteMap _ _) (permuteMap_tprod _ _ x)).trans
      (permuteMap_tprod _ _ _)).symm))

/-- Every place goes to the one point under the fold map. -/
def foldPlaces (n : ℕ) : Fin n ≃ Over (FinPtd.fold.{1} n) 0 :=
  (Equiv.subtypeUnivEquiv fun _ => rfl).symm

/-- The tensor product of the members of a tuple `(V, …, V)`. -/
def tensorMembers (V : Vect) :
    MultilinearMap ℚ (fun _ : Over (FinPtd.fold.{1} n) 0 => V) (⨂[ℚ] _ : Fin n, V) :=
  (tprod ℚ).domDomCongr (foldPlaces n)

theorem bijective_lift_tensorMembers (V : Vect) :
    Function.Bijective (lift (tensorMembers (n := n) V)) := by
  have h : lift (tensorMembers (n := n) V) =
      (reindex ℚ (fun _ => (V : Type)) (foldPlaces n).symm).toLinearMap :=
    PiTensorProduct.ext (MultilinearMap.ext fun x =>
      (lift.tprod x).trans (reindex_tprod (R := ℚ) (foldPlaces n).symm x).symm)
  rw [h]
  exact LinearEquiv.bijective _

/-- The map from a tuple `(V, …, V)` to its tensor product commutes with the permutations. -/
def toTensorPower : copies ρ ⟶ tensorPower ρ ⋙ single where
  app p := ⟨FinPtd.fold.{1} n, fun
    | ⟨0, _⟩ => tensorMembers p.2⟩
  naturality _ _ f := hom_ext (funext fun _ => rfl) fun
    | ⟨0, _⟩, x => (permuteMap_tprod (ρ f.1) f.2.hom fun i => x ⟨i, rfl⟩).symm

theorem isUniversal_toTensorPower (p : SingleObj G × Vect) :
    ((toTensorPower ρ).app p).IsUniversal
  | ⟨0, _⟩ => bijective_lift_tensorMembers p.2

end ComplementaryLemmas.EquivariantNorm
