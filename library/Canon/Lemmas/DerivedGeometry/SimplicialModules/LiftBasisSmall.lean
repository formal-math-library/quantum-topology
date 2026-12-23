import Canon.Lemmas.DerivedGeometry.SimplicialModules.Binary
import Canon.Lemmas.DerivedGeometry.SimplicialModules.LiftBasis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Bases of lifts at positions with at most two preimages

A lift at one level has at a position without preimages the basis of one element, at a position
with one preimage the images of the generators there and at a position with two preimages the
products of the generators of the two.

## Main results

* `DerivedGeometry.ModuleTuple.exists_basis_of_fibre_eq_empty`, `…_singleton`, `…_pair`.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleTuple

variable {k : Type v} [CommRing k] {X Y : ModuleTuple.{u} k}
  (hX : ∀ a, ∃ P : SemifreeModule X.alg.obj, X.obj a = P.toDGModule) (ε : X ⟶ Y)
  (hε : IsLevelLift ε) {j : Fin Y.index.card}
include hX hε

/-- Over a position without preimages the value of a lift is a basis. -/
theorem exists_basis_of_fibre_eq_empty (h : fibre ε.indexHom j = ∅) :
    ∃ b : Module.Basis PUnit.{u + 1} Y.alg.obj.carrier (Y.obj j).carrier,
      ∀ x, b PUnit.unit = (ε.maps j).toFun x := by
  obtain ⟨A, n, M⟩ := X
  choose P hP using show ∀ a : Fin n.card, ∃ P : SemifreeModule A.obj, M a = P.toDGModule from hX
  obtain rfl : M = fun a => (P a).toDGModule := funext hP
  obtain ⟨b, hb⟩ := exists_basis_of_isLevelLift ε hε j
  have he : IsEmpty ↥(fibre ε.indexHom j) := ⟨fun a => Finset.notMem_empty a.1 (h ▸ a.2)⟩
  let σ : Gens P (fibre ε.indexHom j) ≃ PUnit.{u + 1} :=
    ⟨fun _ => PUnit.unit, fun _ => isEmptyElim, fun i => funext fun a => isEmptyElim a,
      fun _ => rfl⟩
  refine ⟨b.reindex σ, fun x => (b.reindex_apply σ _).trans ((hb _).trans ?_)⟩
  exact (ε.maps j).congr' fun a ha => isEmptyElim (⟨a, ha⟩ : ↥(fibre ε.indexHom j))

/-- Over a position with one preimage the images of the generators are a basis. -/
theorem exists_basis_of_fibre_eq_singleton {a : Fin X.index.card}
    (h : fibre ε.indexHom j = {a}) :
    ∃ (ι : Type u) (e : Module.Basis ι X.alg.obj.carrier (X.obj a).carrier)
      (b : Module.Basis ι Y.alg.obj.carrier (Y.obj j).carrier),
      ∀ i, b i = (ε.maps j).extend (h.symm ▸ Finset.mem_singleton_self a) (e i) := by
  obtain ⟨A, n, M⟩ := X
  choose P hP using show ∀ a : Fin n.card, ∃ P : SemifreeModule A.obj, M a = P.toDGModule from hX
  obtain rfl : M = fun a => (P a).toDGModule := funext hP
  obtain ⟨b, hb⟩ := exists_basis_of_isLevelLift ε hε j
  have hm : ∀ s : ↥(fibre ε.indexHom j), s.1 = a := fun s => Finset.mem_singleton.1 (h ▸ s.2)
  have ha : a ∈ fibre ε.indexHom j := h.symm ▸ Finset.mem_singleton_self a
  let σ : Gens P (fibre ε.indexHom j) ≃ (P a).basis :=
    { toFun := fun i => i ⟨a, ha⟩
      invFun := fun x s => (hm s).symm ▸ x
      left_inv := fun i => funext fun ⟨s, hs⟩ => by
        obtain rfl : s = a := hm ⟨s, hs⟩
        rfl
      right_inv := fun _ => rfl }
  refine ⟨(P a).basis, Finsupp.basisSingleOne, b.reindex σ, fun x => ?_⟩
  refine (b.reindex_apply σ _).trans ((hb _).trans ?_)
  rw [MultilinearMap.toFun_eq_extend ha h, genTuple_of_mem _ ha]
  refine congrArg _ ?_
  change Finsupp.single (σ (σ.symm x)) 1 = _
  rw [σ.apply_symm_apply]
  rfl

/-- Over a position with two preimages the products of the generators are a basis. -/
theorem exists_basis_of_fibre_eq_pair {a₁ a₂ : Fin X.index.card} (hlt : a₁ < a₂)
    (h : fibre ε.indexHom j = {a₁, a₂}) :
    ∃ (ι₁ ι₂ : Type u) (e₁ : Module.Basis ι₁ X.alg.obj.carrier (X.obj a₁).carrier)
      (e₂ : Module.Basis ι₂ X.alg.obj.carrier (X.obj a₂).carrier)
      (b : Module.Basis (ι₁ × ι₂) Y.alg.obj.carrier (Y.obj j).carrier),
      ∀ i, b i = (ε.maps j).extend₂ (h.symm ▸ Finset.mem_insert_self _ _)
        (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hlt.ne
          (e₁ i.1) (e₂ i.2) := by
  obtain ⟨A, n, M⟩ := X
  choose P hP using show ∀ a : Fin n.card, ∃ P : SemifreeModule A.obj, M a = P.toDGModule from hX
  obtain rfl : M = fun a => (P a).toDGModule := funext hP
  obtain ⟨b, hb⟩ := exists_basis_of_isLevelLift ε hε j
  have hm : ∀ s : ↥(fibre ε.indexHom j), s.1 = a₁ ∨ s.1 = a₂ := fun s => by
    simpa [h] using s.2
  have ha₁ : a₁ ∈ fibre ε.indexHom j := h.symm ▸ Finset.mem_insert_self _ _
  have ha₂ : a₂ ∈ fibre ε.indexHom j :=
    h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  classical
  let σ : Gens P (fibre ε.indexHom j) ≃ (P a₁).basis × (P a₂).basis :=
    { toFun := fun i => (i ⟨a₁, ha₁⟩, i ⟨a₂, ha₂⟩)
      invFun := fun x s => if e : s.1 = a₁ then e.symm ▸ x.1 else
        ((hm s).resolve_left e).symm ▸ x.2
      left_inv := fun i => funext fun ⟨s, hs⟩ => by
        rcases hm ⟨s, hs⟩ with e | e
        · obtain rfl : s = a₁ := e
          simp
        · obtain rfl : s = a₂ := e
          simp [hlt.ne']
      right_inv := fun x => Prod.ext (by simp) (by simp [hlt.ne']) }
  refine ⟨(P a₁).basis, (P a₂).basis, Finsupp.basisSingleOne, Finsupp.basisSingleOne,
    b.reindex σ, fun x => ?_⟩
  refine (b.reindex_apply σ _).trans ((hb _).trans ?_)
  rw [MultilinearMap.toFun_eq_extend₂ ha₁ ha₂ hlt.ne h, genTuple_of_mem _ ha₁,
    genTuple_of_mem _ ha₂]
  change (ε.maps j).extend₂ _ _ _ (Finsupp.single (σ (σ.symm x)).1 1)
    (Finsupp.single (σ (σ.symm x)).2 1) = _
  rw [σ.apply_symm_apply]
  rfl

end DerivedGeometry.ModuleTuple
