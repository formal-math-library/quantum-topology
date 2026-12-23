import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyUnion
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Gluing classes with values in an abelian group

Two open sets that meet in a path connected set: homomorphisms to an abelian group on the first
homology of each, equal on the intersection, come from exactly one on the union.  The
compatibility is tested with the characters of the group, whose values lie in a divisible group.

## Main results

* `SpinModular.existsUnique_hom_union`
-/

noncomputable section

open Set

namespace SpinModular

open Canon

variable {X : Type} [TopologicalSpace X] {A B C : Set X} {G : Type*} [AddCommGroup G]

/-- Gluing classes with values in any abelian group across two open sets with path connected
intersection. -/
theorem existsUnique_hom_union (hA : IsOpen A) (hB : IsOpen B) (hC : A ∪ B = C)
    (hconn : IsPathConnected (A ∩ B))
    (u : singularHomology 1 A →+ G) (v : singularHomology 1 B →+ G)
    (h : restrictHom inter_subset_left u = restrictHom inter_subset_right v) :
    ∃! w : singularHomology 1 C →+ G,
      restrictHom (hC ▸ subset_union_left) w = u ∧ restrictHom (hC ▸ subset_union_right) w = v := by
  subst hC
  set U : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  set V : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
  have hU : IsOpen U := hA.preimage continuous_subtype_val
  have hV : IsOpen V := hB.preimage continuous_subtype_val
  have hcov : U ∪ V = univ := eq_univ_of_forall fun p => p.2
  let fA : C(U, A) := ⟨fun p => ⟨p.1.1, p.2⟩, by fun_prop⟩
  let fB : C(V, B) := ⟨fun p => ⟨p.1.1, p.2⟩, by fun_prop⟩
  let gA : C(A, U) := ⟨fun p => ⟨⟨p.1, Or.inl p.2⟩, p.2⟩, by fun_prop⟩
  let gB : C(B, V) := ⟨fun p => ⟨⟨p.1, Or.inr p.2⟩, p.2⟩, by fun_prop⟩
  have hUV : PathConnectedSpace ↥(U ∩ V) := by
    have := isPathConnected_iff_pathConnectedSpace.1 hconn
    exact (show Function.Surjective (fun p : ↥(A ∩ B) =>
      (⟨⟨p.1, Or.inl p.2.1⟩, p.2⟩ : ↥(U ∩ V))) from fun q => ⟨⟨q.1.1, q.2⟩, rfl⟩).pathConnectedSpace
        (by fun_prop)
  have huv : ∀ x : singularHomology 1 ↥(U ∩ V),
      u (singularHomologyMap 1 fA (singularHomologyMap 1
        (ContinuousMap.inclusion inter_subset_left) x)) =
      v (singularHomologyMap 1 fB (singularHomologyMap 1
        (ContinuousMap.inclusion inter_subset_right) x)) := fun x => by
    let j : C(↥(U ∩ V), ↥(A ∩ B)) := ⟨fun p => ⟨p.1.1, p.2⟩, by fun_prop⟩
    have := DFunLike.congr_fun h (singularHomologyMap 1 j x)
    simp only [restrictHom, AddMonoidHom.comp_apply, ← singularHomologyMap_comp] at this ⊢
    exact this
  let Φ : singularHomology 1 U × singularHomology 1 V →+ singularHomology 1 ↥(A ∪ B) :=
    (singularHomologyMap 1 (subtypeInclusion U)).coprod
      (singularHomologyMap 1 (subtypeInclusion V))
  let Ψ : singularHomology 1 U × singularHomology 1 V →+ G :=
    (u.comp (singularHomologyMap 1 fA)).coprod (v.comp (singularHomologyMap 1 fB))
  have hker : ∀ p, Φ p = 0 → Ψ p = 0 := fun p hp => by
    by_contra hne
    obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
    let χ' : G →+ AddCircle (1 : ℚ) := χ
    obtain ⟨w, hw1, hw2⟩ := exists_singularHomology_hom_extension hU hV hcov
      (χ'.comp (u.comp (singularHomologyMap 1 fA))) (χ'.comp (v.comp (singularHomologyMap 1 fB)))
      fun x => congrArg χ' (huv x)
    have e : w (Φ p) = χ' (Ψ p) := by
      simp [Φ, Ψ, hw1, hw2]
    exact hχ (show χ' (Ψ p) = 0 by rw [← e, hp, map_zero])
  have hsurj : Function.Surjective Φ := fun x => by
    obtain ⟨x, rfl⟩ := (reducedHomologyEquiv _ 0).surjective x
    have hd := reducedHomology_zero_eq_zero (connectingMap hU hV hcov 0 x)
    obtain ⟨a, b, rfl⟩ := exists_eq_add_of_connectingMap_eq_zero hU hV hcov hd
    exact ⟨(reducedHomologyEquiv _ 0 a, reducedHomologyEquiv _ 0 b), by
      simp [Φ, reducedHomologyEquiv_naturality]⟩
  let w := Φ.liftOfSurjective hsurj ⟨Ψ, fun p hp => hker p hp⟩
  have hw : ∀ p, w (Φ p) = Ψ p := fun p =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨Ψ, _⟩ p
  refine ⟨w, ⟨AddMonoidHom.ext fun a => ?_, AddMonoidHom.ext fun b => ?_⟩, fun w' hw' => ?_⟩
  · have := hw (singularHomologyMap 1 gA a, 0)
    simp only [Φ, Ψ, AddMonoidHom.coprod_apply, map_zero, add_zero, AddMonoidHom.comp_apply,
      ← singularHomologyMap_comp] at this
    rw [show fA.comp gA = ContinuousMap.id _ from rfl, singularHomologyMap_id] at this
    exact this
  · have := hw (0, singularHomologyMap 1 gB b)
    simp only [Φ, Ψ, AddMonoidHom.coprod_apply, map_zero, zero_add, AddMonoidHom.comp_apply,
      ← singularHomologyMap_comp] at this
    rw [show fB.comp gB = ContinuousMap.id _ from rfl, singularHomologyMap_id] at this
    exact this
  · refine AddMonoidHom.ext fun y => ?_
    obtain ⟨p, rfl⟩ := hsurj y
    obtain ⟨x, z⟩ := p
    rw [hw]
    have e1 := DFunLike.congr_fun hw'.1 (singularHomologyMap 1 fA x)
    have e2 := DFunLike.congr_fun hw'.2 (singularHomologyMap 1 fB z)
    simp only [restrictHom, AddMonoidHom.comp_apply, ← singularHomologyMap_comp] at e1 e2
    simp only [Φ, Ψ, AddMonoidHom.coprod_apply, AddMonoidHom.comp_apply, map_add]
    rw [← e1, ← e2]
    rfl

end SpinModular

end
