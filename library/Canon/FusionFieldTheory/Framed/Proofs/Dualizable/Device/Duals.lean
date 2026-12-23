import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Arrows

/-!
# Duals in the part on a closed set of 1-morphisms

A part is faithful on the homotopy categories of truncations, so an exact pairing of two of its
objects, whose evaluation and coevaluation are built from isomorphisms and members of the set, is
one in the part. So the part has duals for objects when these pairings exist.

## Main results

* `FusionFieldTheory.Dualizable.admitsAdjoints_deloopingSpace_part`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace (objMap)
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FusionFieldTheory.Dualizable

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}

/-- A part is injective on the objects of the homotopy categories of truncations. -/
theorem injective_obj_truncMap (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) :
    Function.Injective (hoCat.map ((truncMap ι).app (1 : ℕ))).obj := by
  intro p q h
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  rw [hoCat.map_obj_mk, hoCat.map_obj_mk] at h
  exact congrArg hoCat.mk ((hι _ _).injective _ (hoCat.mk_bijective.1 h))

variable (hA : IsSymmetricMonoidalComplete A) {F G : Set (EdgeClasses A)} (hF : IsClosedEdges F)
  (hD : IsSymmetricMonoidalComplete D)
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)

include hA hF hD hι in
/-- The part has duals for objects when its objects have duals among them with evaluation and
coevaluation built from isomorphisms and members of the set. -/
theorem admitsAdjoints_deloopingSpace_part (hG : G ⊆ F)
    (m : MonoidalCategory (hoCat ((truncOne A).obj (1 : ℕ))))
    (s : SymmetricCategory (hoCat ((truncOne A).obj (1 : ℕ))))
    (hI : Nonempty (InducedComparisons (truncOne A)))
    (h0 : ∀ p : hoCat ((truncOne A).obj (1 : ℕ)), idClass (objClass p) ∈ F →
      ∃ (q : hoCat ((truncOne A).obj (1 : ℕ))) (_ : idClass (objClass q) ∈ F)
        (e : ExactPairing p q),
        IsBuilt hA G e.coevaluation' ∧ IsBuilt hA G e.evaluation') :
    AdmitsAdjoints 1 (deloopingSpace D) := by
  have hT := (isSymmetricMonoidalComplete_truncOne hD).1
  let _ := (hoSymmMonoidal hT).1
  let _ := (hoSymmMonoidal hT).2
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map (m' := m) (s' := s)
    (hoSymmMonoidal_nonempty_comparisons hT) hT hI (truncMap ι)
  let Φ := hoCat.map ((truncMap ι).app (1 : ℕ))
  let _ : Φ.Monoidal := b.toMonoidal
  have : Φ.Faithful := faithful_map_truncMap hA hD hι
  have hinj := injective_obj_truncMap (fun m K => (hι m K).1)
  have lift : ∀ {c c' : hoCat ((truncOne D).obj (1 : ℕ))} {f : Φ.obj c ⟶ Φ.obj c'},
      IsBuilt hA G f → ∃ f' : c ⟶ c', Φ.map f' = f := by
    intro c c' f hf
    obtain ⟨c'', h, f', hf'⟩ := exists_map_eq_of_isBuilt hA hF hD hι hG hf c rfl
    obtain rfl : c'' = c' := hinj h
    exact ⟨f', hf'.trans (by simp)⟩
  have hall : ∀ x, IsDualizable hT x := fun x => by
    obtain ⟨q, hq, e, hcoev, hev⟩ := h0 (Φ.obj (hoCat.mk x)) (idClass_objClass_mem hι _)
    obtain ⟨z, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨d', rfl⟩ := exists_obj_eq hF hι hq
    have p : ExactPairing (Φ.obj (hoCat.mk x)) (Φ.obj (hoCat.mk d')) := e
    obtain ⟨coev, hc⟩ := lift (c := 𝟙_ _) (c' := hoCat.mk x ⊗ hoCat.mk d')
      (f := η Φ ≫ e.coevaluation' ≫ μ Φ (hoCat.mk x) (hoCat.mk d'))
      ((IsBuilt.iso (Functor.Monoidal.εIso Φ).symm).comp
        (hcoev.comp (IsBuilt.iso (Functor.Monoidal.μIso Φ _ _))))
    obtain ⟨ev, he⟩ := lift (c := hoCat.mk d' ⊗ hoCat.mk x) (c' := 𝟙_ _)
      (f := δ Φ (hoCat.mk d') (hoCat.mk x) ≫ e.evaluation' ≫ ε Φ)
      ((IsBuilt.iso (Functor.Monoidal.μIso Φ _ _).symm).comp
        (hev.comp (IsBuilt.iso (Functor.Monoidal.εIso Φ))))
    let _ : ExactPairing (Φ.obj (hoCat.mk x)) (Φ.obj (hoCat.mk d')) := e
    exact ⟨{ rightDual := hoCat.mk d', exact := ExactPairing.ofFaithful Φ ev coev he hc }⟩
  have h := ((hasDuals_iff_forall_isDualizable hT).2 hall).1
  unfold AdmitsAdjoints at h ⊢
  rwa [cells_one_truncOne] at h

end FusionFieldTheory.Dualizable
