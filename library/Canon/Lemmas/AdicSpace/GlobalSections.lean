import Canon.Lemmas.AdicSpace.StalkGerm
import Canon.Lemmas.HuberRing.RationalCompletion
import Canon.Lemmas.HuberRing.RationalLocalizationTopology
import Canon.Lemmas.HuberRing.Transport

/-!
# Global sections of the structure presheaf of a complete Huber pair

If the map `A → A⟨{1}/1⟩` is an isomorphism of topological rings, the map `A → 𝒪_X(X)` to the
global sections of the structure presheaf of `X = Spa(A, A⁺)` is bijective and open; this holds
for every complete separated Huber ring `A`.
-/

open StalkValuation

universe u

namespace Spa

section General

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- If `A → A⟨{1}/1⟩` is an isomorphism of topological rings, a global section of the structure
presheaf is determined by its component at the presentation `({1}, 1)`, and the map
`A → 𝒪_X(X)` is bijective and open. -/
theorem bijective_toStructureSections_univ_of_ringEquiv (P : HuberPair A)
    (e : A ≃+* (topPresentation (A := A)).CompletedRing) (he : Continuous e.symm)
    (hc : ∀ a, e a = (topPresentation (A := A)).toCompletedRing a) :
    Function.Bijective (toStructureSections P (Set.univ : Set (Spa P))) ∧
      IsOpenMap (toStructureSections P (Set.univ : Set (Spa P))) := by
  have h₀ : rationalOpen P (topPresentation (A := A)).T (topPresentation (A := A)).s ⊆
      (Set.univ : Set (Spa P)) := fun _ _ => trivial
  let p₀ : {p : RationalPresentation A // rationalOpen P p.T p.s ⊆ (Set.univ : Set (Spa P))} :=
    ⟨topPresentation, h₀⟩
  let g : structureSections P (Set.univ : Set (Spa P)) → A := fun f => e.symm (f.1 p₀)
  have hg : Continuous g :=
    he.comp ((continuous_apply p₀).comp continuous_subtype_val)
  have hleft : Function.LeftInverse g (toStructureSections P (Set.univ : Set (Spa P))) := by
    intro a
    change e.symm ((topPresentation (A := A)).toCompletedRing a) = a
    rw [← hc a, e.symm_apply_apply]
  have hright : Function.RightInverse g (toStructureSections P (Set.univ : Set (Spa P))) := by
    intro f
    refine Subtype.ext (funext fun q => ?_)
    let φ : (topPresentation (A := A)).CompletedRing →+* q.1.CompletedRing :=
      q.1.toCompletedRing.comp e.symm.toRingHom
    have hφ : Continuous φ := q.1.continuous_toCompletedRing.comp he
    have hφc : φ.comp (topPresentation (A := A)).toCompletedRing = q.1.toCompletedRing := by
      refine RingHom.ext fun a => ?_
      change q.1.toCompletedRing (e.symm ((topPresentation (A := A)).toCompletedRing a)) = _
      rw [← hc a, e.symm_apply_apply]
    exact f.2 p₀ q (fun x _ => mem_rationalOpen_top x) φ hφ hφc
  exact ⟨⟨hleft.injective, hright.surjective⟩,
    IsOpenMap.of_inverse hg hright hleft⟩

end General

section Complete

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [T0Space A]

/-- For a Huber pair on a complete separated ring `A`, the map `A → 𝒪_X(X)` to the global
sections of the structure presheaf of `X = Spa(A, A⁺)` is bijective and open. -/
theorem bijective_toStructureSections_univ (P : HuberPair A) :
    Function.Bijective (toStructureSections P (Set.univ : Set (Spa P))) ∧
      IsOpenMap (toStructureSections P (Set.univ : Set (Spa P))) := by
  have := P.isHuberRing.toIsTopologicalRing
  obtain ⟨e, -, he', hc⟩ := exists_ringEquiv_rationalCompletion ({1} : Finset A)
    (s := 1) isUnit_one
    (rationalLocalizationTopology_eq_unitRingTopology
      (fun _ hU => P.isHuberRing.exists_addSubgroup_subset hU) {1} (mul_one 1) fun t ht => by
        rw [Finset.mem_singleton.1 ht, mul_one]
        exact isPowerBounded_one)
  exact bijective_toStructureSections_univ_of_ringEquiv P e he' hc

end Complete

end Spa
