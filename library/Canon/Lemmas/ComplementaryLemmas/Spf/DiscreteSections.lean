import Canon.Lemmas.AdicSpace.DiscreteRing
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# Sections over the rational subsets of the adic spectrum of a discrete ring

For a Huber pair on a discrete ring `A` the ring of sections of the structure presheaf over a
rational subset `U(T/s)` is `A⟨T/s⟩`, the ring `A[1/s]` with the discrete topology.
-/

noncomputable section

open TopologicalSpace Spa Spa.DiscreteRing

universe u

namespace ComplementaryLemmas

variable {A : Type u} [CommRing A] [TopologicalSpace A] (P : HuberPair A)

/-- The component in `A⟨T/s⟩` of a section over a set that contains `U(T/s)`. -/
def componentAt (p : RationalPresentation A) {W : Set (Spa P)}
    (h : rationalOpen P p.T p.s ⊆ W) : structureSections P W →+* p.CompletedRing :=
  (Pi.evalRingHom (fun q : {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ W} =>
    q.1.CompletedRing) ⟨p, h⟩).comp (structureSections P W).subtype

/-- The component of a section depends continuously on it. -/
theorem continuous_componentAt (p : RationalPresentation A) {W : Set (Spa P)}
    (h : rationalOpen P p.T p.s ⊆ W) : Continuous (componentAt P p h) :=
  (continuous_apply _).comp continuous_subtype_val

variable [DiscreteTopology A]

/-- For a discrete ring, `𝒪(U(T/s)) = A⟨T/s⟩`. -/
theorem bijective_componentAt (p : RationalPresentation A) {W : Set (Spa P)}
    (h : rationalOpen P p.T p.s = W) : Function.Bijective (componentAt P p h.le) := by
  subst h
  refine ⟨fun f g hfg => Subtype.ext (funext fun q => ?_), fun z => ?_⟩
  · have hf := res_component P f ⟨p, subset_rfl⟩ q q.2
    have hg := res_component P g ⟨p, subset_rfl⟩ q q.2
    have e : f.1 ⟨p, subset_rfl⟩ = g.1 ⟨p, subset_rfl⟩ := hfg
    rw [e, hg] at hf
    exact ((toSpec q.1).injective hf).symm
  · refine ⟨⟨fun q => refine' P q.2 z, fun q r h φ _ hφ => ?_⟩, ?_⟩
    · have : φ.comp (refine' P q.2) = refine' P r.2 := hom_ext p (by
        rw [RingHom.comp_assoc, refine'_comp, refine'_comp, hφ])
      exact RingHom.congr_fun this z
    · have : refine' P (p := p) (q := p) subset_rfl = RingHom.id _ := hom_ext p (by
        rw [refine'_comp, RingHom.id_comp])
      exact RingHom.congr_fun this z

/-- The presentation `({1}, f)` of the rational subset `{|f(v)| ≥ 1}`. -/
def unitPresentation (f : A) : RationalPresentation A :=
  ⟨{1}, f, isOpen_discrete _⟩

/-- For a discrete ring, every global function on `Spa(A, A⁺)` is an element of `A`. -/
theorem surjective_toStructureSections {W : Set (Spa P)} (hW : W = Set.univ) :
    Function.Surjective (toStructureSections P W) := by
  have h : rationalOpen P (unitPresentation (1 : A)).T (unitPresentation (1 : A)).s = W := by
    rw [hW]
    refine Set.eq_univ_of_forall fun v => ⟨fun t ht => ?_, v.1.not_vle_one_zero⟩
    rw [Finset.mem_singleton.1 ht]
    exact (v.1.vle_total 1 1).elim id id
  have hs : Function.Surjective (algebraMap A (Localization.Away (1 : A))) := fun z => by
    let e := IsLocalization.atUnit A (Localization.Away (1 : A)) 1 isUnit_one
    exact ⟨e.symm z, (e.commutes _).symm.trans (e.apply_symm_apply z)⟩
  intro f
  obtain ⟨a, ha⟩ := hs (ofCompleted (unitPresentation (1 : A)) (componentAt P _ h.le f))
  refine ⟨a, (bijective_componentAt P _ h).1 ?_⟩
  exact (congrArg (fun z : (unitPresentation (1 : A)).AwayRing =>
    (z : (unitPresentation (1 : A)).CompletedRing)) ha).trans (coe_ofCompleted _ _)

end ComplementaryLemmas
