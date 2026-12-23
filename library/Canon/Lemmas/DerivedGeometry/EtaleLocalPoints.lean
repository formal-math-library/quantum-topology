import Canon.Lemmas.DerivedGeometry.Sieves.RelativeStacks
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Étale local sets of points

Let a set of points of a prestack be closed under maps and contain every point étale locally.  Then
a map from the prestack of these points to a derived stack extends, uniquely up to equivalence, to
all points.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, chapter 2, 2.3.

## Main results

* `DerivedGeometry.IsEtaleCover.restricts_of_le`: descent along sieves that contain a covering one.
* `DerivedGeometry.isLocalAlong_fullSubcomplex_of_etale`: derived stacks and étale local points.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat
open SSet hiding fullSubcomplex
open InfinityCat.LeftLocalization hiding edgeClass

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {V : Over (animatedAlgebras k)}

/-- Derived stacks descend along the sieves that contain a covering sieve. -/
theorem IsEtaleCover.restricts_of_le (hV : IsDerivedStack V) {b : (animatedAlgebras k) _⦋0⦌}
    {R : (slice b).Subcomplex} (hR : IsEtaleCover b R) {Q : Set ((slice b) _⦋0⦌)}
    (hQ : ∀ {a c : (slice b) _⦋0⦌}, SSet.Edge a c → a ∈ Q → c ∈ Q)
    (h : R ≤ fullSubcomplex (slice b) Q) :
    Restricts (subι (sliceEnd b) (fullSubcomplex (slice b) Q)) V := by
  have := animatedAlgebras.quasicategory k
  have hE := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  refine Restricts.of_comp_fst hV.1 (Restricts.of_arrowIso (preimageIso (sliceEnd b) h)
    (restricts_of_slices (leftHornInclusions.rlp.comp_mem _ _
      (leftFibrations_fullSubcomplex_ι _ hQ) (leftFibrations_sliceEnd b)) _ hV.1 fun z ↦ ?_))
    (hR.restricts hE hV)
  obtain ⟨R₀, h₀, h₁⟩ := hR.exists_baseChange hE z.1
  refine ⟨R₀, ?_, h₀.restricts hE hV⟩
  let ι := (fullSubcomplex (slice b) Q).ι
  have hz : sliceMap (ι ≫ sliceEnd b) z = sliceMap ι z ≫ sliceMap (sliceEnd b) z.1 := by
    have h₁ : sliceMap ι z ≫ pullback.snd _ _ = pullback.snd _ _ ≫ _ := pullback.lift_snd _ _ _
    have h₂ : sliceMap (sliceEnd b) z.1 ≫ pullback.snd _ _ = pullback.snd _ _ ≫ _ :=
      pullback.lift_snd _ _ _
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
    exact (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) h₁.symm)).trans ((Category.assoc _ _ _).trans
        (congrArg (sliceMap ι z ≫ ·) h₂.symm)))
  exact (congrArg R₀.preimage hz).trans ((congrArg (Subcomplex.preimage · (sliceMap ι z)) h₁).trans
    (congrArg R.preimage (sliceMap_sliceEnd ι z)))

/-- **Étale local points.** Derived stacks do not see the difference between a prestack and a set
of its points, closed under maps, that contains every point étale locally. -/
theorem isLocalAlong_fullSubcomplex_of_etale (hV : IsDerivedStack V) {X : SSet.{u + 1}}
    {p : X ⟶ animatedAlgebras k} (hp : leftFibrations p) {P : Set (X _⦋0⦌)}
    (hP : ∀ {x y : X _⦋0⦌}, SSet.Edge x y → x ∈ P → y ∈ P)
    (h : ∀ x, ∃ y ∈ P, ∃ e : SSet.Edge x y, animatedAlgebras.IsEtale (p.app _ e.edge) ∧
      animatedAlgebras.IsFaithfullyFlat (p.app _ e.edge)) :
    IsLocalAlong (subι p (fullSubcomplex X P)) V := by
  have := animatedAlgebras.quasicategory k
  refine isLocalAlong_of_restricts hV.1 (restricts_of_slices hp _ hV.1 fun x ↦ ?_)
  obtain ⟨y, hy, e, he, he'⟩ := h x
  obtain ⟨a, rfl, ha⟩ := exists_sliceEdge_eq e
  have hap := (congrArg (p.app _) ha).symm.trans (map_sliceEdge_edge p x a)
  rw [hap] at he he'
  let Q : Set ((slice (p.app _ x)) _⦋0⦌) := {b | ∃ c : (slice x) _⦋0⦌,
    Nonempty (SSet.Edge ((sliceMap p x).app _ c) b) ∧ (sliceEnd x).app _ c ∈ P}
  refine ⟨fullSubcomplex _ Q, preimage_fullSubcomplex_eq _ _ fun c ↦ ⟨?_, fun hc ↦
    ⟨c, ⟨SSet.Edge.id _⟩, hc⟩⟩, IsEtaleCover.restricts_of_le hV (Or.inl ⟨_, he, he', rfl⟩) ?_ ?_⟩
  · rintro ⟨c', ⟨g⟩, hc'⟩
    obtain ⟨g'⟩ := nonempty_edge_of_sliceMap hp g
    exact hP (g'.map (sliceEnd x)) hc'
  · rintro b b' g ⟨c, ⟨g'⟩, hc⟩
    exact ⟨c, nonempty_edge_trans g' g, hc⟩
  · intro n b hb v
    obtain ⟨_, g⟩ := hb v
    exact ⟨a, g, hy⟩

end DerivedGeometry

end
