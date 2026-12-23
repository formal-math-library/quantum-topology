import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedMaps
import Canon.Lemmas.DerivedGeometry.Sieves.ConerveDetection
import Canon.Lemmas.DerivedGeometry.Sieves.ConerveExistence
import Canon.Lemmas.DerivedGeometry.Sieves.Cover

/-!
# Étale descent along covering sieves

The covering sieve of an étale faithfully flat arrow detects the lifts of its Čech conerves to a
left fibration, and derived stacks descend along it.

## Main results

* `DerivedGeometry.restricts_conerve_of_covers`: detection.
* `DerivedGeometry.HasEtaleDescent.restricts_sieve`: descent.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open InfinityCat.LeftLocalization hiding edgeClass

noncomputable section

namespace InfinityCat.LeftLocalization

variable {C : SSet.{u}}

/-- The identity gives the identity on arrows out of a point. -/
theorem sliceMap_id (x : C _⦋0⦌) : sliceMap (𝟙 C) x = 𝟙 (slice x) := by
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp [sliceMap]
    exact pullback.lift_snd _ _ _

/-- Arrows whose classes differ by an equivalence map to one another. -/
theorem nonempty_edges_of_comp [SSet.Quasicategory C] {a : C _⦋0⦌} {v v' : (slice a) _⦋0⦌}
    {q : SSet.Edge ((sliceEnd a).app _ v) ((sliceEnd a).app _ v')} (hq : IsInvertibleEdge q)
    (h : edgeClass (sliceEdge v) ≫ edgeClass q = edgeClass (sliceEdge v')) :
    Nonempty (SSet.Edge v v') ∧ Nonempty (SSet.Edge v' v) := by
  have : IsIso (edgeClass q) := (isInvertibleEdge_iff_isIso_class q).1 hq
  exact ⟨(nonempty_edge_slice_iff v v').2 ⟨_, h⟩,
    (nonempty_edge_slice_iff v' v).2 ⟨_, ((IsIso.eq_comp_inv _).2 h).symm⟩⟩

end InfinityCat.LeftLocalization

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **The covering sieves detect Čech conerves.** Local along the covering sieves at all points
of a left fibration over animated algebras is local along the lifts of Čech conerves of étale
faithfully flat maps. -/
theorem restricts_conerve_of_covers {S : Over (animatedAlgebras k)} (hS : leftFibrations S.hom)
    {A B : (animatedAlgebras k) _⦋0⦌} {f : SSet.Edge A B} (hf : animatedAlgebras.IsEtale f.edge)
    (hf' : animatedAlgebras.IsFaithfullyFlat f.edge)
    {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k}
    (hX : IsAugmentedCechConerve f X) (l : Over.mk X ⟶ S) {M : Over S.left}
    (hM : leftFibrations M.hom)
    (h : ∀ (s : S.left _⦋0⦌) (R : (slice (S.hom.app _ s)).Subcomplex), IsEtaleCover _ R →
      Restricts (subι (sliceEnd s) (R.preimage (sliceMap S.hom s))) M) :
    Restricts (Over.homMk cosimplicialInclusion rfl :
      Over.mk (cosimplicialInclusion ≫ l.left) ⟶ Over.mk l.left) M := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  obtain ⟨w, v, hw, hv, hM'⟩ := hX.exists_sieve hS l
  subst hw
  obtain ⟨v', hv', he⟩ := exists_sliceEdge_eq f
  have hcov : IsEtaleCover _ (sieve fun _ : Unit => v') :=
    Or.inl ⟨v', he.symm ▸ hf, he.symm ▸ hf', rfl⟩
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := hv v' he
  have hr := h w _ hcov
  rw [sieve_eq_of_edges (w := fun _ : Unit => (sliceMap S.hom w).app _ v)
    (fun _ => ⟨(), ⟨e'⟩⟩) (fun _ => ⟨(), ⟨e⟩⟩), preimage_sieve hS] at hr
  have : Mono (Over.homMk cosimplicialInclusion rfl :
      Over.mk (cosimplicialInclusion ≫ l.left) ⟶ Over.mk l.left).left := mono_cosimplicialInclusion
  exact (isLocalAlong_iff_restricts _ hM).1 ((hM' M hM).1 hr)

/-- **Descent along covering sieves of étale faithfully flat arrows.** A prestack with étale
descent restricts by a trivial fibration to the sieve of such an arrow. -/
theorem HasEtaleDescent.restricts_sieve [Algebra ℚ k]
    (hE : InfinityCat.IsEquivalence (toAnimated k)) {V : Over (animatedAlgebras k)}
    (hV : leftFibrations V.hom) (hd : HasEtaleDescent V) {b : (animatedAlgebras k) _⦋0⦌}
    (v : (slice b) _⦋0⦌) (hv : animatedAlgebras.IsEtale (sliceEdge v).edge)
    (hv' : animatedAlgebras.IsFaithfullyFlat (sliceEdge v).edge) :
    Restricts (subι (sliceEnd b) (sieve fun _ : Unit => v)) V := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨c, e, q, X, hq, hqe, hX⟩ := exists_isAugmentedCechConerve hE (sliceEdge v)
  have hid : edgeClass (SSet.Edge.id b) ≫ edgeClass (sliceEdge v) ≫ edgeClass q = edgeClass e := by
    rw [hqe]
    exact (congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.id_comp _)
  have hC : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.rlp _
  obtain ⟨w, v₁, hw, hv₁, hM⟩ := hX.exists_sieve hC
    (Over.homMk X (Category.comp_id X) : Over.mk X ⟶ Over.mk (𝟙 _))
  subst hw
  obtain ⟨v₂, hv₂, he₂⟩ := exists_sliceEdge_eq e
  subst hv₂
  obtain rfl : e = sliceEdge v₂ := SSet.Edge.ext he₂.symm
  obtain ⟨⟨g⟩, ⟨g'⟩⟩ := hv₁ v₂ rfl
  obtain ⟨⟨i⟩, ⟨i'⟩⟩ := LeftLocalization.nonempty_edges_of_comp hq hqe
  have e₁ : (sliceMap (𝟙 (animatedAlgebras k : SSet.{u + 1})) w).app _ v₁ = v₁ := by
    rw [LeftLocalization.sliceMap_id]
    rfl
  have hs : sieve (fun _ : Unit => v) = sieve fun _ : Unit => v₁ :=
    (sieve_eq_of_edges (fun _ => ⟨(), ⟨i'⟩⟩) fun _ => ⟨(), ⟨i⟩⟩).trans
      (sieve_eq_of_edges (fun _ => ⟨(), ⟨g'.ofEq e₁ rfl⟩⟩) fun _ => ⟨(), ⟨g.ofEq rfl e₁⟩⟩)
  rw [hs]
  refine (hM (Over.mk V.hom) hV).2 ?_
  exact hd _ _ _ (hv.of_homMk_eq (isInvertibleEdge_id _) hq hid.symm)
    (hv'.of_homMk_eq (isInvertibleEdge_id _) hq hid.symm) X hX

end DerivedGeometry

end
