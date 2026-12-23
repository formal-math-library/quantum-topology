import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CechFiniteness
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CoherenceReduction

/-!
# Pushforward along a proper map preserves coherence

Along a proper map of derived schemes almost of finite type pushforward of quasi-coherent sheaves
carries coherent sheaves to coherent ones (Gaitsgory–Rozenblyum, *A study in derived algebraic
geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.forall_mem_coherentObjects_pushforward`: coherence of pushforwards.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **Pushforward along a proper map preserves coherence.** -/
theorem forall_mem_coherentObjects_pushforward :
    ∀ (X Y : Prestack k) (f : X ⟶ Y), IsSchemeAlmostFiniteType X →
      IsSchemeAlmostFiniteType Y → IsProperMap f.hom → ∀ hX hY
      (fqc : (⟨(QCoh X : SSet.{u + 1}), hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨(QCoh Y : SSet.{u + 1}), hY⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) fqc) →
        ∀ x ∈ coherentObjects X, fqc.hom.app _ x ∈ coherentObjects Y :=
  fun _ _ f hX hY hf _ _ fqc hadj =>
    forall_mem_coherentObjects_pushforward_of_finite_complex f hX hY fqc hadj
      fun _ hF _ _ _ hP hcov D _ hQ hD G ε _ hR q =>
        finite_homology_complex_system f hY hf hP hcov D hQ hD hR G ε hF q

end DerivedGeometry.Prestack

end
