/-
Coherent sheaves on a derived scheme are those whose modules at one affine cover are coherent.
-/
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentOfCover
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Coherent sheaves by their modules on a cover

A quasi-coherent sheaf on a derived scheme with a finite affine cover is coherent exactly when its
module at each member of the cover has homology in finitely many degrees, finitely generated in
each.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.1.1.

* `DerivedGeometry.Prestack.mem_coherentObjects_iff_of_charts`.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **Coherence is read on one affine cover.**  Over a field of characteristic zero let finitely
many affine charts of `Y` cover it, that is, let every point over a field lie in one of them.  A
quasi-coherent sheaf on `Y` is coherent if and only if its modules at these charts are coherent:
bounded with finitely generated homology. -/
theorem mem_coherentObjects_iff_of_charts {ι : Type w} [Finite ι] {c : ι → AffineChart Y}
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1.1 x)) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    F ∈ coherentObjects Y ↔
      ∀ i a, ((valueTuple Y F (c i).1).obj a).toDGModule.IsCoherent :=
  ⟨fun ⟨⟨b, d, h⟩, h'⟩ i a => ⟨⟨b, d, h _ (c i).2 a⟩, h' _ (c i).2 a⟩,
    mem_coherentObjects_of_charts (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hcov
      (exists_basicOpen (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k))⟩

end DerivedGeometry.Prestack
