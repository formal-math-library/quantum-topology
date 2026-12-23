import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentGeneration
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality

/-!
# Coherence is read on a finite cover by charts

Vanishing and finite generation of homology in one degree are read on a cover by charts, so a
sheaf is coherent as soon as it is coherent at finitely many charts that cover.  Hence compact
sheaves are coherent if they are so at the members of a cover: the hypotheses `hloc` and `hbound`
of `CoherentGeneration` need only pushforwards from the members.

## Main results

* `DerivedGeometry.Prestack.mem_coherentObjects_of_charts`.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **A sheaf coherent at finitely many charts that cover is coherent.** -/
theorem mem_coherentObjects_of_charts (hT : InfinityCat.IsEquivalence (toAnimated k))
    {ι : Type w} [Finite ι] {c : ι → AffineChart Y}
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1.1 x))
    (hbasic : ∀ (y : AffineChart Y) (a : y.algebra.1.zeroCycles),
      ∃ (z : AffineChart Y) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
            (y.piZeroEquiv (CommDGAlgCat.toZeroHomology _ a))))
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ i a, ((valueTuple Y F (c i).1).obj a).toDGModule.IsCoherent) :
    F ∈ coherentObjects Y := by
  choose lo hi hlh using fun (q : Σ i, Fin (valueTuple Y F (c i).1).index.card) => (h q.1 q.2).1
  obtain ⟨b, hb⟩ := Finite.exists_ge lo
  obtain ⟨d, hd⟩ := Finite.exists_le hi
  have hvan : ∀ (y : AffineChart Y) (n : ℤ), n < b ∨ d < n →
      ∀ a, ((valueTuple Y F y.1).obj a).toDGModule.HomologyVanishes n := fun y n hn =>
    homologyVanishes_of_charts hT hcov hbasic F n (fun i a => hlh ⟨i, a⟩ n (by
      have := hb ⟨i, a⟩; have := hd ⟨i, a⟩; omega)) y
  exact ⟨⟨b, d, fun p hp a n hn => hvan ⟨p, hp⟩ n hn a⟩, fun p hp a n =>
    hasFiniteHomology_of_charts hT hcov hbasic F n (fun i a' => (h i a').2 n) ⟨p, hp⟩ a⟩

end DerivedGeometry.Prestack

end
