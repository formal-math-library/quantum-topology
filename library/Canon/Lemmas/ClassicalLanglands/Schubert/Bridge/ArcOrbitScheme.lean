/-
An orbit of arcs as an open smooth subscheme of its reduced closure.
-/
import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.Irreducible
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitScheme

/-!
# Schubert varieties from a projective piece of the affine Grassmannian

Let an orbit of arcs lie in a closed subfunctor of `LG/L⁺G` that is a projective scheme.  Then its
reduced closure is a projective scheme; if the orbit is open in its closure it is an open
subscheme, and for a connected smooth group in characteristic zero it is smooth of relative
dimension its dimension.

## Main results

* `HopfAlgebra.BorelTorus.exists_translation_arcOrbit`: arcs move a point of an orbit to any other.
* `HopfAlgebra.BorelTorus.exists_schubertVariety`: the scheme and the open subscheme.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- Automorphisms of `LG/L⁺G` that preserve an orbit of arcs act transitively on it. -/
theorem exists_translation_arcOrbit (l : X →+ ℤ) :
    ∀ p ∈ P.arcOrbit l, ∀ q ∈ P.arcOrbit l, ∃ a : loopQuotient k H ≅ loopQuotient k H,
      (∀ r, a.hom.app (CommAlgCat.of k k) r ∈ P.arcOrbit l ↔ r ∈ P.arcOrbit l) ∧
        a.hom.app (CommAlgCat.of k k) p = q := by
  rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
  obtain ⟨a, ha⟩ := exists_loopQuotient_translation k H
    (ArcGroup.toLoopGroup k H k (g' * g⁻¹))
  have ha' : ∀ x : LoopGroup k H k,
      a.hom.app (CommAlgCat.of k k) (loopQuotientPoint k H (CommAlgCat.of k k) x) =
        loopQuotientPoint k H (CommAlgCat.of k k)
          (ArcGroup.toLoopGroup k H k (g' * g⁻¹) * x) := fun x => by
    have h := ha (CommAlgCat.of k k) x
    rwa [constantLoop_self] at h
  have hfwd : ∀ c, a.hom.app (CommAlgCat.of k k) (loopQuotientPoint k H (CommAlgCat.of k k)
      (ArcGroup.toLoopGroup k H k c * P.loopPoint l)) = loopQuotientPoint k H (CommAlgCat.of k k)
      (ArcGroup.toLoopGroup k H k (g' * g⁻¹ * c) * P.loopPoint l) := fun c => by
    rw [ha', ← mul_assoc, ← map_mul]
  refine ⟨a, fun r => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, hc⟩
    refine ⟨(g' * g⁻¹)⁻¹ * c, ?_⟩
    refine ((isIso_iff_bijective _).1 (inferInstance :
      IsIso (a.hom.app (CommAlgCat.of k k)))).1 ((hfwd _).trans ?_)
    rw [mul_inv_cancel_left]
    exact hc
  · rintro ⟨c, rfl⟩
    exact ⟨g' * g⁻¹ * c, (hfwd c).symm⟩
  · exact (hfwd g).trans (by rw [inv_mul_cancel_right])

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H]

attribute [local instance] zariskiTopologyPoints

/-- **The Schubert variety of `l`**, from a projective piece of `LG/L⁺G` that contains the
orbit. -/
theorem exists_schubertVariety {B : Subfunctor (loopQuotient k H)} (hB : IsClosedSubfunctor B)
    {G : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType G.hom]
    (e : schemePointsUlift.{u, u + 1} G ≅ B.toFunctor)
    (hG : IsProjectiveOver (Over.homMk G.hom : G ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))))
    {l : X →+ ℤ} (hl : P.arcOrbit l ⊆ B.obj (CommAlgCat.of k k))
    (hopen : IsClosed (closure (P.arcOrbit l) \ P.arcOrbit l)) {d : ℕ}
    (hd : pointsDimension (loopQuotient k H) (P.arcOrbit l) = d) :
    ∃ (Y : Over (Spec (CommRingCat.of k)))
        (e : (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{u + 1} ≅
          (pointsClosure (loopQuotient k H) (P.arcOrbit l)).toFunctor)
        (U : Y.left.Opens),
      IsProjectiveOver (Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 _)) ∧
      (∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj (CommAlgCat.of k k),
        Set.range z.left ⊆ U ↔
          (e.hom.app (CommAlgCat.of k k) (ULift.up z)).1 ∈ P.arcOrbit l) ∧
      SmoothOfRelativeDimension d (U.ι ≫ Y.hom) := by
  have : Algebra.FiniteType k H := inferInstance
  have : IsDomain H := isDomain_of_connectedSpace k H
  obtain ⟨Y, eY, i, -, -, hY, hproj, -⟩ := exists_scheme_pointsClosure e hB hl hG
  obtain ⟨U, hU⟩ := exists_opens_of_isClosed_closure_diff eY hopen
  exact ⟨Y, eY, U, hproj,
    fun z => (range_subset_iff_rationalImage_mem (ULift.up z) U).trans (hU _),
    smoothOfRelativeDimension_of_transitive eY U hU (P.exists_translation_arcOrbit l)
      ⟨_, 1, rfl⟩ (P.isIrreducible_arcOrbit l) hd⟩

end HopfAlgebra.BorelTorus
