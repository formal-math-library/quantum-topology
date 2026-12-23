import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Schubert
import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.Irreducible
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Assembly

/-!
# Convolution of Schubert varieties is projective and birational

For a connected smooth group over an algebraically closed field of characteristic zero, given the
order of the orbits and the Schubert varieties of `l` and `l + m` as projective schemes in which
the orbit of `l + m` is open, convolution maps the twisted product of the Schubert varieties of `l`
and `m` onto that of `l + m`, projectively and birationally.

## Main result

* `HopfAlgebra.BorelTorus.OrbitOrder.exists_birational_convolution`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

attribute [local instance] zariskiTopologyPoints

/-- `t^l` lies in its orbit. -/
theorem grassmannianPoint_mem_arcOrbit (P : BorelTorus k H X) (l : X →+ ℤ) :
    P.grassmannianPoint l ∈ P.arcOrbit l :=
  ⟨1, by dsimp only; rw [map_one, one_mul]; rfl⟩

variable {P : BorelTorus k H X} {w : (X →+ ℤ) →+ (X →+ ℤ)} {C : AddSubmonoid (X →+ ℤ)}
  {D : Set (X →+ ℤ)}

/-- Convolution maps the twisted product of two Schubert varieties onto the Schubert variety of
the sum, projectively and birationally. -/
theorem OrbitOrder.exists_birational_convolution [CharZero k] [IsDomain H] [Algebra.Smooth k H]
    (O : OrbitOrder P w C D) {l m : X →+ ℤ} (hl : l ∈ D) (hm : m ∈ D)
    {XA : Over (Spec (CommRingCat.of k))}
    (eA : (Scheme.schemePoints (CommRingCat.of k)).obj XA ⋙ uliftFunctor.{u + 1} ≅
      (pointsClosure (loopQuotient k H) (P.arcOrbit l)).toFunctor)
    (hXA : IsProjectiveOver (Over.homMk XA.hom : XA ⟶ Over.mk (𝟙 _)))
    {XB : Over (Spec (CommRingCat.of k))}
    (eB : (Scheme.schemePoints (CommRingCat.of k)).obj XB ⋙ uliftFunctor.{u + 1} ≅
      (pointsClosure (loopQuotient k H) (P.arcOrbit (l + m))).toFunctor)
    (hXB : IsProjectiveOver (Over.homMk XB.hom : XB ⟶ Over.mk (𝟙 _)))
    {U : XB.left.Opens}
    (hU : ∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj XB).obj (CommAlgCat.of k k),
      Set.range z.left ⊆ U ↔
        (eB.hom.app (CommAlgCat.of k k) (ULift.up z)).1 ∈ P.arcOrbit (l + m)) :
    ∃ (A B : Over (Spec (CommRingCat.of k))) (f : A ⟶ B)
      (eA : (Scheme.schemePoints (CommRingCat.of k)).obj A ⋙ uliftFunctor.{u + 1} ≅
        (twistedSubfunctor (pointsClosure (loopQuotient k H) (P.arcOrbit l))
          (pointsClosure (loopQuotient k H) (P.arcOrbit m))).toFunctor)
      (eB : (Scheme.schemePoints (CommRingCat.of k)).obj B ⋙ uliftFunctor.{u + 1} ≅
        (pointsClosure (loopQuotient k H) (P.arcOrbit (l + m))).toFunctor),
      Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map f)
          uliftFunctor.{u + 1} ≫ eB.hom ≫ Subfunctor.ι _ =
        eA.hom ≫ Subfunctor.ι _ ≫ convolutionMul k H ∧
      Surjective f.left ∧ IsProjectiveOver f ∧ f.left.IsBirational := by
  have hmem : ∀ y : (schemePointsUlift.{u, u + 1} XB).obj (CommAlgCat.of k k),
      rationalImage y ∈ U ↔ (eB.hom.app (CommAlgCat.of k k) y).1 ∈ P.arcOrbit (l + m) := fun y => by
    refine Iff.trans ⟨fun h => ?_, fun h => h ⟨IsLocalRing.closedPoint k, rfl⟩⟩ (hU y.down)
    rintro _ ⟨a, rfl⟩
    exact (congrArg (fun a => y.down.left a)
      (Subsingleton.elim (α := PrimeSpectrum k) a (IsLocalRing.closedPoint k))).symm ▸ h
  obtain ⟨y₀, hy₀⟩ := ((isIso_iff_bijective _).1 (inferInstance :
    IsIso (eB.hom.app (CommAlgCat.of k k)))).2
      ⟨_, subset_pointsClosure _ (P.grassmannianPoint_mem_arcOrbit (l + m))⟩
  have ht : ∀ a : ArcGroup k H k, ∀ y ∈ P.arcOrbit m,
      loopSMul (R := CommAlgCat.of k k) (ArcGroup.toLoopGroup k H k a) y ∈ P.arcOrbit m := by
    intro a y hy
    obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective y
    rw [loopSMul_point]
    exact P.arc_mul_mem_arcOrbit m a hy
  obtain ⟨A, f, e, h⟩ := AlgebraicGeometry.exists_birational_convolution ht eA eB hXA hXB
    (O.image_subset_closure hl hm)
    (P.arcOrbit_add_subset_image (fun a g hg => P.arc_mul_mem_arcOrbit l a hg)
      (P.grassmannianPoint_mem_arcOrbit l) (P.grassmannianPoint_mem_arcOrbit m))
    (P.isIrreducible_twistedLocus_arcOrbit l m) (P.isIrreducible_arcOrbit (l + m))
    (V := U) ⟨_, (hmem y₀).2 (by rw [hy₀]; exact P.grassmannianPoint_mem_arcOrbit (l + m))⟩
    (fun y hy => (hmem y).1 hy) fun y hy p hp q hq hpy hqy => by
      obtain ⟨r, -, -, huniq⟩ := O.existsUnique_preimage hl hm hy
      exact (huniq p hp hpy).trans (huniq q hq hqy).symm
  exact ⟨A, XB, f, e, eB, h⟩

end HopfAlgebra.BorelTorus
