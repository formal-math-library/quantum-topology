import Canon.DerivedGeometry.SchemePoints
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Points of a scheme in the charts of an open cover

A point of a scheme `X` over `k` with values in an algebra `R` has, for an open immersion into
`X`, an open subset of `Spec R` that decides which pushforwards of the point factor through it.
For a cover of `X` by charts these opens cover `Spec R`, so the charts give subfunctors of the
functor of points that are open and cover it.  An example are the two charts of a projective line.

## Main results

* `AlgebraicGeometry.Scheme.exists_open_schemePoints`: one chart.
* `AlgebraicGeometry.Scheme.exists_opens_range_schemePoints`: a cover.
-/

universe u v

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] {X U : Over (Spec (CommRingCat.of k))}

/-- A monomorphism is injective on points. -/
theorem injective_schemePoints_map (f : U ⟶ X) [Mono f] (R : CommAlgCat.{u} k) :
    Function.Injective (((schemePoints (CommRingCat.of k)).map f).app R) :=
  fun _ _ h ↦ (cancel_mono f).1 h

/-- The points in an open are cut out of every point by an open of the spectrum. -/
theorem exists_open_schemePoints (c : U ⟶ X) [IsOpenImmersion c.left] (R : CommAlgCat.{u} k)
    (p : ((schemePoints (CommRingCat.of k)).obj X).obj R) :
    ∃ V : TopologicalSpace.Opens (PrimeSpectrum R),
      (∀ q : PrimeSpectrum R, q ∈ V ↔ p.left q ∈ Set.range c.left) ∧
      ∀ {S : CommAlgCat.{u} k} (g : R ⟶ S),
        (∃ a, ((schemePoints (CommRingCat.of k)).map c).app S a =
            ((schemePoints (CommRingCat.of k)).obj X).map g p) ↔
          Set.range (PrimeSpectrum.comap g.hom.toRingHom) ⊆ (V : Set _) := by
  refine ⟨⟨p.left ⁻¹' Set.range c.left, c.left.opensRange.2.preimage p.left.continuous⟩,
    fun _ => Iff.rfl,
    fun {S} g ↦ ?_⟩
  let x : ((algSpec (CommRingCat.of k)).obj (Opposite.op S)) ⟶ X :=
    (algSpec (CommRingCat.of k)).map g.op ≫ p
  change (∃ a, a ≫ c = x) ↔ _
  have hx : ∀ q, x.left q = p.left (PrimeSpectrum.comap g.hom.toRingHom q) := fun q ↦ rfl
  constructor
  · rintro ⟨a, ha⟩ _ ⟨q, rfl⟩
    have e : (a ≫ c).left q = x.left q := by rw [ha]
    exact ⟨a.left q, e.trans (hx q)⟩
  · intro h
    have hr : Set.range x.left ⊆ Set.range c.left := by
      rintro _ ⟨q, rfl⟩
      rw [hx q]
      exact h ⟨q, rfl⟩
    refine ⟨Over.homMk (IsOpenImmersion.lift c.left x.left hr) ?_,
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
    rw [← Over.w c, IsOpenImmersion.lift_fac_assoc, Over.w x]

/-- **The charts of a cover are open subfunctors that cover the functor of points.** -/
theorem exists_opens_range_schemePoints {ι : Type v} {U : ι → Over (Spec (CommRingCat.of k))}
    (c : ∀ a, U a ⟶ X) [∀ a, IsOpenImmersion (c a).left]
    (hcov : ∀ x, ∃ a, x ∈ Set.range (c a).left) (R : CommAlgCat.{u} k)
    (p : ((schemePoints (CommRingCat.of k)).obj X).obj R) :
    ∃ W : ι → TopologicalSpace.Opens (PrimeSpectrum R), (∀ q, ∃ a, q ∈ W a) ∧
      ∀ a {S : CommAlgCat.{u} k} (g : R ⟶ S),
        ((schemePoints (CommRingCat.of k)).obj X).map g p ∈
            (Subfunctor.range ((schemePoints (CommRingCat.of k)).map (c a))).obj S ↔
          Set.range (PrimeSpectrum.comap g.hom.toRingHom) ⊆ (W a : Set _) := by
  choose W hW hg using fun a => exists_open_schemePoints (c a) R p
  refine ⟨W, fun q => (hcov (p.left q)).imp fun a ha => ?_, fun a S g => Iff.trans ?_ (hg a g)⟩
  · exact (hW a q).2 ha
  · exact Iff.rfl

end AlgebraicGeometry.Scheme

end
