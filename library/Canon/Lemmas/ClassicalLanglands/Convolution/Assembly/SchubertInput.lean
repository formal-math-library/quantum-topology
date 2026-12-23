/-
Stratified semismallness from the geometry of Schubert varieties.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Assembly.FibreDimension
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Dimension
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Singleton
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.SchubertVariety
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# From Schubert varieties to stratified semismallness

Given the closure relations of the orbits, the projective schemes with the orbits open in them,
and the dimensions of the semi-infinite pieces of Schubert varieties, the order of orbits holds:
the lowest piece of an orbit is finite, hence a point.  So convolution is stratified semismall.

## Main results

* `HopfAlgebra.BorelTorus.subsingleton_lowest`: the lowest piece of an orbit.
* `HopfAlgebra.BorelTorus.isStratifiedSemismall_of_schubert`: semismallness.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

attribute [local instance] zariskiTopologyPoints

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (hG : IsReductive k H)
include hG

/-- An orbit meets the semi-infinite orbit of its lowest translation in at most one point. -/
theorem subsingleton_lowest {l σ : X →+ ℤ} (hl : P.IsDominant l)
    (hσ : P.grassmannianPoint σ ∈ P.arcOrbit l)
    (hlow : ∀ η, P.grassmannianPoint η ∈ P.arcOrbit l →
      η - σ ∈ AddSubmonoid.closure P.positiveCoroots)
    {Y : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Y.hom] [CompactSpace Y.left]
    (e : (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{u + 1} ≅
      (pointsClosure (loopQuotient k H) (P.arcOrbit l)).toFunctor)
    (hdim : ∀ ν : X →+ ℤ,
      ((P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)).Nonempty ↔
        P.grassmannianPoint ν ∈ closure (P.arcOrbit l)) ∧
      (P.grassmannianPoint ν ∈ closure (P.arcOrbit l) →
        ∃ d : ℕ, (2 * d : ℤ) = (ν + l) P.twoRho ∧
          ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)),
            pointsDimension (loopQuotient k H) (Subtype.val '' C) = d)) :
    (P.arcOrbit l ∩ P.semiInfiniteOrbit σ).Subsingleton := by
  obtain ⟨w, -, -, hrho, hpt, hlow'⟩ := P.exists_longest hG
  have h1 := hlow' l hl σ hσ
  have h2 := hlow (w l) (hpt l)
  rw [← neg_sub] at h2
  obtain rfl : σ = w l := sub_eq_zero.1 ((P.twoRho_nonneg_and_eq_zero hG h1).2 h2)
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, -, -, _, hev, hlpos, -, hrad, -, -⟩ := P.exists_cellDatum hG
  refine P.subsingleton_arcOrbit_inter D b hev htor (fun n => ?_) ?_
  · rw [← SetLike.mem_coe, ← D.setOf_radicalIdeal_eq_loopUnipotent F htor b hlpos, hrad]
    rfl
  · refine (P.finite_semiInfinite_inter hdim e (w l) ?_).subset fun x hx =>
      ⟨hx.2, subset_closure hx.1⟩
    simp [AddMonoidHom.add_apply, hrho l]

/-- Stratified semismallness from the facts about Schubert varieties and semi-infinite orbits. -/
theorem isStratifiedSemismall_of_schubert
    (hY : ∀ m : X →+ ℤ, P.IsDominant m →
      (∃ (Y : Over (Spec (CommRingCat.of k)))
          (e : (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{u + 1} ≅
            (pointsClosure (loopQuotient k H) (P.arcOrbit m)).toFunctor)
          (U : Y.left.Opens) (d : ℕ),
        IsProjectiveOver (Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 _)) ∧
        (∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj (CommAlgCat.of k k),
          Set.range z.left ⊆ U ↔
            (e.hom.app (CommAlgCat.of k k) (ULift.up z)).1 ∈ P.arcOrbit m) ∧
        (d : ℤ) = m P.twoRho ∧ SmoothOfRelativeDimension d (U.ι ≫ Y.hom)) ∧
      closure (P.arcOrbit m) = ⋃ n ∈ {n | P.IsDominant n ∧ P.DominanceLE n m}, P.arcOrbit n)
    (hsemi : ∀ ν, IsLocallyClosed (P.semiInfiniteOrbit ν) ∧
      closure (P.semiInfiniteOrbit ν) = ⋃ n ∈ {n | P.DominanceLE n ν}, P.semiInfiniteOrbit n)
    (hdim : ∀ ν l : X →+ ℤ, P.IsDominant l →
      ((P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)).Nonempty ↔
        P.grassmannianPoint ν ∈ closure (P.arcOrbit l)) ∧
      (P.grassmannianPoint ν ∈ closure (P.arcOrbit l) →
        ∃ d : ℕ, (2 * d : ℤ) = (ν + l) P.twoRho ∧
          ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)),
            pointsDimension (loopQuotient k H) (Subtype.val '' C) = d)) :
    (∀ μ₁ μ₂ : X →+ ℤ, P.IsDominant μ₁ → P.IsDominant μ₂ →
      ∃ (A B : Over (Spec (CommRingCat.of k))) (f : A ⟶ B)
        (eA : (Scheme.schemePoints (CommRingCat.of k)).obj A ⋙ uliftFunctor.{u + 1} ≅
          (twistedSubfunctor (pointsClosure (loopQuotient k H) (P.arcOrbit μ₁))
            (pointsClosure (loopQuotient k H) (P.arcOrbit μ₂))).toFunctor)
        (eB : (Scheme.schemePoints (CommRingCat.of k)).obj B ⋙ uliftFunctor.{u + 1} ≅
          (pointsClosure (loopQuotient k H) (P.arcOrbit (μ₁ + μ₂))).toFunctor),
        Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map f)
            uliftFunctor.{u + 1} ≫ eB.hom ≫ Subfunctor.ι _ =
          eA.hom ≫ Subfunctor.ι _ ≫ convolutionMul k H ∧
        Surjective f.left ∧ IsProjectiveOver f ∧ f.left.IsBirational) ∧
    (∀ μ₁ μ₂ ν : X →+ ℤ, P.IsDominant μ₁ → P.IsDominant μ₂ → P.IsDominant ν →
      ∀ y ∈ P.arcOrbit ν,
        let fibre := twistedPoints k H (P.arcOrbit μ₁) (P.arcOrbit μ₂) ∩
          (convolutionMul k H).app (CommAlgCat.of k k) ⁻¹' {y}
        fibre = ∅ ∨ ∃ d : ℕ, pointsDimension (twistedSquare k H) fibre = d ∧
          2 * (d : ℤ) ≤ (μ₁ + μ₂ - ν) P.twoRho) := by
  have hclosure := fun m hm => (hY m hm).2
  have hscheme : ∀ l, P.IsDominant l → ∃ (Y : Over (Spec (CommRingCat.of k)))
      (_ : (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{u + 1} ≅
        (pointsClosure (loopQuotient k H) (P.arcOrbit l)).toFunctor),
      LocallyOfFiniteType Y.hom ∧ CompactSpace Y.left := fun l hl => by
    obtain ⟨Y, e, U, -, hYp, -⟩ := (hY l hl).1
    have : IsProper Y.hom := hYp.isProper
    exact ⟨Y, e, inferInstance, QuasiCompact.compactSpace_of_compactSpace Y.hom⟩
  obtain ⟨w, O, hw⟩ := P.exists_orbitOrder hG hclosure (fun l m hm h => (hdim l m hm).1.1 h)
    fun l σ hl hσ hlow => by
      obtain ⟨Y, e, _, _⟩ := hscheme l hl
      exact P.subsingleton_lowest hG hl hσ hlow e fun ν => hdim ν l hl
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := isDomain_of_connectedSpace k H
  refine ⟨fun μ₁ μ₂ h₁ h₂ => ?_, fun μ₁ μ₂ ν h₁ h₂ hν y hy => ?_⟩
  · obtain ⟨Y₁, e₁, -, -, hY₁, -⟩ := (hY μ₁ h₁).1
    obtain ⟨Y, e, U, -, hYp, hU, -⟩ := (hY (μ₁ + μ₂) (O.add_mem μ₁ h₁ μ₂ h₂)).1
    exact O.exists_birational_convolution h₁ h₂ e₁ hY₁ e hYp hU
  · rw [P.twistedPoints_arcOrbit]
    refine O.fibre_eq_empty_or_exists_dimension (h := AddMonoidHom.eval P.twoRho) h₂ hν
      (fun c hc => (P.twoRho_nonneg_and_eq_zero hG hc).1) (fun l _ => hw l) (fun c => ?_) hy
    obtain ⟨Y, e, _, _⟩ := hscheme μ₁ h₁
    exact P.exists_semiInfinite_bound (fun ν => hdim ν μ₁ h₁) e hsemi
      (fun x hx => (P.twoRho_nonneg_and_eq_zero hG hx).1)
      ((P.finite_setOf_grassmannianPoint_mem_closure hG hclosure h₁).subset
        fun ν hν => (hdim ν μ₁ h₁).1.1 hν) c

end HopfAlgebra.BorelTorus
