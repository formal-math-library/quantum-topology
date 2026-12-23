/-
Bulk and boundary factorisation of correlators: the proof.
-/
import Canon.DefectTQFT.FRS.Correlator.Proofs
import Canon.DefectTQFT.FRS.Factorisation.Statements
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Assembly
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SphereValue
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleFactorisation
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalCombination
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.Pairing

/-!
# Factorisation of the correlators: the proof

The two-point functions are perfect pairings, the glued values are bilinear in the fields on the
caps, and over dual bases their weighted sums are correlators, along circles and along intervals.

## Main results

* `DefectTQFT.FRS.factorisation_correlator_proved`: the theorem.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj DGGPR

namespace DefectTQFT.FRS

/-- **Bulk and boundary factorisation of correlators.**

Route: the geometry is the source's: both sides become fillings that differ only near the cut, and
an identity of dual bases compares the insides.  The gluing cobordisms, with balls in the spheres
of the double cut twice, are first replaced by folded cylinders
(`FurtherNotions.SurfaceGluing.isCircleValue_iff`, `isIntervalValue_iff`).  Along an interval
well-definedness (`existsUnique_correlator_proved`) allows a network with an edge over it, and dual
bases for the pairing of the disc (`isBoundaryPairing_discPairing`) sum to that edge
(`sum_smul_vector_handles_eq_edge`).  Departure along a circle: in place of the surgery identity of
the source, with a projector on the states of a torus with two marked points and coefficients found
against dual vectors, the glued manifold is the surgery of the connecting manifold along a tube
about the circle; the new core takes all simple colours (`exists_coreColours`), and at each colour
dual bases of bulk fields at the arch sum to the cap inside one ring of `A`
(`sum_bulk_fieldArch_eq_ringArch_handlePairing`).  The pairing of the sphere is the value of the
fields through the identifications with the duals (`DefectTQFT.FRS.sphere_value`), perfect by the
trace pairing of bimodule morphisms (`exists_spherePairing`).  That the glued values do not depend
on the choices (`exists_circleGluing`, `exists_intervalGluing`) is proved, not taken as canonical,
and they are bilinear by the linearity of fillings in the colour of a coupon
(`exists_correlatorMap`). -/
theorem factorisation_correlator_proved {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsModularTensorCategory ℂ θ) {D : ℂ}
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) {A : C} [FrobeniusObj A]
    (hA : TensorCat.IsSpecialSymmetricFrobenius ℂ θ A) (hmΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hεη : η[A] ≫ ε[A] = TensorCat.ribbonDim θ A) :
    Nonempty (RTTheory ℂ θ D) ∧
    ∀ (I : Type) [Fintype I] (U : I → C) (bar : I → I) (e : ∀ i, U i ≅ (U (bar i))ᘁ),
    (∀ i, Simple (U i)) → (∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i)) →
    (∃! o, Nonempty (𝟙_ C ≅ U o)) ∧ ∀ Z : RTTheory ℂ θ D,
    (∀ S, FiniteDimensional ℂ (Z.obj S)) ∧
    (∀ X : WorldSheet ℂ A, Nonempty (Double X) ∧ ∀ Xd : Double X,
      ∃ L : MultilinearMap ℂ (fun c => bulkFields ℂ A (X.bulkLeft c) (X.bulkRight c))
          (MultilinearMap ℂ
            (fun c => boundaryFields ℂ (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c))
            (Z.obj Xd.surface)),
        ∀ F F' x, IsCorrelator Z (Xd.withFields F F') x ↔ L F F' = x) ∧
    -- bulk
    (∃ P : ∀ i j, bulkFields ℂ A (U i) (U j) →ₗ[ℂ]
          bulkFields ℂ A (U (bar i)) (U (bar j)) →ₗ[ℂ] ℂ,
      (∀ i j, IsBulkPairing Z (e i) (e j) (P i j) ∧ (P i j).IsPerfPair) ∧
      ∀ (X : WorldSheet ℂ A) f r, IsCircleCollar X f r → ∀ Xd : Double X,
      ∃ G : ∀ i j, bulkFields ℂ A (U i) (U j) →ₗ[ℂ]
          bulkFields ℂ A (U (bar i)) (U (bar j)) →ₗ[ℂ] Z.obj Xd.surface,
        (∀ i j φ φ' w, w = G i j φ φ' ↔
          ∃ (Y : CircleCut X f r (U i) (U j) (U (bar i)) (U (bar j)) φ φ')
            (Yd : Double Y.sheet) (Pc : CapPairs Yd.surface) (glue : _)
            (N : DGGPR.DecoratedCobordism Yd.surface Xd.surface) (y : Z.obj Yd.surface),
            Y.IsHandleData θ (e i) (e j) Xd Yd Pc glue ∧ IsGluingCobordism Pc glue N ∧
              IsCorrelator Z Yd y ∧ Z.map N y = w) ∧
        ∀ (n : I → I → ℕ) (b : ∀ i j, Module.Basis (Fin (n i j)) ℂ (bulkFields ℂ A (U i) (U j)))
          (b' : ∀ i j, Module.Basis (Fin (n i j)) ℂ (bulkFields ℂ A (U (bar i)) (U (bar j)))),
          (∀ i j α β, P i j (b i j α) (b' i j β) = (Pi.single α 1 : _ → ℂ) β) →
          IsCorrelator Z Xd (∑ i, ∑ j,
            (TensorCat.ribbonScalarDim ℂ θ (U i) * TensorCat.ribbonScalarDim ℂ θ (U j)) •
              ∑ α, G i j (b i j α) (b' i j α))) ∧
    ∀ M N : Mod C A, ∃ P : ∀ k, boundaryFields ℂ M N (U k) →ₗ[ℂ]
          boundaryFields ℂ N M (U (bar k)) →ₗ[ℂ] ℂ,
      (∀ k, IsBoundaryPairing Z (e k) (P k) ∧ (P k).IsPerfPair) ∧
      ∀ (X : WorldSheet ℂ A) f r, IsIntervalCollar X f r M N → ∀ Xd : Double X,
      ∃ G : ∀ k, boundaryFields ℂ M N (U k) →ₗ[ℂ]
          boundaryFields ℂ N M (U (bar k)) →ₗ[ℂ] Z.obj Xd.surface,
        (∀ k ψ ψ' w, w = G k ψ ψ' ↔
          ∃ (Y : IntervalCut X f r M N (U k) (U (bar k)) ψ ψ')
            (Yd : Double Y.sheet) (Pc : CapPairs Yd.surface) (glue : _)
            (W : DGGPR.DecoratedCobordism Yd.surface Xd.surface) (y : Z.obj Yd.surface),
            Y.IsHandleData θ (e k) Xd Yd Pc glue ∧ IsGluingCobordism Pc glue W ∧
              IsCorrelator Z Yd y ∧ Z.map W y = w) ∧
        ∀ (n : I → ℕ) (b : ∀ k, Module.Basis (Fin (n k)) ℂ (boundaryFields ℂ M N (U k)))
          (b' : ∀ k, Module.Basis (Fin (n k)) ℂ (boundaryFields ℂ N M (U (bar k)))),
          (∀ k α β, P k (b k α) (b' k β) = (Pi.single α 1 : _ → ℂ) β) →
          IsCorrelator Z Xd
            (∑ k, TensorCat.ribbonScalarDim ℂ θ (U k) • ∑ α, G k (b k α) (b' k α)) := by
  obtain ⟨hZ, hW⟩ := existsUnique_correlator_proved hθ hD hA hmΔ hεη
  have := hθ.1.1
  refine ⟨hZ, fun I _ U bar e hU huniq =>
    ⟨huniq _ (TensorCat.IsFusion.simple_unit ℂ C), fun Z => ?_⟩⟩
  have hm : TensorCat.IsModular ℂ θ := by
    classical
    obtain ⟨hP, hfin, hS⟩ := hθ
    exact ⟨hP, Finite.of_fintype _, Matrix.nondegenerate_iff_det_ne_zero.2
      ((Matrix.isUnit_iff_isUnit_det _).1 hS).ne_zero⟩
  have := hU
  have hW' : ∀ (W : WorldSheet ℂ A) (Wd : Double W), ∃! x, IsCorrelator Z Wd x := fun W =>
    (hW Z W).2
  refine factorisation_of_pieces hm hD Z (hW Z) U bar e (fun i j => ?_)
    (fun M N i => exists_boundaryPairing Z hm hD hW' (e i) hA hmΔ)
    (fun X f r hf Xd P hP G hG n b b' hb => ?_)
    fun X f r M N hf Xd P hP G hG n b b' hb =>
      isCorrelator_sum_intervalGluing Z hm hD hA hmΔ hW' U bar e huniq hf Xd hP hG b b' hb
  · obtain ⟨P, hP, hperf, -⟩ := exists_bulkPairing hm hD Z hW' hA hmΔ (e i) (e j)
    exact ⟨P, hP, hperf⟩
  · exact sum_circleGluing_of_copairedValue Z hm hD hmΔ hA U bar e hU huniq hf Xd P
      (fun i j => copairedValue_of_isBulkPairing hm hD Z hW' hA hmΔ (e i) (e j) (hP i j))
      G hG n b b' hb

end DefectTQFT.FRS
