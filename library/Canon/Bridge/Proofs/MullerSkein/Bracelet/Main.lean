/-
Bracelets bases are theta bases, along the comparison isomorphism.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Beta
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.Isotopy
import Canon.Bridge.Proofs.MullerSkein.Bracelet.LocalizedBracelet
import Canon.Lemmas.Skein.MullerTransport.BraceletClass

/-!
# Bracelets bases are theta bases along the comparison

The homomorphism that sends a link to the class of its lifts, followed by an isomorphism of marked
surfaces, sends the bracelets of laminations to exactly the bracelet classes. So when it is an
isomorphism that sends edge links to edge classes, the quantum bracelets of the localized skein
algebra of the triangulation are the quantum theta functions of its seed.

## Main results

* `Canon.MarkedSurface.IntegerLamination.not_ambientIsotopic_component`;
* `Canon.MarkedSurface.isBraceletClass_comparison`;
* `Canon.IdealTriangulation.exists_seed_and_setOf_isLocalizedBracelet_eq`.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

universe w

namespace Canon.MarkedSurface

/-- In a triangulable surface different curves of a lamination are not ambient isotopic relative
to the marked points. -/
theorem IntegerLamination.not_ambientIsotopic_component {M : MarkedSurface}
    (hM : M.BoundaryMarked) (TT : IdealTriangulation M) (X : IntegerLamination M)
    {i j : Fin X.numCurves} (hij : i ≠ j) :
    ¬ _root_.MarkedSurface.AmbientIsotopic (M.marked : Set M.carrier)
      (X.component i) (X.component j) := fun h => by
  have hirr : ∀ l, (X.toCurveDiagram.single l).IsIrreducible := fun l =>
    ⟨fun a b s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) a b,
      (X.isIrreducible.1 l l s hs t ht e).2⟩, fun _ => X.isIrreducible.2 l⟩
  refine X.not_isotopic i j hij
    (CurveDiagram.isIsotopic_of_ambientIsotopic hM TT rfl rfl (hirr i) (hirr j) ?_)
  rw [CurveDiagram.image_eq_component rfl (0 : Fin 1),
    CurveDiagram.image_eq_component rfl (0 : Fin 1)]
  exact h

variable {M : MarkedSurface} {R : Type*} [CommRing R] {v : Rˣ} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : _root_.Manifold.Orientation (𝓡∂ 2) S} {P : Set S}

open _root_.Skein _root_.Skein.MullerSkein in
/-- The lifts, followed by an isomorphism of marked surfaces, match the bracelets of laminations
and the bracelet classes. -/
theorem isBraceletClass_comparison (hM : M.BoundaryMarked) (TT : IdealTriangulation M)
    (hex : HasLiftExchange hM (_root_.Manifold.Orientation.ofOther M.orientation) v)
    (ψ : MullerAlgebra M R v →ₐ[R] _root_.Skein.MullerSkein
      (_root_.Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2))
    (hψ : ∀ L, ψ (MullerAlgebra.mk R v L) =
      liftValue hM (_root_.Manifold.Orientation.ofOther M.orientation) v L)
    (Φ : M.carrier ≃ₜ S)
    (hj : IsMarkedInclusion (_root_.Manifold.Orientation.ofOther M.orientation) o
      (M.marked : Set M.carrier) P Φ)
    (hinv : IsMarkedInclusion o (_root_.Manifold.Orientation.ofOther M.orientation)
      P (M.marked : Set M.carrier) Φ.symm)
    (hclock : ∀ (p : M.carrier) (c c' : ℝ → M.carrier),
      IsQuantumBracelet.IsClockwiseAt o (Φ p) (Φ ∘ c) (Φ ∘ c') ↔
        IsQuantumBracelet.IsClockwiseAt (_root_.Manifold.Orientation.ofOther M.orientation) p c c')
    (hb : P ⊆ (𝓡∂ 2).boundary S) :
    (∀ μ b, IsBraceletClass o P R v μ b → ∃ X : IntegerLamination M,
        b = (map hj R (v ^ 2)).comp ψ (X.quantumBracelet R v)) ∧
      ∀ X : IntegerLamination M, ∃ μ,
        IsBraceletClass o P R v μ ((map hj R (v ^ 2)).comp ψ (X.quantumBracelet R v)) := by
  have hclock' : ∀ (p : S) (c c' : ℝ → S),
      IsQuantumBracelet.IsClockwiseAt (_root_.Manifold.Orientation.ofOther M.orientation)
        (Φ.symm p) (Φ.symm ∘ c) (Φ.symm ∘ c') ↔ IsQuantumBracelet.IsClockwiseAt o p c c' :=
    fun p c c' => by
      rw [← hclock, Φ.apply_symm_apply]
      simp [Function.comp_def]
  refine ⟨fun μ b hμ => ?_, fun X => ⟨_, ((X.isBraceletClass_weightedImage hM hex ψ hψ
    fun i j hij => X.not_ambientIsotopic_component hM TT hij).image Φ hj hinv hclock
      (by simp) hb)⟩⟩
  obtain ⟨X, -, hX⟩ :=
    exists_lamination_of_isBraceletClass hM hex ψ hψ
        (hμ.image Φ.symm hinv hj hclock' (by simp) fun _ hp => hM hp)
  exact ⟨X, by rw [AlgHom.comp_apply, ← hX, map_leftInverse hinv hj Φ.apply_symm_apply]⟩

end Canon.MarkedSurface

namespace Canon.IdealTriangulation

open Canon.MarkedSurface _root_.Skein.MullerSkein

variable {M : MarkedSurface} (T₂ : IdealTriangulation M) {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : _root_.Manifold.Orientation (𝓡∂ 2) S} {U : TopologicalSpace.Opens S}
  {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  (T : Surface.IdealTriangulation U F E)

/-- **Bracelets bases are theta bases**, along an isomorphism of the Muller algebra of links with
the skein algebra that sends edge links to edge classes and bracelets to bracelet classes. -/
theorem exists_seed_and_setOf_isLocalizedBracelet_eq (hb : M.BoundaryMarked)
    (hT : IsTriangulation o T) (eE : Fin T₂.numEdges ≃ E) (eF : Fin T₂.numFaces ≃ F)
    (hside : ∀ f k, eE (T₂.side f k) = T.side (eF f) k) {v : ℤ[T;T⁻¹]ˣ}
    (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (ψ : MullerAlgebra M ℤ[T;T⁻¹] v →ₐ[ℤ[T;T⁻¹]]
      _root_.Skein.MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2))
    (hψ : Function.Bijective ψ)
    (hedge : ∀ i L x, T₂.IsEdgeLink i L →
      (IsEdgeClass o v T (eE i) x ↔ x = ψ (MullerAlgebra.mk ℤ[T;T⁻¹] v L)))
    (hclass : ∀ μ b, IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ b →
      ∃ X : IntegerLamination M, b = ψ (X.quantumBracelet ℤ[T;T⁻¹] v))
    (hbracelet : ∀ X : IntegerLamination M, ∃ μ,
      IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ (ψ (X.quantumBracelet ℤ[T;T⁻¹] v))) :
    (∃ (K : Type w) (_ : DivisionRing K) (_ : Algebra ℤ[T;T⁻¹] K)
        (φ : _root_.Skein.MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
        (φ : _root_.Skein.MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra ℤ[T;T⁻¹] K),
          _root_.Skein.MullerSkein.IsTriangulationSeed o v T φ Sd ∧ IsLocalizedAlgebra o v T φ L ∧
          L ≤ Sd.upperClusterAlgebra ∧ L ≤ Sd.quantumTorus ∧
          (∃ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹],
            𝔇.IsQuantumClusterDiagram (v ^ 4)) ∧
          ∀ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹], 𝔇.IsQuantumClusterDiagram (v ^ 4) →
            ∀ Q : E → ℝ, LinearIndependent ℚ Q →
              Q ∈ _root_.interior (Cluster.positiveChamber ex) →
              (∀ m : E → ℤ, (Function.support (𝔇.quantumTheta (v ^ 4) Q m)).Finite) ∧
              {y : Sd.quantumTorus | IsLocalizedBracelet o v T φ L (y : K)} =
                {y : Sd.quantumTorus | ∃ m : E → ℤ,
                  (y : K) = ∑ᶠ a : E → ℤ, 𝔇.quantumTheta (v ^ 4) Q m a • Sd.M a} := by
  obtain ⟨hK, hall⟩ :=
    exists_isSkewFieldOfFractions_and_seed.{0, w} T₂ T hb hT eE eF hside ψ hψ hedge
  refine ⟨hK, fun φ hφ => ?_⟩
  obtain ⟨ex, Sd, L, hSd, hL, -, hup, -⟩ := hall φ hφ
  refine ⟨ex, Sd, L, hSd, hL, hup, hup.trans ?_, exists_isQuantumClusterDiagram hb hside hv hSd,
    fun 𝔇 h𝔇 Q hQ hQpos => finite_support_and_setOf_isLocalizedBracelet_eq hb hside hv ψ hψ hedge
      hclass hbracelet hSd hL h𝔇 hQ hQpos⟩
  exact (iInf_le _ (⟨Sd, .refl _⟩ : {S' // Cluster.QuantumSeed.MutationEquiv Sd S'})).trans
    fun _ h => Algebra.span_le_adjoin _ _ h

end Canon.IdealTriangulation

end
