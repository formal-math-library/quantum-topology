/-
Bracelets bases are theta bases for the marked surfaces of the lowest universe.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Main
import Canon.Bridge.Proofs.MullerSkein.EdgeClassIff
import Canon.Bridge.Proofs.MullerSkein.Exchange
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Skein.MarkedInclusion.Diffeomorph
import Canon.Lemmas.Skein.MullerTransport.BraceletClass
import Canon.Skein.Muller.SkeinAlgebra
import Canon.Skein.MullerFunctoriality

/-!
# Bracelets bases are theta bases for a marked surface with links

For a triangulated marked surface of the other part of the library the isomorphism of the Muller algebra
of links with the skein algebra given by the lifts sends edge links to edge classes and
bracelets to bracelet classes. So the quantum bracelets are the quantum theta functions.

## Main results

* `Canon.MarkedSurface.exists_inclusion_marked`;
* `Canon.MarkedSurface.exists_seed_and_setOf_isLocalizedBracelet_eq`.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

universe w

namespace Canon.MarkedSurface

open _root_.Skein _root_.Skein.MullerSkein

variable (M : MarkedSurface)

/-- The identity as an isomorphism between the two descriptions of the marked points. -/
theorem exists_inclusion_marked :
    IsMarkedInclusion (_root_.Manifold.Orientation.ofOther M.orientation)
        (_root_.Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ (Homeomorph.refl M.carrier) ∧
      IsMarkedInclusion (_root_.Manifold.Orientation.ofOther M.orientation)
        (_root_.Manifold.Orientation.ofOther M.orientation) (M.punctured : Set M.carrier)ᶜ
        (M.marked : Set M.carrier) (Homeomorph.refl M.carrier).symm := by
  have h := IsMarkedInclusion.of_diffeomorph
    (Diffeomorph.refl (𝓡∂ 2) M.carrier ∞)
    (o := _root_.Manifold.Orientation.ofOther M.orientation)
    (o' := _root_.Manifold.Orientation.ofOther M.orientation)
    (_root_.Manifold.Orientation.Preserves.id _)
  have hP : (M.punctured : Set M.carrier)ᶜ = (M.marked : Set M.carrier) := compl_compl _
  have h' := h (M.marked : Set M.carrier)
  rw [show (Diffeomorph.refl (𝓡∂ 2) M.carrier ∞ : M.carrier → M.carrier) = id from rfl,
    Set.image_id] at h'
  rw [hP]
  exact ⟨h', h'⟩

/-- **Bracelets bases are theta bases** for a marked surface with links, from the comparison
isomorphism of the two algebras that sends a link to the class of its lifts. -/
theorem exists_seed_and_setOf_isLocalizedBracelet_eq (hM : M.BoundaryMarked)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (Δ : Surface.IdealTriangulation M.punctured F E)
    (hΔ : IsTriangulation (_root_.Manifold.Orientation.ofOther M.orientation) Δ)
    {v : ℤ[T;T⁻¹]ˣ} (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hcomp : IdealTriangulation M →
      ∃ ψ : MullerAlgebra M ℤ[T;T⁻¹] v →ₐ[ℤ[T;T⁻¹]] MullerSkein
          (_root_.Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
          ℤ[T;T⁻¹] (v ^ 2),
        Function.Bijective ψ ∧ ∀ L, ψ (MullerAlgebra.mk ℤ[T;T⁻¹] v L) =
          liftValue hM (_root_.Manifold.Orientation.ofOther M.orientation) v L) :
    (∃ (K : Type w) (_ : DivisionRing K) (_ : Algebra ℤ[T;T⁻¹] K)
        (φ : mullerSkeinAlgebra (_root_.Manifold.Orientation.ofOther M.orientation)
          ((M.punctured : Set M.carrier)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
        (φ : mullerSkeinAlgebra (_root_.Manifold.Orientation.ofOther M.orientation)
          ((M.punctured : Set M.carrier)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra ℤ[T;T⁻¹] K),
          IsTriangulationSeed (_root_.Manifold.Orientation.ofOther M.orientation) v Δ φ Sd ∧
          IsLocalizedAlgebra (_root_.Manifold.Orientation.ofOther M.orientation) v Δ φ L ∧
          L ≤ Sd.upperClusterAlgebra ∧ L ≤ Sd.quantumTorus ∧
          (∃ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹],
            𝔇.IsQuantumClusterDiagram (v ^ 4)) ∧
          ∀ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹], 𝔇.IsQuantumClusterDiagram (v ^ 4) →
            ∀ Q : E → ℝ, LinearIndependent ℚ Q →
              Q ∈ _root_.interior (Cluster.positiveChamber ex) →
              (∀ m : E → ℤ, (Function.support (𝔇.quantumTheta (v ^ 4) Q m)).Finite) ∧
              {y : Sd.quantumTorus |
                IsLocalizedBracelet (_root_.Manifold.Orientation.ofOther M.orientation) v Δ φ L
                  (y : K)} =
                {y : Sd.quantumTorus | ∃ m : E → ℤ,
                  (y : K) = ∑ᶠ a : E → ℤ, 𝔇.quantumTheta (v ^ 4) Q m a • Sd.M a} := by
  obtain ⟨o', ho, hs⟩ := hΔ.2.2.2.1
  obtain ⟨T₂, eE, eF, hside, hface, -⟩ := Δ.exists_other ho hs
  obtain ⟨ψ, hψ, hψL⟩ := hcomp T₂
  obtain ⟨hj, hinv⟩ := exists_inclusion_marked M
  have hbij : Function.Bijective (map hj ℤ[T;T⁻¹] (v ^ 2)) :=
    ⟨Function.LeftInverse.injective (map_leftInverse hj hinv (fun _ => rfl) _),
      Function.RightInverse.surjective (map_leftInverse hinv hj (fun _ => rfl) _)⟩
  obtain ⟨hclass, hbracelet⟩ := isBraceletClass_comparison hM T₂ (hasLiftExchange hM v)
    ψ hψL (Homeomorph.refl M.carrier) hj hinv (fun _ _ _ => Iff.rfl) hΔ.2.1
  have hedge : ∀ i L x, T₂.IsEdgeLink i L →
      (IsEdgeClass (_root_.Manifold.Orientation.ofOther M.orientation) v Δ (eE i) x ↔
        x = (map hj ℤ[T;T⁻¹] (v ^ 2)).comp ψ (MullerAlgebra.mk ℤ[T;T⁻¹] v L)) :=
    fun i L x hL => by
    have key : ∀ y, IsEdgeClass (_root_.Manifold.Orientation.ofOther M.orientation) v Δ (eE i) y →
        y = (map hj ℤ[T;T⁻¹] (v ^ 2)).comp ψ (MullerAlgebra.mk ℤ[T;T⁻¹] v L) := fun y hy => by
      obtain ⟨L', hL', rfl⟩ := Δ.exists_isEdgeLink_of_isEdgeClass hM ho hs eE eF hside hface
        (hasLiftExchange hM v) hj (fun _ => rfl) hy
      rw [AlgHom.comp_apply, hL.mk_eq_mk hL' hM v, hψL]
    refine ⟨key x, fun hx => ?_⟩
    obtain ⟨y, hy⟩ := Δ.exists_isEdgeClass v hΔ (eE i)
    rwa [hx, ← key y hy]
  exact T₂.exists_seed_and_setOf_isLocalizedBracelet_eq Δ hM hΔ eE eF hside hv
    ((map hj ℤ[T;T⁻¹] (v ^ 2)).comp ψ) (hbij.comp hψ) hedge hclass hbracelet

end Canon.MarkedSurface

end
