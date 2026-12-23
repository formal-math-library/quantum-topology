import Canon.Bridge.Proofs.Hennings.KerlerMirror
import Canon.Bridge.Proofs.ReshetikhinTuraev.Surgery
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Hennings.Invariant
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Hennings values in the reversed convention and those of the bundled copy

If the link values of `(R₂₁⁻¹, v⁻¹)` are values of the algorithm of the other part of the library and every
framed link has one, the values of a manifold are the values by `λ ∘ S` in `(R, v)` of the
manifolds presented by the same links.

## Main results

* `Hennings.IsValue.exists_isHenningsValue_other`: a value gives one of a homeomorphic manifold.
* `Hennings.isValue_mirror_iff_eq`: the value is unique if that of the other part of the library is.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Metric

namespace Hennings

variable {k : Type*} [Field k] {A : Type*} [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}
  {ι : Type*} [Fintype ι] {s t : ι → A} {lam : A →ₗ[k] k} {G : Aˣ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T : Canon.ClosedOrientedManifold 3}
  {z : k}

/-- A value of the reversed convention is a value, by `λ ∘ S` in `(R, v)`, of a manifold
orientation-preservingly homeomorphic to the bundled copy. -/
theorem IsValue.exists_isHenningsValue_other (hv : Hopf.IsRibbonElement k R v)
    (hχ : Canon.IsHenningsIntegral hv.toOther (lam ∘ₗ HopfAlgebra.antipode k))
    (hfwd : ∀ (n : ℕ) (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (z : k), IsLinkValue lam G t s (Ring.inverse v) K z →
        ∃ (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents),
          K.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧
            Canon.IsHenningsAlgorithmValue hv.mirror.toOther lam F
              (lam (Ring.inverse v) ^ F.sigmaPos * lam v ^ F.sigmaNeg * z))
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation))
    (hz : IsValue lam G t s (Ring.inverse v) M o z) :
    ∃ N : Canon.ClosedOrientedManifold 3,
      Canon.AreOrientedHomeomorphic N.orientation T.orientation ∧
        Canon.IsHenningsValue hv.toOther (lam ∘ₗ HopfAlgebra.antipode k) N.orientation z := by
  obtain ⟨n, K, hK, hL⟩ := hz
  obtain ⟨F, e, hiso, hF⟩ := hfwd n K z hL
  obtain ⟨N, hN, hNT⟩ := hK.isPresentedBy_other hT hiso rfl fun _ => rfl
  obtain ⟨-, d, hd, hval⟩ := (hv.isHenningsAlgorithmValue_mirror_iff hχ.1 F _).1 hF
  refine ⟨N, hNT, hχ, F, d, hN, hd, hval.trans ?_⟩
  rw [hv.henningsNormalisation_comp_antipode]

/-- If the manifolds homeomorphic to the bundled copy have the one value `h` in the other part of the library,
the value of the reversed convention is exactly `h`. -/
theorem isValue_mirror_iff_eq [ConnectedSpace M] (hv : Hopf.IsRibbonElement k R v)
    (hχ : Canon.IsHenningsIntegral hv.toOther (lam ∘ₗ HopfAlgebra.antipode k))
    (hfwd : ∀ (n : ℕ) (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (z : k), IsLinkValue lam G t s (Ring.inverse v) K z →
        ∃ (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents),
          K.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧
            Canon.IsHenningsAlgorithmValue hv.mirror.toOther lam F
              (lam (Ring.inverse v) ^ F.sigmaPos * lam v ^ F.sigmaNeg * z))
    (hexi : ∀ (n : ℕ) (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ z, IsLinkValue lam G t s (Ring.inverse v) K z)
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation)) {h : k}
    (huniq : ∀ (N : Canon.ClosedOrientedManifold 3) (y : k),
      Canon.AreOrientedHomeomorphic N.orientation T.orientation →
      Canon.IsHenningsValue hv.toOther (lam ∘ₗ HopfAlgebra.antipode k) N.orientation y → y = h) :
    ∀ y, IsValue lam G t s (Ring.inverse v) M o y ↔ y = h := by
  have huniq' : ∀ y, IsValue lam G t s (Ring.inverse v) M o y → y = h := fun y hy =>
    let ⟨N, hN, hy'⟩ := hy.exists_isHenningsValue_other hv hχ hfwd hT
    huniq N y hN hy'
  refine fun y => ⟨huniq' y, ?_⟩
  rintro rfl
  obtain ⟨Φ, hΦ⟩ := hT
  have : ConnectedSpace T.carrier := Φ.toHomeomorph.surjective.connectedSpace Φ.continuous
  obtain ⟨_, _, hw⟩ := Braid.exists_isClosureSurgery (Manifold.Orientation.ofOther T.orientation)
  obtain ⟨m, K, _, -, hK⟩ := hw
  obtain ⟨z, hz⟩ := hexi m K
  have hval : IsValue lam G t s (Ring.inverse v) M o z :=
    ⟨m, K, hK.of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩, hz⟩
  rwa [huniq' _ hval] at hval

end Hennings

end
