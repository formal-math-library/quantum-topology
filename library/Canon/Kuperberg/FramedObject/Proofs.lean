/-
Kuperberg's invariant of framed 3-manifolds: proof.
-/
import Canon.Bridge.Proofs.Kuperberg.ObjectInvolutory
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Kuperberg.FramedObject.Statements
import Canon.Lemmas.Hennings.Proofs.TypedFramedValue
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.Antipode

/-!
# Kuperberg's invariant of framed 3-manifolds: proof

The parts about the framed manifolds hold for integrals of any type:
`AdditionalLemmas.Hennings.existsUnique_isFramedValue` and
`AdditionalLemmas.Hennings.isFramedValue_iff_of_diffeomorph`.

## Main results

* `Kuperberg.Integrals.isFramedValue_invariant_proved`: the theorem.
-/

open CategoryTheory MonoidalCategory FurtherProofs.KuperbergFramed AdditionalLemmas.Hennings
open scoped Manifold ContDiff MonObj ComonObj

universe v₁ u₁ u

namespace Kuperberg

/-- The endomorphisms of the line are the scalars. -/
theorem bijective_smul_id_unit (k : Type u) [Field k] :
    Function.Bijective fun a : k => a • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  refine ⟨fun a b h => ?_, fun f => ⟨f.hom.hom (1 : k), ?_⟩⟩
  · have h1 : a * 1 = b * 1 :=
      congrArg (fun f : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ _ => f.hom.hom (1 : k)) h
    rwa [mul_one, mul_one] at h1
  · ext : 1
    exact LinearMap.ext_ring (mul_one (M := k) _)

-- The statement takes the linear structure of modules without this instance.
attribute [-instance] ModuleCat.linearOverField in
/-- **Kuperberg's invariant of framed 3-manifolds** (Theorem 4.1).

Route: Kuperberg shows that every framing comes from a framed Heegaard diagram (Lemma 2.6), that the
framed diagrams of one framing are joined by moves (Lemmas 2.7 and 2.8), and that his scalar stays
under each of them.  So does the Lean:
* every framing has a value (`FurtherProofs.KuperbergFramed.exists_isFramedValue`);
* two diagrams of one manifold lead to a common one by isotopies of the manifold, isotopies and
  handleslides of the circles of one side, and stabilisations, all of which keep the marked point
  (`FurtherProofs.KuperbergFramed.exists_common_stage`, the theorem of Reidemeister and Singer);
* the scalar stays under these moves (`IsStageValue.carried`, `IsStageValue.familyStep`,
  `IsStageValue.bendStep`), by his identities for the antipode on integrals (Lemma 3.8,
  `AdditionalLemmas.Hennings.cointegral_antipode`) and for the integral of a product in the other order
  (Lemma 3.9, `AdditionalLemmas.Hennings.mul_rightIntegral`), and because the tilt map is an automorphism
  (Lemma 3.11, `AdditionalLemmas.Hennings.isBimonHom_crossing`);
* homotopic framings which one diagram presents have one scalar
  (`IsLooseElement.eq_of_framingHomotopic`), in place of Lemma 2.8;
* for an involutory Hopf algebra the scalar is that of the diagram without its framing
  (`Kuperberg.Integrals.IsFramedValue.iff_isValue`).

Departures: the last step compares two framings of one diagram by a map to the unit quaternions and
not by moving base points round circles.  Twists along the discs and spirals at the base points
remove the jumps of its phases, and they change the scalar and the Pontryagin number of the framing
by the same power, which is therefore one.  A framing is presented up to homotopy on the two sides
of the surface, so it need not move with the circles.  The value of real projective space is
computed in a manifold glued from two solid tori, and the one of the 3-sphere from the diagram
without circles. -/
theorem Integrals.isFramedValue_invariant_proved {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (hk : Function.Bijective fun a : k => a • 𝟙 (𝟙_ C))
    (H : C) [HopfObj H] {L : C} (P : TypedIntegrals H L) :
    (∀ {B : Type} [TopologicalSpace B] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B)
        (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
        [ConnectedSpace M] (o : Manifold.Orientation I M)
        (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p),
        Manifold.IsFraming o F →
        ∃! z : k, P.IsFramedValue k o F z) ∧
      (∀ {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
        (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B)
        (I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B')
        (M M' : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
        [TopologicalSpace M'] [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M']
        (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M')
        (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
        (G F' : (p : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' p)
        (φ : M ≃ₘ^∞⟮I, I'⟯ M'),
        o.Preserves o' φ → (∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) →
        Manifold.FramingHomotopic o' G F' →
        ∀ z : k, P.IsFramedValue k o F z ↔ P.IsFramedValue k o' F' z) ∧
      ∀ (A : Type u) [Ring A] [HopfAlgebra k A] [Module.Finite k A]
        (Q : Integrals (Hopf.fgObject k A).X),
        (∃ F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
            EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
          Manifold.IsFraming (Manifold.sphereOrientation 3) F ∧
            Q.IsFramedValue k (Manifold.sphereOrientation 3) F 1) ∧
        (∀ {B : Type} [TopologicalSpace B]
            (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (M : Type)
            [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace B M]
            [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
            (o : Manifold.Orientation I M), Nonempty (M ≃ₜ Manifold3.LensSpace 2 1) →
            ∃ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p,
              Manifold.IsFraming o F ∧
                Q.IsFramedValue k o F (LinearMap.trace k A (HopfAlgebra.antipode k))) ∧
        (Hopf.IsInvolutory k A → (Module.finrank k A : k) ≠ 0 →
          ∀ {B : Type} [TopologicalSpace B]
            (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (M : Type)
            [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace B M]
            [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
            (o : Manifold.Orientation I M)
            (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p),
            Manifold.IsFraming o F →
            ∀ z : k, Q.IsFramedValue k o F z ↔ IsValue k A o z) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ hF => existsUnique_isFramedValue hk P hF,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ hφ hG hF' _ =>
      isFramedValue_iff_of_diffeomorph φ hφ hG hF',
    fun _ _ _ _ Q => ⟨⟨_, Manifold.isFraming_quatFrame, Integrals.IsFramedValue.quatFrame⟩,
      fun I M _ _ _ _ _ _ _ _ o hM => exists_isFramedValue_trace_antipode Q I M o hM,
      fun hS hd _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF z =>
        let ⟨_, hz, _⟩ := existsUnique_isFramedValue (bijective_smul_id_unit k) Q.typed hF
        Integrals.IsFramedValue.iff_isValue hz hS hd z⟩⟩

end Kuperberg
