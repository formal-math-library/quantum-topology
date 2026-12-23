import Canon.Bridge.Proofs.Diagram.ClosureLinkPresentation
import Canon.Bridge.Proofs.Hennings.BottomTangleValue
import Canon.Bridge.Proofs.Hennings.ClosurePresentation
import Canon.Bridge.Proofs.LMO.Geometry
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Hennings.BottomTangle.Statements
import Canon.Lemmas.Diagram.ClosureUnlink
import Canon.Lemmas.Hennings.TwistFormValue
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.FurtherNotions.Proofs.Hennings.BeadAlgorithm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.FullTwistManifold

/-!
# The Hennings invariant of homology spheres through full twist forms: proof

The value of the Hennings invariant on a presentation by the closure of a bottom tangle word is
the value of the other part of the library's Hennings invariant of the surgery presentation by the bottom
tangle diagram of the word, which does not depend on the presentation. With the algebraic
identity between the two values on one presentation this gives the invariance of the value of
the full twist forms and its equality with the Hennings invariant.

## Main results

* `Hennings.isHenningsTangleInvariant_surgeryValue`
* `Hennings.twistFormInvariant_eq_bottomTangleValue_proved`
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Metric Diagram.Sliced

universe u₁ u₂ u₃

namespace Hennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}
  {v : A} {lam : A →ₗ[k] k}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T : Canon.ClosedOrientedManifold 3}

/-- The value on a presentation by the closure of a zero framed bottom tangle word is the Hennings
invariant of the presented manifold. -/
theorem isHenningsTangleInvariant_surgeryValue (hv : Hopf.IsRibbonElement k R v)
    (hlam : Canon.IsHenningsIntegral hv.toOther lam)
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation))
    {w : List (List Diagram.Elementary)} {n : ℕ} {f : Fin n → ℤ}
    {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hdiag : ∀ i, bottomLinkingMatrix w n i i = 0) (hK : IsClosureLink w n K)
    (hs : Kirby.IsSurgery { toLink := K.toLink, framing := f } M o) :
    Canon.IsHenningsTangleInvariant hv.toOther lam T (surgeryValue k R v lam w f) := by
  obtain ⟨L, F, e, hKL, hl, hf, hF, hmat⟩ := hK.exists_framedClosure f
  obtain ⟨L₀, F₀, e₀, -, -, -, hF₀, hmat₀⟩ := hK.exists_framedClosure (0 : Fin n → ℤ)
  have hz : F₀.IsZeroFramed := fun j => by
    obtain ⟨i, rfl⟩ := e₀.surjective j
    refine ((dif_pos rfl).symm.trans (congrFun₂ hmat₀ i i)).trans ?_
    simp [hdiag i]
  have hfr : (fun i => K.framing i + f i) = f := funext fun i => by rw [hK.2.1 i, hdiag i, zero_add]
  rw [hfr] at hKL
  have hsym : (bottomLinkingMatrix w n + Matrix.diagonal f) = F.linkingMatrix.submatrix e e :=
    hmat.symm
  refine ⟨hlam, n, hK.1.toDiagram, f, F, ⟨F₀, hz, hF₀⟩, hF, hs.isPresentedBy_other hT hKL hl hf, ?_⟩
  refine surgeryValue_eq_other hv lam hK.1 f F ?_ ?_
  · rw [hsym]
    exact (Matrix.posInertia_map_intCast_eq_of_equiv e
      (F.linkingMatrix.submatrix e e) F.linkingMatrix fun _ _ => rfl).trans
      (Canon.IntegralForm.posInertia_map_intCast F.isSymm_linkingMatrix)
  · rw [hsym]
    exact (Matrix.negInertia_map_intCast_eq_of_equiv e
      (F.linkingMatrix.submatrix e e) F.linkingMatrix fun _ _ => rfl).trans
      (Canon.IntegralForm.negInertia_map_intCast F.isSymm_linkingMatrix)

/-- For a finite-dimensional factorizable ribbon Hopf algebra with a left integral the invariant
of integral homology spheres given by the full twist forms is the Hennings invariant.

Route: the clasp form, the full twist forms and the equality of the two values on one word by
`Hennings.exists_claspForm_twistFormInvariant_eq_surgeryValue`; existence of algebraically
split presentations by `Manifold3.IsIntegralHomologySphere.exists_isClosureLink_isSurgery`. The
Hennings algorithm on the closure of a bottom tangle gives the formula with the universal invariant
by `FurtherNotions.Hennings.isLinkValue_surgeryValue`; its independence of the surgery link, for which
the source cites the literature, and the existence of such surgery links for every closed manifold
are in `FurtherNotions.Hennings.exists_isValue_iff_and_isBottomTangleInvariant_iff`. So the value of
the full twist forms does not depend on the surgery link either; the source shows this by Hoste
moves, in Proposition 2.11. -/
theorem twistFormInvariant_eq_bottomTangleValue_proved
    (k : Type*) [Field k] (A : Type*) [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    (R : A ⊗[k] A) (v : A) (hv : Hopf.IsRibbonElement k R v) (hR : Hopf.IsFactorizable k R)
    {m : ℕ} (s t : Fin m → A) (hst : Ring.inverse R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : A →ₗ[k] k) (hlam : Hopf.IsLeftIntegralOn k lam) (hlam0 : lam ≠ 0) :
    lam v ≠ 0 ∧ lam (Ring.inverse v) ≠ 0 ∧
      Function.Bijective (fun f : Module.Dual k A =>
        TensorProduct.lid k A (f.rTensor A (Hopf.claspElement k R))) ∧
      ∃ G : Aˣ, (G : A) = Hopf.balancingElement k R v ∧
        (∀ {E : Type u₁} {H : Type u₂} [NormedAddCommGroup E] [NormedSpace ℝ E]
          [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type u₃) [TopologicalSpace M]
          [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
          [BoundarylessManifold I M] (o : Manifold.Orientation I M), Module.finrank ℝ E = 3 →
          (∃! x : k, IsValue (lam ∘ₗ HopfAlgebra.antipode k) G t s (Ring.inverse v) M o x) ∧
            ∀ x : k, IsValue (lam ∘ₗ HopfAlgebra.antipode k) G t s (Ring.inverse v) M o x ↔
              IsBottomTangleInvariant k R v lam M o x) ∧
        (∀ x : k, IsValue (lam ∘ₗ HopfAlgebra.antipode k) G t s (Ring.inverse v)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) x ↔
            x = 1) ∧
        ∃ L : A →ₗ[k] A →ₗ[k] k,
          (∀ L' : A →ₗ[k] A →ₗ[k] k, Hopf.IsClaspForm k R L' ↔ L' = L) ∧
          Hopf.IsAdInvariant₂ k L ∧
          Hopf.IsFullTwistForms k R v (L v) (L (Ring.inverse v)) ∧
          (∀ Tp Tm : A →ₗ[k] k, Hopf.IsFullTwistForms k R v Tp Tm →
            Tp = L v ∧ Tm = L (Ring.inverse v)) ∧
          ∀ {E : Type u₁} {H : Type u₂} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type u₃) [TopologicalSpace M]
            [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M),
            Manifold3.IsIntegralHomologySphere I M →
            (∃ (n : ℕ) (w : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ)
                (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
              Diagram.Sliced.IsBottomTangle w n ∧
              Diagram.Sliced.bottomLinkingMatrix w n = 0 ∧
              Diagram.Sliced.IsClosureLink w n K ∧
              Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o) ∧
            ∀ (n : ℕ) (w : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ)
              (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
              Diagram.Sliced.IsBottomTangle w n →
              Diagram.Sliced.bottomLinkingMatrix w n = 0 →
              Diagram.Sliced.IsClosureLink w n K →
              Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o →
              (∀ (n' : ℕ) (w' : List (List Diagram.Elementary)) (ε' : Fin n' → ℤˣ)
                (K' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
                  n'),
                Diagram.Sliced.IsBottomTangle w' n' →
                Diagram.Sliced.bottomLinkingMatrix w' n' = 0 →
                Diagram.Sliced.IsClosureLink w' n' K' →
                Kirby.IsSurgery { toLink := K'.toLink, framing := fun i => (ε' i : ℤ) } M o →
                Hopf.twistFormInvariant k R v (L v) (L (Ring.inverse v)) w ε =
                  Hopf.twistFormInvariant k R v (L v) (L (Ring.inverse v)) w' ε') ∧
              ∀ x : k, IsValue (lam ∘ₗ HopfAlgebra.antipode k) G t s (Ring.inverse v) M o x ↔
                x = Hopf.twistFormInvariant k R v (L v) (L (Ring.inverse v)) w ε := by
  obtain ⟨hv0, hu0, hbij, L, hL, hLad, hLtw, hLT, hLval⟩ :=
    exists_claspForm_twistFormInvariant_eq_surgeryValue k A R v hv hR lam hlam hlam0
  have had := hv.isAdInvariant_of_isLeftIntegralOn hR hlam
  have hG := hv.isUnit_balancingElement.unit_spec
  have hS : IsPresentation [] (fun _ : Fin 0 => (0 : ℤ)) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) :=
    ⟨fun i => i.elim0, _, isClosureLink_nil, Kirby.isSurgery_sphere_of_fin_zero _⟩
  refine ⟨hv0, hu0, hbij, hv.isUnit_balancingElement.unit, hG,
    fun {E H} _ _ _ I M _ _ _ _ _ _ _ o hE => ?_, fun x => ?_, L, hL, hLad, hLtw, hLT,
    fun {E H} _ _ _ I M _ _ _ o hM => ⟨hM.exists_isClosureLink_isSurgery o, ?_⟩⟩
  · obtain ⟨z, h₁, h₂⟩ := FurtherNotions.Hennings.exists_isValue_iff_and_isBottomTangleInvariant_iff
      hv hst hG had hlam hv0 hu0 hE o
    exact ⟨⟨z, (h₁ z).2 rfl, fun y => (h₁ y).1⟩, fun x => (h₁ x).trans (h₂ x).symm⟩
  · obtain ⟨hE, _, _, _, _, -⟩ := HomologySphere.isIntegralHomologySphere_unitSphere
    exact surgeryValue_nil R v lam (fun _ : Fin 0 => (0 : ℤ)) ▸
      FurtherNotions.Hennings.isValue_iff_of_isPresentation hv hst hG had hlam hv0 hu0 hE hS x
  intro n w ε K _ hw hK hs
  obtain ⟨hE, _, _, _, _, -⟩ := hM
  have h₁ : ∀ x : k, IsValue (lam ∘ₗ HopfAlgebra.antipode k) hv.isUnit_balancingElement.unit t s
      (Ring.inverse v) M o x ↔
        x = Hopf.twistFormInvariant k R v (L v) (L (Ring.inverse v)) w ε := fun x =>
    hLval n w ε hw ▸ FurtherNotions.Hennings.isValue_iff_of_isPresentation hv hst hG had hlam hv0 hu0
      hE (w := w) (f := fun i => (ε i : ℤ)) ⟨fun i => by rw [hw]; rfl, K, hK, hs⟩ x
  refine ⟨fun n' w' ε' K' _ hw' hK' hs' => ?_, h₁⟩
  rw [hLval n' w' ε' hw']
  exact ((h₁ _).1 ((FurtherNotions.Hennings.isValue_iff_of_isPresentation hv hst hG had hlam hv0 hu0
    hE ⟨fun i => by rw [hw']; rfl, K', hK', hs'⟩ _).2 rfl)).symm

end Hennings

end
