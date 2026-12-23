/-
Presentations of one manifold with signatures that differ by one.
-/
import Canon.Bridge.Proofs.Export.FiniteType.BlowUpClosure
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Book
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.Kirby.CurlDisc
import Canon.Lemmas.Kirby.SplitUnknotSphere
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgeryMove

/-!
# A curl beside a presentation

Two more strands with one crossing of them on the right of a word close to a curl beside the
closure, framed by the sign of the crossing.  So the new word presents the same manifold and the
signature changes by one.

## Main results

* `FieldTheoryResults.Orbifold.exists_withCurl_isClosureSurgery`: the curl beside a presentation.
* `FieldTheoryResults.Orbifold.exists_presentations_signature`: two open books of one closed connected
  manifold, on at least two strands, with signatures that differ by one.
-/

open scoped Manifold ContDiff
open Metric Set
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open ReshetikhinTuraev.braidClosureValue (signature)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {w : List (Fin (n - 1) × Bool)}

/-- **A curl beside a presentation**: some word with two more strands and one crossing of them
presents the same manifold, its signature being larger or smaller by one. -/
theorem exists_withCurl_isClosureSurgery [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (h : Braid.IsClosureSurgery w M o) : ∃ b : Bool,
      Braid.IsClosureSurgery (Canon.BraidWord.withCurl w b) M o ∧
        signature (Canon.BraidWord.withCurl w b) = signature w + cond b 1 (-1) := by
  obtain ⟨m, L, e, ⟨f, L₀, hf, hiso, he, hfr⟩, hs⟩ := h
  let A : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m :=
    ⟨L₀.toSphere, L.framing⟩
  have hA : Braid.IsFramedClosure w A e :=
    ⟨f, L₀, hf, Knot.Link.IsotopicB.refl _, he, hfr⟩
  have hsA : Kirby.IsSurgery A M o :=
    hs.of_isotopicB ⟨Equiv.refl _, fun _ => false, hiso, fun _ => rfl⟩
  obtain ⟨a, -, h3, -, hblow, -⟩ :=
    Kirby.exists_isBlowUp_curl hf.isProjectionOf_planeDiagram
  let B : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1) :=
    Knot.IntFramedLink.toSphere ⟨Knot.curl.consKnot a L₀ h3, Fin.cons 1 L.framing⟩
  have hAB : Kirby.IsBlowUp A B :=
    (Kirby.isBlowUp_toSphere_iff ⟨L₀, L.framing⟩ _).2 (hblow L.framing)
  obtain ⟨b, B', e', hBB', hcl, -, hp, hn⟩ := Export.exists_isFramedClosure_of_isBlowUp hA hAB
  obtain ⟨F, u, hAF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne A
  obtain ⟨G, v, hBG⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne B
  obtain ⟨X, hX⟩ := F.exists_isSurgeryPresentation
  obtain ⟨N, hNG, hBN⟩ := Kirby.exists_isSurgery_and_isSurgeryPresentation hBG
  have hFG : F.IsBlowUp G := hAB.isBlowUp_ofPeriodOne hAF hBG
  have hMN : Canon.AreOrientedHomeomorphic o.toOther N.orientation :=
    (hsA.areOrientedHomeomorphic_of_isSurgeryPresentation hX hAF).trans
      (hFG.areOrientedHomeomorphic hX hNG)
  obtain ⟨g, hg⟩ := hMN.symm
  have : ConnectedSpace N.carrier := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨φ, hφ⟩ := Canon.exists_diffeomorph_of_homeomorph N.orientation o.toOther g hg
  have hd : (Manifold.Orientation.ofOther N.orientation).Diffeomorphic o :=
    ⟨φ, (Manifold.Orientation.preserves_toOther_iff _ _ φ).1
      (by rw [Manifold.Orientation.toOther_ofOther]; exact hφ)⟩
  have hBM : Kirby.IsSurgery B M o := hBN.of_diffeomorphic hd
  refine ⟨b, ⟨_, _, e', hcl, hBM.of_isotopicB hBB'⟩, ?_⟩
  have hp' := hcl.posInertia_linkingMatrix.trans hBB'.posInertia_linkingMatrix_eq
  have hn' := hcl.negInertia_linkingMatrix.trans hBB'.negInertia_linkingMatrix_eq
  simp only [signature, Matrix.signature]
  rw [hp', hn', hp, hn, hA.posInertia_linkingMatrix, hA.negInertia_linkingMatrix]
  cases b <;> simp <;> ring

/-- A word that presents a manifold gives surgery data with trivial labels. -/
theorem isXBraidSurgery_punit_of_isClosureSurgery [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (h : Braid.IsClosureSurgery w M o) :
    IsXBraidSurgery punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit) o
      (ContinuousMap.const M PUnit.unit) := by
  obtain ⟨m, L₀, e, ⟨f, L, hL, hiso, he, hfr⟩, hs⟩ := h
  obtain ⟨T₀, ε, -, -, hT₀, hlk, -⟩ := exists_roundTube hL
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    T₀.toSphere hT₀ (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  have hS : Kirby.IsSurgery ⟨L.toSphere, L₀.framing⟩ N.carrier N.orientation :=
    Lescop.isSurgery_of_isOrientedDehnSurgery_tube hN fun i => by
      rw [add_zero, hlk i, hfr i, he i]
  have hs' : Kirby.IsSurgery ⟨L.toSphere, L₀.framing⟩ M o :=
    hs.of_isotopicB ⟨Equiv.refl _, fun _ => false, hiso, fun _ => rfl⟩
  have : ConnectedSpace N.carrier := hS.connectedSpace
  obtain ⟨g, hg⟩ := hS.areOrientedHomeomorphic hs'
  obtain ⟨Φ, hΦ⟩ :=
    Canon.exists_diffeomorph_of_homeomorph N.orientation.toOther o.toOther g hg
  obtain ⟨σ, hσ⟩ :=
    (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  refine ⟨wordRow_slotRow_punit w _ _, m, f, L, T₀.toSphere, fun y => Φ (σ y), hL, hlk,
    hσ.comp_diffeomorph Φ ((Manifold.Orientation.preserves_toOther_iff _ _ Φ).1 hΦ),
    ContinuousMap.const M PUnit.unit, ContinuousMap.Homotopic.refl _, fun a =>
      ⟨Path.refl _, fun s => rfl, rfl⟩⟩

/-- **Two open books with signatures that differ by one**: every closed connected cobordism
between empty surfaces has two open books without labels on at least two strands, the signature
of the one word being that of the other plus one. -/
theorem exists_presentations_signature {A A' : BordismB.ClosedOrientedManifold 2}
    [IsEmpty A.carrier] [IsEmpty A'.carrier] (W : BordismB A A') [ConnectedSpace W.carrier] :
    ∃ (n₀ n₁ : ℕ) (w₀ : List (Fin (n₀ - 1) × Bool)) (w₁ : List (Fin (n₁ - 1) × Bool)),
      2 ≤ n₀ ∧ 2 ≤ n₁ ∧ signature w₁ = signature w₀ + 1 ∧
      Nonempty (Presentation punitGroupEquiv w₀ (fun _ => PUnit.unit) (fun _ => PUnit.unit)
        W.orientation (ContinuousMap.const W.carrier PUnit.unit)) ∧
      Nonempty (Presentation punitGroupEquiv w₁ (fun _ => PUnit.unit) (fun _ => PUnit.unit)
        W.orientation (ContinuousMap.const W.carrier PUnit.unit)) := by
  obtain ⟨N, hN, φ, hφ⟩ := W.exists_partModel ⊤ (by simp) (by simpa using isConnected_univ)
  let ι : (⊤ : TopologicalSpace.Opens W.carrier) ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := Manifold.contMDiff_opens_iff.2 contMDiff_id }
  have hι : (W.orientation.restrictOpens ⊤).Preserves W.orientation ι :=
    W.orientation.restrictOpens_preserves ⊤
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)},
      Braid.IsClosureSurgery w N.carrier N.orientation →
      Nonempty (Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
        W.orientation (ContinuousMap.const W.carrier PUnit.unit)) := fun {n w} hw => by
    obtain ⟨h, m, g, L, T, σ, hL, hlk, hσ, -⟩ := isXBraidSurgery_punit_of_isClosureSurgery hw
    exact nonempty_presentation _ w _ _ _ _ ⟨h, m, g, L, T, fun y => ι (φ.symm (σ y)), hL,
      hlk, (hσ.comp_diffeomorph φ.symm hφ.diffeomorph_symm).comp_diffeomorph ι hι,
      _, ContinuousMap.Homotopic.refl _, fun a => ⟨Path.refl _, fun s => rfl, rfl⟩⟩
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosureSurgery N.orientation
  obtain ⟨b, hw₁, -⟩ := exists_withCurl_isClosureSurgery hw
  obtain ⟨c, hw₂, hσ⟩ := exists_withCurl_isClosureSurgery hw₁
  cases c with
  | true => exact ⟨_, _, _, _, by omega, by omega, hσ, key hw₁, key hw₂⟩
  | false =>
    exact ⟨_, _, _, _, by omega, by omega, by rw [hσ]; simp, key hw₂, key hw₁⟩

end FieldTheoryResults.Orbifold

end
