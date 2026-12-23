/-
Tubes about the regular zeros of a complex function on a 3-manifold.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Bordism.CircleParam
import Canon.Lemmas.CassonGordon.Bordism.SectionPair
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Circle tubes about regular zeros

Regular zeros of a complex function on an open part of a closed oriented 3-manifold, with compact
sublevel sets, are finitely many circles, with disjoint oriented tubes `ℝ² × S¹`.

## Main results

* `Knot.CassonGordon.exists_circleTubes`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module BordismB

noncomputable section

namespace Knot.CassonGordon

/-- **The tubes about the zeros.** -/
theorem exists_circleTubes (N : ClosedOrientedManifold 3)
    (M₀ : TopologicalSpace.Opens N.carrier) (g : M₀ → ℂ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (hK : ∀ r : ℝ, IsCompact {x | ‖g x‖ ≤ r})
    (hreg : ∀ x, g x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x))
    (oV : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    ∃ (n : ℕ) (τ : Fin n → EuclideanSpace ℝ (Fin 2) × Circle → N.carrier),
      (∀ k k' q q', τ k q = τ k' q' → k = k' ∧ q = q') ∧
      (∀ k q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (τ k) q) ∧
      (∀ k q, (oV.prod Surface.circleOrientation).PreservesAt N.orientation (τ k) q) ∧
      ∀ x : M₀, g x = 0 ↔ ∃ k θ, τ k (0, θ) = x := by
  let f : Fin 2 → M₀ → ℝ := Manifold.reImParts g
  have hf : Manifold.IsRegularZeroSet (𝓡 3) 1 f := Manifold.isRegularZeroSet_reImParts hg hreg
  have hK' : IsCompact {x | ∀ l, |f l x| ≤ 1} := by
    refine (hK 2).of_isClosed_subset ?_ fun x hx => ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun l => isClosed_le (hf.contMDiff l).continuous.abs continuous_const
    · have h0 : |(g x).re| ≤ 1 := hx 0
      have h1 : |(g x).im| ≤ 1 := hx 1
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have : SecondCountableTopology N.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : LocallyCompactSpace N.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : LocallyCompactSpace M₀ := M₀.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace M₀ := sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ := hf.chartedSpace
  have := hf.isManifold
  obtain ⟨η, T, hη, -, -, hT0, hTd, hTi, -, -⟩ :=
    hf.exists_tube one_pos hK' fun x _ => BoundarylessManifold.isInteriorPoint
  have hZc : IsCompact (Manifold.zeroSet f) :=
    hK'.of_isClosed_subset hf.isClosed fun x hx l => by rw [hx l, abs_zero]; exact zero_le_one
  have : CompactSpace (Manifold.zeroSet f) := isCompact_iff_compactSpace.1 hZc
  have : LocallyConnectedSpace (Manifold.zeroSet f) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) (Manifold.zeroSet f)
  have : IsManifold (𝓡 3) 1 N.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 1) 1 Circle := IsManifold.of_le (n := ∞) (by simp)
  have hTd' : ∀ q, (∀ l, |q.1 l| < η) → IsLocalDiffeomorphAt
      (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) (𝓡 3) ∞ (fun q => (T q : N.carrier)) q := fun q hq =>
    IsLocalDiffeomorphAt.comp (𝓡 3) N.carrier (hTd q hq)
      (Manifold.isLocalDiffeomorph_subtype_val M₀ (T q))
  obtain ⟨R, -⟩ := Manifold.Orientation.exists_preservesAt_cube_prod N.orientation
    (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 2 → ℝ) (finBasis ℝ (Fin 2 → ℝ)).orientation) hη hTd'
  let Z : ClosedOrientedManifold 1 := { carrier := Manifold.zeroSet f, orientation := R }
  have : Finite (ConnectedComponents Z.carrier) :=
    finite_of_compact_of_discrete (X := ConnectedComponents (Manifold.zeroSet f))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents Z.carrier)
  choose φ hφ using fun k : Fin n => ClosedOrientedManifold.exists_isParam Z (e.symm k)
  obtain ⟨sq, hsq, hsq0, hsqη, hsqi, hsqb⟩ := Manifold.exists_squash_cube 2 hη
  let eV : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ
  let Φ : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) := fun v => sq (eV v)
  have hΦd : ∀ v, IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, Fin 2 → ℝ) ∞ Φ v := fun v =>
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) (eV.toDiffeomorph.isLocalDiffeomorph v)
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.Eventually.of_forall fun y => hsq.contMDiff.contMDiffAt)
        (by rw [mfderiv_eq_fderiv]; exact hsqb _))
  let τ₀ : Fin n → EuclideanSpace ℝ (Fin 2) × Circle → N.carrier :=
    fun k q => (T (Φ q.1, φ k q.2) : N.carrier)
  have hd : ∀ k q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (τ₀ k) q := fun k q =>
    IsLocalDiffeomorphAt.comp (𝓡 3) N.carrier
      ((hΦd q.1).prodMap ((hφ k).isLocalDiffeomorph q.2)) (hTd' _ fun l => hsqη _ l)
  have hi : ∀ k k' q q', τ₀ k q = τ₀ k' q' → k = k' ∧ q = q' := fun k k' q q' h => by
    have h1 := Prod.mk.inj (hTi (x₁ := (Φ q.1, φ k q.2)) (fun l => hsqη _ l)
      (x₂ := (Φ q'.1, φ k' q'.2)) (fun l => hsqη _ l) (Subtype.val_injective h))
    obtain rfl : k = k' := e.symm.injective
      (((hφ k).eq_mk q.2).trans ((congrArg _ h1.2).trans ((hφ k').eq_mk q'.2).symm))
    exact ⟨rfl, Prod.ext (eV.injective (hsqi h1.1)) ((hφ k).injective h1.2)⟩
  have hzero : ∀ x : M₀, g x = 0 ↔ ∃ k θ, τ₀ k (0, θ) = x := fun x => by
    have hΦ0 : Φ 0 = 0 := by simp only [Φ, map_zero, hsq0]
    refine ⟨fun hx => ?_, ?_⟩
    · let z : Z.carrier := ⟨x, Manifold.mem_zeroSet_reImParts.2 hx⟩
      obtain ⟨θ, hθ⟩ : z ∈ range (φ (e (ConnectedComponents.mk z))) := by
        rw [(hφ _).range_eq]
        exact (e.symm_apply_apply _).symm
      refine ⟨e (ConnectedComponents.mk z), θ, ?_⟩
      show (T (Φ 0, φ _ θ) : N.carrier) = x
      rw [hΦ0, hθ]
      exact congrArg Subtype.val (hT0 z)
    · rintro ⟨k, θ, h⟩
      have h' : (φ k θ).1 = x := by
        rw [← hT0 (φ k θ), ← hΦ0]
        exact Subtype.val_injective h
      exact h' ▸ Manifold.mem_zeroSet_reImParts.1 (φ k θ).2
  -- the sense of every circle
  let inv : Circle → Circle := fun z => z⁻¹
  have hinv : ∀ z, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ inv z :=
    (Diffeomorph.mk (Equiv.inv Circle) (contMDiff_inv (𝓡 1) ∞) (contMDiff_inv (𝓡 1) ∞) :
      Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle).isLocalDiffeomorph
  have hsense : ∀ k, ∃ σ : Circle → Circle, Injective σ ∧ Surjective σ ∧
      (∀ z, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ σ z) ∧
      ∀ q, (oV.prod Surface.circleOrientation).PreservesAt N.orientation
        (fun q => τ₀ k (q.1, σ q.2)) q := fun k => by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (oV.prod Surface.circleOrientation) N.orientation (n := ∞) (by simp) isPreconnected_univ
      (fun q _ => hd k q) with h | h
    · exact ⟨id, injective_id, surjective_id,
        (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph, fun q => h q (mem_univ _)⟩
    · refine ⟨inv, inv_injective, fun z => ⟨z⁻¹, inv_inv z⟩, hinv, fun q => ?_⟩
      have h2 : (oV.prod (-Surface.circleOrientation)).PreservesAt N.orientation (τ₀ k)
          (q.1, inv q.2) := by
        rw [Manifold.Orientation.prod_neg, Manifold.Orientation.preservesAt_neg_left_iff]
        exact h (q.1, inv q.2) (mem_univ _)
      exact Manifold.Orientation.PreservesAt.comp (g := τ₀ k)
        (f := Prod.map id inv) h2
        ((Manifold.Orientation.preservesAt_id oV q.1).prodMap
          (Surface.reverses_circleOrientation_inv q.2) mdifferentiableAt_id
          ((hinv q.2).mdifferentiableAt (by simp)))
        ((hd k _).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMap ((hinv q.2).mdifferentiableAt (by simp)))
  choose σ hσi hσs hσd hσo using hsense
  refine ⟨n, fun k q => τ₀ k (q.1, σ k q.2), fun k k' q q' h => ?_, fun k q =>
      IsLocalDiffeomorphAt.comp (𝓡 3) N.carrier
        (((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1).prodMap (hσd k q.2)) (hd k _),
    hσo, fun x => (hzero x).trans ⟨?_, ?_⟩⟩
  · obtain ⟨rfl, h'⟩ := hi _ _ _ _ h
    exact ⟨rfl, Prod.ext (Prod.mk.inj h').1 (hσi k (Prod.mk.inj h').2)⟩
  · rintro ⟨k, θ, h⟩
    obtain ⟨θ', rfl⟩ := hσs k θ
    exact ⟨k, θ', h⟩
  · rintro ⟨k, θ, h⟩
    exact ⟨k, σ k θ, h⟩

end Knot.CassonGordon
