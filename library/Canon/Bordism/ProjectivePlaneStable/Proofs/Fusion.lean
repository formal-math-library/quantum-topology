/-
The disc bundle less a tube acts as multiplication by the vector of the disc bundle.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.TwoBalls
import Canon.Lemmas.Bordism.GluckCriterion.FusionTube

/-!
# The fusion product of the disc bundle

`S² × D²` less the image of the small tube under the fibre ball acts on `Z(S² × S¹)` as the
product of the fusion algebra by the vector of `S² × D²`.

## Main results

* `BordismB.IsDiscBundleTube.exists_map_eq`: the value of the disc bundle less the tube.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open Set Function Metric Manifold.CircleSurgery
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

universe u

variable {R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {K : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- A diffeomorphism of space supported in the unit ball carries the two standard holes to the
ball of radius `1 / 2000` and to the ball filled by the wide tube. -/
theorem exists_diffeomorph_holes
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    (hK : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (fibreBall K)) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) h ∧
      (∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, h x = x) ∧
      (∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        h (EuclideanSpace.single 0 (-(1 / 2)) + (1 / 4 : ℝ) • v) = (1 / 2000 : ℝ) • v) ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        h (EuclideanSpace.single 0 (1 / 2) + (1 / 4 : ℝ) • v) = tubeRadial R K ((3 : ℝ) • v) := by
  obtain ⟨σ, hσd, hσi, hσo, hσn, hσ1⟩ := Manifold.exists_ballShrink (n := 2)
  obtain ⟨hφd, hφi, hφo⟩ := tubeRadial_spec hR hK
  have hcomp : ∀ (c : EuclideanSpace ℝ (Fin 3)) {s : ℝ}, 0 < s →
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ((fun v => c + s • v) ∘ σ) ∧
        Injective ((fun v => c + s • v) ∘ σ) ∧
        (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
          ((fun v => c + s • v) ∘ σ) := fun c s hs => by
    obtain ⟨hd, hi, ho⟩ := Manifold.homothety_translate_spec c hs
    exact ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hσd v) (hd _), hi.comp hσi,
      fun v => Manifold.Orientation.PreservesAt.comp (ho _) (hσo v)
        ((hd _).contMDiffAt.mdifferentiableAt (by simp))
        ((hσd v).contMDiffAt.mdifferentiableAt (by simp))⟩
  obtain ⟨hd₁, hi₁, ho₁⟩ := hcomp (EuclideanSpace.single 0 (-(1 / 2))) (s := 1 / 4) (by norm_num)
  obtain ⟨hd₂, hi₂, ho₂⟩ := hcomp (EuclideanSpace.single 0 (1 / 2)) (s := 1 / 4) (by norm_num)
  obtain ⟨hd₁', hi₁', ho₁'⟩ := hcomp 0 (s := 1 / 2000) (by norm_num)
  obtain ⟨hd₃, hi₃, ho₃⟩ := hcomp 0 (s := 3) (by norm_num)
  have hnear : ∀ (c : EuclideanSpace ℝ (Fin 3)) v,
      ‖c + (1 / 4 : ℝ) • σ v - c‖ < 1 / 2 := fun c v => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith [hσn v]
  have hin : ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ = 1 / 2 → ∀ v,
      c + (1 / 4 : ℝ) • σ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun c hc v => by
    rw [mem_ball_zero_iff]
    linarith [norm_sub_norm_le (c + (1 / 4 : ℝ) • σ v) c, hnear c v]
  have h3 : ∀ v, ‖(0 : EuclideanSpace ℝ (Fin 3)) + (3 : ℝ) • σ v‖ ≤ 6 := fun v => by
    rw [zero_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith [hσn v]
  have h0 : ∀ v, ‖(0 : EuclideanSpace ℝ (Fin 3)) + (1 / 2000 : ℝ) • σ v‖ < 1 / 1000 := fun v => by
    rw [zero_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2000)]
    linarith [hσn v]
  obtain ⟨h, ⟨S, -, hSB, hhS⟩, hho, hh₁, hh₂⟩ :=
    Manifold.exists_diffeomorph_eqOn_two_balls (n := 3) (r := 1 / 2000) (by norm_num) (by norm_num)
      hd₁ hi₁ ho₁ hd₂ hi₂ ho₂
      (by
        rw [Set.disjoint_left]
        rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
        have e1 := hnear (EuclideanSpace.single 0 (-(1 / 2))) v
        have e2 := hnear (EuclideanSpace.single 0 (1 / 2)) w
        simp only [Function.comp_apply] at hw
        rw [hw] at e2
        have e3 : ‖(EuclideanSpace.single 0 (-(1 / 2)) : EuclideanSpace ℝ (Fin 3)) -
            EuclideanSpace.single 0 (1 / 2)‖ = 1 := by
          rw [← PiLp.single_sub]
          simp
          norm_num
        linarith [norm_sub_le_norm_sub_add_norm_sub
          (EuclideanSpace.single 0 (-(1 / 2)) : EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace.single 0 (-(1 / 2)) + (1 / 4 : ℝ) • σ v)
          (EuclideanSpace.single 0 (1 / 2)), norm_sub_rev
          (EuclideanSpace.single 0 (-(1 / 2)) : EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace.single 0 (-(1 / 2)) + (1 / 4 : ℝ) • σ v)])
      (range_subset_iff.2 fun v => hin _ (by simp) v)
      (range_subset_iff.2 fun v => hin _ (by simp) v)
      hd₁' hi₁' ho₁' (b₂' := tubeRadial R K ∘ ((fun v => 0 + (3 : ℝ) • v) ∘ σ))
      (fun v => IsLocalDiffeomorphAt.comp _ _ (hd₃ v) (hφd _)) (hφi.comp hi₃)
      (fun v => Manifold.Orientation.PreservesAt.comp (hφo _) (ho₃ v)
        ((hφd _).contMDiffAt.mdifferentiableAt (by simp))
        ((hd₃ v).contMDiffAt.mdifferentiableAt (by simp)))
      (by
        rw [Set.disjoint_left]
        rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
        have e1 := (norm_tubeRadial_bounds R K (h3 w)).1
        simp only [Function.comp_apply] at hw
        rw [hw] at e1
        linarith [h0 v])
      (range_subset_iff.2 fun v => by
        rw [mem_ball_zero_iff]
        linarith [show ‖((fun v => 0 + (1 / 2000 : ℝ) • v) ∘ σ) v‖ < 1 / 1000 from h0 v])
      (range_subset_iff.2 fun v => by
        rw [mem_ball_zero_iff]
        linarith [show ‖(tubeRadial R K ∘ ((fun v => 0 + (3 : ℝ) • v) ∘ σ)) v‖ ≤ 13 / 64 from
          (norm_tubeRadial_bounds R K (h3 v)).2])
      (by
        rw [image_comp, image_congr (fun v hv => hσ1 v (mem_closedBall_zero_iff.1 hv)), image_id']
        ext x
        rw [mem_closedBall_zero_iff]
        constructor
        · rintro ⟨v, hv, rfl⟩
          rw [mem_closedBall_zero_iff] at hv
          dsimp only
          rw [zero_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2000)]
          linarith
        · intro hx
          refine ⟨(2000 : ℝ) • x, ?_, by simp [smul_smul]⟩
          rw [mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2000)]
          linarith)
  refine ⟨h, hho, fun x hx => hhS x fun hc => hx (hSB hc), fun v hv => ?_, fun v hv => ?_⟩
  · have e := hh₁ v hv
    simpa only [Function.comp_apply, hσ1 v (mem_closedBall_zero_iff.1 hv), zero_add] using e
  · have e := hh₂ v hv
    simpa only [Function.comp_apply, hσ1 v (mem_closedBall_zero_iff.1 hv), zero_add] using e

/-- **`S² × D²` less the tube in the fibre ball acts as multiplication by the vector of
`S² × D²`.** -/
theorem IsDiscBundleTube.exists_map_eq {k : Type u} [CommRing k] (Z : TQFT 3 (ModuleCat.{u} k))
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    (hK : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (fibreBall K))
    {W : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold}
    {i₀ : W.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hW : IsDiscBundle W i₀)
    {C : BordismB SphereCircle.manifold SphereCircle.manifold}
    {ι : C.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hC : IsDiscBundleTube R K C ι) :
    ∃ (P : BordismB (SphereCircle.manifold.sum SphereCircle.manifold) SphereCircle.manifold)
      (iP : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle),
      IsPantsTimesCircle P SphereCircle.prod iP ∧
      ∀ x : Z.obj SphereCircle.manifold,
        (Z.map (Hom.mk C : SphereCircle.manifold ⟶ SphereCircle.manifold)).hom x =
          (μ Z.toFunctor SphereCircle.manifold SphereCircle.manifold ≫ Z.map (Hom.mk P :
              SphereCircle.manifold ⊗ SphereCircle.manifold ⟶ SphereCircle.manifold)).hom
            ((ε Z.toFunctor ≫
              Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ SphereCircle.manifold)).hom
                (1 : k) ⊗ₜ[k] x) := by
  obtain ⟨h, hho, hhK, hl, hr⟩ := exists_diffeomorph_holes hR hK
  obtain ⟨P, iP, hP, hcomp⟩ := hC.exists_comp_eq hR hK hW hho hhK hl hr
  refine ⟨P, iP, hP, fun x => ?_⟩
  let L : SphereCircle.manifold ⟶ SphereCircle.manifold ⊗ SphereCircle.manifold :=
    Hom.mk ((W.sum (cylinder SphereCircle.manifold)).relabelIn
      (ClosedOrientedManifold.emptySum SphereCircle.manifold).symm (preserves_emptySum_symm _))
  let M : SphereCircle.manifold ⊗ SphereCircle.manifold ⟶ SphereCircle.manifold := Hom.mk P
  have e : (Hom.mk C : SphereCircle.manifold ⟶ SphereCircle.manifold) = L ≫ M := hcomp
  rw [e]
  refine (congrArg (fun φ : Z.obj SphereCircle.manifold ⟶ Z.obj SphereCircle.manifold => φ.hom x)
    (Z.toFunctor.map_comp L M)).trans ?_
  exact congrArg (Z.map M).hom
    (TQFT.map_mk_sum_cylinder_apply Z W (preserves_emptySum_symm _) x)

end BordismB
