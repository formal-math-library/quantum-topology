/-
Motions of a contact manifold that separate closed orbits.
-/
import Canon.Lemmas.Manifold3.ReebClosed
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Motions along frames of the contact planes

A motion that starts with a velocity in the contact planes, without zeros on a closed orbit, moves
this orbit off itself and off every other closed orbit.

## Main definitions

* `EmbeddedContact.IsMotion f X`: a family of motions `f` with initial velocities `X`.

## Main results

* `EmbeddedContact.IsMotion.scale`, `EmbeddedContact.IsMotion.comp`: velocities are scaled and
  added.
* `EmbeddedContact.IsMotion.contMDiff_velocity`: velocities are smooth.
* `EmbeddedContact.eventually_forall_ne`: the moved orbits are disjoint.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A family of motions of `M`, with parameter the second variable, which start at time zero at the
identity with the velocities `X`. -/
structure IsMotion (f : ℝ × ℝ × M → M) (X : ℝ → (x : M) → TangentSpace (𝓡 3) x) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) (𝓡 3) ∞ f
  map_zero (s : ℝ) (x : M) : f (0, s, x) = x
  velocity (s : ℝ) (x : M) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun ε => f (ε, s, x)) 0
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from X s x))

variable {f g : ℝ × ℝ × M → M} {X Y : ℝ → (x : M) → TangentSpace (𝓡 3) x}

/-- The motion that moves nothing. -/
theorem isMotion_id : IsMotion (fun p : ℝ × ℝ × M => p.2.2) fun _ _ => 0 where
  contMDiff := contMDiff_snd.comp contMDiff_snd
  map_zero _ _ := rfl
  velocity _ x := (hasMFDerivAt_const x (0 : ℝ)).congr_mfderiv
    (ContinuousLinearMap.ext fun r =>
      (smul_zero (A := EuclideanSpace ℝ (Fin 3)) (show ℝ from r)).symm)

/-- A change of the speed of a motion. -/
theorem IsMotion.scale (hf : IsMotion f X) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsMotion (fun p => f (c p.2.1 * p.1, p.2)) fun s x => c s • X s x where
  contMDiff := hf.contMDiff.comp
    (((hc.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).mul contMDiff_fst).prodMk
      contMDiff_snd)
  map_zero s x := by simp only [mul_zero, hf.map_zero]
  velocity s x := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun ε : ℝ => c s * ε) 0
        (c s • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).const_mul (c s)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun ε => f (ε, s, x)) (c s * 0)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from X s x)) := by
      rw [mul_zero]
      exact hf.velocity s x
    refine (h2.comp (0 : ℝ) h1).congr_mfderiv (ContinuousLinearMap.ext fun r => ?_)
    obtain ⟨r, rfl⟩ : ∃ r' : ℝ, r' = r := ⟨r, rfl⟩
    exact (smul_smul (c s) r (show EuclideanSpace ℝ (Fin 3) from X s x)).symm.trans
      (smul_comm _ _ _)

/-- Motions after each other add their velocities. -/
theorem IsMotion.comp (hf : IsMotion f X) (hg : IsMotion g Y) :
    IsMotion (fun p => g (p.1, p.2.1, f p)) fun s x => X s x + Y s x where
  contMDiff := hg.contMDiff.comp
    (contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk hf.contMDiff))
  map_zero s x := by simp only [hf.map_zero, hg.map_zero]
  velocity s x := by
    have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) (𝓡 3) g (0, s, x) :=
      hg.contMDiff.mdifferentiableAt (by simp)
    let A : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) (𝓡 3) g (0, s, x)
    have hA : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) (𝓡 3) g (0, s, x) A :=
      hd.hasMFDerivAt
    have h1 : ∀ r : ℝ, A (r, 0, 0) = r • (show EuclideanSpace ℝ (Fin 3) from Y s x) := fun r =>
      DFunLike.congr_fun (hasMFDerivAt_unique (hA.comp (0 : ℝ) ((hasMFDerivAt_id (0 : ℝ)).prodMk
        ((hasMFDerivAt_const s (0 : ℝ)).prodMk (hasMFDerivAt_const x (0 : ℝ)))))
          (hg.velocity s x)) r
    have h2 : ∀ w : EuclideanSpace ℝ (Fin 3), A (0, 0, w) = w := fun w => by
      have h := hA.comp x ((hasMFDerivAt_const (0 : ℝ) x).prodMk
        ((hasMFDerivAt_const s x).prodMk (hasMFDerivAt_id x)))
      have e : (g ∘ fun y : M => ((0 : ℝ), s, y)) = id := funext (hg.map_zero s)
      exact DFunLike.congr_fun (hasMFDerivAt_unique (e ▸ h) (hasMFDerivAt_id x)) w
    have hA' : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) (𝓡 3) g (0, s, f (0, s, x)) A := by
      rw [hf.map_zero]
      exact hA
    refine (hA'.comp (0 : ℝ) ((hasMFDerivAt_id (0 : ℝ)).prodMk
      ((hasMFDerivAt_const s (0 : ℝ)).prodMk (hf.velocity s x)))).congr_mfderiv
        (ContinuousLinearMap.ext fun r => ?_)
    obtain ⟨r, rfl⟩ : ∃ r' : ℝ, r' = r := ⟨r, rfl⟩
    change A (r, 0, r • (show EuclideanSpace ℝ (Fin 3) from X s x)) =
      r • ((show EuclideanSpace ℝ (Fin 3) from X s x) + (show EuclideanSpace ℝ (Fin 3) from Y s x))
    have h3 : ∀ w : EuclideanSpace ℝ (Fin 3), A (r, 0, w) = A (r, 0, 0) + A (0, 0, w) := fun w => by
      rw [← map_add]
      simp
    rw [h3, h1, h2, smul_add, add_comm]

variable [IsManifold (𝓡 3) ∞ M]

/-- The initial velocity of a motion is a smooth vector field. -/
theorem IsMotion.contMDiff_velocity (hf : IsMotion f X) (s : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X s x⟩ : TangentBundle (𝓡 3) M) := by
  let F : ℝ × M → M := fun p => f (p.1, s, p.2)
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F :=
    hf.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent (𝓡 3).tangent ∞
      (tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) F) := hFs.contMDiff_tangentMap (by simp)
  have hι : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞ fun x : M =>
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 3) M).symm
        ((⟨0, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ), (Bundle.zeroSection (EuclideanSpace ℝ (Fin 3))
          (TangentSpace (𝓡 3) : M → Type _) x)) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)))
  refine (hF.comp hι).congr fun x => ?_
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) F (0, x) :=
    hFs.mdifferentiable (by simp) _
  have hm := mfderiv_prod_eq_add_apply hd (v := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))))
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F (t, x)) 0 (1 : ℝ) = X s x := by
    rw [(hf.velocity s x).mfderiv]
    exact one_smul ℝ (show EuclideanSpace ℝ (Fin 3) from X s x)
  have hx : F (0, x) = x := hf.map_zero s x
  refine Bundle.TotalSpace.ext hx.symm (heq_of_eq ?_)
  refine hv.symm.trans (Eq.trans ?_ hm.symm)
  exact (add_zero _).symm.trans (congrArg (_ + ·) (_root_.map_zero _).symm)

/-- To first order a motion moves the points near `x₀`, read in the chart there, by the velocity
at `x₀`. -/
theorem IsMotion.eventually_norm_le (h : IsMotion f X) (s₀ : ℝ) (x₀ : M) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℝ × ℝ × M in 𝓝 (0, s₀, x₀),
      ‖extChartAt (𝓡 3) x₀ (f q) - extChartAt (𝓡 3) x₀ q.2.2 -
        q.1 • (show EuclideanSpace ℝ (Fin 3) from X s₀ x₀)‖ ≤ η * |q.1| := by
  set e := extChartAt (𝓡 3) x₀
  let F : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => e (f (p.1, p.2.1, e.symm p.2.2))
  have hz₀ : e.symm (e x₀) = x₀ := e.left_inv (mem_extChartAt_source x₀)
  have hF : ContDiffAt ℝ ∞ F (0, s₀, e x₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
        (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => e.symm p.2.2) (0, s₀, e x₀) :=
      ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))).comp (0, s₀, e x₀)
        (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt
    have h2 := h.contMDiff.contMDiffAt.comp (0, s₀, e x₀)
      (contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt.prodMk h1))
    refine ContMDiffAt.comp (0, s₀, e x₀) (I' := 𝓡 3) (g := e) ?_ h2
    refine contMDiffAt_extChartAt' ?_
    simp only [h.map_zero, hz₀]
    exact mem_chart_source _ x₀
  have hd := hF.hasStrictFDerivAt (by simp)
  set L := fderiv ℝ F (0, s₀, e x₀)
  have hL : ∀ ε : ℝ, L (ε, 0) = ε • (show EuclideanSpace ℝ (Fin 3) from X s₀ x₀) := fun ε => by
    have h1 := (h.velocity s₀ x₀).2
    simp only [writtenInExtChartAt, h.map_zero, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, id_eq,
      Function.comp_id] at h1
    have h2 : HasFDerivAt (fun ε : ℝ => F (ε, s₀, e x₀)) (L.comp
        (ContinuousLinearMap.inl ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 3)))) 0 :=
      HasFDerivAt.comp (g := F) (f := fun ε : ℝ => (ε, s₀, e x₀)) 0 hd.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (s₀, e x₀))
    simp only [F, hz₀] at h2
    exact DFunLike.congr_fun (h2.unique (h1.hasFDerivAt univ_mem)) ε
  have hnear : Tendsto (fun q : ℝ × ℝ × M => (((q.1, q.2.1, e q.2.2), (0, q.2.1, e q.2.2)) :
      (ℝ × ℝ × EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ × EuclideanSpace ℝ (Fin 3))))
      (𝓝 (0, s₀, x₀)) (𝓝 ((0, s₀, e x₀), (0, s₀, e x₀))) := by
    have he : ContinuousAt (fun q : ℝ × ℝ × M => e q.2.2) (0, s₀, x₀) :=
      (continuousAt_extChartAt x₀).comp (f := fun q : ℝ × ℝ × M => q.2.2) (x := (0, s₀, x₀))
        (continuous_snd.comp continuous_snd).continuousAt
    exact ((continuousAt_fst.prodMk ((continuous_fst.comp continuous_snd).continuousAt.prodMk
      he)).prodMk (continuousAt_const.prodMk
        ((continuous_fst.comp continuous_snd).continuousAt.prodMk he)))
  filter_upwards [hnear.eventually ((hd.isLittleO.def hη)),
    (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (x := (0, s₀, x₀))
      (extChartAt_source_mem_nhds (I := 𝓡 3) x₀)] with q hq hqs
  have hqx : e.symm (e q.2.2) = q.2.2 := e.left_inv hqs
  simp only [F, hqx, h.map_zero, Prod.mk_sub_mk, sub_self, sub_zero, hL] at hq
  refine hq.trans_eq (congrArg (η * ·) ?_)
  simp [Prod.norm_def]

omit [IsManifold (𝓡 3) ∞ M] in
/-- To first order a `C¹` curve moves by its velocity, read in a chart. -/
theorem eventually_norm_curve_le {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ) (t₀ : ℝ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, t₀),
      ‖extChartAt (𝓡 3) (γ t₀) (γ q.1) - extChartAt (𝓡 3) (γ t₀) (γ q.2) - (q.1 - q.2) •
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t₀ (1 : ℝ))‖ ≤
          η * |q.1 - q.2| := by
  set e := extChartAt (𝓡 3) (γ t₀)
  have hF : ContDiffAt ℝ 1 (fun t => e (γ t)) t₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (contMDiffAt_extChartAt (n := 1)).comp t₀ hγ.contMDiffAt
  have hd := hF.hasStrictFDerivAt (by simp)
  have hL : ∀ r : ℝ, fderiv ℝ (fun t => e (γ t)) t₀ r =
      r • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t₀ (1 : ℝ)) := fun r => by
    have h1 := ((hγ.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t₀
      ).hasMFDerivAt).2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, id_eq, Function.comp_id] at h1
    let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t₀
    have h2 : HasFDerivAt (fun t => e (γ t)) A t₀ := HasFDerivWithinAt.hasFDerivAt h1 univ_mem
    rw [h2.fderiv]
    exact (congrArg A (by simp)).trans (A.map_smul r 1)
  filter_upwards [hd.isLittleO.def hη] with q hq
  rwa [hL] at hq

variable {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Moved orbits are disjoint**: two closed orbits are moved off each other at small positive
times by motions whose relative velocity on the first lies in the contact planes and is not
zero. -/
theorem eventually_forall_ne [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hf : IsMotion f X)
    (hg : IsMotion g Y) {γ γ' : ℝ → M} {T T' : ℝ} (hγ : Manifold3.IsReebOrbit α γ T)
    (hγ' : Manifold3.IsReebOrbit α γ' T')
    (hXY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ range γ, α x (fun _ => X s x - Y s x) = 0 ∧
      X s x - Y s x ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ range γ, ∀ y ∈ range γ',
      f (ε, s, x) ≠ g (ε, s, y) := by
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ :=
    (Manifold3.Reeb.contMDiff_trajectory hα hγ.2.1).of_le (by simp)
  have hfc := hf.contMDiff.continuous
  have hgc := hg.contMDiff.continuous
  have hγc := hγ.2.1.1.continuous
  have hγc' := hγ'.2.1.1.continuous
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 T ×ˢ Icc 0 T', 0 < ε →
      f (ε, q.1, γ q.2.1) ≠ g (ε, q.1, γ' q.2.2) := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      ).eventually_forall_of_forall_eventually
      (P := fun ε q => 0 < ε → f (ε, q.1, γ q.2.1) ≠ g (ε, q.1, γ' q.2.2)) ?_
    rintro ⟨s₀, t₀, t₀'⟩ ⟨hs₀, -, -⟩
    by_cases hx : γ t₀ = γ' t₀'
    · obtain ⟨hZα, hZ⟩ := hXY s₀ hs₀ (γ t₀) (mem_range_self t₀)
      obtain ⟨X₀, hX₀⟩ : ∃ X₀ : EuclideanSpace ℝ (Fin 3), X₀ = X s₀ (γ t₀) := ⟨_, rfl⟩
      obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : EuclideanSpace ℝ (Fin 3), Y₀ = Y s₀ (γ t₀) := ⟨_, rfl⟩
      rw [← hX₀, ← hY₀] at hZα hZ
      let Z : EuclideanSpace ℝ (Fin 3) := X₀ - Y₀
      let R : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t₀ (1 : ℝ)
      let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm
          (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from α (γ t₀))
      have hAZ : A Z = 0 := hZα
      have hAR : A R = 1 := (hγ.2.1.2 t₀).1
      obtain ⟨K, hK, hKL⟩ := ((LinearMap.toSpanSingleton ℝ _ Z).coprod
        (LinearMap.toSpanSingleton ℝ _ (-R))).exists_antilipschitzWith
          (LinearMap.ker_eq_bot'.2 fun p hp => by
            have h1 : p.1 • Z + p.2 • -R = 0 := hp
            have h2 := congrArg A h1
            rw [map_add, map_smul, map_smul, map_neg, hAZ, hAR, map_zero] at h2
            have h3 : p.2 = 0 := by simpa using h2
            rw [h3, zero_smul, add_zero] at h1
            exact Prod.ext ((smul_eq_zero.1 h1).resolve_right hZ) h3)
      have hη : 0 < (8 * (K : ℝ))⁻¹ := by positivity
      have c1 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, γ z.2.2.1)) (𝓝 (0, s₀, t₀, t₀'))
          (𝓝 (0, s₀, γ t₀)) := Continuous.tendsto' (by fun_prop) _ _ rfl
      have c2 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, γ' z.2.2.2)) (𝓝 (0, s₀, t₀, t₀'))
          (𝓝 (0, s₀, γ t₀)) := Continuous.tendsto' (by fun_prop) _ _ (by rw [hx])
      have c3 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (t₀ + (z.2.2.2 - t₀'), z.2.2.1))
          (𝓝 (0, s₀, t₀, t₀')) (𝓝 (t₀, t₀)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [c1.eventually (hf.eventually_norm_le s₀ (γ t₀) hη),
        c2.eventually (hg.eventually_norm_le s₀ (γ t₀) hη),
        c3.eventually (eventually_norm_curve_le hγs t₀ hη)] with z hz1 hz2 hz3 hpos he
      rw [Manifold3.Reeb.trajectory_add_eq hα hγ.2.1 hγ'.2.1 hx, add_sub_cancel] at hz3
      set e := extChartAt (𝓡 3) (γ t₀)
      set τ := t₀ + (z.2.2.2 - t₀') - z.2.2.1
      have hn : ‖z.1 • Z + τ • -R‖ ≤ (8 * (K : ℝ))⁻¹ * |τ| + (8 * (K : ℝ))⁻¹ * |z.1| +
          (8 * (K : ℝ))⁻¹ * |z.1| := by
        dsimp only at hz1 hz2 hz3 he
        rw [← hX₀, he] at hz1
        rw [← hY₀] at hz2
        refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_sub_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add hz3 hz2)) hz1))
        change z.1 • (X₀ - Y₀) + τ • -R = _ - _ - τ • R + (_ - _ - z.1 • Y₀) - (_ - _ - z.1 • X₀)
        module
      have hm := hKL.le_mul_dist (z.1, τ) 0
      rw [map_zero, dist_zero_right, dist_zero_right] at hm
      replace hm : ‖(z.1, τ)‖ ≤ K * ‖z.1 • Z + τ • -R‖ := hm
      have h1 : |z.1| ≤ ‖(z.1, τ)‖ := norm_fst_le (z.1, τ)
      have h2 : |τ| ≤ ‖(z.1, τ)‖ := norm_snd_le (z.1, τ)
      have hK' : (0 : ℝ) < K := hK
      have h3 : K * ‖z.1 • Z + τ • -R‖ ≤ 3 / 8 * ‖(z.1, τ)‖ := by
        calc (K : ℝ) * ‖z.1 • Z + τ • -R‖ ≤ K * ((8 * (K : ℝ))⁻¹ * (3 * ‖(z.1, τ)‖)) := by
              refine mul_le_mul_of_nonneg_left (hn.trans ?_) hK'.le
              rw [← mul_add, ← mul_add]
              exact mul_le_mul_of_nonneg_left (by linarith) hη.le
          _ = 3 / 8 * ‖(z.1, τ)‖ := by field_simp
      linarith [abs_pos.2 hpos.ne']
    · have h1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => f (z.1, z.2.1, γ z.2.2.1) := by fun_prop
      have h2 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => g (z.1, z.2.1, γ' z.2.2.2) := by fun_prop
      filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds (x := (0, s₀, t₀, t₀')) (by
        change f (0, s₀, γ t₀) ≠ g (0, s₀, γ' t₀')
        rwa [hf.map_zero, hg.map_zero])] with z hz _ using hz
  filter_upwards [nhdsWithin_le_nhds key, self_mem_nhdsWithin] with ε hε hpos s hs x hx y hy
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨t', rfl⟩ := hy
  obtain ⟨r, hr, htr⟩ := hγ.2.2.1.exists_mem_Ico₀ hγ.1 t
  obtain ⟨r', hr', htr'⟩ := hγ'.2.2.1.exists_mem_Ico₀ hγ'.1 t'
  rw [htr, htr']
  exact hε (s, r, r') ⟨hs, Ico_subset_Icc_self hr, Ico_subset_Icc_self hr'⟩ hpos

end EmbeddedContact
