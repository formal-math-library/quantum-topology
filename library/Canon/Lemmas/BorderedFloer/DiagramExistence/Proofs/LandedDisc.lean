/-
The marked disc of a landed parametrisation seen on the columns.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.CapProfile
import Canon.Lemmas.BorderedFloer.DiagramExistence.LevelDisc
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.MiddleLevel
import Canon.Lemmas.BorderedFloer.DiagramExistence.SmoothParametrisation

/-!
# The landed disc

A parametrisation of the start is landed for a middle flow when it is regular on the disc of
radius three quarters and along the cores, misses the feet there, keeps the disc off the orbits
to the upper saddles and, conjugated, is positive at the centre.  Then the columns over the disc
give positive frames at every height, so both the disc on the middle level and the cap over it,
down to the marked circle, are positively immersed.

## Main definitions

* `BorderedFloer.landedPoint`: the point at a height over a point of the conjugated disc.
* `BorderedFloer.IsLanded`: landed parametrisations.
* `BorderedFloer.levelDisc`, `BorderedFloer.capPoint`: the disc and the cap.

## Main results

* `BorderedFloer.IsLanded.isPositiveFrame_landedPoint`, `injOn_landedPoint`.
* `BorderedFloer.IsLanded.isPositiveFrame_levelDisc`, `levelDisc_mem`, `injOn_levelDisc`.
* `BorderedFloer.IsLanded.isPositiveFrame_capPoint`, `injOn_capPoint`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Adding multiples of the first vector to the others and scaling it scales the determinant. -/
theorem spaceDet_shear (u x y : EuclideanSpace ℝ (Fin 3)) (r a b : ℝ) :
    spaceDet ![r • u, a • u + x, b • u + y] = r * spaceDet ![u, x, y] := by
  simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  ring

/-- Scaling the first vector scales the determinant. -/
theorem spaceDet_smul_first (u x y : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    spaceDet ![r • u, x, y] = r * spaceDet ![u, x, y] := by
  simpa using spaceDet_shear u x y r 0 0

/-- A frame stays positive when multiples of the first vector are added to the others. -/
theorem IsPositiveFrame.shear {p : M} {u x y : TangentSpace (𝓡∂ 3) p}
    (h : IsPositiveFrame o p ![u, x, y]) (a b : ℝ) :
    IsPositiveFrame o p ![u, a • u + x, b • u + y] := by
  rw [isPositiveFrame_iff_det] at h ⊢
  have h1 : frameDet ![u, a • u + x, b • u + y] = frameDet ![u, x, y] := by
    exact (congrArg (fun z => frameDet ![z, a • u + x, b • u + y]) (one_smul ℝ u)).symm.trans
      ((spaceDet_shear u x y 1 a b).trans (one_mul _))
  rwa [h1]

end Sutured

namespace BorderedFloer

open Canon

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier} {k : ℕ} {Z : PointedMatchedCircle k}
  {ψ : Z.Surface ≃ₜ M.carrier}

/-- The point at the height `y.1` over the point of the conjugated disc at `y.2`. -/
def landedPoint (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) (y : ℝ × ℂ) : W.carrier :=
  column W f δ c Θ y.1 (ψ (Z.planePoint (conj y.2)))

/-- The parametrisation is landed: regular on the disc and along the cores, off the feet there,
the disc off the orbits to the upper saddles, positive at the centre when conjugated. -/
structure IsLanded (W : BordismB M N) (f : W.carrier → ℝ)
    (v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q) (δ low high c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) : Prop where
  /-- Regular on the disc. -/
  disc : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint z)) z
  /-- Regular along the cores. -/
  core : ∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => ψ (Z.sideMap p w)) s
  /-- The disc misses the feet. -/
  disc_notMem : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ψ (Z.planePoint z) ∉ columnFeet W f δ low Θ
  /-- The disc lands off the orbits to the upper saddles. -/
  disc_high : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ∀ p, Canon.IsCriticalPoint (𝓡∂ 3) f p → f p = high →
    ¬Tendsto (fun t => Θ t (column W f δ c Θ c (ψ (Z.planePoint z)))) atTop (𝓝 p)
  /-- The cores miss the feet. -/
  core_notMem : ∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 → ψ (Z.sideMap p s) ∉ columnFeet W f δ low Θ
  /-- Positive at the centre. -/
  positive : Sutured.IsPositiveFrame W.orientation (landedPoint W f δ c Θ ψ (δ / 2, 0))
    ![v (landedPoint W f δ c Θ ψ (δ / 2, 0)),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) (δ / 2, 0) ((0 : ℝ), (1 : ℂ)),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) (δ / 2, 0) ((0 : ℝ), Complex.I)]

/-- The disc on the middle level, parametrised by the unit disc. -/
def levelDisc (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) (u : ℂ) : W.carrier :=
  landedPoint W f δ c Θ ψ (c, (11 / 16 : ℝ) • u)

/-- The cap over the punctured disc, down to the marked circle. -/
def capPoint (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) (u : ℂ) : W.carrier :=
  landedPoint W f δ c Θ ψ (capHeight c (capRadius ‖u‖), capPolar u)

/-- From seventeen eighteenths on the cap is the disc. -/
theorem capPoint_eq_levelDisc {u : ℂ} (hu : 17 / 18 ≤ ‖u‖) :
    capPoint W f δ c Θ ψ u = levelDisc W f δ c Θ ψ u := by
  rw [capPoint, levelDisc, capPolar_of_le hu, capRadius_of_le hu,
    capHeight_of_le c (by linarith)]

namespace IsLanded

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (h : IsLanded W f v δ low high c Θ ψ)

include F h

omit [IsEmpty N.carrier] F in
/-- The conjugated disc misses the feet. -/
theorem mem_domain {a : ℝ} (ha : a ∈ Ico 0 high) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    (a, ψ (Z.planePoint (conj z))) ∈ columnDomain W f δ low high Θ :=
  .inr ⟨ha, h.disc_notMem _ (by rwa [Complex.norm_conj])⟩

/-- The height over the disc. -/
theorem f_landedPoint {y : ℝ × ℂ} (hy : y.1 ∈ Ico 0 high) (hz : ‖y.2‖ ≤ 3 / 4) :
    f (landedPoint W f δ c Θ ψ y) = y.1 :=
  F.f_column (h.mem_domain hy hz)

/-- The columns over the disc are injective. -/
theorem injOn_landedPoint :
    InjOn (landedPoint W f δ c Θ ψ) (Ico 0 high ×ˢ closedBall (0 : ℂ) (3 / 4)) := by
  rintro ⟨a, z⟩ ⟨ha, hz⟩ ⟨b, w⟩ ⟨hb, hw⟩ e
  rw [mem_closedBall_zero_iff] at hz hw
  have e' := F.injOn_column (h.mem_domain ha hz) (h.mem_domain hb hw) e
  simp only [Prod.mk.injEq] at e'
  refine Prod.ext e'.1 (star_injective (Z.eq_of_planePoint_eq ?_ ?_ (ψ.injective e'.2)))
  · show ‖conj z‖ < 1
    rw [Complex.norm_conj]; linarith
  · show ‖conj w‖ ≤ 1
    rw [Complex.norm_conj]; linarith

omit [IsEmpty N.carrier] F in
/-- Near the disc the conjugated parametrisation is regular. -/
theorem isLocalDiffeomorphAt_conj {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint (conj z))) z :=
  (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := M.carrier)
    (h.disc _ (show ‖conj z‖ ≤ 3 / 4 by rwa [Complex.norm_conj]))

/-- Off height zero the columns over the disc are smooth, with bijective differential. -/
theorem contMDiffAt_landedPoint {y : ℝ × ℂ} (hy : y.1 ∈ Ioo 0 high) (hz : ‖y.2‖ ≤ 3 / 4) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) ∞ (landedPoint W f δ c Θ ψ) y ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) y) := by
  set q : ℂ → M.carrier := fun z => ψ (Z.planePoint (conj z))
  have hq := h.isLocalDiffeomorphAt_conj hz
  have hdom := h.mem_domain (Ioo_subset_Ico_self hy) hz
  set P : ℝ × M.carrier → W.carrier := fun b => column W f δ c Θ b.1 b.2
  set g : ℝ × ℂ → ℝ × M.carrier := fun y => (y.1, q y.2)
  have hP : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ P (g y) :=
    F.contMDiffAt_column hdom hy.1
  have hfst : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ Prod.fst y := contDiff_fst.contMDiff y
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ Prod.snd y := contDiff_snd.contMDiff y
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ g y :=
    hfst.prodMk (hq.contMDiffAt.comp y hsnd)
  refine ⟨hP.comp y hg, ?_⟩
  rw [show landedPoint W f δ c Θ ψ = P ∘ g from rfl, mfderiv_comp y (hP.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))]
  refine (F.bijective_mfderiv_column hdom hy.1).comp ?_
  have hdq : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) q y.2) :=
    (hq.mfderivToContinuousLinearEquiv (by simp)).bijective
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) Prod.fst y (ContinuousLinearMap.fst ℝ ℝ ℂ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_fst
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) Prod.snd y (ContinuousLinearMap.snd ℝ ℝ ℂ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  rw [show g = fun y : ℝ × ℂ => (y.1, (q ∘ Prod.snd) y) from rfl,
    (h1.prodMk ((hq.mdifferentiableAt (by simp)).hasMFDerivAt.comp y h2)).mfderiv]
  refine ⟨fun a b e => ?_, fun b => ?_⟩
  · exact Prod.ext (congrArg Prod.fst e :) (hdq.1 (congrArg Prod.snd e :))
  · obtain ⟨w, hw⟩ := hdq.2 b.2
    exact ⟨(b.1, w), Prod.ext rfl hw⟩

/-- In the height the columns over the disc move along the field. -/
theorem exists_mfderiv_height {y : ℝ × ℂ} (hy : y.1 ∈ Ioo 0 high) (hz : ‖y.2‖ ≤ 3 / 4) :
    ∃ s : ℝ, 0 < s ∧ mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) y ((1 : ℝ), (0 : ℂ)) =
      s • v (landedPoint W f δ c Θ ψ y) := by
  obtain ⟨s, hs, hd⟩ :=
    F.exists_hasMFDerivAt_column (h.mem_domain (Ioo_subset_Ico_self hy) hz) hy.1
  refine ⟨s, hs, ?_⟩
  have hi : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun a : ℝ => (a, y.2)) y.1
      (ContinuousLinearMap.inl ℝ ℝ ℂ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1))
  have hc := ((h.contMDiffAt_landedPoint F hy hz).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp
    y.1 hi
  have he := hc.mfderiv.symm.trans hd.mfderiv
  have h1 := DFunLike.congr_fun he (1 : ℝ)
  exact h1.trans (one_smul ℝ (s • v (landedPoint W f δ c Θ ψ y)))

/-- The frames over the disc do not degenerate. -/
theorem frameDet_landedPoint_ne_zero {y : ℝ × ℂ} (hy : y.1 ∈ Ioo 0 high) (hz : ‖y.2‖ ≤ 3 / 4) :
    Sutured.frameDet ![v (landedPoint W f δ c Θ ψ y),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) y ((0 : ℝ), (1 : ℂ)),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) y ((0 : ℝ), Complex.I)] ≠ 0 := by
  obtain ⟨s, hs, hd⟩ := h.exists_mfderiv_height F hy hz
  set P := landedPoint W f δ c Θ ψ
  set A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y
  have hb : Bijective A := (h.contMDiffAt_landedPoint F hy hz).2
  let b : Module.Basis (Fin 3) ℝ (ℝ × ℂ) :=
    (((Module.Basis.singleton Unit ℝ).prod Complex.basisOneI).reindex
      (((Equiv.refl Unit).sumCongr (Equiv.refl (Fin 2))).trans
        ((finOneEquiv.symm.sumCongr (Equiv.refl (Fin 2))).trans finSumFinEquiv)))
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    b.map (LinearEquiv.ofBijective A.toLinearMap hb)
  have hne := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det B).ne_zero
  have hB : (B : Fin 3 → EuclideanSpace ℝ (Fin 3)) =
      ![A ((1 : ℝ), (0 : ℂ)), A ((0 : ℝ), (1 : ℂ)), A ((0 : ℝ), Complex.I)] := by
    funext i
    fin_cases i <;>
      simp [B, b, finSumFinEquiv, finOneEquiv, Complex.coe_basisOneI, Fin.addCases]
  have h2 : Sutured.spaceDet ![(s • v (P y) : EuclideanSpace ℝ (Fin 3)), A ((0 : ℝ), (1 : ℂ)),
      A ((0 : ℝ), Complex.I)] ≠ 0 := by
    rw [show (s • v (P y) : EuclideanSpace ℝ (Fin 3)) = A ((1 : ℝ), (0 : ℂ)) from hd.symm, ← hB]
    exact hne
  intro h0
  refine h2 ?_
  have h1 : Sutured.spaceDet ![(s • v (P y) : EuclideanSpace ℝ (Fin 3)), A ((0 : ℝ), (1 : ℂ)),
      A ((0 : ℝ), Complex.I)] = s * Sutured.spaceDet ![(v (P y) : EuclideanSpace ℝ (Fin 3)),
      A ((0 : ℝ), (1 : ℂ)), A ((0 : ℝ), Complex.I)] := by
    exact Sutured.spaceDet_smul_first _ _ _ s
  exact h1.trans (by rw [show Sutured.spaceDet ![(v (P y) : EuclideanSpace ℝ (Fin 3)),
    A ((0 : ℝ), (1 : ℂ)), A ((0 : ℝ), Complex.I)] = 0 from h0, mul_zero])

/-- **The frames over the disc are positive.** -/
theorem isPositiveFrame_landedPoint {y : ℝ × ℂ} (hy : y.1 ∈ Ioo 0 high) (hz : ‖y.2‖ < 3 / 4) :
    Sutured.IsPositiveFrame W.orientation (landedPoint W f δ c Θ ψ y)
      ![v (landedPoint W f δ c Θ ψ y),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) y ((0 : ℝ), (1 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) y ((0 : ℝ), Complex.I)] := by
  set P := landedPoint W f δ c Θ ψ
  set U : Set (ℝ × ℂ) := Ioo 0 high ×ˢ ball (0 : ℂ) (3 / 4)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
  have hmem : ∀ {y}, y ∈ U → y.1 ∈ Ioo 0 high ∧ ‖y.2‖ ≤ 3 / 4 := fun hy =>
    ⟨hy.1, (mem_ball_zero_iff.1 hy.2).le⟩
  have hP : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) ∞ P U := fun y hy =>
    (h.contMDiffAt_landedPoint F (hmem hy).1 (hmem hy).2).1.contMDiffWithinAt
  have hdir : ∀ w : ℝ × ℂ, ∀ y ∈ U, ContinuousAt
      (fun y => (⟨P y, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y w⟩ : TangentBundle (𝓡∂ 3) W.carrier)) y := by
    intro w y hy
    have h1 := (hP.contMDiffOn_tangentMapWithin (m := 0) (by simp) hU.uniqueMDiffOn).continuousOn
    have h2 : Continuous fun y : ℝ × ℂ => (⟨y, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    refine ((h1.comp h2.continuousOn fun y hy => hy).congr fun y hy => ?_).continuousAt
      (hU.mem_nhds hy)
    simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hU hy]
  have hv : ∀ y ∈ U, ContinuousAt
      (fun y => (⟨P y, v (P y)⟩ : TangentBundle (𝓡∂ 3) W.carrier)) y := fun y hy =>
    F.height.contMDiff_field.continuous.continuousAt.comp
      ((hP.contMDiffAt (hU.mem_nhds hy)).continuousAt)
  set V : (ℝ × ℂ) → ℂ → Prop := fun y ε => Sutured.IsPositiveFrame W.orientation (P y)
    ![v (P y), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y ((0 : ℝ), (1 : ℂ)),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y ((0 : ℝ), ε)]
  have hopen : ∀ ε : ℂ, IsOpen {y ∈ U | V y ε} := fun ε => isOpen_iff_mem_nhds.2 fun y hy => by
    refine Filter.inter_mem (hU.mem_nhds hy.1) ?_
    exact Sutured.eventually_isPositiveFrame (v := fun y =>
      ![v (P y), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y ((0 : ℝ), (1 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y ((0 : ℝ), ε)])
      (fun i => by
        fin_cases i
        · exact hv y hy.1
        · exact hdir _ y hy.1
        · exact hdir _ y hy.1) hy.2
  have hneg : ∀ y, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y ((0 : ℝ), -Complex.I) =
      -mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y ((0 : ℝ), Complex.I) := fun y => by
    rw [show ((0 : ℝ), -Complex.I) = -((0 : ℝ), Complex.I) by simp]
    exact (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y).map_neg _
  have hdis : ∀ y, V y Complex.I → ¬V y (-Complex.I) := fun y h1 h2 => by
    simp only [V, hneg, Sutured.isPositiveFrame_iff_det] at h1 h2
    have h3 := Sutured.frameDet_combine (v (P y))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y ((0 : ℝ), (1 : ℂ)))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y ((0 : ℝ), Complex.I)) 1 0 0 (-1)
    rw [one_smul, zero_smul, zero_smul, add_zero, zero_add, neg_one_smul] at h3
    have h4 : 0 < W.orientation.sign Sutured.spaceBasis.orientation (P y) *
        ((1 * -1 - 0 * 0) * Sutured.frameDet ![v (P y),
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y ((0 : ℝ), (1 : ℂ)),
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P y ((0 : ℝ), Complex.I)]) := lt_of_lt_of_eq h2 (congrArg _ h3)
    linarith
  have hy0 : ((δ / 2, 0) : ℝ × ℂ) ∈ U := ⟨⟨half_pos F.height.pos, by
    linarith [F.height.pos, F.lt_middle, F.mem.2]⟩, mem_ball_self (by norm_num)⟩
  have hconn : IsPreconnected U := isPreconnected_Ioo.prod (convex_ball 0 (3 / 4)).isPreconnected
  have hsub := hconn.subset_left_of_subset_union (hopen Complex.I) (hopen (-Complex.I))
    (disjoint_left.2 fun y h1 h2 => hdis y h1.2 h2.2)
    (fun y hy => by
      rcases Sutured.isPositiveFrame_or_neg (o := W.orientation)
        (h.frameDet_landedPoint_ne_zero F (hmem hy).1 (hmem hy).2) with h1 | h1
      · exact mem_union_left _ ⟨hy, h1⟩
      · exact mem_union_right _ (show _ ∧ _ from ⟨hy, by
          show Sutured.IsPositiveFrame _ _ _; rw [hneg]; exact h1⟩))
    ⟨((δ / 2, 0) : ℝ × ℂ), hy0, (show _ ∧ _ from ⟨hy0, h.positive⟩)⟩
  exact (hsub (show y ∈ U from ⟨hy, mem_ball_zero_iff.2 hz⟩)).2

/-- A plane curve chart through the columns over the disc with positive Jacobian in the disc
gives positive frames. -/
theorem isPositiveFrame_comp {g : ℂ → ℝ × ℂ} {u : ℂ} (hg : ContDiffAt ℝ ∞ g u)
    (hy : (g u).1 ∈ Ioo 0 high) (hz : ‖(g u).2‖ < 3 / 4)
    (hdet : 0 < (fderiv ℝ (fun u => (g u).2) u).det) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (fun u => landedPoint W f δ c Θ ψ (g u)) u ∧
    Sutured.IsPositiveFrame W.orientation (landedPoint W f δ c Θ ψ (g u))
      ![v (landedPoint W f δ c Θ ψ (g u)),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun u => landedPoint W f δ c Θ ψ (g u)) u (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun u => landedPoint W f δ c Θ ψ (g u)) u Complex.I] := by
  set P := landedPoint W f δ c Θ ψ
  obtain ⟨hP, -⟩ := h.contMDiffAt_landedPoint F hy hz.le
  refine ⟨hP.comp u hg.contMDiffAt, ?_⟩
  obtain ⟨s, -, hd⟩ := h.exists_mfderiv_height F hy hz.le
  set L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (g u)
  have hgd := hg.differentiableAt (by simp)
  have hcomp : ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun u => P (g u)) u w :
      EuclideanSpace ℝ (Fin 3)) =
      ((fderiv ℝ g u w).1 * s) • (show EuclideanSpace ℝ (Fin 3) from v (P (g u))) +
        (L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) (fderiv ℝ (fun u => (g u).2) u w) := fun w => by
    rw [show (fun u => P (g u)) = P ∘ g from rfl,
      mfderiv_comp u (hP.mdifferentiableAt (by simp)) (hg.contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, fderiv.snd hgd]
    show L (fderiv ℝ g u w) = _
    set d := fderiv ℝ g u w with hdd
    have e : d = d.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), d.2) := by ext <;> simp
    conv_lhs => rw [e, map_add, map_smul]
    rw [mul_smul, show L ((1 : ℝ), (0 : ℂ)) = s • v (P (g u)) from hd]
    rfl
  have h0 := h.isPositiveFrame_landedPoint F hy hz
  have h1 := (Sutured.isPositiveFrame_map_iff
    (T := L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) h0 (fderiv ℝ (fun u => (g u).2) u)).2 hdet
  have h2 := h1.shear ((fderiv ℝ g u 1).1 * s) ((fderiv ℝ g u Complex.I).1 * s)
  rw [hcomp, hcomp]
  exact h2

/-- The disc on the level. -/
theorem levelDisc_mem {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    levelDisc W f δ c Θ ψ u ∈ (𝓡∂ 3).interior W.carrier ∧ f (levelDisc W f δ c Θ ψ u) = c := by
  have hc := h.f_landedPoint F (y := (c, (11 / 16 : ℝ) • u)) ⟨F.middle_pos.le, F.mem.2⟩ (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_ball_zero_iff.1 hu])
  exact ⟨F.middle_mem_interior hc, hc⟩

/-- The disc on the level is injective. -/
theorem injOn_levelDisc : InjOn (levelDisc W f δ c Θ ψ) (ball 0 1) := by
  intro a ha b hb e
  have hm : ∀ {u : ℂ}, u ∈ ball (0 : ℂ) 1 →
      ((c, (11 / 16 : ℝ) • u) : ℝ × ℂ) ∈ Ico 0 high ×ˢ closedBall (0 : ℂ) (3 / 4) := fun hu =>
    ⟨⟨F.middle_pos.le, F.mem.2⟩, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.1 hu])⟩
  exact smul_right_injective ℂ (by norm_num : (11 / 16 : ℝ) ≠ 0)
    (congrArg Prod.snd (h.injOn_landedPoint F (hm ha) (hm hb) e))

/-- The disc on the level is smooth and positive. -/
theorem isPositiveFrame_levelDisc {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (levelDisc W f δ c Θ ψ) u ∧
    Sutured.IsPositiveFrame W.orientation (levelDisc W f δ c Θ ψ u)
      ![v (levelDisc W f δ c Θ ψ u),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (levelDisc W f δ c Θ ψ) u (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (levelDisc W f δ c Θ ψ) u Complex.I] := by
  refine h.isPositiveFrame_comp F (g := fun u => (c, (11 / 16 : ℝ) • u))
    (contDiffAt_const.prodMk (contDiffAt_id.const_smul _)) ⟨F.middle_pos, F.mem.2⟩ ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_ball_zero_iff.1 hu]
  · show 0 < (fderiv ℝ (fun u : ℂ => (11 / 16 : ℝ) • u) u).det
    rw [fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id, ContinuousLinearMap.det]
    simp [LinearMap.det_smul, Complex.finrank_real_complex]

/-- The cap over the punctured disc is smooth and positive, at positive height. -/
theorem isPositiveFrame_capPoint {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ < 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (capPoint W f δ c Θ ψ) u ∧
    Sutured.IsPositiveFrame W.orientation (capPoint W f δ c Θ ψ u)
      ![v (capPoint W f δ c Θ ψ u),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (capPoint W f δ c Θ ψ) u (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (capPoint W f δ c Θ ψ) u Complex.I] := by
  have hr := capRadius_mem ⟨norm_pos_iff.2 hu0, hu⟩
  have hh := capHeight_mem F.middle_pos hr.1
  refine h.isPositiveFrame_comp F (g := fun u => (capHeight c (capRadius ‖u‖), capPolar u)) ?_
    ⟨hh.1, hh.2.trans_lt F.mem.2⟩ ?_ (det_fderiv_capPolar_pos hu0)
  · exact (((contDiff_capHeight c).comp contDiff_capRadius).contDiffAt.comp u
      (contDiffAt_norm ℝ hu0)).prodMk (contDiffAt_capPolar hu0)
  · rw [norm_capPolar hu0]; linarith [hr.2]

/-- The cap is injective. -/
theorem injOn_capPoint : InjOn (capPoint W f δ c Θ ψ) (ball 0 1 \ {0}) := by
  intro a ha b hb e
  have hm : ∀ {u : ℂ}, u ∈ ball (0 : ℂ) 1 \ {0} →
      ((capHeight c (capRadius ‖u‖), capPolar u) : ℝ × ℂ) ∈
        Ico 0 high ×ˢ closedBall (0 : ℂ) (3 / 4) := fun {u} hu => by
    have hr := capRadius_mem ⟨norm_pos_iff.2 hu.2, mem_ball_zero_iff.1 hu.1⟩
    have hh := capHeight_mem F.middle_pos hr.1
    refine ⟨⟨hh.1.le, hh.2.trans_lt F.mem.2⟩, mem_closedBall_zero_iff.2 ?_⟩
    rw [norm_capPolar hu.2]
    linarith [hr.2]
  exact capPolar_injOn ha.2 hb.2
    (congrArg Prod.snd (h.injOn_landedPoint F (hm ha) (hm hb) e))

end IsLanded

end BorderedFloer
