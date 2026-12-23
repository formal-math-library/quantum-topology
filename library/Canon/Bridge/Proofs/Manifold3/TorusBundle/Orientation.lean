import Canon.Bridge.Proofs.Virtual.StableMoves
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold3.MappingTorus
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ExteriorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed

/-!
# The orientation of a surgered sphere seen on a mapping torus of the torus

A homeomorphism of a surgered sphere with a mapping torus of the torus which near one point far out
in the plane is the projection of the coordinates at the end of a handle preserves orientations.

## Main definitions

* `Canon.TorusNecklace.endChart`: the coordinates of space near the point.

## Main results

* `Canon.TorusNecklace.preservesAt_endChart`;
* `Canon.TorusNecklace.isTopologicallyOrientationPreserving_of_endChart`.
-/

open Set Filter Topology Metric
open Canon (chartCoordDomain exteriorChart solidTorusCoord toSphereThree)
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TorusNecklace

/-- The coordinates at the end of a handle, between the first axis and the diagonal. -/
def planeEndCoord (p : ℝ × ℝ) : ℝ × ℝ := ((1 - p.2) / p.1, p.2 * (1 - p.1) / p.1 ^ 2)

/-- The conjugate of a point of the plane drawn into the disc, far out. -/
def planeShrink (u : ℝ × ℝ) : ℝ × ℝ :=
  ((1 + √(u.1 ^ 2 + u.2 ^ 2))⁻¹ * u.1, -((1 + √(u.1 ^ 2 + u.2 ^ 2))⁻¹ * u.2))

/-- The exterior coordinates in terms of the coordinates of the torus and the height. -/
def endChart (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * Real.pi * v 2, (planeShrink (planeEndCoord (v 0, v 1))).1,
    (planeShrink (planeEndCoord (v 0, v 1))).2]

/-- The point at the height `s` near which the coordinates are compared. -/
def endBase (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2000, 1 / 8000, s]

theorem planeEndCoord_endBase (s : ℝ) :
    planeEndCoord (endBase s 0, endBase s 1) = (7999 / 4, 1999 / 4) := by
  simp only [planeEndCoord, endBase]
  norm_num

theorem norm_endBase_mem :
    √((7999 / 4 : ℝ) ^ 2 + (1999 / 4) ^ 2) ∈ Ioo (1000 : ℝ) 3000 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem exists_hasFDerivAt_planeEndCoord :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt planeEndCoord D ((1 / 2000 : ℝ), (1 / 8000 : ℝ)) ∧
      (D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2 < 0 := by
  set p₀ : ℝ × ℝ := ((1 / 2000 : ℝ), (1 / 8000 : ℝ)) with hp₀
  have hx : p₀.1 ≠ 0 := by norm_num [hp₀]
  have hf : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ := hasFDerivAt_fst
  have hs : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := hasFDerivAt_snd
  have h1 := (hs.const_sub 1).fun_mul ((hasDerivAt_inv hx).comp_hasFDerivAt p₀ hf)
  have h2 := (hs.fun_mul (hf.const_sub 1)).fun_mul
    ((hasDerivAt_inv (pow_ne_zero 2 hx)).comp_hasFDerivAt p₀ (hf.pow 2))
  refine ⟨_, (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_), ?_⟩
  · simp [planeEndCoord, div_eq_mul_inv, Function.comp_apply]
  · norm_num [hp₀]

theorem exists_hasFDerivAt_planeShrink {a b : ℝ} (ha : a ≠ 0) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt planeShrink D (a, b) ∧
      (D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2 < 0 := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  obtain ⟨n, hn0, hn⟩ : ∃ n, 0 < n ∧ √(a ^ 2 + b ^ 2) = n := ⟨_, Real.sqrt_pos.2 hpos, rfl⟩
  have hn2 : n ^ 2 = a ^ 2 + b ^ 2 := by rw [← hn, Real.sq_sqrt hpos.le]
  have hf : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b) := hasFDerivAt_fst
  have hs : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := hasFDerivAt_snd
  have hr := (((hf.pow 2).fun_add (hs.pow 2)).sqrt hpos.ne').const_add 1
  have hne : 1 + √(a ^ 2 + b ^ 2) ≠ 0 := by positivity
  have hi := (hasDerivAt_inv hne).comp_hasFDerivAt (a, b) hr
  refine ⟨_, (hi.fun_mul hf).prodMk (hi.fun_mul hs).fun_neg, ?_⟩
  simp [hn]
  field_simp
  nlinarith [hn2, hn0]

theorem exists_hasFDerivAt_endChart (s : ℝ) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt endChart D (endBase s) ∧
      0 < Matrix.det (Matrix.of fun i j => D (EuclideanSpace.single j 1) i) := by
  obtain ⟨D₁, h₁, d₁⟩ := exists_hasFDerivAt_planeEndCoord
  obtain ⟨D₂, h₂, d₂⟩ := exists_hasFDerivAt_planeShrink
    (a := 7999 / 4) (b := 1999 / 4) (by norm_num)
  let pr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  let T : ℝ × (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))])
  have hT : ∀ x, T x = !₂[x.1, x.2.1, x.2.2] := fun x => by
    ext i; fin_cases i <;> simp [T]
  have hp : pr (endBase s) = ((1 / 2000 : ℝ), (1 / 8000 : ℝ)) := by simp [pr, endBase]
  have hv : planeEndCoord ((1 / 2000 : ℝ), (1 / 8000 : ℝ)) = (7999 / 4, 1999 / 4) := by
    norm_num [planeEndCoord]
  rw [← hv] at h₂
  have hK := h₂.comp _ h₁
  rw [← hp] at hK
  have hF := (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := endBase s)).const_mul (2 * Real.pi)).prodMk (hK.comp _ pr.hasFDerivAt)
  refine ⟨_, (T.hasFDerivAt.comp _ hF).congr_of_eventuallyEq
    (Eventually.of_forall fun v => by simp [endChart, hT, pr]), ?_⟩
  have hl : ∀ u, D₂ u = u.1 • D₂ (1, 0) + u.2 • D₂ (0, 1) := fun u => by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg D₂ (by simp)
  simp [Matrix.det_fin_three, hT, pr]
  rw [hl (D₁ (1, 0)), hl (D₁ (0, 1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have := mul_pos (mul_pos_of_neg_of_neg d₁ d₂) Real.two_pi_pos
  linarith

/-- The coordinates are positive at the point. -/
theorem preservesAt_endChart (s : ℝ) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) endChart
      (endBase s) := by
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_endChart s
  have h : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun i => D ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
    refine lt_of_lt_of_eq hdet ?_
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Module.Basis.orientation_reindex _ _).symm
    (Module.Basis.orientation_reindex _ _).symm (lt_of_lt_of_eq h (congrArg _ (funext fun i => ?_)))
  rw [mfderiv_eq_fderiv, hD.fderiv]
  rfl

/-- The coordinates of the torus and the height. -/
def torusCoord (v : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  ((Circle.exp (Real.pi * v 0), Circle.exp (Real.pi * v 1)), v 2)

theorem preservesAt_torusCoord (v : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
        (Surface.torusOrientation.prod Manifold3.realLine) torusCoord v ∧
      MDifferentiableAt (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord v := by
  let S : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ :=
    fun v => ((Real.pi * v 0, Real.pi * v 1), v 2)
  have hS : HasMFDerivAt (𝓡 3) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) S v
      (((Real.pi • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).prod
        (Real.pi • EuclideanSpace.proj (1 : Fin 3))).prod (EuclideanSpace.proj (2 : Fin 3))) :=
    ((hasMFDerivAt_iff_hasFDerivAt.2 (((EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := v)).const_mul Real.pi)).prodMk
      (hasMFDerivAt_iff_hasFDerivAt.2 (((EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := v)).const_mul Real.pi))).prodMk
      (hasMFDerivAt_iff_hasFDerivAt.2 ((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := v)))
  have hSo : (Manifold.Orientation.euclidean 3).PreservesAt
      ((Manifold3.realLine.prod Manifold3.realLine).prod Manifold3.realLine) S v := by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ :=
      (((Real.pi • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).prod
        (Real.pi • EuclideanSpace.proj (1 : Fin 3))).prod (EuclideanSpace.proj (2 : Fin 3)))
    have h : 0 < Skein.planeLineBasis.det
        fun i => D ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
      have e : (fun i => D ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
          fun i => ![Real.pi, Real.pi, 1] i • Skein.planeLineBasis i := by
        funext i
        fin_cases i <;> simp [D, Skein.planeLineBasis_zero, Skein.planeLineBasis_one,
          Skein.planeLineBasis_two]
      rw [e, AlternatingMap.map_smul_univ, Module.Basis.det_self]
      simp [Fin.prod_univ_three, Real.pi_pos]
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
      (by simp) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Skein.planeLineBasis
      (Module.Basis.orientation_reindex _ _).symm (Skein.prod_realLine_plane_toFun _)
      (lt_of_lt_of_eq h (congrArg _ (funext fun i => ?_)))
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ =>
      T ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) hS.mfderiv).symm
  let P : (ℝ × ℝ) × ℝ → (Circle × Circle) × ℝ := Prod.map (Prod.map Circle.exp Circle.exp) id
  have hPd : MDifferentiableAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) P (S v) :=
    (Manifold.mdifferentiableAt_torusCover _).prodMap mdifferentiableAt_id
  have hPo : ((Manifold3.realLine.prod Manifold3.realLine).prod Manifold3.realLine).PreservesAt
      (Surface.torusOrientation.prod Manifold3.realLine) P (S v) :=
    Manifold.Orientation.PreservesAt.prodMap (Surface.preserves_torusCover _)
      (Manifold.Orientation.preservesAt_id _ _) (Manifold.mdifferentiableAt_torusCover _)
      mdifferentiableAt_id
  exact ⟨hPo.comp hSo hPd hS.mdifferentiableAt, hPd.comp v hS.mdifferentiableAt⟩

variable {M N : Canon.ClosedOrientedManifold 3} {f : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1),
    (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)} {q : (Circle × Circle) × ℝ → M.carrier} {L : Canon.Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : Canon.SphereThree → N.carrier} {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}

/-- A homeomorphism which near the point carries the exterior coordinates to the coordinates of
the torus and the height preserves orientations. -/
theorem isTopologicallyOrientationPreserving_of_endChart
    (g : L.IsSurgeryGluing N.orientation τ ψ σ)
    (hq : Manifold3.IsMappingTorusMap Surface.torusOrientation f
      (Manifold.Orientation.ofOther M.orientation) q)
    (Φ : N.carrier ≃ₜ M.carrier) {s : ℝ} (hdom : endChart (endBase s) ∈ chartCoordDomain)
    (hoff : exteriorChart (solidTorusCoord (endChart (endBase s))) ∉ L.image)
    (hΦ : ∀ᶠ v in 𝓝 (endBase s),
      Φ (ψ (toSphereThree (exteriorChart (solidTorusCoord (endChart v))))) = q (torusCoord v)) :
    Canon.IsTopologicallyOrientationPreserving N.orientation M.orientation Φ := by
  have := g.connectedSpace
  set v := endBase s
  set f : EuclideanSpace ℝ (Fin 3) → N.carrier :=
    ((ψ ∘ toSphereThree) ∘ (exteriorChart ∘ solidTorusCoord)) ∘ endChart
  set p : EuclideanSpace ℝ (Fin 3) → M.carrier := q ∘ torusCoord
  set x := exteriorChart (solidTorusCoord (endChart v))
  have hoff' : toSphereThree x ∉ L.sphereImage := fun ⟨y, hy, e⟩ =>
    hoff (Canon.toSphereThree_injective e ▸ hy)
  obtain ⟨hto, htd⟩ := preservesAt_torusCoord v
  have hqd : MDifferentiableAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) q (torusCoord v) :=
    (hq.2.1 _).mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt (𝓡 3) (𝓡 3) p v := hqd.comp v htd
  have hpo : Canon.PreservesOrientationAt (Canon.standardOrientation 3) M.orientation p v := by
    rw [← Manifold.Orientation.preservesAt_ofOther_iff, ← Manifold.Orientation.toOther_euclidean,
      Manifold.Orientation.ofOther_toOther]
    exact (hq.2.2 _).comp hto hqd htd
  obtain ⟨D, hD, -⟩ := exists_hasFDerivAt_endChart s
  have hcd : MDifferentiableAt (𝓡 3) (𝓡 3) endChart v := hD.differentiableAt.mdifferentiableAt
  have hco : Canon.PreservesOrientationAt (Canon.standardOrientation 3)
      (Canon.standardOrientation 3) endChart v := by
    rw [← Manifold.Orientation.preservesAt_ofOther_iff, ← Manifold.Orientation.toOther_euclidean,
      Manifold.Orientation.ofOther_toOther]
    exact preservesAt_endChart s
  have ha : MDifferentiableAt (𝓡 3) (𝓡 3)
      ((ψ ∘ toSphereThree) ∘ (exteriorChart ∘ solidTorusCoord)) (endChart v) :=
    (((g.exterior_localDiffeomorph _ hoff').mdifferentiableAt (by simp)).comp x
      ((Canon.contMDiff_toSphereThree x).mdifferentiableAt (by simp))).comp (endChart v)
      ((Canon.isLocalDiffeomorphAt_exteriorChart_coord hdom).mdifferentiableAt (by simp))
  have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) f v := ha.comp v hcd
  have hfo : Canon.PreservesOrientationAt (Canon.standardOrientation 3) N.orientation f v :=
    ((Canon.preservesOrientationAt_of_isPositiveFrame_single (g.exterior_oriented x hoff)).comp
      (f := exteriorChart ∘ solidTorusCoord)
      (Canon.preservesOrientationAt_exteriorChart_coord hdom)
      (((g.exterior_localDiffeomorph _ hoff').mdifferentiableAt (by simp)).comp x
        ((Canon.contMDiff_toSphereThree x).mdifferentiableAt (by simp)))
      ((Canon.isLocalDiffeomorphAt_exteriorChart_coord hdom).mdifferentiableAt (by simp))).comp
      (f := endChart) hco ha hcd
  -- a neighbourhood on which both maps are continuous and injective
  obtain ⟨U, hU, hvU, hfc, hfi, hpc, hpi, hfp⟩ : ∃ U, IsOpen U ∧ v ∈ U ∧ ContinuousOn f U ∧
      InjOn f U ∧ ContinuousOn p U ∧ InjOn p U ∧ ∀ w ∈ U, Φ (f w) = p w := by
    obtain ⟨W, hW, hWi⟩ : ∃ W ∈ 𝓝 (torusCoord v), InjOn q W := by
      obtain ⟨Q, hQ, hQe⟩ := hq.2.1.isLocalHomeomorph (torusCoord v)
      exact ⟨Q.source, Q.open_source.mem_nhds hQ, hQe ▸ Q.injOn⟩
    have hc0 : ∀ᶠ w in 𝓝 v, ContinuousAt endChart w := by
      have hv0 : v 0 ≠ 0 := by simp [v, endBase]
      filter_upwards [(EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        ℝ).continuous.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hv0)] with w hw
      have hw0 : w 0 ≠ 0 := hw
      have h0 : Continuous fun w : EuclideanSpace ℝ (Fin 3) => ((w 0, w 1) : ℝ × ℝ) := by fun_prop
      have h1 : ContinuousAt planeEndCoord (w 0, w 1) :=
        ((continuous_const.sub continuous_snd).continuousAt.div continuous_fst.continuousAt
          hw0).prodMk ((continuous_snd.mul (continuous_const.sub continuous_fst)).continuousAt.div
            (continuous_fst.pow 2).continuousAt (pow_ne_zero 2 hw0))
      have h2 : Continuous planeShrink := by
        have h : ∀ u : ℝ × ℝ, 1 + √(u.1 ^ 2 + u.2 ^ 2) ≠ 0 := fun u => by positivity
        unfold planeShrink
        fun_prop (disch := exact h)
      have h3 := (h2.continuousAt.comp h1).comp
        (f := fun w : EuclideanSpace ℝ (Fin 3) => ((w 0, w 1) : ℝ × ℝ)) h0.continuousAt
      exact (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => by
        fin_cases i
        exacts [(continuous_const.mul (by fun_prop)).continuousAt,
          continuous_fst.continuousAt.comp h3, continuous_snd.continuousAt.comp h3])
    have hc1 : ∀ᶠ w in 𝓝 v, ContinuousAt f w := by
      have hKo : IsOpen (toSphereThree ⁻¹' L.sphereImageᶜ) :=
        L.isClosed_sphereImage.isOpen_compl.preimage Canon.continuous_toSphereThree
      have hcd' : ContinuousOn (exteriorChart ∘ solidTorusCoord) chartCoordDomain := fun w hw =>
        (Canon.isLocalDiffeomorphAt_exteriorChart_coord
          hw).contMDiffAt.continuousAt.continuousWithinAt
      filter_upwards [hc0, hcd.continuousAt.preimage_mem_nhds ((hcd'.isOpen_inter_preimage
        Canon.isOpen_chartCoordDomain hKo).mem_nhds ⟨hdom, hoff'⟩)] with w hw hw'
      exact (((g.exterior_localDiffeomorph _ hw'.2).contMDiffAt.continuousAt.comp
        Canon.continuous_toSphereThree.continuousAt).comp
        (hcd'.continuousAt (Canon.isOpen_chartCoordDomain.mem_nhds hw'.1))).comp hw
    have htc : Continuous torusCoord := by
      unfold torusCoord
      fun_prop
    obtain ⟨U, hUsub, hU, hvU⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hc1 hΦ)
      (inter_mem (ball_mem_nhds v one_half_pos) (htc.continuousAt.preimage_mem_nhds hW)))
    have hpi : InjOn p U := fun w hw w' hw' e => by
      have e' : torusCoord w = torusCoord w' := hWi (hUsub hw).2.2 (hUsub hw').2.2 e
      simp only [torusCoord, Prod.mk.injEq] at e'
      obtain ⟨⟨e0, e1⟩, e2⟩ := e'
      have key : ∀ i : Fin 3, |w i - w' i| < 1 := fun i => by
        have h := (PiLp.norm_apply_le (w - v) i).trans_lt (mem_ball_iff_norm.1 (hUsub hw).2.1)
        have h' := (PiLp.norm_apply_le (w' - v) i).trans_lt (mem_ball_iff_norm.1 (hUsub hw').2.1)
        simp only [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at h h' ⊢
        constructor <;> linarith
      have key' : ∀ i : Fin 3, Circle.exp (Real.pi * w i) = Circle.exp (Real.pi * w' i) →
          w i = w' i := fun i hi => by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hi
        have hk' : w i - w' i = 2 * k :=
          mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk)
        obtain rfl : k = 0 := by
          by_contra hk0
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          have h2 := key i
          rw [hk', abs_mul, abs_two] at h2
          linarith
        simpa [sub_eq_zero] using hk'
      ext i
      fin_cases i
      exacts [key' 0 e0, key' 1 e1, e2]
    refine ⟨U, hU, hvU, fun w hw => (hUsub hw).1.1.continuousWithinAt,
      fun w hw w' hw' e => hpi hw hw' ?_,
      ((hq.2.1.contMDiff.continuous.comp htc).continuousOn), hpi, fun w hw => (hUsub hw).1.2⟩
    exact ((hUsub hw).1.2.symm.trans (congrArg Φ e)).trans (hUsub hw').1.2
  have hF : Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3)
      N.orientation f v :=
    Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation hU hvU hfc hfi hfd hfo
  have hP : Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3)
      M.orientation (Φ ∘ f) v :=
    (Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation hU hvU hpc hpi
      hpd hpo).congr ((hU.eventually_mem hvU).mono fun w hw => (hfp w hw).symm)
  exact Canon.isTopologicallyOrientationPreserving_of_at Φ.continuous Φ.injective
    ((Canon.isTopologicallyOrientationPreservingAt_comp_iff hU hvU hfc hfi isOpen_univ (mem_univ _)
      Φ.continuous.continuousOn Φ.injective.injOn hF).1 hP)

end Canon.TorusNecklace

end
