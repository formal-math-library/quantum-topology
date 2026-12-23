/-
Smoothing of a p₁-structure of a bordism with a given homotopy on the ends.
-/
import Canon.AlgebraicTopology.TQFT.Invertible.CentralExtension
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.P1.Smoothing
import Canon.Lemmas.Manifold.GluedManifold

/-!
# Smoothing with a given homotopy on the ends

A p₁-structure of a bordism is joined by a path with a smooth one that is a product near the ends;
on the ends the path is a given one.  A homotopy on the ends extends over the collars, as two
p₁-structures differ by complex matrices of positive determinant.  Then the end of the path is
smoothed, with the product structures as given values near the boundary.

## Main results

* `BordismB.P1Cobordism.exists_homotopy_ends`: extension of a homotopy on the ends.
* `BordismB.P1Cobordism.exists_smooth_ends`: the same with a smooth end that is a product near the
  ends of the bordism.
-/

open Set Module Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.P1Lift.Smoothing

/-- Vectors have images with a real determinant when a basis has. -/
theorem det_eq_mul {V : Type*} [AddCommGroup V] [Module ℝ V] (B : Basis (Fin 3) ℝ V)
    (A : V →ₗ[ℝ] (Fin 3 → ℂ)) (u : Fin 3 → V) :
    (Matrix.of fun i j => A (u j) i).det =
      (B.det u : ℂ) * (Matrix.of fun i j => A (B j) i).det := by
  have h1 : (Matrix.of fun i j => A (u j) i) =
      (Matrix.of fun i j => A (B j) i) * (B.toMatrix u).map Complex.ofRealHom := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← B.sum_toMatrix_smul_self u j, map_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Pi.smul_apply, Complex.real_smul, mul_comm]
    rfl
  rw [h1, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Basis.det_apply, mul_comm]
  rfl

section TangentMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- The differential of a map that is smooth on an open set is smooth over this set. -/
theorem contMDiffAt_tangentMap {f : M → N} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I J ∞ f U)
    {v : TangentBundle I M} (hv : v.proj ∈ U) :
    ContMDiffAt I.tangent J.tangent ∞ (tangentMap I J f) v := by
  have h1 := (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).contMDiffAt
    ((hU.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds hv)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(hU.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds hv]
    with w hw
  exact (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ hw)
    ((hf.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp))).symm

end TangentMap

section Collar

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y] {o : Orientation (𝓡 2) Y} {c : EuclideanHalfSpace 1 × Y → X}

/-- The linear family on a collar which does not depend on the coordinate of the collar. -/
theorem exists_collarFamily (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c)
    (hi : Injective c) (s : ℝ) (θ : P1Lift o 1)
    (hθ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2).tangent) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : (Fin 1 → ℝ) × TangentBundle (𝓡 2) Y => θ.toFun q.2.proj (q.1, q.2.2)) :
    ∃ C : (x : X) → (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x →ₗ[ℝ] (Fin 3 → ℂ),
      (∀ p (u : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p),
        C (c p) (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p u) =
          θ.toFun p.2 (fun _ => s * u.1 0, u.2)) ∧
      (∀ v : TangentBundle (𝓡∂ 3) X, v.proj ∈ range c →
        ContMDiffAt (𝓡∂ 3).tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
          (fun v : TangentBundle (𝓡∂ 3) X => C v.proj (0, v.2)) v) ∧
      ∀ (h : 0 + finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3), ∀ x ∈ range c,
        ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x),
          ∃ r : ℝ, frameDet h (C x) b = r := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun _ => 0, fun p => isEmptyElim p.2, fun v hv => isEmptyElim hv.choose.2,
      fun _ x hx => isEmptyElim hx.choose.2⟩
  let g : X → EuclideanHalfSpace 1 × Y := invFun c
  have hg : ∀ p, g (c p) = p := leftInverse_invFun hi
  have hco : IsOpen (range c) := hc.isOpen_range
  have hgs : ContMDiffOn (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ g (range c) := by
    rintro _ ⟨p, rfl⟩
    exact (Manifold.isLocalDiffeomorphAt_invFun hc hi p).contMDiffAt.contMDiffWithinAt
  let T : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2) :=
    LinearMap.prodMap (s • (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toLinearMap) LinearMap.id
  let C (x : X) : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x →ₗ[ℝ] (Fin 3 → ℂ) :=
    θ.toFun (g x).2 ∘ₗ T ∘ₗ (mfderiv (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) g x).toLinearMap ∘ₗ
      LinearMap.snd ℝ _ _
  refine ⟨C, fun p u => ?_, fun v hv => ?_, ?_⟩
  · have h1 : mfderiv (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) g (c p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p u) = u := by
      have h2 := mfderiv_comp (I' := 𝓡∂ 3) p
        (((hgs _ ⟨p, rfl⟩).contMDiffAt (hco.mem_nhds ⟨p, rfl⟩)).mdifferentiableAt (by simp))
        ((hc p).contMDiffAt.mdifferentiableAt (by simp))
      rw [show g ∘ c = id from funext hg, mfderiv_id] at h2
      exact (DFunLike.congr_fun h2 u).symm
    have h3 : T u = (fun _ => s * u.1 0, u.2) := by
      refine Prod.ext (funext fun i => ?_) rfl
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    calc C (c p) (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p u)
        = θ.toFun (g (c p)).2 (T (mfderiv (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) g (c p)
            (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p u))) := rfl
      _ = θ.toFun (g (c p)).2 (T u) := by rw [h1]
      _ = θ.toFun p.2 (T u) :=
          congrArg (fun q : EuclideanHalfSpace 1 × Y => θ.toFun q.2 (T u)) (hg p)
      _ = θ.toFun p.2 (fun _ => s * u.1 0, u.2) := congrArg (θ.toFun p.2) h3
  · have h1 := contMDiffAt_tangentMap hco hgs hv
    have h2 := (contMDiff_equivTangentBundleProd (n := ∞) (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1)
      (I' := 𝓡 2) (M' := Y)).contMDiffAt.comp v h1
    have h3 := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) (EuclideanHalfSpace 1)
      (𝓡∂ 1)).contMDiffAt.comp v (contMDiffAt_fst.comp v h2)
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin 1 → ℝ) :=
      LinearMap.toContinuousLinearMap (s • (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toLinearMap)
    have h4 := A.contMDiff.contMDiffAt.comp v h3
    exact (hθ.contMDiffAt.comp v (h4.prodMk (contMDiffAt_snd.comp v h2)))
  · intro h x hx b
    obtain ⟨b', -⟩ := exists_basis_chartFrame (I := 𝓡 2) (mem_chartBase (I := 𝓡 2) (g x).2)
    obtain ⟨B, hB⟩ := exists_basis_stabilizedFrame θ.add_finrank b'
    obtain ⟨r, -, -, hr⟩ := θ.det_sign (g x).2 b'
    have h1 := det_eq_mul B (θ.toFun (g x).2) fun j =>
      T (mfderiv (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) g x (stabilizedFrame h b j).2)
    rw [hB, hr, ← Complex.ofReal_mul] at h1
    exact ⟨_, h1⟩

omit [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] in
/-- A homotopy of matrices on the end of a collar extends to a homotopy on the whole space that is
constant outside the collar. -/
theorem exists_extension [T2Space X] [CompactSpace Y] (hc : IsOpenEmbedding c)
    {G : unitInterval × Y → Matrix (Fin 3) (Fin 3) ℂ} (hG : Continuous G)
    (hG0 : ∀ y, G (0, y) = 1) (hdet : ∀ z, HasPosDet (G z)) :
    ∃ Γ : unitInterval × X → Matrix (Fin 3) (Fin 3) ℂ, Continuous Γ ∧ (∀ z, HasPosDet (Γ z)) ∧
      (∀ x, Γ (0, x) = 1) ∧ (∀ u y, Γ (u, c (halfLineMk 0, y)) = G (u, y)) ∧
      ∀ u, ∀ x ∉ range c, Γ (u, x) = 1 := by
  classical
  let χ : EuclideanHalfSpace 1 → unitInterval := fun t =>
    projIcc 0 1 zero_le_one (1 - halfLineCoord t)
  have hχ : Continuous χ := continuous_projIcc.comp (continuous_const.sub continuous_halfLineCoord)
  let f : unitInterval × EuclideanHalfSpace 1 × Y → Matrix (Fin 3) (Fin 3) ℂ := fun q =>
    G (q.1 * χ q.2.1, q.2.2)
  have hf : Continuous f := hG.comp ((continuous_fst.mul
    (hχ.comp (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  let Γ : unitInterval × X → Matrix (Fin 3) (Fin 3) ℂ := fun z =>
    if h : z.2 ∈ range c then f (z.1, h.choose) else 1
  have hΓ : ∀ u p, Γ (u, c p) = f (u, p) := fun u p => by
    have h : c p ∈ range c := ⟨p, rfl⟩
    simp only [Γ, dif_pos h, hc.injective h.choose_spec]
  have hΓ' : ∀ u, ∀ x ∉ range c, Γ (u, x) = 1 := fun u x hx => dif_neg hx
  -- outside a compact part of the collar the matrices are one
  let K : Set X := c '' {p | halfLineCoord p.1 ≤ 1}
  have hK : IsClosed K := by
    have h1 : {p : EuclideanHalfSpace 1 × Y | halfLineCoord p.1 ≤ 1} =
        (halfLineMk '' Icc 0 1) ×ˢ univ := by
      ext p
      simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true]
      refine ⟨fun h => ⟨_, ⟨p.1.2, h⟩, halfLineMk_coord _⟩, ?_⟩
      rintro ⟨t, ht, h⟩
      rw [← h, halfLineCoord_mk_of_nonneg ht.1]
      exact ht.2
    have h2 : IsCompact {p : EuclideanHalfSpace 1 × Y | halfLineCoord p.1 ≤ 1} := by
      rw [h1]
      exact (isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ
    exact (h2.image hc.continuous).isClosed
  have hΓK : ∀ u, ∀ x ∉ K, Γ (u, x) = 1 := fun u x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      have h1 : 1 < halfLineCoord p.1 := not_le.1 fun h2 => hx ⟨p, h2, rfl⟩
      rw [hΓ]
      have h2 : χ p.1 = 0 := projIcc_of_le_left zero_le_one (by linarith)
      simp only [f, h2, mul_zero, hG0]
    · exact hΓ' u x h
  refine ⟨Γ, continuous_iff_continuousAt.2 fun z => ?_, fun z => ?_, fun x => ?_, fun u y => ?_,
    hΓ'⟩
  · by_cases h : z.2 ∈ range c
    · obtain ⟨u, x⟩ := z
      obtain ⟨p, rfl⟩ := h
      have h1 : IsOpenEmbedding (Prod.map id c : unitInterval × EuclideanHalfSpace 1 × Y → _) :=
        IsOpenEmbedding.id.prodMap hc
      refine (h1.continuousAt_iff (x := (u, p))).1 (hf.continuousAt.congr (.of_forall fun q => ?_))
      exact (hΓ q.1 q.2).symm
    · have h1 : z.2 ∉ K := fun h2 => h (image_subset_range _ _ h2)
      have h2 : ∀ᶠ w : unitInterval × X in 𝓝 z, w.2 ∈ Kᶜ :=
        continuousAt_snd.eventually (hK.isOpen_compl.mem_nhds h1)
      exact continuousAt_const.congr (h2.mono fun w hw => (hΓK w.1 w.2 hw).symm)
  · by_cases h : z.2 ∈ range c
    · obtain ⟨u, x⟩ := z
      obtain ⟨p, rfl⟩ := h
      rw [hΓ]
      exact hdet _
    · rw [show Γ z = 1 from hΓ' z.1 z.2 h]
      exact ⟨1, one_pos, by simp⟩
  · by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      rw [hΓ]
      simp only [f, zero_mul, hG0]
    · exact hΓ' 0 x h
  · rw [hΓ]
    have h2 : χ (halfLineMk 0) = 1 := by
      simp only [χ]
      rw [projIcc_of_right_le zero_le_one (by simp)]
      rfl
    simp only [f, h2, mul_one]

omit [IsManifold (𝓡∂ 3) ∞ X] in
/-- A linear family that does not depend on the coordinate of the collar is determined by its values
on the end. -/
theorem eq_of_stableEndMap (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) {s : ℝ}
    (hs : s * s = 1) {θ : P1Lift o 1} {y : Y}
    {C L : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) (c (halfLineMk 0, y)) →ₗ[ℝ] (Fin 3 → ℂ)}
    (hC : ∀ u : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) (halfLineMk 0, y),
      C (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y) u) =
        θ.toFun y (fun _ => s * u.1 0, u.2))
    (hL : ∀ v, L (0, BordismB.stableEndMap c s y v) = θ.toFun y v) : C = L := by
  have h1 : Surjective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y)) :=
    ((hc (halfLineMk 0, y)).mfderivToContinuousLinearEquiv (by simp)).surjective
  refine LinearMap.ext fun w => ?_
  obtain ⟨a, w⟩ := w
  obtain rfl : a = 0 := Subsingleton.elim a 0
  obtain ⟨u, rfl⟩ := h1 w
  rw [hC, ← hL]
  have h2 : BordismB.stableEndMap c s y (fun _ => s * u.1 0, u.2) =
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y) u := by
    refine congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y)) (Prod.ext ?_ rfl)
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show (EuclideanSpace.single (0 : Fin 1) (s * (s * u.1 0))) 0 = u.1 0
    simp [← mul_assoc, hs]
  rw [h2]

omit [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] in
/-- An open set around the end of a collar contains a part of the collar. -/
theorem exists_forall_lt_mem [CompactSpace Y] (hc : Continuous c) {V : Set X} (hV : IsOpen V)
    (h : ∀ y, c (halfLineMk 0, y) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y, p.1.1 0 < ε → c p ∈ V := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ (univ : Set Y), c (halfLineMk t, y) ∈ V := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h2 : Continuous fun q : ℝ × Y => c (halfLineMk q.1, q.2) :=
      hc.comp ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)
    exact h2.continuousAt.eventually (hV.mem_nhds (h y))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε, hε, fun p hp => ?_⟩
  have h4 := h3 (y := halfLineCoord p.1) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (a := halfLineCoord p.1) p.1.2]
    exact hp) p.2 (mem_univ _)
  rwa [halfLineMk_coord] at h4

end Collar

end Manifold.P1Lift.Smoothing

open Manifold Manifold.P1Lift.Smoothing

namespace BordismB.P1Cobordism

variable {M N : P1Surface}

/-- The restriction of a homotopy of p₁-structures to the ends can be prescribed. -/
theorem exists_homotopy_ends (X : P1Cobordism M N)
    {HM : unitInterval → P1Lift M.manifold.orientation 1}
    {HN : unitInterval → P1Lift N.manifold.orientation 1}
    (hHM : Continuous (total fun u => (HM u).toFun)) (hHM0 : HM 0 = M.p1Structure)
    (hHN : Continuous (total fun u => (HN u).toFun)) (hHN0 : HN 0 = N.p1Structure) :
    ∃ K : unitInterval → P1Lift X.bordism.orientation 0,
      Continuous (total fun u => (K u).toFun) ∧ K 0 = X.p1Structure ∧
      (∀ u y v, (K u).toFun (X.bordism.inCollar (halfLineMk 0, y))
        (0, stableEndMap X.bordism.inCollar 1 y v) = (HM u).toFun y v) ∧
      ∀ u y v, (K u).toFun (X.bordism.outCollar (halfLineMk 0, y))
        (0, stableEndMap X.bordism.outCollar (-1) y v) = (HN u).toFun y v := by
  have key : ∀ {P : P1Surface} {H : unitInterval → P1Lift P.manifold.orientation 1}
      (_ : Continuous (total fun u => (H u).toFun)) (_ : H 0 = P.p1Structure)
      {c : EuclideanHalfSpace 1 × P.manifold.carrier → X.bordism.carrier}
      (_ : Topology.IsOpenEmbedding c),
      ∃ Γ : unitInterval × X.bordism.carrier → Matrix (Fin 3) (Fin 3) ℂ, Continuous Γ ∧
        (∀ z, P1Lift.HasPosDet (Γ z)) ∧ (∀ x, Γ (0, x) = 1) ∧
        (∀ u y v, (H u).toFun y v = (Γ (u, c (halfLineMk 0, y))).mulVec (P.p1Structure.toFun y v)) ∧
        ∀ u, ∀ x ∉ range c, Γ (u, x) = 1 := fun {P H} hH h0 {c} hc => by
    have hF : Continuous (total fun _ : unitInterval => P.p1Structure.toFun) :=
      P.p1Structure.continuous_toFun.comp continuous_snd
    obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := exists_extension hc
      (G := ratio (fun _ => P.p1Structure) fun u => (H u).toFun)
      (continuous_iff_continuousAt.2 fun z => continuousAt_ratio hF fun v _ => hH.continuousAt)
      (fun y => ratio_eq_one (by rw [h0])) fun z => hasPosDet_ratio H z
    refine ⟨Γ, h1, h2, h3, fun u y v => ?_, h5⟩
    rw [h4]
    exact ratio_mulVec (F := fun _ => P.p1Structure) (B := fun u => (H u).toFun) (u, y) v
  obtain ⟨A, hA, hAd, hA0, hAM, hA1⟩ := key hHM hHM0 X.bordism.isOpenEmbedding_inCollar
  obtain ⟨B, hB, hBd, hB0, hBN, hB1⟩ := key hHN hHN0 X.bordism.isOpenEmbedding_outCollar
  have hAB : ∀ z, P1Lift.HasPosDet (A z * B z) := fun z => by
    obtain ⟨r, hr, h1⟩ := hAd z
    obtain ⟨s, hs, h2⟩ := hBd z
    exact ⟨r * s, mul_pos hr hs, by rw [Matrix.det_mul, h1, h2, Complex.ofReal_mul]⟩
  have hc : Continuous fun z => A z * B z := hA.matrix_mul hB
  refine ⟨fun u => X.p1Structure.twist (fun x => A (u, x) * B (u, x))
    (hc.comp (Continuous.prodMk_right u)) fun x => hAB (u, x), ?_, ?_, fun u y v => ?_,
    fun u y v => ?_⟩
  · have h1 : Continuous fun q : unitInterval × (Fin 0 → ℝ) ×
        TangentBundle (𝓡∂ 3) X.bordism.carrier => A (q.1, q.2.2.proj) * B (q.1, q.2.2.proj) :=
      hc.comp (continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp
        (continuous_snd.comp continuous_snd)))
    exact h1.matrix_mulVec (X.p1Structure.continuous_toFun.comp continuous_snd)
  · refine P1Lift.ext_toFun (funext fun x => LinearMap.ext fun v => ?_)
    rw [P1Lift.twist_toFun, hA0, hB0, Matrix.one_mul, Matrix.one_mulVec]
  · rw [P1Lift.twist_toFun, X.restrict_inCollar, hB1 u _ (fun ⟨q, hq⟩ =>
      X.bordism.inCollar_ne_outCollar _ q hq.symm), Matrix.mul_one, hAM]
  · rw [P1Lift.twist_toFun, X.restrict_outCollar, hA1 u _ (fun ⟨q, hq⟩ =>
      X.bordism.inCollar_ne_outCollar q _ hq), Matrix.one_mul, hBN]

/-- **Smoothing with a given homotopy on the ends.**  Homotopies of the p₁-structures of the two
ends to smooth ones extend to a homotopy of the p₁-structure of the bordism to a smooth one that
does not depend on the coordinates of the collars near the ends. -/
theorem exists_smooth_ends (X : P1Cobordism M N)
    {HM : unitInterval → P1Lift M.manifold.orientation 1}
    {HN : unitInterval → P1Lift N.manifold.orientation 1}
    (hHM : Continuous fun q : unitInterval × (Fin 1 → ℝ) × TangentBundle (𝓡 2) M.manifold.carrier =>
      (HM q.1).toFun q.2.2.proj (q.2.1, q.2.2.2)) (hHM0 : HM 0 = M.p1Structure)
    (hHM1 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2).tangent) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : (Fin 1 → ℝ) × TangentBundle (𝓡 2) M.manifold.carrier =>
        (HM 1).toFun q.2.proj (q.1, q.2.2))
    (hHN : Continuous fun q : unitInterval × (Fin 1 → ℝ) × TangentBundle (𝓡 2) N.manifold.carrier =>
      (HN q.1).toFun q.2.2.proj (q.2.1, q.2.2.2)) (hHN0 : HN 0 = N.p1Structure)
    (hHN1 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2).tangent) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : (Fin 1 → ℝ) × TangentBundle (𝓡 2) N.manifold.carrier =>
        (HN 1).toFun q.2.proj (q.1, q.2.2)) :
    ∃ K : unitInterval → P1Lift X.bordism.orientation 0,
      (Continuous fun q : unitInterval × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) X.bordism.carrier =>
        (K q.1).toFun q.2.2.proj (q.2.1, q.2.2.2)) ∧ K 0 = X.p1Structure ∧
      (ContMDiff (𝓡∂ 3).tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
        fun v : TangentBundle (𝓡∂ 3) X.bordism.carrier => (K 1).toFun v.proj (0, v.2)) ∧
      (∀ u y v, (K u).toFun (X.bordism.inCollar (halfLineMk 0, y))
        (0, stableEndMap X.bordism.inCollar 1 y v) = (HM u).toFun y v) ∧
      (∀ u y v, (K u).toFun (X.bordism.outCollar (halfLineMk 0, y))
        (0, stableEndMap X.bordism.outCollar (-1) y v) = (HN u).toFun y v) ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × M.manifold.carrier, p.1.1 0 < ε →
          ∀ w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p,
          (K 1).toFun (X.bordism.inCollar p)
              (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) X.bordism.inCollar p w) =
            (HM 1).toFun p.2 (fun _ => w.1 0, w.2)) ∧
        ∀ p : EuclideanHalfSpace 1 × N.manifold.carrier, p.1.1 0 < ε →
          ∀ w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p,
          (K 1).toFun (X.bordism.outCollar p)
              (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) X.bordism.outCollar p w) =
            (HN 1).toFun p.2 (fun _ => -w.1 0, w.2) := by
  classical
  obtain ⟨K₁, hK, hK0, hKM, hKN⟩ := X.exists_homotopy_ends hHM hHM0 hHN hHN0
  obtain ⟨A, hA, hAs, hAd⟩ := exists_collarFamily X.bordism.isLocalDiffeomorph_inCollar
    X.bordism.injective_inCollar 1 (HM 1) hHM1
  obtain ⟨B, hB, hBs, hBd⟩ := exists_collarFamily X.bordism.isLocalDiffeomorph_outCollar
    X.bordism.injective_outCollar (-1) (HN 1) hHN1
  let C (x : X.bordism.carrier) : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x →ₗ[ℝ] (Fin 3 → ℂ) :=
    if x ∈ range X.bordism.inCollar then A x else B x
  have hCA : ∀ x ∈ range X.bordism.inCollar, C x = A x := fun x hx => if_pos hx
  have hCB : ∀ x ∈ range X.bordism.outCollar, C x = B x := fun x hx =>
    if_neg (disjoint_right.1 X.bordism.disjoint_range hx)
  have hAo := X.bordism.isOpenEmbedding_inCollar.isOpen_range
  have hBo := X.bordism.isOpenEmbedding_outCollar.isOpen_range
  have hS : (𝓡∂ 3).boundary X.bordism.carrier =
      range (fun y => X.bordism.inCollar (halfLineMk 0, y)) ∪
        range fun y => X.bordism.outCollar (halfLineMk 0, y) := by
    rw [← X.bordism.image_inCollar_zero, ← X.bordism.image_outCollar_zero]
    exact X.bordism.boundary_eq
  have hSW : (𝓡∂ 3).boundary X.bordism.carrier ⊆
      range X.bordism.inCollar ∪ range X.bordism.outCollar := by
    rw [hS]
    exact union_subset_union (range_subset_iff.2 fun y => mem_range_self _)
      (range_subset_iff.2 fun y => mem_range_self _)
  obtain ⟨K, h1, h2, h3, h4, V, hV, hSV, h5⟩ := exists_path_smooth_end hK
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)) (hAo.union hBo) hSW (C := C)
    (fun v hv => by
      rcases hv with hv | hv
      · refine (hAs v hv).congr_of_eventuallyEq ?_
        filter_upwards [(hAo.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hv] with w hw
        rw [hCA _ hw]
      · refine (hBs v hv).congr_of_eventuallyEq ?_
        filter_upwards [(hBo.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hv] with w hw
        rw [hCB _ hw])
    (fun h x hx b => by
      rcases hx with hx | hx
      · rw [hCA x hx]
        exact hAd h x hx b
      · rw [hCB x hx]
        exact hBd h x hx b)
    (fun x hx => by
      rw [hS] at hx
      rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [hCA _ (mem_range_self _)]
        exact eq_of_stableEndMap X.bordism.isLocalDiffeomorph_inCollar (by norm_num)
          (fun u => hA _ u) fun v => hKM 1 y v
      · rw [hCB _ (mem_range_self _)]
        exact eq_of_stableEndMap X.bordism.isLocalDiffeomorph_outCollar (by norm_num)
          (fun u => hB _ u) fun v => hKN 1 y v)
  have hin : ∀ y, X.bordism.inCollar (halfLineMk 0, y) ∈ (𝓡∂ 3).boundary X.bordism.carrier :=
    fun y => hS ▸ Or.inl ⟨y, rfl⟩
  have hout : ∀ y, X.bordism.outCollar (halfLineMk 0, y) ∈ (𝓡∂ 3).boundary X.bordism.carrier :=
    fun y => hS ▸ Or.inr ⟨y, rfl⟩
  obtain ⟨ε, hε, hεV⟩ := exists_forall_lt_mem X.bordism.continuous_inCollar hV fun y => hSV (hin y)
  obtain ⟨δ, hδ, hδV⟩ := exists_forall_lt_mem X.bordism.continuous_outCollar hV
    fun y => hSV (hout y)
  refine ⟨K, h1, h2.trans hK0, h3, fun u y v => ?_, fun u y v => ?_, min ε δ, lt_min hε hδ,
    fun p hp w => ?_, fun p hp w => ?_⟩
  · rw [h4 u _ (hin y), hKM]
  · rw [h4 u _ (hout y), hKN]
  · rw [h5 _ (hεV p (hp.trans_le (min_le_left _ _))), hCA _ (mem_range_self p), hA]
    simp only [one_mul]
  · rw [h5 _ (hδV p (hp.trans_le (min_le_right _ _))), hCB _ (mem_range_self p), hB]
    simp only [neg_mul, one_mul]

end BordismB.P1Cobordism
