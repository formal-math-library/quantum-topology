/-
Orientations of products mapped into cylinders on signed submanifolds.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.SignedFrames
import Canon.Other.Proofs.TQFT.Extended.Cylinder
import Canon.Other.Proofs.TQFT.Extended.Transport

/-!
# Products mapped into cylinders

The product of a curve running forwards in time with an orientation-preserving map into a signed
submanifold is an orientation-preserving map into its cylinder.

## Main results

* `Canon.SignedSubmanifold.preservesAt_prod_cylinder`.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
  {P : SignedSubmanifold ℤˣ d V}
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {J : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A]
  [ChartedSpace HA A] [IsManifold J 1 A]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ] {HQ : Type*}
  [TopologicalSpace HQ] {I : ModelWithCorners ℝ EQ HQ} {Q : Type*} [TopologicalSpace Q]
  [ChartedSpace HQ Q] [IsManifold I 1 Q]

/-- Every orientation of a finite-dimensional space has, for one of the two signs, a positive
frame of the given sign. -/
theorem exists_isPositiveFrame_orientationOfSign (o : _root_.Orientation ℝ EQ
    (Fin (finrank ℝ EQ))) :
    ∃ s : ℤˣ, IsPositiveFrame (orientationOfSign o s) (finBasis ℝ EQ) := by
  rcases (finBasis ℝ EQ).orientation_eq_or_eq_neg o with h | h
  · exact ⟨1, by rw [orientationOfSign, if_pos rfl]; exact (isPositiveFrame_basis_iff _ _).2 h⟩
  · refine ⟨-1, ?_⟩
    rw [orientationOfSign, if_neg (by decide), h]
    exact (congrArg (IsPositiveFrame · _) (neg_neg _)).mpr (isPositiveFrame_orientation_self _)

/-- A curve running forwards in time times an orientation-preserving map into a signed
submanifold preserves orientations into the cylinder. -/
theorem preservesAt_prod_cylinder {oA : Manifold.Orientation J A} {oQ : Manifold.Orientation I Q}
    {g : Q → P.Space} {ψ : A × Q → P.cylinder.Space} {c : A → ℝ} {p : A × Q}
    (hψ : MDifferentiableAt (J.prod I) (𝓡 (d + 1)) ψ p)
    (hc : MDifferentiableAt J 𝓘(ℝ) c p.1) (hg : MDifferentiableAt I (𝓡 d) g p.2)
    (he : P.cylinder.incl ∘ ψ =ᶠ[𝓝 p] fun z => (c z.1, P.incl (g z.2)))
    (hA : finrank ℝ EA = 1) (hQ : finrank ℝ EQ = d) (a : EA)
    (ha : IsPositiveFrame (oA.toFun p.1) fun _ => a)
    (hca : 0 < id (α := ℝ) (mfderiv J 𝓘(ℝ) c p.1 a))
    (hgo : oQ.PreservesAt (Manifold.Orientation.ofOther P.orientation) g p.2) :
    (oA.prod oQ).PreservesAt (Manifold.Orientation.ofOther P.cylinder.orientation) ψ p := by
  obtain ⟨s, hs⟩ := exists_isPositiveFrame_orientationOfSign (EQ := EQ) (oQ.toFun p.2)
  set b : Fin d → EQ := fun i => finBasis ℝ EQ (Fin.cast hQ.symm i) with hb
  have hs' : IsPositiveFrame (orientationOfSign (oQ.toFun p.2) s)
      fun i => b (Fin.cast hQ i) := hs
  have hbij : Bijective (differential I (𝓡 d) g p.2) := by
    rw [Manifold.Orientation.preservesAt_iff_other] at hgo
    exact hgo.bijective
  set v : Fin d → V := fun i => differential I 𝓘(ℝ, V) (P.incl ∘ g) p.2 (b i)
  have hv : v = fun i => P.tangentMap (g p.2) (differential I (𝓡 d) g p.2 (b i)) := funext fun i =>
    DFunLike.congr_fun (mfderiv_comp p.2 ((P.contMDiff_incl _).mdifferentiableAt (by simp)) hg) _
  have hframe : IsTangentFrame P.carrier (P.incl (g p.2)) v := by
    refine ⟨P.incl_mem _, ?_, fun i => ?_⟩
    · rw [hv]
      exact ((finBasis ℝ EQ).linearIndependent.comp _ (Fin.cast_injective hQ.symm)).map'
        ((P.tangentMap (g p.2)).toLinearMap ∘ₗ (differential I (𝓡 d) g p.2).toLinearMap)
        (LinearMap.ker_eq_bot.2 ((P.injective_tangentMap _).comp hbij.1))
    · rw [hv]
      exact P.tangentMap_mem_span _ _
  have hsign : P.HasSign (P.incl (g p.2)) v s :=
    hasSign_of_preservesAt hg hQ b hs' hframe hgo
  have hd : finrank ℝ (EA × EQ) = d + 1 := by rw [finrank_prod, hA, hQ, add_comm]
  set B : Fin (d + 1) → EA × EQ := Fin.cons (a, 0) fun i => (0, b i)
  have hB : (fun i => B (Fin.cast hd i)) =
      prodFrame (fun _ => a) fun i => b (Fin.cast hQ i) := by
    funext i
    obtain ⟨k, rfl⟩ := (prodFrameEquiv EA EQ).surjective i
    rw [prodFrame, comp_apply, Equiv.symm_apply_apply]
    rcases k with j | j
    · have h : Fin.cast hd (prodFrameEquiv EA EQ (Sum.inl j)) = 0 := by
        apply Fin.ext
        have := j.2
        simp [prodFrameEquiv]
        omega
      simp [h, B]
    · have h : Fin.cast hd (prodFrameEquiv EA EQ (Sum.inr j)) = (Fin.cast hQ j).succ := by
        apply Fin.ext
        simp [prodFrameEquiv]
        omega
      simp [h, B]
  refine preservesAt_of_hasSign hψ hd B (s := s) ?_ ?_
  · rw [hB]
    let oa : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) := oA.toFun p.1
    let oq : _root_.Orientation ℝ EQ (Fin (finrank ℝ EQ)) := oQ.toFun p.2
    let op : _root_.Orientation ℝ (EA × EQ) (Fin (finrank ℝ (EA × EQ))) := (oA.prod oQ).toFun p
    have hop : op = prodOrientation oa oq := (prodOrientation_eq_prod oa oq).symm
    show IsPositiveFrame (orientationOfSign op s) _
    have hs'' : IsPositiveFrame (orientationOfSign oq s) fun i => b (Fin.cast hQ i) := hs'
    have ho : orientationOfSign op s = prodOrientation oa (orientationOfSign oq s) := by
      rw [hop]
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp [orientationOfSign]
      · rw [orientationOfSign, if_neg (by decide), orientationOfSign, if_neg (by decide)]
        exact (prodOrientation_neg_right _ _).symm
    rw [ho]
    exact (isPositiveFrame_prodOrientation_iff _ _ _ _).2 (Or.inl ⟨ha, hs''⟩)
  · have hz : P.cylinder.incl (ψ p) = (c p.1, P.incl (g p.2)) := he.self_of_nhds
    have hinclg : MDifferentiableAt I 𝓘(ℝ, V) (P.incl ∘ g) p.2 :=
      ((P.contMDiff_incl _).mdifferentiableAt (by simp)).comp p.2 hg
    have h1 := hc.hasMFDerivAt.comp p (hasMFDerivAt_fst (I := J) (I' := I) (M := A) (M' := Q) (x :=
        p))
    have h2 := hinclg.hasMFDerivAt.comp p (hasMFDerivAt_snd (I := J) (I' := I) (M := A) (M' := Q)
        (x := p))
    have h12 : HasMFDerivAt (J.prod I) 𝓘(ℝ, ℝ × V) (fun z => (c z.1, P.incl (g z.2))) p
        (((mfderiv J 𝓘(ℝ) c p.1).comp (ContinuousLinearMap.fst ℝ EA EQ)).prod
          ((mfderiv I 𝓘(ℝ, V) (P.incl ∘ g) p.2).comp (ContinuousLinearMap.snd ℝ EA EQ))) :=
      ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
    have hder := (h12.congr_of_eventuallyEq he).mfderiv
    set k : ℝ := id (α := ℝ) (mfderiv J 𝓘(ℝ) c p.1 a)
    have hw : (fun i => differential (J.prod I) 𝓘(ℝ, ℝ × V) (P.cylinder.incl ∘ ψ) p (B i)) =
        frameComb (Matrix.diagonal (Fin.cons k fun _ : Fin d => (1 : ℝ))) (cylinderFrame v) := by
      funext i
      refine (DFunLike.congr_fun hder (B i)).trans ?_
      show ((id (α := ℝ) (mfderiv J 𝓘(ℝ) c p.1 (B i).1)),
        id (α := V) (mfderiv I 𝓘(ℝ, V) (P.incl ∘ g) p.2 (B i).2)) = _
      refine Fin.cases ?_ (fun j => ?_) i
      · have h0 : id (α := V) (mfderiv I 𝓘(ℝ, V) (P.incl ∘ g) p.2 (0 : EQ)) = 0 := map_zero _
        simp [B, frameComb, cylinderFrame, Matrix.diagonal, k] at h0 ⊢
        exact h0
      · have h0 : id (α := ℝ) (mfderiv J 𝓘(ℝ) c p.1 (0 : EA)) = 0 := map_zero _
        simp [B, frameComb, cylinderFrame, Matrix.diagonal, k, v] at h0 ⊢
        exact ⟨h0, rfl⟩
    rw [hw, hz]
    refine P.cylinder.hasSign_of_det_pos (P.hasSign_cylinderFrame hsign _) ?_
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simpa using hca

end Canon.SignedSubmanifold
