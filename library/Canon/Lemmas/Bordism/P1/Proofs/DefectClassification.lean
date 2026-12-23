/-
The Hirzebruch defect tells the p₁-structures of a closed connected three-manifold apart.
-/
import Canon.Bridge.Proofs.Manifold.Parallelisable
import Canon.Lemmas.Bordism.P1.MatrixAction
import Canon.Lemmas.Bordism.P1.Proofs.HirzebruchDefect
import Canon.Lemmas.Bordism.P1.QuaternionCube
import Canon.Lemmas.Bordism.P1.TwistDefect
import Canon.Lemmas.Manifold.StandardFraming.Smoothing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramingDegree

/-!
# The p₁-structures of a closed connected three-manifold

Turning a p₁-structure by the map of degree one to the unit quaternions lowers its Hirzebruch defect
by one, and up to homotopy the powers of this map lead from one p₁-structure to all others.  So two
p₁-structures are homotopic exactly if they have the same defect, and the defects are one real
number plus all integers.

## Main results

* `BordismB.IsHirzebruchDefect.homotopic_iff`: p₁-structures are homotopic if and only if they have
  the same defect.
* `BordismB.IsHirzebruchDefect.exists_iff`: the numbers which are defects.
-/

open Set Filter Module Manifold Manifold.P1Lift Manifold3.KKT Metric
  FurtherProofs.KuperbergFramed
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : VecThree → M} {c : C(M, Metric.sphere (0 : ℍ[ℝ]) 1)}

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- The map of degree one is smooth. -/
theorem contMDiff_of_twistQuaternion (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (hc : ∀ w, (c (e w) : ℍ[ℝ]) = -twistQuaternion w) (hc' : ∀ x ∉ range e, c x = 1) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (c x : ℍ[ℝ]) := fun x => by
  by_cases hx : x ∈ range e
  · obtain ⟨w, rfl⟩ := hx
    refine (he w).contMDiffAt_comp_iff.1 ?_
    rw [show (fun x => (c x : ℍ[ℝ])) ∘ e = fun w => -twistQuaternion w from funext hc]
    exact contDiff_twistQuaternion.neg.contMDiff.contMDiffAt
  · have hK : IsClosed (e '' closedBall 0 1) :=
      ((isCompact_closedBall 0 1).image he.contMDiff.continuous).isClosed
    refine (contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
    by_cases hy' : y ∈ range e
    · obtain ⟨w, rfl⟩ := hy'
      rw [hc, twistQuaternion_eq_neg_one, neg_neg]
      exact (not_le.1 fun h => hy ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩).le
    · rw [hc' y hy', Metric.unitSphere.coe_one]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The powers of a smooth map to the unit quaternions are smooth. -/
theorem contMDiff_coe_zpow (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (c x : ℍ[ℝ])) (n : ℤ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ((c ^ n) x : ℍ[ℝ]) := fun x => by
  have h0 : ∀ k : ℕ, (c x : ℍ[ℝ]) ^ k ≠ 0 := fun k => pow_ne_zero k (coe_sphere_ne_zero (c x))
  have h : ContDiffAt ℝ ∞ (fun q : ℍ[ℝ] => q ^ n) (c x) := by
    cases n with
    | ofNat k => simpa using contDiffAt_id.pow k
    | negSucc k =>
      simp only [zpow_negSucc, ← Ring.inverse_eq_inv']
      exact (contDiffAt_ringInverse ℝ (Units.mk0 _ (h0 (k + 1)))).comp (c x : ℍ[ℝ])
        (contDiffAt_id.pow (k + 1))
  exact (h.contMDiffAt.comp x (hc x)).congr_of_eventuallyEq (.of_forall fun y =>
    (congrArg Subtype.val (ContinuousMap.zpow_apply c n y)).trans (unitSphere.coe_zpow _ n))

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The matrix of a smooth map to the unit quaternions has smooth entries. -/
theorem contMDiff_quaternionBlock_apply
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (c x : ℍ[ℝ])) (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (quaternionBlock (c x)).1 i j := by
  cases i using Fin.cases with
  | zero => exact contMDiff_const
  | succ i => cases j using Fin.cases with
    | zero => exact contMDiff_const
    | succ j => exact (LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℂ i j).comp
        Quaternion.toMatrix.toLinearMap)).contMDiff.comp hc

/-- The integral of the cube of the Maurer–Cartan form of a power of the map of degree one. -/
theorem integral_cubeForm_zpow [ConnectedSpace M] (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (hi : Function.Injective e) (ho : ∀ w, (Manifold.Orientation.euclidean 3).PreservesAt o e w)
    (hc : ∀ w, (c (e w) : ℍ[ℝ]) = -twistQuaternion w) (hc' : ∀ x ∉ range e, c x = 1)
    {τ : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {p : ℝ} (hp : IsFramingNumber o τ p)
    (n : ℤ) :
    1 / (24 * Real.pi ^ 2) * Manifold.integral (𝓡 3) o (cubeForm fun x => unitEnd ((c ^ n) x)) =
      -n := by
  have hs := contMDiff_coe_zpow (contMDiff_of_twistQuaternion he hc hc') n
  have hp' := hasFramingNumber_of_isFramingNumber hp
  have h1 := (hp'.change (contDiff_rotor.contMDiff.comp hs) fun x =>
    det_rotor_pos (coe_sphere_ne_zero ((c ^ n) x))).unique (hp'.rotor_zpow he hi ho hc hc' n)
  have h2 : (cubeForm fun x => unitEnd ((c ^ n) x)) =
      fun x => (1 / 4 : ℝ) • cubeTraceForm (fun x => rotor ((c ^ n) x)) x := funext fun x =>
    cubeForm_quaternion (hs.mdifferentiable (by simp) x) fun y => norm_eq_of_mem_sphere _
  have h3 : Manifold.integral (𝓡 3) o (cubeForm fun x => unitEnd ((c ^ n) x)) =
      1 / 4 * Manifold.integral (𝓡 3) o (cubeTraceForm fun x => rotor ((c ^ n) x)) := by
    have hd : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
    rw [h2, Manifold.integral, Manifold.integral, dif_pos hd, dif_pos hd]
    exact Manifold.chartSum_smul (𝓡 3) o _ _ hd _ _ _ _
  rw [h3]
  have h4 : p - 1 / (24 * Real.pi ^ 2) *
      Manifold.integral (𝓡 3) o (cubeTraceForm fun x => rotor ((c ^ n) x)) = p + 4 * n := h1
  linarith

/-- A closed connected oriented three-manifold has a smooth framing with a Pontryagin number. -/
theorem exists_isFramingNumber [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (τ : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x) (p : ℝ), IsFramingNumber o τ p := by
  let N : ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace N.carrier := ‹ConnectedSpace M›
  obtain ⟨A, hA, hc⟩ := N.exists_coframe
  obtain ⟨τ, hτ, hpos⟩ := Manifold.exists_smooth_positive_frame o A hA hc
  let b (x : M) : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (τ x)
  have hb : ∀ i x, b x i = τ x (EuclideanSpace.single i 1) := fun i x => by simp [b]
  have hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ :=
    ⟨fun {x} _ => by simpa only [← hb] using (b x).linearIndependent,
      fun {x} _ => by simpa only [← hb] using (b x).span_eq.ge, fun i => (hτ _).contMDiffOn⟩
  exact ⟨τ, Manifold.exists_isFramingNumber
    (isFraming_of_continuous (fun i => (hτ _).continuous) hpos) hF⟩

/-- **The p₁-structures of a closed connected three-manifold**, up to homotopy, with their
Hirzebruch defects. -/
theorem exists_family_isHirzebruchDefect [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (p : ℝ) (φ : ℤ → P1Lift o 0), (∀ n : ℤ, IsHirzebruchDefect (φ n) (p - n)) ∧
      ∀ α : P1Lift o 0, ∃ n, α.Homotopic (φ n) := by
  obtain ⟨τ, p, hp⟩ := exists_isFramingNumber o
  obtain ⟨e, c, he, hi, ho, hc, hc', h⟩ := exists_forall_homotopic_zpow_twist o
  refine ⟨p, fun n => (P1Lift.ofFraming hp.1).twistMap (quaternionBlock.comp (c ^ n)),
    fun n => ?_, fun α => ?_⟩
  · have h1 := isHirzebruchDefect_twist_ofFraming hp
      (continuous_subtype_val.comp (quaternionBlock.comp (c ^ n)).continuous)
      (fun x => (quaternionBlock ((c ^ n) x)).2) (contMDiff_quaternionBlock_apply
        (contMDiff_coe_zpow (contMDiff_of_twistQuaternion he hc hc') n))
    exact (congrArg (IsHirzebruchDefect _) ((sub_eq_add_neg p n).trans (congrArg (p + ·)
      (integral_cubeForm_zpow he hi ho hc hc' hp n).symm))).mpr h1
  · obtain ⟨g, rfl⟩ := exists_eq_twistMap (P1Lift.ofFraming hp.1) α
    obtain ⟨u, hu⟩ := exists_homotopic_quaternionBlock (F := EuclideanSpace ℝ (Fin 3)) (by simp) g
    obtain ⟨n, hn⟩ := h u
    exact ⟨n, homotopic_twistMap _
      (hu.trans ((ContinuousMap.Homotopic.refl quaternionBlock).comp hn))⟩

variable [ConnectedSpace M] {α β : P1Lift o 0} {s t : ℝ}

/-- **The Hirzebruch defect classifies the p₁-structures**: on a closed connected three-manifold
they are homotopic if and only if they have the same defect. -/
theorem IsHirzebruchDefect.homotopic_iff (hα : IsHirzebruchDefect α s)
    (hβ : IsHirzebruchDefect β t) : α.Homotopic β ↔ s = t := by
  refine ⟨fun h => (existsUnique_isHirzebruchDefect α).unique hα (hβ.of_homotopic h), ?_⟩
  rintro rfl
  obtain ⟨p, φ, hφ, h⟩ := exists_family_isHirzebruchDefect o
  obtain ⟨m, hm⟩ := h α
  obtain ⟨n, hn⟩ := h β
  have h1 := (existsUnique_isHirzebruchDefect α).unique hα ((hφ m).of_homotopic hm)
  have h2 := (existsUnique_isHirzebruchDefect β).unique hβ ((hφ n).of_homotopic hn)
  obtain rfl : m = n := Int.cast_injective (α := ℝ) (by linarith)
  exact homotopic_equivalence.trans hm (homotopic_equivalence.symm hn)

/-- **The defects of the p₁-structures** of a closed connected three-manifold are one of them and
the numbers which differ from it by integers. -/
theorem IsHirzebruchDefect.exists_iff (hα : IsHirzebruchDefect α s) :
    (∃ β : P1Lift o 0, IsHirzebruchDefect β t) ↔ ∃ n : ℤ, t = s + n := by
  obtain ⟨p, φ, hφ, h⟩ := exists_family_isHirzebruchDefect o
  obtain ⟨m, hm⟩ := h α
  have h1 := (existsUnique_isHirzebruchDefect α).unique hα ((hφ m).of_homotopic hm)
  constructor
  · rintro ⟨β, hβ⟩
    obtain ⟨n, hn⟩ := h β
    have h2 := (existsUnique_isHirzebruchDefect β).unique hβ ((hφ n).of_homotopic hn)
    exact ⟨m - n, by push_cast; linarith⟩
  · rintro ⟨n, rfl⟩
    refine ⟨φ (m - n), ?_⟩
    convert hφ (m - n) using 1
    push_cast
    linarith

end BordismB

end
