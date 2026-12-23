import Canon.Bordism.HirzebruchDefect
import Canon.Lemmas.Bordism.P1.DefectIntegral
import Canon.Lemmas.Bordism.P1.DefectNatural
import Canon.Lemmas.Bordism.P1.DefectUnique
import Canon.Lemmas.Bordism.P1.ParallelFraming
import Canon.Lemmas.Bordism.P1.SphereTwist
import Canon.Lemmas.Manifold.Pontryagin.HalfSpaceConnection
import Canon.Lemmas.Manifold.SignatureFormula.SignatureTheorem
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Manifold.Integral.Sanity
import Canon.Manifold.Models.QuaternionFramingNumber

/-!
# Tests for the Hirzebruch defect

* On the half space the connection with curvature `(2 + i) K dx₀ dx₁ + (1 + i) K dx₂ dx₃` at the
  origin has there the form `1 / π²` times the volume form (`complexPontryaginForm_connection`).
* With imaginary part zero the form is the Pontryagin form of the real part
  (`complexPontryaginForm_zero`).
* The complexification of a framing is parallel near the boundary for `∇ + i B` exactly when the
  framing is so for `∇`, and `B` is zero there (`isParallelP1_framing_iff`, and on the three-sphere
  `exists_isParallelP1_quatFrame_iff`).
* The defect of a framing is its Pontryagin number, two for the quaternion framing of the
  three-sphere (`isHirzebruchDefect_framing`, `isHirzebruchDefect_quatFrame`).  Turned by the
  unit quaternions in `SU(2)` the latter becomes a p₁-structure of defect one
  (`exists_isHirzebruchDefect_one`).
* The defect is an integer (`isHirzebruchDefect_int`).
* Every p₁-structure on a manifold that bounds has a defect (`exists_isHirzebruchDefect`, and on the
  three-sphere `exists_isHirzebruchDefect_sphere`), and by Hirzebruch's formula `p₁ = 3 sign` for
  closed four-manifolds it has only one (`isHirzebruchDefect_unique`).
* Homotopic p₁-structures have the same defects (`isHirzebruchDefect_iff_of_homotopic`), and
  diffeomorphisms respect them (`isHirzebruchDefect_comap`).
* The opposite orientation changes the sign, and defects of disjoint unions add
  (`isHirzebruchDefect_opposite`, `isHirzebruchDefect_sum`).
-/

noncomputable section

namespace BordismB

open Set Manifold Module Manifold.HalfSpace
open scoped ContDiff

namespace HirzebruchDefectSanity

theorem complexOneForm_connection (x : Half) (z w : BoundingModel) :
    complexOneForm (connection realField) imaginaryField x z w = oneForm Complex.I z w := by
  ext i j
  show (boundingBasis.repr (christoffelOneForm (connection realField) x z w (boundingBasis j)) i :
    ℂ) + Complex.I * boundingBasis.repr (chartBilinear imaginaryField x z w (boundingBasis j)) i = _
  rw [oneForm_apply, christoffelOneForm_connection]
  have h (y : Half) (v b : BoundingModel) :
      tangentCoordChange boundingCorners y x y
        (imaginaryField y (tangentCoordChange boundingCorners x y y v)
          (tangentCoordChange boundingCorners x y y b)) = imaginaryField y v b := by
    rw [tangentCoordChange_half, tangentCoordChange_half, tangentCoordChange_half]
  exact congrArg (fun v => _ + Complex.I * (boundingBasis.repr v i : ℂ)) (h _ _ _)

/-- The value of the form on the coordinate vectors, for a connection of the half space with
curvature `(2 + i) K dx₀ dx₁ + (1 + i) K dx₂ dx₃`. -/
theorem complexPontryaginForm_connection {x : Half} (h₁ : x.2 0 = 0) (h₂ : x.2 1 = 0) :
    (show BoundingModel [⋀^Fin 4]→L[ℝ] ℝ from
      complexPontryaginForm (connection realField) imaginaryField x) ⇑boundingBasis =
      1 / Real.pi ^ 2 := by
  have hc (a b : BoundingModel) := curvature_oneForm Complex.I
    (z := extChartAt boundingCorners x x) (mem_range_self x) h₁ h₂ a b
  have hs := sum_trace (2 + Complex.I) (1 + Complex.I)
    (F := complexCurvature (connection realField) imaginaryField x) fun a b => by
      refine Eq.trans ?_ (hc a b)
      simp_rw [← complexOneForm_connection x]
      rfl
  show ((-(1 / (32 * Real.pi ^ 2)) * _) • boundingVolume) ⇑boundingBasis = _
  rw [ContinuousAlternatingMap.smul_apply, boundingVolume_apply, Basis.det_self]
  refine (congrArg (fun r => (-(1 / (32 * Real.pi ^ 2)) * r) • (1 : ℝ)) hs).trans ?_
  simp
  ring

/-- With imaginary part zero the form is the Pontryagin form of the real connection. -/
theorem complexPontryaginForm_zero {W : Type} [TopologicalSpace W] [ChartedSpace Half W]
    [IsManifold boundingCorners ∞ W] [T2Space W]
    {cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W => TangentSpace boundingCorners x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    complexPontryaginForm cov 0 = pontryaginForm cov :=
  funext fun _ => complexPontryaginForm_eq_of_eventually_eq_zero hcov
    (fun _ _ _ _ => Bundle.contMDiff_zeroSection ℝ _) (.of_forall fun _ => rfl)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}

/-- The complexification of a smooth framing is parallel near the boundary for `∇ + i B` exactly
when the framing is so for `∇`, and `B` is zero near the boundary. -/
theorem isParallelP1_framing_iff [CompactSpace M] {W : Bounding (𝓡 3) M o}
    {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x} (hF : IsFraming o τ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W.carrier => TangentSpace boundingCorners x))
    (B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
      TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x) :
    IsParallelP1 W (P1Lift.ofFraming hF) cov B ↔ IsParallelNearBoundary W τ cov ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < ε → B (W.collar p) = 0 :=
  isParallelP1_ofFraming_iff hF hτ

/-- Over some filling of the three-sphere some connection `∇` makes the quaternion framing parallel
near the boundary, and then `∇ + i B` does so exactly when `B` is zero near the boundary. -/
theorem exists_isParallelP1_quatFrame_iff :
    ∃ (W : Bounding (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (sphereOrientation 3))
      (cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.carrier => TangentSpace boundingCorners x)),
      ∀ B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
          TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x,
        IsParallelP1 W (P1Lift.ofFraming isFraming_quatFrame) cov B ↔
          ∃ ε : ℝ, 0 < ε ∧
            ∀ p : EuclideanHalfSpace 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
              p.1.1 0 < ε → B (W.collar p) = 0 := by
  obtain ⟨-, hτ, W, -, cov, -, -, hpar, -⟩ := isFramingNumber_quatFrame_two
  exact ⟨W, cov, fun B => (isParallelP1_ofFraming_iff isFraming_quatFrame hτ).trans
    (and_iff_right hpar)⟩

/-- The defect of the complexification of a framing is its Pontryagin number. -/
theorem isHirzebruchDefect_framing [T2Space M] [CompactSpace M]
    {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {p : ℝ}
    (hp : IsFramingNumber o τ p) : IsHirzebruchDefect (P1Lift.ofFraming hp.1) p :=
  isHirzebruchDefect_ofFraming hp

/-- The quaternion framing of the three-sphere has defect two. -/
theorem isHirzebruchDefect_quatFrame :
    IsHirzebruchDefect (P1Lift.ofFraming isFraming_quatFrame) 2 :=
  isHirzebruchDefect_ofFraming isFramingNumber_quatFrame_two

/-- The quaternion framing `p i, p j, p k` of the three-sphere, turned at the point `p` by the
matrix of `p` in `SU(2)`, is a p₁-structure of defect one. -/
theorem exists_isHirzebruchDefect_one : ∃ α : P1Lift (sphereOrientation 3) 0,
    (∀ p a, α.toFun p (0, quatFrame p a) = (!![1, 0, 0;
      0, p.1 0 + p.1 1 * Complex.I, p.1 2 + p.1 3 * Complex.I;
      0, -p.1 2 + p.1 3 * Complex.I, p.1 0 - p.1 1 * Complex.I] : Matrix _ _ ℂ).mulVec
        fun i => (a i : ℂ)) ∧ IsHirzebruchDefect α 1 := by
  obtain ⟨α, hα, h⟩ := exists_isHirzebruchDefect_twist_quatFrame isFramingNumber_quatFrame_two
  exact ⟨α, hα, by norm_num at h; exact h⟩

/-- The defect is an integer. -/
theorem isHirzebruchDefect_int [T2Space M] {α : P1Lift o 0} {s : ℝ}
    (h : IsHirzebruchDefect α s) : ∃ n : ℤ, s = n :=
  h.exists_int_eq

/-- Homotopic p₁-structures have the same defects. -/
theorem isHirzebruchDefect_iff_of_homotopic [T2Space M] {α β : P1Lift o 0}
    (h : α.Homotopic β) (s : ℝ) : IsHirzebruchDefect α s ↔ IsHirzebruchDefect β s := by
  have key {α β : P1Lift o 0} (h : α.Homotopic β) (hα : IsHirzebruchDefect α s) :
      IsHirzebruchDefect β s := by
    obtain ⟨γ, W, n, cov, B, hγ, h'⟩ := hα
    exact ⟨γ, W, n, cov, B, P1Lift.homotopic_equivalence.trans
      (P1Lift.homotopic_equivalence.symm h) hγ, h'⟩
  exact ⟨key h, key (P1Lift.homotopic_equivalence.symm h)⟩

/-- The p₁-structure `-α` for the opposite orientation. -/
def opposite (α : P1Lift o 0) : P1Lift (-o) 0 where
  toFun x := -α.toFun x
  continuous_toFun := α.continuous_toFun.neg
  add_finrank := α.add_finrank
  det_sign x b := by
    obtain ⟨r, hr, ho, hd⟩ := α.det_sign x b
    refine ⟨-r, neg_ne_zero.2 hr, ?_, ?_⟩
    · refine ⟨fun h => ?_, fun h => neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun h' => ?_) hr)⟩
      · have hb : o.toFun x ≠ b.orientation := fun e => (neg_pos.1 h).not_gt (ho.2 e.symm)
        show b.orientation = -o.toFun x
        rw [(b.orientation_ne_iff_eq_neg _).1 hb]
        exact (neg_neg b.orientation).symm
      · exact Ray.ne_neg_self _ ((ho.1 h').symm.trans h)
    · have hm : (Matrix.of fun i j => (-α.toFun x) (stabilizedFrame α.add_finrank b j) i) =
          -Matrix.of fun i j => α.toFun x (stabilizedFrame α.add_finrank b j) i := rfl
      rw [hm, Matrix.det_neg, hd]
      norm_num

theorem mfderiv_equiv_comp {X : Type} [TopologicalSpace X] [ChartedSpace Half X]
    (R : (Fin 4 → ℂ) ≃L[ℝ] (Fin 4 → ℂ)) (f : X → Fin 4 → ℂ) (p : X)
    (u : TangentSpace boundingCorners p) :
    mfderiv boundingCorners 𝓘(ℝ, Fin 4 → ℂ) (fun q => R (f q)) p u =
      R (mfderiv boundingCorners 𝓘(ℝ, Fin 4 → ℂ) f p u) := by
  by_cases h : MDifferentiableAt boundingCorners 𝓘(ℝ, Fin 4 → ℂ) f p
  · have h' := mfderiv_comp p (R.toContinuousLinearMap.mdifferentiableAt (x := f p)) h
    rw [ContinuousLinearMap.mfderiv_eq] at h'
    exact DFunLike.congr_fun h' u
  · have h' : ¬ MDifferentiableAt boundingCorners 𝓘(ℝ, Fin 4 → ℂ) (fun q => R (f q)) p :=
        fun h' => h <| by
      refine ((R.symm.toContinuousLinearMap.mdifferentiableAt (x := R (f p))).comp p
        h').congr_of_eventuallyEq (.of_forall fun q => ?_)
      exact (R.symm_apply_apply (f q)).symm
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    exact (map_zero R).symm

/-- Reversing the orientation changes the sign of the defect. -/
theorem isHirzebruchDefect_opposite [T2Space M] {α : P1Lift o 0} {s : ℝ}
    (h : IsHirzebruchDefect α s) : IsHirzebruchDefect (opposite α) (-s) := by
  obtain ⟨β, W, n, cov, B, ⟨F, h₀, h₁, hF, hb⟩, hβ, hn, hcov, hB, hp, rfl⟩ := h
  let V : Bounding (𝓡 3) M (-o) :=
    { carrier := W.carrier
      orientation := -W.orientation
      collar := W.collar
      isLocalDiffeomorph_collar := W.isLocalDiffeomorph_collar
      injective_collar := W.injective_collar
      reverses_collar := by
        rw [Orientation.prod_neg, Orientation.neg_reverses_iff]
        exact W.reverses_collar
      boundary_eq := W.boundary_eq }
  refine ⟨opposite β, V, -n, cov, B, ⟨fun t => opposite (F t), congrArg opposite h₀,
    congrArg opposite h₁, hF.neg,
    fun t x hx => congrArg (- ·) (hb t x hx)⟩, hβ.neg, hn.neg_orientation, hcov, hB, ?_, ?_⟩
  · let R : (Fin 4 → ℂ) ≃L[ℝ] (Fin 4 → ℂ) := ContinuousLinearEquiv.piCongrRight
      (Fin.cons (ContinuousLinearEquiv.refl ℝ ℂ) fun _ => ContinuousLinearEquiv.neg ℝ)
    have hR (p : EuclideanHalfSpace 1 × M) (w : TangentSpace boundingCorners (W.collar p)) :
        collarValue V (opposite β) p w = R (collarValue W β p w) := by
      funext i
      induction i using Fin.cases <;> rfl
    obtain ⟨ε, hε, hp⟩ := hp
    refine ⟨ε, hε, fun s hs p u hpu => ?_⟩
    have hI (c : Fin 4 → ℂ) : R (Complex.I • c) = Complex.I • R c := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact (mul_neg _ _).symm
    have h := congrArg R (hp s hs p u hpu)
    rw [map_add, ← mfderiv_equiv_comp, hI] at h
    exact (congrArg (fun f => mfderiv boundingCorners 𝓘(ℝ, Fin 4 → ℂ) f p u)
      (funext fun q => hR q (s (W.collar q)))).trans (h.trans (congrArg₂ (· + ·) (hR _ _).symm
        (congrArg (Complex.I • ·) (hR _ _).symm)))
  · let _ : MeasurableSpace BoundingModel := borel BoundingModel
    have : BorelSpace BoundingModel := ⟨rfl⟩
    rw [show V.orientation = -W.orientation from rfl, integral_neg_orientation]
    push_cast
    ring

/-- Every p₁-structure on a manifold that bounds has a defect. -/
theorem exists_isHirzebruchDefect [T2Space M] (W : Bounding (𝓡 3) M o) (α : P1Lift o 0) :
    ∃ s, IsHirzebruchDefect α s := by
  borelize BoundingModel
  have := W.compactSpace_boundary
  obtain ⟨n, hn⟩ : ∃ n, IsSignature 1 W.orientation n := by
    obtain ⟨w, hw⟩ := W.exists_isFundamentalCycle
    have h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = 2 * 1 + 2 * 1 := by simp
    revert w
    rw [h]
    intro w hw
    exact exists_isSignature_of_isFundamentalCycle hw
  have hb : (𝓡 3).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨β, hαβ, hβ, -⟩ := P1Lift.Smoothing.exists_homotopic_smooth α (S := ∅) (U := ∅)
    isClosed_empty isOpen_empty Subset.rfl hb.subset fun q hq => hq.elim
  obtain ⟨m, D, hD⟩ := Manifold.exists_isAdapted W (isSmoothFamily_const hβ) 1
  exact ⟨_, (isHirzebruchDefect_of_isAdapted hβ one_pos hD hn).of_homotopic hαβ⟩

/-- Every p₁-structure on the three-sphere has a defect. -/
theorem exists_isHirzebruchDefect_sphere (α : P1Lift (sphereOrientation 3) 0) :
    ∃ s, IsHirzebruchDefect α s :=
  have ⟨_, _, W, _⟩ := isFramingNumber_quatFrame_two
  exists_isHirzebruchDefect W α

/-- **A p₁-structure has one defect**: two fillings glue to a closed four-manifold, for which
Hirzebruch's formula `p₁ = 3 sign` says that they give the same number. -/
theorem isHirzebruchDefect_unique [T2Space M] {α : P1Lift o 0} {s t : ℝ}
    (hs : IsHirzebruchDefect α s) (ht : IsHirzebruchDefect α t) : s = t :=
  hs.eq_of_signatureFormula
    (fun _ V D => Supplements.integral_form_eq_three_mul_signature V.orientation D) ht

/-- The defect of a disjoint union is the sum of the defects. -/
theorem isHirzebruchDefect_sum [T2Space M] {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    {o' : Orientation (𝓡 3) M'} {α : P1Lift o 0} {β : P1Lift o' 0} {s t : ℝ}
    (hα : IsHirzebruchDefect α s) (hβ : IsHirzebruchDefect β t) :
    IsHirzebruchDefect (α.sum β) (s + t) :=
  hα.sum hβ

/-- Diffeomorphisms which preserve the orientation respect the defect. -/
theorem isHirzebruchDefect_comap [T2Space M] {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    {o' : Orientation (𝓡 3) M'} {α : P1Lift o' 0} {s : ℝ} (hα : IsHirzebruchDefect α s)
    (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (hφ : o.Preserves o' φ) :
    IsHirzebruchDefect (α.comap hφ (φ.contMDiff.of_le (by simp)) α.add_finrank) s :=
  hα.comap φ hφ _

end HirzebruchDefectSanity

end BordismB

end
