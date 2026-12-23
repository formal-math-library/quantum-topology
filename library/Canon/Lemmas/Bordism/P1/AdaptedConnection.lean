/-
The complex connection of tangent data adapted to a p₁-structure.
-/
import Canon.Lemmas.Bordism.P1.ParallelForm

/-!
# The complex connection of adapted data

Tangent data adapted to a p₁-structure have a connection `∇ = L d J`.  With the left inverse
`L - L j (1 - J L)`, where `j` is the multiplication by `i`, they give a second connection, and the
difference `B` of the two is the imaginary part of a connection `∇ + i B` for which the
trivialisation by the outward normal and the p₁-structure is parallel near the boundary.

## Main definitions

* `Manifold.TangentData.turn`: the data with the second left inverse.
* `BordismB.differenceField`: the difference of two connections.

## Main results

* `BordismB.isParallelUpTo_connection`: the trivialisation is parallel.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module Manifold

noncomputable section

namespace Manifold.TangentData

section Turned

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The data with the left inverse `L - L j (1 - J L)` for a linear map `j` of the fibre. -/
def turn (D : TangentData I M F) (j : F →L[ℝ] F) : TangentData I M F where
  incl := D.incl
  proj x := D.proj x - (D.proj x).comp (j.comp (1 - D.projector x))
  proj_incl x v := by
    have h : D.projector x (D.incl x v) = D.incl x v := congrArg (D.incl x) (D.proj_incl x v)
    show D.proj x (D.incl x v) - D.proj x (j (D.incl x v - D.projector x (D.incl x v))) = v
    rw [h, sub_self, map_zero, map_zero, sub_zero, D.proj_incl]
  smooth_incl := D.smooth_incl
  smooth_proj x := by
    have h1 : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F) ∞ (fun y => 1 - j.comp (1 - D.projector y)) x :=
      contMDiffAt_const.sub (contMDiffAt_const.clm_comp
        (contMDiffAt_const.sub (D.contMDiff_projector x)))
    refine ((D.smooth_proj x).clm_comp h1).congr_of_eventuallyEq (.of_forall fun y => ?_)
    refine ContinuousLinearMap.ext fun w => ?_
    exact congrArg (tangentCoordChange I y x y) (map_sub (D.proj y) _ _).symm

end Turned

end Manifold.TangentData

namespace BordismB

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]

/-- The difference of two connections as a field of bilinear maps. -/
def differenceField (cov cov' : CovariantDerivative boundingCorners BoundingModel
      (fun x : W => TangentSpace boundingCorners x)) (x : W) :
    TangentSpace boundingCorners x →ₗ[ℝ]
      TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x :=
  ((ContinuousLinearMap.coeLM ℝ).comp
    (CovariantDerivative.difference cov cov' x).toLinearMap).flip

variable {cov cov' : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x)}

/-- The value of the difference on a vector field. -/
theorem differenceField_apply {s : (x : W) → TangentSpace boundingCorners x} {x : W}
    (hs : ContMDiff boundingCorners boundingCorners.tangent ∞
      (fun x => (⟨x, s x⟩ : TangentBundle boundingCorners W)))
    (v : TangentSpace boundingCorners x) :
    differenceField cov cov' x v (s x) = cov s x v - cov' s x v :=
  DFunLike.congr_fun (IsCovariantDerivativeOn.difference_apply
    cov.isCovariantDerivativeOnUniv cov'.isCovariantDerivativeOnUniv (mem_univ x)
    ((hs x).mdifferentiableAt (by simp))) v

/-- The difference of two smooth connections is smooth. -/
theorem isSmoothBilinear_differenceField
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞) :
    IsSmoothBilinear (differenceField cov cov') := fun v s hv hs => by
  have h : ∀ {c : CovariantDerivative boundingCorners BoundingModel
      (fun x : W => TangentSpace boundingCorners x)},
      CovariantDerivative.ContMDiffCovariantDerivative c ∞ →
      ContMDiff boundingCorners boundingCorners.tangent ∞
        (fun x => (⟨x, c s x (v x)⟩ : TangentBundle boundingCorners W)) := fun hc =>
    (contMDiffOn_univ.1 (hc.contMDiff.contMDiff (hs.contMDiffOn.of_le (by simp)))).clm_bundle_apply
      hv
  refine ((h hcov).sub_section (h hcov')).congr fun x => ?_
  rw [differenceField_apply hs]
  rfl

section Adapted

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {W : Bounding (𝓡 3) M o}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {D : TangentData boundingCorners W.carrier ((Fin 4 → ℂ) × G)} {α : P1Lift o 0}
  {hα : P1Lift.IsSmoothFamily fun _ : ℝ => α} {R : ℝ}

variable (G) in
/-- Multiplication by `i` on the first summand. -/
def mulIFst : (Fin 4 → ℂ) × G →L[ℝ] (Fin 4 → ℂ) × G :=
  (ContinuousLinearMap.inl ℝ _ G).comp (mulI.comp (ContinuousLinearMap.fst ℝ _ G))

/-- Every vector of `ℂ⁴` has coordinates in the trivialisation. -/
theorem exists_collarValue_add (W : Bounding (𝓡 3) M o) (α : P1Lift o 0)
    (p : EuclideanHalfSpace 1 × M) (c : Fin 4 → ℂ) :
    ∃ a b : TangentSpace boundingCorners (W.collar p),
      collarValue W α p a + Complex.I • collarValue W α p b = c := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (isInvertible_complexExtension_collarP1 (fun _ => α) p).bijective.2 c
  exact ⟨mfderiv boundingCorners boundingCorners W.collar p u,
    mfderiv boundingCorners boundingCorners W.collar p v,
    congrArg₂ (fun c d : Fin 4 → ℂ => c + Complex.I • d)
      (TangentData.IsAdapted.collarValue_mfderiv p u)
      (TangentData.IsAdapted.collarValue_mfderiv p v)⟩

/-- **The connection of adapted data makes the trivialisation parallel**, with an imaginary part
which the data give as well. -/
theorem isParallelUpTo_connection (hD : D.IsAdapted hα R) : IsParallelUpTo W α D.connection
    (differenceField (D.turn (mulIFst G)).connection D.connection) R := by
  intro s hs p u hp
  set v := mfderiv boundingCorners boundingCorners W.collar p u
  set y := mvfderiv boundingCorners (D.image s) (W.collar p) v
  have hf : MDifferentiableAt boundingCorners 𝓘(ℝ, (Fin 4 → ℂ) × G) (D.image s) (W.collar p) :=
    D.mdifferentiableAt_image ((hs _).mdifferentiableAt (by simp))
  have hnear : ∀ᶠ q : EuclideanHalfSpace 1 × M in 𝓝 p, q.1.1 0 < R :=
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds hp
  refine (mfderiv_eq_clm_mvfderiv (ContinuousLinearMap.fst ℝ (Fin 4 → ℂ) G) hf
      (hnear.mono fun q hq => (congrArg Prod.fst (hD.incl_collar hq _)).symm) u).trans ?_
  obtain ⟨a, b, hab⟩ := exists_collarValue_add W α p y.1
  have ha : D.proj (W.collar p) y = a := by
    have h := hD.proj_collar hp a b y.2
    rwa [hab] at h
  have hb : differenceField (D.turn (mulIFst G)).connection D.connection (W.collar p) v
      (s (W.collar p)) = b := by
    rw [differenceField_apply hs]
    have h0 : collarValue W α p (0 : BoundingModel) = 0 :=
      (congrArg Prod.fst (hD.incl_collar hp _)).symm.trans
        (congrArg Prod.fst (map_zero (D.incl (W.collar p))))
    have h1 : D.proj (W.collar p) (collarValue W α p b, 0) = b := by
      have h := hD.proj_collar hp b (0 : BoundingModel) 0
      rwa [h0, smul_zero, add_zero] at h
    have h2 : mulIFst G (y - D.projector (W.collar p) y) = -(collarValue W α p b, 0) := by
      have h3 : D.projector (W.collar p) y = (collarValue W α p a, 0) :=
        (congrArg (D.incl (W.collar p)) ha).trans (hD.incl_collar hp a)
      rw [h3]
      refine Prod.ext ?_ neg_zero.symm
      show mulI (y.1 - collarValue W α p a) = -collarValue W α p b
      rw [← hab, add_sub_cancel_left]
      exact DFunLike.congr_fun mulI_mul_mulI _
    have h4 : (D.turn (mulIFst G)).connection s (W.collar p) v =
        D.proj (W.collar p) y -
          D.proj (W.collar p) (mulIFst G (y - D.projector (W.collar p) y)) := rfl
    have h5 : D.connection s (W.collar p) v = D.proj (W.collar p) y := rfl
    rw [h4, h5, h2, map_neg, h1]
    exact (sub_right_comm _ _ _).trans ((congrArg (· - -b) (sub_self _)).trans
      ((zero_sub _).trans (neg_neg b)))
  show y.1 = _
  rw [hb, D.connection_apply, ← hab]
  exact congrArg (fun c => collarValue W α p c + _) ha.symm

end Adapted

end BordismB

end
