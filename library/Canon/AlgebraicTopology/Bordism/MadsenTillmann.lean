import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

universe u

open Set Manifold unitInterval CategoryTheory Topology
open scoped ContDiff

noncomputable section

namespace Operad

abbrev EAlgebra (p : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) : Type _ :=
  Algebra (littleCubes p) X x₀

end Operad

namespace Manifold

/-- A scanning function on the cube `[0, 1]^p`: smooth functions `ε^(1), …, ε^(p) ≥ 0` on `ℝ^p` that
are zero outside the cube, and so vanish to all orders on its boundary. Their values at a point are
the sides of a window there, through which a submanifold of `ℝ^p × ℝ^m` is seen. -/
structure ScanningFunction (p : ℕ) where
  toFun : Fin p → (Fin p → ℝ) → ℝ
  contDiff : ∀ i, ContDiff ℝ ∞ (toFun i)
  nonneg : ∀ i x, 0 ≤ toFun i x
  eq_zero_of_notMem : ∀ i x, x ∉ Icc (0 : Fin p → ℝ) 1 → toFun i x = 0

structure ScanningFunction.Plot (p : ℕ) where
  dim : ℕ
  toFun : (Fin dim → ℝ) → ScanningFunction p
  smooth : ∀ i, ContDiff ℝ ∞ fun q : (Fin dim → ℝ) × (Fin p → ℝ) => (toFun q.1).toFun i q.2

instance (p : ℕ) : TopologicalSpace (ScanningFunction p) :=
  TopologicalSpace.plotTopology fun P : ScanningFunction.Plot p => P.toFun

/-- The projection of `ℝ^p × ℝ^m` to `ℝ^p`. -/
def cubeProj (p m : ℕ) (x : EuclideanSpace ℝ (Fin (p + m))) : Fin p → ℝ :=
  fun i => x (Fin.castAdd m i)

/-- The map `(x_i, y_j) ↦ (z_i + ε_i arctan x_i, y_j)` of `ℝ^p × ℝ^m`, by which one looks from the
point `z` of `ℝ^p` through a window. When all `ε_i` are positive it is an open embedding, and its
image is the product with `ℝ^m` of the open box that is centred at `z` and has the sides `π ε_i`. -/
def scanChart {p m : ℕ} (z ε : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin (p + m))) :
    EuclideanSpace ℝ (Fin (p + m)) :=
  WithLp.toLp 2 (Fin.append (fun i => z i + ε i * Real.arctan (x (Fin.castAdd m i)))
    fun j => x (Fin.natAdd p j))

/-- A scanning function `ε` on the cube `[0, 1]^p` is **compatible** with a subset `W` of
`[0, 1]^p × ℝ^m` when `W` can be scanned with the windows that `ε` gives: the window at a point of
the cube lies in the cube, and wherever something of `W` is seen, all sides of the window are
positive. A window of which some sides are zero and others are not is thus allowed only where `W`
does not meet it.

The source asks only that all `ε^(i)` be positive at the points of `W`, which follows. For `p ≥ 2`
this is too little for its Lemma 4.7: when one side of the window shrinks to zero and another stays
long, a part of `W` may be seen until it suddenly disappears. And if a window reaches out of the
cube, a manifold that has been moved into a little cube is seen together with its neighbours, so
that scanning does not commute with the little cubes as in Theorem 4.9.

See more: schommer-pries-invertible-tft p.28
Convention: stronger than the source's condition, with which its scanning map is not continuous: the windows lie in the cube, and the sides are positive at all points from which W is seen, not only at those of W. -/
def ScanningFunction.IsCompatible {p m : ℕ} (ε : ScanningFunction p)
    (W : Set (EuclideanSpace ℝ (Fin (p + m)))) : Prop :=
  (∀ z ∈ Icc (0 : Fin p → ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin (p + m)),
    cubeProj p m (scanChart z (fun i => ε.toFun i z) x) ∈ Icc (0 : Fin p → ℝ) 1) ∧
  ∀ z x, scanChart z (fun i => ε.toFun i z) x ∈ W → ∀ i, 0 < ε.toFun i z

variable {d p m : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (GL (Fin (p + m)) ℝ) X]
  [ContinuousSMul (GL (Fin (p + m)) ℝ) X]

variable (p m) in
/-- The structured submanifolds of `ℝ^p × ℝ^m` that lie over the open cube `(0, 1)^p`. -/
def CubeSubmanifolds (ξ : EquivariantGrassmannMap d (p + m) X) : Type _ :=
  {W : EquivariantStructuredSubmanifolds (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m))) ξ
      finrank_euclideanSpace_fin //
    ∀ w ∈ (W.1 : Set (EuclideanSpace ℝ (Fin (p + m)))), cubeProj p m w ∈ univ.pi fun _ => Ioo 0 1}

variable (p m) in
structure CubeSubmanifoldPlot (ξ : EquivariantGrassmannMap d (p + m) X) where
  toStructuredPlot :
    StructuredPlot (𝓡 (p + m))
      (ξ.induced (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m))) finrank_euclideanSpace_fin)
  mem_box : ∀ u, ∀ w ∈ (toStructuredPlot.toEmbeddedPlot.toFun u :
    Set (EuclideanSpace ℝ (Fin (p + m)))), cubeProj p m w ∈ univ.pi fun _ => Ioo 0 1

instance (ξ : EquivariantGrassmannMap d (p + m) X) : TopologicalSpace (CubeSubmanifolds p m ξ) :=
  TopologicalSpace.plotTopology fun P : CubeSubmanifoldPlot p m ξ => fun u =>
    (⟨⟨P.toStructuredPlot.toEmbeddedPlot.toFun u, P.toStructuredPlot.toFun u⟩, P.mem_box u⟩ :
      CubeSubmanifolds p m ξ)

variable (p m) in
/-- The structured submanifolds over the open cube together with a compatible scanning function. -/
def AugmentedSubmanifolds (ξ : EquivariantGrassmannMap d (p + m) X) : Type _ :=
  {q : CubeSubmanifolds p m ξ × ScanningFunction p // q.2.IsCompatible (m := m) q.1.1.1.1}

structure AugmentedSubmanifolds.Plot (ξ : EquivariantGrassmannMap d (p + m) X) where
  toCubePlot : CubeSubmanifoldPlot p m ξ
  scan : toCubePlot.toStructuredPlot.toEmbeddedPlot.Dom → ScanningFunction p
  smooth : ∀ i, ContMDiff ((𝓡 toCubePlot.toStructuredPlot.toEmbeddedPlot.dim).prod
    𝓘(ℝ, Fin p → ℝ)) 𝓘(ℝ) ∞ fun q : toCubePlot.toStructuredPlot.toEmbeddedPlot.Dom ×
      (Fin p → ℝ) => (scan q.1).toFun i q.2
  compatible : ∀ u, (scan u).IsCompatible (m := m)
    (toCubePlot.toStructuredPlot.toEmbeddedPlot.toFun u : Set (EuclideanSpace ℝ (Fin (p + m))))

instance (ξ : EquivariantGrassmannMap d (p + m) X) :
    TopologicalSpace (AugmentedSubmanifolds p m ξ) :=
  TopologicalSpace.plotTopology fun P : AugmentedSubmanifolds.Plot ξ => fun u =>
    (⟨(⟨⟨P.toCubePlot.toStructuredPlot.toEmbeddedPlot.toFun u,
      P.toCubePlot.toStructuredPlot.toFun u⟩, P.toCubePlot.mem_box u⟩, P.scan u),
      P.compatible u⟩ : AugmentedSubmanifolds p m ξ)

/-- The action of the little cubes on scanning functions. When a manifold is moved into the `j`-th
little cube, its windows are moved there and shrunk by the same factors: inside that cube
`ε^(i)` is `ε_j^(i)`, composed with the inverse of the rectilinear embedding and multiplied by the
`i`-th side length of the cube. Outside the little cubes it is zero. The scanning map then takes
this action to the action on the `p`-fold loop space.

See more: schommer-pries-invertible-tft p.28
Convention: multiplied by the side lengths of the little cubes, which the source leaves out where it defines the action and calls for where it shows that the scanning map respects it (p.31). -/
def ScanningFunction.operadComp {k : ℕ} (c : (Operad.littleCubes p).ops k)
    (ε : Fin k → ScanningFunction p) : ScanningFunction p where
  toFun i x := ∑ j, ((c.1 j).hi i - (c.1 j).lo i) *
    (ε j).toFun i fun l => (x l - (c.1 j).lo l) / ((c.1 j).hi l - (c.1 j).lo l)
  contDiff i := ContDiff.sum fun j _ => contDiff_const.mul <| ((ε j).contDiff i).comp <|
    contDiff_pi.2 fun l => ((contDiff_apply ℝ ℝ l).sub contDiff_const).div_const _
  nonneg i x := Finset.sum_nonneg fun j _ =>
    mul_nonneg (sub_nonneg.2 ((c.1 j).lo_lt_hi i).le) ((ε j).nonneg i _)
  eq_zero_of_notMem i x hx := Finset.sum_eq_zero fun j _ => by
    rw [(ε j).eq_zero_of_notMem i _ fun h => ?_, mul_zero]
    have hw : ∀ l, 0 < (c.1 j).hi l - (c.1 j).lo l := fun l => sub_pos.2 ((c.1 j).lo_lt_hi l)
    refine hx ⟨fun l => ?_, fun l => ?_⟩
    · have h1 : (0 : ℝ) ≤ (x l - (c.1 j).lo l) / ((c.1 j).hi l - (c.1 j).lo l) := h.1 l
      rw [le_div_iff₀ (hw l), zero_mul] at h1
      exact show (0 : ℝ) ≤ x l by linarith [(c.1 j).zero_le_lo l]
    · have h1 : (x l - (c.1 j).lo l) / ((c.1 j).hi l - (c.1 j).lo l) ≤ 1 := h.2 l
      rw [div_le_iff₀ (hw l), one_mul] at h1
      exact show x l ≤ 1 by linarith [(c.1 j).hi_le_one l]

def AugmentedSubmanifolds.forget (ξ : EquivariantGrassmannMap d (p + m) X) :
    C(AugmentedSubmanifolds p m ξ, CubeSubmanifolds p m ξ) :=
  ⟨fun q => q.1.1, continuous_iff_coinduced_le.2 <| by
    refine coinduced_iSup.trans_le (iSup_le fun P => ?_)
    exact coinduced_compose.trans_le (le_iSup_of_le P.toCubePlot le_rfl)⟩

open scoped Classical in
/-- The part of the set `W` in the window at the point `x`, stretched over `ℝ^p × ℝ^m`; nothing, if
some side of the window is zero. -/
def scanningSet (W : Set (EuclideanSpace ℝ (Fin (p + m)))) (ε : ScanningFunction p)
    (x : Fin p → ℝ) : Set (EuclideanSpace ℝ (Fin (p + m))) :=
  if ∀ i, 0 < ε.toFun i x then scanChart x (fun i => ε.toFun i x) ⁻¹' W else ∅

section AffinePlane

variable {n : ℕ}

def affinePlaneHomeomorph (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (AffineSubspace.mk' c V : Set (EuclideanSpace ℝ (Fin n))) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  { toFun := fun w => e ⟨w.1 - c, w.2⟩
    invFun := fun u => ⟨(e.symm u : EuclideanSpace ℝ (Fin n)) + c, show _ - _ ∈ V by
      rw [add_sub_cancel_right]; exact (e.symm u).2⟩
    left_inv := fun w => Subtype.ext (by
      simp only [ContinuousLinearEquiv.symm_apply_apply, sub_add_cancel])
    right_inv := fun u => by
      simp only [add_sub_cancel_right, Subtype.coe_eta, ContinuousLinearEquiv.apply_symm_apply]
    continuous_toFun :=
      e.continuous.comp ((continuous_subtype_val.sub continuous_const).subtype_mk _)
    continuous_invFun :=
      ((continuous_subtype_val.comp e.symm.continuous).add continuous_const).subtype_mk _ }

def affinePlaneComplementEquiv (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × Vᗮ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (e.symm.prodCongr (ContinuousLinearEquiv.refl ℝ Vᗮ)).trans
    (Submodule.prodEquivOfIsCompl V Vᗮ (Submodule.isCompl_orthogonal V)).toContinuousLinearEquiv

def affinePlaneTangentMap (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (c w : EuclideanSpace ℝ (Fin n)) :
    tangentPlane (𝓡 n) (AffineSubspace.mk' c V : Set (EuclideanSpace ℝ (Fin n))) w →ₗ[ℝ] V :=
  (show TangentSpace (𝓡 n) w →ₗ[ℝ] EuclideanSpace ℝ (Fin n) from LinearMap.id).restrict
      fun v hv => by
    refine (Submodule.span_le (p := V.comap
      (show TangentSpace (𝓡 n) w →ₗ[ℝ] EuclideanSpace ℝ (Fin n) from LinearMap.id))).2 ?_ hv
    rintro _ ⟨γ, hγ, -, hγW, rfl⟩
    have hγd : Differentiable ℝ γ := (contMDiff_iff_contDiff.1 hγ).differentiable
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
    have hd : HasDerivAt γ (deriv γ 0) 0 := (hγd 0).hasDerivAt
    have hmem : ∀ t, slope γ 0 t ∈ V := fun t => by
      rw [slope_def_module]
      refine V.smul_mem _ ?_
      have := V.sub_mem (hγW t) (hγW 0)
      rwa [vsub_eq_sub, vsub_eq_sub, sub_sub_sub_cancel_right] at this
    have key : deriv γ 0 ∈ V := (Submodule.closed_of_finiteDimensional V).mem_of_tendsto
      (hasDerivAt_iff_tendsto_slope.1 hd) (Filter.Eventually.of_forall hmem)
    refine Submodule.mem_comap.2 ?_
    rw [mfderiv_eq_fderiv]
    exact key

def affinePlaneTangentMapInv (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (c w : EuclideanSpace ℝ (Fin n))
    (hw : w ∈ AffineSubspace.mk' c V) :
    V →ₗ[ℝ] tangentPlane (𝓡 n) (AffineSubspace.mk' c V : Set (EuclideanSpace ℝ (Fin n))) w :=
  (show EuclideanSpace ℝ (Fin n) →ₗ[ℝ] TangentSpace (𝓡 n) w from LinearMap.id).restrict
      fun v hv => by
    let v' : EuclideanSpace ℝ (Fin n) := v
    refine Submodule.mem_comap.2 (Submodule.subset_span ?_)
    refine ⟨fun t : ℝ => w + t • v', ?_, by simp only [zero_smul, add_zero], fun t => ?_, ?_⟩
    · exact contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const))
    · show w + t • v' - c ∈ V
      rw [add_sub_right_comm]
      exact V.add_mem hw (V.smul_mem t hv)
    · have hd : HasDerivAt (fun t : ℝ => w + t • v') ((1 : ℝ) • v') 0 :=
        ((hasDerivAt_id' (0 : ℝ)).smul_const v').const_add w
      rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
      change (1 : ℝ) • (1 : ℝ) • v' = v'
      rw [one_smul, one_smul]

end AffinePlane

section FrameNotation

open Bundle

abbrev euclideanModelEquiv (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
  FrameBundle.modelEquiv (EuclideanSpace ℝ (Fin n)) finrank_euclideanSpace_fin

abbrev euclideanFrameBundle (n : ℕ) : PrincipalBundle (GL (Fin n) ℝ) (EuclideanSpace ℝ (Fin n)) :=
  frameBundle (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : EuclideanSpace ℝ (Fin n) → Type _) finrank_euclideanSpace_fin

def euclideanFrameChart (n : ℕ) :
    (euclideanFrameBundle n).E ≃ₜ EuclideanSpace ℝ (Fin n) × GL (Fin n) ℝ :=
  let σm := euclideanModelEquiv n
  let E := (TangentSpace (𝓡 n) : EuclideanSpace ℝ (Fin n) → Type _)
  let := Bundle.FrameBundle.fibreTopology σm E
  let := Bundle.FrameBundle.totalSpaceTopology σm E
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) E 0
  let T := Bundle.FrameBundle.triv σm E e
  have hb : ∀ x, x ∈ e.baseSet := fun x => by
    simp only [e, TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
      OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source, mem_univ]
  have hT : ∀ q : (euclideanFrameBundle n).E,
      T q = (q.proj, Bundle.FrameBundle.toGL n (q.2.trans σm)) := fun q => by
    refine (Bundle.FrameBundle.pretriv_apply σm E e (hb q.proj) q.2).trans
      (congrArg (Prod.mk _) ?_)
    rw [Bundle.FrameBundle.chart]
    congr 1
    refine LinearEquiv.ext fun v => ?_
    change σm ((e ⟨q.proj, q.2 v⟩).2) = σm (q.2 v)
    have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] _ => L (q.2 v))
      (TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) 0 q.proj)
    change e.linearMapAt ℝ q.proj (q.2 v) = q.2 v at h
    rw [Bundle.Trivialization.linearMapAt_apply, if_pos (hb q.proj)] at h
    rw [h]
  have : ∀ x, Nonempty (Bundle.FrameBundle.Frame n E x) := fun _ => ⟨σm.symm⟩
  { toFun := fun q => (q.proj, Bundle.FrameBundle.toGL n (q.2.trans σm))
    invFun := T.toOpenPartialHomeomorph.symm
    left_inv := fun q => (congrArg _ (hT q).symm).trans (T.left_inv (T.mem_source.2 (hb q.proj)))
    right_inv := fun y => (hT _).symm.trans (T.apply_symm_apply (T.mem_target.2 (hb y.1)))
    continuous_toFun := continuousOn_univ.1 ((T.continuousOn.mono fun q _ =>
      T.mem_source.2 (hb q.proj)).congr fun q _ => (hT q).symm)
    continuous_invFun := continuousOn_univ.1 (T.toOpenPartialHomeomorph.continuousOn_symm.mono
      fun y _ => T.mem_target.2 (hb y.1)) }

end FrameNotation

namespace EquivariantGrassmannMap

variable {n : ℕ} {Y : Type u} [TopologicalSpace Y] [MulAction (GL (Fin n) ℝ) Y]
  [ContinuousSMul (GL (Fin n) ℝ) Y] (ξ : EquivariantGrassmannMap d n Y)

def normalDisc : Set (Y × (Fin n → ℝ)) :=
  {q | (∀ w ∈ (ξ.toFun q.1).1, dotProduct w q.2 = 0) ∧ ‖q.2‖ ≤ 1}

def ThomSpace : Type u :=
  Quot fun a b : ξ.normalDisc ⊕ Unit => ∃ q : ξ.normalDisc, a = .inl q ∧ b = .inr () ∧ ‖q.1.2‖ = 1

instance : TopologicalSpace ξ.ThomSpace := instTopologicalSpaceQuot

def thomPoint : PointedTopCat.{u} := PointedTopCat.of ξ.ThomSpace (Quot.mk _ (.inr ()))

def plane (χ : Y) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (ξ.toFun χ).1.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

def emptyStructured :
    EquivariantStructuredSubmanifolds (𝓡 n) (M := EuclideanSpace ℝ (Fin n)) ξ
      finrank_euclideanSpace_fin :=
  ⟨⟨∅, by
      have : IsEmpty (∅ : Set (EuclideanSpace ℝ (Fin n))) := ⟨fun x => notMem_empty _ x.2⟩
      let cs := ChartedSpace.empty (EuclideanSpace ℝ (Fin d)) (∅ : Set (EuclideanSpace ℝ (Fin n)))
      exact ⟨isClosed_empty, empty_disjoint _, cs, IsManifold.empty _,
        ⟨EuclideanSpace ℝ (Fin n), inferInstance, inferInstance, fun x => isEmptyElim x⟩,
        IsEmbedding.subtypeVal⟩⟩, ⟨⟨fun w => isEmptyElim w,
    ⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty⟩⟩,
    fun w => isEmptyElim w⟩⟩

def affinePlaneSubmanifold (χ : Y) (c : EuclideanSpace ℝ (Fin n)) :
    embeddedSubmanifolds (𝓡 n) (EuclideanSpace ℝ (Fin n)) d :=
  ⟨AffineSubspace.mk' c (ξ.plane χ), by
    have hV : Module.finrank ℝ (ξ.plane χ) = d :=
      (LinearEquiv.finrank_map_eq _ _).trans (ξ.toFun χ).2
    generalize ξ.plane χ = V at hV ⊢
    let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (LinearEquiv.ofFinrankEq _ _ (by
        simp only [hV, finrank_euclideanSpace, Fintype.card_fin])).toContinuousLinearEquiv
    let h := affinePlaneHomeomorph V c e
    have hs : h.toOpenPartialHomeomorph.source = univ := rfl
    let cs : ChartedSpace (EuclideanSpace ℝ (Fin d))
        (AffineSubspace.mk' c V : Set (EuclideanSpace ℝ (Fin n))) :=
      h.toOpenPartialHomeomorph.singletonChartedSpace hs
    have : HasGroupoid (AffineSubspace.mk' c V : Set (EuclideanSpace ℝ (Fin n)))
        (contDiffGroupoid ∞ (𝓡 d)) :=
      h.toOpenPartialHomeomorph.singleton_hasGroupoid hs _
    have hm : IsManifold (𝓡 d) ∞ (AffineSubspace.mk' c V : Set (EuclideanSpace ℝ (Fin n))) :=
      IsManifold.mk' _ _ _
    let equiv := affinePlaneComplementEquiv V e
    let cod : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
      (Homeomorph.subRight c).toOpenPartialHomeomorph
    have hcod : cod ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) := by
      refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      exact ⟨(contDiff_id.sub contDiff_const).contDiffOn,
        (contDiff_id.add contDiff_const).contDiffOn⟩
    have hdom : h.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas (𝓡 d) ∞
          (AffineSubspace.mk' c V : Set (EuclideanSpace ℝ (Fin n))) :=
      IsManifold.subset_maximalAtlas rfl
    refine ⟨?_, ?_, cs, hm, ⟨?_, IsEmbedding.subtypeVal⟩⟩
    · exact (Submodule.closed_of_finiteDimensional V).preimage
        (continuous_id.sub continuous_const)
    · simp only [ModelWithCorners.Boundaryless.boundary_eq_empty, disjoint_empty]
    · refine IsImmersionOfComplement.isImmersion (F := (Vᗮ : Submodule ℝ _)) fun x => ?_
      refine IsImmersionAtOfComplement.mk_of_charts equiv h.toOpenPartialHomeomorph cod
        (mem_univ x) (mem_univ _) hdom hcod (fun _ _ => mem_univ _) ?_
      intro u _
      show ((e.symm u : V) : EuclideanSpace ℝ (Fin n)) + c - c =
        ((e.symm u : V) : EuclideanSpace ℝ (Fin n)) + ((0 : Vᗮ) : EuclideanSpace ℝ (Fin n))
      rw [add_sub_cancel_right, ZeroMemClass.coe_zero, add_zero]⟩

def affineFrameSection (χ : Y) (c : EuclideanSpace ℝ (Fin n)) :
    C(↥(ξ.affinePlaneSubmanifold χ c : Set (EuclideanSpace ℝ (Fin n))),
      (euclideanFrameBundle n).Associated Y) :=
  ⟨fun w => PrincipalBundle.Associated.mk (euclideanFrameBundle n)
      (⟨w.1, (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm⟩, χ), by
    let g : ↥(ξ.affinePlaneSubmanifold χ c : Set (EuclideanSpace ℝ (Fin n))) →
        (euclideanFrameBundle n).E := fun w => ⟨w.1, (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm⟩
    have hg : Continuous g := ((euclideanFrameChart n).symm.continuous.comp
      (continuous_subtype_val.prodMk (continuous_const (y := Bundle.FrameBundle.toGL n
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans (euclideanModelEquiv n)))))).congr
      fun w => (euclideanFrameChart n).symm_apply_apply (g w)
    exact continuous_quot_mk.comp (hg.prodMk continuous_const)⟩

def affineStructure (χ : Y) (c : EuclideanSpace ℝ (Fin n)) :
    TangentialStructure (𝓡 n) (ξ.induced (𝓡 n) (M := EuclideanSpace ℝ (Fin n))
      finrank_euclideanSpace_fin) (ξ.affinePlaneSubmanifold χ c : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨ξ.affineFrameSection χ c, fun w => Sigma.ext rfl (heq_of_eq
    (le_antisymm (fun v hv => (affinePlaneTangentMap (ξ.plane χ) c w.1 ⟨v, hv⟩).2)
      (fun v hv => (affinePlaneTangentMapInv (ξ.plane χ) c w.1 w.2 ⟨v, hv⟩).2) :
        tangentPlane (𝓡 n) (AffineSubspace.mk' c (ξ.plane χ) : Set (EuclideanSpace ℝ (Fin n))) w.1 =
          ξ.plane χ).symm)⟩

def affineStructured (χ : Y) (c : EuclideanSpace ℝ (Fin n)) :
    EquivariantStructuredSubmanifolds (𝓡 n) (M := EuclideanSpace ℝ (Fin n)) ξ
      finrank_euclideanSpace_fin :=
  ⟨ξ.affinePlaneSubmanifold χ c, ξ.affineStructure χ c⟩

open scoped Classical in
def thomToAffine :
    ξ.ThomSpace → EquivariantStructuredSubmanifolds (𝓡 n) (M := EuclideanSpace ℝ (Fin n)) ξ
      finrank_euclideanSpace_fin :=
  Quot.lift (Sum.elim (fun q => if ‖q.1.2‖ < 1 then
      ξ.affineStructured q.1.1 (WithLp.toLp 2 ((1 - ‖q.1.2‖)⁻¹ • q.1.2)) else ξ.emptyStructured)
    fun _ => ξ.emptyStructured) (by
      rintro _ _ ⟨q, rfl, rfl, hq⟩
      simp only [Sum.elim_inl, Sum.elim_inr, hq, lt_irrefl, if_false])

end EquivariantGrassmannMap

def scanChartPartialHomeomorph (z ε : Fin p → ℝ) (hε : ∀ i, 0 < ε i) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (p + m))) (EuclideanSpace ℝ (Fin (p + m))) where
  toFun := scanChart z ε
  invFun y := WithLp.toLp 2 (Fin.append (fun i => Real.tan ((y (Fin.castAdd m i) - z i) / ε i))
    fun j => y (Fin.natAdd p j))
  source := univ
  target := {y | ∀ i, (y (Fin.castAdd m i) - z i) / ε i ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  map_source' x _ i := by
    simp only [scanChart, WithLp.ofLp_toLp, Fin.append_left, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (hε i).ne']
    exact Real.arctan_mem_Ioo _
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    refine (WithLp.ext_iff _).2 (funext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k)
    · simp only [scanChart, WithLp.ofLp_toLp, Fin.append_left, add_sub_cancel_left,
        mul_div_cancel_left₀ _ (hε i).ne', Real.tan_arctan]
    · simp only [scanChart, WithLp.ofLp_toLp, Fin.append_right]
  right_inv' y hy := by
    refine (WithLp.ext_iff _).2 (funext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k)
    · simp only [scanChart, WithLp.ofLp_toLp, Fin.append_left,
        Real.arctan_tan (hy i).1 (hy i).2, mul_div_cancel₀ _ (hε i).ne', add_sub_cancel]
    · simp only [scanChart, WithLp.ofLp_toLp, Fin.append_right]
  open_source := isOpen_univ
  open_target := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  continuousOn_toFun := by
    refine Continuous.continuousOn (PiLp.continuous_toLp 2 _ |>.comp ?_)
    refine continuous_pi fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      exact continuous_const.add (continuous_const.mul (Real.continuous_arctan.comp
        ((PiLp.continuous_apply 2 _ _))))
    · simp only [Fin.append_right]
      exact PiLp.continuous_apply 2 _ _
  continuousOn_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    refine continuousOn_pi.2 fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      exact Real.continuousOn_tan.comp (((PiLp.continuous_apply 2 _ _).sub
        continuous_const).div_const _).continuousOn fun y hy =>
          (Real.cos_pos_of_mem_Ioo (hy i)).ne'
    · simp only [Fin.append_right]
      exact (PiLp.continuous_apply 2 _ _).continuousOn

def preimageHomeomorph {N : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (W : Set (EuclideanSpace ℝ (Fin N))) :
    (Φ ⁻¹' W : Set (EuclideanSpace ℝ (Fin N))) ≃ₜ
      (⟨Subtype.val ⁻¹' Φ.target, Φ.open_target.preimage continuous_subtype_val⟩ :
        TopologicalSpace.Opens W) :=
  have hsrc : ∀ x, x ∈ Φ.source := fun x => hs ▸ mem_univ x
  have hcont : Continuous Φ := continuousOn_univ.1 (hs ▸ Φ.continuousOn)
  { toFun := fun w => ⟨⟨Φ w, w.2⟩, Φ.map_source (hsrc w)⟩
    invFun := fun u => ⟨Φ.symm u.1.1, show Φ (Φ.symm u.1.1) ∈ W by
      rw [Φ.right_inv u.2]; exact u.1.2⟩
    left_inv := fun w => Subtype.ext (Φ.left_inv (hsrc w))
    right_inv := fun u => Subtype.ext (Subtype.ext (Φ.right_inv u.2))
    continuous_toFun := ((hcont.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    continuous_invFun := (Φ.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun u => u.2).subtype_mk _ }

def preimageSubmanifold {N : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N))
    (W : embeddedSubmanifolds (𝓡 N) (EuclideanSpace ℝ (Fin N)) d) :
    embeddedSubmanifolds (𝓡 N) (EuclideanSpace ℝ (Fin N)) d :=
  ⟨Φ ⁻¹' W, by
    have hW := W.2
    generalize (W : Set (EuclideanSpace ℝ (Fin N))) = W at hW ⊢
    obtain ⟨hcl, -, cs, hm, hemb⟩ := hW
    have hsrc : ∀ x, x ∈ Φ.source := fun x => hs ▸ mem_univ x
    have hcont : Continuous Φ := continuousOn_univ.1 (hs ▸ Φ.continuousOn)
    let U : TopologicalSpace.Opens W :=
      ⟨Subtype.val ⁻¹' Φ.target, Φ.open_target.preimage continuous_subtype_val⟩
    let h : (Φ ⁻¹' W : Set _) ≃ₜ U := preimageHomeomorph Φ hs W
    let _ : ChartedSpace U (Φ ⁻¹' W : Set _) :=
      h.toOpenPartialHomeomorph.singletonChartedSpace (Homeomorph.toOpenPartialHomeomorph_source _)
    let cs' : ChartedSpace (EuclideanSpace ℝ (Fin d)) (Φ ⁻¹' W : Set _) := ChartedSpace.comp _ U _
    have key : ∀ e e' : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin d)),
        (h.toOpenPartialHomeomorph ≫ₕ e).symm ≫ₕ (h.toOpenPartialHomeomorph ≫ₕ e') =
          e.symm ≫ₕ e' := by
      intro e e'
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc h.toOpenPartialHomeomorph.symm,
        ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
        Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
        OpenPartialHomeomorph.refl_trans]
    have hatlas : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) (Φ ⁻¹' W : Set _),
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin d)) U, c = h.toOpenPartialHomeomorph ≫ₕ e := by
      rintro _ ⟨f, hf, e, he, rfl⟩
      rw [OpenPartialHomeomorph.singletonChartedSpace_mem_atlas_eq _
        (Homeomorph.toOpenPartialHomeomorph_source _) f hf]
      exact ⟨e, he, rfl⟩
    have : HasGroupoid (Φ ⁻¹' W : Set _) (contDiffGroupoid ∞ (𝓡 d)) := ⟨by
      intro c c' hc hc'
      obtain ⟨e, he, rfl⟩ := hatlas c hc
      obtain ⟨e', he', rfl⟩ := hatlas c' hc'
      rw [key]
      exact HasGroupoid.compatible he he'⟩
    have hm' : IsManifold (𝓡 d) ∞ (Φ ⁻¹' W : Set _) := IsManifold.mk' _ _ _
    refine ⟨hcl.preimage hcont, ?_, cs', hm', ⟨?_, IsEmbedding.subtypeVal⟩⟩
    · simp only [ModelWithCorners.Boundaryless.boundary_eq_empty, disjoint_empty]
    obtain ⟨F, _, _, hF⟩ := hemb.isImmersion
    refine IsImmersionOfComplement.isImmersion (F := F) fun w => ?_
    have hw := hF ⟨Φ w, w.2⟩
    have hne : Nonempty U := ⟨h w⟩
    let D := hw.domChart.subtypeRestr hne
    have hDU : D ∈ IsManifold.maximalAtlas (𝓡 d) ∞ U := by
      intro e' he'
      obtain ⟨x, hx⟩ := TopologicalSpace.Opens.chart_eq hne he'
      rw [hx]
      have hx' := (contDiffGroupoid ∞ (𝓡 d)).subset_maximalAtlas
        (chart_mem_atlas (EuclideanSpace ℝ (Fin d)) (x : W))
      exact ⟨(contDiffGroupoid ∞ (𝓡 d)).mem_of_eqOnSource (closedUnderRestriction'
          (StructureGroupoid.compatible_of_mem_maximalAtlas hw.domChart_mem_maximalAtlas hx')
          (hw.domChart.isOpen_inter_preimage_symm U.2))
          (hw.domChart.subtypeRestr_symm_trans_subtypeRestr hne _),
        (contDiffGroupoid ∞ (𝓡 d)).mem_of_eqOnSource (closedUnderRestriction'
          (StructureGroupoid.compatible_of_mem_maximalAtlas hx' hw.domChart_mem_maximalAtlas)
          ((chartAt _ (x : W)).isOpen_inter_preimage_symm U.2))
          ((chartAt _ (x : W)).subtypeRestr_symm_trans_subtypeRestr hne _)⟩
    have hD : h.toOpenPartialHomeomorph ≫ₕ D ∈
        IsManifold.maximalAtlas (𝓡 d) ∞ (Φ ⁻¹' W : Set _) := by
      intro c hc
      obtain ⟨e, he, rfl⟩ := hatlas c hc
      rw [key, key]
      exact hDU e he
    have hC : Φ ≫ₕ hw.codChart ∈ IsManifold.maximalAtlas (𝓡 N) ∞ (EuclideanSpace ℝ (Fin N)) := by
      have h2 := (StructureGroupoid.compatible_of_mem_maximalAtlas
        (StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas _ (Φ w)))
        hw.codChart_mem_maximalAtlas)
      rw [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h2
      exact StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _
        ((contDiffGroupoid ∞ (𝓡 N)).trans hΦ h2)
    refine IsImmersionAtOfComplement.mk_of_charts hw.equiv (h.toOpenPartialHomeomorph ≫ₕ D)
      (Φ ≫ₕ hw.codChart) ?_ ?_ hD hC ?_ ?_
    · simp only [mfld_simps, D, OpenPartialHomeomorph.subtypeRestr_source]
      exact hw.mem_domChart_source
    · exact ⟨hsrc _, hw.mem_codChart_source⟩
    · intro v hv
      simp only [mfld_simps, D, OpenPartialHomeomorph.subtypeRestr_source] at hv ⊢
      exact ⟨hsrc _, hw.source_subset_preimage_source hv⟩
    · intro u hu
      simp only [mfld_simps, D] at hu ⊢
      have hv : (((hw.domChart.subtypeRestr hne).symm u : U) : W) = hw.domChart.symm u :=
        OpenPartialHomeomorph.subtypeRestr_symm_apply _ hne hu
      have hut : u ∈ (hw.domChart.extend (𝓡 d)).target := by
        rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target] at hu
        simpa only [mfld_simps] using hu.1
      show hw.codChart (Φ (Φ.symm (((hw.domChart.subtypeRestr hne).symm u : U) : W).1)) = _
      rw [Φ.right_inv ((hw.domChart.subtypeRestr hne).symm u).2, hv]
      simpa only [mfld_simps] using hw.writtenInCharts hut⟩

def preimageFrameEquiv {N : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N))
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  have hsrc : ∀ x, x ∈ Φ.source := fun x => hs ▸ mem_univ x
  have hcd : ContDiff ℝ ∞ Φ ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target :=
    ⟨contDiffOn_univ.1 (hs ▸ contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_contDiffGroupoid hΦ)),
      contMDiffOn_iff_contDiffOn.1
        (contMDiffOn_of_mem_contDiffGroupoid ((contDiffGroupoid ∞ (𝓡 N)).symm hΦ))⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  have hdiff : ∀ y, DifferentiableAt ℝ Φ y := fun y => hcd.1.differentiable hn y
  have hdiffs : ∀ y ∈ Φ.target, DifferentiableAt ℝ Φ.symm y := fun y hy =>
    (hcd.2.contDiffAt (Φ.open_target.mem_nhds hy)).differentiableAt hn
  have hAB : (fderiv ℝ Φ.symm (Φ y)).comp (fderiv ℝ Φ y) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp y (hdiffs _ (Φ.map_source (hsrc y))) (hdiff y),
      show (Φ.symm ∘ Φ : _ → _) = id from funext fun z => Φ.left_inv (hsrc z), fderiv_id]
  have hBA : (fderiv ℝ Φ y).comp (fderiv ℝ Φ.symm (Φ y)) = ContinuousLinearMap.id ℝ _ := by
    have hy := Φ.map_source (hsrc y)
    have h := fderiv_comp (Φ y) (hdiff (Φ.symm (Φ y))) (hdiffs _ hy)
    rw [Φ.left_inv (hsrc y), Filter.EventuallyEq.fderiv_eq (f₁ := Φ ∘ Φ.symm) (f := id)
      (Φ.eventually_right_inverse hy), fderiv_id] at h
    exact h.symm
  LinearEquiv.ofLinearMap (fderiv ℝ Φ.symm (Φ y) : _ →ₗ[ℝ] _) (fderiv ℝ Φ y : _ →ₗ[ℝ] _)
    (LinearMap.ext fun v => congrArg (fun L : _ →L[ℝ] _ => L v) hAB)
    (LinearMap.ext fun v => congrArg (fun L : _ →L[ℝ] _ => L v) hBA)

def sineReparam (r : ℝ) (hr : 0 < r) :
    {k : ℝ → ℝ // ContDiff ℝ ∞ k ∧ k 0 = 0 ∧ HasDerivAt k 1 0 ∧ ∀ t, |k t| < r} :=
  have hc : 0 < r / 2 := half_pos hr
  ⟨fun t => r / 2 * Real.sin (t / (r / 2)),
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _)),
    by simp only [zero_div, Real.sin_zero, mul_zero],
    by
      have := ((Real.hasDerivAt_sin (0 / (r / 2))).comp 0
        ((hasDerivAt_id (0 : ℝ)).div_const (r / 2))).const_mul (r / 2)
      simpa only [zero_div, Real.cos_zero, one_mul, id_eq, Function.comp_def,
        mul_div_cancel₀ _ hc.ne'] using this,
    fun t => by
      rw [abs_mul, abs_of_pos hc]
      calc r / 2 * |Real.sin (t / (r / 2))| ≤ r / 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hc.le
        _ < r := by linarith⟩

def preimageTangentMap {N : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N))
    (W : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    tangentPlane (𝓡 N) (Φ ⁻¹' W) x →ₗ[ℝ] tangentPlane (𝓡 N) W (Φ x) :=
  have hsrc : ∀ x, x ∈ Φ.source := fun x => hs ▸ mem_univ x
  have hcd : ContDiff ℝ ∞ Φ ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target :=
    ⟨contDiffOn_univ.1 (hs ▸ contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_contDiffGroupoid hΦ)),
      contMDiffOn_iff_contDiffOn.1
        (contMDiffOn_of_mem_contDiffGroupoid ((contDiffGroupoid ∞ (𝓡 N)).symm hΦ))⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  (show TangentSpace (𝓡 N) x →ₗ[ℝ] TangentSpace (𝓡 N) (Φ x) from
    (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))).restrict
      fun v hv => by
    refine (Submodule.span_le (p := (tangentPlane (𝓡 N) W (Φ x)).comap
      (show TangentSpace (𝓡 N) x →ₗ[ℝ] TangentSpace (𝓡 N) (Φ x) from
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))))).2 ?_ hv
    rintro _ ⟨γ, hγ, h0, hγW, rfl⟩
    have hγd : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.1 hγ
    have hd : HasDerivAt γ (deriv γ 0) 0 := ((hγd.differentiable hn) 0).hasDerivAt
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ x) (γ 0) := by
      rw [h0]; exact (hcd.1.differentiable hn x).hasFDerivAt
    have hd2 : HasDerivAt (Φ ∘ γ) (fderiv ℝ Φ x (deriv γ 0)) 0 := hΦd.comp_hasDerivAt 0 hd
    refine Submodule.mem_comap.2 (Submodule.subset_span (M := TangentSpace (𝓡 N) (Φ x)) ⟨Φ ∘ γ,
      contMDiff_iff_contDiff.2 (hcd.1.comp hγd), by
      simp only [Function.comp_apply, h0], fun t => hγW t, ?_⟩)
    rw [mfderiv_eq_fderiv, hd2.hasFDerivAt.fderiv]
    refine (one_smul ℝ (fderiv ℝ Φ x (deriv γ 0))).trans (congrArg (fderiv ℝ Φ x) ?_)
    rw [mfderiv_eq_fderiv]
    exact (by rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul] :
      fderiv ℝ γ 0 1 = deriv γ 0).symm

def preimageTangentMapInv {N : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N))
    (W : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    tangentPlane (𝓡 N) W (Φ x) →ₗ[ℝ] tangentPlane (𝓡 N) (Φ ⁻¹' W) x :=
  have hsrc : ∀ x, x ∈ Φ.source := fun x => hs ▸ mem_univ x
  have hcd : ContDiff ℝ ∞ Φ ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target :=
    ⟨contDiffOn_univ.1 (hs ▸ contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_contDiffGroupoid hΦ)),
      contMDiffOn_iff_contDiffOn.1
        (contMDiffOn_of_mem_contDiffGroupoid ((contDiffGroupoid ∞ (𝓡 N)).symm hΦ))⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  have hdiffs : ∀ y ∈ Φ.target, DifferentiableAt ℝ Φ.symm y := fun y hy =>
    (hcd.2.contDiffAt (Φ.open_target.mem_nhds hy)).differentiableAt hn
  (show TangentSpace (𝓡 N) (Φ x) →ₗ[ℝ] TangentSpace (𝓡 N) x from
    (fderiv ℝ Φ.symm (Φ x) : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))).restrict
      fun u hu => by
    refine (Submodule.span_le (p := (tangentPlane (𝓡 N) (Φ ⁻¹' W) x).comap
      (show TangentSpace (𝓡 N) (Φ x) →ₗ[ℝ] TangentSpace (𝓡 N) x from
        (fderiv ℝ Φ.symm (Φ x) : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))))).2 ?_ hu
    rintro _ ⟨γ, hγ, h0, hγW, rfl⟩
    have hγd : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.1 hγ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Φ.open_target.preimage hγd.continuous) 0
      (show γ 0 ∈ Φ.target from h0 ▸ Φ.map_source (hsrc x))
    obtain ⟨k, hkcd, hk0, hkd, hkr⟩ := sineReparam r hr
    have hk : ∀ t, γ (k t) ∈ Φ.target := fun t => hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hkr t)
    have hd : HasDerivAt γ (deriv γ 0) (k 0) := by
      rw [hk0]
      exact ((hγd.differentiable hn) 0).hasDerivAt
    have hd2 : HasDerivAt (Φ.symm ∘ γ ∘ k) (fderiv ℝ Φ.symm (Φ x) (deriv γ 0)) 0 := by
      have h1 := (hd.scomp 0 hkd)
      rw [one_smul] at h1
      have h2 : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (Φ x)) ((γ ∘ k) 0) := by
        simp only [Function.comp_apply, hk0, h0]
        exact (hdiffs _ (Φ.map_source (hsrc x))).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    refine Submodule.subset_span ⟨Φ.symm ∘ γ ∘ k, contMDiff_iff_contDiff.2
      (hcd.2.comp_contDiff (hγd.comp hkcd) hk), ?_, fun t => ?_, ?_⟩
    · simp only [Function.comp_apply, hk0, h0, Φ.left_inv (hsrc x)]
    · show Φ (Φ.symm (γ (k t))) ∈ W
      rw [Φ.right_inv (hk t)]
      exact hγW _
    · rw [mfderiv_eq_fderiv, hd2.hasFDerivAt.fderiv]
      change (1 : ℝ) • _ = fderiv ℝ Φ.symm (Φ x) (mfderiv 𝓘(ℝ) (𝓡 N) γ 0 (1 : ℝ))
      rw [one_smul, mfderiv_eq_fderiv, ← hk0, hd.hasFDerivAt.fderiv, hk0]
      exact congrArg (fderiv ℝ Φ.symm (Φ x)) (one_smul ℝ (deriv γ 0)).symm

def preimageFrameGL {N : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N)) :
    C(EuclideanSpace ℝ (Fin N), GL (Fin N) ℝ) :=
  have hsrc : ∀ x, x ∈ Φ.source := fun x => hs ▸ mem_univ x
  have hcd : ContDiff ℝ ∞ Φ ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target :=
    ⟨contDiffOn_univ.1 (hs ▸ contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_contDiffGroupoid hΦ)),
      contMDiffOn_iff_contDiffOn.1
        (contMDiffOn_of_mem_contDiffGroupoid ((contDiffGroupoid ∞ (𝓡 N)).symm hΦ))⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  have hsc : Continuous Φ := hcd.1.continuous
  let A := preimageFrameEquiv Φ hs hΦ
  let σm := euclideanModelEquiv N
  ⟨fun y => Bundle.FrameBundle.toGL N (σm.symm.trans ((A y).trans σm)), by
    have hA : Continuous fun y => fderiv ℝ Φ.symm (Φ y) :=
      (hcd.2.continuousOn_fderiv_of_isOpen Φ.open_target (by
        simp only [ENat.LEInfty.out])).comp_continuous hsc fun y => Φ.map_source (hsrc y)
    have hA' : Continuous fun y => fderiv ℝ Φ y :=
      hcd.1.continuous_fderiv hn
    let Tm : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →ₗ[ℝ]
        Matrix (Fin N) (Fin N) ℝ :=
      LinearMap.toMatrix'.toLinearMap ∘ₗ (σm.arrowCongr σm).toLinearMap ∘ₗ
        ContinuousLinearMap.coeLM ℝ
    have hTm : Continuous Tm := LinearMap.continuous_of_finiteDimensional Tm
    refine Units.continuous_iff.2 ⟨(hTm.comp hA).congr fun y => ?_,
      (hTm.comp hA').congr fun y => ?_⟩
    · change Tm _ = ((Bundle.FrameBundle.toGL N (σm.symm.trans ((A y).trans σm)) :
        GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
      rw [Bundle.FrameBundle.coe_toGL]
      exact congrArg LinearMap.toMatrix' (LinearMap.ext fun v => rfl)
    · change Tm _ = (((Bundle.FrameBundle.toGL N (σm.symm.trans ((A y).trans σm)))⁻¹ :
        GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
      rw [← map_inv, Bundle.FrameBundle.coe_toGL]
      exact congrArg LinearMap.toMatrix' (LinearMap.ext fun v => rfl)⟩

def preimageFrameMap {N : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N)) :
    C(EuclideanSpace ℝ (Fin N) × (euclideanFrameBundle N).E, (euclideanFrameBundle N).E) :=
  let A := preimageFrameEquiv Φ hs hΦ
  let σm := euclideanModelEquiv N
  let C := euclideanFrameChart N
  ⟨fun q => ⟨q.1, q.2.2.trans (A q.1)⟩, by
    have hsq : ∀ q : (euclideanFrameBundle N).E,
        C.symm (q.proj, Bundle.FrameBundle.toGL N (q.2.trans σm)) = q := C.symm_apply_apply
    have hc : Continuous fun q : EuclideanSpace ℝ (Fin N) × (euclideanFrameBundle N).E =>
        Bundle.FrameBundle.toGL N ((q.2.2.trans (A q.1)).trans σm) := by
      refine (((preimageFrameGL Φ hs hΦ).continuous.comp continuous_fst).mul
        (continuous_snd.comp (C.continuous.comp continuous_snd))).congr fun q => ?_
      change Bundle.FrameBundle.toGL N (σm.symm.trans ((A q.1).trans σm)) *
        Bundle.FrameBundle.toGL N (q.2.2.trans σm) =
          Bundle.FrameBundle.toGL N ((q.2.2.trans (A q.1)).trans σm)
      rw [← map_mul, LinearEquiv.mul_eq_trans]
      congr 1
      refine LinearEquiv.ext fun v => ?_
      change σm (A q.1 (σm.symm (σm (q.2.2 v)))) = σm (A q.1 (q.2.2 v))
      exact congrArg (fun x => σm (A q.1 x)) (σm.symm_apply_apply _)
    exact (C.symm.continuous.comp (continuous_fst.prodMk hc)).congr fun q =>
      hsq ⟨q.1, q.2.2.trans (A q.1)⟩⟩

def preimageAssociatedMap {N : ℕ} {Y : Type*} [TopologicalSpace Y] [MulAction (GL (Fin N) ℝ) Y]
    [ContinuousSMul (GL (Fin N) ℝ) Y]
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N))
    (y : EuclideanSpace ℝ (Fin N)) :
    (euclideanFrameBundle N).Associated Y → (euclideanFrameBundle N).Associated Y :=
  let F : (euclideanFrameBundle N).E × Y → (euclideanFrameBundle N).E × Y :=
    fun q => (preimageFrameMap Φ hs hΦ (y, q.1), q.2)
  have hF : ∀ a b, (euclideanFrameBundle N).AssociatedRel Y a b →
      (euclideanFrameBundle N).AssociatedRel Y (F a) (F b) := by
    rintro ⟨p, χ⟩ _ ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  Quot.map F hF

def preimageStructureMap {N : ℕ} {Y : Type*} [TopologicalSpace Y] [MulAction (GL (Fin N) ℝ) Y]
    [ContinuousSMul (GL (Fin N) ℝ) Y] {ξ : EquivariantGrassmannMap d N Y}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N))
    (W : EquivariantStructuredSubmanifolds (𝓡 N) (M := EuclideanSpace ℝ (Fin N)) ξ
      finrank_euclideanSpace_fin) :
    C((preimageSubmanifold Φ hs hΦ W.1 : Set (EuclideanSpace ℝ (Fin N))),
      (euclideanFrameBundle N).Associated Y) :=
  have hcont : Continuous Φ := continuousOn_univ.1 (hs ▸ Φ.continuousOn)
  ⟨fun w => preimageAssociatedMap Φ hs hΦ w.1 (W.2.toContinuousMap ⟨Φ w, w.2⟩), by
    have hcl : IsClosed (preimageSubmanifold Φ hs hΦ W.1 : Set (EuclideanSpace ℝ (Fin N))) :=
      W.1.2.1.preimage hcont
    have : LocallyCompactSpace (preimageSubmanifold Φ hs hΦ W.1 : Set (EuclideanSpace ℝ (Fin N))) :=
      hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
    refine (isQuotientMap_quot_mk.continuous_lift_prod_right (g := fun p :
        (preimageSubmanifold Φ hs hΦ W.1 : Set (EuclideanSpace ℝ (Fin N))) ×
          (euclideanFrameBundle N).Associated Y =>
          preimageAssociatedMap Φ hs hΦ p.1.1 p.2) ?_).comp (continuous_id.prodMk
          (W.2.toContinuousMap.continuous.comp ((hcont.comp continuous_subtype_val).subtype_mk _)))
    exact continuous_quot_mk.comp (((preimageFrameMap Φ hs hΦ).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst)).prodMk
        continuous_snd.snd)⟩

def preimageStructure {N : ℕ} {Y : Type*} [TopologicalSpace Y] [MulAction (GL (Fin N) ℝ) Y]
    [ContinuousSMul (GL (Fin N) ℝ) Y] {ξ : EquivariantGrassmannMap d N Y}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N))
    (W : EquivariantStructuredSubmanifolds (𝓡 N) (M := EuclideanSpace ℝ (Fin N)) ξ
      finrank_euclideanSpace_fin) :
    TangentialStructure (𝓡 N) (ξ.induced (𝓡 N) (M := EuclideanSpace ℝ (Fin N))
      finrank_euclideanSpace_fin)
      (preimageSubmanifold Φ hs hΦ W.1 : Set (EuclideanSpace ℝ (Fin N))) :=
  ⟨preimageStructureMap Φ hs hΦ W, fun w => by
    have htp : tangentPlane (𝓡 N) (Φ ⁻¹' (W.1 : Set (EuclideanSpace ℝ (Fin N)))) w.1 =
        (tangentPlane (𝓡 N) (W.1 : Set (EuclideanSpace ℝ (Fin N))) (Φ w.1)).map
          (fderiv ℝ Φ.symm (Φ w.1) : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :=
      le_antisymm (fun v hv => ⟨_, (preimageTangentMap Φ hs hΦ _ w.1 ⟨v, hv⟩).2,
          (preimageFrameEquiv Φ hs hΦ w.1).apply_symm_apply v⟩)
        (Submodule.map_le_iff_le_comap.2 fun u hu =>
          (preimageTangentMapInv Φ hs hΦ _ w.1 ⟨u, hu⟩).2)
    change (ξ.induced (𝓡 N) finrank_euclideanSpace_fin
      (preimageAssociatedMap Φ hs hΦ w.1 (W.2.toContinuousMap ⟨Φ w, w.2⟩))).1 =
        ⟨w.1, tangentPlane (𝓡 N) (Φ ⁻¹' (W.1 : Set (EuclideanSpace ℝ (Fin N)))) w.1⟩
    obtain ⟨q, hq⟩ := Quot.exists_rep (W.2.toContinuousMap ⟨Φ w, w.2⟩)
    have hl := W.2.lift ⟨Φ w, w.2⟩
    rw [← hq] at hl ⊢
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hl
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (Submodule.map_comp q.1.2.toLinearMap
      (fderiv ℝ Φ.symm (Φ w.1) : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
      (ξ.toFun q.2).1).trans ((congrArg _ (eq_of_heq h2)).trans htp.symm)⟩

def structuredPreimage {N : ℕ} {Y : Type*} [TopologicalSpace Y] [MulAction (GL (Fin N) ℝ) Y]
    [ContinuousSMul (GL (Fin N) ℝ) Y] {ξ : EquivariantGrassmannMap d N Y}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N))
    (W : EquivariantStructuredSubmanifolds (𝓡 N) (M := EuclideanSpace ℝ (Fin N)) ξ
      finrank_euclideanSpace_fin) :
    EquivariantStructuredSubmanifolds (𝓡 N) (M := EuclideanSpace ℝ (Fin N)) ξ
      finrank_euclideanSpace_fin :=
  ⟨preimageSubmanifold Φ hs hΦ W.1, preimageStructure Φ hs hΦ W⟩

open scoped Classical in
/-- The part of the structured submanifold `W` in the window at the point `x`, stretched over
`ℝ^p × ℝ^m`; the empty submanifold, if some side of the window is zero. -/
def scanningStructured {ξ : EquivariantGrassmannMap d (p + m) X}
    (W : EquivariantStructuredSubmanifolds (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m))) ξ
      finrank_euclideanSpace_fin)
    (ε : ScanningFunction p) (x : Fin p → ℝ) :
    EquivariantStructuredSubmanifolds (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m))) ξ
      finrank_euclideanSpace_fin :=
  if h : ∀ i, 0 < ε.toFun i x then
    structuredPreimage (scanChartPartialHomeomorph x (fun i => ε.toFun i x) h) rfl (by
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      refine ⟨?_, ?_⟩ <;> simp only [contDiffPregroupoid, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, range_id, preimage_id_eq, inter_univ, Function.comp_id,
        Function.id_comp]
      · refine ContDiff.contDiffOn ((contDiff_piLp 2).2 fun k =>
          Fin.addCases (fun i => ?_) (fun j => ?_) k)
        · simp only [scanChartPartialHomeomorph, OpenPartialHomeomorph.coe_mk, scanChart,
            PiLp.toLp_apply, Fin.append_left]
          exact contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
            (contDiff_piLp_apply 2 (i := Fin.castAdd m i))))
        · simp only [scanChartPartialHomeomorph, OpenPartialHomeomorph.coe_mk, scanChart,
            PiLp.toLp_apply, Fin.append_right]
          exact contDiff_piLp_apply 2
      · refine (contDiffOn_piLp 2).2 fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp only [scanChartPartialHomeomorph, OpenPartialHomeomorph.coe_mk_symm,
            PartialEquiv.coe_symm_mk, PiLp.toLp_apply, Fin.append_left]
          intro y hy
          have hg : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (p + m)) =>
              (y (Fin.castAdd m i) - x i) / ε.toFun i x :=
            ((contDiff_piLp_apply 2).sub contDiff_const).div_const _
          exact ContDiffAt.comp_contDiffWithinAt (g := Real.tan) y
            (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (hy i)).ne') hg.contDiffWithinAt
        · simp only [scanChartPartialHomeomorph, OpenPartialHomeomorph.coe_mk_symm,
            PartialEquiv.coe_symm_mk, PiLp.toLp_apply, Fin.append_right]
          exact (contDiff_piLp_apply 2).contDiffOn) W
  else ξ.emptyStructured

/-- The **scanning map**. For a structured submanifold over the open cube and a compatible scanning
function it takes a point `x` of the cube to the part of the submanifold in the window at `x`,
stretched over `ℝ^p × ℝ^m`, and to the empty submanifold if some side of the window is zero. This is
a continuous function of `x` that is empty on the boundary of the cube: a point of the `p`-fold loop
space of the space of submanifolds of `ℝ^p × ℝ^m`.

See more: schommer-pries-invertible-tft p.29
Convention: the cube is `[0, 1]^p`, and the function is given on all of `ℝ^p`, with the empty submanifold outside the cube as default; the window has the sides `π ε_i` of the source's formula, not `2 ε_i` as it says in words. -/
def AugmentedSubmanifolds.scanningMap {ξ : EquivariantGrassmannMap d (p + m) X}
    (q : AugmentedSubmanifolds p m ξ) (x : Fin p → ℝ) :
    EquivariantStructuredSubmanifolds (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m))) ξ
      finrank_euclideanSpace_fin :=
  scanningStructured q.1.1.1 q.1.2 x

structure GrassmannTower (d : ℕ) where
  X : ℕ → Type u
  [top : ∀ p, TopologicalSpace (X p)]
  [act : ∀ p, MulAction (GL (Fin p) ℝ) (X p)]
  [contSMul : ∀ p, ContinuousSMul (GL (Fin p) ℝ) (X p)]
  ξ : ∀ p, EquivariantGrassmannMap d p (X p)
  f : ∀ p, C(X p, X (p + 1))
  compat : ∀ p χ (u : Fin (p + 1) → ℝ),
    u ∈ ((ξ (p + 1)).toFun (f p χ)).1 ↔ u (Fin.last p) = 0 ∧ Fin.init u ∈ ((ξ p).toFun χ).1

attribute [instance] GrassmannTower.top GrassmannTower.act GrassmannTower.contSMul

namespace GrassmannTower

variable {d : ℕ} (T : GrassmannTower.{u} d)

def space (p : ℕ) : PointedTopCat.{u} := (T.ξ p).thomPoint

def structureMap (p : ℕ) : PointedTopCat.suspension.obj (T.space p) ⟶ T.space (p + 1) :=
  have mem : ∀ (q : (T.ξ p).normalDisc) (s : I), (T.f p q.1.1,
      (Fin.snoc q.1.2 (2 * (s : ℝ) - 1) : Fin (p + 1) → ℝ)) ∈ (T.ξ (p + 1)).normalDisc := by
    rintro ⟨⟨χ, v⟩, hv, hn⟩ s
    simp only [EquivariantGrassmannMap.normalDisc, mem_ofPred_eq] at hv hn ⊢
    refine ⟨fun u hu => ?_, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_⟩
    · obtain ⟨hl, hi⟩ := (T.compat p χ u).1 hu
      rw [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last, hl, zero_mul, add_zero]
      simpa only [Fin.snoc_castSucc, dotProduct, Fin.init] using hv _ hi
    · cases i using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Real.norm_eq_abs, abs_le]; constructor <;>
          linarith [s.2.1, s.2.2]
      | cast i => rw [Fin.snoc_castSucc]; exact (norm_le_pi_norm v i).trans hn
  have norm_eq : ∀ (q : (T.ξ p).normalDisc) (s : I), (‖q.1.2‖ = 1 ∨ s = 0 ∨ s = 1) →
      ‖(Fin.snoc q.1.2 (2 * (s : ℝ) - 1) : Fin (p + 1) → ℝ)‖ = 1 := by
    intro q s h
    refine le_antisymm (mem q s).2 ?_
    have hl := norm_le_pi_norm (Fin.snoc q.1.2 (2 * (s : ℝ) - 1) : Fin (p + 1) → ℝ) (Fin.last p)
    rw [Fin.snoc_last] at hl
    rcases h with h | rfl | rfl
    · exact h.symm.trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        simpa only [Fin.snoc_castSucc] using norm_le_pi_norm
          (Fin.snoc q.1.2 (2 * (s : ℝ) - 1) : Fin (p + 1) → ℝ) i.castSucc)
    all_goals exact le_trans (le_of_eq (by norm_num)) hl
  let g : (T.ξ p).ThomSpace × I → (T.ξ (p + 1)).ThomSpace := fun ts => Quot.lift
    (Sum.elim (fun q => Quot.mk _ (.inl ⟨_, mem q ts.2⟩)) fun _ => Quot.mk _ (.inr ()))
    (by rintro _ _ ⟨q, rfl, rfl, hq⟩; exact Quot.sound ⟨_, rfl, rfl, norm_eq q ts.2 (.inl hq)⟩) ts.1
  have hm : Continuous fun qs : (T.ξ p).normalDisc × I => (T.f p qs.1.1.1,
      (Fin.snoc qs.1.1.2 (2 * (qs.2 : ℝ) - 1) : Fin (p + 1) → ℝ)) :=
    ((T.f p).continuous.comp (continuous_subtype_val.comp continuous_fst).fst).prodMk
      (Continuous.finSnoc (A := fun _ => ℝ) (f := fun qs : (T.ξ p).normalDisc × I => qs.1.1.2)
        (g := fun qs => 2 * (qs.2 : ℝ) - 1) (continuous_subtype_val.comp continuous_fst).snd
        (by fun_prop))
  have hg : Continuous g := isQuotientMap_quot_mk.continuous_lift_prod_left <| by
    have hc : Continuous fun x : ((T.ξ p).normalDisc × I) ⊕ (Unit × I) => Sum.elim
        (fun qs => (Quot.mk _ (.inl ⟨_, mem qs.1 qs.2⟩) : (T.ξ (p + 1)).ThomSpace))
        (fun _ => Quot.mk _ (.inr ())) x :=
      continuous_sum_dom.2 ⟨continuous_quot_mk.comp (continuous_inl.comp
        (hm.subtype_mk fun qs => mem qs.1 qs.2)), continuous_const⟩
    refine (hc.comp (Homeomorph.sumProdDistrib).continuous).congr ?_
    rintro ⟨a | a, s⟩ <;> rfl
  have hcol : ∀ ts : (T.ξ p).ThomSpace × I, PointedTopCat.SuspensionCollapsed (T.space p).pt ts →
      g ts = Quot.mk _ (.inr ()) := by
    rintro ⟨t, s⟩ (h | h)
    · change t = Quot.mk _ (.inr ()) at h; subst h; rfl
    · induction t using Quot.ind with
      | mk a => rcases a with q | _
                · exact Quot.sound ⟨_, rfl, rfl, norm_eq q s (.inr h)⟩
                · rfl
  Under.homMk (TopCat.ofHom ⟨Quot.lift g fun a b h => (hcol a h.1).trans (hcol b h.2).symm,
    continuous_quot_lift _ hg⟩) (by ext ⟨⟩; rfl)

end GrassmannTower

end Manifold
