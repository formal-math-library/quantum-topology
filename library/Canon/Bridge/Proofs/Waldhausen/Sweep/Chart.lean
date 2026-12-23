import Canon.Lemmas.Manifold3.Sweep.CriticalPiece
import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# Plane charts of a regular zero set

The charts of a regular zero set by linear projections, read in the plane `ℝ × ℝ`.  A second
function has a critical point on the surface where the joint differential is not onto; elsewhere
the surface has one piece above and below it and its levels have arcs.

## Main results

* `WaldhausenSphere.Sweep.surjective_prod_iff`
* `WaldhausenSphere.Sweep.regular_point`
-/

open Set Filter Topology Function Module Canon Manifold3.Sweep
open scoped ContDiff Manifold

noncomputable section

namespace WaldhausenSphere.Sweep

variable {G : RegularFunction}

/-- The plane as pairs of numbers. -/
def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod])

/-- The chart at `x` with values in `ℝ × ℝ`. -/
def planeCoord (x : G.ZeroSet) : OpenPartialHomeomorph G.ZeroSet (ℝ × ℝ) :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph planeEquiv.toHomeomorph

/-- The linear map of space that the chart restricts. -/
def planeProj (x : G.ZeroSet) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ × ℝ :=
  (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp (RegularFunction.proj x)

/-- The parametrisation of the surface inverse to the chart. -/
def surf (x : G.ZeroSet) (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := RegularFunction.incl
    ((planeCoord x).symm w)

/-- The chart is about its point. -/
theorem mem_planeCoord_source (x : G.ZeroSet) : x ∈ (planeCoord x).source :=
  mem_chart_source (EuclideanSpace ℝ (Fin 2)) x

/-- The parametrisation runs in the surface. -/
theorem toFun_surf (x : G.ZeroSet) (w : ℝ × ℝ) : G.toFun (surf x w) = 0 :=
  RegularFunction.toFun_incl _

/-- The parametrisation is smooth. -/
theorem contDiffOn_surf (x : G.ZeroSet) : ContDiffOn ℝ ∞ (surf x) (planeCoord x).target :=
  (RegularFunction.contDiffOn_incl_chart_symm x).comp planeEquiv.symm.contDiff.contDiffOn
    fun _ hw => hw

/-- The projection inverts the parametrisation. -/
theorem planeProj_surf (x : G.ZeroSet) {w : ℝ × ℝ} (hw : w ∈ (planeCoord x).target) :
    planeProj x (surf x w) = w :=
  (planeCoord x).right_inv hw

/-- The surface is a surface. -/
theorem hasPlaneCharts_zeroSet : HasPlaneCharts G.ZeroSet := fun x =>
  ⟨(planeCoord x).transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph,
    mem_planeCoord_source x⟩

/-- The derivative of the parametrisation. -/
theorem hasFDerivAt_surf (x : G.ZeroSet) {w : ℝ × ℝ} (hw : w ∈ (planeCoord x).target) :
    HasFDerivAt (surf x) (fderiv ℝ (surf x) w) w :=
  (((contDiffOn_surf x).contDiffAt ((planeCoord x).open_target.mem_nhds hw)).differentiableAt
    (by simp)).hasFDerivAt

/-- The projection inverts the derivative of the parametrisation. -/
theorem planeProj_fderiv_surf (x : G.ZeroSet) {w : ℝ × ℝ} (hw : w ∈ (planeCoord x).target)
    (u : ℝ × ℝ) : planeProj x (fderiv ℝ (surf x) w u) = u := by
  have h1 := (planeProj x).hasFDerivAt.comp w (hasFDerivAt_surf x hw)
  have h2 : HasFDerivAt (planeProj x ∘ surf x) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) w :=
    (hasFDerivAt_id w).congr_of_eventuallyEq (eventually_of_mem
      ((planeCoord x).open_target.mem_nhds hw) fun v hv => planeProj_surf x hv)
  exact DFunLike.congr_fun (h1.unique h2) u

/-- The derivative of the parametrisation is tangent to the surface. -/
theorem fderiv_toFun_fderiv_surf (x : G.ZeroSet) {w : ℝ × ℝ} (hw : w ∈ (planeCoord x).target)
    (u : ℝ × ℝ) : fderiv ℝ G.toFun (surf x w) (fderiv ℝ (surf x) w u) = 0 := by
  have h1 := ((G.contDiff.differentiable (by simp)) (surf x w)).hasFDerivAt.comp w
    (hasFDerivAt_surf x hw)
  have h2 : HasFDerivAt (G.toFun ∘ surf x) (0 : ℝ × ℝ →L[ℝ] ℝ) w := by
    rw [show G.toFun ∘ surf x = fun _ => 0 from funext (toFun_surf x)]
    exact hasFDerivAt_const 0 w
  exact DFunLike.congr_fun (h1.unique h2) u

/-- A function is critical on the surface where its differential and that of the defining
function are dependent. -/
theorem surjective_prod_iff {g : (EuclideanSpace ℝ (Fin 3)) → ℝ} (x : G.ZeroSet) {w : ℝ × ℝ}
    (hw : w ∈ (planeCoord x).target) (hg : DifferentiableAt ℝ g (surf x w)) :
    Surjective ((fderiv ℝ G.toFun (surf x w)).prod (fderiv ℝ g (surf x w))) ↔
      fderiv ℝ (g ∘ surf x) w ≠ 0 := by
  set A := fderiv ℝ G.toFun (surf x w)
  set B := fderiv ℝ g (surf x w)
  set S := fderiv ℝ (surf x) w
  have hcomp : fderiv ℝ (g ∘ surf x) w = B.comp S :=
    (hg.hasFDerivAt.comp w (hasFDerivAt_surf x hw)).fderiv
  obtain ⟨v₀, hv₀⟩ : ∃ v, A v = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
      by_contra! h
      exact G.fderiv_ne_zero _ (toFun_surf x w) (ContinuousLinearMap.ext h)
    exact ⟨(A v)⁻¹ • v, by simp [hv]⟩
  have hker : LinearMap.range S.toLinearMap = LinearMap.ker A.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact fderiv_toFun_fderiv_surf x hw u
    · have h1 : Injective S := fun u v h => by
        rw [← planeProj_fderiv_surf x hw u, ← planeProj_fderiv_surf x hw v]
        exact congrArg _ h
      rw [LinearMap.finrank_range_of_inj h1, finrank_prod, finrank_self]
      have h2 := A.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 fun a => ⟨a • v₀, by simp [hv₀]⟩, finrank_top, finrank_self,
        finrank_euclideanSpace_fin] at h2
      omega
  rw [hcomp]
  constructor
  · intro hs h0
    obtain ⟨v, hv⟩ := hs (0, 1)
    obtain ⟨u, hu⟩ := hker.ge (show v ∈ LinearMap.ker A.toLinearMap from congrArg Prod.fst hv)
    have h1 : B v = 1 := congrArg Prod.snd hv
    rw [← hu] at h1
    exact zero_ne_one ((DFunLike.congr_fun h0 u).symm.trans h1)
  · rintro hne ⟨a, b⟩
    obtain ⟨u, hu⟩ : ∃ u, B (S u) ≠ 0 := by
      by_contra! h
      exact hne (ContinuousLinearMap.ext h)
    refine ⟨a • v₀ + ((b - a * B v₀) / B (S u)) • S u, ?_⟩
    simp [hv₀, show A (S u) = 0 from fderiv_toFun_fderiv_surf x hw u, div_mul_cancel₀ _ hu]

/-- At a point where the differentials are independent there is one piece above and one below,
and the point is approached from above. -/
theorem regular_point {g : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hg : ContDiff ℝ ∞ g) (x : G.ZeroSet)
    (hx : Surjective ((fderiv ℝ G.toFun x.1).prod (fderiv ℝ g x.1))) :
    HasOnePiece (g ∘ RegularFunction.incl) x ∧
      HasOnePiece (fun y => -(g ∘ RegularFunction.incl) y) x ∧
      x ∈ closure {y | (g ∘ RegularFunction.incl) x < (g ∘ RegularFunction.incl) y} := by
  set e := planeCoord x
  have hxe := mem_planeCoord_source x
  have hw : e x ∈ e.target := e.map_source hxe
  have hs : surf x (e x) = x.1 := congrArg RegularFunction.incl (e.left_inv hxe)
  have hne : fderiv ℝ (g ∘ surf x) (e x) ≠ 0 :=
    (surjective_prod_iff x hw ((hg.differentiable (by simp)) _)).1 (by rwa [hs])
  have hF : ContDiffAt ℝ 2 (g ∘ surf x) (e x) :=
    ((hg.comp_contDiffOn (contDiffOn_surf x)).contDiffAt (e.open_target.mem_nhds hw)).of_le
      (WithTop.coe_le_coe.2 le_top)
  refine ⟨HasOnePiece.of_chart e hxe (hasOnePiece_of_fderiv_ne_zero hF hne),
    HasOnePiece.of_chart e hxe (hasOnePiece_of_fderiv_ne_zero hF.neg ?_), ?_⟩
  · show fderiv ℝ (-(g ∘ surf x)) (e x) ≠ 0
    rw [fderiv_neg]
    exact neg_ne_zero.2 hne
  · by_contra hcl
    have hmax : IsLocalMax (g ∘ RegularFunction.incl) x := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
      exact not_lt.1 fun h => hy (subset_closure h)
    refine hne (IsLocalMax.fderiv_eq_zero ?_)
    show ∀ᶠ v in 𝓝 (e x), (g ∘ RegularFunction.incl) (e.symm v) ≤
      (g ∘ RegularFunction.incl) (e.symm (e x))
    rw [e.left_inv hxe]
    exact (e.tendsto_symm hxe).eventually hmax

/-- A level without critical points has arcs. -/
theorem hasArcs_level {g : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hg : ContDiff ℝ ∞ g) {a : ℝ}
    (hreg : ∀ x : G.ZeroSet, g x.1 = a →
      Surjective ((fderiv ℝ G.toFun x.1).prod (fderiv ℝ g x.1))) :
    HasArcs {x : G.ZeroSet | g x.1 = a} := by
  let F : (EuclideanSpace ℝ (Fin 3)) → ℝ × ℝ := fun p => (G.toFun p, g p - a)
  have hF : ContDiff ℝ ∞ F := G.contDiff.prodMk (hg.sub contDiff_const)
  have harc : HasArcs {p | F p = 0} := by
    refine hasArcs_zeros_of_surjective hF.contMDiff fun p hp => ?_
    rw [mfderiv_eq_fderiv]
    have h := (((G.contDiff.differentiable (by simp)) p).hasFDerivAt.prodMk
      (((hg.differentiable (by simp)) p).hasFDerivAt.sub_const a))
    rw [h.fderiv]
    exact hreg ⟨p, congrArg Prod.fst hp⟩ (sub_eq_zero.1 (congrArg Prod.snd hp))
  exact harc.of_homeomorph
    { toFun := fun p => ⟨⟨p.1, congrArg Prod.fst p.2⟩, sub_eq_zero.1 (congrArg Prod.snd p.2)⟩
      invFun := fun x => ⟨x.1.1, Prod.ext x.1.2 (sub_eq_zero.2 x.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun :=
        Continuous.subtype_mk (RegularFunction.isEmbedding_incl.continuous.comp
          continuous_subtype_val) _ }

end WaldhausenSphere.Sweep
