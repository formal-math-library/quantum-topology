/-
The two-form of the connections on a surface bundle.
-/
import Canon.Lemmas.ChernSimons.Prequantum.SurfaceIntegral
import Canon.Lemmas.ChernSimons.Variations
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Gauge.TrivializationForm
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The two-form on the space of connections

The bracket `⟨a ∧ b⟩` of two variations is horizontal and invariant, so it is the pullback of a
smooth two-form of the surface; twice its integral over a fundamental cycle is the two-form `w`.

## Main results

* `ChernSimons.surfaceForm`, `ChernSimons.surfaceForm_proj`: the two-form of the surface.
* `ChernSimons.exists_atiyahBottForm`: existence, alternating.
* `ChernSimons.IsAtiyahBottForm.apply_eq`: the value through `surfaceForm`.
* `ChernSimons.IsAtiyahBottForm.apply_pullback`: gauge invariance.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A tangent vector of the total space killed by the projection is vertical. -/
theorem SurfaceBundle.exists_eq_mfderiv_orbit (q : P.bundle.E) {u : TangentSpace P.IQ q}
    (hu : mfderiv P.IQ (𝓡 2) P.bundle.proj q u = 0) :
    ∃ ζ : GroupLieAlgebra I G,
      (mfderiv I P.IQ (fun g : G => op g • q) 1 ζ : P.EQ) = (u : P.EQ) := by
  obtain ⟨e, hb, heq, hes, hesymm⟩ := P.isSmooth.exists_trivialization (P.bundle.proj q)
  have hq : q ∈ e.source := e.mem_source.mpr hb
  set τ := (e q).2
  set x := P.bundle.proj q
  have hed : MDifferentiableAt P.IQ ((𝓡 2).prod I) e q :=
    (hes.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have heq' : e q = (x, τ) := Prod.ext (e.proj_toFun q hq) rfl
  have hsd : MDifferentiableAt ((𝓡 2).prod I) P.IQ e.toOpenPartialHomeomorph.symm (x, τ) :=
    (hesymm.contMDiffAt (e.open_target.mem_nhds (heq' ▸ e.map_source hq))).mdifferentiableAt
      (by simp)
  set η : EuclideanSpace ℝ (Fin 2) × E := mfderiv P.IQ ((𝓡 2).prod I) e q u
  have h1 : η.1 = 0 := by
    have h := mfderiv_comp_apply_of_eq
      (g := (Prod.fst : P.surface.carrier × G → P.surface.carrier)) (f := e) q
      mdifferentiableAt_fst hed rfl u
    rw [mfderiv_fst] at h
    have hev : (Prod.fst ∘ e : P.bundle.E → P.surface.carrier) =ᶠ[𝓝 q] P.bundle.proj :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hq) fun r hr => e.proj_toFun r hr
    rw [hev.mfderiv_eq] at h
    exact h.symm.trans hu
  have h2 : (u : P.EQ) = mfderiv ((𝓡 2).prod I) P.IQ e.toOpenPartialHomeomorph.symm (x, τ) η := by
    have h := mfderiv_comp_apply_of_eq
      (g := (e.toOpenPartialHomeomorph.symm : P.surface.carrier × G → P.bundle.E)) (f := e) q
      (heq' ▸ hsd) hed rfl u
    have hev : (e.toOpenPartialHomeomorph.symm ∘ e : P.bundle.E → P.bundle.E) =ᶠ[𝓝 q] id :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hq) fun r hr =>
        e.toOpenPartialHomeomorph.left_inv hr
    rw [hev.mfderiv_eq, mfderiv_id, heq'] at h
    exact h
  have h3 : (fun g : G => e.toOpenPartialHomeomorph.symm (x, g)) =
      (fun h : G => op h • q) ∘ fun g : G => τ⁻¹ * g := by
    funext g
    have hm : op (τ⁻¹ * g) • q ∈ e.source :=
      e.mem_source.mpr (by rw [P.bundle.proj_smul]; exact hb)
    have : e (op (τ⁻¹ * g) • q) = (x, g) := Prod.ext
      ((e.proj_toFun _ hm).trans (P.bundle.proj_smul _ _))
      ((heq q hq _).trans (mul_inv_cancel_left τ g))
    rw [← this]
    exact e.toOpenPartialHomeomorph.left_inv hm
  refine ⟨mfderiv I I (fun g : G => τ⁻¹ * g) τ η.2, ?_⟩
  have h4 := mfderiv_comp_apply_of_eq
    (g := (e.toOpenPartialHomeomorph.symm : P.surface.carrier × G → P.bundle.E))
    (f := fun g : G => (x, g)) τ hsd (mdifferentiableAt_const.prodMk mdifferentiableAt_id) rfl η.2
  have h5 := mfderiv_comp_apply_of_eq (g := fun h : G => op h • q)
    (f := fun g : G => τ⁻¹ * g) τ
    ((P.isSmooth.contMDiff_smul.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) (inv_mul_cancel τ) η.2
  rw [show (e.toOpenPartialHomeomorph.symm ∘ fun g : G => (x, g)) =
    (fun h : G => op h • q) ∘ fun g : G => τ⁻¹ * g from h3] at h4
  erw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
    at h4
  refine h5.symm.trans (h4.trans ?_)
  rw [h2]
  refine congrArg (fun z : EuclideanSpace ℝ (Fin 2) × E =>
    (mfderiv ((𝓡 2).prod I) P.IQ e.toOpenPartialHomeomorph.symm (x, τ) z : P.EQ)) ?_
  exact Prod.ext h1.symm rfl

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A variation at translated points on tangent vectors with the same projection. -/
theorem SurfaceBundle.variation_apply_congr (a : P.Variation) (q : P.bundle.E) (g : G)
    (u : TangentSpace P.IQ q) (u' : TangentSpace P.IQ (op g • q))
    (h : (mfderiv P.IQ (𝓡 2) P.bundle.proj q u : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv P.IQ (𝓡 2) P.bundle.proj (op g • q) u' : EuclideanSpace ℝ (Fin 2))) :
    a.1 (op g • q) u' = LieGroup.adjoint I G g⁻¹ (a.1 q u) := by
  set w := mfderiv P.IQ P.IQ (fun r : P.bundle.E => op g • r) q u
  have hw := mfderiv_comp_apply_of_eq (g := P.bundle.proj)
    (f := fun r : P.bundle.E => op g • r) q
    (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
    ((P.isSmooth.contMDiff_smul.comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)) rfl u
  rw [show (P.bundle.proj ∘ fun r : P.bundle.E => op g • r) = P.bundle.proj from
    funext fun r => P.bundle.proj_smul _ _] at hw
  have h0 : mfderiv P.IQ (𝓡 2) P.bundle.proj (op g • q) (u' - w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact h.symm.trans hw
  obtain ⟨ζ, hζ⟩ := SurfaceBundle.exists_eq_mfderiv_orbit (op g • q) h0
  have h1 : a.1 (op g • q) (u' - w) = 0 :=
    (congrArg (fun z : P.EQ => a.1 (op g • q) z) hζ.symm).trans
      (SurfaceBundle.variation_vertical a _ ζ)
  rw [map_sub, sub_eq_zero] at h1
  exact h1.trans (SurfaceBundle.variation_equivariant a g q u)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- An invariant quadratic form is symmetric. -/
theorem invariantForm_comm (pol : LieGroup.invariantForms I G 2) (X Y : GroupLieAlgebra I G) :
    pol.1 ![X, Y] = pol.1 ![Y, X] := by
  rw [← pol.2.1 (Equiv.swap 0 1) ![X, Y]]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- An invariant quadratic form is additive in its first argument. -/
theorem invariantForm_add (pol : LieGroup.invariantForms I G 2) (X X' Y : GroupLieAlgebra I G) :
    pol.1 ![X + X', Y] = pol.1 ![X, Y] + pol.1 ![X', Y] :=
  pol.1.cons_add ![Y] X X'

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- An invariant quadratic form is homogeneous in its first argument. -/
theorem invariantForm_smul (pol : LieGroup.invariantForms I G 2) (c : ℝ)
    (X Y : GroupLieAlgebra I G) : pol.1 ![c • X, Y] = c • pol.1 ![X, Y] :=
  pol.1.cons_smul ![Y] c X

/-- An invariant quadratic form as a linear map of two variables. -/
def invariantBilinear (pol : LieGroup.invariantForms I G 2) :
    GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => pol.1 ![X, Y]) (invariantForm_add pol) (invariantForm_smul pol)
    (fun X Y Y' => by
      simp only [invariantForm_comm pol X]
      exact invariantForm_add pol Y Y' X)
    (fun c X Y => by
      simp only [invariantForm_comm pol X]
      exact invariantForm_smul pol c Y X)

/-- The symmetric bilinear form of an invariant quadratic form, on the model space. -/
def invariantPairing (pol : LieGroup.invariantForms I G 2) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap (show E →ₗ[ℝ] E →ₗ[ℝ] ℝ from invariantBilinear pol)

omit [IsTopologicalGroup G] in
/-- The value of the bilinear form. -/
theorem invariantPairing_apply (pol : LieGroup.invariantForms I G 2)
    (X Y : GroupLieAlgebra I G) : invariantPairing pol X Y = pol.1 ![X, Y] :=
  rfl

omit [IsTopologicalGroup G] in
/-- The bilinear form is symmetric. -/
theorem invariantPairing_comm (pol : LieGroup.invariantForms I G 2)
    (X Y : GroupLieAlgebra I G) : invariantPairing pol X Y = invariantPairing pol Y X :=
  invariantForm_comm pol X Y

omit [IsTopologicalGroup G] in
/-- The bilinear form is invariant under the adjoint action. -/
theorem invariantPairing_adjoint (pol : LieGroup.invariantForms I G 2) (g : G)
    (X Y : GroupLieAlgebra I G) :
    invariantPairing pol (LieGroup.adjoint I G g X) (LieGroup.adjoint I G g Y) =
      invariantPairing pol X Y := by
  rw [invariantPairing_apply, invariantPairing_apply, ← pol.2.2 g ![X, Y]]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A variation as a one-form of the total space. -/
def variationForm (a : P.Variation) (q : P.bundle.E) : TangentSpace P.IQ q [⋀^Fin 1]→L[ℝ] E :=
  show P.EQ [⋀^Fin 1]→L[ℝ] E from
    ContinuousAlternatingMap.ofSubsingleton ℝ P.EQ E (0 : Fin 1)
      (show P.EQ →L[ℝ] E from a.1 q)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The one-form of a variation is smooth. -/
theorem isSmoothForm_variationForm (a : P.Variation) :
    Manifold.IsSmoothForm P.IQ (variationForm a) := by
  intro x₀ z hz
  set e := extChartAt P.IQ x₀
  have hsu : UniqueDiffOn ℝ e.target := uniqueDiffOn_extChartAt_target x₀
  have htm : ContMDiffOn 𝓘(ℝ, P.EQ).tangent P.IQ.tangent ∞
      (tangentMapWithin 𝓘(ℝ, P.EQ) P.IQ e.symm e.target) (TotalSpace.proj ⁻¹' e.target) :=
    (contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      (uniqueMDiffOn_iff_uniqueDiffOn.2 hsu)
  have hmk : ContMDiff 𝓘(ℝ, P.EQ × P.EQ) 𝓘(ℝ, P.EQ).tangent ∞
      (fun w : P.EQ × P.EQ => (⟨w.1, w.2⟩ : TangentBundle 𝓘(ℝ, P.EQ) P.EQ)) :=
    Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, P.EQ)) (M := P.EQ) (fun _ _ ↦ rfl)
      contDiff_fst.contMDiff contDiff_snd.contMDiff
  set F : P.EQ → P.EQ → E := fun y v => @id E (a.1 (e.symm y)
    (mfderivWithin 𝓘(ℝ, P.EQ) P.IQ e.symm e.target y v)) with hF
  have hG : ContDiffOn ℝ ∞ (fun w : P.EQ × P.EQ => F w.1 w.2) (e.target ×ˢ univ) :=
    contMDiffOn_iff_contDiffOn.1 ((SurfaceBundle.variation_contMDiff a).comp_contMDiffOn
      (htm.comp hmk.contMDiffOn fun w hw => hw.1))
  have h1 : ContDiffWithinAt ℝ ∞ (fun y : P.EQ => fderivWithin ℝ (F y) univ 0) e.target z :=
    ContDiffWithinAt.fderivWithin (n := ∞) (m := ∞) (f := F) (g := fun _ : P.EQ => (0 : P.EQ))
      (t := univ) (hG (z, 0) ⟨hz, mem_univ _⟩) contDiffWithinAt_const uniqueDiffOn_univ
      (by simp) hz fun _ _ => mem_univ _
  have h2 : ∀ y ∈ e.target, Manifold.formInChartB P.IQ x₀ (variationForm a) y =
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := P.EQ) (F := E) (0 : Fin 1)
        (fderivWithin ℝ (F y) univ 0) := by
    intro y hy
    have e1 : mfderivWithin 𝓘(ℝ, P.EQ) P.IQ e.symm e.target y =
        tangentCoordChange P.IQ x₀ (e.symm y) (e.symm y) := by
      rw [mfderivWithin_congr_set (extChartAt_target_eventuallyEq_of_mem hy)]
      have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := P.IQ)
        (x₀ := x₀) (x := e.symm y) (by rw [← extChartAt_source (I := P.IQ)]; exact e.map_target hy)
      rwa [e.right_inv hy] at h
    have e2 : fderivWithin ℝ (F y) univ 0 = (show P.EQ →L[ℝ] E from a.1 (e.symm y)) ∘L
        (show P.EQ →L[ℝ] P.EQ from tangentCoordChange P.IQ x₀ (e.symm y) (e.symm y)) := by
      rw [fderivWithin_univ, hF]
      simp only [e1]
      exact ContinuousLinearMap.fderiv (𝕜 := ℝ) ((show P.EQ →L[ℝ] E from a.1 (e.symm y)) ∘L
        (show P.EQ →L[ℝ] P.EQ from tangentCoordChange P.IQ x₀ (e.symm y) (e.symm y)))
    rw [e2]
    rfl
  exact (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := P.EQ) (F := E)
    (0 : Fin 1)).contDiff.comp_contDiffWithinAt h1).congr h2 (h2 z hz))

/-- The bracket `⟨a ∧ b⟩` of two variations on the total space. -/
def bracketForm (pol : LieGroup.invariantForms I G 2) (a b : P.Variation) :
    (q : P.bundle.E) → TangentSpace P.IQ q [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.wedgeOne P.IQ (invariantPairing pol) (variationForm a) (variationForm b)

omit [IsTopologicalGroup G] in
/-- The value of the bracket. -/
theorem bracketForm_apply (pol : LieGroup.invariantForms I G 2) (a b : P.Variation)
    (q : P.bundle.E) (u v : TangentSpace P.IQ q) :
    bracketForm pol a b q ![u, v] = invariantPairing pol (a.1 q u) (b.1 q v) -
      invariantPairing pol (a.1 q v) (b.1 q u) :=
  Manifold.wedgeOne_apply_one (invariantPairing pol) (variationForm a) (variationForm b) q u v

omit [IsTopologicalGroup G] in
/-- The bracket is horizontal and invariant. -/
theorem bracketForm_congr (pol : LieGroup.invariantForms I G 2) (a b : P.Variation)
    {q q' : P.bundle.E} (hq : P.bundle.proj q = P.bundle.proj q') {u v : TangentSpace P.IQ q}
    {u' v' : TangentSpace P.IQ q'}
    (hu : (mfderiv P.IQ (𝓡 2) P.bundle.proj q u : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv P.IQ (𝓡 2) P.bundle.proj q' u' : EuclideanSpace ℝ (Fin 2)))
    (hv : (mfderiv P.IQ (𝓡 2) P.bundle.proj q v : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv P.IQ (𝓡 2) P.bundle.proj q' v' : EuclideanSpace ℝ (Fin 2))) :
    bracketForm pol a b q' ![u', v'] = bracketForm pol a b q ![u, v] := by
  obtain ⟨g, rfl⟩ := P.bundle.exists_smul_eq hq
  rw [bracketForm_apply, bracketForm_apply, SurfaceBundle.variation_apply_congr a q g u u' hu,
    SurfaceBundle.variation_apply_congr b q g v v' hv,
    SurfaceBundle.variation_apply_congr a q g v v' hv,
    SurfaceBundle.variation_apply_congr b q g u u' hu, invariantPairing_adjoint,
    invariantPairing_adjoint]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsTopologicalGroup G] in
/-- The bundle has a section near each point of the surface. -/
theorem exists_sectionNear (P : SurfaceBundle I G) (x : P.surface.carrier) :
    ∃ (U : Set P.surface.carrier) (s : P.surface.carrier → P.bundle.E), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (𝓡 2) P.IQ ∞ s U ∧ ∀ y ∈ U, P.bundle.proj (s y) = y := by
  obtain ⟨q, rfl⟩ := P.bundle.surjective_proj x
  obtain ⟨U, s, hU, hx, hs, -, hsU⟩ := P.isSmooth.exists_section q
  exact ⟨U, s, hU, hx, hs, hsU⟩

/-- The two-form of the surface that pulls back to the bracket. -/
def surfaceForm (pol : LieGroup.invariantForms I G 2) (a b : P.Variation)
    (x : P.surface.carrier) : TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 2) P.IQ (exists_sectionNear P x).choose_spec.choose (bracketForm pol a b) x

omit [IsTopologicalGroup G] in
/-- The two-form of the surface pulls back to the bracket. -/
theorem surfaceForm_proj (pol : LieGroup.invariantForms I G 2) (a b : P.Variation)
    (q : P.bundle.E) (u v : TangentSpace P.IQ q) :
    surfaceForm pol a b (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
      mfderiv P.IQ (𝓡 2) P.bundle.proj q v] = bracketForm pol a b q ![u, v] := by
  set x := P.bundle.proj q
  obtain ⟨hU, hx, hs, hsU⟩ := (exists_sectionNear P x).choose_spec.choose_spec
  set U := (exists_sectionNear P x).choose
  set s := (exists_sectionNear P x).choose_spec.choose with hsdef
  have hd : ∀ w : TangentSpace (𝓡 2) x,
      (mfderiv P.IQ (𝓡 2) P.bundle.proj (s x) (mfderiv (𝓡 2) P.IQ s x w) :
        EuclideanSpace ℝ (Fin 2)) = (w : EuclideanSpace ℝ (Fin 2)) := fun w => by
    have h := mfderiv_comp_apply_of_eq (g := P.bundle.proj) (f := s) x
      (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
      ((hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) rfl w
    have hev : (P.bundle.proj ∘ s) =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hsU
    rw [hev.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  rw [surfaceForm, Manifold.pullback_apply, ← hsdef]
  rw [show (fun i => mfderiv (𝓡 2) P.IQ s x
      (![mfderiv P.IQ (𝓡 2) P.bundle.proj q u, mfderiv P.IQ (𝓡 2) P.bundle.proj q v] i)) =
    ![mfderiv (𝓡 2) P.IQ s x (mfderiv P.IQ (𝓡 2) P.bundle.proj q u),
      mfderiv (𝓡 2) P.IQ s x (mfderiv P.IQ (𝓡 2) P.bundle.proj q v)] from
    funext fun i => by fin_cases i <;> rfl]
  exact bracketForm_congr pol a b (hsU x hx).symm (hd _).symm (hd _).symm

omit [IsTopologicalGroup G] in
/-- On the domain of a section the two-form of the surface is the pullback of the bracket. -/
theorem surfaceForm_eq_pullback (pol : LieGroup.invariantForms I G 2) (a b : P.Variation)
    {U : Set P.surface.carrier} {s : P.surface.carrier → P.bundle.E} (hU : IsOpen U)
    (hs : ContMDiffOn (𝓡 2) P.IQ ∞ s U) (hsU : ∀ y ∈ U, P.bundle.proj (s y) = y)
    {x : P.surface.carrier} (hx : x ∈ U) :
    surfaceForm pol a b x = Manifold.pullback (𝓡 2) P.IQ s (bracketForm pol a b) x := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  have h := surfaceForm_proj pol a b (s x) (mfderiv (𝓡 2) P.IQ s x (w 0))
    (mfderiv (𝓡 2) P.IQ s x (w 1))
  have hd : ∀ z : TangentSpace (𝓡 2) x,
      (mfderiv P.IQ (𝓡 2) P.bundle.proj (s x) (mfderiv (𝓡 2) P.IQ s x z) :
        EuclideanSpace ℝ (Fin 2)) = (z : EuclideanSpace ℝ (Fin 2)) := fun z => by
    have h := mfderiv_comp_apply_of_eq (g := P.bundle.proj) (f := s) x
      (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
      ((hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) rfl z
    have hev : (P.bundle.proj ∘ s) =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hsU
    rw [hev.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  rw [Manifold.pullback_apply,
    show (fun i => mfderiv (𝓡 2) P.IQ s x (w i)) =
      ![mfderiv (𝓡 2) P.IQ s x (w 0), mfderiv (𝓡 2) P.IQ s x (w 1)] from
    funext fun i => by fin_cases i <;> rfl, ← h]
  refine (congrArg (show EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ from surfaceForm pol a b x)
    (funext fun i => ?_)).trans
    (Manifold.form_apply_congr_point (surfaceForm pol a b) (hsU x hx).symm _)
  fin_cases i
  · exact (hd (w 0)).symm
  · exact (hd (w 1)).symm

omit [IsTopologicalGroup G] in
/-- The two-form of the surface is smooth. -/
theorem isSmoothForm_surfaceForm (pol : LieGroup.invariantForms I G 2) (a b : P.Variation) :
    Manifold.IsSmoothForm (𝓡 2) (surfaceForm pol a b) := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  obtain ⟨U, s, hU, hx, hs, hsU⟩ := exists_sectionNear P x
  have hα : Manifold.IsSmoothForm P.IQ (bracketForm pol a b) :=
    (isSmoothForm_variationForm a).wedgeOne _ (isSmoothForm_variationForm b)
  have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 2)
    (η := surfaceForm pol a b) (η' := Manifold.pullback (𝓡 2) P.IQ s (bracketForm pol a b)) x
    (mem_extChartAt_target x)
    (by
      rw [extChartAt_to_inv]
      filter_upwards [hU.mem_nhds hx] with y hy using surfaceForm_eq_pullback pol a b hU hs hsU hy)
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
    (heq.self_of_nhdsWithin (mem_range_self _))
  exact Manifold.contDiffWithinAt_formInChart_pullback
    ((hU.eventually_mem hx).mono fun y hy => hs.contMDiffAt (hU.mem_nhds hy))
    (hα.contDiffWithinAt (s x))

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsTopologicalGroup G] in
/-- A two-form of the surface is determined by its pullback to the total space. -/
theorem surfaceForm_ext [LieGroup I ∞ G]
    {β β' : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
      β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
        mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
      β' (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
        mfderiv P.IQ (𝓡 2) P.bundle.proj q v]) : β = β' := by
  funext x
  obtain ⟨q, rfl⟩ := P.bundle.surjective_proj x
  ext z
  obtain ⟨u, hu⟩ := P.isSmooth.surjective_mfderiv_proj q (z 0)
  obtain ⟨v, hv⟩ := P.isSmooth.surjective_mfderiv_proj q (z 1)
  have e : z = ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u, mfderiv P.IQ (𝓡 2) P.bundle.proj q v] := by
    funext i
    fin_cases i
    · exact hu.symm
    · exact hv.symm
  rw [e]
  exact h q u v

omit [IsTopologicalGroup G] in
/-- **Existence of the two-form.** -/
theorem exists_atiyahBottForm (P : SurfaceBundle I G) (pol : LieGroup.invariantForms I G 2) :
    ∃ w, IsAtiyahBottForm P pol (-w) ∧ ∀ a, w a a = 0 := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  have hadd : ∀ a a' b : P.Variation,
      surfaceForm pol (a + a') b = surfaceForm pol a b + surfaceForm pol a' b := fun a a' b =>
    surfaceForm_ext fun q u v => by
      show _ = surfaceForm pol a b _ _ + surfaceForm pol a' b _ _
      simp only [surfaceForm_proj, bracketForm_apply]
      show invariantPairing pol (a.1 q u + a'.1 q u) (b.1 q v) -
        invariantPairing pol (a.1 q v + a'.1 q v) (b.1 q u) = _
      simp only [invariantPairing_apply, invariantForm_add]
      ring
  have hsmul : ∀ (c : ℝ) (a b : P.Variation),
      surfaceForm pol (c • a) b = c • surfaceForm pol a b := fun c a b =>
    surfaceForm_ext fun q u v => by
      show _ = c * surfaceForm pol a b _ _
      simp only [surfaceForm_proj, bracketForm_apply]
      show invariantPairing pol (c • a.1 q u) (b.1 q v) -
        invariantPairing pol (c • a.1 q v) (b.1 q u) = _
      simp only [invariantPairing_apply, invariantForm_smul, smul_eq_mul]
      ring
  have hswap : ∀ a b : P.Variation, surfaceForm pol a b = (-1 : ℝ) • surfaceForm pol b a :=
    fun a b => surfaceForm_ext fun q u v => by
      show _ = (-1) * surfaceForm pol b a _ _
      simp only [surfaceForm_proj, bracketForm_apply,
        invariantPairing_comm pol (a.1 q u), invariantPairing_comm pol (a.1 q v)]
      ring
  set W : P.Variation → P.Variation → ℝ := fun a b =>
    2 * Manifold.chainIntegral (𝓡 2) (surfaceForm pol a b) y.chain with hW
  have hWadd : ∀ a a' b, W (a + a') b = W a b + W a' b := fun a a' b => by
    simp only [hW, hadd, Manifold.chainIntegral_add (isSmoothForm_surfaceForm pol a b)
      (isSmoothForm_surfaceForm pol a' b), mul_add]
  have hWsmul : ∀ (c : ℝ) a b, W (c • a) b = c * W a b := fun c a b => by
    simp only [hW, hsmul, Manifold.chainIntegral_const_smul]
    ring
  have hWswap : ∀ a b, W a b = -W b a := fun a b => by
    simp only [hW, hswap a b, Manifold.chainIntegral_const_smul]
    ring
  refine ⟨LinearMap.mk₂ ℝ W hWadd hWsmul
    (fun a b b' => by rw [hWswap a, hWadd, hWswap a, hWswap a b']; ring)
    (fun c a b => by
      show W a (c • b) = c * W a b
      rw [hWswap a, hWsmul, hWswap a]; ring), fun a b => ?_, fun a => ?_⟩
  · refine ⟨surfaceForm pol a b, isSmoothForm_surfaceForm pol a b, fun q u v => ?_, fun y' => ?_⟩
    · exact (surfaceForm_proj pol a b q u v).trans (bracketForm_apply pol a b q u v)
    · show -(W a b) = _
      rw [hW]
      exact congrArg (-(2 * ·)) (y.chainIntegral_eq (isSmoothForm_surfaceForm pol a b) y')
  · show W a a = 0
    linarith [hWswap a a]

variable {pol : LieGroup.invariantForms I G 2} {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

omit [IsTopologicalGroup G] in
/-- The value of the two-form. -/
theorem IsAtiyahBottForm.apply_eq (hw : IsAtiyahBottForm P pol (-w)) (a b : P.Variation)
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) :
    w a b = 2 * Manifold.chainIntegral (𝓡 2) (surfaceForm pol a b) y.chain := by
  obtain ⟨β, -, hβ, hy⟩ := hw a b
  rw [show w a b = _ from neg_injective (hy y),
      surfaceForm_ext (β := β) (β' := surfaceForm pol a b) fun q u v => (hβ q u v).trans
    ((bracketForm_apply pol a b q u v).symm.trans (surfaceForm_proj pol a b q u v).symm)]

omit [IsTopologicalGroup G] in
/-- The two-form is unique. -/
theorem IsAtiyahBottForm.unique {w' : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm P pol (-w)) (hw' : IsAtiyahBottForm P pol (-w')) : w = w' := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  exact LinearMap.ext₂ fun a b => by rw [hw.apply_eq a b y, hw'.apply_eq a b y]

omit [IsTopologicalGroup G] in
/-- The two-form is invariant under gauge transformations. -/
theorem IsAtiyahBottForm.apply_pullback (hw : IsAtiyahBottForm P pol (-w)) (φ : P.Gauge)
    {a b a' b' : P.Variation} (ha : a'.1 = φ.pullback I a.1) (hb : b'.1 = φ.pullback I b.1) :
    w a' b' = w a b := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  rw [hw.apply_eq a' b' y, hw.apply_eq a b y,
    surfaceForm_ext (β := surfaceForm pol a' b') (β' := surfaceForm pol a b) fun q u v => ?_]
  have hd : ∀ u : TangentSpace P.IQ q,
      (mfderiv P.IQ (𝓡 2) P.bundle.proj q u : EuclideanSpace ℝ (Fin 2)) =
        (mfderiv P.IQ (𝓡 2) P.bundle.proj (φ.toDiffeomorph q)
          (mfderiv P.IQ P.IQ φ.toDiffeomorph q u) : EuclideanSpace ℝ (Fin 2)) := fun u => by
    have h := mfderiv_comp_apply_of_eq (g := P.bundle.proj)
      (f := (φ.toDiffeomorph : P.bundle.E → P.bundle.E)) q
      (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
      (φ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)) rfl u
    rwa [show (P.bundle.proj ∘ φ.toDiffeomorph) = P.bundle.proj from funext φ.proj_apply] at h
  rw [surfaceForm_proj, surfaceForm_proj, bracketForm_apply, ha, hb]
  exact (bracketForm_apply pol a b (φ.toDiffeomorph q) _ _).symm.trans
    (bracketForm_congr pol a b (φ.proj_apply q).symm (hd u) (hd v))

end ChernSimons
