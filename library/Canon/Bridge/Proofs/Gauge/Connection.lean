/-
Connections in the two parts of the library.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Gauge.ChernSimons.Form
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Pullback

/-!
# Connections in the two parts of the library

A `Gauge.Connection` for `SU(n)` on a manifold in any universe and a matrix of one-forms of the
other part of the library on a diffeomorphic copy of the lowest universe determine each other.  The curvature
and the Chern–Simons form of the first, at the images of coordinate vectors under a parametrising
map, are the curvature and the density that the other part of the library computes from the pulled back form.

## Main results

* `Gauge.Connection.extDeriv_eq_of_pullback`, `Gauge.Connection.curvature_eq_of_pullback`,
  `Gauge.Connection.csForm_eq_density`: the pointwise comparison.
* `Gauge.exists_connection_of_other`, `Gauge.exists_other_of_connection`: the correspondence.
* `Gauge.Connection.isFlat_iff_other`: flat connections correspond.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology
open Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A connection pulled back along a map from a vector space is smooth near the points near which
the map is. -/
theorem Connection.contDiffAt_pullback (B : Connection I M G) {g : V → M} {t : V}
    (hg : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ, V) I ∞ g z) :
    ContDiffAt ℝ ∞
      (fun z => (show V [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ from
        Manifold.pullback 𝓘(ℝ, V) I g B.toFun z)) t := by
  have h := Manifold.contDiffWithinAt_formInChart_pullback hg (B.smooth'.contDiffWithinAt (g t))
  rw [Manifold.formInChart_modelSpace] at h
  simp only [modelWithCornersSelf_coe_symm, id_eq, modelWithCornersSelf_coe, range_id,
    extChartAt_self_apply] at h
  exact h

/-- The exterior derivative of a connection on the images of two vectors under a map from a vector
space, from the directional derivatives of the pulled back form. -/
theorem Connection.extDeriv_eq_of_pullback (B : Connection I M G) {g : V → M} {t : V}
    (hg : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ, V) I ∞ g z) {a : V → V → Matrix (Fin n) (Fin n) ℂ}
    (ha : ∀ᶠ z in 𝓝 t, ∀ v, a z v = B (g z) ![mfderiv 𝓘(ℝ, V) I g z v]) (u w : V) :
    Manifold.extDeriv I B.toFun (g t)
        ![mfderiv 𝓘(ℝ, V) I g t u, mfderiv 𝓘(ℝ, V) I g t w] =
      Canon.directionalDerivative a t u w - Canon.directionalDerivative a t w u := by
  set β : V → V [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    fun z => Manifold.pullback 𝓘(ℝ, V) I g B.toFun z with hβ
  have hd : DifferentiableAt ℝ β t := (B.contDiffAt_pullback hg).differentiableAt (by simp)
  have h1 := Manifold.extDeriv_pullback_apply (I := 𝓘(ℝ, V)) (I' := I) hg
    (B.smooth'.differentiableWithinAt (g t))
  have h2 : Manifold.extDeriv 𝓘(ℝ, V) β t ![u, w] =
      Manifold.extDeriv I B.toFun (g t)
        ![mfderiv 𝓘(ℝ, V) I g t u, mfderiv 𝓘(ℝ, V) I g t w] := by
    refine (congrArg (fun ζ : V [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ => ζ ![u, w]) h1).trans ?_
    refine (Manifold.pullback_apply g (Manifold.extDeriv I B.toFun) t _).trans (congrArg _ ?_)
    funext k
    fin_cases k <;> rfl
  rw [← h2, Manifold.extDeriv_oneForm_apply hd]
  have key : ∀ p q : V, fderiv ℝ (fun z => β z ![p]) t q =
      Canon.directionalDerivative a t q p := by
    intro p q
    ext i j
    have hap : (fun z => a z p i j) =ᶠ[𝓝 t] fun z => β z ![p] i j := by
      filter_upwards [ha] with z hz
      rw [hz p]
      refine congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) ?_
      refine (congrArg _ ?_).trans (Manifold.pullback_apply g B.toFun z _).symm
      funext k
      fin_cases k
      rfl
    let ev : (V [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      ContinuousAlternatingMap.apply ℝ V (Matrix (Fin n) (Fin n) ℂ) ![p]
    have hp : HasFDerivAt (fun z => β z ![p]) (ev.comp (fderiv ℝ β t)) t :=
      (ev.hasFDerivAt (x := β t)).comp t hd.hasFDerivAt
    let entry : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    have hpe : HasFDerivAt (fun z => β z ![p] i j) (entry.comp (ev.comp (fderiv ℝ β t))) t :=
      entry.hasFDerivAt.comp t hp
    rw [Canon.directionalDerivative, Matrix.of_apply, hap.fderiv_eq, hpe.fderiv, hp.fderiv]
    rfl
  rw [key, key]

/-- The curvature of a connection on the images of two vectors is the curvature of the pulled back
form. -/
theorem Connection.curvature_eq_of_pullback (B : Connection I M G) {g : V → M} {t : V}
    (hg : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ, V) I ∞ g z) {a : V → V → Matrix (Fin n) (Fin n) ℂ}
    (ha : ∀ᶠ z in 𝓝 t, ∀ v, a z v = B (g z) ![mfderiv 𝓘(ℝ, V) I g z v]) (u w : V) :
    B.curvature (g t) ![mfderiv 𝓘(ℝ, V) I g t u, mfderiv 𝓘(ℝ, V) I g t w] =
      Canon.curvature a t u w := by
  rw [Connection.curvature, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    B.extDeriv_eq_of_pullback hg ha, Manifold.wedgeOne_apply_one, Canon.curvature,
    ha.self_of_nhds u, ha.self_of_nhds w]
  rfl

/-- The real Chern–Simons form of a connection on the images of the coordinate vectors is the
density of the pulled back form. -/
theorem Connection.csForm_eq_density (B : Connection I M G) {g : (Fin 3 → ℝ) → M}
    {t : Fin 3 → ℝ} (hg : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) I ∞ g z)
    {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (ha : ∀ᶠ z in 𝓝 t, ∀ v, a z v = B (g z) ![mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g z v]) :
    B.csForm (2 / 3) (g t)
        (fun k => mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g t (Canon.coordinateVector k)) =
      Canon.chernSimonsDensity a t := by
  rw [eq_vecCons_three fun k => mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g t (Canon.coordinateVector k),
    Connection.csForm_apply]
  simp only [B.extDeriv_eq_of_pullback hg ha, ← ha.self_of_nhds, reTrace_apply]
  rw [Canon.chernSimonsDensity, Canon.ChernSimonsForm.alternation_apply fun p q r =>
    (Matrix.trace (a t (Canon.coordinateVector p) * Canon.directionalDerivative a t
        (Canon.coordinateVector q) (Canon.coordinateVector r) +
      (2 / 3 : ℂ) • (a t (Canon.coordinateVector p) * a t (Canon.coordinateVector q) *
        a t (Canon.coordinateVector r)))).re]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, mul_sub,
    Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]
  have hcyc : ∀ X Y Z : Matrix (Fin n) (Fin n) ℂ,
      (Matrix.trace (X * Y * Z)).re = (Matrix.trace (Z * X * Y)).re := fun X Y Z => by
    rw [Matrix.trace_mul_cycle]
  set p := a t (Canon.coordinateVector 0)
  set q := a t (Canon.coordinateVector 1)
  set r := a t (Canon.coordinateVector 2)
  simp only [← mul_assoc]
  rw [hcyc q r p, hcyc r p q, hcyc q r p, hcyc q p r, hcyc r q p]
  ring

end Pointwise

section Correspondence

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  (Ψ : M ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ N)

omit [IsManifold (𝓡 d) ∞ N] in
/-- Matching forms pull back to the same form along matching maps. -/
theorem Connection.pullback_eq_of_other {B : Connection (𝓡 d) M (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    {A : Canon.MatrixOneForm (𝓡 d) N n}
    (hAB : ∀ x v, B x ![v] = A (Ψ x) (mfderiv (𝓡 d) (𝓡 d) Ψ x v))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → N} {z : V}
    (hg : MDifferentiableAt 𝓘(ℝ, V) (𝓡 d) g z) (v : V) :
    A.pullback g z v = B (Ψ.symm (g z)) ![mfderiv 𝓘(ℝ, V) (𝓡 d) (Ψ.symm ∘ g) z v] := by
  have hs : MDifferentiableAt (𝓡 d) (𝓡 d) Ψ.symm (g z) := Ψ.symm.mdifferentiable (by simp) _
  have hd : MDifferentiableAt (𝓡 d) (𝓡 d) Ψ (Ψ.symm (g z)) := Ψ.mdifferentiable (by simp) _
  have hid : Ψ ∘ Ψ.symm ∘ g = g := funext fun y => Ψ.apply_symm_apply _
  have h1 := mfderiv_comp z hd (hs.comp z hg)
  rw [hid] at h1
  rw [hAB]
  show A (g z) (mfderiv 𝓘(ℝ, V) (𝓡 d) g z v) = _
  rw [h1, Ψ.apply_symm_apply]
  rfl

/-- A matrix of one-forms of the other part of the library gives a connection on a diffeomorphic copy. -/
theorem exists_connection_of_other {A : Canon.MatrixOneForm (𝓡 d) N n}
    (hA : Canon.IsSUConnection A) :
    ∃ B : Connection (𝓡 d) M (Matrix.specialUnitaryGroup (Fin n) ℂ),
      ∀ x v, B x ![v] = A (Ψ x) (mfderiv (𝓡 d) (𝓡 d) Ψ x v) := by
  let L : M → EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun x =>
    LinearMap.toContinuousLinearMap
      ((A (Ψ x)).comp (mfderiv (𝓡 d) (𝓡 d) Ψ x).toLinearMap :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
  refine ⟨⟨fun x => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d))
    (Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1) (L x), fun x₀ => ?_, fun x v => ?_⟩, fun x v => rfl⟩
  · set e := extChartAt (𝓡 d) x₀
    let ψ : EuclideanSpace ℝ (Fin d) → N := Ψ ∘ e.symm
    let l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      fun z => LinearMap.toContinuousLinearMap
        ((A (ψ z)).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ψ z).toLinearMap)
    have hψ : ∀ z ∈ e.target,
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞ ψ z := fun z hz =>
      Ψ.contMDiff.contMDiffAt.comp z ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz))
    have hl : ContDiffOn ℝ ∞ l e.target := by
      refine contDiffOn_clm_apply.2 fun w z hz => ContDiffAt.contDiffWithinAt ?_
      have hmat : ∀ X : Matrix (Fin n) (Fin n) ℂ,
          X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := fun X => by
        conv_lhs => rw [Matrix.matrix_eq_sum_single X]
        simp [Matrix.smul_single]
      refine (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (hA.contDiffOn.contDiffAt_pullback (hψ z hz) w i j).smul_const
          (Matrix.single i j (1 : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y => hmat _)
    refine (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
      (F := Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)).toContinuousLinearEquiv :
      (EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin n) (Fin n) ℂ) →L[ℝ] _).contDiff.comp_contDiffOn
        hl).congr fun z hz => ?_
    refine ContinuousAlternatingMap.ext fun v => ?_
    change A (Ψ (e.symm z)) (mfderiv (𝓡 d) (𝓡 d) Ψ (e.symm z)
      (tangentCoordChange (𝓡 d) x₀ (e.symm z) (e.symm z) (v 0))) = l z (v 0)
    have hd := mfderiv_comp z (Ψ.mdifferentiable (by simp) (e.symm z))
      (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt (by simp))
    show _ = A (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ψ z (v 0))
    rw [show ψ = Ψ ∘ e.symm from rfl, hd]
    refine congrArg _ (congrArg (mfderiv (𝓡 d) (𝓡 d) Ψ (e.symm z)) ?_)
    have h2 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 d)
      (x₀ := x₀) (x := e.symm z) (extChartAt_source (𝓡 d) x₀ ▸ e.map_target hz)
    rw [(𝓡 d).range_eq_univ, mfderivWithin_univ, e.right_inv hz] at h2
    exact (DFunLike.congr_fun h2 (v 0)).symm
  · exact (mem_lieAlgebra_specialUnitaryGroup_iff _).2
      ⟨hA.conjTranspose_eq_neg _ _, hA.trace_eq_zero _ _⟩

/-- A connection gives a matrix of one-forms of the other part of the library on a diffeomorphic copy. -/
theorem exists_other_of_connection
    (B : Connection (𝓡 d) M (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
    ∃ A : Canon.MatrixOneForm (𝓡 d) N n, Canon.IsSUConnection A ∧
      ∀ x v, B x ![v] = A (Ψ x) (mfderiv (𝓡 d) (𝓡 d) Ψ x v) := by
  let A : Canon.MatrixOneForm (𝓡 d) N n := fun y =>
    ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 d) (Ψ.symm y))
      (Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)).symm (B (Ψ.symm y))).toLinearMap.comp
        (mfderiv (𝓡 d) (𝓡 d) Ψ.symm y).toLinearMap
  have happ : ∀ y v, A y v = B (Ψ.symm y) ![mfderiv (𝓡 d) (𝓡 d) Ψ.symm y v] := fun y v => by
    show B (Ψ.symm y) _ = _
    congr 1
    funext k
    fin_cases k
    rfl
  have hmem : ∀ y v, A y v ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin n) ℂ) := fun y v =>
    happ y v ▸ B.mem_lieAlgebra' _ _
  have hAB : ∀ x v, B x ![v] = A (Ψ x) (mfderiv (𝓡 d) (𝓡 d) Ψ x v) := by
    intro x v
    have hid : Ψ.symm ∘ Ψ = id := funext Ψ.symm_apply_apply
    have h1 := mfderiv_comp x (Ψ.symm.mdifferentiable (by simp) (Ψ x))
      (Ψ.mdifferentiable (by simp) x)
    rw [hid, mfderiv_id] at h1
    rw [happ, Ψ.symm_apply_apply]
    exact congrArg (fun w : TangentSpace (𝓡 d) x => B x ![w])
      (DFunLike.congr_fun h1 v)
  refine ⟨A, ⟨fun y v => ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (hmem y v)).1,
    fun y v => ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (hmem y v)).2,
    fun y₀ v i j z hz => ContDiffAt.contDiffWithinAt ?_⟩, hAB⟩
  have hchart : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞
      (extChartAt (𝓡 d) y₀).symm y :=
    mem_of_superset ((isOpen_extChartAt_target y₀).mem_nhds hz) fun y hy =>
      (contMDiffOn_extChartAt_symm y₀).contMDiffAt ((isOpen_extChartAt_target y₀).mem_nhds hy)
  have hg : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞
      (Ψ.symm ∘ (extChartAt (𝓡 d) y₀).symm) y :=
    hchart.mono fun y hy => Ψ.symm.contMDiff.contMDiffAt.comp y hy
  let entry : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  let ev : (EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) →L[ℝ]
      Matrix (Fin n) (Fin n) ℂ :=
    ContinuousAlternatingMap.apply ℝ _ _ ![v]
  refine (((entry.comp ev).contDiff.contDiffAt).comp z
    (B.contDiffAt_pullback hg)).congr_of_eventuallyEq ?_
  filter_upwards [hchart] with y hy
  rw [Connection.pullback_eq_of_other Ψ hAB (hy.mdifferentiableAt (by simp))]
  refine congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) ?_
  refine (congrArg _ ?_).trans
    (Manifold.pullback_apply (Ψ.symm ∘ (extChartAt (𝓡 d) y₀).symm) B.toFun y _).symm
  funext k
  fin_cases k
  rfl

/-- Flat connections correspond. -/
theorem Connection.isFlat_iff_other
    {B : Connection (𝓡 d) M (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    {A : Canon.MatrixOneForm (𝓡 d) N n} (hA : Canon.IsSUConnection A)
    (hAB : ∀ x v, B x ![v] = A (Ψ x) (mfderiv (𝓡 d) (𝓡 d) Ψ x v)) :
    B.IsFlat ↔ Canon.IsFlatConnection A := by
  have key : ∀ (y₀ : N) {z : EuclideanSpace ℝ (Fin d)}, z ∈ (extChartAt (𝓡 d) y₀).target →
      ∀ u w, B.curvature (Ψ.symm ((extChartAt (𝓡 d) y₀).symm z))
          ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d)
              (Ψ.symm ∘ (extChartAt (𝓡 d) y₀).symm) z u,
            mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d)
              (Ψ.symm ∘ (extChartAt (𝓡 d) y₀).symm) z w] =
        Canon.curvature (A.pullback (extChartAt (𝓡 d) y₀).symm) z u w := by
    intro y₀ z hz u w
    have hchart : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞
        (extChartAt (𝓡 d) y₀).symm y :=
      mem_of_superset ((isOpen_extChartAt_target y₀).mem_nhds hz) fun y hy =>
        (contMDiffOn_extChartAt_symm y₀).contMDiffAt ((isOpen_extChartAt_target y₀).mem_nhds hy)
    exact B.curvature_eq_of_pullback (hchart.mono fun y hy =>
      Ψ.symm.contMDiff.contMDiffAt.comp y hy)
      (hchart.mono fun y hy v =>
        Connection.pullback_eq_of_other Ψ hAB (hy.mdifferentiableAt (by simp)) v) u w
  constructor
  · refine fun hB => ⟨hA.contDiffOn, fun y₀ z hz u w => ?_⟩
    rw [← key y₀ hz u w, hB]
    rfl
  · intro hflat x
    set e := extChartAt (𝓡 d) (Ψ x)
    have hz : e (Ψ x) ∈ e.target := e.map_source (mem_extChartAt_source _)
    have hx : Ψ.symm (e.symm (e (Ψ x))) = x := by
      rw [e.left_inv (mem_extChartAt_source _), Ψ.symm_apply_apply]
    refine ContinuousAlternatingMap.ext_fin_two fun p q => ?_
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d)
        (Ψ.symm ∘ e.symm) (e (Ψ x))) := by
      rw [mfderiv_comp _ (Ψ.symm.mdifferentiable (by simp) _)
        (((contMDiffOn_extChartAt_symm (n := ∞) (Ψ x)).contMDiffAt
          ((isOpen_extChartAt_target _).mem_nhds hz)).mdifferentiableAt (by simp))]
      refine ((Ψ.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).2.comp ?_
      intro w
      refine ⟨w, (DFunLike.congr_fun (Canon.mfderiv_extChartAt_symm hz) w).trans ?_⟩
      rw [e.left_inv (mem_extChartAt_source _)]
      exact tangentCoordChange_self (I := 𝓡 d) (v := (w : EuclideanSpace ℝ (Fin d)))
        (mem_extChartAt_source _)
    revert p q
    rw [← hx]
    intro p q
    obtain ⟨u, rfl⟩ := hsurj p
    obtain ⟨w, rfl⟩ := hsurj q
    rw [key _ hz u w, hflat.2 _ _ hz u w]
    rfl

end Correspondence

end Gauge
