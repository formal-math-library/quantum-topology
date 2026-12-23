import Canon.Geometry.Manifold.GenericMap.GenericPlaneMap
import Canon.Geometry.Manifold.GenericMap.Singularity.Sanity
import Canon.Lemmas.Geometry.Manifold.LevelSetTangent
import Canon.Lemmas.Geometry.Manifold.PlaneJet
import Canon.Lemmas.Geometry.Manifold.PlaneCusp
import Canon.Lemmas.Geometry.Manifold.PlaneMultijet

/-!
# Tests for `Manifold.IsGenericPlaneMap`

* Transversality to a set (`IsTransverseToSetAt`): if near `g x` the set is the zero set of a
  submersion `ψ`, the map `g` is transverse to it at `x` exactly when `g x` is not in the set or
  the differential of `ψ ∘ g` at `x` is onto (`isTransverseToSetAt_iff_of_inter_eq`); a curve in
  the plane is transverse to the horizontal axis where it crosses it with a velocity that is not
  horizontal (`isTransverseToSetAt_axis_iff`), as the diagonal does and the parabola does not.
* A generic map of the plane has no point where its differential vanishes
  (`IsGenericPlaneMap.fderiv_ne_zero`), and at its singular points where the second coordinate
  is a submersion the differential of its Jacobian determinant does not vanish
  (`IsGenericPlaneMap.fderiv_jacobian_ne_zero`).
* Immersions are generic (`isGenericPlaneMap_of_surjective_mfderiv`, `isGenericPlaneMap_vecTwo`).
* A map with fold points only that is injective on its singular set is generic exactly when the
  differential of its Jacobian determinant vanishes at no singular point
  (`isGenericPlaneMap_iff_of_fold`); the fold `(x, y) ↦ (y², x)` is generic
  (`isGenericPlaneMap_fold`).
* The cusp `(x, y) ↦ (y³ + x y, x)` is generic, and its `2`-jet and `3`-jet at the origin lie in
  `S[01],1` and `S[01],1,0`: these strata are met, transversally (`isGenericPlaneMap_cusp`).
* The constant maps and the map `(x, y) ↦ (y³, x)` are not generic
  (`not_isGenericPlaneMap_const`, `not_isGenericPlaneMap_cubic`).
* A map transverse to a set of codimension larger than the dimension of its source misses it
  (`IsTransverseToSetAt.notMem_of_finrank_lt`). So the images of the folds of a generic map are
  nowhere tangent: two distinct fold points with the same image have distinct image lines
  (`IsGenericPlaneMap.range_fderiv_ne`), the multijet of the map missing the tangency locus `T`;
  the map `(x, y) ↦ ((y² - 1)², x)`, which folds two lines onto one, is not generic
  (`not_isGenericPlaneMap_doubleFold`).
-/

noncomputable section
namespace Manifold

open Set Topology Filter PlaneJet
open scoped Manifold ContDiff


/-! ### Transversality to a set -/

section Transverse

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*}
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {EQ : Type*} [NormedAddCommGroup EQ]
  [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {Q : Type*} [TopologicalSpace Q]
  [ChartedSpace HQ Q]

/-- A map is transverse to a set at every point that it does not send into the set. -/
theorem isTransverseToSetAt_of_notMem {g : P → Q} {S : Set Q} {x : P} (h : g x ∉ S) :
    IsTransverseToSetAt IP IQ g S x := fun hx => absurd hx h

/-- Transversality to a submanifold given by an equation. If near `g x` the set `S` is the zero
set of a smooth map `ψ` to `ℝ^m` that is a submersion at `g x`, then `g` is transverse to `S` at
`x` exactly when either `g x` is not in `S` or the differential of `ψ ∘ g` at `x` is onto: the
local form does not depend on the equation chosen for `S`, and it is the condition
`T S + im dg = T Q`. -/
theorem isTransverseToSetAt_iff_of_inter_eq [CompleteSpace EQ] [IQ.Boundaryless] {g : P → Q}
    {S : Set Q} {x : P} {m : ℕ} {ψ : Q → Fin m → ℝ} {V : Set Q} (hV : V ∈ 𝓝 (g x))
    (hψ : ContMDiffOn IQ 𝓘(ℝ, Fin m → ℝ) ∞ ψ V) (hS : S ∩ V = ψ ⁻¹' {0} ∩ V)
    (hψ' : Function.Surjective (mfderiv IQ 𝓘(ℝ, Fin m → ℝ) ψ (g x))) :
    IsTransverseToSetAt IP IQ g S x ↔ (g x ∈ S → Function.Surjective
      ((mfderiv IQ 𝓘(ℝ, Fin m → ℝ) ψ (g x)).comp (mfderiv IP IQ g x))) := by
  refine ⟨fun h hx => ?_, fun h hx => ⟨m, ψ, V, hV, hψ, hS, h hx⟩⟩
  obtain ⟨c, φ, U, hU, hφ, hSU, hsurj⟩ := h hx
  have hφ0 : φ (g x) = 0 := by
    have h1 : g x ∈ φ ⁻¹' {0} ∩ U := hSU ▸ ⟨hx, mem_of_mem_nhds hU⟩
    exact h1.1
  have hψ0 : ψ (g x) = 0 := by
    have h1 : g x ∈ ψ ⁻¹' {0} ∩ V := hS ▸ ⟨hx, mem_of_mem_nhds hV⟩
    exact h1.1
  refine surjective_mfderiv_comp_of_eventually_eq ((hφ.contMDiffAt hU).of_le (by simp)) hsurj
    ((hψ.contMDiffAt hV).mdifferentiableAt (by simp)) ?_ hψ'
  filter_upwards [hU, hV] with y hyU hyV hy
  have h1 : y ∈ S ∩ U := by
    rw [hSU]
    exact ⟨hy.trans hφ0, hyU⟩
  have h2 : y ∈ ψ ⁻¹' {0} ∩ V := hS ▸ ⟨h1.1, hyV⟩
  exact h2.1.trans hψ0.symm

/-- A map transverse to a set of codimension larger than the dimension of the source misses it.
If near `g x` the set `S` lies in the zero set of a map `ψ` that is a submersion at `g x` to a
space of dimension larger than that of the source of `g`, and `g` is transverse to `S` at `x`,
then `g x` is not in `S`. -/
theorem IsTransverseToSetAt.notMem_of_finrank_lt [CompleteSpace EQ] [IQ.Boundaryless]
    [FiniteDimensional ℝ EP] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {g : P → Q} {S : Set Q} {x : P}
    (h : IsTransverseToSetAt IP IQ g S x) {ψ : Q → G} {V : Set Q} (hV : V ∈ 𝓝 (g x))
    (hψ : MDifferentiableAt IQ 𝓘(ℝ, G) ψ (g x)) (hS : ∀ y ∈ S ∩ V, ψ y = 0)
    (hψ' : Function.Surjective (mfderiv IQ 𝓘(ℝ, G) ψ (g x)))
    (hdim : Module.finrank ℝ EP < Module.finrank ℝ G) : g x ∉ S := by
  intro hx
  obtain ⟨c, φ, U, hU, hφ, hSU, hsurj⟩ := h hx
  have hφ0 : φ (g x) = 0 := by
    have h1 : g x ∈ φ ⁻¹' {0} ∩ U := hSU ▸ ⟨hx, mem_of_mem_nhds hU⟩
    exact h1.1
  have hψ0 : ψ (g x) = 0 := hS _ ⟨hx, mem_of_mem_nhds hV⟩
  have key : Function.Surjective ((mfderiv IQ 𝓘(ℝ, G) ψ (g x)).comp (mfderiv IP IQ g x)) := by
    refine surjective_mfderiv_comp_of_eventually_eq ((hφ.contMDiffAt hU).of_le (by simp)) hsurj
      hψ ?_ hψ'
    filter_upwards [hU, hV] with y hyU hyV hy
    have h1 : y ∈ S ∩ U := by
      rw [hSU]
      exact ⟨hy.trans hφ0, hyU⟩
    exact (hS y ⟨h1.1, hyV⟩).trans hψ0.symm
  have key2 : ∀ L : EP →L[ℝ] G, ¬ Function.Surjective L := fun L hL => by
    have hle := LinearMap.finrank_le_finrank_of_surjective (f := (L : EP →ₗ[ℝ] G)) hL
    omega
  exact key2 _ key

end Transverse

/-- A curve in the plane is transverse to the horizontal axis at a time `t` exactly when, if it
lies on the axis at `t`, its velocity at `t` is not horizontal. -/
theorem isTransverseToSetAt_axis_iff {g : ℝ → ℝ × ℝ} {t : ℝ} :
    IsTransverseToSetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) g {p : ℝ × ℝ | p.2 = 0} t ↔
      ((g t).2 = 0 → (deriv g t).2 ≠ 0) := by
  set Λ : ℝ × ℝ →L[ℝ] Fin 1 → ℝ := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ
    with hΛ
  have hΛd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) Λ (g t) = Λ := by
    rw [mfderiv_eq_fderiv]
    exact Λ.fderiv
  have hS : {p : ℝ × ℝ | p.2 = 0} ∩ univ = Λ ⁻¹' {0} ∩ univ := by
    ext p
    simp [hΛ, funext_iff]
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) Λ (g t)) := by
    rw [hΛd]
    exact (surjective_fin_one_iff (Λ : ℝ × ℝ →ₗ[ℝ] Fin 1 → ℝ)).2 ⟨(0, 1), by simp [hΛ]⟩
  rw [isTransverseToSetAt_iff_of_inter_eq (IP := 𝓘(ℝ, ℝ)) univ_mem Λ.contMDiff.contMDiffOn hS
    hsurj, hΛd, mfderiv_eq_fderiv]
  refine imp_congr Iff.rfl ?_
  have hcomp : ∀ s : ℝ, (Λ.comp (fderiv ℝ g t)) s 0 = s * (deriv g t).2 := by
    intro s
    simp [hΛ, fderiv_eq_smul_deriv]
  have key : Function.Surjective (Λ.comp (fderiv ℝ g t)) ↔ (deriv g t).2 ≠ 0 := by
    rw [show (⇑(Λ.comp (fderiv ℝ g t)) : ℝ → Fin 1 → ℝ) =
      ⇑((Λ.comp (fderiv ℝ g t) : ℝ →L[ℝ] Fin 1 → ℝ) : ℝ →ₗ[ℝ] Fin 1 → ℝ) from rfl,
      surjective_fin_one_iff]
    constructor
    · rintro ⟨s, hs⟩ h0
      rw [ContinuousLinearMap.coe_coe, hcomp, h0, mul_zero] at hs
      exact hs rfl
    · intro h
      refine ⟨1, ?_⟩
      rw [ContinuousLinearMap.coe_coe, hcomp, one_mul]
      exact h
  exact key

/-- The line `t ↦ (t, t)` is transverse to the horizontal axis at every time. -/
theorem isTransverseToSetAt_axis_diagonal (t : ℝ) :
    IsTransverseToSetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, s)) {p : ℝ × ℝ | p.2 = 0} t := by
  rw [isTransverseToSetAt_axis_iff]
  intro _
  have h : HasDerivAt (fun s : ℝ => (s, s)) ((1 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_id t)
  rw [h.deriv]
  exact one_ne_zero

/-- The parabola `t ↦ (t, t²)` is not transverse to the horizontal axis at `0`, where it is
tangent to it. -/
theorem not_isTransverseToSetAt_axis_parabola :
    ¬ IsTransverseToSetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, s ^ 2))
      {p : ℝ × ℝ | p.2 = 0} 0 := by
  rw [isTransverseToSetAt_axis_iff]
  have h : HasDerivAt (fun s : ℝ => (s, s ^ 2)) ((1 : ℝ), (2 * (0 : ℝ) ^ (2 - 1) * 1 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_id (0 : ℝ)).pow 2)
  rw [h.deriv]
  simp

/-! ### Points where the differential vanishes -/

/-- A generic map of the plane to the plane has no point at which its differential vanishes:
transversality to the stratum `S₂`, of codimension `4`, means that the `1`-jet misses it. -/
theorem IsGenericPlaneMap.fderiv_ne_zero
    {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯} (hf : IsGenericPlaneMap f)
    (x : ℝ × ℝ) : fderiv ℝ f x ≠ 0 := by
  intro h0
  have ht := hf.1 (JetSpace.thomBoardmanStratum 2) (by simp) x
  have hsm : ContMDiff 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) 1) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (modelEntries ∘ JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) 1) :=
    JetSpace.contMDiff_comp_vecChart 1 modelEntries.contDiff
  have hd := JetSpace.hasMFDerivAt_comp_vecChart 1
    (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x) (modelEntries.hasFDerivAt
      (x := JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) 1 (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x)))
  have hS : JetSpace.thomBoardmanStratum 2 ∩ univ =
      (modelEntries ∘ JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) 1) ⁻¹' {0} ∩ univ := by
    rw [thomBoardmanStratum_two_eq_preimage]
  rw [isTransverseToSetAt_iff_of_inter_eq (IP := 𝓘(ℝ, ℝ × ℝ)) univ_mem hsm.contMDiffOn hS
    (by rw [hd.mfderiv]; exact modelEntries_surjective)] at ht
  have hx : jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x ∈ JetSpace.thomBoardmanStratum 2 := by
    rw [mem_thomBoardmanStratum_two_iff, differential_jet_vec le_rfl f x, h0]
  have key : ∀ L : ℝ × ℝ →L[ℝ] Fin 4 → ℝ, ¬ Function.Surjective L := fun L hL => by
    have hle := LinearMap.finrank_le_finrank_of_surjective (f := (L : ℝ × ℝ →ₗ[ℝ] Fin 4 → ℝ)) hL
    simp at hle
  exact key _ (ht hx)

/-- A constant map of the plane is not generic: its differential vanishes. -/
theorem not_isGenericPlaneMap_const (c : Fin 2 → ℝ) :
    ¬ IsGenericPlaneMap (⟨fun _ => c, contMDiff_const⟩ :
      C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) := fun h =>
  h.fderiv_ne_zero 0 (by
    rw [ContMDiffMap.coeFn_mk]
    exact fderiv_const_apply c)

/-! ### The singular set -/

/-- The Jacobian determinant of a map of the plane `ℝ × ℝ` to `ℝ²` at a point. -/
def jacobian (f : ℝ × ℝ → Fin 2 → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (1, 0) 0 * fderiv ℝ f x (0, 1) 1 - fderiv ℝ f x (0, 1) 0 * fderiv ℝ f x (1, 0) 1

/-- The vector `(-∂f₂/∂y, ∂f₂/∂x)` of the plane at a point `x`, for a map `f = (f₁, f₂)` of the
plane `ℝ × ℝ` to `ℝ²`: the differential of the second coordinate `f₂` at `x` vanishes on it, and
it is not zero exactly when `f₂` is a submersion at `x`. At a singular point of `f` where it is
not zero, it spans the kernel of the differential of `f`. -/
def kernelDirection (f : ℝ × ℝ → Fin 2 → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-fderiv ℝ f x (0, 1) 1, fderiv ℝ f x (1, 0) 1)

theorem pos_of_kernelDirection_ne_zero {f : ℝ × ℝ → Fin 2 → ℝ} {x : ℝ × ℝ}
    (h : kernelDirection f x ≠ 0) :
    0 < fderiv ℝ f x (1, 0) 1 ^ 2 + fderiv ℝ f x (0, 1) 1 ^ 2 := by
  by_contra hneg
  have h1 : fderiv ℝ f x (1, 0) 1 = 0 := by
    nlinarith [sq_nonneg (fderiv ℝ f x (1, 0) 1), sq_nonneg (fderiv ℝ f x (0, 1) 1)]
  have h2 : fderiv ℝ f x (0, 1) 1 = 0 := by
    nlinarith [sq_nonneg (fderiv ℝ f x (1, 0) 1), sq_nonneg (fderiv ℝ f x (0, 1) 1)]
  exact h (by simp [kernelDirection, h1, h2])

/-- Transversality of the jet of a map of the plane to a stratum that is, near the jet of the map
at `x`, the hypersurface `det = 0` of the jet space: if the Jacobian determinant of the map
vanishes at `x`, its differential at `x` does not. The singular set `det df = 0` is then a smooth
curve near `x`. -/
theorem isTransverseToSetAt_jet_iff_of_inter_eq (k : ℕ) (hk : 1 ≤ k)
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) (x : ℝ × ℝ)
    {S V : Set (JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k)}
    (hV : V ∈ 𝓝 (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f x))
    (hpos : 0 < fderiv ℝ f x (1, 0) 1 ^ 2 + fderiv ℝ f x (0, 1) 1 ^ 2)
    (hS : S ∩ V = {σ | planeDet (JetSpace.differential hk σ) = 0} ∩ V) :
    IsTransverseToSetAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k)
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f) S x ↔
      (jacobian f x = 0 → fderiv ℝ (jacobian f) x ≠ 0) := by
  change _ ↔ (planeDet (fderiv ℝ f x) = 0 →
    fderiv ℝ (fun p => planeDet (fderiv ℝ f p)) x ≠ 0)
  have hS' : S ∩ V = jetDet k hk ⁻¹' {0} ∩ V := by
    rw [hS]
    ext σ
    simp [jetDet, funext_iff]
  have hsub : Function.Surjective (mfderiv 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k)
      𝓘(ℝ, Fin 1 → ℝ) (jetDet k hk) (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f x)) :=
    surjective_mfderiv_jetDet k hk _ (by rw [differential_jet_vec hk f x]; exact hpos)
  rw [isTransverseToSetAt_iff_of_inter_eq (IP := 𝓘(ℝ, ℝ × ℝ)) hV
    (contMDiff_jetDet k hk).contMDiffOn hS' hsub]
  have hmem : jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f x ∈ S ↔ planeDet (fderiv ℝ f x) = 0 := by
    have h1 : jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f x ∈ S ↔
        jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f x ∈ S ∩ V :=
      ⟨fun h => ⟨h, mem_of_mem_nhds hV⟩, fun h => h.1⟩
    rw [h1, hS]
    simp only [mem_inter_iff, Set.mem_ofPred_eq, differential_jet_vec hk f x]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_of_mem_nhds hV⟩⟩
  refine imp_congr hmem ?_
  have hcomp : (mfderiv 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k) 𝓘(ℝ, Fin 1 → ℝ)
      (jetDet k hk) (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f x)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k)
        (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f) x) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ)
        (jetDet k hk ∘ jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f) x :=
    (mfderiv_comp x ((contMDiff_jetDet k hk).mdifferentiableAt (by simp))
      ((JetBundleSanity.contMDiff_jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f).mdifferentiableAt
        (by simp))).symm
  have hfun : jetDet k hk ∘ jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f =
      fun p => (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm (planeDet (fderiv ℝ f p)) := by
    funext p i
    simp [jetDet, differential_jet_vec hk f p]
  have hΔ : DifferentiableAt ℝ (fun p => planeDet (fderiv ℝ f p)) x :=
    (contDiff_planeDet_fderiv f).differentiable (by simp) x
  have hderiv : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ)
      (jetDet k hk ∘ jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f) x =
      ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm : ℝ →L[ℝ] Fin 1 → ℝ).comp
        (fderiv ℝ (fun p => planeDet (fderiv ℝ f p)) x) := by
    rw [mfderiv_eq_fderiv, hfun]
    exact ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.hasFDerivAt.comp x
      hΔ.hasFDerivAt).fderiv
  have key : Function.Surjective ((((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm :
      ℝ →L[ℝ] Fin 1 → ℝ).comp (fderiv ℝ (fun p => planeDet (fderiv ℝ f p)) x) :
        ℝ × ℝ →L[ℝ] Fin 1 → ℝ) : ℝ × ℝ →ₗ[ℝ] Fin 1 → ℝ) ↔
      fderiv ℝ (fun p => planeDet (fderiv ℝ f p)) x ≠ 0 := by
    rw [surjective_fin_one_iff]
    constructor
    · rintro ⟨v, hv⟩ h0
      rw [h0] at hv
      simp at hv
    · intro h
      obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun p => planeDet (fderiv ℝ f p)) x v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h (ContinuousLinearMap.ext hall)
      exact ⟨v, by simpa using hv⟩
  rw [hcomp, hderiv]
  exact key

/-- Transversality of the `1`-jet of a map of the plane to the stratum `S[01]`, at a point where
the second coordinate of the map is a submersion: if the Jacobian determinant vanishes at the
point, its differential there does not. -/
theorem isTransverseToSetAt_jet_planeStratum_zero_one_iff
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) (x : ℝ × ℝ)
    (hpos : 0 < fderiv ℝ f x (1, 0) 1 ^ 2 + fderiv ℝ f x (0, 1) 1 ^ 2) :
    IsTransverseToSetAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) 1)
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f) (JetSpace.planeStratum 0 1) x ↔
      (jacobian f x = 0 → fderiv ℝ (jacobian f) x ≠ 0) := by
  refine isTransverseToSetAt_jet_iff_of_inter_eq 1 le_rfl f x
    ((isOpen_setOf_differential_pos 1 le_rfl).mem_nhds ?_) hpos ?_
  · exact jet_mem_setOf_differential_pos 1 le_rfl f x hpos
  · ext σ
    exact ⟨fun h => ⟨(mem_planeStratum_zero_one_iff h.2).1 h.1, h.2⟩,
      fun h => ⟨(mem_planeStratum_zero_one_iff h.2).2 h.1, h.2⟩⟩

/-- At a singular point of a generic map of the plane where the second coordinate of the map is a
submersion, the differential of the Jacobian determinant does not vanish: the singular set is a
smooth curve near the point. -/
theorem IsGenericPlaneMap.fderiv_jacobian_ne_zero
    {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯} (hf : IsGenericPlaneMap f)
    (x : ℝ × ℝ) (hker : kernelDirection f x ≠ 0) (hdet : jacobian f x = 0) :
    fderiv ℝ (jacobian f) x ≠ 0 :=
  (isTransverseToSetAt_jet_planeStratum_zero_one_iff f x
    (pos_of_kernelDirection_ne_zero hker)).1 (hf.1 (JetSpace.planeStratum 0 1) (by simp) x) hdet

/-- The map `(x, y) ↦ (y³, x)` is not generic: its Jacobian determinant `-3y²` vanishes on the
line `y = 0` together with its differential, so that the `1`-jet is tangent to `S[01]` there. -/
theorem not_isGenericPlaneMap_cubic :
    ¬ IsGenericPlaneMap (⟨fun p : ℝ × ℝ => ![p.2 ^ 3, p.1], (contDiff_pi.2 fun i => by
      fin_cases i
      · exact contDiff_snd.pow 3
      · exact contDiff_fst).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) := by
  intro h
  have h' : IsGenericPlaneMap cubicMap := h
  have hΔ : jacobian cubicMap = fun p : ℝ × ℝ => -(3 * p.2 ^ 2) := by
    funext p
    change planeDet (fderiv ℝ cubicMap p) = _
    rw [fderiv_cubicMap, planeDet_pi]
    simp
  have hd : HasFDerivAt (fun p : ℝ × ℝ => -(3 * p.2 ^ 2)) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    have h3 : HasFDerivAt (-fun y : ℝ × ℝ => 3 * y.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
      simpa using (((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).pow 2).const_mul 3).neg
    exact h3
  refine h'.fderiv_jacobian_ne_zero 0 (by simp [kernelDirection, fderiv_cubicMap]) ?_ ?_
  · rw [hΔ]
    simp
  · rw [hΔ]
    exact hd.fderiv

/-! ### Immersions -/

/-- At a point where `df` is onto, the `1`-jet of `f : X → ℝ²` is not in the stratum `S₁` of
`J^1(X, ℝ²)`. -/
theorem jet_notMem_thomBoardmanStratum_one {X : Type*} [TopologicalSpace X]
    [ChartedSpace (ℝ × ℝ) X] (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), X; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) {x : X}
    (hf : Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) f x)) :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x ∉ JetSpace.thomBoardmanStratum 1 := by
  intro h
  have hr : LinearMap.range (JetSpace.differential le_rfl
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x) : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 hf
  change Module.finrank ℝ (LinearMap.range (JetSpace.differential le_rfl
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x) : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) + 1 =
    min (Module.finrank ℝ (ℝ × ℝ)) (Module.finrank ℝ (Fin 2 → ℝ)) at h
  rw [hr, finrank_top] at h
  simp at h

/-- At a point where `df` is onto, the `1`-jet of `f : X → ℝ²` is not in the stratum `S₂` of
`J^1(X, ℝ²)`. -/
theorem jet_notMem_thomBoardmanStratum_two {X : Type*} [TopologicalSpace X]
    [ChartedSpace (ℝ × ℝ) X] (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), X; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) {x : X}
    (hf : Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) f x)) :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x ∉ JetSpace.thomBoardmanStratum 2 := by
  intro h
  have hr : LinearMap.range (JetSpace.differential le_rfl
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x) : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 hf
  change Module.finrank ℝ (LinearMap.range (JetSpace.differential le_rfl
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x) : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) + 2 =
    min (Module.finrank ℝ (ℝ × ℝ)) (Module.finrank ℝ (Fin 2 → ℝ)) at h
  rw [hr, finrank_top] at h
  omega

section Vacuous

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X] [T2Space X]

/-- A map of a surface to the plane whose differential has rank `1` at no point and vanishes at
no point is generic: every stratum but `S₂` lies over the corank one stratum `S₁`, so the jets
and the multijets of the map miss all the strata. -/
theorem isGenericPlaneMap_of_forall_notMem
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), X; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯)
    (h1 : ∀ x, jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x ∉ JetSpace.thomBoardmanStratum 1)
    (h2 : ∀ x, jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x ∉ JetSpace.thomBoardmanStratum 2) :
    IsGenericPlaneMap f := by
  refine ⟨fun S hS x => ?_, fun S hS x => ?_, fun S hS x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases hS with rfl | rfl | rfl
    · exact isTransverseToSetAt_of_notMem fun hx => h1 x hx.2
    · exact isTransverseToSetAt_of_notMem fun hx => h1 x hx.2
    · exact isTransverseToSetAt_of_notMem (h2 x)
  · rcases hS with rfl | rfl | rfl | rfl <;>
      exact isTransverseToSetAt_of_notMem fun hx => h1 x hx.1.2
  · rcases hS with rfl | rfl <;>
      exact isTransverseToSetAt_of_notMem fun hx => h1 x hx.1.1.2
  · exact isTransverseToSetAt_of_notMem fun hx => h1 (x.1 0) (hx.1 0).2
  · exact isTransverseToSetAt_of_notMem fun hx => h1 (x.1 0) hx.1.2
  · exact isTransverseToSetAt_of_notMem fun hx => h1 (x.1 0) hx.1.2
  · exact isTransverseToSetAt_of_notMem fun hx => h1 (x.1 0) (hx.1 0).1.2
  · exact isTransverseToSetAt_of_notMem fun hx => h1 (x.1 0) (hx.1 0).2
  · exact isTransverseToSetAt_of_notMem fun hx => h1 (x.1 0) (hx.1 0).1

/-- An immersion of a surface in the plane is generic: it has no singular points. -/
theorem isGenericPlaneMap_of_surjective_mfderiv
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), X; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯)
    (hf : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) f x)) :
    IsGenericPlaneMap f :=
  isGenericPlaneMap_of_forall_notMem f (fun x => jet_notMem_thomBoardmanStratum_one f (hf x))
    fun x => jet_notMem_thomBoardmanStratum_two f (hf x)

end Vacuous

/-- The map `(x, y) ↦ (x, y)` of the plane `ℝ × ℝ` to `ℝ²` is generic. -/
theorem isGenericPlaneMap_vecTwo :
    IsGenericPlaneMap (⟨fun p : ℝ × ℝ => ![p.1, p.2], (contDiff_pi.2 fun i => by
      fin_cases i
      · exact contDiff_fst
      · exact contDiff_snd).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) := by
  refine isGenericPlaneMap_of_surjective_mfderiv _ fun x => ?_
  rw [mfderiv_eq_fderiv]
  change Function.Surjective (fderiv ℝ (fun p : ℝ × ℝ => ![p.1, p.2]) x)
  rw [(hasFDerivAt_vecTwo hasFDerivAt_fst hasFDerivAt_snd).fderiv]
  intro z
  refine ⟨(z 0, z 1), funext fun i => ?_⟩
  fin_cases i <;> simp

/-! ### Maps with fold points only -/

/-- **Maps with fold points only.** Let `f` be a map of the plane whose second coordinate is a
submersion (`kernelDirection` does not vanish), whose singular points are fold points, the second
derivative of `f` along the kernel of the differential not lying in the image of the
differential, and which is injective on its singular set. Then `f` is generic exactly when the differential of its Jacobian determinant
vanishes at no singular point. The jets of `f` then meet only the strata `S[01]` and `S[01],0`,
which near these jets are the hypersurface on which the Jacobian determinant vanishes, and the
multijets of `f` miss the multijet strata. -/
theorem isGenericPlaneMap_iff_of_fold
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯)
    (hker : ∀ x, kernelDirection f x ≠ 0)
    (hfold : ∀ x, jacobian f x = 0 →
      iteratedFDeriv ℝ 2 f x ![kernelDirection f x, kernelDirection f x] ∉
        LinearMap.range (fderiv ℝ f x : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ))
    (hinj : ∀ x y, jacobian f x = 0 → jacobian f y = 0 → f x = f y → x = y) :
    IsGenericPlaneMap f ↔ ∀ x, jacobian f x = 0 → fderiv ℝ (jacobian f) x ≠ 0 := by
  have hpos := fun x => pos_of_kernelDirection_ne_zero (hker x)
  have hp1 := fun x => jet_mem_setOf_differential_pos 1 le_rfl f x (hpos x)
  have hp2 := fun x => jet_mem_setOf_differential_pos 2 one_le_two f x (hpos x)
  have hH : ∀ x, jacobian f x = 0 →
      foldQuantity (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f x) ≠ 0 := by
    intro x hx h0
    unfold foldQuantity at h0
    rw [differential_jet_vec one_le_two f x, iteratedDerivative_jet_vec le_rfl f x] at h0
    exact hfold x hx (mem_range_of_eq (hpos x) (by
      have h1 : kernelVector (fderiv ℝ f x) = kernelDirection f x := rfl
      rw [h1] at h0
      linarith))
  have hsing : ∀ x, jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x ∈
      JetSpace.thomBoardmanStratum 1 → jacobian f x = 0 := by
    intro x hx
    have h1 := (mem_thomBoardmanStratum_one_iff (hp1 x)).1 hx
    rw [differential_jet_vec le_rfl f x] at h1
    exact h1
  have hcusp : ∀ x, jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f x ∉
      JetSpace.planeStratumTwo 0 1 1 := fun x h =>
    notMem_planeStratumTwo_zero_one_one (hp2 x) (hH x (hsing x h.1.2)) h
  refine ⟨fun h x hx => h.fderiv_jacobian_ne_zero x (hker x) hx, fun hd => ?_⟩
  have hV : ∀ x, jacobian f x = 0 →
      {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2 |
        0 < JetSpace.differential one_le_two σ (1, 0) 1 ^ 2 +
          JetSpace.differential one_le_two σ (0, 1) 1 ^ 2} ∩ {σ | foldQuantity σ ≠ 0} ∈
        𝓝 (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f x) := fun x hx =>
    ((isOpen_setOf_differential_pos 2 one_le_two).inter
      (isOpen_ne_fun continuous_foldQuantity continuous_const)).mem_nhds ⟨hp2 x, hH x hx⟩
  have hS : (JetSpace.planeStratumTwo 0 1 0 : Set (JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (ℝ × ℝ) (Fin 2 → ℝ) 2)) ∩ ({σ | 0 < JetSpace.differential one_le_two σ (1, 0) 1 ^ 2 +
        JetSpace.differential one_le_two σ (0, 1) 1 ^ 2} ∩ {σ | foldQuantity σ ≠ 0}) =
      {σ | planeDet (JetSpace.differential one_le_two σ) = 0} ∩
        ({σ | 0 < JetSpace.differential one_le_two σ (1, 0) 1 ^ 2 +
          JetSpace.differential one_le_two σ (0, 1) 1 ^ 2} ∩ {σ | foldQuantity σ ≠ 0}) := by
    ext σ
    exact ⟨fun h => ⟨(mem_planeStratumTwo_zero_one_zero_iff h.2.1 h.2.2).1 h.1, h.2⟩,
      fun h => ⟨(mem_planeStratumTwo_zero_one_zero_iff h.2.1 h.2.2).2 h.1, h.2⟩⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h01' : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨fun S hS' x => ?_, fun S hS' x => ?_, fun S hS' x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases hS' with rfl | rfl | rfl
    · exact (isTransverseToSetAt_jet_planeStratum_zero_one_iff f x (hpos x)).2 (hd x)
    · exact isTransverseToSetAt_of_notMem (notMem_planeStratum_one_one (hp1 x))
    · refine isTransverseToSetAt_of_notMem fun h => ?_
      have h0 := hp1 x
      rw [Set.mem_ofPred_eq, mem_thomBoardmanStratum_two_iff.1 h] at h0
      simp at h0
  · rcases hS' with rfl | rfl | rfl | rfl
    · by_cases hx : jacobian f x = 0
      · exact (isTransverseToSetAt_jet_iff_of_inter_eq 2 one_le_two f x (hV x hx) (hpos x)
          hS).2 (hd x)
      · exact isTransverseToSetAt_of_notMem fun h => hx (hsing x h.1.2)
    · exact isTransverseToSetAt_of_notMem (hcusp x)
    · exact isTransverseToSetAt_of_notMem (notMem_planeStratumTwo_one_one (hp2 x) 0)
    · exact isTransverseToSetAt_of_notMem (notMem_planeStratumTwo_one_one (hp2 x) 1)
  · rcases hS' with rfl | rfl <;>
      exact isTransverseToSetAt_of_notMem fun h => hcusp x h.1
  · exact isTransverseToSetAt_of_notMem fun hx =>
      notMem_planeStratum_one_one (hp1 (x.1 0)) (hx.1 0)
  · exact isTransverseToSetAt_of_notMem fun hx =>
      notMem_planeStratum_one_one (hp1 (x.1 0)) hx.1
  · exact isTransverseToSetAt_of_notMem fun hx => hcusp (x.1 1) hx.2.1
  · exact isTransverseToSetAt_of_notMem fun hx => x.2.ne h01
      (hinj _ _ (hsing _ (hx.1 0).1.2) (hsing _ (hx.1 1).1.2) (hx.2 0 1))
  · exact isTransverseToSetAt_of_notMem fun hx => x.2.ne h01'
      (hinj _ _ (hsing _ (hx.1 0).2) (hsing _ (hx.1 1).2) (hx.2 0 1))
  · exact isTransverseToSetAt_of_notMem fun hx => x.2.ne h01
      (hinj _ _ (hsing _ (hx.1 0).1) (hsing _ (hx.1 1).1) (hx.2.1 0 1))

/-- The fold `(x, y) ↦ (y², x)` is generic, and its `2`-jets along the line `y = 0` are fold
jets, in `S[01],0`: the transversality to this stratum is not an empty condition. The singular
set is the line `y = 0`, where the Jacobian determinant `-2y` vanishes and its differential does
not; there the second derivative `(2, 0)` along the kernel is not in the image `0 × ℝ` of the
differential, and the fold is injective on the line. -/
theorem isGenericPlaneMap_fold :
    IsGenericPlaneMap (⟨fun p : ℝ × ℝ => ![p.2 ^ 2, p.1], (contDiff_pi.2 fun i => by
      fin_cases i
      · exact contDiff_snd.pow 2
      · exact contDiff_fst).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) ∧
      ∀ t : ℝ, jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2
        (⟨fun p : ℝ × ℝ => ![p.2 ^ 2, p.1], (contDiff_pi.2 fun i => by
          fin_cases i
          · exact contDiff_snd.pow 2
          · exact contDiff_fst).contMDiff⟩ :
            C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) (t, 0) ∈
          JetSpace.planeStratumTwo 0 1 0 := by
  refine ⟨?_, jet_foldMap_mem_planeStratumTwo⟩
  have hdet : ∀ x, jacobian foldMap x = -(2 * x.2) := fun x => by
    change planeDet (fderiv ℝ foldMap x) = _
    rw [fderiv_foldMap, planeDet_pi]
    simp
  have hsing : ∀ x : ℝ × ℝ, jacobian foldMap x = 0 → x.2 = 0 := fun x hx => by
    rw [hdet] at hx
    linarith
  have hk : ∀ x, kernelDirection foldMap x = (0, 1) := fun x => by
    simp [kernelDirection, fderiv_foldMap]
  refine (isGenericPlaneMap_iff_of_fold foldMap (fun x => by rw [hk]; simp) ?_ ?_).2 ?_
  · rintro x hx ⟨w, hw⟩
    have h2 := iteratedDerivative_two_jet_foldMap x (0, 1) (0, 1)
    rw [iteratedDerivative_jet_vec le_rfl foldMap x] at h2
    rw [hk, h2, ContinuousLinearMap.coe_coe, fderiv_foldMap] at hw
    have h0 := congrFun hw 0
    simp [hsing x hx] at h0
  · intro x y hx hy h
    have h1 : x.1 = y.1 := congrFun h 1
    exact Prod.ext h1 ((hsing x hx).trans (hsing y hy).symm)
  · intro x _ h0
    have hfun : jacobian foldMap = fun p : ℝ × ℝ => -(2 * p.2) := funext hdet
    have hd : HasFDerivAt (fun p : ℝ × ℝ => -(2 * p.2))
        (-((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
      have h3 : HasFDerivAt (-fun y : ℝ × ℝ => 2 * y.2)
          (-((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul 2).neg
      exact h3
    rw [hfun, hd.fderiv] at h0
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h0
    simp at this

/-! ### The cusp -/

/-- At the origin the differential of the determinant and of the fold quantity along the jets of
the cusp is onto `ℝ^2`. -/
theorem surjective_mfderiv_jetDetFold_cuspMap (k : ℕ) (hk : 2 ≤ k) :
    Function.Surjective ((mfderiv 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k) 𝓘(ℝ, Fin 2 → ℝ)
      (jetDetFold k hk) (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k cuspMap 0)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k)
        (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k cuspMap) 0)) := by
  have h := (mfderiv_comp (0 : ℝ × ℝ) ((contMDiff_jetDetFold k hk).mdifferentiableAt (by simp))
    ((JetBundleSanity.contMDiff_jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k cuspMap).mdifferentiableAt
      (by simp))).symm
  have hd : HasFDerivAt (fun p : ℝ × ℝ => ![-(3 * p.2 ^ 2 + p.1), 6 * p.2])
      (ContinuousLinearMap.pi ![-ContinuousLinearMap.fst ℝ ℝ ℝ,
        (6 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ]) 0 := by
    refine hasFDerivAt_vecTwo ?_ ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).const_mul 6)
    have h1 := ((((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).pow 2).const_mul 3).add
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ)))).neg
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    simp
  have key : Function.Surjective (ContinuousLinearMap.pi ![-ContinuousLinearMap.fst ℝ ℝ ℝ,
      (6 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ] : ℝ × ℝ →L[ℝ] Fin 2 → ℝ) := by
    intro z
    refine ⟨(-z 0, z 1 / 6), funext fun i => ?_⟩
    fin_cases i
    · simp
    · simp
      ring
  rw [h, mfderiv_eq_fderiv, jetDetFold_jet_cuspMap, hd.fderiv]
  exact key

/-- **The standard cusp is generic.** The singular set of `(x, y) ↦ (y³ + x y, x)` is the parabola
`x = -3 y²`. Its points other than the origin are fold points, the map is injective on it, and at
the origin the `2`-jet and the `3`-jet of the map lie in `S[01],1` and in `S[01],1,0` and meet
these strata transversally: along the jets of the map the determinant and the fold quantity,
`-(3 y² + x)` and `6 y`, have independent differentials. -/
theorem isGenericPlaneMap_cusp :
    IsGenericPlaneMap (⟨fun p : ℝ × ℝ => ![p.2 ^ 3 + p.1 * p.2, p.1], (contDiff_pi.2 fun i => by
      fin_cases i
      · exact (contDiff_snd.pow 3).add (contDiff_fst.mul contDiff_snd)
      · exact contDiff_fst).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) ∧
      jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2
        (⟨fun p : ℝ × ℝ => ![p.2 ^ 3 + p.1 * p.2, p.1], (contDiff_pi.2 fun i => by
          fin_cases i
          · exact (contDiff_snd.pow 3).add (contDiff_fst.mul contDiff_snd)
          · exact contDiff_fst).contMDiff⟩ :
            C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) 0 ∈
        JetSpace.planeStratumTwo 0 1 1 ∧
      jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 3
        (⟨fun p : ℝ × ℝ => ![p.2 ^ 3 + p.1 * p.2, p.1], (contDiff_pi.2 fun i => by
          fin_cases i
          · exact (contDiff_snd.pow 3).add (contDiff_fst.mul contDiff_snd)
          · exact contDiff_fst).contMDiff⟩ :
            C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) 0 ∈
        JetSpace.planeStratumThree 0 := by
  refine ⟨?_, jet_cuspMap_mem_planeStratumTwo, jet_cuspMap_mem_planeStratumThree⟩
  change IsGenericPlaneMap cuspMap
  have hposf : ∀ x, 0 < fderiv ℝ cuspMap x (1, 0) 1 ^ 2 + fderiv ℝ cuspMap x (0, 1) 1 ^ 2 :=
    fun x => by simp [fderiv_cuspMap]
  have hp1 := fun x => jet_cuspMap_pos 1 le_rfl x
  have hp2 := fun x => jet_cuspMap_pos 2 one_le_two x
  have hsing : ∀ x, jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 cuspMap x ∈
      JetSpace.thomBoardmanStratum 1 → 3 * x.2 ^ 2 + x.1 = 0 := by
    intro x hx
    have h1 := (mem_thomBoardmanStratum_one_iff (hp1 x)).1 hx
    rw [differential_jet_vec le_rfl cuspMap x, planeDet_fderiv_cuspMap] at h1
    linarith
  have hcusp : ∀ x, jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 cuspMap x ∈
      JetSpace.planeStratumTwo 0 1 1 → x = 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := (mem_planeStratumTwo_zero_one_one_iff (hp2 x)).1 hx
    rw [differential_jet_vec one_le_two cuspMap x, planeDet_fderiv_cuspMap] at h1
    rw [foldQuantity_jet_cuspMap] at h2
    have hy : x.2 = 0 := by linarith
    rw [hy] at h1
    exact Prod.ext (by simpa using h1) hy
  have hinj : ∀ x y : ℝ × ℝ, 3 * x.2 ^ 2 + x.1 = 0 → 3 * y.2 ^ 2 + y.1 = 0 →
      cuspMap x = cuspMap y → x = y := by
    intro x y hx hy h
    have h0 : x.2 ^ 3 + x.1 * x.2 = y.2 ^ 3 + y.1 * y.2 := congrFun h 0
    have h1 : x.1 = y.1 := congrFun h 1
    have hc : x.2 ^ 3 = y.2 ^ 3 := by
      linear_combination (-1 / 2 : ℝ) * h0 + (x.2 / 2) * hx - (y.2 / 2) * hy
    exact Prod.ext h1 (Odd.strictMono_pow (R := ℝ) ⟨1, rfl⟩ |>.injective hc)
  have hd : ∀ x, jacobian cuspMap x = 0 → fderiv ℝ (jacobian cuspMap) x ≠ 0 := by
    intro x _ h0
    have hfun : jacobian cuspMap = fun p : ℝ × ℝ => -(3 * p.2 ^ 2 + p.1) :=
      funext planeDet_fderiv_cuspMap
    have hd' := ((((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2).const_mul 3).add
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).neg
    rw [hfun] at h0
    erw [hd'.fderiv] at h0
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h0
    simp at this
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h01' : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨fun S hS x => ?_, fun S hS x => ?_, fun S hS x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases hS with rfl | rfl | rfl
    · exact (isTransverseToSetAt_jet_planeStratum_zero_one_iff cuspMap x (hposf x)).2 (hd x)
    · exact isTransverseToSetAt_of_notMem (notMem_planeStratum_one_one (hp1 x))
    · refine isTransverseToSetAt_of_notMem fun h => ?_
      have h0 := hp1 x
      rw [mem_thomBoardmanStratum_two_iff.1 h] at h0
      simp at h0
  · rcases hS with rfl | rfl | rfl | rfl
    · by_cases hy : x.2 = 0
      · refine isTransverseToSetAt_of_notMem fun h => ?_
        have h1 := hsing x h.1.2
        rw [hy] at h1
        have hx : x = 0 := Prod.ext (by simpa using h1) hy
        subst hx
        exact notMem_boardmanStratum_one_one_of_mem_one_zero h.2 jet_cuspMap_mem_planeStratumTwo.2
      · have hH : foldQuantity (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 cuspMap x) ≠ 0 := by
          rw [foldQuantity_jet_cuspMap]
          simp [hy]
        refine (isTransverseToSetAt_jet_iff_of_inter_eq 2 one_le_two cuspMap x
          (((isOpen_setOf_differential_pos 2 one_le_two).inter (isOpen_ne_fun
            continuous_foldQuantity continuous_const)).mem_nhds ⟨hp2 x, hH⟩) (hposf x) ?_).2 (hd x)
        ext σ
        exact ⟨fun h => ⟨(mem_planeStratumTwo_zero_one_zero_iff h.2.1 h.2.2).1 h.1, h.2⟩,
          fun h => ⟨(mem_planeStratumTwo_zero_one_zero_iff h.2.1 h.2.2).2 h.1, h.2⟩⟩
    · intro h
      obtain rfl := hcusp x h
      refine ⟨2, jetDetFold 2 le_rfl, _,
        (isOpen_setOf_differential_pos 2 one_le_two).mem_nhds (hp2 0),
        (contMDiff_jetDetFold 2 le_rfl).contMDiffOn, ?_,
        surjective_mfderiv_jetDetFold_cuspMap 2 le_rfl⟩
      ext σ
      refine and_congr_left fun hσ => ?_
      rw [mem_planeStratumTwo_zero_one_one_iff hσ]
      simp [jetDetFold, funext_iff, show JetSpace.truncate (le_refl 2) σ = σ from
        Quotient.inductionOn σ fun _ => rfl]
    · exact isTransverseToSetAt_of_notMem (notMem_planeStratumTwo_one_one (hp2 x) 0)
    · exact isTransverseToSetAt_of_notMem (notMem_planeStratumTwo_one_one (hp2 x) 1)
  · have hT : cuspQuantity (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 3 cuspMap 0) ≠ 0 := by
      rw [cuspQuantity_jet_cuspMap]
      norm_num
    rcases hS with rfl | rfl
    · intro h
      obtain rfl := hcusp x h.1
      refine ⟨2, jetDetFold 3 (by decide), _,
        ((isOpen_setOf_differential_pos 3 (by decide)).inter (isOpen_ne_fun
          continuous_cuspQuantity continuous_const)).mem_nhds
            ⟨jet_cuspMap_pos 3 (by decide) 0, hT⟩,
        (contMDiff_jetDetFold 3 (by decide)).contMDiffOn, ?_,
        surjective_mfderiv_jetDetFold_cuspMap 3 (by decide)⟩
      ext σ
      refine and_congr_left fun hσ => ?_
      rw [mem_planeStratumThree_zero_iff hσ.1 hσ.2, mem_planeStratumTwo_zero_one_one_iff]
      · simp [jetDetFold, funext_iff, differential_truncate one_le_two (show 2 ≤ 3 by decide) σ]
      · rw [differential_truncate one_le_two]
        exact hσ.1
    · refine isTransverseToSetAt_of_notMem fun h => ?_
      obtain rfl := hcusp x h.1
      exact notMem_planeStratumThree_one (jet_cuspMap_pos 3 (by decide) 0) hT h
  · exact isTransverseToSetAt_of_notMem fun hx =>
      notMem_planeStratum_one_one (hp1 (x.1 0)) (hx.1 0)
  · exact isTransverseToSetAt_of_notMem fun hx =>
      notMem_planeStratum_one_one (hp1 (x.1 0)) hx.1
  · exact isTransverseToSetAt_of_notMem fun hx => x.2.ne h01
      (hinj _ _ (hsing _ hx.1.2) (hsing _ hx.2.1.1.2) (hx.2.2 0 1))
  · exact isTransverseToSetAt_of_notMem fun hx => x.2.ne h01
      (hinj _ _ (hsing _ (hx.1 0).1.2) (hsing _ (hx.1 1).1.2) (hx.2 0 1))
  · exact isTransverseToSetAt_of_notMem fun hx => x.2.ne h01'
      (hinj _ _ (hsing _ (hx.1 0).2) (hsing _ (hx.1 1).2) (hx.2 0 1))
  · exact isTransverseToSetAt_of_notMem fun hx => x.2.ne h01
      (hinj _ _ (hsing _ (hx.1 0).1) (hsing _ (hx.1 1).1) (hx.2.1 0 1))

/-! ### Double points of the folds -/

/-- **The images of the folds of a generic map are nowhere tangent.** Two distinct fold points of
a generic map of the plane with the same image have distinct image lines: the multijet of the
map misses the tangency locus `T`, of codimension `5` in the multijet space `J^{(2,2)}`, the
pairs of distinct points forming a space of dimension `4`. -/
theorem IsGenericPlaneMap.range_fderiv_ne
    {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯} (hf : IsGenericPlaneMap f)
    {x y : ℝ × ℝ} (hxy : x ≠ y)
    (hx : jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f x ∈ JetSpace.planeStratumTwo 0 1 0)
    (hy : jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f y ∈ JetSpace.planeStratumTwo 0 1 0)
    (h : f x = f y) :
    LinearMap.range (fderiv ℝ f x : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) ≠
      LinearMap.range (fderiv ℝ f y : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) := by
  intro hr
  have hinj : Function.Injective ![x, y] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hxy
    · exact absurd hij.symm hxy
    · rfl
  have hT := hf.2.2.2.2.2.2.2.2 ⟨![x, y], hinj⟩
  have hposx : 0 < JetSpace.differential one_le_two
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f x) (1, 0) 1 ^ 2 + JetSpace.differential one_le_two
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f x) (0, 1) 1 ^ 2 := by
    rw [← differential_truncate le_rfl one_le_two]
    exact differential_pos_of_mem_planeStratum_zero hx.1
  have hposy : 0 < JetSpace.differential one_le_two
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f y) (1, 0) 1 ^ 2 + JetSpace.differential one_le_two
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f y) (0, 1) 1 ^ 2 := by
    rw [← differential_truncate le_rfl one_le_two]
    exact differential_pos_of_mem_planeStratum_zero hy.1
  set p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) fun _ : Fin 2 => 2 :=
    multijet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (fun _ : Fin 2 => 2) f ⟨![x, y], hinj⟩ with hp
  have hpos : ∀ i, 0 < JetSpace.differential one_le_two (p.1 i) (1, 0) 1 ^ 2 +
      JetSpace.differential one_le_two (p.1 i) (0, 1) 1 ^ 2 := by
    intro i
    fin_cases i
    · exact hposx
    · exact hposy
  have hpT : p ∈ doubleFoldStratum 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) true := by
    refine ⟨fun i => ?_, fun i j => ?_, fun _ => rfl, fun _ => ?_⟩
    · fin_cases i
      · exact hx.2
      · exact hy.2
    · fin_cases i <;> fin_cases j
      · rfl
      · exact h
      · exact h.symm
      · rfl
    · change LinearMap.range (JetSpace.differential one_le_two
        (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f x) : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) =
        LinearMap.range (JetSpace.differential one_le_two
          (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f y) : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)
      rw [differential_jet_vec one_le_two f x, differential_jet_vec one_le_two f y]
      exact hr
  obtain ⟨L, hL, hLs⟩ := exists_hasFDerivAt_tangencyMap (fun _ : Fin 2 => 2)
    (fun _ => one_le_two) (MultijetSpace.vecCoord _ p)
    (by rw [pairPartial_vecCoord, pairPartial_vecCoord]; exact hpos 0)
    (by rw [pairPartial_vecCoord, pairPartial_vecCoord]; exact hpos 1)
  have hΨ := MultijetSpace.hasMFDerivAt_comp_vecCoord (fun _ : Fin 2 => 2) p hL
  have : (ModelWithCorners.pi fun i : Fin 2 =>
      𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) ((fun _ : Fin 2 => 2) i))).Boundaryless :=
    ⟨range_eq_univ.2 fun x => ⟨x, rfl⟩⟩
  refine IsTransverseToSetAt.notMem_of_finrank_lt hT
    (isOpen_setOf_forall_differential_pos.mem_nhds hpos) hΨ.mdifferentiableAt
    (fun q hq => tangencyMap_vecCoord_eq_zero hq.1 hq.2) ?_ ?_ hpT
  · rw [hΨ.mfderiv]
    exact hLs
  · simp [Module.finrank_pi_fintype]

/-- The map `(x, y) ↦ ((y² - 1)², x)` is not generic. Its jets are transverse to the strata of
the jet spaces as those of the fold are, but it folds the plane along the lines `y = 1` and
`y = -1` onto the same line of the target: the points `(0, 1)` and `(0, -1)` are two fold points
with the same image and the same image line, so that the multijet of the map meets the tangency
locus `T`. -/
theorem not_isGenericPlaneMap_doubleFold :
    ¬ IsGenericPlaneMap (⟨fun p : ℝ × ℝ => ![(p.2 ^ 2 - 1) ^ 2, p.1], (contDiff_pi.2 fun i => by
      fin_cases i
      · exact ((contDiff_snd.pow 2).sub contDiff_const).pow 2
      · exact contDiff_fst).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) := by
  intro h
  have h' : IsGenericPlaneMap doubleFoldMap := h
  refine h'.range_fderiv_ne (x := (0, 1)) (y := (0, -1)) (by simp [Prod.ext_iff]; norm_num)
    (jet_doubleFoldMap_mem_planeStratumTwo 0 (by norm_num))
    (jet_doubleFoldMap_mem_planeStratumTwo 0 (by norm_num)) ?_ ?_
  · change (![((1 : ℝ) ^ 2 - 1) ^ 2, (0 : ℝ)] : Fin 2 → ℝ) = ![((-1 : ℝ) ^ 2 - 1) ^ 2, (0 : ℝ)]
    norm_num
  · rw [fderiv_doubleFoldMap, fderiv_doubleFoldMap]
    norm_num

end Manifold

end
