import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.Resolution
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Bundle
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Charts
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Kernel
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# The direct image of a vector bundle is perfect

For a curve covered by two charts with inverse coordinates and a vector bundle on `X × S`, every
point of `S` has an affine neighbourhood over which `Rp_*E` has a resolution by finite free
modules, and the pullback of a resolution along a map of bases is a resolution.

## Main statements

* `AlgebraicGeometry.DetCohomology.projective_box_sections`.
* `AlgebraicGeometry.DetCohomology.exists_resolution_nhds`.
* `AlgebraicGeometry.DetCohomology.isQuasiIso_pullback_resolution`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands.Picard
open ClassicalLanglands.DetCohomology.Lattice

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E : (Total f S).Modules} {U : X.Opens} {V : S.left.Opens}

/-- The sections of a vector bundle on the product of two affine opens are projective over the
functions on the second. -/
theorem projective_box_sections (hE : E.IsVectorBundle) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) : Module.Projective Γ(S.left, V) Γ(E, box f S U V) := by
  let := boxAlgebra (f := f) U V
  have := free_box (f := f) hU hV
  have := hE.projective (isAffineOpen_box hU hV)
  have : IsScalarTower Γ(S.left, V) Γ(Total f S, box f S U V) Γ(E, box f S U V) :=
    .of_algebraMap_smul fun _ _ => rfl
  exact projective_trans (B := Γ(Total f S, box f S U V))

theorem Frame.restrict_self (a : Frame E V) : a.restrict le_rfl = a := by
  simp only [Frame.restrict]
  congr 1
  · simp [resFun]
  · funext i U
    simp [restrict₀, resSec]
  · funext i U U'
    simp [restrict₁, resSec]

/-- If finitely many sections on the overlap make the Čech complex of two affine opens over `V`
surjective with a finite projective kernel, the direct image has a resolution near every point
of `V`. -/
theorem exists_resolution_nhds_of_ker [IsSeparated f] (hE : E.IsVectorBundle)
    {U₀ U₁ : X.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤) (hU : IsAffineOpen (U₀.1 ⊓ U₁.1))
    (hV : IsAffineOpen V) {n : ℕ}
    (ψ : (Fin n → Γ(S.left, V)) →ₗ[Γ(S.left, V)] Γ(E, box f S (U₀.1 ⊓ U₁.1) V))
    (hψ : Function.Surjective ((pairDiff E V U₀.1 U₁.1).coprod ψ))
    [Module.Finite Γ(S.left, V) (LinearMap.ker ((pairDiff E V U₀.1 U₁.1).coprod ψ))]
    [Module.Projective Γ(S.left, V) (LinearMap.ker ((pairDiff E V U₀.1 U₁.1).coprod ψ))]
    {x : S.left} (hx : x ∈ V) : ∃ W : S.left.affineOpens, x ∈ W.1 ∧ Nonempty (Resolution E W) := by
  have := hE.isQuasicoherent
  have := projective_box_sections hE hU hV
  obtain ⟨g, hg, hres⟩ := exists_nonempty_res_nhds ψ hψ (hV.primeIdealOf ⟨x, hx⟩)
  let W : S.left.affineOpens := ⟨S.left.basicOpen g, hV.basicOpen g⟩
  have hle : W.1 ≤ V := S.left.basicOpen_le g
  have hxW : x ∈ W.1 := by
    have : hV.primeIdealOf ⟨x, hx⟩ ∈ hV.fromSpec ⁻¹ᵁ S.left.basicOpen g := by
      rw [hV.fromSpec_preimage_basicOpen]
      exact hg
    have h : hV.fromSpec (hV.primeIdealOf ⟨x, hx⟩) ∈ S.left.basicOpen g := this
    rwa [hV.fromSpec_primeIdealOf] at h
  have := projective_box_sections hE hU W.2
  obtain ⟨b⟩ := hres Γ(S.left, W.1) (hV.isLocalization_basicOpen g) _ _
    (pairDiff E W.1 U₀.1 U₁.1) (pairRes U₀.1 U₁.1 hle) (resSec E (box_mono le_rfl hle))
    ((isBaseChangeMap_resSec E U₀.2 hV W.2 hle).prodMap
      (isBaseChangeMap_resSec E U₁.2 hV W.2 hle))
    (isBaseChangeMap_resSec E hU hV W.2 hle) (pairDiff_pairRes U₀.1 U₁.1 hle)
  exact ⟨W, hxW, exists_resolution hcov W b⟩

variable [IsIntegral X] [IsSeparated f] (C : TwoChartCover f)

include C in
/-- Near every point of the base the direct image of a vector bundle has a resolution. -/
theorem exists_resolution_nhds (hE : E.IsVectorBundle) (x : S.left) :
    ∃ W : S.left.affineOpens, x ∈ W.1 ∧ Nonempty (Resolution E W) := by
  obtain ⟨V, hV, hx, -⟩ :=
    Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens (show x ∈ (⊤ : S.left.Opens) from trivial)
  have := hE.isQuasicoherent
  have hU : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  let := polyModule (E := E) C.t V
  let := polyModule (E := E) C.s V
  have := polyModule_isScalarTower (E := E) C.t V
  have := polyModule_isScalarTower (E := E) C.s V
  have := hE.moduleFinite (isAffineOpen_box (f := f) C.isAffineOpen₀ hV)
  have := hE.projective (isAffineOpen_box (f := f) C.isAffineOpen₀ hV)
  have := hE.moduleFinite (isAffineOpen_box (f := f) C.isAffineOpen₁ hV)
  have := hE.projective (isAffineOpen_box (f := f) C.isAffineOpen₁ hV)
  obtain ⟨_, hP₀⟩ := finite_projective_polyModule (E := E) C.isAffineOpen₀ hV C.finite₀
    C.transcendental₀
  obtain ⟨_, hP₁⟩ := finite_projective_polyModule (E := E) C.isAffineOpen₁ hV C.finite₁
    C.transcendental₁
  have := projective_box_sections hE hU hV
  have h₀ := (isChart_resBox C.isAffineOpen₀ hV inf_le_left C.t C.basicOpen_t rfl C.mul_eq_one
    hP₀).neg
  have h₁ : IsChart (shiftEquiv E V _ _ C.mul_eq_one).symm
      (resBox (E := E) (V := V) (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)) :=
    isChart_resBox C.isAffineOpen₁ hV inf_le_right C.s C.basicOpen_s rfl
      ((mul_comm _ _).trans C.mul_eq_one) hP₁
  obtain ⟨n, ψ, hψ⟩ := exists_surjective_coprod h₀ h₁
  obtain ⟨_, _⟩ := finite_projective_ker h₀ h₁ ψ hψ
  rw [← pairDiff_eq_coprod E V C.U₀ C.U₁] at hψ
  have hker : LinearMap.ker ((pairDiff E V C.U₀ C.U₁).coprod ψ) = _ :=
    congrArg (fun d => LinearMap.ker (LinearMap.coprod d ψ)) (pairDiff_eq_coprod E V C.U₀ C.U₁)
  have : Module.Finite Γ(S.left, V) (LinearMap.ker ((pairDiff E V C.U₀ C.U₁).coprod ψ)) := by
    rw [hker]; assumption
  have : Module.Projective Γ(S.left, V) (LinearMap.ker ((pairDiff E V C.U₀ C.U₁).coprod ψ)) := by
    rw [hker]; assumption
  exact exists_resolution_nhds_of_ker (U₀ := ⟨C.U₀, C.isAffineOpen₀⟩)
    (U₁ := ⟨C.U₁, C.isAffineOpen₁⟩) hE C.sup_eq_top hU hV ψ hψ hx

omit [IsIntegral X] in
include C in
/-- Pullbacks of resolutions are resolutions. -/
theorem isQuasiIso_pullback_resolution (hE : E.IsVectorBundle) {S' : Over (Spec (.of k))}
    (φ : S' ⟶ S) (V : S.left.affineOpens) (a : Resolution E V) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) : (a.toFrame.pullback φ h).IsQuasiIso := by
  have := hE.isQuasicoherent
  have : Module.Projective Γ(S.left, V.1) Γ(E, box f S (C.U₀ ⊓ C.U₁) V.1) :=
    projective_box_sections hE (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) V.2
  exact isQuasiIso_pullback φ (U₀ := ⟨C.U₀, C.isAffineOpen₀⟩) (U₁ := ⟨C.U₁, C.isAffineOpen₁⟩)
    C.sup_eq_top V.2 V'.2 h (Frame.restrict_self a.toFrame ▸ a.isQuasiIso V le_rfl)

end AlgebraicGeometry.DetCohomology
