import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Perfect
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Direct images of vector bundles along finite schemes

For `X` finite over the field, for example a point, the direct image of a vector bundle on `X × S`
is a vector bundle on `S`. So it has resolutions near every point of `S`, and these pull back to
resolutions.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_resolution_of_isFinite`.
* `AlgebraicGeometry.DetCohomology.isQuasiIso_pullback_of_isFinite`.
-/

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsFinite f]
  {S : Over (Spec (.of k))} {E : (Total f S).Modules} {V : S.left.Opens}

variable (f) in
include f in
theorem isAffineOpen_top_of_isFinite : IsAffineOpen (⊤ : X.Opens) :=
  have := isAffine_of_isAffineHom f
  isAffineOpen_top X

/-- Over an affine open of the base the sections of a vector bundle form a finite module. -/
theorem finite_box_sections_of_isFinite (hE : E.IsVectorBundle) (hV : IsAffineOpen V) :
    Module.Finite Γ(S.left, V) Γ(E, box f S ⊤ V) := by
  let := boxAlgebra (f := f) (S := S) ⊤ V
  have hbox : box f S ⊤ V = pullback.snd f S.hom ⁻¹ᵁ V :=
    le_antisymm (fun x hx => hx.2) fun x hx => ⟨trivial, hx⟩
  have : Module.Finite Γ(S.left, V) Γ(Total f S, box f S ⊤ V) := by
    have h : ∀ (B : (Total f S).Opens) (hB : B = pullback.snd f S.hom ⁻¹ᵁ V),
        ((pullback.snd f S.hom).appLE V B hB.le).hom.Finite := by
      rintro _ rfl
      rw [Scheme.Hom.appLE_eq_app]
      exact (pullback.snd f S.hom).finite_app V hV
    exact h _ hbox
  have := hE.moduleFinite (isAffineOpen_box (S := S) (isAffineOpen_top_of_isFinite f) hV)
  have : IsScalarTower Γ(S.left, V) Γ(Total f S, box f S ⊤ V) Γ(E, box f S ⊤ V) :=
    .of_algebraMap_smul fun _ _ => rfl
  exact Module.Finite.trans Γ(Total f S, box f S ⊤ V) _

/-- Near every point of the base the direct image of a vector bundle has a resolution. -/
theorem exists_resolution_of_isFinite (hE : E.IsVectorBundle) (x : S.left) :
    ∃ W : S.left.affineOpens, x ∈ W.1 ∧ Nonempty (Resolution E W) := by
  obtain ⟨V, hV, hx, -⟩ :=
    Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens (show x ∈ (⊤ : S.left.Opens) from trivial)
  have htop := isAffineOpen_top_of_isFinite f
  have hinf : IsAffineOpen (⊤ ⊓ ⊤ : X.Opens) := by simpa using htop
  have := finite_box_sections_of_isFinite hE hV
  have := projective_box_sections hE htop hV
  have := projective_box_sections hE hinf hV
  let D := (pairDiff E V ⊤ ⊤).coprod (0 : (Fin 0 → Γ(S.left, V)) →ₗ[Γ(S.left, V)] _)
  have hD : Function.Surjective D := fun y => by
    refine ⟨((0, resSec E (box_mono (by simp) le_rfl) y), 0), (add_zero _).trans ?_⟩
    refine (congrArg₂ (· - ·) (resSec_resSec E _ (box_mono inf_le_right le_rfl) y)
      (map_zero (resBox (E := E) (V := V) (U := ⊤) (U' := ⊤ ⊓ ⊤) inf_le_left))).trans
        ((sub_zero _).trans ?_)
    exact ConcreteCategory.congr_hom (E.presheaf.map_id _) y
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property D LinearMap.id hD
  have hσ' : ∀ m, D (σ m) = m := LinearMap.congr_fun hσ
  let π := (LinearMap.id - σ.comp D).codRestrict (LinearMap.ker D) fun x => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, map_sub, hσ', sub_self]
  have hπ : π.comp (LinearMap.ker D).subtype = LinearMap.id := LinearMap.ext fun p =>
    Subtype.ext (by simp [π, show D p.1 = 0 from p.2])
  have : Module.Projective Γ(S.left, V) (LinearMap.ker D) := .of_split _ π hπ
  have : Module.Finite Γ(S.left, V) (LinearMap.ker D) :=
    .of_surjective π fun p => ⟨p, LinearMap.congr_fun hπ p⟩
  exact exists_resolution_nhds_of_ker (U₀ := ⟨⊤, htop⟩) (U₁ := ⟨⊤, htop⟩) hE (sup_idem _) hinf hV
    0 hD hx

/-- Pullbacks of resolutions are resolutions. -/
theorem isQuasiIso_pullback_of_isFinite (hE : E.IsVectorBundle) {S' : Over (Spec (.of k))}
    (φ : S' ⟶ S) (V : S.left.affineOpens) (a : Resolution E V) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) : (a.toFrame.pullback φ h).IsQuasiIso := by
  have := hE.isQuasicoherent
  have htop := isAffineOpen_top_of_isFinite f
  have : Module.Projective Γ(S.left, V.1) Γ(E, box f S (⊤ ⊓ ⊤) V.1) :=
    projective_box_sections hE (by simpa using htop) V.2
  exact isQuasiIso_pullback φ (U₀ := ⟨⊤, htop⟩) (U₁ := ⟨⊤, htop⟩) (sup_idem _) V.2 V'.2 h
    (Frame.restrict_self a.toFrame ▸ a.isQuasiIso V le_rfl)

end AlgebraicGeometry.DetCohomology
