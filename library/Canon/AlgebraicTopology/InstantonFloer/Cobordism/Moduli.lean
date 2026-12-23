import Canon.AlgebraicTopology.InstantonFloer.ChainComplex
import Canon.AlgebraicTopology.InstantonFloer.Moduli
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Orientation
/-!
# Configuration spaces and perturbed equations on cobordisms

Marked choices of bundle data and connections on a cobordism of links, the affine spaces of
connections and their quotients, and the perturbations of the equation of anti-self-dual connections
on the ends and along a cut.
-/

open Bundle
open scoped Manifold ContDiff

namespace InstantonFloer.Cobordism

variable {E H W E₁ H₁ Y₁ E₀ H₀ Y₀ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W] (I : ModelWithCorners ℝ E H)
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] [TopologicalSpace Y₁]
  [ChartedSpace H₁ Y₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace Y₀] [ChartedSpace H₀ Y₀] (I₀ : ModelWithCorners ℝ E₀ H₀)

variable {Bun 𝒞₁ 𝒞₀ B₁ B₀ 𝒜 Ω Ω' R₁ R₀ : Type} [AddCommGroup Ω] [Module ℝ Ω] [AddTorsor Ω 𝒜]
  [AddCommGroup Ω'] [Module ℝ Ω']

/-- A marked choice `(P', B₁', B₀')`: singular bundle data `P'` obtained from `P` by adding
instantons and monopoles, and gauge representatives `Bᵢ'` of `βᵢ` (`qᵢ Bᵢ' = βᵢ`).

`Bun`, `adm`, `𝒞ᵢ`, `Bᵢ`, `qᵢ` are unconstrained inputs. In the print's case:
- `Bun` is the type of pairs `(P', g')`, with `P'` singular bundle data on `(W, S)` and
  `g' : P' → P` the preferred identification off a finite set;
- `g'` is carried by the element of `Bun`, not by the proposition `adm`;
- `adm` says that `P'` arises from `P` by adding instantons and monopoles;
- `𝒞ᵢ` is the connections in `Pᵢ = P|(Yᵢ, Kᵢ)`, and `qᵢ` is the gauge-class map.
Nothing here ties them to `(W, S, P)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: qt-con-marked-bundle-data-and-interpolating-connection-on-a-cobordi. -/
structure MarkedChoice (adm : Bun → Prop) (q₁ : 𝒞₁ → B₁) (q₀ : 𝒞₀ → B₀) (β₁ : B₁) (β₀ : B₀) where
  /-- The singular bundle data `P'`. -/
  bundle : Bun
  /-- `P'` is admissible (obtained from `P` by adding instantons and monopoles). -/
  adm_bundle : adm bundle
  /-- The boundary connection `B₁'` on the incoming end. -/
  conn₁ : 𝒞₁
  /-- The boundary connection `B₀'` on the outgoing end. -/
  conn₀ : 𝒞₀
  /-- `B₁'` represents `β₁`: `q₁ B₁' = β₁`. -/
  q₁_conn₁ : q₁ conn₁ = β₁
  /-- `B₀'` represents `β₀`: `q₀ B₀' = β₀`. -/
  q₀_conn₀ : q₀ conn₀ = β₀

variable (res₁ : 𝒜 → R₁) (res₀ : 𝒜 → R₀) (pull₁ : 𝒞₁ → R₁) (pull₀ : 𝒞₀ → R₀)

/-- `A` interpolates from `B₁` to `B₀`: on the two collars (restrictions `resᵢ`) it is the
pull-back `pullᵢ Bᵢ` of `Bᵢ`. With `Bᵢ = Bᵢ'` this is the connection `A₀` on `P'`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: qt-con-marked-bundle-data-and-interpolating-connection-on-a-cobordi. -/
def IsInterpolating (B₁ : 𝒞₁) (B₀ : 𝒞₀) (A : 𝒜) : Prop :=
  res₁ A = pull₁ B₁ ∧ res₀ A = pull₀ B₀

/-- The affine space `C_k(P', A₀)` of connections `A` with `A - A₀ ∈ Ľ_{k,A₀}(W̌; Λ¹ ⊗ g_{P'})`,
the Sobolev space `L` being taken for the cylindrical-end metric: the translate `A₀ + L`, as for
the cylinder (`InstantonFloer.connectionSpace`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: qt-con-affine-space-of-connections-ck-p-a0-on-a-cobordism. -/
abbrev connectionSpace (A₀ : 𝒜) (L : Submodule ℝ Ω) : Set 𝒜 :=
  InstantonFloer.connectionSpace A₀ L

/-- End cutoffs: `φ = 1` on `[1, ∞)`, `φ = 0` near `t = 0`; `ψ` a bump supported in `[0, 1]`, not
identically zero (it carries the secondary perturbation `π'`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equations (16)-(17), §3.7.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
structure EndCutoffs where
  /-- The primary cutoff `φ`. -/
  φ : ℝ → ℝ
  /-- The secondary cutoff `ψ`. -/
  ψ : ℝ → ℝ
  /-- `φ` is smooth. -/
  contDiff_φ : ContDiff ℝ ∞ φ
  /-- `ψ` is smooth. -/
  contDiff_ψ : ContDiff ℝ ∞ ψ
  /-- `φ = 1` on `[1, ∞)`. -/
  φ_eq_one : ∀ t, 1 ≤ t → φ t = 1
  /-- `φ = 0` on `[0, δ)` for some `δ > 0`. -/
  φ_eq_zero : ∃ δ > 0, ∀ t ∈ Set.Ico 0 δ, φ t = 0
  /-- `ψ` is supported in `[0, 1]`. -/
  support_ψ : Function.support ψ ⊆ Set.Icc 0 1
  /-- `ψ` is not identically zero. -/
  ψ_ne_zero : ψ ≠ 0

/-- The perturbing term `φ(st) V̂_π(A) + ψ(st) V̂_{π'}(A)` on an end at time `t`: `s = 1` on an
outgoing end `[0, ∞) × Y`, `s = -1` on an incoming end `(-∞, 0] × Y`; `π'` is the secondary one.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equations (16)-(17), §3.7.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
def EndCutoffs.endTerm {U : Type} [AddCommGroup U] [Module ℝ U] (c : EndCutoffs) (s : ℝ)
    (V V' : ℝ → U) (t : ℝ) : U :=
  c.φ (s * t) • V t + c.ψ (s * t) • V' t

variable {U₁ U₀ Uc : Type} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₀] [Module ℝ U₀]
  [AddCommGroup Uc] [Module ℝ Uc]

/-- `V̂(A)` on `W̌`, equation (17): the end terms for `(π₁, π₁')` on `(-∞, 0] × Y₁` and
`(π₀, π₀')` on `[0, ∞) × Y₀`, extended by zero (`extᵢ`).

`extᵢ`, `Vᵢ` and `Vᵢ'` are unconstrained inputs. Without `IsEndExtension`, `ext₀` may read `φ` at
`t < 0`, where `EndCutoffs` does not constrain it. Whether `V̂(A)` is smooth cannot be said over the
abstract `Ω'`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equations (16)-(17), §3.7.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
def perturbation (c : EndCutoffs) (ext₁ : (ℝ → U₁) →ₗ[ℝ] Ω') (ext₀ : (ℝ → U₀) →ₗ[ℝ] Ω')
    (V₁ V₁' : 𝒜 → ℝ → U₁) (V₀ V₀' : 𝒜 → ℝ → U₀) (A : 𝒜) : Ω' :=
  ext₁ (c.endTerm (-1) (V₁ A) (V₁' A)) + ext₀ (c.endTerm 1 (V₀ A) (V₀' A))

/-- Auxiliary: the shape `curv A + pert A = 0`, shared by equation (16) and §3.9. `curv` and
`pert` are unconstrained inputs (`F_A^+` and `V̂` in the print's case); equation (16) itself, with
`pert` the perturbation `V̂` of (17), is `IsCobordismASD`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equations (16)-(17), §3.7
(auxiliary; the printed notion is `IsCobordismASD`).
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
def IsPerturbedASD (curv pert : 𝒜 → Ω') (A : 𝒜) : Prop := curv A + pert A = 0

/-- `V̂(A)` on `int(W) ∖ Y_c`: the terms of `perturbation` plus, for `π_c`, the end term with
`π'_{c,-}` on `(-ε, 0) × Y_c` (an outgoing end) and with `π'_{c,+}` on `(0, ε) × Y_c` (incoming).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.9, unnumbered (prose).
Catalogue: qt-con-perturbed-asd-equations-on-int-w-yc. -/
def cutPerturbation (c : EndCutoffs) (ext₁ : (ℝ → U₁) →ₗ[ℝ] Ω') (ext₀ : (ℝ → U₀) →ₗ[ℝ] Ω')
    (extm extp : (ℝ → Uc) →ₗ[ℝ] Ω') (V₁ V₁' : 𝒜 → ℝ → U₁) (V₀ V₀' : 𝒜 → ℝ → U₀)
    (Vc Vcm Vcp : 𝒜 → ℝ → Uc) (A : 𝒜) : Ω' :=
  perturbation c ext₁ ext₀ V₁ V₁' V₀ V₀' A + extm (c.endTerm 1 (Vc A) (Vcm A)) +
    extp (c.endTerm (-1) (Vc A) (Vcp A))

variable {𝒢 : Type} [Group 𝒢] [MulAction 𝒢 𝒜]

variable (𝒢₁ : Subgroup 𝒢) in
/-- `B_z(W, S, P; β₁, β₀) = C_k(P', A₀) / G_{k+1}(P', A₀)`, for `𝒢₁` the determinant-1 gauge group:
the cylinder's quotient `InstantonFloer.OrbitSpace` by the group `𝒢₁`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: qt-con-quotient-configuration-space-bz-w-s-p-1-0-for-a-cobordism. -/
abbrev ConfigurationSpace (A₀ : 𝒜) (L : Submodule ℝ Ω) : Type :=
  InstantonFloer.OrbitSpace 𝒢₁ A₀ L

variable (Gau : Bun → Bun → Type) (detOne : ∀ P P', Gau P P' → Prop)
  (act₁ : ∀ P P', Gau P P' → 𝒞₁ → 𝒞₁) (act₀ : ∀ P P', Gau P P' → 𝒞₀ → 𝒞₀)

/-- `(P', B₁', B₀') ≅ (P'', B₁'', B₀'')`: a determinant-1 (`detOne`) bundle map `u : P' → P''`
pulls back (`actᵢ`, on the ends) `Bᵢ''` to `Bᵢ'`.

`Gau`, `detOne` and `actᵢ` are unconstrained inputs. Without `IsGaugeGroupoid` the relation need
not be reflexive. `detOne P' P''` reads the identifications `g'`, `g''` carried in `Bun`.
`IsGaugeGroupoid` has no printed source.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: qt-def-isomorphism-of-marked-bundle-choices-and-the-class-z-on-a-co. -/
def MarkedChoice.Iso {adm : Bun → Prop} {q₁ : 𝒞₁ → B₁} {q₀ : 𝒞₀ → B₀} {β₁ : B₁} {β₀ : B₀}
    (c c' : MarkedChoice adm q₁ q₀ β₁ β₀) : Prop :=
  ∃ u : Gau c.bundle c'.bundle, detOne _ _ u ∧ act₁ _ _ u c'.conn₁ = c.conn₁ ∧
    act₀ _ _ u c'.conn₀ = c.conn₀

/-- The isomorphism classes `z = [P', B₁', B₀']` of marked choices.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: qt-def-isomorphism-of-marked-bundle-choices-and-the-class-z-on-a-co. -/
def MarkedChoice.Class (adm : Bun → Prop) (q₁ : 𝒞₁ → B₁) (q₀ : 𝒞₀ → B₀) (β₁ : B₁) (β₀ : B₀) :
    Type :=
  Quot (MarkedChoice.Iso Gau detOne act₁ act₀ (adm := adm) (q₁ := q₁) (q₀ := q₀) (β₁ := β₁)
    (β₀ := β₀))

variable (𝒢₁ : Subgroup 𝒢) in
/-- `M_z(W, S, P; β₁, β₀) ⊆ B_z(W, S, P; β₁, β₀)`, the classes of solutions of equation (16)
(`IsPerturbedASD curv pert`): the cylinder's `InstantonFloer.zeroClasses`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: qt-con-moduli-space-of-instantons-on-a-cobordism. -/
abbrev moduliSpace (A₀ : 𝒜) (L : Submodule ℝ Ω) (curv pert : 𝒜 → Ω') :
    Set (InstantonFloer.OrbitSpace 𝒢₁ A₀ L) :=
  InstantonFloer.zeroClasses 𝒢₁ A₀ L curv pert

variable {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- `M_z` is regular: `D_A` is surjective at every solution `A ∈ C_k(P', A₀)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: qt-def-regular-moduli-space-grading-and-fixed-grading-moduli-space. -/
def IsRegular (A₀ : 𝒜) (L : Submodule ℝ Ω) (curv pert : 𝒜 → Ω') (D : 𝒜 → E' →L[ℝ] F') : Prop :=
  ∀ A ∈ connectionSpace A₀ L, IsPerturbedASD curv pert A → Function.Surjective (D A)

/-- `gr_z(W, S, P; β₁, β₀)`, the index `dim ker - dim coker` of `D_{A₀}` (junk if not Fredholm):
the cylinder's `InstantonFloer.relativeGrading`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: qt-def-regular-moduli-space-grading-and-fixed-grading-moduli-space. -/
noncomputable abbrev grading (D : 𝒜 → E' →L[ℝ] F') (A₀ : 𝒜) : ℤ :=
  InstantonFloer.relativeGrading (fun A => (D A : E' →ₗ[ℝ] F')) A₀

/-- `M(W, S, P; β₁, β₀)_d = ⋃_{z : gr_z = d} M_z`, inside `Σ z, M_z` over classes `z : Z`. Each
class `z = [P', B₁', B₀']` has its own bundle `P'`, so its own connections `𝒜 z` (affine over
`Ω z`), self-dual forms `Ω' z`, equation `curv z + pert z = 0`, operators `D z` and gauge group
`𝒢₁ z`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: qt-def-regular-moduli-space-grading-and-fixed-grading-moduli-space. -/
def fixedGradingModuliSpace {Z : Type} {𝒜 Ω Ω' 𝒢 E' F' : Z → Type} [∀ z, AddCommGroup (Ω z)]
    [∀ z, Module ℝ (Ω z)] [∀ z, AddTorsor (Ω z) (𝒜 z)] [∀ z, AddCommGroup (Ω' z)]
    [∀ z, Module ℝ (Ω' z)] [∀ z, Group (𝒢 z)] [∀ z, MulAction (𝒢 z) (𝒜 z)]
    [∀ z, NormedAddCommGroup (E' z)] [∀ z, NormedSpace ℝ (E' z)] [∀ z, NormedAddCommGroup (F' z)]
    [∀ z, NormedSpace ℝ (F' z)] (𝒢₁ : ∀ z, Subgroup (𝒢 z)) (A₀ : ∀ z, 𝒜 z)
    (L : ∀ z, Submodule ℝ (Ω z)) (curv pert : ∀ z, 𝒜 z → Ω' z)
    (D : ∀ z, 𝒜 z → E' z →L[ℝ] F' z) (d : ℤ) :
    Set (Σ z, moduliSpace (𝒢₁ z) (A₀ z) (L z) (curv z) (pert z)) :=
  {m | grading (D m.1) (A₀ m.1) = d}

/-- The orientations of `det T = Λ^max ker T ⊗ (Λ^max coker T)^*`, as orientations of
`ker T × coker T` (a two-element set when both are finite-dimensional). Convention: ker first,
then coker; swapping them changes the comparison with `det T` by `(-1)^(dim ker T · dim coker T)`.
If `ker T` or `coker T` is infinite-dimensional, `finrank` is 0 and the value is the junk
`Orientation` over `Fin 0`, not the print's. Users must carry Fredholmness of `T`;
`OrientationSet` and `IOrientation` do not ask for it, so statements over them
carry it.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.8, unnumbered (prose).
Catalogue: qt-def-orientation-set-w-s-p-of-a-cobordism. -/
abbrev DetOrientation (T : E' →L[ℝ] F') : Type :=
  Orientation ℝ (LinearMap.ker (T : E' →ₗ[ℝ] F') × (F' ⧸ LinearMap.range (T : E' →ₗ[ℝ] F')))
    (Fin (Module.finrank ℝ
      (LinearMap.ker (T : E' →ₗ[ℝ] F') × (F' ⧸ LinearMap.range (T : E' →ₗ[ℝ] F')))))

/-- `Λ(W, S, P)`: the orientations of `det D_{A_θ}`, `A_θ` interpolating from `Θ₁` to `Θ₀`.
`Θ₁`, `Θ₀` and `D` are unconstrained inputs. The page (p. 39) fixes them: `Θᵢ` represent the
basepoints `θᵢ` of the auxiliary data, and `D_A` is the gauge-fixed linearization of the
left-hand side of (16), Fredholm on the weighted Sobolev spaces (11). Nothing here ties `D` to
`curv` or `pert`, or asks that `D Aθ` be Fredholm. If `ker × coker` is infinite-dimensional,
`finrank` is 0 and the value is not the print's. This is the printed `Λ(W, S, P)` only for the
page's operator. Independence of `Aθ` is neither asked nor proved. Statements about it are to
carry the Fredholm hypothesis.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.8, unnumbered (prose).
Catalogue: qt-def-orientation-set-w-s-p-of-a-cobordism. -/
abbrev OrientationSet (Θ₁ : 𝒞₁) (Θ₀ : 𝒞₀) (D : 𝒜 → E' →L[ℝ] F')
    (Aθ : {A // IsInterpolating res₁ res₀ pull₁ pull₀ Θ₁ Θ₀ A}) : Type :=
  DetOrientation (D Aθ)

/-- An I-orientation of `(W, S, P)`: an element of `Λ(W, S, P)`; this is `OrientationSet`
itself. `D`, `Θ₁` and `Θ₀` are unconstrained inputs, as declared at `OrientationSet`. This is
the printed I-orientation only when `D` is the operator `D_A` of the print and `Θᵢ` represent
the basepoints `θᵢ`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Definition 3.9.
Catalogue: qt-def-i-orientation-of-a-cobordism. -/
abbrev IOrientation (Θ₁ : 𝒞₁) (Θ₀ : 𝒞₀) (D : 𝒜 → E' →L[ℝ] F')
    (Aθ : {A // IsInterpolating res₁ res₀ pull₁ pull₀ Θ₁ Θ₀ A}) : Type :=
  OrientationSet res₁ res₀ pull₁ pull₀ Θ₁ Θ₀ D Aθ

end InstantonFloer.Cobordism
