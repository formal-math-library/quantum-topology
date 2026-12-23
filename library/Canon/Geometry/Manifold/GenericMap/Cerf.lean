import Canon.Geometry.Manifold.Jet.ThomBoardman
import Canon.Geometry.Manifold.GenericMap.Singularity
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Jet conditions on paths of functions and on maps into `ℝ² × I`

Following Cerf theory in the form of Schommer-Pries, a path of functions on a manifold `X` is a
map `X × I → ℝ × I` which nowhere stands still in time, `I = [0, 1]`. For a surface `Σ` the maps
`Σ × I → ℝ² × I` are sorted by a refinement of the Thom–Boardman strata of their jets, which
takes the two projections `ℝ² × I → ℝ × I → I` into account.

## Main definitions

* `Manifold.JetSpace.distinguishedOpen`: the 1-jets of maps `X × I → ℝ × I` with nonzero time
  derivative of the component in `I`.
* `Manifold.mapsNearPaths`: the smooth maps all of whose 1-jets lie there.
* `Manifold.JetSpace.strata3D`: the 28 strata of the 4-jets of maps into `ℝ² × I`.

The projection `ℝ² × I → ℝ × I` forgets the first coordinate of `ℝ²`. The strata are computed
in the coordinates `(y₀, y₁, t)` of `ℝ² × I` (`Manifold.spaceTimeModel`); the helper
`Manifold.JetSpace.strataInCoordinates` makes sense for every target modelled on `ℝ³`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The smooth maps whose `k`-jets all lie in `O`. -/
def mapsWithJetIn {k : ℕ} (O : Set (JetSpace I I' M N k)) : Set C^∞⟮I, M; I', N⟯ :=
  {F | ∀ x, jet I I' k F x ∈ O}

namespace JetSpace

variable {I I'}

/-- The 1-jets of maps on `M × I` whose differential, followed by the functional `τ`, does not
vanish on the time vector `∂t` of `I`. -/
def timeSubmersive (τ : E' →L[ℝ] ℝ) :
    Set (JetSpace (I.prod (𝓡∂ 1)) I' (M × unitInterval) N 1) :=
  {σ | τ (differential le_rfl σ
    ((0 : E), (1 : TangentSpace (𝓡∂ 1) (ends (I.prod (𝓡∂ 1)) I' σ).1.2))) ≠ 0}

/-- The distinguished open subset `O` of `J¹(X × I, ℝ × I)`, `I = [0, 1]`: the 1-jets whose
component in the tangent line of the factor `I` of the target is nonzero on the vector `∂t` of
the factor `I` of the source. It is the preimage, under the map to `J¹(X × I, I)` induced by the
projection, of the 1-jets that do not vanish on `∂t`.

See more: schommer-pries-thesis-2d-extended-tqft p.41
See more: schommer-pries-thesis-2d-extended-tqft p.42; schommer-pries-thesis-2d-extended-tqft p.41
Convention: `X` is any charted space over a normed space, so corners are allowed. -/
def distinguishedOpen :
    Set (JetSpace (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod (𝓡∂ 1)) (M × unitInterval) (ℝ × unitInterval) 1) :=
  timeSubmersive ((EuclideanSpace.proj (0 : Fin 1)).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))))

/-- The second derivative of a 2-jet as a map `A → Hom(B, coker dσ)`, for subspaces `A`, `B` of
the tangent space of the source. -/
def secondDerivativeOn (A B : Submodule ℝ E) (σ : JetSpace I I' M N 2) :
    A →ₗ[ℝ] B →ₗ[ℝ] Cokernel one_le_two σ :=
  let D := iteratedDerivative 2 le_rfl σ
  LinearMap.mk₂ ℝ (fun u v => Submodule.mkQ _ (D ![(u : E), v]))
    (fun u₁ u₂ v => by rw [← map_add]; exact congrArg _ (D.cons_add ![(v : E)] u₁ u₂))
    (fun c u v => by rw [← map_smul]; exact congrArg _ (D.cons_smul ![(v : E)] c u))
    (fun u v₁ v₂ => by rw [← map_add]; exact congrArg _ ((D.curryLeft u).cons_add ![] v₁ v₂))
    (fun c u v => by rw [← map_smul]; exact congrArg _ ((D.curryLeft u).cons_smul ![] c v))

/-- The intrinsic fourth derivative of a 4-jet along a vector `v`: the fourth derivative,
corrected by two chosen preimages `w`, `b` under the differential, in the cokernel. It is used
only where such preimages exist, and there, on a three-dimensional source, the class does not
depend on them. -/
def intrinsicFourthDerivative (σ : JetSpace I I' M N 4) (v : E) : Cokernel (by norm_num) σ :=
  let D (n : ℕ) (h : n ≤ 4) := iteratedDerivative n h σ
  let w := Classical.epsilon fun w => differential (by norm_num) σ w = D 2 (by norm_num) ![v, v]
  let b := Classical.epsilon fun b => differential (by norm_num) σ b =
    -(D 3 (by norm_num) ![v, v, v] - (3 : ℝ) • D 2 (by norm_num) ![v, w])
  Submodule.mkQ _ (D 4 le_rfl ![v, v, v, v] - (6 : ℝ) • D 3 (by norm_num) ![v, v, w] +
    (3 : ℝ) • D 2 (by norm_num) ![w, w] + (4 : ℝ) • D 2 (by norm_num) ![v, b])

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The stratum `S_{1,1,r}` of 3-jets. -/
def boardmanStratumThree (r : ℕ) : Set (JetSpace I I' M N 3) :=
  {σ | truncate (by norm_num) σ ∈ boardmanStratum 1 1 ∧ Module.finrank ℝ (Submodule.span ℝ
    (intrinsicThirdDerivative σ '' ((LinearMap.ker (intrinsicSecondDerivative (by norm_num) σ)).map
      (kernel (by norm_num) σ).subtype : Set E))) + r = 1}

/-- The stratum `S_{1,1,1,r}` of 4-jets. -/
def boardmanStratumFour (r : ℕ) : Set (JetSpace I I' M N 4) :=
  {σ | truncate (by norm_num) σ ∈ boardmanStratumThree 1 ∧ Module.finrank ℝ (Submodule.span ℝ
    (intrinsicFourthDerivative σ '' ((((LinearMap.ker (intrinsicSecondDerivative (by norm_num)
      σ)).map (kernel (by norm_num) σ).subtype : Set E)) ∩
        {v | intrinsicThirdDerivative (truncate (by norm_num) σ) v = 0}))) + r = 1}

section Coordinates

variable {I' : ModelWithCorners ℝ (Fin 3 → ℝ) H'}

/-- The first-order type `S_(r,s,t)` in coordinates `(y₀, y₁, y₂)` of the target: `r`, `s`, `t`
are the coranks of the differential followed by `(y₀, y₁, y₂) ↦ y₂`, followed by
`(y₀, y₁, y₂) ↦ (y₁, y₂)`, and of the differential. -/
def flagStratum (r s t : ℕ) : Set (JetSpace I I' M N 1) :=
  {σ | ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (differential le_rfl σ) :
      E →ₗ[ℝ] ℝ) ∈ LinearMap.corankLocus ℝ E ℝ r ∧
    ((ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj i.succ :
      (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp (differential le_rfl σ) : E →ₗ[ℝ] Fin 2 → ℝ) ∈
      LinearMap.corankLocus ℝ E (Fin 2 → ℝ) s} ∩ thomBoardmanStratum t

/-- The second-order type `(a, b)` over `S_(0,0,1)`: the coranks of the second derivative on
`K₂ × K₁` and on `K₁ × K₁`, where `K₁ = ker dσ ⊆ K₂ = ker d(y₂σ)`. -/
def foldFlagStratum (a b : ℕ) : Set (JetSpace I I' M N 2) :=
  {σ | truncate one_le_two σ ∈ flagStratum 0 0 1 ∧
    let K₂ := LinearMap.ker ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (differential one_le_two σ) : E →ₗ[ℝ] ℝ)
    let K₁ := kernel one_le_two σ
    secondDerivativeOn K₂ K₁ σ ∈ LinearMap.corankLocus ℝ K₂ (K₁ →ₗ[ℝ] Cokernel one_le_two σ) a ∧
    secondDerivativeOn K₁ K₁ σ ∈ LinearMap.corankLocus ℝ K₁ (K₁ →ₗ[ℝ] Cokernel one_le_two σ) b}

/-- The second-order type `(a, b, c)` over `S_(0,1,1)`: the coranks of the second derivative on
`K₂ × K₂`, `K₂ × K₁` and `K₁ × K₁`, where `K₁ = ker dσ ⊆ K₂ = ker d((y₁, y₂)σ)`. -/
def morseFlagStratum (a b c : ℕ) : Set (JetSpace I I' M N 2) :=
  {σ | truncate one_le_two σ ∈ flagStratum 0 1 1 ∧
    let K₂ := LinearMap.ker ((ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj
      i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp (differential one_le_two σ) : E →ₗ[ℝ] Fin 2 → ℝ)
    let K₁ := kernel one_le_two σ
    secondDerivativeOn K₂ K₂ σ ∈ LinearMap.corankLocus ℝ K₂ (K₂ →ₗ[ℝ] Cokernel one_le_two σ) a ∧
    secondDerivativeOn K₂ K₁ σ ∈ LinearMap.corankLocus ℝ K₂ (K₁ →ₗ[ℝ] Cokernel one_le_two σ) b ∧
    secondDerivativeOn K₁ K₁ σ ∈ LinearMap.corankLocus ℝ K₁ (K₁ →ₗ[ℝ] Cokernel one_le_two σ) c}

/-- The split of `S_(0,1,1),(1,0,0)` by the cubic term along the degenerate line of the second
derivative on `K₂`: `r = 0` where it is nonzero, `r = 1` where it vanishes. -/
def morseRelationStratum (r : ℕ) : Set (JetSpace I I' M N 3) :=
  {σ | truncate (by norm_num) σ ∈ morseFlagStratum 1 0 0 ∧
    let K₂ := LinearMap.ker ((ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj
      i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp (differential (by norm_num) σ) : E →ₗ[ℝ] Fin 2 → ℝ)
    Module.finrank ℝ (Submodule.span ℝ (intrinsicThirdDerivative σ ''
      ((LinearMap.ker (secondDerivativeOn K₂ K₂ (truncate (by norm_num) σ))).map K₂.subtype :
        Set E))) + r = 1}

/-- The stratum `S_(1,1,1),0`. -/
def morse3DStratum : Set (JetSpace I I' M N 2) :=
  truncate one_le_two ⁻¹' flagStratum 1 1 1 ∩ boardmanStratum 1 0

/-- The stratum `S_(0,0,1),(0,1),1,0`. -/
def swallowtailStratum : Set (JetSpace I I' M N 4) :=
  truncate (by norm_num) ⁻¹' foldFlagStratum 0 1 ∩ boardmanStratumFour 0

/-- The refined strata of the 4-jets of maps into a target with coordinates `(y₀, y₁, y₂)`,
each pulled back to the 4-jets. -/
def strataInCoordinates : Set (Set (JetSpace I I' M N 4)) :=
  (truncate (by norm_num) ⁻¹' ·) '' {thomBoardmanStratum 0, thomBoardmanStratum 1,
    thomBoardmanStratum 2, thomBoardmanStratum 3, flagStratum 0 0 1, flagStratum 0 1 1,
    flagStratum 1 1 1} ∪ (truncate (by norm_num) ⁻¹' ·) '' {foldFlagStratum 0 0,
    foldFlagStratum 0 1, foldFlagStratum 1 1, morse3DStratum, truncate one_le_two ⁻¹'
    flagStratum 1 1 1 ∩ boardmanStratum 1 1, morseFlagStratum 0 0 1, morseFlagStratum 0 0 0,
    morseFlagStratum 1 0 0, morseFlagStratum 1 0 1, morseFlagStratum 1 1 1,
    morseFlagStratum 2 1 1} ∪
  {S | ∃ A ∈ ({foldFlagStratum 0 1, foldFlagStratum 1 1, morseFlagStratum 0 0 1} :
    Set (Set (JetSpace I I' M N 2))), ∃ r ≤ 1,
      S = truncate (by norm_num) ⁻¹' A ∩ truncate (by norm_num) ⁻¹' boardmanStratumThree r} ∪
  {S | ∃ r ≤ 1, S = truncate (by norm_num) ⁻¹' morseRelationStratum r} ∪
  {S | ∃ r ≤ 1, S = truncate (by norm_num) ⁻¹' foldFlagStratum 0 1 ∩ boardmanStratumFour r}

end Coordinates

end JetSpace

/-- The coordinates `(y₀, y₁, t)` on the model space of `ℝ² × I`. -/
def spaceTimeCoordinates : ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Fin 3 → ℝ) :=
  ({ toFun := fun p => ![p.1 0, p.1 1, p.2 0]
     map_add' := fun p q => by ext i; fin_cases i <;> simp
     map_smul' := fun c p => by ext i; fin_cases i <;> simp
     invFun := fun v => (![v 0, v 1], EuclideanSpace.single 0 (v 2))
     left_inv := fun p => by ext i <;> fin_cases i <;> simp
     right_inv := fun v => by ext i; fin_cases i <;> simp } :
    ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] (Fin 3 → ℝ)).toContinuousLinearEquiv

/-- The product model of `ℝ² × I` read in the coordinates `(y₀, y₁, t)`. -/
def spaceTimeModel :
    ModelWithCorners ℝ (Fin 3 → ℝ) (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) :=
  (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡∂ 1)).transContinuousLinearEquiv spaceTimeCoordinates

variable {I} in
/-- The refined Thom–Boardman stratification of the jets of maps into `ℝ² × I`, `I = [0, 1]`:
the 28 strata, each as a set of 4-jets. A stratum `S_(r,s,t)` records the coranks of `d(p²F)`,
`d(pF)` and `dF`, where `p : ℝ² × I → ℝ × I` and `p² : ℝ² × I → I` are the projections; the
finer ones record the coranks of the second derivative on the kernels of these differentials,
the Boardman symbols `S_{1,1,i}`, `S_{1,1,1,j}`, and for `S_(0,1,1),(1,0,0)` the vanishing of
the cubic term along the degenerate line.

See more: schommer-pries-thesis-2d-extended-tqft p.53
See more: schommer-pries-thesis-2d-extended-tqft p.54
See more: schommer-pries-thesis-2d-extended-tqft p.52; schommer-pries-thesis-2d-extended-tqft p.53
Convention: `p` forgets the first coordinate of `ℝ²`; the source is any charted space over a three-dimensional space, the intended one being `Σ × I` for a surface `Σ`. In this dimension the strata do not depend on the preimages chosen in the intrinsic fourth derivative. -/
@[nolint unusedArguments]
def JetSpace.strata3D [FiniteDimensional ℝ E] (_hdim : Module.finrank ℝ E = 3) :
    Set (Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 4)) :=
  JetSpace.strataInCoordinates

/-- `M(O)`: the smooth maps `F : X × I → ℝ × I` whose 1-jets all lie in the distinguished open
subset, that is, with `∂g/∂t` nowhere zero, `g` the component of `F` in `I`.

See more: schommer-pries-thesis-2d-extended-tqft p.41
See more: schommer-pries-thesis-2d-extended-tqft p.42; schommer-pries-thesis-2d-extended-tqft p.41
Convention: `X` is any charted space over a normed space. -/
def mapsNearPaths :
    Set C^∞⟮I.prod (𝓡∂ 1), M × unitInterval; 𝓘(ℝ).prod (𝓡∂ 1), ℝ × unitInterval⟯ :=
  mapsWithJetIn _ _ JetSpace.distinguishedOpen

end Manifold
