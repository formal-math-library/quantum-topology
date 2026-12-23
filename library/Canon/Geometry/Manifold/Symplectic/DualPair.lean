import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Geometry.Manifold.TwoFormPullback
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Submersion

open Set Function CategoryTheory
open scoped Manifold ContDiff RightActions

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The bracket `{f, g}(x) = π_x(df_x, dg_x)` of a bivector field `π`.
See more: fock-goncharov-quantum-dilogarithm, §1.3, unnumbered.
Catalogue: qt-def-hamiltonian-flow. -/
def bivectorBracket (π : (x : M) → (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ)
    (f g : M → ℝ) : M → ℝ := fun x =>
  π x ![mfderiv I 𝓘(ℝ, ℝ) f x, mfderiv I 𝓘(ℝ, ℝ) g x]

/-- The Hamiltonian flow of `h` for the bivector field `π`: a map `φ : ℝ → M → M` with `φ₀ = id`
along which every smooth function `g` evolves by `d/dt g(φₜ x) = {h, g}(φₜ x)` (in coordinates
`y_i`, the system `dy_i/dt = {h, y_i}`).
See more: fock-goncharov-quantum-dilogarithm, §1.3, unnumbered.
Catalogue: qt-def-hamiltonian-flow. -/
structure HamiltonianFlow (π : (x : M) → (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ)
    (h : M → ℝ) where
  toFun : ℝ → M → M
  map_zero : ∀ x, toFun 0 x = x
  hasDerivAt : ∀ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g → ∀ x t,
    HasDerivAt (fun s => g (toFun s x)) (bivectorBracket I π h g (toFun t x)) t

variable (M) in
/-- A Poisson structure on `M`: a bivector field whose bracket preserves smooth functions and
satisfies the Jacobi identity on them.
See more: korinman-stated-skein-survey, Definition 4.14.
Catalogue: qt-def-dual-pair-weinstein. -/
structure PoissonStructure where
  /-- The Poisson bivector `π_x ∈ ⋀² T_x M`. -/
  bivector : (x : M) → (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ
  contMDiff_bracket : ∀ f g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ContMDiff I 𝓘(ℝ, ℝ) ∞ g →
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (bivectorBracket I bivector f g)
  jacobi : ∀ f g k : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ContMDiff I 𝓘(ℝ, ℝ) ∞ g →
    ContMDiff I 𝓘(ℝ, ℝ) ∞ k → bivectorBracket I bivector f (bivectorBracket I bivector g k) +
      bivectorBracket I bivector g (bivectorBracket I bivector k f) +
      bivectorBracket I bivector k (bivectorBracket I bivector f g) = 0

/-- The pullback `f*(O(N)) = {u ∘ f | u ∈ C^∞(N)}` of the smooth functions along `f : M → N`.
See more: korinman-stated-skein-survey, Definition 4.14.
Catalogue: qt-def-dual-pair-weinstein. -/
def pullbackSmoothFunctions {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N] (J : ModelWithCorners ℝ E' H')
    (f : M → N) : Set (M → ℝ) :=
  (· ∘ f) '' {u | ContMDiff J 𝓘(ℝ, ℝ) ∞ u}

/-- The orthogonal `A^⊥ = {f ∈ O(M) | {f, a} = 0 for all a ∈ A}` of a set `A` of functions under
a Poisson bracket (of a Poisson structure, or of a symplectic form).
See more: korinman-stated-skein-survey, Definition 4.14.
Catalogue: qt-def-dual-pair-weinstein. -/
def poissonOrthogonal (bracket : (M → ℝ) → (M → ℝ) → M → ℝ) (A : Set (M → ℝ)) : Set (M → ℝ) :=
  {f | ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ ∀ a ∈ A, bracket f a = 0}

end Manifold

open Manifold

variable {E H M EX HX X EY HY Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] [TopologicalSpace X]
  [ChartedSpace HX X] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  [TopologicalSpace Y] [ChartedSpace HY Y]

/-- A dual pair `X ← Z → Y` (Weinstein): Poisson maps `f : Z → X`, `g : Z → Y` out of the
symplectic manifold `(Z, σ)`, each a surjective submersion, with `f*(O(X))^⊥ = g*(O(Y))` and
`g*(O(Y))^⊥ = f*(O(X))` under the Poisson bracket of `σ`.
See more: korinman-stated-skein-survey, Definition 4.14.
Catalogue: qt-def-dual-pair-weinstein. -/
structure SymplecticForm.IsDualPair {IX : ModelWithCorners ℝ EX HX} {IY : ModelWithCorners ℝ EY HY}
    [IsManifold I ∞ M] (σ : SymplecticForm I M) (PX : PoissonStructure IX X)
    (PY : PoissonStructure IY Y)
    (f : M → X) (g : M → Y) : Prop where
  surjective_left : Surjective f
  isSubmersion_left : IsSubmersion I IX ∞ f
  surjective_right : Surjective g
  isSubmersion_right : IsSubmersion I IY ∞ g
  poisson_left : ∀ u v : X → ℝ, ContMDiff IX 𝓘(ℝ, ℝ) ∞ u → ContMDiff IX 𝓘(ℝ, ℝ) ∞ v →
    σ.poissonBracket (u ∘ f) (v ∘ f) = bivectorBracket IX PX.bivector u v ∘ f
  poisson_right : ∀ u v : Y → ℝ, ContMDiff IY 𝓘(ℝ, ℝ) ∞ u → ContMDiff IY 𝓘(ℝ, ℝ) ∞ v →
    σ.poissonBracket (u ∘ g) (v ∘ g) = bivectorBracket IY PY.bivector u v ∘ g
  orthogonal_left : poissonOrthogonal I σ.poissonBracket (pullbackSmoothFunctions IX f) =
    pullbackSmoothFunctions IY g
  orthogonal_right : poissonOrthogonal I σ.poissonBracket (pullbackSmoothFunctions IY g) =
    pullbackSmoothFunctions IX f

section ContMDiffPrincipalBundle

variable {EP HP EM HM EG HG : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IP : ModelWithCorners ℝ EP HP) (IM : ModelWithCorners ℝ EM HM) (IG : ModelWithCorners ℝ EG HG)
  (P B G : Type*) [TopologicalSpace P] [ChartedSpace HP P] [TopologicalSpace B] [ChartedSpace HM B]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [MulAction Gᵐᵒᵖ P]

/-- A smooth principal `G`-bundle `π : P → B`: `G` acts smoothly and freely on the right on `P`,
`π` is a surjective submersion, and the fibres of `π` are exactly the `G`-orbits. In finite
dimension with `G` second countable it has an underlying topological `PrincipalBundle G B` of
`Canon.Topology.FiberBundle.Principal` (total space `E = P`, the same projection and action).
See more: kashaev-quantization-teichmuller, §1.1, unnumbered.
Catalogue: qt-def-category-of-principal-bundles-with-an-invariant-2-form. -/
structure ContMDiffPrincipalBundle where
  proj : P → B
  surjective_proj : Surjective proj
  isSubmersion_proj : IsSubmersion IP IM ∞ proj
  contMDiff_smul : ContMDiff (IP.prod IG) IP ∞ fun q : P × G => q.1 <• q.2
  proj_eq_proj_iff : ∀ p q, proj p = proj q ↔ ∃ g : G, q = p <• g
  free : ∀ (p : P) (g : G), p <• g = p → g = 1

/-- A principal bundle `P(M, G, π, α)` with a `G`-invariant closed 2-form `α` on the total space.
See more: kashaev-quantization-teichmuller, §1.1, unnumbered.
Catalogue: qt-def-category-of-principal-bundles-with-an-invariant-2-form. -/
structure PrincipalBundleWithForm extends ContMDiffPrincipalBundle IP IM IG P B G where
  form : (p : P) → TangentSpace IP p [⋀^Fin 2]→L[ℝ] ℝ
  contDiffWithinAt_form : ∀ p, ContDiffWithinAt ℝ ∞ (localTwoForm IP P form p) (range IP)
    (extChartAt IP p p)
  closed_form : ∀ p, extDerivWithin (localTwoForm IP P form p) (range IP) (extChartAt IP p p) = 0
  pullbackTwoForm_smul : ∀ g : G, pullbackTwoForm IP IP (· <• g) form = form

variable {IP IM IG P B G} {EP' HP' EM' HM' EG' HG' P' B' G' : Type*} [NormedAddCommGroup EP']
  [NormedSpace ℝ EP'] [TopologicalSpace HP'] [NormedAddCommGroup EM'] [NormedSpace ℝ EM']
  [TopologicalSpace HM'] [NormedAddCommGroup EG'] [NormedSpace ℝ EG'] [TopologicalSpace HG']
  {IP' : ModelWithCorners ℝ EP' HP'} {IM' : ModelWithCorners ℝ EM' HM'}
  {IG' : ModelWithCorners ℝ EG' HG'} [TopologicalSpace P'] [ChartedSpace HP' P']
  [TopologicalSpace B'] [ChartedSpace HM' B'] [Group G'] [TopologicalSpace G'] [ChartedSpace HG' G']
  [MulAction G'ᵐᵒᵖ P']

/-- A morphism `P₁ → P₂` of principal bundles with forms: a smooth map `f` equivariant along some
group homomorphism `φ`, `f(p g) = f(p) φ(g)`, with `f*α₂ = α₁`. The homomorphism is asked to exist,
not stored, so a morphism is determined by its map.
See more: kashaev-quantization-teichmuller, §1.1, unnumbered.
Catalogue: qt-def-category-of-principal-bundles-with-an-invariant-2-form. -/
@[ext]
structure PrincipalBundleWithForm.Hom (B₁ : PrincipalBundleWithForm IP IM IG P B G)
    (B₂ : PrincipalBundleWithForm IP' IM' IG' P' B' G') where
  toFun : P → P'
  contMDiff : ContMDiff IP IP' ∞ toFun
  exists_groupHom : ∃ φ : G →* G', ∀ (p : P) (g : G), toFun (p <• g) = toFun p <• φ g
  pullbackTwoForm_form : pullbackTwoForm IP IP' toFun B₂.form = B₁.form

end ContMDiffPrincipalBundle

universe u

/-- The category of principal bundles with an invariant closed 2-form, over smooth
finite-dimensional manifolds without boundary, with morphisms `P₁ → P₂` pulling `α₂` back to `α₁`.
Kashaev's category `P`, with `Mor(P₁, P₂)` the maps `P₂ → P₁`, is its opposite.
See more: kashaev-quantization-teichmuller, §1.1, unnumbered.
Catalogue: qt-def-category-of-principal-bundles-with-an-invariant-2-form. -/
structure PrincipalBundleWithFormCat where
  (dimP dimB dimG : ℕ) (P B G : Type u)
  [topP : TopologicalSpace P] [chartedP : ChartedSpace (EuclideanSpace ℝ (Fin dimP)) P]
  [manP : IsManifold (𝓡 dimP) ∞ P] [t2P : T2Space P] [scP : SecondCountableTopology P]
  [topB : TopologicalSpace B] [chartedB : ChartedSpace (EuclideanSpace ℝ (Fin dimB)) B]
  [manB : IsManifold (𝓡 dimB) ∞ B] [t2B : T2Space B] [scB : SecondCountableTopology B]
  [group : Group G] [topG : TopologicalSpace G] [action : MulAction Gᵐᵒᵖ P]
  [chartedG : ChartedSpace (EuclideanSpace ℝ (Fin dimG)) G] [lieG : LieGroup (𝓡 dimG) ∞ G]
  [t2G : T2Space G] [scG : SecondCountableTopology G]
  bundle : PrincipalBundleWithForm (𝓡 dimP) (𝓡 dimB) (𝓡 dimG) P B G

namespace PrincipalBundleWithFormCat

attribute [instance] topP chartedP manP t2P scP topB chartedB manB t2B scB group topG chartedG
  lieG t2G scG action

/-- Identities are identity maps and composition is composition of maps.
See more: kashaev-quantization-teichmuller, §1.1, unnumbered.
Catalogue: qt-def-category-of-principal-bundles-with-an-invariant-2-form. -/
instance : Category PrincipalBundleWithFormCat.{u} where
  Hom X Y := PrincipalBundleWithForm.Hom X.bundle Y.bundle
  id X :=
    { toFun := id, contMDiff := contMDiff_id, exists_groupHom := ⟨MonoidHom.id X.G, fun _ _ => rfl⟩
      pullbackTwoForm_form := by
        funext p; ext v
        simp only [pullbackTwoForm, id_eq, mfderiv_id,
          ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.coe_id',
          CompTriple.comp_eq] }
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun, contMDiff := ψ.contMDiff.comp φ.contMDiff
      exists_groupHom := by
        obtain ⟨φ₀, hφ⟩ := φ.exists_groupHom
        obtain ⟨ψ₀, hψ⟩ := ψ.exists_groupHom
        exact ⟨ψ₀.comp φ₀, fun p g => by simp only [comp_apply, hφ, hψ, MonoidHom.coe_comp]⟩
      pullbackTwoForm_form := by
        funext p; ext v
        rw [← φ.pullbackTwoForm_form, ← ψ.pullbackTwoForm_form]
        simp only [pullbackTwoForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
          Function.comp_apply]
        rw [mfderiv_comp p ((ψ.contMDiff _).mdifferentiableAt (by simp))
          ((φ.contMDiff p).mdifferentiableAt (by simp))]
        rfl }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end PrincipalBundleWithFormCat
