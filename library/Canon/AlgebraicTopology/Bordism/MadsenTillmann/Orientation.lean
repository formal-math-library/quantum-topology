import Canon.AlgebraicTopology.Bordism.MadsenTillmann
import Canon.AlgebraicTopology.KTheory.Twisted.DonovanKaroubi
import Canon.Geometry.Manifold.FlatConnection.DeRham
import Canon.Topology.VectorBundle.Classical.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

universe u

open CategoryTheory Matrix PointedTopCat unitInterval Bundle KTheory
open scoped ContDiff Manifold

noncomputable section

namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] (IG : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup IG ∞ G] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] (IE : ModelWithCorners ℝ E' H')

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]
  (P : PrincipalBundle.{u} G X) [ChartedSpace H' P.E] [IsManifold IE ∞ P.E]

/-- The terms `Ω^k_X(𝔤_P)` of the deformation complex (3.1)
`0 → Ω⁰_X(𝔤_P) → Ω¹_X(𝔤_P) → Ω²_X(𝔤_P) → 0` on a closed oriented surface `X` (orientation
`_o`): the tensorial `k`-forms `𝒜^k(X; ad P)` of type `Ad` on `P`. The differential is
`deformationDifferential`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §3, eq. (3.1).
Catalogue: qt-def-deformation-complex-of-a-flat-connection. -/
def deformationComplex [CompactSpace X] [BoundarylessManifold (𝓡 2) X]
    (_o : HQFT.ManifoldOrientation (𝓡 2) X) (k : ℕ) :
    Submodule ℝ (P.E → E' [⋀^Fin k]→L[ℝ] E) :=
  P.tensorialForms IG IE k

/-- The differential `d_A = d_Θ : Ω^k_X(𝔤_P) → Ω^{k+1}_X(𝔤_P)` of the deformation complex (3.1)
of a flat connection `Θ` (`_hflat`) on `P → X`, `X` a closed oriented surface: the covariant
exterior derivative `d_Θ η = dη ∘ (1 − ι Θ)`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §3, eq. (3.1).
Catalogue: qt-def-deformation-complex-of-a-flat-connection. -/
def deformationDifferential [CompactSpace X] [BoundarylessManifold (𝓡 2) X]
    (_o : HQFT.ManifoldOrientation (𝓡 2) X)
    (hP : P.IsSmooth (𝓡 2) IG IE)
    (Θ : P.connections IG IE hP)
    (_hflat : ∀ p v w, LieGroup.curvatureForm IG IE Θ.1 p v w = 0)
    {k : ℕ} (η : P.E → E' [⋀^Fin k]→L[ℝ] E) : P.E → E' [⋀^Fin (k + 1)]→L[ℝ] E :=
  P.covariantExtDeriv IG IE Θ.1 η

end Surface

section Curve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y]
  [IsManifold (𝓡 1) ∞ Y]
  (Q : PrincipalBundle.{u} G Y) [ChartedSpace H' Q.E] [IsManifold IE ∞ Q.E]

/-- The terms `Ω^k_{Y₀}(𝔤_Q)`, `k = 0, 1`, of the deformation complex (3.32)
`0 → Ω⁰_{Y₀}(𝔤_Q) → Ω¹_{Y₀}(𝔤_Q) → 0` on a closed oriented `1`-manifold `Y₀` (orientation `_o`):
the tensorial `k`-forms `𝒜^k(Y₀; ad Q)`. The differential is `boundaryDeformationDifferential`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, (3.32), p. 18.
Catalogue: qt-con-deformation-complex-of-a-flat-connection-on-a-1-manifold-bou. -/
def boundaryDeformationComplex [CompactSpace Y] [BoundarylessManifold (𝓡 1) Y]
    (_o : HQFT.ManifoldOrientation (𝓡 1) Y) (k : Fin 2) :
    Submodule ℝ (Q.E → E' [⋀^Fin k]→L[ℝ] E) :=
  Q.tensorialForms IG IE k

/-- The differential `d_a = d_Θ : Ω⁰_{Y₀}(𝔤_Q) → Ω¹_{Y₀}(𝔤_Q)` of the deformation complex (3.32)
of a flat connection `Θ` (`_hflat`) on `Q → Y₀`, `Y₀` a closed oriented `1`-manifold.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, (3.32), p. 18.
Catalogue: qt-con-deformation-complex-of-a-flat-connection-on-a-1-manifold-bou. -/
def boundaryDeformationDifferential [CompactSpace Y] [BoundarylessManifold (𝓡 1) Y]
    (_o : HQFT.ManifoldOrientation (𝓡 1) Y)
    (hP : Q.IsSmooth (𝓡 1) IG IE)
    (Θ : Q.connections IG IE hP)
    (_hflat : ∀ p v w, LieGroup.curvatureForm IG IE Θ.1 p v w = 0)
    (η : Q.E → E' [⋀^Fin 0]→L[ℝ] E) : Q.E → E' [⋀^Fin 1]→L[ℝ] E :=
  Q.covariantExtDeriv IG IE Θ.1 η

end Curve

end PrincipalBundle

namespace FlatConnection

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- Characterisation model: smooth `V`-valued `k`-forms on `E` with `γ^*ω = σ(γ) ∘ ω`, i.e.
`Ω^k(E/Γ; V_σ)` when `Γ` acts on `E` by deck transformations (see `deformationComplex`).
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §3, eq. (3.1).
Catalogue: qt-def-deformation-complex-of-a-flat-connection. -/
def twistedForms (Γ : Type*) [Monoid Γ] [MulAction Γ E] (rep : Γ →* (V →L[ℝ] V)) (k : ℕ) :
    Submodule ℝ (E → E [⋀^Fin k]→L[ℝ] V) where
  carrier := {a | ContDiff ℝ ∞ a ∧ ∀ (γ : Γ) x, (a (γ • x)).compContinuousLinearMap
    (fderiv ℝ (fun y => γ • y) x) = (rep γ).compContinuousAlternatingMap (a x)}
  add_mem' {a b} hω hη := ⟨hω.1.add hη.1, fun γ x => by
    ext m
    have h₁ := congrArg (fun f => f m) (hω.2 γ x)
    have h₂ := congrArg (fun f => f m) (hη.2 γ x)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply] at h₁ h₂ ⊢
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, map_add, h₁, h₂]⟩
  zero_mem' := ⟨contDiff_const, fun γ x => by
    ext m
    simp only [Pi.zero_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_zero, ContinuousLinearMap.compContinuousAlternatingMap_coe,
      Function.comp_apply, map_zero]⟩
  smul_mem' c a hω := ⟨hω.1.const_smul c, fun γ x => by
    ext m
    have h₁ := congrArg (fun f => f m) (hω.2 γ x)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply] at h₁ ⊢
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, map_smul, h₁]⟩

/-- Characterisation (cover model) of the terms of (3.1) on `X = ℝ²/Γ`, for `Γ` acting on `ℝ²` as
the deck group of a closed surface: by diffeomorphisms (`_hsmooth`), freely (`_hfree`), properly
discontinuously and cocompactly (`_hcocompact`). A flat bundle with holonomy `hol` pulls back to
the trivial bundle on `ℝ²`, and `Ω^k_X(𝔤_P)` is the `Ad ∘ hol`-equivariant `𝔤`-valued `k`-forms on
`ℝ²`, with `d_A = extDeriv`. This covers genus `≥ 1` (not `S²`).
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §3, eq. (3.1).
Catalogue: qt-def-deformation-complex-of-a-flat-connection. -/
def deformationComplex {Γ G 𝔤 : Type*} [Group Γ] [MulAction Γ (EuclideanSpace ℝ (Fin 2))]
    [ProperlyDiscontinuousSMul Γ (EuclideanSpace ℝ (Fin 2))]
    (_hsmooth : ∀ γ : Γ, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => γ • x)
    (_hfree : ∀ (γ : Γ) (x : EuclideanSpace ℝ (Fin 2)), γ • x = x → γ = 1)
    (_hcocompact : ∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ ∀ x, ∃ γ : Γ, γ • x ∈ K)
    [Group G] [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] (Ad : G →* (𝔤 →L[ℝ] 𝔤)) (hol : Γ →* G)
    (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin k]→L[ℝ] 𝔤) :=
  twistedForms Γ (Ad.comp hol) k

/-- Characterisation (cover model, one component) of the terms of (3.32) on `S¹ = ℝ/ℤ`, `ℤ` acting
on `ℝ` by unit translations, for holonomy `h`: forms on `ℝ` with `ω(x + 1) = Ad(h) ω(x)`,
`d_a = extDeriv`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, (3.32), p. 18.
Catalogue: qt-con-deformation-complex-of-a-flat-connection-on-a-1-manifold-bou. -/
def circleDeformationComplex {G 𝔤 : Type*} [Group G] [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    (Ad : G →* (𝔤 →L[ℝ] 𝔤)) (h : G) (k : ℕ) : Submodule ℝ (ℝ → ℝ [⋀^Fin k]→L[ℝ] 𝔤) where
  carrier := {a | ContDiff ℝ ∞ a ∧ ∀ x, a (x + 1) = (Ad h).compContinuousAlternatingMap (a x)}
  add_mem' {a b} hω hη := ⟨hω.1.add hη.1, fun x => by
    ext
    simp only [Pi.add_apply, hω.2 x, hη.2 x, ContinuousAlternatingMap.add_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousAlternatingMap.coe_add, map_add]⟩
  zero_mem' := ⟨contDiff_const, fun x => by
    ext
    simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, map_zero]⟩
  smul_mem' c a hω := ⟨hω.1.const_smul c, fun x => by
    ext
    simp only [Pi.smul_apply, hω.2 x, ContinuousAlternatingMap.coe_smul,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, map_smul]⟩

end FlatConnection

namespace Manifold

namespace GrassmannTower

variable {d : ℕ} (T : GrassmannTower.{0} d) {B : Type} [TopologicalSpace B]
  {Y : LoopSequence.{0} ⊤} {k : ℕ}

/-- A map `MTξ ∧ B₊ → Σ^k Y` into an Ω-spectrum, i.e. `Σ^{-k}MTξ ∧ B₊ → Y`, a cocycle of
`Y^{k}(MTξ ∧ B₊)` (for `k = 0` e.g. `σ_univ ∈ KO⁰(MTSO₂ ∧ BG₊)`): based maps
`MTξ_p × B → Y_{k+p}` with `g_{p+1}([x, s], b) = (g_p(x, b))(s)` under `Y_{k+p} ≅ ΩY_{k+p+1}`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, (3.4), p. 11.
Catalogue: qt-con-universal-symbol-of-the-deformation-complex. -/
structure ThomMap (B : Type) [TopologicalSpace B] (Y : LoopSequence.{0} ⊤) (k : ℕ) where
  /-- The level maps. -/
  app : ∀ p, C((T.space p).right × B, (Y.obj ⟨k + p, le_top⟩).right)
  /-- The basepoint goes to the basepoint. -/
  app_base : ∀ p b, app p ((T.space p).pt, b) = (Y.obj ⟨k + p, le_top⟩).pt
  /-- Compatibility with the structure maps. -/
  app_struct : ∀ p (x : (T.space p).right) (s : I) (b : B),
    app (p + 1) ((T.structureMap p).right.hom (Quot.mk _ (x, s)), b) =
      (show Path _ _ from (Y.iso (k + p) le_top).hom.right.hom (app p (x, b))) s

/-- `g` is reduced: it factors through `MTξ ∧ B`, i.e. `g(x, b₀) = *`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, (3.6), p. 12.
Catalogue: qt-con-reduced-universal-symbol. -/
def ThomMap.IsReduced {T : GrassmannTower.{0} d} (g : ThomMap T B Y k) (b₀ : B) : Prop :=
  ∀ p x, g.app p (x, b₀) = (Y.obj ⟨k + p, le_top⟩).pt

/-- Homotopy of maps `MTξ ∧ B₊ → Σ^k Y` (i.e. `Σ^{-k}MTξ ∧ B₊ → Y`) relative to `b₀`: a map
`MTξ ∧ (B × I)₊ → Σ^k Y`, reduced on `b₀ × I`, from `g` to `g'`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, (3.9), p. 12.
Catalogue: qt-not-the-group-o-g. -/
def ThomMap.RelHomotopic {T : GrassmannTower.{0} d} (b₀ : B) (g g' : ThomMap T B Y k) : Prop :=
  ∃ H : ThomMap T (B × I) Y k, (∀ p x t, H.app p (x, (b₀, t)) = (Y.obj ⟨k + p, le_top⟩).pt) ∧
    ∀ p x b, H.app p (x, (b, 0)) = g.app p (x, b) ∧ H.app p (x, (b, 1)) = g'.app p (x, b)

/-- The sum on `Y_n ≅ ΩY_{n+1}`: concatenation of loops.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, (3.6), p. 12.
Catalogue: qt-con-reduced-universal-symbol. -/
def _root_.KTheory.levelMul (Y : LoopSequence.{0} ⊤) (n : ℕ) :
    C((Y.obj ⟨n, le_top⟩).right × (Y.obj ⟨n, le_top⟩).right, (Y.obj ⟨n, le_top⟩).right) :=
  let e := Y.iso n le_top
  let f : C((Y.obj ⟨n, le_top⟩).right, Path (Y.obj ⟨n + 1, le_top⟩).pt
    (Y.obj ⟨n + 1, le_top⟩).pt) := e.hom.right.hom
  e.inv.right.hom.comp ⟨fun p => (f p.1).trans (f p.2),
    (f.continuous.comp continuous_fst).path_trans (f.continuous.comp continuous_snd)⟩

/-- The reduced symbol `σ̄` of `σ` (3.6): reduced at `b₀`, with `σ ≃ σ̄ + σ|_{b₀}` levelwise
(`σ|_{b₀}` is the symbol of the trivial bundle `𝔤 = ℝ^{dim G}`, so `σ̄` is that of `𝔤_P - dim G`).
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, (3.6), p. 12.
Catalogue: qt-con-reduced-universal-symbol. -/
structure ThomMap.Reduction {T : GrassmannTower.{0} d} (sym : ThomMap T B Y 0) (b₀ : B) where
  /-- The reduced class `σ̄`. -/
  bar : ThomMap T B Y 0
  /-- `σ̄` is reduced. -/
  isReduced : bar.IsReduced b₀
  /-- `σ ≃ σ̄ + σ ∘ (id × b₀)` at every level. -/
  split : ∀ p, (sym.app p).Homotopic ((levelMul Y (0 + p)).comp ((bar.app p).prodMk
    ((sym.app p).comp ((ContinuousMap.id _).prodMap (ContinuousMap.const B b₀)))))

end GrassmannTower

end Manifold

/-- The subbundle `V` of the trivial bundle `K × ℝ^ι` is isomorphic to the pullback `g^*E` of the
vector bundle `E` over `X` along `g : K → X`. If `K` is compact and Hausdorff, every pullback has
such a copy. -/
def ComplementaryLemmas.IsPullbackCopy {K X : Type} [TopologicalSpace K] [TopologicalSpace X] {ι : Type}
    [Fintype ι] (V : EmbeddedBundle K ι) (g : C(K, X)) (F : Type*) (E : X → Type*)
    [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] : Prop :=
  Nonempty (VectorBundleIso ℝ F (g *ᵖ E) (ι → ℝ)
    (VectorSubbundle.Fiber (E := Trivial K (ι → ℝ)) (ι → ℝ) fun k =>
      LinearMap.range (V.proj k).mulVecLin))

/-- The continuous maps `S₊ ∧ B → Y`: the maps of `S × B` that send `S × {b₀}`, where `b₀` is the
base point of `B`, to the base point of `Y`. -/
def ComplementaryLemmas.HalfSmashMap (S : Type) [TopologicalSpace S] {B : Type} [TopologicalSpace B]
    (b₀ : B) (Y : PointedTopCat.{0}) : Type :=
  {f : C(S × B, Y.right) // ∀ s, f (s, b₀) = Y.pt}

/-- The map `σ̄'` of Lemma 3.16. Let `ad` be the vector bundle over the classifying space `BG` of a
compact Lie group `G` that the adjoint representation gives, of rank `n = dim G`. A map
`f : S₊ ∧ BG → ko₀` is the source's for `S = BSO₂` if it classifies the virtual bundle `ad - ℝⁿ`,
pulled back from `BG`.

The bundle `ad` need not lie in a trivial bundle of finite rank, and for `G = U(2)` it does not, but
`tw.classify` takes only such bundles. So the condition is stated for the pullbacks along the maps
`g : K → S × BG` of compact Hausdorff spaces `K`, which do lie in trivial bundles: there `f ∘ g` and
the class of `ℝⁿ` add up to the class of the pullback of `ad`.

See more: fht-consistent-orientation-moduli p.13
Convention: `S` and `BG` are any spaces and `ad` is any real vector bundle over `BG`; what `f` classifies is tested on compact Hausdorff spaces, which leaves `f` undetermined up to maps that are null-homotopic on all of them. -/
@[nolint unusedArguments]
def KTheory.PicardModel.TwistingMap.IsReducedAdjointClassifier {Pic : PicardModel}
    (tw : Pic.TwistingMap) {S BG : Type} [TopologicalSpace S] [TopologicalSpace BG] {b₀ : BG}
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (ad : BG → Type*)
    [∀ b, AddCommMonoid (ad b)] [∀ b, Module ℝ (ad b)] [∀ b, TopologicalSpace (ad b)]
    [TopologicalSpace (TotalSpace F ad)] [FiberBundle F ad] [VectorBundle ℝ F ad]
    (f : ComplementaryLemmas.HalfSmashMap S b₀ (zeroSpace tw.ko)) : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : C(K, S × BG)) (ι : Type)
    [Fintype ι] (V : EmbeddedBundle K ι),
    ComplementaryLemmas.IsPullbackCopy V (ContinuousMap.snd.comp g) F ad →
      ((loopMul tw.ko).comp ((f.1.comp g).prodMk
        (tw.classify (.trivial K (Fin (Module.finrank ℝ F)))))).Homotopic (tw.classify V)
