import Canon.AlgebraicTopology.TQFT.Segal.Basic
import Canon.Lemmas.ComplementaryLemmas.OrientationPullback
import Mathlib.Analysis.InnerProductSpace.l2Space


open Set Manifold
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

universe u w uE uH

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {E : Type uE} {H : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- How a structure on a manifold restricts to its parts: `Restricts s s' f` says that the structure
`s'` of `N` restricts along `f : M → N` to the structure `s` of `M`. The maps `f` that matter are
smooth with bijective differentials, such as the inclusion of a part of full dimension with its
boundary. Along such a map every structure of `N` restricts to exactly one structure of `M`, and
restricting to a part of a part is restricting to that part. Along a diffeomorphism `s'` restricts to
`s` when the diffeomorphism carries `s` to `s'`. -/
structure ExtraStructure.Restriction (S : ExtraStructure.{u} I) where
  Restricts : ∀ {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N], S.Str M → S.Str N → (M → N) → Prop
  existsUnique_restricts : ∀ {M N : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] (s' : S.Str N)
    {f : M → N}, ContMDiff I I ∞ f → (∀ x, Function.Bijective (mfderiv I I f x)) →
      ∃! s, Restricts s s' f
  restricts_comp : ∀ {M N P : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [TopologicalSpace P]
    [ChartedSpace H P] [IsManifold I ∞ P] {s : S.Str M} {s' : S.Str N} {s'' : S.Str P} {f : M → N}
    {g : N → P}, ContMDiff I I ∞ f → (∀ x, Function.Bijective (mfderiv I I f x)) →
      ContMDiff I I ∞ g → (∀ x, Function.Bijective (mfderiv I I g x)) →
      Restricts s s' f → Restricts s' s'' g → Restricts s s'' (g ∘ f)
  restricts_diffeomorph_iff : ∀ {M N : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] (s : S.Str M)
    (s' : S.Str N) (φ : Diffeomorph I I M N ∞), Restricts s s' φ ↔ S.Preserves s s' φ

/-- Orientations restrict to the parts of a manifold: the inclusion of a part respects the signs of
frames. -/
def ExtraStructure.orientationRestriction (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E]
    (m : ℕ) (hm : Module.finrank ℝ E = m) :
    (ExtraStructure.orientation.{u} I m hm).Restriction where
  Restricts o o' f := TangentOrientation.IsPreservedBy o o' f
  existsUnique_restricts o' _ hf hd :=
    ComplementaryLemmas.OrientationPullback.existsUnique_isPreservedBy o' (hf.of_le (by simp))
      fun x => (hd x).1
  restricts_comp hf hd hg _ h h' :=
    ComplementaryLemmas.OrientationPullback.isPreservedBy_comp (hf.of_le (by simp)) (fun x => (hd x).1)
      (hg.of_le (by simp)) h h'
  restricts_diffeomorph_iff _ _ _ := Iff.rfl

variable {d : ℕ} {B : BordismStructure.{u} d}

def StarCobordism.IsSurgery (R : B.bulk.Restriction) {Y₀ Y₁ Y₂ : ClosedStarManifold B.slice}
    (M₁ : StarCobordism B Y₀ Y₁) (M₂ : StarCobordism B Y₁ Y₂)
    (γ : StarManifold.Iso Y₁.toStarManifold Y₁.toStarManifold) (M : StarCobordism B Y₀ Y₂) :
    Prop :=
  ∃ (j₁ : M₁.W → M.W) (j₂ : M₂.W → M.W),
    ContMDiff (𝓑 d) (𝓑 d) ∞ j₁ ∧ Topology.IsClosedEmbedding j₁ ∧
      (∀ x, Function.Injective (mfderiv (𝓑 d) (𝓑 d) j₁ x)) ∧
    ContMDiff (𝓑 d) (𝓑 d) ∞ j₂ ∧ Topology.IsClosedEmbedding j₂ ∧
      (∀ x, Function.Injective (mfderiv (𝓑 d) (𝓑 d) j₂ x)) ∧
    R.Restricts M₁.str M.str j₁ ∧ R.Restricts M₂.str M.str j₂ ∧ range j₁ ∪ range j₂ = univ ∧
    range j₁ ∩ range j₂ = range (j₁ ∘ M₁.inclOut) ∧
    j₁ ∘ M₁.inclOut = j₂ ∘ M₂.inclIn ∘ γ.toDiffeomorph ∧
    j₁ ∘ M₁.inclIn = M.inclIn ∧ j₂ ∘ M₂.inclOut = M.inclOut

def StarCobordism.IsGluing (R : B.bulk.Restriction) {Y₀ Y₁ Y₂ : ClosedStarManifold B.slice}
    (M₁ : StarCobordism B Y₀ Y₁) (M₂ : StarCobordism B Y₁ Y₂) (M : StarCobordism B Y₀ Y₂) : Prop :=
  M₁.IsSurgery R M₂ (StarManifold.Iso.refl _) M

structure SegalFieldTheory (B : BordismStructure.{u} d) (R : B.bulk.Restriction)
    extends SegalAmplitudes.{u, w} B where
  amplitude_gluing : ∀ {Y₀ Y₁ Y₂ : ClosedStarManifold B.slice} (M₁ : StarCobordism B Y₀ Y₁)
    (M₂ : StarCobordism B Y₁ Y₂) (M : StarCobordism B Y₀ Y₂), M₁.IsGluing R M₂ M →
      amplitude M = (amplitude M₂).comp (amplitude M₁)

def SegalStateSpaces.UnitAxiom {S : ExtraStructure.{u} I} (A : SegalStateSpaces.{u, w} S) :
    Prop :=
  ∀ X : ClosedStarManifold S, IsEmpty X.carrier → Module.finrank ℂ (A.hilbertSpace X) = 1

def SegalAmplitudes.partitionFunction (A : SegalAmplitudes.{u, w} B)
    {Y : ClosedStarManifold B.slice} (_ : IsEmpty Y.carrier) (M : StarCobordism B Y Y) : ℂ :=
  LinearMap.trace ℂ (A.hilbertSpace Y) (A.amplitude M).toLinearMap

def ClosedStarManifold.IsDisjointUnion {S : ExtraStructure.{u} I} (R : S.Restriction)
    (X X₁ X₂ : ClosedStarManifold S) (i₁ : X₁.carrier → X.carrier) (i₂ : X₂.carrier → X.carrier) :
    Prop :=
  IsSmoothEmbedding I I ∞ i₁ ∧ IsSmoothEmbedding I I ∞ i₂ ∧ R.Restricts X₁.str X.str i₁ ∧
    R.Restricts X₂.str X.str i₂ ∧ IsCompl (range i₁) (range i₂)

def StarCobordism.IsDisjointUnion (R : B.bulk.Restriction)
    {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : ClosedStarManifold B.slice} (M : StarCobordism B X₀ X₁)
    (M₁ : StarCobordism B Y₀ Y₁) (M₂ : StarCobordism B Z₀ Z₁) (a : Y₀.carrier → X₀.carrier)
    (a' : Z₀.carrier → X₀.carrier) (b : Y₁.carrier → X₁.carrier) (b' : Z₁.carrier → X₁.carrier) :
    Prop :=
  ∃ (k : M₁.W → M.W) (k' : M₂.W → M.W), IsSmoothEmbedding (𝓑 d) (𝓑 d) ∞ k ∧
    IsSmoothEmbedding (𝓑 d) (𝓑 d) ∞ k' ∧ R.Restricts M₁.str M.str k ∧
    R.Restricts M₂.str M.str k' ∧ IsCompl (range k) (range k') ∧ k ∘ M₁.inclIn = M.inclIn ∘ a ∧
    k' ∘ M₂.inclIn = M.inclIn ∘ a' ∧ k ∘ M₁.inclOut = M.inclOut ∘ b ∧
    k' ∘ M₂.inclOut = M.inclOut ∘ b'

structure SegalAmplitudes.TensorStructure (A : SegalAmplitudes.{u, w} B)
    (Rb : B.bulk.Restriction) (Rs : B.slice.Restriction) where
  tensorEquiv : ∀ {X X₁ X₂ : ClosedStarManifold B.slice} {i₁ : X₁.carrier → X.carrier}
    {i₂ : X₂.carrier → X.carrier}, X.IsDisjointUnion Rs X₁ X₂ i₁ i₂ →
      A.hilbertSpace X ≃ₗᵢ[ℂ] Hil.tensorObj (A.hilbertSpace X₁) (A.hilbertSpace X₂)

def SegalAmplitudes.TensorStructure.AmplitudeLaw {A : SegalAmplitudes.{u, w} B}
    {Rb : B.bulk.Restriction} {Rs : B.slice.Restriction} (T : A.TensorStructure Rb Rs) : Prop :=
  ∀ {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : ClosedStarManifold B.slice} {a a' b b'}
    (h₀ : X₀.IsDisjointUnion Rs Y₀ Z₀ a a') (h₁ : X₁.IsDisjointUnion Rs Y₁ Z₁ b b')
    (M : StarCobordism B X₀ X₁) (M₁ : StarCobordism B Y₀ Y₁) (M₂ : StarCobordism B Z₀ Z₁),
    M.IsDisjointUnion Rb M₁ M₂ a a' b b' → ∀ x, T.tensorEquiv h₁ (A.amplitude M x) =
      Hil.tensorHomL (A.amplitude M₁) (A.amplitude M₂) (T.tensorEquiv h₀ x)

def SegalAmplitudes.TensorStructure.PermutationAxiom {A : SegalAmplitudes.{u, w} B}
    {Rb : B.bulk.Restriction} {Rs : B.slice.Restriction} (T : A.TensorStructure Rb Rs) : Prop :=
  ∀ {X X₁ X₂ : ClosedStarManifold B.slice} {i₁ : X₁.carrier → X.carrier}
    {i₂ : X₂.carrier → X.carrier} (h : X.IsDisjointUnion Rs X₁ X₂ i₁ i₂)
    (f : StarManifold.Iso X₁.toStarManifold X₂.toStarManifold)
    (g : StarManifold.Iso X₂.toStarManifold X₁.toStarManifold)
    (τ : StarManifold.Iso X.toStarManifold X.toStarManifold),
    τ.toDiffeomorph ∘ i₁ = i₂ ∘ f.toDiffeomorph → τ.toDiffeomorph ∘ i₂ = i₁ ∘ g.toDiffeomorph →
    ∀ x, T.tensorEquiv h (A.transport τ x) = Hil.braidingEquiv _ _
      (Hil.tensorHomL ((A.transport f).toContinuousLinearEquiv : _ →L[ℂ] _)
        ((A.transport g).toContinuousLinearEquiv : _ →L[ℂ] _) (T.tensorEquiv h x))

structure SegalAmplitudes.TensorStructure.Grading {A : SegalAmplitudes.{u, w} B}
    {Rb : B.bulk.Restriction} {Rs : B.slice.Restriction} (T : A.TensorStructure Rb Rs) where
  parity : ∀ X : ClosedStarManifold B.slice, A.hilbertSpace X ≃ₗᵢ[ℂ] A.hilbertSpace X
  parity_parity : ∀ X x, parity X (parity X x) = x
  transport_parity : ∀ {X Y : ClosedStarManifold B.slice}
    (f : StarManifold.Iso X.toStarManifold Y.toStarManifold) (x : A.hilbertSpace X),
    A.transport f (parity X x) = parity Y (A.transport f x)
  tensorEquiv_parity : ∀ {X X₁ X₂ : ClosedStarManifold B.slice} {i₁ : X₁.carrier → X.carrier}
    {i₂ : X₂.carrier → X.carrier} (h : X.IsDisjointUnion Rs X₁ X₂ i₁ i₂) (x : A.hilbertSpace X),
    T.tensorEquiv h (parity X x) = Hil.tensorHomL
      ((parity X₁).toContinuousLinearEquiv : _ →L[ℂ] _)
      ((parity X₂).toContinuousLinearEquiv : _ →L[ℂ] _) (T.tensorEquiv h x)

def SegalAmplitudes.TensorStructure.Grading.trivial {A : SegalAmplitudes.{u, w} B}
    {Rb : B.bulk.Restriction} {Rs : B.slice.Restriction} (T : A.TensorStructure Rb Rs) :
    T.Grading where
  parity X := LinearIsometryEquiv.refl ℂ (A.hilbertSpace X)
  parity_parity _ _ := rfl
  transport_parity _ _ := rfl
  tensorEquiv_parity {_ X₁ X₂ _ _} h x :=
    (congrArg (fun F : Hil.tensorObj (A.hilbertSpace X₁) (A.hilbertSpace X₂) →L[ℂ]
      Hil.tensorObj (A.hilbertSpace X₁) (A.hilbertSpace X₂) => F (T.tensorEquiv h x))
      (CategoryTheory.MonoidalCategory.id_tensorHom_id (A.hilbertSpace X₁) _)).symm

def SegalAmplitudes.koszulSwap {X Y : Hil.{w}} (P : X →L[ℂ] X) (Q : Y →L[ℂ] Y) :
    Hil.tensorObj X Y →L[ℂ] Hil.tensorObj Y X :=
  ((Hil.braidingEquiv X Y).toContinuousLinearEquiv : _ →L[ℂ] _).comp ((2 : ℂ)⁻¹ •
    (ContinuousLinearMap.id ℂ _ + Hil.tensorHomL P (ContinuousLinearMap.id ℂ Y) +
      Hil.tensorHomL (ContinuousLinearMap.id ℂ X) Q - Hil.tensorHomL P Q))

def SegalAmplitudes.TensorStructure.GradedPermutationAxiom {A : SegalAmplitudes.{u, w} B}
    {Rb : B.bulk.Restriction} {Rs : B.slice.Restriction} (T : A.TensorStructure Rb Rs)
    (G : T.Grading) : Prop :=
  ∀ {X X₁ X₂ : ClosedStarManifold B.slice} {i₁ : X₁.carrier → X.carrier}
    {i₂ : X₂.carrier → X.carrier} (h : X.IsDisjointUnion Rs X₁ X₂ i₁ i₂)
    (f : StarManifold.Iso X₁.toStarManifold X₂.toStarManifold)
    (g : StarManifold.Iso X₂.toStarManifold X₁.toStarManifold)
    (τ : StarManifold.Iso X.toStarManifold X.toStarManifold),
    τ.toDiffeomorph ∘ i₁ = i₂ ∘ f.toDiffeomorph → τ.toDiffeomorph ∘ i₂ = i₁ ∘ g.toDiffeomorph →
    ∀ x, T.tensorEquiv h (A.transport τ x) = SegalAmplitudes.koszulSwap
      ((G.parity X₂).toContinuousLinearEquiv : _ →L[ℂ] _)
      ((G.parity X₁).toContinuousLinearEquiv : _ →L[ℂ] _)
      (Hil.tensorHomL ((A.transport f).toContinuousLinearEquiv : _ →L[ℂ] _)
        ((A.transport g).toContinuousLinearEquiv : _ →L[ℂ] _) (T.tensorEquiv h x))

def StarCobordism.IsSelfGluing (R : B.bulk.Restriction) {X Y : ClosedStarManifold B.slice}
    (M : StarCobordism B X X) (M' : StarCobordism B Y Y) : Prop :=
  ∃ j : M.W → M'.W, ContMDiff (𝓑 d) (𝓑 d) ∞ j ∧
    (∀ x, Function.Injective (mfderiv (𝓑 d) (𝓑 d) j x)) ∧ R.Restricts M.str M'.str j ∧
    Function.Surjective j ∧ j ∘ M.inclIn = j ∘ M.inclOut ∧ ∀ x x', j x = j x' →
      x = x' ∨ ∃ y, (x = M.inclIn y ∧ x' = M.inclOut y) ∨ (x = M.inclOut y ∧ x' = M.inclIn y)

def SegalAmplitudes.TraceAxiom (A : SegalAmplitudes.{u, w} B) (R : B.bulk.Restriction) : Prop :=
  ∀ {X Y : ClosedStarManifold B.slice} (hY : IsEmpty Y.carrier) (M : StarCobordism B X X)
    (M' : StarCobordism B Y Y), M.IsSelfGluing R M' → ∀ {ι : Type w}
    (v : HilbertBasis ι ℂ (A.hilbertSpace X)),
    HasSum (fun i => ⟪v i, A.amplitude M (v i)⟫_ℂ) (A.partitionFunction hY M')

def SegalAmplitudes.RealityAxiom {n : ℕ}
    (A : SegalAmplitudes.{u, w} (BordismStructure.orientation.{u} n)) : Prop :=
  ∀ {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (M : Y₀.Cobordism Y₁),
    A.amplitude M.dual.toStarCobordism = ContinuousLinearMap.adjoint (A.amplitude M.toStarCobordism)

structure SegalAxiomSystem (B : BordismStructure.{u} d) (Rb : B.bulk.Restriction)
    (Rs : B.slice.Restriction) where
  toSegalFieldTheory : SegalFieldTheory.{u, w} B Rb
  unitAxiom : toSegalFieldTheory.toSegalAmplitudes.UnitAxiom
  tensor : toSegalFieldTheory.toSegalAmplitudes.TensorStructure Rb Rs
  amplitudeLaw : tensor.AmplitudeLaw
  traceAxiom : toSegalFieldTheory.toSegalAmplitudes.TraceAxiom Rb
  permutationAxiom : tensor.PermutationAxiom
