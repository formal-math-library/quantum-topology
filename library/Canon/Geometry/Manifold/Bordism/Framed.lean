import Canon.Geometry.Manifold.Submanifold.Normal
import Canon.Geometry.Manifold.Instances.Stiefel
import Canon.AlgebraicTopology.Spectrum.Sequential

open Bundle Set Topology
open scoped Manifold ContDiff

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝕊" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

universe u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) (M : Type u) [TopologicalSpace M]
  [ChartedSpace G M] (n : ℕ)

structure FramedSubmanifold where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace H carrier]
  [isManifold : IsManifold I ∞ carrier]
  [compactSpace : CompactSpace carrier]
  framing : carrier × 𝔼 n → M
  isSmoothEmbedding : IsSmoothEmbedding (I.prod (𝓡 n)) J ∞ framing
  isOpen_range : IsOpen (range framing)

namespace FramedSubmanifold

attribute [instance] topologicalSpace chartedSpace isManifold compactSpace

variable {I J M n}

def empty : FramedSubmanifold I J M n :=
  letI : ChartedSpace H PEmpty := ChartedSpace.empty H PEmpty
  { carrier := PEmpty
    framing := fun x => isEmptyElim x.1
    isSmoothEmbedding := ⟨⟨ULift ℝ, inferInstance, inferInstance, fun x => isEmptyElim x.1⟩,
      .of_subsingleton _⟩
    isOpen_range := by rw [range_eq_empty]; exact isOpen_empty }

def FramedBordant (V₀ V₁ : FramedSubmanifold I J M n) : Prop :=
  letI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  ∃ (W : FramedSubmanifold (I.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) (M × unitInterval) n)
    (j₀ : V₀.carrier → W.carrier) (j₁ : V₁.carrier → W.carrier),
    (∀ p v, W.framing (j₀ p, v) = (V₀.framing (p, v), 0)) ∧
      range j₀ = {w | (W.framing (w, 0)).2 = 0} ∧
    (∀ p v, W.framing (j₁ p, v) = (V₁.framing (p, v), 1)) ∧
      range j₁ = {w | (W.framing (w, 0)).2 = 1}

variable (I J M n) in
def FramedBordismClass : Type _ :=
  Quot fun V₀ V₁ : FramedSubmanifold I J M n => FramedBordant V₀ V₁

instance : Nonempty (FramedBordismClass I J M n) := ⟨Quot.mk _ empty⟩

open Classical in
def collapse (V : FramedSubmanifold I J M n) (x : M) : OnePoint (𝔼 n) :=
  if h : x ∈ range V.framing then ((Classical.choose h).2 : OnePoint (𝔼 n)) else OnePoint.infty

structure IsPontryaginThomPreimage (f : M → OnePoint (𝔼 n)) (V : FramedSubmanifold I J M n) :
    Prop where
  preimage_zero : f ⁻¹' {((0 : 𝔼 n) : OnePoint (𝔼 n))} = range fun p => V.framing (p, 0)
  contMDiffAt : ∀ p, ContMDiffAt (I.prod (𝓡 n)) (𝓡 n) ∞ (fun x => (f (V.framing x)).elim 0 id)
    (p, 0)
  hasFDerivAt : ∀ p, HasFDerivAt (fun v => (f (V.framing (p, v))).elim 0 id)
    (ContinuousLinearMap.id ℝ (𝔼 n)) 0

def pontryaginThomInverse (c : ContinuousMap.HomotopyClasses M (OnePoint (𝔼 n))) :
    FramedBordismClass I J M n :=
  Classical.epsilon fun b => ∃ (f : C(M, OnePoint (𝔼 n))) (V : FramedSubmanifold I J M n),
    Quotient.mk _ f = c ∧ IsPontryaginThomPreimage f V ∧ b = Quot.mk _ V

end FramedSubmanifold

def equatorFraming (k : ℕ) (x : 𝕊 k × ℝ) : 𝕊 (k + 1) :=
  let v : 𝔼 (k + 1 + 1) := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (x.1 : 𝔼 (k + 1)).ofLp x.2)
  ⟨‖v‖⁻¹ • v, by
    have hv : v ≠ 0 := fun h => by
      have h1 : (x.1 : 𝔼 (k + 1)) = 0 := by
        apply WithLp.ofLp_injective
        funext i
        simpa only [PiLp.zero_apply, Fin.snoc_castSucc, v] using
          congrArg (fun w : 𝔼 (k + 1 + 1) => w.ofLp (Fin.castSucc i)) h
      have h2 := mem_sphere_zero_iff_norm.1 x.1.2
      rw [h1, norm_zero] at h2
      exact zero_ne_one h2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)⟩

variable {n} in
def suspensionFraming {X : Type*} {k : ℕ} (φ : X × 𝔼 n → 𝕊 k) (x : X × 𝔼 (n + 1)) :
    𝕊 (k + 1) :=
  equatorFraming k (φ (x.1, WithLp.toLp 2 (Fin.init (α := fun _ => ℝ) x.2.ofLp)),
    x.2.ofLp (Fin.last n))

variable {M n} in
def twistFraming {X : Type*} [TopologicalSpace X] (φ : X × 𝔼 n → M)
    (α : C(X, Matrix.orthogonalGroup (Fin n) ℝ)) (x : X × 𝔼 n) : M :=
  φ (x.1, Matrix.toEuclideanLin (α x.1 : Matrix (Fin n) (Fin n) ℝ) x.2)

end Manifold
