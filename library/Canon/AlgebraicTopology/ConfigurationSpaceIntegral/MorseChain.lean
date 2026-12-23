import Canon.Geometry.Manifold.MorseTheory.Compactification
import Canon.Geometry.Manifold.Chain.Intersection
import Mathlib.LinearAlgebra.BilinearMap

open Bundle Manifold

noncomputable section

namespace Manifold.OrientedCornerMap

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℝ EX HX) {X Y : Type*} [TopologicalSpace X] [ChartedSpace HX X]

structure Extending (pos : X → Y) {S : Type*} (ev : S → Y) (n : ℕ) where
  toMap : OrientedCornerMap.{0} I X n
  openPart : Set toMap.carrier
  isOpen_openPart : IsOpen openPart
  dense_openPart : Dense openPart
  equiv : openPart ≃ S
  pos_toFun : ∀ u : openPart, pos (toMap.toFun u) = ev (equiv u)

end Manifold.OrientedCornerMap

namespace Bundle

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℝ EX HX) {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

def TotalSpace.toOnePoint (x : TotalSpace F E) : TotalSpace (OnePoint F) fun b ↦ OnePoint (E b) :=
  ⟨x.proj, x.2⟩

structure FlowLineChain (ξ : TotalSpace F E → F) (pos : X → (TotalSpace (OnePoint F) fun b ↦
    OnePoint (E b)) × (TotalSpace (OnePoint F) fun b ↦ OnePoint (E b))) (n : ℕ) extends
    OrientedCornerMap.Extending I pos (S := {z // z ∈ verticalFlowLineSpace ξ ∧
      (z.1.toOnePoint, z.2.toOnePoint) ∉ extendedDiagonal F E})
      (fun z ↦ (z.1.1.toOnePoint, z.1.2.toOnePoint)) n where
  continuous_equiv : Continuous equiv
  continuous_equiv_symm : Continuous equiv.symm

/-- The space `H⁰_pq(ξ, η)` of separated paths: the pairs of an inverse Z-path to `q` and a Z-path
from `p`, both with one end over `b₀`, whose other ends lie in one fibre. The inverse Z-path is read
backwards, as a Z-path for `-f` and `-ξ` that starts on `q`. -/
def separatedPathSpace (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (h : B → ℝ)
    (η : (b : B) → TangentSpace J b) (p q : Set (TotalSpace F E)) (b₀ : B) :
    Set (ZPathSpace J (fun x ↦ -f x) (fun x ↦ -ξ x) h η × ZPathSpace J f ξ h η) :=
  {z | z.1 ∈ inverseZPathsTo J f ξ h η q b₀ ∧ z.2 ∈ zPathsFrom J f ξ h η p b₀ ∧
    z.1.1.2.proj = z.2.1.2.proj}

def ZPath.segmentOrientation {T V ι : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (seg : Fin n → PathSegment T) (vertical : Fin n → Bool) (ε : PathSegment T → ℤ)
    (excl : Finset (Fin n)) (o : Orientation ℝ V ι) : Orientation ℝ V ι :=
  if (∏ i, if i ∉ excl ∧ vertical i = true ∧ (seg i).lo < (seg i).hi then ε (seg i)
    else 1) = 1 then o else -o

def ZPath.stratumCoorientation {NM NK NL ιM ιK ιL : Type*} [AddCommGroup NM] [Module ℝ NM]
    [AddCommGroup NK] [Module ℝ NK] [AddCommGroup NL] [Module ℝ NL] [Fintype ιM] [DecidableEq ιM]
    [Fintype ιK] [DecidableEq ιK] [Fintype ιL] [DecidableEq ιL] (bM : Module.Basis ιM ℝ NM)
    (bK : Module.Basis ιK ℝ NK) (bL : Module.Basis ιL ℝ NL) :
    Orientation ℝ (NM × NK × NL) (ιM ⊕ ιK ⊕ ιL) :=
  (bM.prod (bK.prod bL)).orientation

open scoped Classical in
def ZPath.hodgeOrientation {W V N ιV ιN : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V]
    [Module ℝ V] [AddCommGroup N] [Module ℝ N] [Fintype ιV] [DecidableEq ιV] [Fintype ιN]
    [DecidableEq ιN] (oW : Orientation ℝ W (ιV ⊕ ιN)) (e : W ≃ₗ[ℝ] V × N)
    (oN : Orientation ℝ N ιN) (bV : Module.Basis ιV ℝ V) (bN : Module.Basis ιN ℝ N) :
    Orientation ℝ V ιV :=
  if (((bV.prod bN).map e.symm).orientation = oW ↔ bN.orientation = oN) then bV.orientation
  else -bV.orientation

def ZPath.degenerateOrientation {T W V NM NK NL ιV ιM ιK ιL : Type*} [AddCommGroup W]
    [Module ℝ W] [AddCommGroup V] [Module ℝ V] [AddCommGroup NM] [Module ℝ NM] [AddCommGroup NK]
    [Module ℝ NK] [AddCommGroup NL] [Module ℝ NL] [Fintype ιV] [DecidableEq ιV] [Fintype ιM]
    [DecidableEq ιM] [Fintype ιK] [DecidableEq ιK] [Fintype ιL] [DecidableEq ιL] {n : ℕ}
    (seg : Fin n → PathSegment T) (vertical : Fin n → Bool) (ε : PathSegment T → ℤ)
    (oW : Orientation ℝ W (ιV ⊕ ιM ⊕ ιK ⊕ ιL)) (e : W ≃ₗ[ℝ] V × NM × NK × NL)
    (bV : Module.Basis ιV ℝ V) (bM : Module.Basis ιM ℝ NM) (bK : Module.Basis ιK ℝ NK)
    (bL : Module.Basis ιL ℝ NL) (τIdx : Fin n) : Orientation ℝ V ιV :=
  segmentOrientation seg vertical ε (Finset.univ.filter fun i ↦ i = τIdx ∨ i.1 + 1 = n)
    (hodgeOrientation oW e (stratumCoorientation bM bK bL) bV (bM.prod (bK.prod bL)))

def separatedPathPullback {D : Type*} (σ : D → B) (f : TotalSpace F E → ℝ)
    (ξ : TotalSpace F E → F) (h : B → ℝ) (η : (b : B) → TangentSpace J b)
    (p q : Set (TotalSpace F E)) (b₀ : B) :
    Set (D × (ZPathSpace J (fun x ↦ -f x) (fun x ↦ -ξ x) h η × ZPathSpace J f ξ h η)) :=
  {w | w.2 ∈ separatedPathSpace J f ξ h η p q b₀ ∧ σ w.1 = w.2.2.1.2.proj}

end Bundle

namespace ExtendedMorseComplex

inductive InfinityGenerator
  | minus
  | plus
  deriving DecidableEq

instance : Fintype InfinityGenerator := ⟨{.minus, .plus}, fun x ↦ by cases x <;> decide⟩

def InfinityGenerator.degree : InfinityGenerator → ℕ
  | .minus => 0
  | .plus => 4

variable {P : ℕ → Type*} [∀ k, Fintype (P k)]

abbrev Chains (P : ℕ → Type*) (k : ℕ) : Type _ :=
  (P k ⊕ {e : InfinityGenerator // e.degree = k}) →₀ ℤ

def incidence (d : ∀ k, P (k + 1) → P k → ℤ) (toInf : P 1 → ℤ) (fromInf : P 3 → ℤ) :
    (k : ℕ) → P (k + 1) ⊕ {e : InfinityGenerator // e.degree = k + 1} →
      P k ⊕ {e : InfinityGenerator // e.degree = k} → ℤ
  | k, .inl p, .inl q => d k p q
  | 0, .inl p, .inr _ => toInf p
  | 3, .inr _, .inl q => fromInf q
  | _, _, _ => 0

def boundary (d : ∀ k, P (k + 1) → P k → ℤ) (toInf : P 1 → ℤ) (fromInf : P 3 → ℤ) (k : ℕ) :
    Chains P (k + 1) →ₗ[ℤ] Chains P k :=
  Finsupp.linearCombination ℤ fun x ↦
    Finsupp.equivFunOnFinite.symm (incidence d toInf fromInf k x)

def propagator (g : ∀ k, (P k →₀ ℤ) →ₗ[ℤ] (P (k + 1) →₀ ℤ)) (k : ℕ) :
    Chains P k →ₗ[ℤ] Chains P (k + 1) :=
  Finsupp.linearCombination ℤ (Sum.elim (fun p ↦ (g k (Finsupp.single p 1)).mapDomain Sum.inl) 0)

def trace (g : ∀ k, (P k →₀ ℤ) →ₗ[ℤ] (P (k + 1) →₀ ℤ)) (M : Type*) [AddCommGroup M] (k : ℕ) :
    Chains P k →ₗ[ℤ] Chains P (k + 1) →ₗ[ℤ] M →ₗ[ℤ] M :=
  (-((Finsupp.linearCombination ℤ fun i ↦ Finsupp.lapply i).flip ∘ₗ propagator g k)).compr₂
    (LinearMap.lsmul ℤ M)

def thetaZero (g : ∀ k, (P k →₀ ℤ) →ₗ[ℤ] (P (k + 1) →₀ ℤ)) {M : Type*} [AddCommGroup M]
    (M0 : M) (H : ∀ k, P (k + 1) → P k → M) : M :=
  M0 + ∑ k ∈ Finset.range 4, ∑ q : P k, ∑ p : P (k + 1),
    trace g M k (Finsupp.single (Sum.inl q) 1) (Finsupp.single (Sum.inl p) 1) (H k p q)

end ExtendedMorseComplex
