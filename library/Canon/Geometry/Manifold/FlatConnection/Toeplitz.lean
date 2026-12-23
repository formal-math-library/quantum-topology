import Canon.Geometry.Manifold.RiemannSurface.CovariantDerivative
import Canon.Skein.CharacterVariety.Goldman.Smooth
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Toeplitz operators

The Toeplitz operator of a function on a compact Kähler manifold acts on the holomorphic sections of
a prequantum line bundle: a section is multiplied by the function and projected back to the
holomorphic ones.  The moduli spaces on which such operators are used are defined here, too: those
of the irreducible flat `SU(2)` connections on a closed surface and on its product with the circle.
-/

open Bundle MeasureTheory CategoryTheory Matrix
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace FlatConnection

/-- A family `ρ` of matrices in `SU(n)`, for example the values of a homomorphism on generators of a
group, is **irreducible** if `n > 0` and only the zero space and `ℂⁿ` are invariant under all of
them. For the values on generators this says that the representation on `ℂⁿ` is irreducible
(`SharedLemmasB.isIrreducible_comp_iff_representation`). -/
def IsIrreducible {X : Type*} {n : ℕ} (ρ : X → specialUnitaryGroup (Fin n) ℂ) : Prop :=
  0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ x, ∀ v ∈ W, (ρ x : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

variable (g : ℕ)

/-- The conjugacy classes of the irreducible homomorphisms from the fundamental group of a closed
surface of genus `g` to `SU(2)`. -/
def irreducibleLocus :
    Set (PrescribedHolonomyModuli g (specialUnitaryGroup (Fin 2) ℂ) (ConjClasses.mk 1)) :=
  Quotient.mk'' '' {ρ | IsIrreducible ρ.1}

variable (G : Type*) [Group G]

/-- The homomorphisms from `π₁(Σ × S¹)` to `G` for a closed surface `Σ` of genus `g`, given by their
values on generators: elements that satisfy the relation of `π₁(Σ)`, and one that commutes with
them. -/
def circleProductVariety : SubMulAction (ConjAct G) (Option (Fin g × Fin 2) → G) where
  carrier := {ρ | ρ ∘ some ∈ wordVariety (FreeGroup.mk (surfaceWord g)) (ConjClasses.mk 1) ∧
    ∀ x, Commute (ρ none) (ρ (some x))}
  smul_mem' k ρ hρ := ⟨(wordVariety _ _).smul_mem k hρ.1, fun x => by
    simp only [Pi.smul_apply, ConjAct.smul_def]
    exact (Commute.conj_iff _).2 (hρ.2 x)⟩

/-- The conjugacy classes of the homomorphisms from `π₁(Σ × S¹)` to `G`. -/
abbrev CircleProductModuli : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) (circleProductVariety g G)

/-- The `SU(2)` character variety `X(Σ × S¹)` of the product of a circle and a closed oriented
surface `Σ` of genus `g ≥ 2`: the conjugacy classes of the irreducible homomorphisms from
`π₁(Σ × S¹)` to `SU(2)`.

The source keeps the irreducible homomorphisms alone.  The classes of all homomorphisms form
`CircleProductModuli g (specialUnitaryGroup (Fin 2) ℂ)`; that of the trivial one, for example, lies
there and not here.

See more: standard textbooks
Convention: the source takes `g ≥ 2`; for `g = 0` and `g = 1` every homomorphism is reducible, so that the set is empty. -/
def circleProductCharacterVariety : Set (CircleProductModuli g (specialUnitaryGroup (Fin 2) ℂ)) :=
  Quotient.mk'' '' {ρ | IsIrreducible ρ.1}

end FlatConnection

namespace CategoryTheory.Groupoid

variable {C : Type*} [Groupoid C]

/-- The invariant sections of `L` over the isomorphism class `c`: a vector in `L x` for every object
`x` of the class, such that the morphisms take these vectors to each other. -/
def invariantSections (L : C ⥤ ModuleCat.{0} ℂ) (c : _root_.Quotient (isIsomorphicSetoid C)) :
    Submodule ℂ (Π x : {x : C // _root_.Quotient.mk _ x = c}, L.obj x.1) where
  carrier := {s | ∀ x y (f : x.1 ⟶ y.1), (L.map f).hom (s x) = s y}
  add_mem' hs ht x y f := by simp only [Pi.add_apply, map_add, hs x y f, ht x y f]
  zero_mem' x y f := map_zero _
  smul_mem' a s hs x y f := by simp only [Pi.smul_apply, map_smul, hs x y f]

/-- A Hermitian metric on the functor `L`: an inner product on every value, preserved by the
morphisms. -/
structure HermitianMetric (L : C ⥤ ModuleCat.{0} ℂ) where
  /-- The inner product on the value at `x`. -/
  inner (x : C) : L.obj x →ₗ⋆[ℂ] L.obj x →ₗ[ℂ] ℂ
  conj_inner_symm (x : C) (u v : L.obj x) : starRingEnd ℂ (inner x v u) = inner x u v
  re_inner_nonneg (x : C) (u : L.obj x) : 0 ≤ (inner x u u).re
  definite (x : C) (u : L.obj x) : inner x u u = 0 → u = 0
  inner_map {x y : C} (f : x ⟶ y) (u v : L.obj x) :
    inner y ((L.map f).hom u) ((L.map f).hom v) = inner x u v

/-- A Hermitian metric on a functor whose values have dimension one. -/
structure HermitianLineMetric (L : C ⥤ ModuleCat.{0} ℂ) extends HermitianMetric L where
  finrank_eq_one (x : C) : Module.finrank ℂ (L.obj x) = 1

/-- The inner product of two invariant sections over the class `c`, at a chosen object of the class.
-/
def HermitianMetric.descendedInner {L : C ⥤ ModuleCat.{0} ℂ} (h : HermitianMetric L)
    (c : _root_.Quotient (isIsomorphicSetoid C)) :
    invariantSections L c →ₗ⋆[ℂ] invariantSections L c →ₗ[ℂ] ℂ :=
  let ev : invariantSections L c →ₗ[ℂ] L.obj c.out :=
    (LinearMap.proj (R := ℂ) (φ := fun x : {x : C // _root_.Quotient.mk _ x = c} => L.obj x.1)
      ⟨c.out, c.out_eq⟩).comp (invariantSections L c).subtype
  ((h.inner c.out).compl₂ ev).comp ev

end CategoryTheory.Groupoid

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The orthogonal projection to the subspace `H` for the form `B`, given by the inverse of the Gram
matrix of a basis of `H`, provided that this matrix is invertible. -/
def gramProjection (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (H : Submodule ℂ V) [Module.Finite ℂ H] :
    V →ₗ[ℂ] H :=
  let b := Module.finBasis ℂ H
  ∑ i, ∑ j, (Matrix.of fun i j => B (b i) (b j))⁻¹ j i •
    (LinearMap.toSpanSingleton ℂ H (b j) ∘ₗ B (b i))

end LinearMap

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : M → Type*} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, NormedAddCommGroup (L x)]
  [∀ x, InnerProductSpace ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ ℂ L I]
  {Ω Ω' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

local notation "SmoothSec " σ:max =>
  ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)

/-- The space of the smooth sections of `L`. -/
def smoothSections (P : PrequantumConnection I L Ω') : Submodule ℂ (Π x, L x) where
  carrier := {s | SmoothSec s}
  zero_mem' := contMDiff_zeroSection ℝ L
  add_mem' hs ht := hs.add_section ht
  smul_mem' c s hs := P.contMDiff_smul c s hs

variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompactSpace M]

variable (Ω) in
/-- The `L²` inner product on the smooth sections. -/
def l2InnerForm (P : PrequantumConnection I L Ω') [IsFiniteMeasureOnCompacts (liouvilleVolume Ω)] :
    smoothSections P →ₗ⋆[ℂ] smoothSections P →ₗ[ℂ] ℂ :=
  have hi (s t : smoothSections P) :
      Integrable (fun x => ⟪s.1 x, t.1 x⟫_ℂ) (liouvilleVolume Ω) :=
    (P.contMDiff_inner s.1 t.1 s.2 t.2).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun s t => l2Inner Ω s.1 t.1)
    (fun s s' t => by
      simp only [l2Inner, Submodule.coe_add, Pi.add_apply, inner_add_left]
      exact integral_add (hi s t) (hi s' t))
    (fun c s t => by
      simp only [l2Inner, Submodule.coe_smul, Pi.smul_apply, inner_smul_left, smul_eq_mul]
      exact integral_const_mul _ _)
    (fun s t t' => by
      simp only [l2Inner, Submodule.coe_add, Pi.add_apply, inner_add_right]
      exact integral_add (hi s t) (hi s t'))
    (fun c s t => by
      simp only [l2Inner, Submodule.coe_smul, Pi.smul_apply, inner_smul_right, smul_eq_mul,
        RingHom.id_apply]
      exact integral_const_mul _ _)

variable (K : KahlerStructure I Ω) (P : PrequantumConnection I L Ω')
  [IsFiniteMeasureOnCompacts (liouvilleVolume Ω)]
  [Module.Finite ℂ ((holomorphicSections K P).comap (smoothSections P).subtype)]

/-- The orthogonal projection from the smooth sections to the holomorphic ones. -/
def bergmanProjection :
    smoothSections P →ₗ[ℂ] (holomorphicSections K P).comap (smoothSections P).subtype :=
  (l2InnerForm Ω P).gramProjection _

/-- The multiplication of smooth sections by the smooth function `f`. -/
def mulSection (f : M → ℂ) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    smoothSections P →ₗ[ℂ] smoothSections P where
  toFun s := ⟨fun x => f x • s.1 x, by
    have hre : CMDiff ∞ fun x => (f x).re := Complex.reCLM.contDiff.comp_contMDiff hf
    have him : CMDiff ∞ fun x => (f x).im := Complex.imCLM.contDiff.comp_contMDiff hf
    have h : (fun x => f x • s.1 x) =
        (fun x => (f x).re • s.1 x) + fun x => (f x).im • (Complex.I • s.1) x := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, ← Complex.coe_smul, smul_smul, ← add_smul]
      rw [Complex.re_add_im]
    rw [h]
    exact (hre.smul_section s.2).add_section (him.smul_section (P.contMDiff_smul _ _ s.2))⟩
  map_add' s t := Subtype.ext <| funext fun x => smul_add _ _ _
  map_smul' c s := Subtype.ext <| funext fun x => smul_comm _ _ _

/-- The Toeplitz operator of the function `f`: multiplication by `f`, followed by the projection to
the holomorphic sections. -/
def toeplitzOperator (f : M → ℂ) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    (holomorphicSections K P).comap (smoothSections P).subtype →ₗ[ℂ]
      (holomorphicSections K P).comap (smoothSections P).subtype :=
  bergmanProjection K P ∘ₗ mulSection P f hf ∘ₗ Submodule.subtype _

end Manifold
