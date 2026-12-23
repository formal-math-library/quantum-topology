import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity


open Bundle MeasureTheory VectorField Complex
open scoped Manifold ContDiff InnerProductSpace Real

noncomputable section

namespace FlatConnection

variable (g : ℕ)

def surfaceExtensionRels : Set (FreeGroup (Option (Fin g × Fin 2))) :=
  insert (FreeGroup.map some (FreeGroup.mk (surfaceWord g)) * (FreeGroup.of none)⁻¹)
    (Set.range fun x => FreeGroup.of none * FreeGroup.of (some x) * (FreeGroup.of none)⁻¹ *
      (FreeGroup.of (some x))⁻¹)

/-- The universal central extension of the fundamental group of a closed oriented surface of genus
`g`: generators `aᵢ = of (some (i, 0))`, `bᵢ = of (some (i, 1))` and a central `J = of none`, with
`[a₁, b₁] ⋯ [a_g, b_g] = J`, where `[a, b] = a * b * a⁻¹ * b⁻¹`.

See more: standard textbooks
Convention: the genus is any natural number, where the source takes `g ≥ 2`; in genus `0` the group is trivial. -/
abbrev SurfaceGroupExtension : Type := PresentedGroup (surfaceExtensionRels g)

/-- The central generator `J` of the extension, the image of `1` under `ℤ → π̃₁(Σ)`. -/
def SurfaceGroupExtension.centre : SurfaceGroupExtension g := PresentedGroup.of none

/-- The projection of the extension onto the surface group: it fixes every `aᵢ` and `bᵢ` and kills
`J`.

See more: standard textbooks -/
def SurfaceGroupExtension.toSurfaceGroup :
    SurfaceGroupExtension g →* PresentedGroup {FreeGroup.mk (surfaceWord g)} :=
  PresentedGroup.toGroup (f := fun o => o.elim 1 PresentedGroup.of) <| by
    rintro r (rfl | ⟨x, rfl⟩)
    · have hf : (FreeGroup.lift fun o : Option (Fin g × Fin 2) => o.elim 1 PresentedGroup.of).comp
          (FreeGroup.map some) = PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} :=
        FreeGroup.ext_hom _ _ fun x => by
          simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.map.of,
            FreeGroup.lift_apply_of, Option.elim_some, PresentedGroup.of]
      rw [map_mul, ← MonoidHom.comp_apply, hf]
      simpa only [map_inv, FreeGroup.lift_apply_of, Option.elim_none, inv_one, mul_one] using
        PresentedGroup.one_of_mem (Set.mem_singleton (FreeGroup.mk (surfaceWord g)))
    · simp only [map_mul, FreeGroup.lift_apply_of, Option.elim_none, Option.elim_some, one_mul,
        map_inv, inv_one, mul_one, mul_inv_cancel]

/-- The automorphisms of the extension that fix its central generator `J`: they act on the
representations with any prescribed central holonomy `ρ(J) = d`, whereas an automorphism that
inverts `J` carries the holonomy `d` to `d⁻¹`. -/
abbrev SurfaceGroupExtension.centreAut : Subgroup (MulAut (SurfaceGroupExtension g)) :=
  MulAction.stabilizer (MulAut (SurfaceGroupExtension g)) (SurfaceGroupExtension.centre g)

variable (G : Type*) [Group G]

def centralHolonomyVariety (d : Subgroup.center G) :
    SubMulAction (ConjAct G) (Option (Fin g × Fin 2) → G) where
  carrier := {ρ | (∀ r ∈ surfaceExtensionRels g, FreeGroup.lift ρ r = 1) ∧ ρ none = d}
  smul_mem' k ρ hρ := by
    have h : FreeGroup.lift (k • ρ) =
        (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp (FreeGroup.lift ρ) :=
      FreeGroup.ext_hom _ _ fun x => by
        simp only [FreeGroup.lift_apply_of, Pi.smul_apply, ConjAct.smul_def,
          MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe, Function.comp_apply,
          MulAut.conj_apply]
    refine ⟨fun r hr => by
      rw [h]
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
        Function.comp_apply, hρ.1 r hr, MulAut.conj_apply, mul_one, mul_inv_cancel], ?_⟩
    change ConjAct.ofConjAct k * ρ none * (ConjAct.ofConjAct k)⁻¹ = d
    rw [hρ.2, Subgroup.mem_center_iff.mp d.2, mul_inv_cancel_right]

variable {g G} in
instance centralHolonomyVariety.instMulAction (d : Subgroup.center G) :
    MulAction (SurfaceGroupExtension.centreAut g) (centralHolonomyVariety g G d) where
  smul φ ρ := ⟨fun o => PresentedGroup.toGroup ρ.2.1
      ((φ⁻¹).1 (PresentedGroup.of o)), by
    set ψ := (PresentedGroup.toGroup ρ.2.1).comp
      (φ⁻¹).1.toMonoidHom
    have hψ : FreeGroup.lift (fun o => ψ (PresentedGroup.of o)) =
        ψ.comp (PresentedGroup.mk (surfaceExtensionRels g)) :=
      FreeGroup.ext_hom _ _ fun x => by
        simp only [FreeGroup.lift_apply_of, MonoidHom.coe_comp, Function.comp_apply]; rfl
    refine ⟨fun r hr => ?_, ?_⟩
    · change FreeGroup.lift (fun o => ψ (PresentedGroup.of o)) r = 1
      rw [hψ, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]
    · change PresentedGroup.toGroup ρ.2.1 ((φ⁻¹).1 •
        SurfaceGroupExtension.centre g) = d
      rw [(φ⁻¹).2, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of]
      exact ρ.2.2⟩
  one_smul ρ := Subtype.ext <| funext fun o => PresentedGroup.toGroup.of ρ.2.1
  mul_smul φ ψ ρ := Subtype.ext <| funext fun o => by
    change PresentedGroup.toGroup ρ.2.1 (((φ * ψ)⁻¹).1
      (PresentedGroup.of o)) = PresentedGroup.toGroup _ ((φ⁻¹).1
        (PresentedGroup.of o))
    exact PresentedGroup.toGroup.unique _ ((PresentedGroup.toGroup ρ.2.1).comp
      (ψ⁻¹).1.toMonoidHom) (fun _ => rfl)
      (x := (φ⁻¹).1 (PresentedGroup.of o))

variable {g G} in
/-- An automorphism of the extension that fixes the central generator commutes with conjugation in
`G`. -/
instance centralHolonomyVariety.instSMulCommClass (d : Subgroup.center G) :
    SMulCommClass (SurfaceGroupExtension.centreAut g) (ConjAct G)
      (centralHolonomyVariety g G d) where
  smul_comm φ k ρ := Subtype.ext <| funext fun o => by
    change PresentedGroup.toGroup (k • ρ).2.1 _ =
      ConjAct.ofConjAct k * PresentedGroup.toGroup ρ.2.1 _ * (ConjAct.ofConjAct k)⁻¹
    exact (PresentedGroup.toGroup.unique _ ((MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp
      (PresentedGroup.toGroup ρ.2.1)) (fun _ => by
        rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]; rfl)
      (x := (φ⁻¹).1 (PresentedGroup.of o))).symm

variable {g G} in
/-- The action on homomorphisms commutes with conjugation, so it passes to the conjugacy
classes. -/
instance centralHolonomyVariety.instMulActionOrbitQuotient (d : Subgroup.center G) :
    MulAction (SurfaceGroupExtension.centreAut g)
      (MulAction.orbitRel.Quotient (ConjAct G) (centralHolonomyVariety g G d)) where
  smul φ := Quotient.map' (φ • ·) <| by
    rintro _ ρ ⟨k, rfl⟩
    exact ⟨k, (smul_comm φ k ρ).symm⟩
  one_smul q := Quotient.inductionOn' q fun ρ => congrArg Quotient.mk'' (one_smul _ ρ)
  mul_smul φ ψ q := Quotient.inductionOn' q fun ρ => congrArg Quotient.mk'' (mul_smul φ ψ ρ)

def specialUnitaryCentre (n : ℕ) (d : ZMod n) :
    Subgroup.center (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
  have hc : exp ((2 * π * d.val / n : ℝ) * I) * star (exp ((2 * π * d.val / n : ℝ) * I)) = 1 := by
    rw [Complex.star_def, ← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_add, mul_neg,
      add_neg_cancel, exp_zero]
  ⟨⟨exp ((2 * π * d.val / n : ℝ) * I) • 1, Matrix.mem_unitaryGroup_iff.mpr (by
      rw [star_smul, star_one, smul_mul_smul_comm, one_mul, hc, one_smul]), by
    change Matrix.det (exp ((2 * π * d.val / n : ℝ) * I) • 1 : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    rcases eq_or_ne n 0 with rfl | hn
    · exact pow_zero _
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [← exp_nat_mul]
      convert exp_nat_mul_two_pi_mul_I d.val using 2; push_cast; field_simp⟩,
    Subgroup.mem_center_iff.mpr fun a => Subtype.ext (by
      simp only [ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_natCast, Submonoid.coe_mul,
        Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul])⟩

abbrev SpecialUnitaryModuli (n : ℕ) (d : ZMod n) : Type :=
  MulAction.orbitRel.Quotient (ConjAct (Matrix.specialUnitaryGroup (Fin n) ℂ))
    (centralHolonomyVariety g _ (specialUnitaryCentre n d))

end FlatConnection

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (L : M → Type*) [TopologicalSpace (TotalSpace ℂ L)] [∀ x, NormedAddCommGroup (L x)]
  [∀ x, InnerProductSpace ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ ℂ L I]
  (Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local notation "SmoothSec " σ:max =>
  ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)

structure PrequantumConnection [VectorBundle ℝ ℂ L] [ContMDiffVectorBundle ∞ ℂ L I] where
  cov : CovariantDerivative I ℂ L
  contMDiff_cov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞
  finrank_eq_one : ∀ x, Module.finrank ℂ (L x) = 1
  contMDiff_smul : ∀ (c : ℂ) (σ : Π x, L x), SmoothSec σ → SmoothSec (c • σ)
  cov_smul : ∀ (c : ℂ) (σ : Π x, L x), SmoothSec σ → ∀ x v, cov (c • σ) x v = c • cov σ x v
  contMDiff_inner : ∀ σ τ : Π x, L x, SmoothSec σ → SmoothSec τ →
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => ⟪σ y, τ y⟫_ℂ
  cov_inner : ∀ σ τ : Π x, L x, SmoothSec σ → SmoothSec τ → ∀ x v,
    mfderiv I 𝓘(ℝ, ℂ) (fun y => ⟪σ y, τ y⟫_ℂ) x v = ⟪cov σ x v, τ x⟫_ℂ + ⟪σ x, cov τ x v⟫_ℂ
  curvature : ∀ (σ : Π x, L x) (X Y : Π x : M, TangentSpace I x), SmoothSec σ →
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x, cov (fun y => cov σ y (Y y)) x (X x) -
      cov (fun y => cov σ y (X y)) x (Y x) - cov σ x (mlieBracket I X Y x) =
      (-(Complex.I * Ω x (X x) (Y x))) • σ x

/-- A Kähler structure on a manifold `M` with symplectic form `Ω`: a complex structure, given as
a smooth field `J` of endomorphisms of the tangent spaces with `J² = -1` and vanishing Nijenhuis
tensor, which preserves `Ω` and for which the metric `g(v, w) = Ω(v, J w)` is positive definite,
so that `g` is `J`-invariant as well. These are the structures that the points of Teichmüller
space give on the symplectic moduli space of flat connections.

See more: roberts-classical-6j-symbols p.7
Convention: `M` is any smooth manifold, not required compact; the symplectic form is `Ω`, given as a field of bilinear forms that the structure makes symplectic; the complex structure is given by integrable `J`; the metric is not a field but `Ω(·, J ·)`. -/
structure KahlerStructure where
  J : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  contMDiff_J : ∀ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) →
    CMDiff ∞ (T% fun y => J y (X y))
  J_J : ∀ x v, J x (J x v) = -v
  symplecticForm : SymplecticForm I M
  symplecticForm_apply : ∀ x v w, symplecticForm.toFun x ![v, w] = Ω x v w
  Ω_J : ∀ x v w, Ω x (J x v) (J x w) = Ω x v w
  Ω_pos : ∀ x v, v ≠ 0 → 0 < Ω x v (J x v)
  nijenhuis : ∀ X Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x,
    mlieBracket I (fun y => J y (X y)) (fun y => J y (Y y)) x -
      J x (mlieBracket I (fun y => J y (X y)) Y x) - J x (mlieBracket I X (fun y => J y (Y y)) x) -
      mlieBracket I X Y x = 0

variable {I L Ω}

def holomorphicSections {Ω' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (K : KahlerStructure I Ω) (P : PrequantumConnection I L Ω') : Submodule ℂ (Π x, L x) where
  carrier := {s | SmoothSec s ∧ ∀ x v, P.cov s x (K.J x v) = Complex.I • P.cov s x v}
  zero_mem' := ⟨contMDiff_zeroSection ℝ L, fun x v => by
    rw [P.cov.zero]
    simp only [Pi.zero_apply, zero_apply, smul_zero]⟩
  add_mem' {s t} hs ht := ⟨hs.1.add_section ht.1, fun x v => by
    rw [P.cov.isCovariantDerivativeOnUniv.add (x := x) (hs.1.mdifferentiableAt (by simp))
      (ht.1.mdifferentiableAt (by simp)), add_apply,
      add_apply, hs.2 x v, ht.2 x v, smul_add]⟩
  smul_mem' c s hs := ⟨P.contMDiff_smul c s hs.1, fun x v => by
    rw [P.cov_smul c s hs.1, P.cov_smul c s hs.1, hs.2 x v, smul_comm]⟩

/-- A Kähler connection of the Kähler structure `K` on `(M, Ω)`: a smooth covariant derivative
`cov` on the tangent bundle of `M` that is torsion-free and for which the metric
`g(v, w) = Ω(v, Jw)` and the complex structure `J` are parallel, together with its curvature
tensor `R`. It is the Levi-Civita connection of `g`.  As usual the manifold `M` is Hausdorff.

See more: andersen-asymptotic-faithfulness p.7
Convention: the page's Ricci form is read off the Levi-Civita connection of the Kähler metric `Ω(·, J·)`, which this structure is; its curvature is `R(X, Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_⁅X,Y⁆ Z`, and the Ricci form is `tr(J ∘ R(v, w)) / 2` (`Manifold.IsRicciForm`). -/
structure KahlerConnection [FiniteDimensional ℝ E] [T2Space M] (K : KahlerStructure I Ω) where
  cov : CovariantDerivative I E (TangentSpace I : M → Type _)
  contMDiff_cov : ∀ X Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
    CMDiff ∞ (T% fun y => cov Y y (X y))
  torsion_eq_zero : cov.torsion = 0
  cov_metric : ∀ Y Z : Π x : M, TangentSpace I x, CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x v,
    (mfderiv I 𝓘(ℝ) (fun y => Ω y (Y y) (K.J y (Z y))) x : TangentSpace I x →L[ℝ] ℝ) v =
      Ω x (cov Y x v) (K.J x (Z x)) + Ω x (Y x) (K.J x (cov Z x v))
  cov_J : ∀ Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% Y) → ∀ x v,
    cov (fun y => K.J y (Y y)) x v = K.J x (cov Y x v)
  R : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
    TangentSpace I x
  R_apply : ∀ X Y Z : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
    CMDiff ∞ (T% Z) → ∀ x, R x (X x) (Y x) (Z x) = cov (fun y => cov Z y (Y y)) x (X x) -
      cov (fun y => cov Z y (X y)) x (Y x) - cov Z x (mlieBracket I X Y x)

variable (I Ω) [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

structure LiouvilleMeasure [BorelSpace M] where
  μ : Measure M
  map_chart : ∀ x, (μ.restrict (extChartAt I x).source).map (extChartAt I x) =
    (volume.restrict (extChartAt I x).target).withDensity fun y => ENNReal.ofReal √(Matrix.det
      fun i j => Ω ((extChartAt I x).symm y)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y (stdOrthonormalBasis ℝ E i))
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y (stdOrthonormalBasis ℝ E j)))

variable {I Ω}

variable (Ω) in
/-- The measure `ω^m / m!` of a field `Ω` of bilinear forms on `M`: the supremum of the measures
that have the density of `Ω` in every chart. A second-countable manifold without boundary has
exactly one such measure, and this is it. -/
def liouvilleVolume : Measure M := ⨆ vol : LiouvilleMeasure I Ω, vol.μ

variable (Ω) in
/-- The `L²` pairing `∫ ⟪s₁, s₂⟫ ω^m / m!` of two sections of a Hermitian line bundle, such as
the tensor power `L^k` of a prequantum line bundle, for the measure `ω^m / m!` of `Ω`.

See more: andersen-asymptotic-faithfulness p.8
See more: andersen-asymptotic-faithfulness p.15
Convention: the pairing is conjugate-linear in its first argument, as Mathlib's inner product, and `0` when the integrand is not integrable, which smooth sections on a compact manifold never meet; `M` is any manifold: on a second-countable one without boundary the measure `ω^m / m!` exists and is unique. -/
def l2Inner (s₁ s₂ : Π x, L x) : ℂ := ∫ x, ⟪s₁ x, s₂ x⟫_ℂ ∂(liouvilleVolume Ω)

/-- `ric` is the Ricci form of the Kähler structure `K`: `M` is Hausdorff and there is a Kähler
connection of `K` with curvature `R` for which `ric(v, w) = tr(J ∘ R(v, w)) / 2`. -/
def IsRicciForm (K : KahlerStructure I Ω)
    (ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∃ (_ : T2Space M) (D : KahlerConnection K), ∀ x v w,
    let JR : E →L[ℝ] E := (K.J x).comp (D.R x v w)
    ric x v w = LinearMap.trace ℝ E JR / 2

/-- The two-form `dd^cF` of a function `F` for the Kähler structure `K`, on vector fields `X`,
`Y` at the point `x`: the exterior derivative `X(d^cF(Y)) - Y(d^cF(X)) - d^cF([X, Y])` of the
one-form `d^cF = -dF ∘ J`. -/
def ddc (K : KahlerStructure I Ω) (F : M → ℝ) (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  let D : (M → ℝ) → Π y : M, TangentSpace I y → ℝ := fun f y v => mfderiv I 𝓘(ℝ) f y v
  let dc := fun (Z : Π y : M, TangentSpace I y) y => -D F y (K.J y (Z y))
  D (dc Y) x (X x) - D (dc X) x (Y x) - dc (mlieBracket I X Y) x

/-- `F` is a Ricci potential of the Kähler structure `K` on `(M, Ω)` for the constant `n`:
`ric` is the Ricci form of `K`, half the trace of `J ∘ R(v, w)` for the curvature `R` of a Kähler
connection of `K`; `F` is smooth; its integral for the Liouville measure `vol` is zero; and
`ric = 2nΩ + dd^cF`.

See more: andersen-asymptotic-faithfulness p.7
Convention: `M` need not be compact or connected; the integral is Mathlib's, which is `0` for a function that is not integrable, and a smooth `F` is integrable for the Liouville measure when `M` is compact without boundary, the source's case; `dd^cF` is `2√-1 ∂∂̄F`, with `d^cF = -dF ∘ J`. -/
structure IsRicciPotential (K : KahlerStructure I Ω) (vol : LiouvilleMeasure I Ω) (n : ℕ)
    (ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (F : M → ℝ) : Prop where
  isRicciForm : IsRicciForm K ric
  contMDiff : CMDiff ∞ F
  integral_eq_zero : ∫ x, F x ∂(vol.μ) = 0
  ric_eq : ∀ X Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x,
    ric x (X x) (Y x) = 2 * n * Ω x (X x) (Y x) + ddc K F X Y x

end Manifold
