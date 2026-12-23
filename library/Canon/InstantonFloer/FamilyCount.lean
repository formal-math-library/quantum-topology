/-
The count of instantons over a family of metrics that translate pieces of a cobordism of links
against each other.
-/
import Canon.InstantonFloer.CobordismMap
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Data.Finset.Sort

/-!
# Instantons over a family of translated metrics

When the pieces of a cobordism in finitely many balls are cut out and glued back translated in the
time direction by the coordinates of a vector `τ` in `G = ℝ^I`, one gets a family of surfaces in
`ℝ × S³` with orbifold metrics and singular bundle data.  Simultaneous translations act on the
family, and the vectors of sum zero represent the quotient `Ğ`.  The moduli space `M̆` over the
family consists of the pairs of a parameter `τ` in `Ğ` and of a gauge class `[A]` of solutions of
the equations at `τ`.  It is regular where the differential of the equations in `A` and `τ` together
is onto, and the points of its zero-dimensional part are counted with signs.

A family is given, for every translation vector `τ`, by the slices `W τ t` of the complement of the
surface and the sheet, by the metric `G τ`, the perturbation term `P τ`, the model connection `A₀ τ`
and the almost complex structure `J τ`.  At each `τ` they are the data of a cobordism of pairs with
cylindrical ends.  The functions `χ i` on the sphere, `1` in the ball of the piece `i` and `0` in
the balls of the other pieces, give diffeomorphisms that carry the cobordisms of the family to each
other, so that the metrics can be compared on one cobordism.

## Main definitions

* `SingularInstanton.IsSingularCobordism`: the data of a cobordism of pairs with singular bundle
  data and cylindrical ends, between two links with an arc with auxiliary data.
* `SingularInstanton.movedSurface`, `SingularInstanton.movedGram`: surfaces and metrics whose pieces
  in some balls are cut out and glued back translated.
* `SingularInstanton.TranslationFamily.parameterSpace`: the space `Ğ`.
* `SingularInstanton.TranslationFamily.IsFamilyBetween`: families of such cobordisms over `Ğ`.
* `SingularInstanton.TranslationFamily.IsSolution`: the solutions at a parameter.
* `SingularInstanton.TranslationFamily.moduliSpace`: the moduli space `M̆`.
* `SingularInstanton.TranslationFamily.IsRegular`,
  `SingularInstanton.TranslationFamily.IsRegularModuli`: regular solutions, and families whose
  moduli spaces consist of them up to a given dimension.
* `SingularInstanton.TranslationFamily.IsIsolated`: the points of the regular zero-dimensional part.
* `SingularInstanton.TranslationFamily.complexOrientation`: the I-orientations that almost complex
  structures give.
* `SingularInstanton.TranslationFamily.HasSign`: the signs of these points.
* `SingularInstanton.TranslationFamily.chainMap`: their count, as a homomorphism of chain groups.
-/

open scoped Quaternion ContDiff
open MeasureTheory

noncomputable section

namespace Supplements.InstantonFamilies

/-- The set `B` is a closed ball in the 3-sphere of unit quaternions: the image of the closed unit
ball of `ℝ³` under a smooth map into the sphere that embeds it. -/
def IsClosedBall (B : Set ℍ[ℝ]) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ], (ContDiff ℝ ∞ φ ∧ ∀ p, ‖φ p‖ = 1) ∧
    (∀ p ∈ Metric.closedBall 0 1, Function.Injective (fderiv ℝ φ p)) ∧
    (Metric.closedBall 0 1).InjOn φ ∧ B = φ '' Metric.closedBall 0 1

end Supplements.InstantonFamilies

namespace SingularInstanton

open Supplements.InstantonFamilies

/-! ### Cobordisms with singular bundle data -/

section Cobordism

variable {n n₁ n₀ : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M M₁ M₀ : Form}

/-- A slice of a cobordism at the distance `s ≥ 0` from the start of a cylindrical end over the link
with an arc `Γ` with the auxiliary data `a`: the slice `K` of the surface is the link, the slice `R`
of the sheet is the arc, the metric with the Gram matrix `g` is `dt² + ǧ`, the connection `A` is the
model connection, and the perturbation term `Q` is `φ(s) V̂_π + ψ(s) V̂_π'` for the perturbation of
`a` and the secondary perturbation `f'`. -/
def IsEndSlice (a : AuxData Γ M) (f' : Form → ℝ) (s : ℝ) (K R : Set ℍ[ℝ])
    (g : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (A : Pair) (Q : Form → Form) : Prop :=
  K = {x | ∃ i θ, x = toQuaternion (Γ.link i θ)} ∧
    R = {x | ∃ r ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ.arcCoe r)} ∧
    ∀ x ∈ Γ.complement, (g x = productGram (a.metric x) ∧ A.1 x = 0 ∧ ∀ k, A.2 k x = M k x) ∧
      ∀ B k, Q B k x = starTwo a.metric (endCutoff s • variation Γ.complement a.perturbation B +
        endBump s • variation Γ.complement f' B) k x

/-- The slices `W`, the metric with the Gram matrices `G`, the perturbation term `P` and the model
connection `A₀` over `ℝ × S³` are those of a cobordism of pairs `(ℝ × S³, S)` with singular bundle
data, from the link with an arc `Γ₁` with the auxiliary data `a₁` to `Γ₀` with `a₀`, with the
cylindrical ends `t ≤ s₁` and `s₀ ≤ t`.  With the ends `t ≤ 0` and `1 ≤ t` these are the data of
`SingularInstanton.CobordismData`: `SingularInstanton.isSingularCobordism_zero_one_iff`.  The
cobordisms between the resolutions of a link diagram with their pieces translated are of this kind:
`FurtherProofs.SingularCube.isSingularCobordism_pair`.

Convention: `W = ℝ × S³`, with the time in place of `ln r` and ends at any two times; singular bundle data are a sheet with a model connection, and `φ`, `ψ` are fixed functions; the classes `z` and connections `A_o` belong to the moduli spaces, and perturbations between the ends to `IsFamilyBetween`. 

* `S` is an embedded surface, which need not be orientable; on the two ends it is the cylinder over
  the link.
* The singular bundle data are a sheet `R`, which is the cylinder over the arc on the two ends, and
  a model connection `A₀` for `S` and `R`, which is that of the link there; `W t` is the complement
  of `S` and `R` in the slice at the time `t`.
* `G` is an orbifold metric with cone angle `π` along `S`, and `dt² + ǧ₁` and `dt² + ǧ₀` on the
  ends.
* `P` is supported on the ends.  There it is `φ V̂_π + ψ V̂_π'` for a cut-off function `φ`, a bump
  function `ψ` in the collar, the perturbation `π` of the auxiliary data and a secondary one `π'`.

See more: kronheimer-mrowka-unknot-detector p.37
See more: kronheimer-mrowka-unknot-detector p.38 -/
def IsSingularCobordism (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath)
    (S : Set (ℝ × ℍ[ℝ])) (s₁ s₀ : ℝ) (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) : Prop :=
  ∃ R f₁ f₀, (s₁ < s₀ ∧ W = sliceComplement S R) ∧
    (IsSurface S ∧ IsSheet S R ∧ IsSingularModelAlong S R A₀ ∧ IsOrbifoldMetricAlong S G) ∧
    (IsHolonomyPerturbation Γ₁.complement a₁.metric M₁ f₁ ∧
      IsHolonomyPerturbation Γ₀.complement a₀.metric M₀ f₀) ∧
    ∀ t, (t ≤ s₁ → IsEndSlice a₁ f₁ (s₁ - t) (Prod.mk t ⁻¹' S) (Prod.mk t ⁻¹' R) (G t) (A₀ t)
        (P t)) ∧
      (s₀ ≤ t → IsEndSlice a₀ f₀ (t - s₀) (Prod.mk t ⁻¹' S) (Prod.mk t ⁻¹' R) (G t) (A₀ t) (P t)) ∧
      (s₁ < t → t < s₀ → ∀ B k, ∀ x ∈ W t, P t B k x = 0)

end Cobordism

/-! ### Cutting out pieces and gluing them back -/

section Pieces

variable {N : ℕ}

/-- The time at which the translated data show what the original data show at the time `t`: in
the ball `B i`, `i ∈ I`, it is `t - τ i`, and outside these balls it is `t`. -/
def movedTime (B : Fin N → Set ℍ[ℝ]) (I : Finset (Fin N)) (τ : Fin N → ℝ) (t : ℝ) (x : ℍ[ℝ]) :
    ℝ :=
  t - ∑ i ∈ I, (B i).indicator (fun _ => τ i) x

/-- The surface `S` with its pieces in the cylinders over the balls `B i`, `i ∈ I`, cut out and
glued back moved by the times `τ i`. -/
def movedSurface (B : Fin N → Set ℍ[ℝ]) (I : Finset (Fin N)) (S : Set (ℝ × ℍ[ℝ]))
    (τ : Fin N → ℝ) : Set (ℝ × ℍ[ℝ]) :=
  {p | (movedTime B I τ p.1 p.2, p.2) ∈ S}

/-- The metric with Gram matrix `G` with its pieces over the balls `B i`, `i ∈ I`, cut out and
glued back moved by the times `τ i`.  An almost complex structure is moved in the same way. -/
def movedGram (B : Fin N → Set ℍ[ℝ]) (I : Finset (Fin N)) (G : Gram4) (τ : Fin N → ℝ) : Gram4 :=
  fun t x => G (movedTime B I τ t x) x

/-- Outside the pieces `[0, 1] × B i`, `i ∈ I`, the surface `S` and the metric `G` off `S` are
products: they do not depend on the time for `t ≤ 0` and away from the balls, where the metric is
`dt² + g₁`, nor for `1 ≤ t`, where it is `dt² + g₀`. -/
def IsProductOutsidePieces (B : Fin N → Set ℍ[ℝ]) (I : Finset (Fin N)) (S : Set (ℝ × ℍ[ℝ]))
    (G : Gram4) : Prop :=
  ∃ g₁ g₀ : Gram, ∀ t x, ‖x‖ = 1 →
    ((t ≤ 0 ∨ ∀ i ∈ I, x ∉ B i) → ((t, x) ∈ S ↔ (0, x) ∈ S) ∧
      ((t, x) ∉ S → G t x = productGram (g₁ x))) ∧
    (1 ≤ t → ((t, x) ∈ S ↔ (1, x) ∈ S) ∧ ((t, x) ∉ S → G t x = productGram (g₀ x)))

/-- The point `p` is a critical point of the time on the surface `S` in `ℝ × S³`: it lies on `S`,
and the velocity of every curve on `S` through `p` has no component in the direction of time. -/
def IsTimeCritical (S : Set (ℝ × ℍ[ℝ])) (p : ℝ × ℍ[ℝ]) : Prop :=
  p ∈ S ∧ ∀ (γ : ℝ → ℝ × ℍ[ℝ]) (w : ℝ × ℍ[ℝ]), γ 0 = p → (∀ s, γ s ∈ S) → HasDerivAt γ w 0 →
    w.1 = 0

end Pieces

namespace TranslationFamily

variable {N : ℕ} (I : Finset (Fin N)) (hI : I.Nonempty) (W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ])
  (G : (Fin N → ℝ) → Gram4) (P : (Fin N → ℝ) → ℝ → Form → Form) (A₀ : (Fin N → ℝ) → PairPath)
  (J : (Fin N → ℝ) → Gram4) (χ : Fin N → ℍ[ℝ] → ℝ)

/-! ### The moduli space over the family -/

/-- The space `Ğ` of the normalised translation vectors: those of sum zero that do not move the
pieces outside `I`.  They represent the quotient of `G = ℝ^I` by simultaneous translations. -/
def parameterSpace : Submodule ℝ (Fin N → ℝ) where
  carrier := {τ | (∀ i, i ∉ I → τ i = 0) ∧ ∑ i, τ i = 0}
  zero_mem' := by simp
  add_mem' h h' := by simp_all [Finset.sum_add_distrib]
  smul_mem' c _ h := by simp_all [← Finset.mul_sum]

/-- The time before which all slices are those of the incoming end. -/
def lower (τ : Fin N → ℝ) : ℝ := I.inf' hI τ

/-- The time after which all slices are those of the outgoing end. -/
def upper (τ : Fin N → ℝ) : ℝ := I.sup' hI τ + 1

/-- A connection that joins `β₁` to `β₀`: the model connection plus the differences from the
models `M₁`, `M₀` of the ends, cut off before `lower τ` and after `upper τ`. -/
def reference (τ : Fin N → ℝ) (M₁ M₀ β₁ β₀ : Form) : PairPath := fun t =>
  A₀ τ t + (0, Real.smoothTransition (lower I hI τ - t) • (β₁ - M₁) +
    Real.smoothTransition (t - upper I hI τ) • (β₀ - M₀))

/-- The electric part of `F_A⁺ + V`, for the metric with Gram matrix `g` and the self-dual 2-form
with the electric part `V`. -/
def equation (g : Gram4) (V : ℝ → Form) (A : PairPath) (t : ℝ) (k : Fin 3) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  selfDualPart g (curvatureElectric A) (fun r => curvatureForm (A r).2) t k x + V t k x

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}

/-- The connection `A` is a solution at the parameter `τ` from `β₁` to `β₀`: a smooth connection
over the cobordism of pairs `(ℝ × S³, S)` at `τ`, whose ends are the cylinders over the two links
with their auxiliary data `a₁` and `a₀`, with the limits `β₁` and `β₀`, that solves the perturbed
anti-self-duality equations.  The surface `S` is that of the family at `τ`: it is the singular set
of the orbifold metric, which determines it. -/
def IsSolution (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) (τ : Fin N → ℝ) (β₁ β₀ : Form)
    (A : PairPath) : Prop :=
  (∃ S P', IsSingularCobordism (W τ) (G τ) P' (A₀ τ) S (lower I hI τ) (upper I hI τ) a₁ a₀ ∧
      IsOrbifoldForm S (W τ) (G τ) (A₀ τ) (A - A₀ τ)) ∧
    IsSmoothSection (W τ) (fun t => restrict (W τ t) (A t)) ∧
    (fun t => restrict (W τ t) (A t - reference I hI A₀ τ M₁ M₀ β₁ β₀ t)) ∈
      cobordismSections (W τ) (G τ) (P τ) (A₀ τ) ∧
    ∀ t k, ∀ x ∈ W τ t, equation (G τ) (fun r => P τ r (A r).2) A t k x = 0

/-- The dimension of the moduli space over `Ğ` at the solution `A` at `τ` is `d`: the index of the
linearised operator `D_A` from `L²₁` to `L²` plus the dimension of `Ğ`. -/
def HasDimension (τ : Fin N → ℝ) (A : PairPath) (d : ℤ) : Prop :=
  HasIndex (W τ) (G τ) (P τ) A (d - Module.finrank ℝ (parameterSpace I))

/-! ### Families of cobordisms -/

/-- The time by which the translation of the pieces by `v` moves the point `x` of the sphere. -/
def displacement (v : Fin N → ℝ) (x : ℍ[ℝ]) : ℝ := ∑ i, v i * χ i x

/-- The functions `χ i` are smooth on the sphere, and for every `v` in `Ğ` the diffeomorphism
`(t, x) ↦ (t + displacement χ v x, x)` carries the cobordism at `τ` to the one at `τ + v`. -/
def IsTrivialisation (τ : Fin N → ℝ) : Prop :=
  (∀ i, SmoothOn (χ i) (Metric.sphere 0 1)) ∧
    ∀ (v : parameterSpace I) t x, x ∈ W (τ + v) (t + displacement χ v x) ↔ x ∈ W τ t

/-- The translation vector `τ` with all moving pieces translated further by `c`. -/
def translate (c : ℝ) (τ : Fin N → ℝ) : Fin N → ℝ := fun i => if i ∈ I then τ i + c else τ i

/-- The perturbation term `Q` on the slice `V` with the metric with the Gram matrix `g` is one of a
cylinder: the slice is that of the cylinder over a link with an arc with auxiliary data, and `Q` is
the gradient of a linear combination of holonomy perturbations. -/
def IsCylinderTerm (V : Set ℍ[ℝ]) (g : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (Q : Form → Form) : Prop :=
  ∃ (n : ℕ) (Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Form)
    (a : AuxData Γ M), V = Γ.complement ∧
      ∃ f ∈ Submodule.span ℝ {f | IsHolonomyPerturbation V a.metric M f}, ∀ x ∈ V,
        g x = productGram (a.metric x) ∧ ∀ B k, Q B k x = starTwo a.metric (variation V f B) k x

/-- The perturbation terms `P` vary smoothly at the parameter `τ` and the time `t`.  Either they are
zero near them; or the slice there is that of the cylinder over a link with an arc with auxiliary
data, and for each singular connection `B` of the link the term at `B` is, at each point, a smooth
function of the parameter and the time. -/
def IsSmoothTermAt (τ : Fin N → ℝ) (t : ℝ) : Prop :=
  (∀ᶠ q in nhds (τ, t), ∀ B k, ∀ x ∈ W q.1 q.2, P q.1 q.2 B k x = 0) ∨
    ∃ (n : ℕ) (Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Form)
      (a : AuxData Γ M), (W τ t = Γ.complement ∧
        ∀ x ∈ W τ t, G τ t x = productGram (a.metric x)) ∧
        ∀ B ∈ configurationSpace Γ.complement a.metric M, ∀ k, ∀ x ∈ W τ t,
          ContDiffAt ℝ ∞ (fun q : (Fin N → ℝ) × ℝ => P q.1 q.2 B k x) (τ, t)

/-- **A family of cobordisms with translated pieces** over the space `Ğ` of the normalised
translation vectors, between two links with an arc with the auxiliary data `a₁` and `a₀`.  The
cobordisms between two resolutions of a link diagram, with their pieces translated, form such a
family: `FurtherProofs.SingularCube.isFamilyBetween_pair`.  The parts in `ℝ × B i` of a surface,
for disjoint closed balls `B i`, are cut out and glued back translated by the times `τ i`.
Elsewhere surface and metric are products, the sheet is the cylinder over the arc, and the time has
one critical point in each ball or none at all.  The perturbation term is that of the ends with
secondary perturbations in the collars; it moves along when all pieces do, and varies smoothly. The
perturbation may be another combination of holonomy perturbations at each time, and is smooth at
each connection and point. The source's come from one Banach space and are bounded.

Convention: on `ℝ × S³`, over the parameters of sum zero; the critical point in `B i` is at `τ i + σ i`, for a constant `σ i`; a cylinder, without any, is admitted; any combination of holonomy perturbations in the cylinders, of which p.45 gives a case; they move along, as the `ℝ`-action on `M_vu` needs. In full: `σ i` is the time of the critical point in the original surface, and the source adjusts the parameter by it; translations of all pieces by the same time act on the moduli space of the whole family, for which the perturbations have to move along; the source's cut-off functions are smooth, and how its secondary perturbations depend on the metric it does not say: smoothly.

See more: kronheimer-mrowka-unknot-detector p.82
See more: kronheimer-mrowka-unknot-detector p.41
See more: kronheimer-mrowka-unknot-detector p.45
See more: kronheimer-mrowka-unknot-detector p.83 -/
def IsFamilyBetween (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) : Prop :=
  ∃ (B : Fin N → Set ℍ[ℝ]) (S : Set (ℝ × ℍ[ℝ])),
    ((∀ i ∈ I, IsClosedBall (B i)) ∧ (I : Set (Fin N)).PairwiseDisjoint B ∧
      IsProductOutsidePieces B I S (G 0)) ∧
    ((∃ (σ : Fin N → ℝ) (b : Fin N → ℍ[ℝ]), (∀ i ∈ I, b i ∈ B i) ∧ ∀ τ p,
        IsTimeCritical (movedSurface B I S τ) p ↔ ∃ i ∈ I, p = (τ i + σ i, b i)) ∨
      ∀ τ p, ¬IsTimeCritical (movedSurface B I S τ) p) ∧
    (∀ τ, W τ = sliceComplement (movedSurface B I S τ)
          {p | ∃ r ∈ Set.Icc (0 : ℝ) 1, p.2 = toQuaternion (Γ₀.arcCoe r)} ∧
      ∀ t, ∀ x ∈ W τ t, G τ t x = movedGram B I (G 0) τ t x) ∧
    (∀ τ : parameterSpace I, ∃ P', IsSingularCobordism (W τ) (G τ) P' (A₀ τ)
        (movedSurface B I S τ) (lower I hI τ) (upper I hI τ) a₁ a₀ ∧
      ∀ t, (∀ b k, ∀ x ∈ W τ t, P τ t b k x = P' t b k x) ∨
        t ∈ Set.Ioo (lower I hI τ - 1) (upper I hI τ + 1) ∧
          IsCylinderTerm (W τ t) (G τ t) (P τ t)) ∧
    (∀ τ c t b k, ∀ x ∈ W τ t, P (translate I c τ) (t + c) b k x = P τ t b k x) ∧
    ∀ τ t, IsSmoothTermAt W G P τ t

/-- **The moduli space `M̆(β₁, β₀) → Ğ` over a family of translated metrics**, for a family of
cobordisms between two links with auxiliary data and critical points `β₁` and `β₀` of the two ends:
the pairs `(τ, [A])` of a parameter `τ` in `Ğ`, a translation vector up to simultaneous translation,
and of the gauge class of a solution `A` over the cobordism of pairs at `τ`, from any gauge
representative `B₁` of `β₁` to any gauge representative `B₀` of `β₀`. For one piece, which has one
normalised translation, it consists of the gauge classes of the solutions over the one cobordism
(`SingularInstanton.TranslationFamily.mem_moduliSpace_iff_isInstanton`). The points over `τ` are
gauge classes of orbifold connections along the surface of the cobordism at `τ`:
`SingularInstanton.TranslationFamily.exists_isOrbifoldForm`. If translations of all pieces carry the
family along, it is the quotient by them of the moduli space over all translation vectors:
`SingularInstanton.TranslationFamily.exists_quotient_moduliSpace`.

See more: kronheimer-mrowka-unknot-detector p.85
See more: kronheimer-mrowka-unknot-detector p.42
See more: kronheimer-mrowka-unknot-detector p.41
Convention: `M̆` as a set over the `Ğ` of sum zero; on `ℝ × S³`, for `v ≠ u`, where translations act freely; for all perturbations, generic or not (`IsRegularModuli`); smooth solutions of all classes `z`, those of the bundle of `A₀` if no surface component is closed; dimension by index; empty for other data. -/
def moduliSpace (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) (β₁ β₀ : Form) :
    Set (parameterSpace I × Set PairPath) :=
  {O | IsFamilyBetween I hI W G P A₀ a₁ a₀ ∧ ∃ B₁ ∈ a₁.gaugeClass β₁, ∃ B₀ ∈ a₀.gaugeClass β₀,
    ∃ A, IsSolution I hI W G P A₀ a₁ a₀ O.1 B₁ B₀ A ∧ O.2 = cobordismGaugeOrbit (W O.1) A}

/-! ### Regular solutions -/

/-- The connection `A = c dt + B` pushed forward by `(t, x) ↦ (t + h x, x)`: the pull-back by the
inverse map, `c(t - h) (dt - dh) + B(t - h)`. -/
def slide (h : ℍ[ℝ] → ℝ) (A : PairPath) : PairPath := fun t =>
  (fun x => (A (t - h x)).1 x,
    fun k x => (A (t - h x)).2 k x - frameDeriv k h x • (A (t - h x)).1 x)

/-- The metric with Gram matrix `g` pulled back by `(t, x) ↦ (t + h x, x)`.  The derivative of this
map keeps `∂/∂t` and carries `e_k` to `e_k + (e_k h) ∂/∂t`. -/
def pullback (h : ℍ[ℝ] → ℝ) (g : Gram4) : Gram4 := fun t x =>
  let T := (1 : Matrix (Fin 4) (Fin 4) ℝ).updateRow 0 (Fin.cons 1 fun k => frameDeriv k h x)
  T.transpose * g (t + h x) x * T

/-- The electric part of `F_A⁺ + V̂(A)` for the connection `A` on the cobordism at `τ` and for the
metric and the perturbation of the parameter `τ + v`.  These are pulled back to the cobordism at `τ`
by the diffeomorphism that carries it to the one at `τ + v`. -/
def familyEquation (τ : Fin N → ℝ) (A : PairPath) (t : ℝ) (k : Fin 3) (x : ℍ[ℝ])
    (v : parameterSpace I) : ℍ[ℝ] :=
  let h := displacement χ v
  equation (pullback h (G (τ + v)))
    (fun r l y => P (τ + v) (r + h y) (slide h A (r + h y)).2 l y) A t k x

/-- The derivative of `F_A⁺ + V̂(A)` at the connection `A` in the direction `v` of the metric and
the perturbation, as a pair with function component zero. -/
def variationField (τ : Fin N → ℝ) (A : PairPath) (v : parameterSpace I) : PairPath := fun t =>
  restrict (W τ t) (0, fun k x => fderiv ℝ (familyEquation I G P χ τ A t k x) 0 v)

/-- **Regularity of a solution** of the equation with a parameter: over a family of cobordisms with
singular bundle data between links with auxiliary data, the connection `A` is a solution at the
parameter `τ` in `Ğ` between critical points, and the differential of `(A, τ) ↦ F_A⁺ + V̂_τ(A)` at
it exists and is onto, from `L²₁` to `L²`.  On a 1-form `u` and a tangent vector `v` of `Ğ` the
differential is the 2-form in `D_A u`, the self-dual part of `d_A u` with the derivative of the
perturbation term, plus the derivative in the metric and the perturbation of the family.  Over the
orbifold of a cobordism this says that the linearised equation in the connection and the parameter
is onto: `FurtherProofs.Orbifold.IsFamilyReading.isRegular_iff`.  Over the families of a cube of
resolutions all functions `χ i` that carry the pieces along give the same regular solutions:
`FurtherProofs.SingularCube.PairMember.isRegular_iff_isRegular`.

See more: kronheimer-mrowka-unknot-detector p.41
See more: kronheimer-mrowka-unknot-detector p.33
Convention: on `ℝ × S³`, for the metrics of §6 modulo simultaneous translation, read on one cobordism by the diffeomorphisms of the functions `χ i`, which carry the pieces along; that they do and the differential exists is asked for; `L²` unweighted, as on p.33 for non-degenerate limits; solutions are smooth. -/
def IsRegular (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) (τ : parameterSpace I) (β₁ β₀ : Form)
    (A : PairPath) : Prop :=
  let S := cobordismSpaces (W τ) (G τ)
  let D := cobordismOperator (W τ) (G τ) (P τ) A
  (τ, cobordismGaugeOrbit (W τ) A) ∈ moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀ ∧
    IsSolution I hI W G P A₀ a₁ a₀ τ β₁ β₀ A ∧ IsTrivialisation I W χ τ ∧
    (∀ t k, ∀ x ∈ W τ t, DifferentiableAt ℝ (familyEquation I G P χ τ A t k x) 0) ∧
    ∀ w ∈ S.values 0, ∃ u ∈ S.domain D 0, ∃ v, ∀ᵐ p ∂cylinderMeasure,
      (S.extend D 0 u p).2 + (valueAt (variationField I W G P χ τ A v) p).2 = (w p).2

/-- **Good and `d`-good perturbations over a family** of cobordisms between two links with auxiliary
data: for all critical points `β₁` of the incoming end and `β₀` of the outgoing end and all integers
`d' ≤ d` the `d'`-dimensional part `M̆(β₁, β₀)_d'` of the moduli space over the family consists of
regular solutions.  For `d = ⊤` the perturbation is good: the whole moduli spaces consist of regular
solutions, which is the conclusion of Proposition 3.10.  For an integer `d` it is `d`-good.  Over
the families of a cube of resolutions it holds as soon as the equations over the families are
regular: `FurtherProofs.SingularCube.isRegularModuli_pair`.  Over the families of a cube of
resolutions every solution has a dimension, so a perturbation is good exactly if all solutions in
the moduli spaces are regular: `FurtherProofs.SingularCube.isRegularModuli_top_iff`.

See more: kronheimer-mrowka-unknot-detector p.41
See more: kronheimer-mrowka-tait-colorings-instanton p.18
See more: kronheimer-mrowka-unknot-detector p.42
Convention: the conclusion of Proposition 3.10 as a predicate: good for `d = ⊤`, `d`-good for an integer `d`, as p.18 says for trajectories, here over `Ğ` and for all `z`; the counts (p.87) and Prop. 6.4 need `d ≤ 1`, as data near broken metrics are given; critical points are non-degenerate by `AuxData`. -/
def IsRegularModuli (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) (d : WithTop ℤ) : Prop :=
  IsFamilyBetween I hI W G P A₀ a₁ a₀ ∧ ∀ (β₁ β₀ : Form) (τ : parameterSpace I) (A : PairPath),
    (τ, cobordismGaugeOrbit (W τ) A) ∈ moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀ →
      IsSolution I hI W G P A₀ a₁ a₀ τ β₁ β₀ A → ∀ d' : ℤ, d' ≤ d → HasDimension I W G P τ A d' →
        IsRegular I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A

/-- The pair `(τ, [A])` is a point of the zero-dimensional part `M̆(β₁, β₀)_0` of the regular moduli
space over the family: `A` is a regular solution at the parameter `τ` in `Ğ`, and the index of `D_A`
plus the dimension of `Ğ`, which is the dimension of the moduli space there, is zero. These points
are the regular solutions of the equation over the whole family:
`FurtherProofs.Orbifold.IsFamilyReading.isIsolated_iff_isRegular`.

See more: kronheimer-mrowka-unknot-detector p.42
Convention: only `v ≠ u`, where translations act freely; `Ğ` is the translation vectors of sum zero; on `ℝ × S³`; the index is that of `D_A` with gauge fixing from `L²₁` to `L²`, with smooth representatives of solutions. -/
def IsIsolated (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) (τ : parameterSpace I) (β₁ β₀ : Form)
    (A : PairPath) : Prop :=
  IsRegular I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A ∧ HasDimension I W G P τ A 0

/-! ### Signs -/

/-- The vectors `e_i - e_{i₀}` of `Ğ`, where `i₀` is the first moving piece and `i` runs through the
others in increasing order.  With `(1, …, 1)` before them they are a positive basis of `ℝ^I`, so
they are a positive basis of `Ğ` for the orientation with `ℝ^I = ℝ × Ğ`. -/
def direction (j : Fin (I.erase (I.min' hI)).card) : parameterSpace I :=
  ⟨Pi.single ((I.erase (I.min' hI)).orderEmbOfFin rfl j) 1 - Pi.single (I.min' hI) 1, by
    have h : ∀ {i j}, i ∈ I → j ∉ I → (Pi.single i 1 : Fin N → ℝ) j = 0 := fun hi hj =>
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj).symm 1
    exact ⟨fun i hi => by rw [Pi.sub_apply, h (I.min'_mem hI) hi, sub_zero, h
      (Finset.mem_of_mem_erase ((I.erase (I.min' hI)).orderEmbOfFin_mem rfl j)) hi], by simp⟩⟩

/-- The border of the linearised operator at `(τ, A)` by the derivatives along a positive basis of
`Ğ`: one unknown for each of its vectors, and no equation. -/
def border (τ : Fin N → ℝ) (A : PairPath) : Border PairPath PairPath :=
  ⟨(I.erase (I.min' hI)).card, 0, fun j => variationField I W G P χ τ A (direction I hI j),
    fun _ => Fin.elim0, 0⟩

/-- The sign by which `M̆`, oriented by `M = ℝ × M̆` with the translations first, differs from `M̆`
oriented fibre first as the moduli space parametrised by `Ğ`, for `d = dim Ğ = dim G - 1`: it is
`(-1)^d`, the sign of moving the translation coordinate past the fibre of index `-d`. -/
def quotientSign (d : ℕ) : ℤ := (-1) ^ d

/-- The weight that turns the sign of the border of the `d = dim Ğ` parameters into the sign of the
point in `M̆`, oriented by `M = ℝ × M̆` with `M` oriented fibre first over `G`: `(-1)^(d(d-1)/2)`
for pairing the cokernel of `D_A` with the parameters, which gives the orientation fibre first over
`Ğ`, times the sign `quotientSign d` between the two orientations of `M̆`. -/
def pointWeight (d : ℕ) : ℤ :=
  quotientSign d * (-1) ^ (d * (d - 1) / 2)

/-- The almost complex structure `J` orients the cobordism with the surface `S` and the cylindrical
ends `t ≤ s₁` and `s₀ ≤ t`: the surface is a complex curve of `J`, and on the two ends `J` is
invariant under translations and is the structure of the vector field `J₁` or `J₀` of the end, of
which the part of `J(∂/∂t)` along the sphere is a positive multiple. -/
def IsOrientation (J : Gram4) (S : Set (ℝ × ℍ[ℝ])) (s₁ s₀ : ℝ) (J₁ : TangentField Γ₁.link)
    (J₀ : TangentField Γ₀.link) : Prop :=
  IsAlmostComplex S J ∧ ∀ x, ‖x‖ = 1 →
    (∃ r > 0, ∀ t ≤ s₁, J t x = J s₁ x ∧ ∀ k : Fin 3, J t x k.succ 0 = r * J₁.toFun k x) ∧
      ∃ r > 0, ∀ t, s₀ ≤ t → J t x = J s₀ x ∧ ∀ k : Fin 3, J t x k.succ 0 = r * J₀.toFun k x

/-- The connection `A_θ` over the cobordism at `τ`: the model connection, changed on the two ends to
the base points of their auxiliary data. -/
def baseConnection (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) (τ : Fin N → ℝ) : PairPath :=
  reference I hI A₀ τ M₁ M₀ a₁.basepoint a₀.basepoint

/-- The two I-orientations of the cobordism at `τ`, as in
`SingularInstanton.CobordismData.orientations`: the orientations of the determinant line of
`D_{A_θ}`. -/
def orientations (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) (τ : Fin N → ℝ) :
    Set (Set (Border PairPath PairPath)) :=
  (cobordismSpaces (W τ) (G τ)).orientations
    (cobordismOperator (W τ) (G τ) (P τ) (baseConnection I hI A₀ a₁ a₀ τ))

/-- **The I-orientation of the cobordism at `τ` that the almost complex structure `J τ` gives**, as
`SingularInstanton.CobordismData.complexOrientation` for one cobordism: the linearised operator of
the connection `A_θ` between the base points of the two ends is homotopic to the complex linear
operator of `J τ`, whose complex orientation gives that of `D_{A_θ}`.  On the ends the homotopy
stops at the base points.  So for framings `b₁` and `b₀` of the operators of the base points it is
the set of the framings `b` of `D_{A_θ}` such that transport carries `b` followed by `b₁` to a
complex framing followed by `b₀`.  In terms of determinant lines, it consists of the framings `b`
for which the lines of the operators of the homotopy have orientations that depend continuously on
the parameter and join the orientation by `b` followed by `b₁` to that by a complex framing followed
by `b₀`: `SingularInstanton.TranslationFamily.mem_complexOrientation_iff_exists_ray`.  The homotopy
from the linearised operator to `∂̄ + ∂̄*` gives the same orientations:
`FurtherProofs.Orbifold.IsFamilyReading.complexOrientation_eq_dolbeaultOrientation`.

Convention: `W = ℝ × S³` with its ends, and trivial `φ`; `J τ` is made orthogonal for the metric, and if it does not orient the cobordism the set is empty; an orientation of a determinant line is a class of framings of relative sign `1`, `b₁`, `b₀` stand for theirs; complex framing first. 

See more: kronheimer-mrowka-unknot-detector p.65
See more: kronheimer-mrowka-unknot-detector p.62 -/
def complexOrientation (a₁ : AuxData Γ₁ M₁) (J₁ : TangentField Γ₁.link) (a₀ : AuxData Γ₀ M₀)
    (J₀ : TangentField Γ₀.link) (b₁ b₀ : Border PairPath PairPath) (τ : Fin N → ℝ) :
    Set (Border PairPath PairPath) :=
  let A := baseConnection I hI A₀ a₁ a₀ τ
  {b | (∃ S P', IsSingularCobordism (W τ) (G τ) P' (A₀ τ) S (lower I hI τ) (upper I hI τ) a₁ a₀ ∧
        IsOrientation (J τ) S (lower I hI τ) (upper I hI τ) J₁ J₀) ∧
      (cobordismSpaces (W τ) (G τ)).IsFraming (cobordismOperator (W τ) (G τ) (P τ) A) b ∧
      HasProductSign (W τ) (G τ) (P τ)
        (orthogonalStructure (J τ) (G τ) (lower I hI τ) (upper I hI τ) J₁.toFun J₀.toFun) A
        {b} {b₁} {b₀} 1}

/-- The point `(τ, [A])` of the zero-dimensional part of `M̆` (`IsIsolated`) carries the orientation
`o₁ ∈ Λ(β₁)` to `σ = ±1` times `o₀ ∈ Λ(β₀)`, for the I-orientation `μ` of the cobordism at `τ`: on
generators this is the isomorphism `ℤΛ(β₁) → ℤΛ(β₀)` of the point
(`FurtherProofs.Orbifold.IsFamilyReading.hasSign_iff_isJoinedProduct`).  The surface need not be
orientable.  Orientations of `β₁` and `β₀` are given by pairs of orientations of the base point and
of the critical point, and they are compared with `μ` as for one cobordism
(`SingularInstanton.IsCobordismSign`); but in place of the invertible operator `D_A` there is `D_A`
with its border by the derivatives along a positive basis of `Ğ`, and the weight `pointWeight`.

Convention: `ℝ` in (35) is the centre of mass, along `(1,…,1)`, as in Lemma 6.3, which gives (36); along the action `τ ↦ τ - t` of p.85 the sign (36) would be the opposite, p.90's too. Parameters before `o₁`, later pieces first; `J` of the ends as in §5.1, complex framing first; weights `exp(-εt)` of (11).

Here `M̆` is oriented by `M = ℝ × M̆`, with `ℝ` first, and `M` fibre first over `G = ℝ^I`.  For any
number of pieces `σ` is the sign of the point for this orientation, by
`SingularInstanton.TranslationFamily.hasSign_iff_hasTangentSign`.  The factor `ℝ` is the centre of
mass of the translation vector, by which `Ğ` is oriented too, so this orientation of `M̆` is
`(-1)^(dim G - 1)` times that as a moduli space over `Ğ` (`quotientSign`).

See more: kronheimer-mrowka-unknot-detector p.87
See more: kronheimer-mrowka-unknot-detector p.42
See more: kronheimer-mrowka-unknot-detector p.40 -/
def HasSign (a₁ : AuxData Γ₁ M₁) (J₁ : TangentField Γ₁.link) (a₀ : AuxData Γ₀ M₀)
    (J₀ : TangentField Γ₀.link) (μ : Set (Border PairPath PairPath)) (β₁ β₀ : Form)
    (o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath))
    (τ : parameterSpace I) (A : PairPath) (σ : ℤ) : Prop :=
  IsIsolated I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A ∧ μ ∈ orientations I hI W G P A₀ a₁ a₀ τ ∧
    (o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁ ∧
      o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀) ∧
    ∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
      HasJoinedSign (W τ) (G τ) (P τ) a₁.basepoint a₀.basepoint β₁ β₀ A
        (baseConnection I hI A₀ a₁ a₀ τ) {border I hI W G P χ τ A} κ₁ κ₀ μ
        (pointWeight (I.erase (I.min' hI)).card * σ)

/-- The count `m̆ : C(S³, K₁) → C(S³, K₀)` of the zero-dimensional part of the moduli space over a
family of cobordisms from the link with an arc `Γ₁` with the auxiliary data `a₁` to `Γ₀` with `a₀`,
with translated metrics, modulo simultaneous translation, as a homomorphism of the instanton chain
groups.

Convention: for `v > u` only, `v = u` being `floerDifferential`; `ℝ` in (35) is the centre of mass, as in Lemma 6.3, so that (36) and p.90 hold; `J` gives the I-orientation (p.65, p.111): surfaces are orientable; `ℝ^I` is oriented standardly, determinant lines by framings; 0 for other data and infinite counts. In full: data that are no such family have no points, and the value is 0 if infinitely many points or chains occur; on p.90 one piece gives the map of the cobordism.

As for one cobordism (`SingularInstanton.cobordismChainMap`), the oriented critical point
`(β₁, τ₁, o₁)` goes to the sum, over the critical points `β₀` of the outgoing end and the points
`(τ, [A])` of `M̆(β₁, β₀)_0`, of `(β₀, τ₀, o₀)` times the sign of the point (`HasSign`).  The
framings `τ₁`, `τ₀` of the base points of the two ends and the almost complex structures `J τ` give
the I-orientation; `M` is oriented fibre first over `G = ℝ^I`, with the coordinates in increasing
order, and `M̆` by `M = ℝ × M̆`.  In the bases of the critical points its entries are the signed
numbers of points: `SingularInstanton.HasFamilySigns.chainMap_apply`.

See more: kronheimer-mrowka-unknot-detector p.87
See more: kronheimer-mrowka-unknot-detector p.42
See more: kronheimer-mrowka-unknot-detector p.84 -/
def chainMap {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
    {J₀ : TangentField Γ₀.link} (τ₁ τ₀ : Border PairPath PairPath) :
    FloerChain a₁ J₁ →+ FloerChain a₀ J₀ :=
  countHom fun p q (O : parameterSpace I × Set PairPath) σ => p.1.2.1 = τ₁ ∧ q.1.2.1 = τ₀ ∧
    O ∈ moduliSpace I hI W G P A₀ a₁.tame a₀.tame p.1.1 q.1.1 ∧ ∃ A o₁ o₀,
      O.2 = cobordismGaugeOrbit (W O.1) A ∧ p.1.2 ∈ o₁.1 ×ˢ o₁.2 ∧ q.1.2 ∈ o₀.1 ×ˢ o₀.2 ∧
        HasSign I hI W G P A₀ χ a₁.tame J₁ a₀.tame J₀
          (complexOrientation I hI W G P A₀ J a₁.tame J₁ a₀.tame J₀ τ₁ τ₀ O.1) p.1.1 q.1.1 o₁ o₀
          O.1 A σ

end TranslationFamily

end SingularInstanton
