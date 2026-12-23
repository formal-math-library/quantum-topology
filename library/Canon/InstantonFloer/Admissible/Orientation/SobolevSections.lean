/-
Weighted Sobolev spaces of sections over the cylinder on a closed 3-dimensional bifold, and the
framings of the elliptic operators that act on them.
-/
import Canon.InstantonFloer.Orientation
import Canon.InstantonFloer.Webs.FloerComplex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Elliptic operators on weighted Sobolev spaces over `ℝ × M`

The operators that orient critical connections and trajectories act on pairs of a section and a
1-form over the cylinder `ℝ × M`, with values in a bundle over the closed 3-dimensional bifold `M`,
from the Sobolev space `L²_{1,ε} = exp(-ε t) L²₁` to `L²_ε = exp(-ε t) L²`.  They are given by
formulas on smooth sections with compact support, which are dense, and are extended by continuity.
For all small `ε > 0` such an operator is Fredholm, and the orientations of its determinant line do
not depend on `ε`.

An orientation is given by a framing, a border that makes the operator invertible.  The vectors of
the border are smooth sections with compact support and its functions integrate against such
sections, so one border serves for all weights.

## Main definitions

* `InstantonFloer.Admissible.SectionClass`: sections over the cylinder up to null sets.
* `InstantonFloer.Admissible.totalNormSq`: the norm over `ℝ × M`, for a finite cover of `M` by
  compact parts of charts.
* `InstantonFloer.Admissible.sobolevSpace`: the space `exp(-ε t) L²_k`.
* `InstantonFloer.Admissible.extend`: the operator from `exp(-ε t) L²₁` to `exp(-ε t) L²`.
* `InstantonFloer.Admissible.IsFraming`, `InstantonFloer.Admissible.HasRelSign`: framings for all
  small weights and their relative signs.
* `InstantonFloer.Admissible.IsTransportSign`: their transport along families of operators.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb
open SingularInstanton (Border TransportSign relSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}

/-- The value of the path `u` of pairs at the time `p.1` and the point `p.2` of the chart `i`. -/
def valueAt (u : ℝ → FramePair A) (i : A.Index) (p : ℝ × Coord 3) : End3 × (Fin 3 → End3) :=
  ((u p.1).1 i p.2, (u p.1).2 i p.2)

variable (A) in
/-- The paths of pairs that vanish almost everywhere over each chart. -/
def nullPaths : Submodule ℝ (ℝ → FramePair A) where
  carrier := {u | ∀ i, ∀ᵐ p, valueAt u i p = 0}
  zero_mem' _ := .of_forall fun _ => rfl
  add_mem' {u v} hu hv i := by
    filter_upwards [hu i, hv i] with p h₁ h₂
    change valueAt u i p + valueAt v i p = 0
    rw [h₁, h₂, add_zero]
  smul_mem' c u hu i := by
    filter_upwards [hu i] with p h
    change c • valueAt u i p = 0
    rw [h, smul_zero]

variable (A) in
/-- The sections over the cylinder, up to equality almost everywhere. -/
abbrev SectionClass : Type _ := (ℝ → FramePair A) ⧸ nullPaths A

/-- The smooth sections over the cylinder with values in the bundle `P` that vanish for large
times. -/
def testSections (P : BifoldBundle A) : Set (ℝ → FramePair A) :=
  {u | (∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2) ∧
    (∀ i, ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i)) ∧ ∃ R : ℝ, ∀ t, R < |t| → u t = 0}

variable (A) in
/-- The finite covers of the bifold `M` by compact parts of charts: a finite set of charts, and the
part of each.  They exist if `M` is compact. -/
def compactCovers : Set (Finset A.Index × (A.Index → Set (Coord 3))) :=
  {K | (∀ i ∈ K.1, IsCompact (K.2 i) ∧ K.2 i ⊆ A.domain i) ∧
    ∀ p, ∃ i ∈ K.1, ∃ x ∈ K.2 i, A.chart i x = p}

/-- The square of the norm of `exp (ε t) u` in `L²_k` over the part `C` of the chart `i`. -/
def normSq (ε : ℝ) (k : ℕ) (i : A.Index) (C : Set (Coord 3)) (u : ℝ → FramePair A) : ENNReal :=
  ∑ j ∈ Finset.range (k + 1), ∫⁻ p in univ ×ˢ C,
    ‖iteratedFDeriv ℝ j (fun q => Real.exp (ε * q.1) • valueAt u i q) p‖ₑ ^ 2

/-- The square of the norm of `exp (ε t) u` in `L²_k` over the whole cylinder `ℝ × M`: the sum over
the parts of the cover `K`. -/
def totalNormSq (K : Finset A.Index × (A.Index → Set (Coord 3))) (ε : ℝ) (k : ℕ)
    (u : ℝ → FramePair A) : ENNReal :=
  ∑ i ∈ K.1, normSq ε k i (K.2 i) u

/-- The sections `φ n` tend to `u` in `exp (-ε t) L²_k` over the cylinder on the compact bifold `M`:
almost everywhere, and as a Cauchy sequence in the norm of each finite cover of `M`. -/
def TendsToIn (ε : ℝ) (k : ℕ) (φ : ℕ → ℝ → FramePair A) (u : ℝ → FramePair A) : Prop :=
  (∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ n) i p) atTop (𝓝 (valueAt u i p))) ∧
    (compactCovers A).Nonempty ∧ ∀ K ∈ compactCovers A,
      Tendsto (fun n : ℕ × ℕ => totalNormSq K ε k (φ n.1 - φ n.2)) atTop (𝓝 0)

/-- **The weighted Sobolev space** `L²_{k,ε} = exp (-ε t) L²_k` of sections over the cylinder with
values in the bundle `P` over a closed 3-dimensional bifold, for example a closed 3-manifold: the
completion of the smooth sections with compact support in the norm of `exp (ε t) u` in `L²_k`.

See more: kronheimer-mrowka-knots-sutures-excision p.5 ; kronheimer-mrowka-tait-colorings-instanton p.6
Convention: for a bifold that is not compact the set is empty; sections are pairs of a 0-form and a 1-form, in the frames of the charts, up to null sets and equivariant over orbifold charts; the space is the set of its elements; its norms, one for each finite cover by compact parts of charts, are equivalent -/
def sobolevSpace (P : BifoldBundle A) (ε : ℝ) (k : ℕ) : Set (SectionClass A) :=
  {u | ∃ (v : ℝ → FramePair A) (φ : ℕ → ℝ → FramePair A), Submodule.Quotient.mk v = u ∧
    (∀ n, φ n ∈ testSections P) ∧ TendsToIn ε k φ v}

/-- The section `w` is the image of the section `u` under the operator from `exp (-ε t) L²₁` to
`exp (-ε t) L²` that is `D` on the smooth sections with compact support. -/
def IsImage (P : BifoldBundle A) (ε : ℝ) (D : (ℝ → FramePair A) → ℝ → FramePair A)
    (u w : SectionClass A) : Prop :=
  ∃ (v v' : ℝ → FramePair A) (φ : ℕ → ℝ → FramePair A), Submodule.Quotient.mk v = u ∧
    Submodule.Quotient.mk v' = w ∧ (∀ n, φ n ∈ testSections P) ∧ TendsToIn ε 1 φ v ∧
      TendsToIn ε 0 (fun n => D (φ n)) v'

open Classical in
/-- The operator from `exp (-ε t) L²₁` to `exp (-ε t) L²` that is `D` on the smooth sections with
compact support: `u` goes to its only image, and to zero if it has no image or several.

See more: kronheimer-mrowka-unknot-detector p.35 ; standard
Convention: the sections are those of `sobolevSpace`, with one derivative; the value is the limit of the values on smooth sections with compact support, and zero where there is no such limit or more than one -/
def extend (P : BifoldBundle A) (ε : ℝ) (D : (ℝ → FramePair A) → ℝ → FramePair A)
    (u : SectionClass A) : SectionClass A :=
  if h : ∃! w, IsImage P ε D u w then h.choose else 0

variable (A) in
/-- The linear forms on sections that integrate against smooth functions with compact support over
finitely many charts. -/
def testForms : Submodule ℝ ((ℝ → FramePair A) → ℝ) :=
  Submodule.span ℝ {q | ∃ (i : A.Index) (η : ℝ × Coord 3 → End3 × (Fin 3 → End3)),
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ univ ×ˢ A.domain i ∧
      q = fun u => ∫ p, innerEnd (valueAt u i p).1 (η p).1 +
        ∑ μ, innerEnd ((valueAt u i p).2 μ) ((η p).2 μ)}

variable (A) in
/-- The linear forms of `testForms` on classes. -/
def classForms : Set (SectionClass A → ℝ) :=
  {q | ∃ r ∈ testForms A, q = fun u => r u.out}

/-- The border of classes given by the border `b` of paths. -/
def classBorder (b : Border (ℝ → FramePair A) (ℝ → FramePair A)) :
    Border (SectionClass A) (SectionClass A) :=
  ⟨b.m, b.n, fun j => Submodule.Quotient.mk (b.ψ j), fun u => b.Q u.out, b.M⟩

/-- The map `F` of sections on classes: it is applied to a representative.  It is used for maps that
act pointwise. -/
def mapClass (F : (ℝ → FramePair A) → ℝ → FramePair A) (u : SectionClass A) : SectionClass A :=
  Submodule.Quotient.mk (F u.out)

variable (P : BifoldBundle A) (D : (ℝ → FramePair A) → ℝ → FramePair A)

/-- The vectors of the border `b` are smooth sections with compact support, and its functions
integrate against such functions. -/
def IsTestBorder (b : Border (ℝ → FramePair A) (ℝ → FramePair A)) : Prop :=
  (∀ j, b.ψ j ∈ testSections P) ∧ ∀ i, (fun u => b.Q u i) ∈ testForms A

/-- The border `b` is a framing of the operator `D` from `exp (-ε t) L²₁` to `exp (-ε t) L²` for all
small `ε > 0`. -/
def IsFraming (b : Border (ℝ → FramePair A) (ℝ → FramePair A)) : Prop :=
  IsTestBorder P b ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), (classBorder b).IsFraming (extend P ε D)
    (sobolevSpace P ε 1) (sobolevSpace P ε 0) (classForms A)

/-- The border `b` is a complex framing of the operator `D`, for the complex structure `J`, for all
small weights. -/
def IsComplexFraming (J : (ℝ → FramePair A) → ℝ → FramePair A)
    (b : Border (ℝ → FramePair A) (ℝ → FramePair A)) : Prop :=
  IsTestBorder P b ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), (classBorder b).IsComplexFraming (extend P ε D)
    (mapClass J) (mapClass J) (sobolevSpace P ε 1) (sobolevSpace P ε 0) (classForms A)

/-- The relative sign of the borders `b` and `b'` over the operator `D` is `s` for all small
weights. -/
def HasRelSign (b b' : Border (ℝ → FramePair A) (ℝ → FramePair A)) (s : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), relSign (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0)
    (classForms A) (classBorder b) (classBorder b') = s

/-- For each small weight and then for all large `T`, transport along the operators `D T r`,
`0 ≤ r ≤ 1`, carries the framing `b T` to the framing `b' T` with the sign `s`. -/
def IsTransportSign (D : ℝ → ℝ → (ℝ → FramePair A) → ℝ → FramePair A)
    (b b' : ℝ → Border (ℝ → FramePair A) (ℝ → FramePair A)) (s : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop, TransportSign (fun r => extend P ε (D T r))
    (sobolevSpace P ε 1) (sobolevSpace P ε 0) (classForms A) (classBorder (b T))
    (classBorder (b' T)) s

end InstantonFloer.Admissible
