/-
String links in the cylinder over the disc and their link homotopy, after Habegger and Lin.
-/
import Canon.Clasper.StringLinkMonoid
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# String links in the cylinder over the disc, up to link homotopy

Points `p 0, …, p (n - 1)` of the open unit disc of `ℂ` are fixed.  A string link over them is a
smooth embedding of `n` intervals into the cylinder `D² × [0, 1]`, the `i`-th of which runs
upwards from `(p i, 0)` to `(p i, 1)`, vertically near both ends.  A link homotopy moves the
strings continuously in the closed cylinder, with fixed end points, so that different strings
stay disjoint.

## Main definitions

* `DiscStringLink p`: the string links over the points `p`.
* `DiscStringLink.LinkHomotopic p σ σ'`: link homotopy of two families of paths in the cylinder.
* `DiscStringLink.sublink f γ`: the string link of the strings picked out by `f`.

## See more

* Habegger and Lin, 1990 (link homotopy classification)
-/

open Set
open scoped Manifold ContDiff

noncomputable section

/-- The open unit disc of `ℂ`, the interior of the closed disc `D²`, as an open submanifold.

See more: standard textbooks
-/
abbrev DiscStringLink.openDisc : TopologicalSpace.Opens ℂ :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Points of the open unit disc, read as points of the interior of the manifold without boundary
`DiscStringLink.openDisc`. -/
def DiscStringLink.interiorPoints {n : ℕ} (p : Fin n ↪ DiscStringLink.openDisc) :
    Fin n ↪ 𝓘(ℝ, ℂ).interior DiscStringLink.openDisc :=
  ⟨fun i => ⟨p i, by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _⟩,
    fun _ _ h => p.injective (congrArg Subtype.val h)⟩

/-- The string links over the points `p 0, …, p (n - 1)` of the open unit disc: the string links
in vertical position of the surface `openDisc`.  So a string link is given by `n` smooth curves,
which on `[0, 1]` are immersed, injective and disjoint paths in the cylinder `D² × [0, 1]`, the
`i`-th from `(p i, 0)` to `(p i, 1)`, with interior points in the interior of the cylinder and
equal to `t ↦ (p i, t)` near both ends.

See more: kotorii-mizusawa-implementation-habegger-lin p.2
See more: habiro-claspers p.38
Convention: strands run upwards and are vertical at unit speed near both ends; the parameter of a strand is extended to the real line by the vertical line over its point; `n` may be zero. -/
abbrev DiscStringLink {n : ℕ} (p : Fin n ↪ DiscStringLink.openDisc) : Type :=
  Clasper.VerticalStringLink 𝓘(ℝ, ℂ) (DiscStringLink.interiorPoints p)

namespace DiscStringLink

variable {n m : ℕ} {p : Fin n ↪ openDisc}

/-- The `i`-th string of `γ` is the straight vertical string `{p i} × [0, 1]`: it stays over the
point `p i`.

See more: cdm-vassiliev-book p.378
Convention: only the image is fixed; the heights along the string are those of any embedded path. -/
def IsStraight (γ : DiscStringLink p) (i : Fin n) : Prop := ∀ s, (γ.strand i s : ℂ) = p i

/-- The closed cylinder `D² × [0, 1]` in `ℂ × ℝ`. -/
def cylinder : Set (ℂ × ℝ) := Metric.closedBall 0 1 ×ˢ Icc 0 1

/-- The `i`-th string of a string link, as a curve in `ℂ × ℝ`: on `[0, 1]` it is the path in the
cylinder from `(p i, 0)` to `(p i, 1)`.

See more: standard textbooks
-/
def curve (γ : DiscStringLink p) (i : Fin n) (s : ℝ) : ℂ × ℝ :=
  ((γ.strand i s : ℂ), γ.height i s)

/-- The trivial string link: the vertical strings `s ↦ (p i, s)`.

See more: kotorii-mizusawa-implementation-habegger-lin p.2
-/
def trivial (p : Fin n ↪ openDisc) : DiscStringLink p :=
  Clasper.VerticalStringLink.trivial (interiorPoints p)

/-- The stacking product `γ · γ'`: on the `i`-th string it is `γ` run twice as fast in the lower
half of the cylinder, followed by `γ'` in the upper half.

See more: habiro-claspers p.38
See more: cdm-vassiliev-book p.378
Convention: the first factor lies in the lower half. -/
def stack (γ γ' : DiscStringLink p) : DiscStringLink p :=
  Clasper.VerticalStringLink.stack (1 / 2) one_half_pos one_half_lt_one γ γ'

/-- Link homotopy of two families `σ`, `σ'` of `n` paths in the cylinder `D² × [0, 1]`, the
`i`-th from `(p i, 0)` to `(p i, 1)`, each given on the parameter interval `[0, 1]`: there is a
continuous map `H` of `n` squares into the closed cylinder, `H i (t, ·)` being the `i`-th path
at the time `t`, which begins at `σ`, ends at `σ'`, keeps all end points fixed and keeps the
images of two different paths disjoint at every time.  A path may meet itself.

See more: kotorii-mizusawa-implementation-habegger-lin p.1
See more: meilhan-linking-number-milnor p.3
See more: Habegger–Lin 1990, §1
Convention: during a link homotopy interior points of the strings may touch the boundary of the cylinder; for string links this changes nothing, as `DiscStringLink.LinkHomotopic.exists_strict` shows. -/
def LinkHomotopic (p : Fin n → ℂ) (σ σ' : Fin n → ℝ → ℂ × ℝ) : Prop :=
  ∃ H : Fin n → ℝ × ℝ → ℂ × ℝ,
    (∀ i, ContinuousOn (H i) (Icc 0 1 ×ˢ Icc 0 1)) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, H i (t, s) ∈ cylinder) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H i (t, 0) = (p i, 0) ∧ H i (t, 1) = (p i, 1)) ∧
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, H i (0, s) = σ i s ∧ H i (1, s) = σ' i s) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, H i (t, s) ≠ H j (t, s')

/-- The points of the disc as complex numbers. -/
abbrev centres (p : Fin n ↪ openDisc) (i : Fin n) : ℂ := p i

/-- The sublink formed by the strings picked out by an injection `f`, in that order; the other
strings are deleted. -/
def sublink (f : Fin m ↪ Fin n) (γ : DiscStringLink p) : DiscStringLink (f.trans p) :=
  ⟨(fun i => γ.strand (f i), fun i => γ.height (f i)),
    fun _ => γ.contMDiff_strand _, fun _ => γ.contDiff_height _,
    let ⟨ε, hε, _, h⟩ := γ.exists_collar
    ⟨ε, hε, fun i => h (f i)⟩,
    fun _ => γ.strand_mem_interior _, fun _ _ => γ.height_mem_Ioo _,
    fun _ => γ.velocity_ne_zero _,
    fun _ _ _ _ hs hh => ⟨f.injective (γ.eq_of_eq hs hh).1, (γ.eq_of_eq hs hh).2⟩⟩

end DiscStringLink

end
