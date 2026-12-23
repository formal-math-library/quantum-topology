/-
Formal Gaussian integration of series of coloured open Jacobi diagrams.
-/
import Canon.Jacobi.ColouredOpenAlgebra
import Canon.Jacobi.Contract
import Canon.Jacobi.Operations
import Canon.Jacobi.Truncation
import Canon.Jacobi.TreeDiagram
import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Formal Gaussian integration

A series `G` of open Jacobi diagrams coloured by `p` variables is Gaussian with matrix `Λ` when
it is `P ⊔ exp (½ ∑ Λ x y • s_{xy})` for the struts `s_{xy}` and a series `P` in which no
component of a diagram is a strut. Its formal Gaussian integral glues the legs of `P` to each
other through struts weighted by minus the entries of `Λ⁻¹`, which gives a series of trivalent
graphs.

## Main definitions

* `Jacobi.colouredStrut k x y`: the strut `s_{xy}`.
* `Jacobi.gaussianPerturbation Λ G`: for `G` Gaussian with matrix `Λ`, the series `P`, computed
  as `exp (-½ ∑ Λ x y • s_{xy}) ⊔ G`.
* `Jacobi.strutFreePart k p`: the combinations of diagrams without strut components.
* `Jacobi.IsGaussian Λ G`: `G` is Gaussian with the symmetric matrix `Λ`; it is integrable when
  `Λ` is invertible.
* `Jacobi.strutPairing A`: the pairing with `exp (-½ ∑ A x y • ∂_{xy})`.
* `Jacobi.gaussianIntegral Λ G`: the formal Gaussian integral of `G`.
* `Jacobi.GaussianIntegralConverges Λ G`: `G` is Gaussian with the invertible matrix `Λ`, and in
  each degree only finitely many terms contribute to the integral.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram

/-- The parts of given degree of the algebra of coloured open diagrams form a grading. -/
instance colouredGradedMonoid (k : Type*) [CommRing k] (p : ℕ) :
    SetLike.GradedMonoid (TangleSpace.degreePart k (colourKinds p)) where
  one_mem := of_empty_mem_degreePart k _
  mul_mem := fun _ _ _ _ ha hb => colouredOpenAlgebra.mul_mem_degreePart k p ha hb

/-- The strut `s_{xy}`: one edge whose two ends are legs of the colours `x` and `y`. It has
degree one, and `s_{xy} = s_{yx}`.

See more: bgrt-aarhus-integral-rational p.13
Convention: for `x = y` it is the strut with both ends of one colour; the degree is half the number of univalent and trivalent vertices, so a strut has degree 1. -/
def colouredStrut (k : Type*) [CommRing k] {p : ℕ} (x y : Colour p) :
    TangleSpace k (colourKinds p) :=
  TangleSpace.of k (colourKinds p) (strandChord x y)

/-- A strut has degree one. -/
theorem colouredStrut_mem_degreePart (k : Type*) [CommRing k] {p : ℕ} (x y : Colour p) :
    colouredStrut k x y ∈ TangleSpace.degreePart k (colourKinds p) 1 := by
  have h : (strandChord x y).degree = 1 := by
    change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
    simp
  exact h ▸ of_mem_degreePart k (colourKinds p) (strandChord x y)

variable {k : Type*} [Field k] [CharZero k] {p : ℕ}

/-- The exponential `exp (½ ∑ x y, A x y • s_{xy})` of the quadratic with matrix `A`, in the
completed algebra of coloured open diagrams. -/
def quadraticExp (A : Matrix (Colour p) (Colour p) k) :
    GradedCompletion (TangleSpace.degreePart k (colourKinds p)) :=
  GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1
    ⟨(2 : k)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut k x y,
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
        Submodule.smul_mem _ _ (colouredStrut_mem_degreePart k x y))⟩)

/-- The factor `P` in the presentation `G = exp (Q / 2) ⊔ P` of a series `G` that is Gaussian for
the quadratic `Q = ∑ x y, Λ x y • s_{xy}` (`IsGaussian Λ G`), found as
`P = exp (-Q / 2) ⊔ G`; no component of a diagram of `P` is then a strut. If `G` is not zero,
`G` alone determines both `Λ` and `P`.

See more: bgrt-aarhus-integral-rational p.13
Convention: the quadratic is passed by its matrix, the covariance of `G`; for pairs outside the source's domain (`Λ` not symmetric, `G` not Gaussian for `Λ`) the same product is a default; for `G = 0` any symmetric `Λ` gives `P = 0`; the products are disjoint unions; all colours are variables. -/
def gaussianPerturbation (Λ : Matrix (Colour p) (Colour p) k)
    (G : GradedCompletion (TangleSpace.degreePart k (colourKinds p))) :
    GradedCompletion (TangleSpace.degreePart k (colourKinds p)) :=
  quadraticExp (-Λ) * G

variable (k p) in
/-- The combinations of coloured open diagrams none of whose components is a strut: the span of
the classes of the diagrams in which the edge at every leg ends at a trivalent vertex.

See more: bgrt-aarhus-integral-rational p.13
Convention: the source calls such diagrams substantial in all the variables; a component is a strut exactly when an edge joins two legs, and the empty diagram has none. -/
def strutFreePart : Submodule k (TangleSpace k (colourKinds p)) :=
  Submodule.span k {z | ∃ D : TangleDiagram (Colour p),
    D.graph.LegsOnVertices ∧ z = TangleSpace.of k (colourKinds p) D}

/-- `IsGaussian Λ G`: the series `G` is Gaussian with covariance matrix `Λ`, that is, `Λ`
is symmetric and `G = exp (½ ∑ x y, Λ x y • s_{xy}) ⊔ P` for a series `P` of
diagrams none of whose components is a strut. It is non-degenerate, or integrable, if moreover
`Λ` is invertible.

See more: bgrt-aarhus-integral-rational p.13
See more: bgrt-aarhus-integral-rational p.61
Convention: the case of the source's composition defining `Å₀`, in which all marks are variables of integration and no other label is present; `Λ` may be degenerate; every component of a diagram has a leg, as in `Jacobi.colouredOpenAlgebra`. -/
def IsGaussian (Λ : Matrix (Colour p) (Colour p) k)
    (G : GradedCompletion (TangleSpace.degreePart k (colourKinds p))) : Prop :=
  Λ.IsSymm ∧
    ∀ d, GradedCompletion.component _ d (gaussianPerturbation Λ G) ∈ strutFreePart k p

/-! ### Gluing through struts -/

/-- The two ends of each of `K` struts exchanged. -/
def flipEnds {K : ℕ} (l : Fin K × Bool) : Fin K × Bool :=
  (l.1, !l.2)

theorem flipEnds_flipEnds {K : ℕ} (l : Fin K × Bool) : flipEnds (flipEnds l) = l := by
  simp [flipEnds]

instance isEmpty_fixed_flipEnds (K : ℕ) : IsEmpty {l : Fin K × Bool // flipEnds l = l} :=
  ⟨fun l => by
    have h := congrArg Prod.snd l.2
    simp [flipEnds] at h⟩

/-- The trivalent graph obtained from a graph whose legs are numbered as the ends of `K` struts
by joining the two legs of each strut; a circle without vertices gives zero. -/
def joinEnds (K : ℕ) : Space k (Fin K × Bool) →ₗ[k] Space k Empty :=
  (Space.relabelLegs k (Equiv.equivOfIsEmpty {l : Fin K × Bool // flipEnds l = l} Empty)).comp
    (Space.contract k 0 flipEnds flipEnds_flipEnds)

/-- The gluing of a graph whose legs are coloured by `col` through struts weighted by the
matrix `A`: with `K` half the number of legs, the sum, over all bijections from the ends of `K`
struts onto the legs, of the glued graph times the product of the entries of `A` at the colours
of the two ends of each strut, times `(-½) ^ K / K!`. -/
def glueThroughStruts (A : Matrix (Colour p) (Colour p) k) {L : Type} [Fintype L] [DecidableEq L]
    (col : L → Colour p) : Space k L →ₗ[k] Space k Empty :=
  ((-2 : k)⁻¹ ^ (Fintype.card L / 2) / (Fintype.card L / 2).factorial) •
    ∑ e : Fin (Fintype.card L / 2) × Bool ≃ L,
      (∏ j, A (col (e (j, false))) (col (e (j, true)))) •
        (joinEnds (Fintype.card L / 2)).comp (Space.relabelLegs k e.symm)

omit [CharZero k] in
theorem glueThroughStruts_iso (A : Matrix (Colour p) (Colour p) k)
    {D E : TangleDiagram (Colour p)} (h : Iso (colourKinds p) D E) :
    glueThroughStruts A E.site (E.graph.cls k) = glueThroughStruts A D.site (D.graph.cls k) := by
  obtain ⟨f, g, hG, hl⟩ := h
  unfold glueThroughStruts
  rw [← Fintype.card_congr g]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  congr 1
  refine (Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) g) _ _ fun e => ?_).symm
  have hgraph : E.graph.relabelLegs ((Equiv.equivCongr (Equiv.refl _) g e).symm) =
      (D.graph.relabelLegs e.symm).relabel f := by
    rw [hG]
    unfold Diagram.relabelLegs Diagram.relabel
    rw [Diagram.map_map, Diagram.map_map]
    congr 1
    ext x
    rcases x with ⟨v, i⟩ | l <;> simp [Diagram.legEquiv, Diagram.vertexEquiv]
  have hsite : ∀ j b, E.site (Equiv.equivCongr (Equiv.refl _) g e (j, b)) = D.site (e (j, b)) :=
    fun j b => site_of_iso g hl (e (j, b))
  rw [Space.relabelLegs_cls, Space.relabelLegs_cls, hgraph, Diagram.cls_relabel]
  simp only [hsite]

/-- The pairing `D ↦ ⟨exp (-½ ∑ x y, A x y • ∂_{xy}), D⟩` of a coloured open diagram with the
exponential of the dual struts `∂_{xy}` weighted by `-½ A x y`: the exponential is expanded, and
for every term with as many ends of each colour as `D` has legs, the sum is taken of all ways of
gluing the ends to the legs of the same colour. The result is a combination of trivalent graphs;
a diagram with an odd number of legs goes to zero.

It is `⟨exp (-R / 2), D⟩_X` for the quadratic `R = ∑ x y, A x y • ∂_{xy}` in the dual variables.
For a non-degenerate quadratic `Q` with matrix `Λ` the inverse quadratic `Q⁻¹` has the matrix
`Λ⁻¹`, so `strutPairing Λ⁻¹ P` is the integral `⟨exp (-Q⁻¹ / 2), P⟩_X` of `P ⊔ exp (Q / 2)`,
summed over the degrees of `P` in `Jacobi.gaussianIntegral`.

See more: bgrt-aarhus-integral-rational p.13
See more: bgrt-aarhus-integral-rational p.15
See more: bgrt-aarhus-integral-rational p.61
Convention: `A` is any matrix, in place of `(l^{xy})` of `Q⁻¹` (p. 15): none is inverted, only its symmetric part matters; `X` is all colours (p. 61); `K` struts are `(-½) ^ K / K!` times ordered `K`-tuples; a circle without trivalent vertices, made only from strut components (excluded by the source), is 0. -/
def strutPairing [CharZero k] (A : Matrix (Colour p) (Colour p) k) :
    TangleSpace k (colourKinds p) →ₗ[k] Space k Empty :=
  TangleSpace.lift
    (fun D => glueThroughStruts A D.site (D.graph.cls k))
    (fun D E h => glueThroughStruts_iso A h)
    (fun D v i j hij => by
      rw [← map_neg, ← Diagram.cls_swap_slots D.graph v hij]
      rfl)
    (fun D v w hD hvw => by
      rw [Diagram.cls_ihx D.graph hvw hD, map_add]
      rfl)
    (fun _ s _ _ _ _ _ hs _ => by
      rcases hs with hs | hs <;> exact absurd hs (by simp [colourKinds]))
    (fun _ s _ hs _ => absurd hs (by simp [colourKinds]))

/-- The formal Gaussian integral `∫ G` of a Gaussian `G = exp (½ ∑ x y, Λ x y • s_{xy}) ⊔ P`:
the series of trivalent graphs `⟨exp (-½ ∑ x y, Λ⁻¹ x y • ∂_{xy}), P⟩`. Its term of degree `n`
is the part with `2 n` trivalent vertices of the pairings of the terms of `P` of degree at most
`4 n`: a diagram without strut components that has `2 n` trivalent vertices has at most `6 n`
legs, so degree at most `4 n`.

See more: bgrt-aarhus-integral-rational p.13
See more: bgrt-aarhus-integral-rational p.61
Convention: this is the source's map from the diagrams marked by `X` to the diagrams without legs: all marks are integrated and diagrams with further labels are not treated; meant for `IsGaussian Λ G` with `Λ` invertible; for other pairs the same finite sums are kept, with `Λ⁻¹` zero for a singular matrix. -/
def gaussianIntegral (Λ : Matrix (Colour p) (Colour p) k)
    (G : GradedCompletion (TangleSpace.degreePart k (colourKinds p))) : Space.Completed k :=
  ⟨PowerSeries.mk fun n => Space.vertexProj k Empty (2 * n)
      (∑ d ∈ Finset.range (4 * n + 1),
        strutPairing Λ⁻¹ (GradedCompletion.component _ d (gaussianPerturbation Λ G))),
    fun n => by
      rw [PowerSeries.coeff_mk]
      exact Space.vertexProj_mem k (2 * n) _⟩

/-- `GaussianIntegralConverges Λ G`: `G` is a non-degenerate Gaussian with covariance matrix `Λ`,
that is, `IsGaussian Λ G` with `Λ` invertible, and the integral
`⟨exp (-½ ∑ x y, Λ⁻¹ x y • ∂_{xy}), P⟩` of `G = exp (½ ∑ x y, Λ x y • s_{xy}) ⊔ P` converges in
the completion for the degree: for every `n`, all but finitely many of the terms of `P` pair to
sums of graphs of degree above `n`. The last condition follows from the first two, as `P` then
has no strut components; for a `P` with them it can fail.

See more: bgrt-aarhus-integral-rational p.13
Convention: equivalent to the page's integrable Gaussian (non-degenerate, `Λ` the covariance matrix of `G`): the finiteness that the page remarks on is spelled out and is proved from the rest; `P` is the perturbation of `G`; neighbourhoods of zero are the sums of the parts of degree above `n`. -/
def GaussianIntegralConverges (Λ : Matrix (Colour p) (Colour p) k)
    (G : GradedCompletion (TangleSpace.degreePart k (colourKinds p))) : Prop :=
  IsGaussian Λ G ∧ IsUnit Λ.det ∧
    ∀ n : ℕ, ∃ N : ℕ, ∀ d, N ≤ d →
      strutPairing Λ⁻¹ (GradedCompletion.component _ d (gaussianPerturbation Λ G)) ∈
        ⨆ j, ⨆ _ : n < j, Space.degreePart k j

end Jacobi

end
