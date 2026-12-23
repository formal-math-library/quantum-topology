/-
Skein lasagna modules.
-/
import Canon.Lasagna.Theory
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The skein lasagna module

For a lasagna algebra and an oriented 4-manifold `W` with a link `bd` in its boundary, the skein
lasagna module is spanned by lasagna fillings with homogeneous labels, modulo linearity in each
label, isotopy fixing the boundary together with reparametrisation and renumbering of the input
balls, with the Koszul sign of the renumbering, and replacing the input balls inside a bigger ball
by that ball labelled by the value of its diagram.

## Main definitions

* `Lasagna.LabelledFilling A o bd`: fillings with homogeneous labels.
* `Lasagna.SkeinModule A o bd`: the skein lasagna module `S₀(W; bd)`.
* `Lasagna.SkeinModule.mk`: the class of a labelled filling.
* `Lasagna.SkeinModule.gradedPiece p`: the part of bidegree `p`.
-/

open scoped Manifold ContDiff Topology DirectSum

noncomputable section

namespace Lasagna

universe u v w

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type u}
  [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  (o : Manifold.Orientation I W)
  (bd : OrientedFramedLink I W)

/-- A lasagna filling of `(W, bd)` with a homogeneous label on each input ball: finitely many
balls numbered from `0`, their links, the filling, and on the `i`-th ball a label of bidegree
`labelDegree i` in the module of its link.

The links of a lasagna algebra live in the standard sphere, so a label on the boundary of a ball
is named by a parametrisation of the ball and a vector in the module of the link that corresponds
to its own in `S³`; the numbering puts the labels in the order of their tensor product.

See more: mww-invariants-4-manifolds p.28
See more: sullivan-zhang-kirby-belts-categorified p.22
See more: ren-willis-khovanov-homology-exotic p.12
Convention: balls are numbered and, since links live in `S³`, parametrised; the module forgets both, up to the Koszul sign (mww p.24). Sources differ: mww label with `KhR`, Ren–Willis (p.12) with any theory `Z`; the homology is an argument `A`, any lasagna algebra (mww p.25), `KhR` over `ℤ` being one (p.26); homogeneous labels span `Z(Σ)`. -/
structure LabelledFilling where
  /-- The number of input balls. -/
  numBalls : ℕ
  /-- The links on their boundary spheres. -/
  link : Fin numBalls → SphereLink
  /-- The balls and the surface. -/
  filling : Filling o bd link
  /-- The bidegrees of the labels. -/
  labelDegree : Fin numBalls → ℤ × ℤ
  /-- The labels. -/
  label : ∀ i, A.space (link i) (labelDegree i)

namespace LabelledFilling

variable {A o bd}

/-- The bidegree of a labelled filling: the sum of those of the labels, moved in quantum degree
by `(1 - N) χ` of the surface. -/
def degree (F : LabelledFilling A o bd) : ℤ × ℤ :=
  F.filling.surface.degree N F.labelDegree

/-- A filling with balls indexed by a finite ordered type, with labels, as a labelled filling
with the balls in the same order. -/
def ofFilling {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} (F : Filling o bd L) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) : LabelledFilling A o bd where
  numBalls := Fintype.card ι
  link i := L (monoEquivOfFin ι rfl i)
  filling := F.reindex (monoEquivOfFin ι rfl).toEquiv
  labelDegree i := d (monoEquivOfFin ι rfl i)
  label i := v (monoEquivOfFin ι rfl i)

end LabelledFilling

/-- The relators of linearity: a filling in whose `i`-th label a linear combination of two
vectors stands, minus that combination of the two fillings. -/
def linearityRelators : Set (LabelledFilling A o bd →₀ R) :=
  {r | ∃ (n : ℕ) (L : Fin n → SphereLink) (F : Filling o bd L) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) (i : Fin n) (a b : R) (x y : A.space (L i) (d i)),
    r = Finsupp.single ⟨n, L, F, d, Function.update v i (a • x + b • y)⟩ 1 -
      (Finsupp.single ⟨n, L, F, d, Function.update v i x⟩ a +
        Finsupp.single ⟨n, L, F, d, Function.update v i y⟩ b)}

/-- The relators of isotopy: an ambient isotopy of `W` fixing the boundary carries one filling to
the other, the parametrisations of the spheres differing by orientation-preserving
diffeomorphisms of `S³`, and the labels correspond under their isomorphisms; the second filling
counts with the Koszul sign of the renumbering of the labels. -/
def isotopyRelators : Set (LabelledFilling A o bd →₀ R) :=
  {r | ∃ (F F' : LabelledFilling A o bd) (ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W)
    (e : Fin F.numBalls ≃ Fin F'.numBalls)
    (g : Fin F.numBalls → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => ψ q.1 q.2) ∧
    (∀ x, ψ 0 x = x) ∧ (∀ u, ∀ x ∈ I.boundary W, ψ u x = x) ∧
    ∃ hG : IsCarriedTo (ψ 1) e g F.filling.ball F.link F.filling.surface F'.filling.ball F'.link
      F'.filling.surface,
      (∀ i, DirectSum.of (fun p => A.space (F'.link (e i)) p) (F'.labelDegree (e i))
          (F'.label (e i)) =
        DirectSum.of (fun p => A.space (F'.link (e i)) p) (F.labelDegree i)
          (A.transport (g i) (hG.2.2.2.2.2.1 i) (F.link i) (F'.link (e i))
            (hG.2.2.2.2.2.2 i) (F.labelDegree i) (F.label i))) ∧
      r = Finsupp.single F (1 : R) -
        (koszulSign e F.labelDegree : ℤ) • Finsupp.single F' (1 : R)}

/-- The relators of evaluation: a filling made by inserting a diagram into the first input ball of
a second filling, the balls of the diagram coming first, equals that second filling with this ball
labelled by the value of the diagram on the labels of its balls.  A ball that is not the first is
moved there by a renumbering. -/
def evaluationRelators : Set (LabelledFilling A o bd →₀ R) :=
  {r | ∃ (n₁ n₂ : ℕ) (L₁ : Fin n₁ → SphereLink) (L₂ : Fin n₂ → SphereLink) (K : SphereLink)
    (D : Diagram L₁ K) (F₂ : Filling o bd fun i : Option (Fin n₂) => i.elim K L₂)
    (F : Filling o bd (Sum.elim L₁ L₂)) (d₁ : Fin n₁ → ℤ × ℤ) (d₂ : Fin n₂ → ℤ × ℤ)
    (v₁ : ∀ i, A.space (L₁ i) (d₁ i)) (v₂ : ∀ i, A.space (L₂ i) (d₂ i)),
    IsInsertion D F₂.ball F₂.surface F.ball F.surface ∧
    letI := sumOrder (Fin n₁) (Fin n₂)
    letI := optionOrder (Fin n₂)
    r = Finsupp.single (LabelledFilling.ofFilling F (Sum.elim d₁ d₂) fun i => match i with
          | .inl j => v₁ j
          | .inr j => v₂ j) (1 : R) -
      Finsupp.single (LabelledFilling.ofFilling F₂
        (fun i : Option (Fin n₂) => i.elim (D.surface.degree N d₁) d₂) fun i => match i with
          | none => A.evaluate D d₁ v₁
          | some j => v₂ j) 1}

/-- The submodule of the relations of the skein lasagna module. -/
abbrev skeinRelations : Submodule R (LabelledFilling A o bd →₀ R) :=
  Submodule.span R (linearityRelators A o bd ∪ isotopyRelators A o bd ∪ evaluationRelators A o bd)

/-- The skein lasagna module `S₀(W; bd)` of a lasagna algebra: the free module on labelled
lasagna fillings modulo

* linearity in each label;
* isotopy fixing the boundary, the input balls being renumbered and reparametrised and their
  labels transported, with the sign `(-1)^(h h')` for every two labels of homological degrees
  `h`, `h'` whose order changes;
* replacing input balls inside a ball by that ball, labelled by the value of the diagram in it.

See more: mww-invariants-4-manifolds p.28
See more: sullivan-zhang-kirby-belts-categorified p.22
See more: ren-willis-khovanov-homology-exotic p.12
Convention: sources differ: mww take `KhR` over `ℤ`, Ren–Willis any theory `Z`; here `A` is any lasagna algebra (mww p.25) over a ring. Isotopies are ambient, fixing `∂W` pointwise; a reparametrised ball's label moves by naturality, renumbering has p.24's Koszul sign; any manifold (sources: compact, 4-dim). -/
def SkeinModule : Type _ :=
  (LabelledFilling A o bd →₀ R) ⧸ skeinRelations A o bd

instance : AddCommGroup (SkeinModule A o bd) :=
  Submodule.Quotient.addCommGroup _

instance : Module R (SkeinModule A o bd) :=
  Submodule.Quotient.module _

namespace SkeinModule

variable {A o bd}

/-- The class of a labelled filling in the skein lasagna module.

See more: mww-invariants-4-manifolds p.28
See more: sullivan-zhang-kirby-belts-categorified p.22
See more: ren-willis-khovanov-homology-exotic p.12
Convention: sources differ: mww take `KhR`, Ren–Willis any theory `Z`; here, as in `SkeinModule`, `A` is any lasagna algebra (mww p.25). -/
def mk (F : LabelledFilling A o bd) : SkeinModule A o bd :=
  Submodule.Quotient.mk (Finsupp.single F 1)

variable (A o bd)

/-- The part of bidegree `p` of the skein lasagna module: the span of the classes of the fillings
of bidegree `p`, the bidegree of a filling being `∑ deg vᵢ + (0, (1 - N) χ(Σ))`.

See more: mww-invariants-4-manifolds p.28
See more: sullivan-zhang-kirby-belts-categorified p.22
See more: ren-willis-khovanov-homology-exotic p.14
Convention: sources differ: mww take `KhR`, Ren–Willis (p.14) any graded theory `Z`; here `A` is any lasagna algebra (mww p.25), whose maps have the degrees of `KhR_N`. This is Ren–Willis's grading for `ℤ × ℤ` and `a = (0, 1 - N)`. -/
def gradedPiece (p : ℤ × ℤ) : Submodule R (SkeinModule A o bd) :=
  Submodule.span R (mk '' {F | F.degree = p})

end SkeinModule

end Lasagna

end
