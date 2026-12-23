/-
The determinant line of a surface relative to all outgoing boundaries.
-/
import Canon.Lemmas.RelativeCohomology.UnitClass
import Canon.Lemmas.StatementNotions.OpenModuli.DetLine
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TotalSpace
import Canon.StatementNotions.OpenModuli.GluingSequence

/-!
# The determinant line relative to all outgoing boundaries

The determinant line of a surface is that of its cohomology relative to the outgoing open
boundaries.  It is also the line of the cohomology relative to all outgoing boundaries, because the
orientation of the outgoing circles identifies their cohomology in the degrees `0` and `1`.  The
exact sequence of a glued surface makes its line the tensor product of the lines of the pieces.

## Main definitions

* `FurtherNotions.OpenClosedModuli.IsLineProduct`: products of elements of the lines of the pieces of a
  glued pair of spaces.
* `FurtherNotions.OpenClosedModuli.IsEndRelative`: the identification of the two lines of a surface.
* `FurtherNotions.OpenClosedModuli.IsGluing`, `IsUnionIso`: the isomorphisms of determinant lines for
  composites and disjoint unions.
-/

open AlgebraicTopology ChainFactorization Module Set StatementNotions.OpenModuli
open scoped TensorProduct

universe u v

noncomputable section

namespace FurtherNotions.OpenClosedModuli

/-- The element `s''` of the line of the glued pair `(Z, C)` is the product of the elements `s` and
`s'` of the lines of `(S, A)` and `(T, B)`: its coordinate is the product of theirs, up to a sign,
at bases that are adapted to the exact sequence of the glued pair.  The sign comes from the exchange
of factors of `(det H¹(S, A))⁻¹` with later ones. -/
def IsLineProduct {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z]
    {A : Set S} {B : Set T} {C : Set Z} {K : Type v} [CommRing K] {d : ℤ} (f : C(S, Z))
    (g : C(T, Z)) (s : pairLine K d A) (s' : pairLine K d B) (s'' : pairLine K d C) : Prop :=
  ∃ p q r t e x₀ x₁ y₀ y₁ z₀ z₁,
    IsAdapted (A := A) (B := B) (C := C) f g p q r t e x₀ x₁ y₀ y₁ z₀ z₁ ∧
      s''.1 _ _ z₀ z₁ = (d * (t * (q + e))).negOnePow • (s'.1 _ _ y₀ y₁ * s.1 _ _ x₀ x₁)

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- The collars of the outgoing boundaries in the total space of a family of surfaces. -/
def outgoingEnds (X : OpenClosedFamily α β n) : Set (ExtendedSimplex n × X.carrier) :=
  {q | ∃ k z, X.outgoing k q.1 z = q.2}

section Circles

variable (β n) in
/-- The collars of a closed boundary in families of surfaces. -/
abbrev ClosedCollar (k : Fin β.numClosed) : Type :=
  ExtendedSimplex n × collar (.inl k : Fin β.numClosed ⊕ Fin β.numOpen)

/-- The collars of the outgoing closed boundaries in the total space of a family of surfaces. -/
def circleMap (X : OpenClosedFamily α β n) :
    C(Σ k, ClosedCollar β n k, ExtendedSimplex n × X.carrier) :=
  ⟨fun q => totalMap (X.isCollar_outgoing (.inl q.1)).1 q.2,
    continuous_sigma fun k => (totalMap (X.isCollar_outgoing (.inl k)).1).continuous⟩

theorem norm_collarCircle (t : ℝ) :
    ‖!₂[9 + 4 * Real.sin (2 * Real.pi * t), 4 * Real.cos (2 * Real.pi * t)] - !₂[9, 0]‖ = 4 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_mul_self_eq (by positivity)
    (by norm_num)]
  simp [mul_pow]
  linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]

/-- The circle of radius `4` about `9 i` in the collar of a closed boundary, once around
anticlockwise as `t` runs from `0` to `1`. -/
def collarCircle {c o : ℕ} (k : Fin c) (t : ℝ) : collar (.inl k : Fin c ⊕ Fin o) :=
  ⟨⟨!₂[9 + 4 * Real.sin (2 * Real.pi * t), 4 * Real.cos (2 * Real.pi * t)], by
    show 0 ≤ 9 + 4 * Real.sin (2 * Real.pi * t)
    linarith [Real.neg_one_le_sin (2 * Real.pi * t)]⟩, by
    show 1 < ‖_‖ ∧ ‖_‖ < 8
    rw [norm_collarCircle]
    norm_num⟩

/-- The circle in the collar of a closed boundary as a loop in the member over `b`. -/
def circlePath (k : Fin β.numClosed) (b : ExtendedSimplex n) :
    Path (X := ClosedCollar β n k) (b, collarCircle k 0) (b, collarCircle k 0) where
  toFun t := (b, collarCircle k t)
  continuous_toFun := by
    unfold collarCircle
    fun_prop
  source' := rfl
  target' := by simp [collarCircle]

/-- The classes `a` and `b` of the degrees `0` and `1` of the closed collars correspond by the
orientation of the circles: on each collar, `a` is the unit class times the value of `b` on the
circle. -/
def AreDual (a : relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 0)
    (b : relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 1) : Prop :=
  ∀ k p, relativeCohomology.map ℤ ℤ 0 (.sigmaMk k) (mapsTo_empty _ ∅) a =
    relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k p) (relativeCohomology.map ℤ ℤ 1 (.sigmaMk k)
      (mapsTo_empty _ ∅) b) • relativeCohomology.unitClass ℤ rfl

end Circles

variable {K : Type v} [CommRing K] {d : ℤ}

/-- The element `t` of the line of the cohomology relative to all outgoing boundaries corresponds to
the element `s` of the determinant line of a family of surfaces.  In the exact sequence of the
surface, its outgoing boundaries and its outgoing open boundaries, the line of the outgoing circles
is trivial: it has the generator `1`, whose coordinate at dual bases of the degrees `0` and `1` is
`1`. -/
def IsEndRelative (X : OpenClosedFamily α β n) (s : surfaceLine K d X.outgoingPart)
    (t : pairLine K d (outgoingEnds X)) : Prop :=
  ∃ (r : pairLine K d X.outgoingPart) (u : pairLine K d (∅ : Set (Σ k, ClosedCollar β n k))) (m : ℕ)
    (x : Basis (Fin m) ℤ _) (y : Basis (Fin m) ℤ _), surfaceLine.IsRelative s r ∧
      (∀ i, AreDual (x i) (y i)) ∧ u.1 m m x y = 1 ∧ IsLineProduct (.id _) (circleMap X) t u r

/-- The isomorphism `φ` of determinant lines is the one that the exact cohomology sequence gives for
surfaces `Z` that are glued from `X` and the later `Y` by `f` and `g`: it is the only one for which,
in the lines relative to all outgoing boundaries, the image of `s' ⊗ₜ s` is the product of `s` and
`s'` along this sequence. -/
def IsProductIso {α α' β' γ γ' : OpenClosedBoundary L} {X : OpenClosedFamily α α' n}
    {Y : OpenClosedFamily β β' n} {Z : OpenClosedFamily γ γ' n}
    (f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier))
    (g : C(ExtendedSimplex n × Y.carrier, ExtendedSimplex n × Z.carrier))
    (φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart) : Prop :=
  ∀ ψ, ψ = φ ↔ ∀ s s' t t' t'', IsEndRelative X s t → IsEndRelative Y s' t' →
    IsEndRelative Z (ψ (s' ⊗ₜ s)) t'' → IsLineProduct f g t t' t''

/-- The isomorphism `φ` is the natural one, `det Y ⊗ det X → det (Y ∘ X)`, for composable surfaces
`X` and `Y` and their composite `Z`, which is glued from them by the embeddings `i` and `j`.  It is
the isomorphism that the Mayer–Vietoris sequence gives
(`FurtherNotions.OpenClosedModuli.isGluing_iff_isMayerVietoris`), and there is exactly one
(`FurtherNotions.OpenClosedModuli.existsUnique_isGluing`).  It serves for the `d`-th powers of the
determinant lines, too.  For three surfaces the two ways to glue give the same isomorphism
(`FurtherNotions.OpenClosedModuli.tmul_assoc`).

See more: costello-tcft-calabi-yau p.19
See more: costello-tcft-calabi-yau p.20
Convention: `K^{O-}` is the zeroth cohomology of the outgoing open ends; the Mayer–Vietoris sequence is taken relative to all outgoing boundaries, which gives the same lines by the orientation of the outgoing circles; the classes of `X` come first in exterior products; disjoint unions (p.20) are `IsUnionIso`. -/
def IsGluing {γ : OpenClosedBoundary L} {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsComposite X Y Z i j)
    (φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart) : Prop :=
  IsProductIso (totalMap h.left.1.1) (totalMap h.right.1.1) φ

/-- The isomorphism `φ` is the natural one, `det X ⊗ det Y → det (X ∐ Y)`, for the disjoint union
`Z` of the surfaces `X` and `Y`, whose cohomology is the sum of theirs.  It is the isomorphism that
this sum gives (`FurtherNotions.OpenClosedModuli.isUnionIso_iff_joinBasis`).

See more: costello-tcft-calabi-yau p.20
Convention: the inverse of the source's arrow; the classes of `Y` come first in exterior products, so that unions of composites are composites of unions up to the sign of graded lines. -/
def IsUnionIso {α' β' : OpenClosedBoundary L} {X : OpenClosedFamily α α' n}
    {Y : OpenClosedFamily β β' n} {Z : OpenClosedFamily (α.union β) (α'.union β') n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : OpenClosedFamily.IsUnion X Y Z i j)
    (φ : surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart) : Prop :=
  IsProductIso (totalMap h.right.1.1) (totalMap h.left.1.1) φ

end FurtherNotions.OpenClosedModuli
