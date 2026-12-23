/-
The surgery invariant of closed manifolds with a map to a pointed space, for a G-crossed category.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Manifold3.SurgeryMap
import Canon.ReshetikhinTuraev.Invariant
import Canon.TensorCat.GRibbon
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Manifold.Orientation.Sphere
import Canon.Braid.Closure

/-!
# The surgery invariant with colours in a crossed category

A closed connected manifold with a map to a pointed space whose fundamental group is identified
with `G` is presented by surgery on a closed braid whose meridians are labelled by elements of
`G`.  The components are coloured by simple objects of those degrees; along the braid a colour
changes by the action of `G` at the crossings where it passes under another strand.

## Main definitions

* `DefectTQFT.IsNeutralRank`: a square root of the dimension of the neutral component.
* `DefectTQFT.neutralGaussSum`: the sums `Δ₊` and `Δ₋` of the neutral component.
* `DefectTQFT.colouredBraidTrace`: the invariant of a labelled and coloured closed braid.
* `DefectTQFT.IsXBraidSurgery`: a labelled braid presents a manifold with a map.
* `DefectTQFT.IsXSurgeryInvariant`: the surgery invariant `τ(M, g)`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace DefectTQFT

/-- The strand `(h, c)`, the base colour of label `c` moved by the group element `h`, has the
degree `h d h⁻¹`, where `d` is the degree of `c`. -/
def strandDegree {G : Type w'} [Group G] {ι : Type} (d : ι → G) (s : G × ι) : G :=
  s.1 * d s.2 * s.1⁻¹

/-- The row above a crossing in the positions `i`, `i + 1`, given the row below it: at a positive
crossing the strand on the left goes over to the right and moves the colour of the other by its
degree `α`; at a negative crossing the strand on the right goes over to the left and moves the
colour of the other by `α⁻¹`. -/
def crossRow {G : Type w'} [Group G] {ι : Type} (d : ι → G) :
    ℕ → Bool → List (G × ι) → List (G × ι)
  | 0, true, a :: b :: r => (strandDegree d a * b.1, b.2) :: a :: r
  | 0, false, a :: b :: r => b :: ((strandDegree d b)⁻¹ * a.1, a.2) :: r
  | i + 1, e, a :: r => a :: crossRow d i e r
  | _, _, r => r

/-- The row at the top of a braid word, given the row at its bottom: the last letter is the
lowest crossing. -/
def wordRow {G : Type w'} [Group G] {ι : Type} (d : ι → G) {n : ℕ} :
    List (Fin (n - 1) × Bool) → List (G × ι) → List (G × ι)
  | [], r => r
  | a :: w, r => crossRow d a.1.val a.2 (wordRow d w r)

/-- The row of slots at which a closed braid starts a turn, with the group elements `t` and the
components as labels. -/
def slotRow {G : Type w'} {n : ℕ} (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) :
    List (G × ReshetikhinTuraev.Component w) :=
  List.ofFn fun a => (t a, ReshetikhinTuraev.Component.mk w a)

section Eval

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι : Type}
  (d : ι → G) (V : ι → C)

/-- The object of a row: the tensor product of the moved colours. -/
def rowObj : List (G × ι) → C
  | [] => 𝟙_ C
  | a :: r => (S.action.F a.1).obj (V a.2) ⊗ rowObj r

variable (hV : ∀ c, S.grading.component (d c) (V c))

/-- The morphism of a crossing: the crossed braiding at a positive crossing, its inverse at a
negative one, with the composition isomorphisms of the action. -/
def crossHom : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    rowObj S V r ⟶ rowObj S V (crossRow d i e r)
  | 0, true, a :: b :: r =>
    (α_ _ _ _).inv ≫
      ((S.braiding _ _ (S.map_component a.1 (d a.2) _ (hV a.2))
          ((S.action.F b.1).obj (V b.2))).hom ≫
        (S.action.γ (strandDegree d a) b.1).hom.app (V b.2) ▷ _) ▷ rowObj S V r ≫
      (α_ _ _ _).hom
  | 0, false, a :: b :: r =>
    (α_ _ _ _).inv ≫
      ((eqToHom (congrArg (fun m => (S.action.F m).obj (V a.2))
            (mul_inv_cancel_left (strandDegree d b) a.1).symm) ≫
          (S.action.γ (strandDegree d b) ((strandDegree d b)⁻¹ * a.1)).inv.app (V a.2)) ▷ _ ≫
        (S.braiding _ _ (S.map_component b.1 (d b.2) _ (hV b.2))
          ((S.action.F ((strandDegree d b)⁻¹ * a.1)).obj (V a.2))).inv) ▷ rowObj S V r ≫
      (α_ _ _ _).hom
  | _ + 1, _, [] => 𝟙 _
  | i + 1, e, a :: r => (S.action.F a.1).obj (V a.2) ◁ crossHom i e r
  | 0, true, [] => 𝟙 _
  | 0, true, [_] => 𝟙 _
  | 0, false, [] => 𝟙 _
  | 0, false, [_] => 𝟙 _

/-- The morphism of a braid word, from the row at its bottom to the row at its top. -/
def wordHom {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    rowObj S V r ⟶ rowObj S V (wordRow d w r)
  | [], _ => 𝟙 _
  | a :: w, r => wordHom w r ≫ crossHom S d V hV a.1.val a.2 (wordRow d w r)

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The invariant `F(L, λ)` of the closure of the braid word `w` with its blackboard framing, its
component `c` coloured by the object `V c` of degree `d c` moved by `t a` in the slot `a`: the
trace of the morphism of the word, an endomorphism as the labels `t` return to themselves.  For a
ribbon crossed category it is the value of the monoidal functor `F` of coloured `G`-graphs on the
closed braid (`Supplements.colouredBraidTrace_eq_map_closedStrands`).

See more: turaev-virelizier-3-dimensional-homotopy p.27
Convention: the functor `F` of coloured `G`-graphs on closed braids only, as a pivotal trace; this is a scalar since `End(𝟙) = k` in a `G`-modular category, and `0` where it is none; a generator `σ i` is the crossed braiding, as in `ReshetikhinTuraev.IsInvariant`: the strand that passes over keeps its colour. -/
def colouredBraidTrace {n : ℕ} (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
    (d : ReshetikhinTuraev.Component w → G) (V : ReshetikhinTuraev.Component w → C)
    (hV : ∀ c, S.grading.component (d c) (V c))
    (ht : wordRow d w (slotRow w t) = slotRow w t) : k :=
  PivotalCategoryB.scalarTrace k
    (wordHom S d V hV w (slotRow w t) ≫ eqToHom (congrArg (rowObj S V) ht))

/-- The scalar `D` is a **rank** of the neutral component of the crossed category `S`, a choice
of square root of its global dimension: the sum over representatives of its simple objects of the
product of the left and the right dimension, which is the sum of the squared dimensions in a
spherical category. In a spherical category this means that `D ^ 2` is the sum of the squared
dimensions, by `DefectTQFT.isNeutralRank_iff_sum_sq`.

See more: turaev-virelizier-3-dimensional-homotopy p.7
See more: ohtsuki-problems-invariants p.124
See more: cmrss-reshetikhin-turaev-tqfts p.8
Convention: the square root 𝒟 with 𝒟² = dim, for the neutral component; asked for every representative family, all giving the same sum; no condition when there is none, which does not occur for a fusion category. -/
def IsNeutralRank (D : k) : Prop :=
  ∀ (N : ℕ) (I : Fin N → C), S.grading.IsRepresentativeSimples k 1 I →
    D ^ 2 = ∑ i, PivotalCategoryB.scalarDim k (I i) *
      TensorCat.endScalar k (PivotalCategoryB.rightTrace (𝟙 (I i)))

/-- The **Gauss sum** `Δ₊` (for `true`) or `Δ₋` (for `false`) of the neutral component over a
family `I` of objects of degree `1`: the sum of `dim(i)` times the trace of the braiding of `i`
with itself, or of the inverse braiding. In a `G`-modular category it is the sum of the
`ν_i^{±1} (dim i)²` of the source, where `ν_i` is the scalar of the twist of the simple object `i`
(`DefectTQFT.neutralGaussSum_eq_sum_twistScalar`).

See more: turaev-virelizier-3-dimensional-homotopy p.7
Convention: the twist scalar times the dimension is written as the trace of the self-braiding, so that no scalar of a twist is chosen; a trace that is no scalar counts as `0`, which `End(𝟙) = k` excludes; the family is meant to be a representative set of simple objects of degree `1`. -/
def neutralGaussSum {N : ℕ} (I : Fin N → C) (hI : ∀ i, S.grading.component 1 (I i)) (positive : Bool) :
    k :=
  ∑ i, PivotalCategoryB.scalarDim k (I i) *
    PivotalCategoryB.scalarTrace k
      (bif positive then (S.trivialBraiding (I i) (hI i) (I i)).hom
        else (S.trivialBraiding (I i) (hI i) (I i)).inv)

end Eval

open scoped Manifold ContDiff

/-- The point at time `s ∈ [0, 1]` of the meridian loop of the slot `a` in the picture plane of
a braid: it starts at `-i`, on the viewer's side, runs straight to the circle of radius `1/4`
about `a`, once clockwise around it, and back. -/
def slotLoop (a : ℕ) (s : ℝ) : ℂ :=
  if s ≤ 1 / 3 then
    -Complex.I + (3 * s : ℝ) * ((a : ℂ) + 3 / 4 * Complex.I)
  else if s ≤ 2 / 3 then
    (a : ℂ) - 1 / 4 * Complex.I * Complex.exp (-((2 * Real.pi * (3 * s - 1) : ℝ) * Complex.I))
  else -Complex.I + (3 * (1 - s) : ℝ) * ((a : ℂ) + 3 / 4 * Complex.I)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {M : Type} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The oriented manifold `(M, o)` with the map `g` to `(X, x)` is **presented by surgery on the
labelled closed braid** `(w, t, d)`: surgery on the closed braid of `w` with its blackboard
framing, drawn in `ℝ³ ⊂ S³`, gives `(M, o)`, the labels return to themselves along the word, and
a map homotopic to `g` sends the meridian loop of every slot `a`, based at a point on the
viewer's side, to a loop at `x` whose class corresponds to `t a * d c * (t a)⁻¹`, where `c` is
the component of the slot. Every closed connected manifold with a map to a path-connected space has
such a presentation: `DefectTQFT.SurgeryHQFT.exists_isXBraidSurgery`.

See more: turaev-virelizier-3-dimensional-homotopy p.27
See more: turaev-virelizier-3-dimensional-homotopy p.3
See more: turaev-virelizier-3-dimensional-homotopy p.11
Convention: the empty graph: a free homotopy class `M → X` as on p.3, the viewer's base point chosen with the presentation; links are closed braids, blackboard framing, strands running down; meridians are clockwise in the picture, based at the viewer, so that tensor degrees multiply from left to right. -/
def IsXBraidSurgery (φ : FundamentalGroup.Concat X x ≃* G) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : ReshetikhinTuraev.Component w → G)
    (o : Manifold.Orientation I M) (g : C(M, X)) : Prop :=
  wordRow d w (slotRow w t) = slotRow w t ∧
    ∃ (m : ℕ) (f : Fin m → Fin n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (T : Knot.Tube L.toSphere) (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Braid.IsClosedBraidFrom w f L ∧
      (∀ c, (T.corePair c).sphereLinkingNumber 0 1 =
        ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
          (ReshetikhinTuraev.Component.mk w (f c))) ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o σ ∧
      ∃ g' : C(M, X), g.Homotopic g' ∧ ∀ a : Fin n, ∃ p : Path x x,
        (∀ s, p s = g' (σ (Knot.stereoInv
          (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n (slotLoop a (s : ℝ))) 0)))) ∧
        φ (FundamentalGroup.Concat.mk p) =
          strandDegree d (t a, ReshetikhinTuraev.Component.mk w a)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The value `Δ₋^σ D^(-σ-m-1) ∑_λ (∏_c dim λ(c)) F(L, λ)` of a labelled closed braid with `m`
components and linking matrix of signature `σ`, for representatives `R a` of the simple objects
of each degree `a`: the component `c` runs over the representatives of degree `d c`. -/
def xSurgeryValue (S : BraidedGCrossed k G C) (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i)) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (t : Fin n → G) (d : ReshetikhinTuraev.Component w → G)
    (ht : wordRow d w (slotRow w t) = slotRow w t) : k :=
  neutralGaussSum S (R 1) (hR 1) false ^ ReshetikhinTuraev.braidClosureValue.signature w *
      D ^ (-ReshetikhinTuraev.braidClosureValue.signature w -
        (Fintype.card (ReshetikhinTuraev.Component w) : ℤ) - 1) *
    ∑ l : ∀ c, Fin (N (d c)), (∏ c, PivotalCategoryB.scalarDim k (R (d c) (l c))) *
      colouredBraidTrace S w t d (fun c => R (d c) (l c)) (fun c => hR (d c) (l c)) ht

/-- The scalar `z` is the **surgery invariant** of the closed connected oriented 3-manifold `(M, o)`
with the map `g` to `(X, x)`, for the crossed category `S` and a square root `D` of the dimension of
its neutral component: for representatives of the simple objects in each degree and a presentation
of `(M, g)` by surgery on a labelled closed braid with `m` components, it is `δ^(-σ) D^(-m-1)` times
the sum over the colourings of the components of the product of their dimensions and the invariant
of the coloured braid, where `δ = D / Δ₋` is the anomaly and `σ` the signature of the linking
matrix.  The relation says that `z` is the one and only scalar so obtained; if `S` is `G`-modular
and `X` a `K(G, 1)`, it exists: `DefectTQFT.existsUnique_isXSurgeryInvariant`.  It is the value of
any surgery presentation; for an anomaly free category with its canonical rank `Δ` this is the
number `Δ^(-m-1) ∑_λ (∏_c dim λ(c)) F(L, λ)` of Turaev and Virelizier:
`DefectTQFT.isXSurgeryInvariant_canonicalRank_iff`.

Convention: the square root `D` of the neutral dimension is a datum, as on Turaev–Virelizier p.2 and CMRSS p.8; p.28 is the anomaly free case `D = Δ`, `δ = D / Δ₋ = 1`, CMRSS p.13 the case `G = 1`; no graph; free homotopy classes; meridian degrees; no value unless `S` is `G`-modular and presentations agree. 

The invariant depends on `D`, as the Reshetikhin–Turaev invariant does.  An anomaly free category
has the canonical choice `D = Δ`, for which the factor is `Δ^(-m-1)`.

See more: cmrss-reshetikhin-turaev-tqfts p.13
See more: cmrss-reshetikhin-turaev-tqfts p.8
See more: turaev-virelizier-3-dimensional-homotopy p.2
See more: turaev-virelizier-3-dimensional-homotopy p.28
See more: turaev-virelizier-3-dimensional-homotopy p.3 -/
def IsXSurgeryInvariant (S : BraidedGCrossed k G C) (D : k)
    (φ : FundamentalGroup.Concat X x ≃* G) (o : Manifold.Orientation I M) (g : C(M, X)) (z : k) :
    Prop :=
  ∀ z' : k, (∃ (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : ReshetikhinTuraev.Component w → G)
    (h : IsXBraidSurgery φ w t d o g),
      S.IsGModular ∧ IsNeutralRank S D ∧ ConnectedSpace M ∧
      z' = xSurgeryValue k S D N R (fun a => (hR a).mem) w t d h.1) ↔ z' = z

end DefectTQFT

end
