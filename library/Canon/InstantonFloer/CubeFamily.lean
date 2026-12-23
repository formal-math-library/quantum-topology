/-
The families of metrics that translate the pieces of the cobordisms of a cube against each other,
and the perturbations over them.
-/
import Canon.InstantonFloer.FamilyCount
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Families of metrics over a cube

For vertices `v > u` of a cube that differ in a set `I` of coordinates, the pieces of the
cobordism from `v` to `u` in the balls of the coordinates in `I` are translated in time by a
vector `τ ∈ ℝ^I`.  Away from the moving pieces each slice is that of a vertex between `u` and
`v`.  Where some pieces come long before the others the metric is close to one that is broken at
such a vertex.  The moduli spaces over these families need perturbations that vary with `τ`, are
those of the vertices on the ends and in the long cylinders, and make the moduli spaces regular.

## Main definitions

* `SingularInstanton.IsFamilyStructure`: the family of metrics of a cobordism whose pieces are
  translated.
* `SingularInstanton.IsFamilyPerturbation`: the perturbations over the families of a cube.
-/

open scoped Quaternion ContDiff
open Metric

noncomputable section

namespace SingularInstanton

open Supplements.InstantonFamilies

variable {N : ℕ}

/-- The coordinates in which two vertices differ.  For `u ≤ v` it is the support of `v - u`, and
its number of elements is `|v - u|₁`. -/
def differing (v u : Fin N → Fin 2) : Finset (Fin N) :=
  Finset.univ.filter fun i => v i ≠ u i

/-- A pair of vertices `u < v` differs in some coordinate. -/
theorem differing_nonempty {v u : Fin N → Fin 2} (h : u < v) : (differing v u).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h.ne'
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

/-! ### The families of metrics -/

/-- The time has a saddle at the point `p` of the surface `S`: the point is critical, and there are
smooth curves on `S` through `p` on which the time is `p.1 + s²` and `p.1 - s²`.  So the second
derivative of the time at `p` is positive on the velocity of the first curve and negative on that of
the second. -/
def IsTimeSaddle (S : Set (ℝ × ℍ[ℝ])) (p : ℝ × ℍ[ℝ]) : Prop :=
  IsTimeCritical S p ∧
    ∀ ε ∈ ({1, -1} : Set ℝ), ∃ γ : ℝ → ℝ × ℍ[ℝ], ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = p ∧
      ∀ᶠ s in nhds 0, γ s ∈ S ∧ (γ s).1 = p.1 + ε * s ^ 2

/-- **The family of metrics** `G_vu` on `ℝ × S³`, for two vertices `v` and `u` of a cube, which
differ in the set `I` of coordinates.  A cobordism with the surface `S` and the orbifold metric `G`
has its pieces in disjoint closed balls `B i`, `i ∈ I`: outside of `[0, 1] × B i` surface and metric
are products, and in each of these pieces `S` has one saddle.  For every vector `τ` in `ℝ^I` the
parts over the balls are cut out and glued back translated in time.  The result is an orbifold
metric along the moved surface, and the time has one critical point on this surface for each
`i ∈ I`, in the ball `B i` at the time `τ i`, and no others.  This adjusts the parameter by a
constant `σ`: the part over `B i` is translated by `τ i - σ i`.  For two vertices of a cube of
resolutions the standard cobordism has this structure:
`FurtherProofs.SingularCube.isFamilyStructure`.

Convention: that the metric in the piece over `B i` depends on `i` alone: see `ResolutionCubeData`; `Y = S³`; `S`: any surface with one critical point, of index one, per ball, as `S_vu`; the ends' metrics agree off the balls; `σ i`: the point's original time, at `τ = σ`; collars: before and after all pieces. In full: `Y = S³`; `S` is any surface with one critical point, of index one, in each ball, as the standard `S_vu` are; the metrics of both ends agree off the balls; `σ i`: the time of the critical point in `B i` in the original metric, that of `τ = σ`; collars: the times before and after all pieces.

See more: kronheimer-mrowka-unknot-detector p.82
See more: kronheimer-mrowka-unknot-detector p.81
See more: kronheimer-mrowka-unknot-detector p.37
See more: kronheimer-mrowka-unknot-detector p.65 -/
def IsFamilyStructure (v u : Fin N → Fin 2) (B : Fin N → Set ℍ[ℝ]) (S : Set (ℝ × ℍ[ℝ]))
    (G : Gram4) : Prop :=
  let I := differing v u
  IsSurface S ∧ ((∀ i ∈ I, IsClosedBall (B i)) ∧ (I : Set (Fin N)).PairwiseDisjoint B) ∧
    IsProductOutsidePieces B I S G ∧
    ∃ (σ : Fin N → ℝ) (b : Fin N → ℍ[ℝ]), (∀ i ∈ I, b i ∈ B i ∧ IsTimeSaddle S (σ i, b i)) ∧ ∀ τ,
      IsOrbifoldMetricAlong (movedSurface B I S (τ - σ)) (movedGram B I G (τ - σ)) ∧
        ∀ p, IsTimeCritical (movedSurface B I S (τ - σ)) p ↔ ∃ i ∈ I, p = (τ i, b i)

/-! ### Perturbations on the static slices -/

/-- The slice at the time `t` is static when none of the moved pieces is in progress:
`t ≤ τ i` or `τ i + 1 ≤ t` for every `i ∈ I`. -/
def IsStatic (I : Finset (Fin N)) (τ : Fin N → ℝ) (t : ℝ) : Prop :=
  ∀ i ∈ I, t ≤ τ i ∨ τ i + 1 ≤ t

/-- The vertex whose link is the static slice at the time `t`: the coordinate `i` is `v i` before
the piece `i` and `u i` after it. -/
def sliceVertex (v u : Fin N → Fin 2) (τ : Fin N → ℝ) (t : ℝ) : Fin N → Fin 2 :=
  fun i => if t ≤ τ i then v i else u i

/-- A perturbation term on static slices: where the slice is the product at the vertex `s`, with
the complement `V s` and the metric `g s`, it is the gradient of the function `f τ t`; it is
zero where a piece is in progress. -/
def staticPerturbation (V : (Fin N → Fin 2) → Set ℍ[ℝ]) (g : (Fin N → Fin 2) → Gram)
    (v u : Fin N → Fin 2) (f : (Fin N → ℝ) → ℝ → Form → ℝ) (τ : Fin N → ℝ) (t : ℝ) (B : Form) :
    Form :=
  open Classical in
  if IsStatic (differing v u) τ t then
    starTwo (g (sliceVertex v u τ t))
      (variation (V (sliceVertex v u τ t)) (f τ t) B)
  else 0

/-- The connections on the slices of the family of the pair `v > u` on which the perturbation
terms are compared: on a static slice those of the configuration space of its vertex, with the
complements `V`, the metrics `g` and the models `M`, and all of them where a piece is in
progress, as the terms are zero there. -/
def sliceConnections (V : (Fin N → Fin 2) → Set ℍ[ℝ]) (g : (Fin N → Fin 2) → Gram)
    (M : (Fin N → Fin 2) → Form) (v u : Fin N → Fin 2) (τ : Fin N → ℝ) (t : ℝ) : Set Form :=
  {B | IsStatic (differing v u) τ t →
    B ∈ configurationSpace (V (sliceVertex v u τ t)) (g (sliceVertex v u τ t))
      (M (sliceVertex v u τ t))}

/-- Functions of connections for every pair of vertices, translation vector and time. -/
abbrev PairFunctions (N : ℕ) : Type :=
  (Fin N → Fin 2) → (Fin N → Fin 2) → (Fin N → ℝ) → ℝ → Form → ℝ

/-- On the static slices over the vertex `s` of the family of the pair `v > u`, with the complement
`V`, the metric `g`, the model `M` and the perturbation `p` of its link, the functions `f τ t` are
`φ p + p'`: the perturbation `p` with a factor `φ`, and a secondary perturbation `p'`, which is an
element `∑ₖ πₖ Fₖ / Cₖ` of a Banach space of holonomy perturbations.  Both depend smoothly on the
translation `τ` and the time `t`, and they tend to zero, with all derivatives, where a piece is in
progress.  The secondary one is zero at the distance one from all pieces. -/
def HasCollarForm (V : Set ℍ[ℝ]) (g : Gram) (M : Form) (p : Form → ℝ) (v u s : Fin N → Fin 2)
    (f : (Fin N → ℝ) → ℝ → Form → ℝ) : Prop :=
  let I := differing v u
  ∃ F C, IsPerturbationSpace V g M F C ∧
    ∃ (φ : (Fin N → ℝ) × ℝ → ℝ) (π : (Fin N → ℝ) × ℝ → lp (fun _ : ℕ => ℝ) 1),
      (ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ π) ∧ ∀ τ t,
        (¬IsStatic I τ t → φ (τ, t) = 0 ∧ π (τ, t) = 0) ∧
        ((∀ i ∈ I, t + 1 ≤ τ i ∨ τ i + 2 ≤ t) → π (τ, t) = 0) ∧
        (IsStatic I τ t → sliceVertex v u τ t = s → ∀ B ∈ configurationSpace V g M,
          HasSum (fun k => π (τ, t) k / C k * F k B) (f τ t B - φ (τ, t) * p B))

/-- The functions `f` depend only on the times of the pieces of `I`, and they move with these. -/
def MovesWithPieces (I : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ → Form → ℝ) : Prop :=
  ∀ (τ τ' : Fin N → ℝ) (c t : ℝ), (∀ i ∈ I, τ' i = τ i + c) → f τ' (t + c) = f τ t

/-- The functions `f` split into `f₁` and `f₂` along a long cylinder over a link with the
perturbation `p`.  Where the pieces of `I₁` come at least `T` before those of `I₂`, they are
`p + (f₁ - p) + (f₂ - p)`, with the second term until one unit of time after the pieces of `I₁` and
the third from one unit of time before the pieces of `I₂` on. -/
def SplitsAlong (T : ℝ) (I₁ I₂ : Finset (Fin N)) (p : Form → ℝ)
    (f f₁ f₂ : (Fin N → ℝ) → ℝ → Form → ℝ) : Prop :=
  open Classical in
  ∀ τ : Fin N → ℝ, (∀ i ∈ I₁, ∀ j ∈ I₂, τ i + T ≤ τ j) → ∀ t,
    f τ t = p + (if ∃ i ∈ I₁, t < τ i + 2 then f₁ τ t - p else 0) +
      (if ∃ j ∈ I₂, τ j < t + 1 then f₂ τ t - p else 0)

/-! ### Perturbations over the families of metrics -/

/-- The part of the sphere at the time `t` off the surface `S`, with its pieces in the balls of
`I` moved by `τ`, and off the sheet `R`, which lies away from the balls and stays. -/
def movedSlice (B : Fin N → Set ℍ[ℝ]) (I : Finset (Fin N)) (S R : Set (ℝ × ℍ[ℝ]))
    (τ : Fin N → ℝ) (t : ℝ) : Set ℍ[ℝ] :=
  sliceComplement (movedSurface B I S τ) R t

/-- The connection `A` carried along when the pieces are moved by `τ`, by the map
`(t, x) ↦ (t + ∑ i, τ i χ i x, x)`, where `χ i` is `1` on the ball of the piece `i`. -/
def carriedConnection (χ : Fin N → ℍ[ℝ] → ℝ) (A : PairPath) (τ : Fin N → ℝ) : PairPath :=
  TranslationFamily.slide (TranslationFamily.displacement χ τ) A

section Perturbation

variable {n : (Fin N → Fin 2) → ℕ}
  {Γ : ∀ s, ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n s)} {M : (Fin N → Fin 2) → Form}
  (a : ∀ s, AuxData (Γ s) (M s)) {S : ∀ v u : Fin N → Fin 2, u < v → Set (ℝ × ℍ[ℝ])}
  (c : ∀ v u (h : u < v), CobordismData (S v u h) (a v) (a u)) (B : Fin N → Set ℍ[ℝ])
  (χ : Fin N → ℍ[ℝ] → ℝ)

/-- **The perturbations over the families of metrics of a cube.**  The links at the vertices `s`
carry the auxiliary data `a s`, and the families `G_vu` of metrics translate the pieces of the
cobordisms `c v u` in the balls `B i`.  On the slice at the time `t` of the metric of the parameter
`τ`, the perturbation of the equations is the gradient of the function `f v u τ t`, if no piece is
in progress there, and zero otherwise.  Every cube of resolutions of a link diagram has such
perturbations, whatever the metrics and the perturbations of its links and cobordisms
(`SingularInstanton.exists_isFamilyPerturbation`).

Convention: `d = ⊤` is the source's condition, the counts need `d = 1`; secondary ones: smooth paths of perturbations, for `ψ π'` in (17); between near pieces any smooth factor; at faces `Ğ_wv × Ğ_vu` each side has its factor's, as (34) needs; values off the configuration spaces are immaterial; the sheet stays.

* For `v = u` the functions are the perturbation of the link, and along an edge of the cube the
  perturbation is that of the cobordism.
* The functions move with the pieces.  On each slice they are the perturbation of its link with a
  factor that cuts it off near the pieces, and a secondary perturbation within one unit of time of a
  piece.  Both vary smoothly with `τ` and `t`.  On the two ends the factor is `1` from the distance
  one on.
* Near broken metrics, where some pieces come at least `T` before the others, there is a long
  cylinder over a vertex `s` between `v` and `u`.  On it the functions are the perturbation of `s`
  with secondary ones near its two ends: those of the pair `v`, `s` at its beginning, and those of
  `s`, `u` at its end.  These vary with the metrics of the two pairs, not with the length.
* The moduli spaces over all the families are regular: all of them for `d = ⊤`, and for an integer
  `d` their parts of dimension at most `d`.  So are those over the strata of broken metrics, whose
  families are products of these.

See more: kronheimer-mrowka-unknot-detector p.45
See more: kronheimer-mrowka-unknot-detector p.38
See more: kronheimer-mrowka-unknot-detector p.85 -/
def IsFamilyPerturbation (d : WithTop ℤ) (f : PairFunctions N) : Prop :=
  let V := fun s => (Γ s).complement
  let g := fun s => (a s).metric
  let p := fun s => (a s).perturbation
  let P := fun v u => staticPerturbation V g v u (f v u)
  (∀ s τ t, f s s τ t = p s) ∧
  (∀ v u, u < v → MovesWithPieces (differing v u) (f v u) ∧
    ∀ s, HasCollarForm (V s) (g s) (M s) (p s) v u s (f v u)) ∧
  (∃ T, ∀ v s u, s ≤ v → u ≤ s →
    SplitsAlong T (differing v s) (differing s u) (p s) (f v u) (f v s) (f s u)) ∧
  ∀ v u (h : u < v),
    ((differing v u).card = 1 → ∀ t, ∀ b ∈ sliceConnections V g M v u 0 t,
      P v u 0 t b = (c v u h).perturbation t b) ∧
    TranslationFamily.IsRegularModuli (differing v u) (differing_nonempty h)
      (movedSlice B (differing v u) (S v u h) (c v u h).sheet)
      (movedGram B (differing v u) (c v u h).metric) (P v u)
      (carriedConnection χ (c v u h).model) χ (a v) (a u) d

end Perturbation

end SingularInstanton
