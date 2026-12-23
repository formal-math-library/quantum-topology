import Canon.CategoryTheory.Tricategory.Gray
import Canon.Geometry.Manifold.Stratified.Bordism
import Mathlib.Data.List.Cycle
/-!
# Three-dimensional defect data and their cubes

On a stratified manifold the file defines the labels on the two sides of a stratum of codimension
one and the word of signed labels around a line. Three-dimensional defect data prescribe such sides
and words for sets of labels. Their computad has the labels of the bulks as objects and signed
labels of surfaces as edges, and a diagram of lines in it gives a cube cut by parallel labelled
planes.
-/

open Set Topology CategoryTheory Manifold
open scoped Manifold ContDiff

noncomputable section

universe u v

/-- The wall: `{y₀ = 0}` an `n`-stratum labelled `a`, oriented `e₁ ∧ ⋯ ∧ eₙ`, between the
`(n+1)`-strata `y₀ < 0` (label `b`) and `y₀ > 0` (label `c`), oriented `e₀ ∧ ⋯ ∧ eₙ`: the arrow
`e₀` from `b` to `c` followed by a positive frame of the wall is positive.
A device; CMS's case is `n = 2`; for `n ≠ 2` arrow-first is ours.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 12, prose.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
def StratifiedModel.wall {L : ℕ → Type u} (n : ℕ) (a : L n) (b c : L (n + 1)) :
    StratifiedModel L (n + 1) :=
  ⟨univ, ⟨fun y => if y 0 < 0 then ⟨n + 1, b⟩ else if y 0 = 0 then ⟨n, a⟩ else ⟨n + 1, c⟩,
    fun y => if y 0 = 0 then ExteriorAlgebra.ιMulti ℝ n fun i => Pi.single i.succ 1
      else ExteriorAlgebra.ιMulti ℝ (n + 1) fun i => Pi.single i 1⟩⟩

/-- The point at radius `½` on the `α`-th ray of `D²_{p,ε} × I`, at height `½`.
For `p = 0` the angle is `0` (division by zero gives `0`), so the point is `(½, 0, ½)`, the point
at which `starFoldWord` reads the bulk label.
A device; ray `α` here is CMS's ray `α + 1`. For `α < p` and `J` a unit interval the point lies in
`D²_{p,ε} × J` on the `2`-stratum over ray `α`, oriented `ε_{α+1} (v ∧ e_z)`, `v` its radial
vector (`GrayCategoryStarRayPointSheet.starRayPoint_mem_sheet`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 12, eq. (2.3).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 10, the display of `Σ₁` (ray `α` at angle `2π(α-1)/p`).
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
def StratifiedModel.starRayPoint (p α : ℕ) : Fin 3 → ℝ :=
  ![Real.cos (2 * Real.pi * α / p) / 2, Real.sin (2 * Real.pi * α / p) / 2, 1 / 2]

/-- The value of `m₁` read off `D²_{p,ε} × I` labelled by `lab`: for `p = 0` the bulk label, else
the ray labels counterclockwise, ray `α` signed `-ε_{α+1} ε_{p+1}` (`+` iff its orientation, then
the positive loop, is positive), the order reversed when `ε_{p+1} ε_{p+2} = -` (the loop is
clockwise). Indices of `ε` are CMS's, 1-based: the Lean entry `ε i` is `ε_{i+1}`. The
left-handed reading gives the reversed word with every sign flipped. Not claimed: that CMS mean
this handedness. By `GrayCategorySanity.starFoldWord_follows_loop`, for `p ≠ 0` the word
lists the ray labels in the order in which the loop of sign `ε_{p+1} ε_{p+2}` meets the rays.
`GrayCategorySanity.starCylinder_sheet_mul_tangent` checks the sign rule against the sheet
orientations of `starCylinder`: the sheet of ray `α` followed by the tangent of the
counterclockwise loop is `-ε_{α+1} / 2` times `e_x ∧ e_y ∧ e_z`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 12, eq. (2.3).
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
def StratifiedModel.starFoldWord {L : ℕ → Type u} (p : ℕ) (ε : Fin (p + 2) → ℤˣ)
    (lab : (Fin 3 → ℝ) → Σ j, L j) : (Σ j, L j) ⊕ Cycle ((Σ j, L j) × ℤˣ) :=
  if p = 0 then .inl (lab ![1 / 2, 0, 1 / 2]) else
    let w : Cycle ((Σ j, L j) × ℤˣ) := ↑(List.ofFn fun α : Fin p =>
      (lab (starRayPoint p α), -(ε α.castSucc.castSucc * ε (Fin.last p).castSucc)))
    .inr (if ε (Fin.last p).castSucc * ε (Fin.last (p + 1)) = 1 then w else w.reverse)

namespace OrientedStratification

variable {L : ℕ → Type u} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A device: each point labelled by its stratum; CMS's `S_j` is the range of the labels in
dimension `j`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 12, prose.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
def byStrata (s : OrientedStratification L E M) : OrientedStratification (fun _ => Set M) E M :=
  ⟨fun x => ⟨(s.label x).1, s.stratum x⟩, s.orient⟩

/-- `m₂`: `x` lies on an `n`-stratum labelled `a` whose source and target are the `(n+1)`-strata
labelled `b`, `c`: a stratumwise chart from the wall `(a, b, c)` around `x`.
A pointwise relation on labels, `(ℓ × ℓ) ∘ m₂` at the stratum of `x`.
Convention: CMS's `m₂` on strata is this relation for `s.byStrata`, each point labelled by its
stratum (`GrayCategorySanity.isSourceTarget_byStrata_testWall`); with other labels two
sides carrying one label are not told apart.
For `n ≠ 2` the arrow-first orientation of the wall is ours. In a
stratification of `ℝ^(n+1)` all wall charts at a point give the same `(b, c)`
(`OrientedStratification.IsSourceTarget.eq_and_eq`). For `n ≥ 1`,
`GrayCategorySanity.isSourceTarget_of_reflect` shows that negating the orientation of the
`n`-strata turns a wall chart for `(a, c, b)` into one for `(a, b, c)`; at `n = 0` this fails
(`GrayCategorySanity.isSourceTarget_reverse_zero_fails`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 12, prose.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
def IsSourceTarget {n : ℕ} (I : ModelWithCorners ℝ E H) (s : OrientedStratification L E M)
    (x : M) (a : L n) (b c : L (n + 1)) : Prop :=
  s.label x = ⟨n, a⟩ ∧ s.IsStratumwiseModelledAt {StratifiedModel.wall n a b c} I univ x

/-- `m₁`: `x` lies on a `1`-stratum and `w` is the word read off a stratumwise chart around `x`
from some `D²_{p,ε} × I` relabelled by `lab` (dimensions kept), the composite `L ∘ m₁` of `m₁`
with the labels.
Convention: CMS's `m₁` on strata is this relation for `s.byStrata`, each point labelled by its stratum, so that distinct strata are distinct letters.
The order of the word is that of the loop
(`GrayCategorySanity.isFolding_starCylinder_follows_loop`). An example for `p = 0`, the
axis of `D²_{0,+} × (0, 1)`, is `GrayCategorySanity.isFolding_starCylinder_zero`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 12, eq. (2.3).
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
def IsFolding (I : ModelWithCorners ℝ E H) (s : OrientedStratification L E M) (x : M)
    (w : (Σ j, L j) ⊕ Cycle ((Σ j, L j) × ℤˣ)) : Prop :=
  (s.label x).1 = 1 ∧ s.IsStratumwiseModelledAt {X | ∃ p ε, ∃ J ∈ unitIntervals,
    ∃ lab : (Fin 3 → ℝ) → Σ j, L j, (∀ y, (lab y).1 = ((starCylinder p ε J).strat.label y).1) ∧
      X = ⟨(starCylinder p ε J).carrier, ⟨lab, (starCylinder p ε J).strat.orient⟩⟩ ∧
      w = StratifiedModel.starFoldWord p ε lab} I univ x

end OrientedStratification

/-- The end `s(x, ε)` of a signed label: `s(x)` for `ε = +`, `t(x)` for `ε = -` (with `(t, s)`:
the other end `t(x, ε)`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  Definition 2.6.
Catalogue: qt-def-defect-data. -/
def DefectData₃.signedEnd {α β : Type u} (s t : β → α) (a : β × ℤˣ) : α :=
  if a.2 = 1 then s a.1 else t a.1

/-- Defect data `D = (D₃, D₂, D₁, s, t, f)`: labels of bulks, surfaces and lines, source and
target `s, t : D₂ → D₃` and a folding map `f : D₁ → D₃ ⊔ ⊔_{m ≥ 1} (D₂ × {±})^m / C_m` whose
words satisfy `s(αᵢ₊₁, εᵢ₊₁) = t(αᵢ, εᵢ)` for all `i` mod `m`. The sets may be empty.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  Definition 2.6.
Catalogue: qt-def-defect-data. -/
structure DefectData₃ where
  /-- Bulk labels `D₃`. -/
  D3 : Type u
  /-- Surface labels `D₂`. -/
  D2 : Type u
  /-- Line labels `D₁`. -/
  D1 : Type u
  /-- The source `s`. -/
  source : D2 → D3
  /-- The target `t`. -/
  target : D2 → D3
  /-- The folding map `f`. -/
  fold : D1 → D3 ⊕ Cycle (D2 × ℤˣ)
  /-- Folding words are nonempty and composable around the circle. -/
  fold_chain : ∀ x c, fold x = .inr c → c ≠ Cycle.nil ∧
    c.Chain fun a b => DefectData₃.signedEnd source target b = DefectData₃.signedEnd target source a

namespace DefectData₃

variable (D : DefectData₃.{u})

/-- The label family `Dⱼ` of `j`-strata: `D₃, D₂, D₁`, none else (so no `0`-strata).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 13, prose.
Catalogue: qt-def-d-decorated-bordism. -/
def labels : ℕ → Type u
  | 1 => D.D1
  | 2 => D.D2
  | 3 => D.D3
  | _ => PEmpty

/-- `f(d)` tagged by dimension: a bulk label as a `3`-label, each letter's surface label as a
`2`-label, signs kept; the form in which `IsFolding` reads words.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 13, prose.
Catalogue: qt-def-d-decorated-bordism. -/
def foldLabels (d : D.D1) : (Σ j, D.labels j) ⊕ Cycle ((Σ j, D.labels j) × ℤˣ) :=
  (D.fold d).map (fun a => ⟨3, a⟩) (Cycle.map fun a => (⟨2, a.1⟩, a.2))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- `s` is `D`-decorated: the labels are constant on each stratum (a connected component of the
points on strata of one dimension), source and target of each interior surface point labelled
`a` are `s(a)`, `t(a)`, and the word of each line labelled `d` is `f(d)`. The positive loop of
`m₁` is read right-handed, as in `starFoldWord`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 13, prose.
Catalogue: qt-def-d-decorated-bordism. -/
def IsDecorated (I : ModelWithCorners ℝ E H) (s : OrientedStratification D.labels E M) : Prop :=
  (∀ x ∈ I.interior M, ∀ (a : D.D2) (b c : D.D3), s.label x = ⟨2, a⟩ →
    (s.IsSourceTarget (n := 2) I x a b c ↔ b = D.source a ∧ c = D.target a)) ∧
  (∀ x (d : D.D1) w, s.label x = ⟨1, d⟩ → (s.IsFolding I x w ↔ w = D.foldLabels d)) ∧
  ∀ x, ∀ y ∈ s.stratum x, s.label y = s.label x

/-- `K₁ = D₃ ⊔ (D₂ × {±})` as edges on `K₂ = D₃`: `u ∈ D₃` a loop at `u`, `(x, ε)` an edge
`s(x, ε) → t(x, ε)`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18-19, prose, eqs. (3.4) ff.
Catalogue: qt-con-the-computad-k-d-associated-to-defect-data-d. -/
@[instance_reducible]
def edgeQuiver : Quiver.{u + 1} D.D3 :=
  ⟨fun a b => ULift.{u + 1} {e : D.D3 ⊕ (D.D2 × ℤˣ) //
    e.elim id (signedEnd D.source D.target) = a ∧ e.elim id (signedEnd D.target D.source) = b}⟩

attribute [local instance] edgeQuiver

/-- The word `(X₁, …, X_m)` in `K₁` of a path, first letter first.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18-19, prose, eqs. (3.4) ff.
Catalogue: qt-con-the-computad-k-d-associated-to-defect-data-d. -/
def pathWord {a : D.D3} : ∀ {b : D.D3}, Quiver.Path a b → List (D.D3 ⊕ (D.D2 × ℤˣ))
  | _, .nil => []
  | _, .cons p e => pathWord p ++ [(ULift.down e).val]

/-- `A^#`: the word reversed, every sign flipped.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18-19, prose, eqs. (3.4) ff.
Catalogue: qt-con-the-computad-k-d-associated-to-defect-data-d. -/
def sharp (A : List (D.D3 ⊕ (D.D2 × ℤˣ))) : List (D.D3 ⊕ (D.D2 × ℤˣ)) :=
  (A.map (Sum.map id fun a => (a.1, -a.2))).reverse

/-- The computad `K_D`: objects `D₃`, edges `K₁`, and from `A` to a parallel `A'` the generators
`f⁻¹(A'⌢A^#)` (a cyclic word, or the bulk label `u` when `A'⌢A^# = (u)`), plus one generator
`u ∈ D₃ ⊂ K₀` on the empty word at `u`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  p. 18-19, prose, eqs. (3.4) ff.
Catalogue: qt-con-the-computad-k-d-associated-to-defect-data-d. -/
def computad : Computad.{u, u, u} where
  Obj := D.D3
  quiver := D.edgeQuiver
  Cell A A' := {X : D.D1 // (∃ c, D.fold X = .inr c ∧ c.map Sum.inr =
      (↑(D.pathWord A' ++ D.sharp (D.pathWord A)) : Cycle (D.D3 ⊕ (D.D2 × ℤˣ)))) ∨
      ∃ u, D.fold X = .inl u ∧ D.pathWord A' ++ D.sharp (D.pathWord A) = [Sum.inl u]} ⊕
    PLift (A.length = 0 ∧ A'.length = 0)

/-- An object of `T'_Z`: the cube `[0,1]³`, standard orientation, one `3`-stratum labelled `u`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.3, unnumbered, p. 30, prose.
Catalogue: qt-con-objects-of-the-gray-category-t-z. -/
def grayObject (u : D.D3) : StratifiedModel D.labels 3 :=
  ⟨{y | ∀ i, y i ∈ Icc 0 1}, ⟨fun _ => ⟨3, u⟩, fun _ => ExteriorAlgebra.ιMulti ℝ 3 (Pi.single · 1)⟩⟩

/-- The cylinder `α_2d × [0,1]` (coordinates `(x, y, z)`, `α_2d` in `(x, y)`): the line of a
letter `(x, ε)` at height `h` gives the plane `y = h` labelled `x`, oriented `ε e_z ∧ e_x` (source
below); letters `u ∈ D₃` leave no plane; the slabs carry the labels of the regions of `α_2d`.
`y` is the height of the diagram, `z` the cylinder direction: the word runs from `a` (`y` near
`0`) to `b` (`y` near `1`), first letter lowest. For `ε = +` the source `s(x)` lies below the
plane and the target above: the arrow `e_y` from source to target, then `e_z ∧ e_x`, is positive.
A letter `u ∈ D₃` changes nothing: the one-letter diagram `(u)` has the cube of the empty one.
Not claimed: that these choices are those of CMS's display (3.2) and figures.
The stacking order (first letter next to the source region) is that of CMS p. 17.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.3, unnumbered, p. 30, prose.
Catalogue: qt-con-1-morphisms-of-the-gray-category-t-z. -/
def cylinder {a b : D.D3} (α : Computad.LineDiagram (K := D.computad) a b) :
    StratifiedModel D.labels 3 :=
  let e : (Fin 3 → ℝ) → Option (D.D3 ⊕ (D.D2 × ℤˣ)) := fun y =>
    (D.pathWord α.word)[(Finset.univ.filter fun i => α.height i < y 1).card]?
  let plane : (Fin 3 → ℝ) → Option (D.D2 × ℤˣ) := fun y =>
    if ∃ i, α.height i = y 1 then (e y).bind (Sum.elim (fun _ => none) some) else none
  ⟨{y | ∀ i, y i ∈ Icc 0 1},
    ⟨fun y => (plane y).elim ⟨3, (e y).elim b (Sum.elim id (signedEnd D.source D.target))⟩
        fun x => ⟨2, x.1⟩,
      fun y => (plane y).elim (ExteriorAlgebra.ιMulti ℝ 3 (Pi.single · 1)) fun x =>
        ((x.2 : ℤ) : ℝ) •
          (ExteriorAlgebra.ι ℝ (Pi.single 2 1) * ExteriorAlgebra.ι ℝ (Pi.single 0 1))⟩⟩

/-- The 1-morphisms `a → b` of `T'_Z`: the cylinders over line diagrams of `F^p K_D(a, b)`, up to
the equivalence generated by linear isotopy of the diagrams. These are classes of cubes: line
diagrams with one cube give one 1-morphism even where their words differ (a letter `u ∈ D₃`
leaves no trace in the cube), so `GrayHom a b` is read through the cubes, not `F^p K_D(a, b)`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.3, unnumbered, p. 30, prose.
Catalogue: qt-con-1-morphisms-of-the-gray-category-t-z. -/
def GrayHom (a b : D.D3) : Type u :=
  Quot fun X Y : {X : StratifiedModel D.labels 3 //
      ∃ α : Computad.LineDiagram (K := D.computad) a b, X = D.cylinder α} =>
    ∃ α β : Computad.LineDiagram (K := D.computad) a b,
      X.1 = D.cylinder α ∧ Y.1 = D.cylinder β ∧ α.LinearIsotopic β

/-- The empty line diagram at `a` (no lines).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.3, unnumbered (2nd paragraph).
Catalogue: qt-con-identity-1-and-2-morphisms-in-tz. -/
def emptyDiagram (a : D.D3) : Computad.LineDiagram (K := D.computad) a a :=
  ⟨.nil, Fin.elim0, by intro i; exact i.elim0, fun i => i.elim0⟩

/-- The identity `1_a`: the class of the cube over the empty diagram (no labelled planes). This
is the identity 1-morphism `1_u` only; the identity `1_α` on a 1-morphism awaits the 2-morphisms
of `T'_Z`, which are not defined here. The class also holds the cube of the one-letter diagram
`(a)` (a letter of `D₃` leaves no plane).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §3.3, unnumbered (2nd paragraph).
Catalogue: qt-con-identity-1-and-2-morphisms-in-tz. -/
def grayId (a : D.D3) : D.GrayHom a a :=
  Quot.mk _ ⟨D.cylinder (D.emptyDiagram a), _, rfl⟩

end DefectData₃
