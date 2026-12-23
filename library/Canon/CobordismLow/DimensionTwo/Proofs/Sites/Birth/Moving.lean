import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Chart
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Tilt
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Sweep

/-!
# Moving star folds

A moving star fold gives, over each point of a space of parameters, intervals, critical values
with positive third derivative which are a star fold over all the box, and aligned frames and
labels, so families of standard models with a chart.  Deformations of star families are paths of
these data: data over each simplex times the interval which agree on faces give deformations.

## Main definitions

* `CobordismLow.Sites.BirthData P k m ε`: the data; `family`, `chart`, `comap`.
* `CobordismLow.Sites.BirthData.ofStraight`, `ofPair`: data from straight folds, the latter with
  constant frames and labels on each member.
* `CobordismLow.Sites.BirthData.Agrees`: data with the same families.
* `CobordismLow.Sites.Sweep.ofBirthData`: the deformation along data over each simplex.

## Main results

* `CobordismLow.Sites.BirthData.family_congr`, `family_comap`, `Agrees.family_eq`,
  `Agrees.family_comap_eq`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Sites

/-- A star fold moving with a parameter: intervals, critical values, and aligned frames and
labels. -/
structure BirthData (P : Type) [TopologicalSpace P] (k : Fin 2 → ℕ) (m : ℕ) (ε : ℝ) where
  /-- The intervals. -/
  grid : MovingGrid P k
  /-- The critical values along the fold. -/
  profile : ℝ × P → ℝ
  /-- The frames in the coordinates. -/
  frame : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ
  /-- The labels. -/
  tag : (Fin 2 → ℝ) × P → ℝ × ℝ
  /-- The colour. -/
  colour : Fin m
  /-- The sign of the fold. -/
  sign : ε = 1 ∨ ε = -1
  /-- The fold with the frames and the colour is a model in the intervals. -/
  model : IsFoldModel grid profile ε frame (some colour)
  /-- The labels are continuous on the fold. -/
  continuousOn_tag : ContinuousOn tag {q | foldTimes ε profile q ∈ grid.span q.2}
  /-- The third derivative of the critical values is positive. -/
  third : ∀ s, HasPositiveThird fun x ↦ profile (x, s)
  /-- The frames and the labels are aligned with the fold. -/
  aligned : ∀ q, foldTimes ε profile q ∈ grid.span q.2 →
    IsAligned ε (iteratedDeriv 2 (fun x ↦ profile (x, q.2)) (q.1 0)) (frame q) (tag q)
  /-- The fold is a star in the intervals. -/
  star : IsStarFold grid profile (spanFold grid profile)

namespace BirthData

section Constructors

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ} {m : ℕ} {ε : ℝ}
  {grid : MovingGrid P k} {profile : ℝ × P → ℝ} {p q : C(P, ℝ)}

/-- Data from a straight fold with aligned frames and labels. -/
def ofStraight (hε : ε = 1 ∨ ε = -1) (h : IsStraightFold grid profile p q) (o : Fin m)
    (frame : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ) (tag : (Fin 2 → ℝ) × P → ℝ × ℝ)
    (hframe : ContinuousOn frame {x | foldTimes ε profile x ∈ grid.span x.2})
    (htag : ContinuousOn tag {x | foldTimes ε profile x ∈ grid.span x.2})
    (haligned : ∀ x, foldTimes ε profile x ∈ grid.span x.2 →
      IsAligned ε (iteratedDeriv 2 (fun y ↦ profile (y, x.2)) (x.1 0)) (frame x) (tag x)) :
    BirthData P k m ε where
  grid := grid
  profile := profile
  frame := frame
  tag := tag
  colour := o
  sign := hε
  model := h.isFoldModel (by rcases hε with rfl | rfl <;> norm_num) hframe
    (fun x hx ↦ linearIndependent_of_frameDet (haligned x hx).1) (some o)
  continuousOn_tag := htag
  third := h.third
  aligned := haligned
  star := h.isStarFold

/-- Data from a straight fold with frames and labels constant on each member, aligned with every
fold. -/
def ofPair {R : Type} [TopologicalSpace R] (A : PairData R ε) (hε : ε = 1 ∨ ε = -1)
    (h : IsStraightFold grid profile p q) (o : Fin m) (b : C(P, R)) : BirthData P k m ε :=
  ofStraight hε h o (fun x ↦ A.frame (b x.2)) (fun x ↦ A.label (b x.2)) (by fun_prop) (by fun_prop)
    fun x _ ↦ A.aligned (b x.2) _

end Constructors

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {k : Fin 2 → ℕ} {m : ℕ} {ε : ℝ}
  (X : BirthData P k m ε)

/-- The data read along a map of parameters. -/
def comap (φ : C(P', P)) : BirthData P' k m ε where
  grid := X.grid.comap φ
  profile z := X.profile (z.1, φ z.2)
  frame q := X.frame (q.1, φ q.2)
  tag q := X.tag (q.1, φ q.2)
  colour := X.colour
  sign := X.sign
  model :=
    { ne_zero := X.model.ne_zero
      smooth := (X.model.smooth.pullback φ.continuous).mono fun _ _ ↦ trivial
      continuousOn_frame := X.model.continuousOn_frame.comp (by fun_prop) fun _ hq ↦ hq
      frame_indep := fun q hq ↦ X.model.frame_indep (q.1, φ q.2) hq
      first := fun h s ↦ X.model.first h (φ s)
      last := fun h s ↦ X.model.last h (φ s) }
  continuousOn_tag := X.continuousOn_tag.comp (by fun_prop) fun _ hq ↦ hq
  third s := X.third (φ s)
  aligned q hq := X.aligned (q.1, φ q.2) hq
  star :=
    { isOpen := X.star.isOpen.preimage
        (f := fun z : ℝ × P' ↦ (z.1, φ z.2)) (by fun_prop)
      subset := fun _ _ hx ↦ hx
      closed := fun s ↦ X.star.closed (φ s)
      avoid := fun s ↦ X.star.avoid (φ s)
      exists_level := fun s ↦ X.star.exists_level (φ s)
      unique := fun s ↦ X.star.unique (φ s)
      rise := fun s ↦ X.star.rise (φ s) }


/-- The colour, intervals and critical values are the same, and so are frames and labels over the
span. -/
structure Agrees (X X' : BirthData P k m ε) : Prop where
  /-- The colours are the same. -/
  colour : X'.colour = X.colour
  /-- The intervals are the same. -/
  grid : X'.grid = X.grid
  /-- The critical values are the same. -/
  profile : ∀ x s, X'.profile (x, s) = X.profile (x, s)
  /-- The frames and labels are the same over the span. -/
  coords : ∀ u s, foldTimes ε X.profile (u, s) ∈ X.grid.span s →
    X'.frame (u, s) = X.frame (u, s) ∧ X'.tag (u, s) = X.tag (u, s)

/-- Agreeing data have the same times. -/
theorem Agrees.foldTimes_eq {X X' : BirthData P k m ε} (h : X.Agrees X') (u : Fin 2 → ℝ) (s : P) :
    foldTimes ε X'.profile (u, s) = foldTimes ε X.profile (u, s) := by
  simp [foldTimes, h.profile]

variable [T2Space P] {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The family of the data over a simplex of parameters. -/
def family : StructuredFamily (fieldStructure labelType) m k a :=
  X.model.labelled X.continuousOn_tag g

/-- The chart of the family. -/
def chart : BirthChart ε (X.family g) :=
  BirthChart.ofLevels X.sign (X.model.isPatchOf X.continuousOn_tag g)
    (μ := fun z ↦ X.profile (z.1, g z.2)) ((X.model.smooth.pullback g.continuous).mono
      fun _ _ ↦ trivial)
    (fun s ↦ X.third (g s)) (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun q hq hp ↦
      let hv := X.model.value_eq X.continuousOn_tag g hq.1 hq.2 hp
      ⟨X.frame (q.1, g q.2), fun j ↦ congrFun (congrArg Prod.fst hv) j,
        (congrArg Prod.snd hv).symm ▸ X.aligned (q.1, g q.2) hq.2⟩)
    (fun s j v hv ↦ by
      obtain ⟨x, hx, ex⟩ := X.star.exists_level (g s) j v hv
      exact ⟨x, ⟨⟨rfl, by simpa [foldTimes, spanFold] using hx⟩, ex⟩, fun y hy ↦
        X.star.unique (g s) j v hv y (by simpa [foldTimes, spanFold] using hy.1.2) x hx hy.2 ex⟩)
    fun s j v hv x hx ex ↦
      X.star.rise (g s) j v hv x (by simpa [foldTimes, spanFold] using hx.2) ex

/-- Data which agree along two simplices of parameters give the same family. -/
theorem family_congr [T2Space P'] (X' : BirthData P' k m ε)
    (g' : C(Canon.TopologicalSimplex a.len, P')) (ho : X.colour = X'.colour)
    (hI : X.grid.grid g = X'.grid.grid g')
    (hμ : ∀ x s, X'.profile (x, g' s) = X.profile (x, g s))
    (hF : ∀ u s, foldTimes ε X.profile (u, g s) ∈ X.grid.span (g s) →
      X'.frame (u, g' s) = X.frame (u, g s) ∧ X'.tag (u, g' s) = X.tag (u, g s)) :
    X.family g = X'.family g' :=
  X.model.labelled_congr X.continuousOn_tag g X'.model X'.continuousOn_tag g'
    (congrArg some ho) hI hμ hF

/-- The family of data read along a map is that along the composite. -/
theorem family_comap [T2Space P'] (φ : C(P', P))
    (g' : C(Canon.TopologicalSimplex a.len, P')) :
    (X.comap φ).family g' = X.family (φ.comp g') :=
  (X.comap φ).family_congr g' X (φ.comp g') rfl rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- Agreeing data have the same families. -/
theorem Agrees.family_eq {X X' : BirthData P k m ε} (h : X.Agrees X') : X.family g = X'.family g :=
  X.family_congr g X' g h.colour.symm (by rw [h.grid]) (fun x s ↦ h.profile x (g s))
    fun u s ↦ h.coords u (g s)

/-- Data agreeing with data read along a map give the families of the composites. -/
theorem Agrees.family_comap_eq [T2Space P'] {X' : BirthData P' k m ε} {φ : C(P', P)}
    (h : X'.Agrees (X.comap φ)) (g' : C(Canon.TopologicalSimplex a.len, P')) :
    X'.family g' = X.family (φ.comp g') :=
  (h.family_eq g').trans (X.family_comap φ g')

end BirthData

/-- Data over each simplex times the interval which give the same families on faces deform
simplices into labelled bordisms. -/
def Sweep.ofBirthData {ε : ℝ} {d : Local.Index 2} {K : SSet.{0}}
    (X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → BirthData
      (Canon.TopologicalSimplex L.unop.len × I) (fun i ↦ (d.2.unop i).len)
      (Bridge.toCanonGamma.obj d.1).card ε)
    (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L'.unop.len × I)),
        (X (K.map f x)).family (a := ⦋b⦌) w = (X x).family (a := ⦋b⦌)
          (((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)).comp w)) :
    Sweep K ((fieldBord labelType).obj d) :=
  Sweep.ofPatches (A := fun _ x ↦
      foldPatches (X x).grid (X x).profile ε (X x).frame (some (X x).colour))
    (D := fun _ x ↦ (X x).grid) (fun _ x _ ↦ (X x).tag) (fun _ x ↦ (X x).model.isPlaced)
    (fun _ x _ ↦ (X x).continuousOn_tag) hface

end CobordismLow.Sites
