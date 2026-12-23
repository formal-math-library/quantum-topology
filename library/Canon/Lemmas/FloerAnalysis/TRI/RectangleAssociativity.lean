/-
The parity of the ends of a space of rectangles of a class, counted by the two composites.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSingleBreak
import Canon.Lemmas.FloerAnalysis.TRI.VertexDisjoint

/-!
# Evenly many ends in a class of rectangles

The ends of the rectangles of a class of index zero are indexed by the pairs of triangles
of index zero and the discs of index one at the vertices of rectangles of index minus one that
splice to the class.  A disc is read with the vertex on top, half turned at the three incoming
vertices; a pair of the second kind is read after a turn.  Points that differ give configurations
that differ, so when each configuration forms an end and these account for all sequences without
limit, the points are evenly many (Ozsváth and Szabó, Theorem 8.16).

## Main definitions

* `FloerAnalysis.turnedUpperTriangle`: the upper triangle of a pair of the second kind, turned.
* `FloerAnalysis.MultiDiagram.EndSelection`: the classes whose configurations are counted.
* `FloerAnalysis.MultiDiagram.HasEndsOver`: the ends of the rectangles of a class for a selection.
* `FloerAnalysis.MultiDiagram.HasRectangleEnds`: the same for the counted classes.

## Main results

* `FloerAnalysis.MultiDiagram.natCast_card_ends_eq_zero`: the parity for a selection.
* `FloerAnalysis.MultiDiagram.natCast_card_associativityClass_eq_zero`: for the counted classes.
-/

open Set Filter Topology Complex HeegaardFloer
open scoped Manifold

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn)

/-- The upper triangle of a pair of the second kind, read in the turned rectangle. -/
def turnedUpperTriangle {X : Type*} [TopologicalSpace X]
    (U : C(Metric.closedBall (0 : ℂ) 1, X)) : C(Metric.closedBall (0 : ℂ) 1, X) :=
  U.comp (vertexShift.comp vertexShift)

/-- Turning determines the triangle. -/
theorem injective_turnedUpperTriangle {X : Type*} [TopologicalSpace X] :
    Function.Injective (turnedUpperTriangle (X := X)) := fun U U' h => by
  ext z
  obtain ⟨w, rfl⟩ := (surjective_vertexShift.comp surjective_vertexShift) z
  exact DFunLike.congr_fun h w

/-- A half turned translate is a translate the other way. -/
theorem halfTurn_translate_stripPointIn {X : Type*} [MetricSpace X] (τ : ℝ)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    Duality.halfTurn (translate τ u) (stripPointIn s t) =
      Duality.halfTurn u (stripPointIn s (t - τ)) := by
  rw [halfTurn_stripPointIn, halfTurn_stripPointIn, GLUB.translate_stripPointIn]
  ring_nf

/-- Half turned maps whose readings differ by a translation come from translates. -/
theorem isTranslate_of_halfTurn {X : Type*} [MetricSpace X]
    {u u' : C(Metric.closedBall (0 : ℂ) 1, X)} {r : ℝ}
    (h : ∀ s t, Duality.halfTurn u (stripPointIn s t) =
      Duality.halfTurn u' (stripPointIn s (t - r))) : IsTranslate u' u := by
  refine GLUB.eq_of_forall_stripPointIn (X := X) (u := translate r u') (v := u)
    (fun s t => ?_) ▸ GLUB.isTranslate_translate r u'
  have := h (unitInterval.symm s) (-t)
  rw [halfTurn_stripPointIn, halfTurn_stripPointIn, unitInterval.symm_symm, neg_neg] at this
  rw [GLUB.translate_stripPointIn, this]
  ring_nf

/-- Maps whose readings differ by a translation are translates. -/
theorem isTranslate_of_readings {X : Type*} [MetricSpace X]
    {u u' : C(Metric.closedBall (0 : ℂ) 1, X)} {r : ℝ}
    (h : ∀ s t, u (stripPointIn s t) = u' (stripPointIn s (t - r))) : IsTranslate u' u := by
  refine GLUB.eq_of_forall_stripPointIn (X := X) (u := translate (-r) u') (v := u)
    (fun s t => ?_) ▸ GLUB.isTranslate_translate (-r) u'
  rw [GLUB.translate_stripPointIn, h, sub_eq_add_neg]

/-- A point of a sum of products over one index is determined by its two parts. -/
theorem sigma_prod_ext {α : Type*} {B C : α → Type*} {a a' : α} {b : B a} {b' : B a'} {c : C a}
    {c' : C a'} (hb : (⟨a, b⟩ : Σ a, B a) = ⟨a', b'⟩) (hc : HEq c c') :
    (⟨a, b, c⟩ : Σ a, B a × C a) = ⟨a', b', c'⟩ := by
  cases hb
  cases hc
  rfl

/-- A translate of the disc of a configuration has finer neighbourhoods. -/
theorem exists_vertexEndSet_subset_of_shift {A X : Type*} [MetricSpace X]
    {ev : A → C(Metric.closedBall (0 : ℂ) 1, X)} {ℓ : A → ℝ} {m : Fin 4} {h₀ : ℝ} (hh₀ : 0 < h₀)
    {U D D' : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hnode : D (vertexPoint 2) = U (rectangleVertex h₀ m)) {r : ℝ}
    (h : ∀ s t, D' (stripPointIn s t) = D (stripPointIn s (t + r))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, vertexEndSet ev ℓ m h₀ U D' ε' ⊆ vertexEndSet ev ℓ m h₀ U D ε := by
  have h₂ := hasLimits_stripPointIn D
  rw [hnode] at h₂
  obtain ⟨ε', hε', hsub⟩ :=
    exists_isNearVertex_of_shift (hasLimits_rectangleReading U m hh₀) h₂ r hε
  refine ⟨min ε ε', lt_min hε hε', fun a ha => ⟨ha.1.trans_le (min_le_left _ _), hsub _ ?_⟩⟩
  have ha2 := ha.2.mono (lt_min hε hε') (min_le_right _ _)
  simpa only [h] using ha2

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n) {i j l o : Fin n}

/-- The discs up to translation in the classes that satisfy `Q`. -/
abbrev SelectedDiscs {a b : Fin n} (Q : ∀ p q : D.Generator a b, D.DiscClass p q → Prop)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (p q : D.Generator a b) : Type :=
  Σ φ : {φ // Q p q φ}, ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve a))
    (torus (range ∘ D.curve b)) p.1 q.1 φ.1)

/-- The triangles in the classes that satisfy `Q`. -/
abbrev SelectedTriangles (Q : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop)
    (K : D.FamilyOn) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) : Type :=
  Σ ψ : {ψ // Q x y v ψ}, D.ModuliPoints K x y v ψ.1

/-- The rectangles in the classes that satisfy `Q`. -/
abbrev SelectedRectangles
    (Q : ∀ x y z v, D.RectClass (i := i) (j := j) (l := l) (o := o) x y z v → Prop)
    (Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
    (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o) :
    Type :=
  Σ R : {R // Q x y z v R}, ↥(rectangleModuli Jr R.1)

/-- The configurations with a disc at the first vertex are determined by the orbit of the disc. -/
theorem discPoints_ext_of_start {J : D.PathOn} {x : D.Generator i j}
    {Q : ∀ p q : D.Generator i j, D.DiscClass p q → Prop} {p p' : Σ x', D.SelectedDiscs Q J x x'}
    {u u' : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 p.1.1 p.2.1.1)
    (hO : p.2.2.1 = {v | IsTranslate u v})
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 p'.1.1 p'.2.1.1)
    (hO' : p'.2.2.1 = {v | IsTranslate u' v}) (h : IsTranslate u u') : p = p' := by
  obtain ⟨x₁, ⟨φ, hφ⟩, O, hOm⟩ := p
  obtain ⟨x₂, ⟨φ', hφ'⟩, O', hOm'⟩ := p'
  have heq := (IsTranslate.setOf_eq h).symm
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq h
  obtain ⟨-, W, e, -⟩ := translate_mem_moduliSpace hu τ
  obtain ⟨-, W', e', -⟩ := hu'
  obtain rfl : x₁ = x₂ := Subtype.ext
    ((W.2.1 (vertexPoint 0) rfl).symm.trans (W'.2.1 (vertexPoint 0) rfl))
  obtain rfl : φ = φ' := e.symm.trans e'
  obtain rfl : O = O' := hO.trans (heq.trans hO'.symm)
  rfl

/-- The configurations with a disc at the last vertex are determined by the orbit of the disc. -/
theorem discPoints_ext_of_end {J : D.PathOn} {v : D.Generator i j}
    {Q : ∀ p q : D.Generator i j, D.DiscClass p q → Prop} {p p' : Σ v', D.SelectedDiscs Q J v' v}
    {u u' : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) p.1.1 v.1 p.2.1.1)
    (hO : p.2.2.1 = {w | IsTranslate u w})
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) p'.1.1 v.1 p'.2.1.1)
    (hO' : p'.2.2.1 = {w | IsTranslate u' w}) (h : IsTranslate u u') : p = p' := by
  obtain ⟨x₁, ⟨φ, hφ⟩, O, hOm⟩ := p
  obtain ⟨x₂, ⟨φ', hφ'⟩, O', hOm'⟩ := p'
  have heq := (IsTranslate.setOf_eq h).symm
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq h
  obtain ⟨-, W, e, -⟩ := translate_mem_moduliSpace hu τ
  obtain ⟨-, W', e', -⟩ := hu'
  obtain rfl : x₁ = x₂ := Subtype.ext
    ((W.1 (vertexPoint 2) rfl).symm.trans (W'.1 (vertexPoint 2) rfl))
  obtain rfl : φ = φ' := e.symm.trans e'
  obtain rfl : O = O' := hO.trans (heq.trans hO'.symm)
  rfl

/-- A rectangle, whatever its vertices, is determined by its height and its map. -/
theorem rectanglePoints_injective (Q : ∀ x y z v, D.RectClass (i := i) (j := j) (l := l) (o := o)
      x y z v → Prop)
    (Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q) :
    Function.Injective fun q : Σ w : D.Generator i j × D.Generator j l × D.Generator l o ×
        D.Generator i o, D.SelectedRectangles Q Jr w.1 w.2.1 w.2.2.1 w.2.2.2 => q.2.2.1 := by
  rintro ⟨⟨x, y, z, v⟩, ⟨R, hR⟩, ⟨q, hq⟩⟩ ⟨⟨x', y', z', v'⟩, ⟨R', hR'⟩, ⟨q', hq'⟩⟩ (e : q = q')
  subst e
  obtain ⟨hh, hu, -, hc⟩ := id hq
  obtain ⟨hh', hu', hf', hc'⟩ := id hq'
  have hv := fun m => (apply_rectangleVertex hu m).symm.trans (apply_rectangleVertex hu' m)
  obtain rfl : x = x' := Subtype.ext (hv 0)
  obtain rfl : y = y' := Subtype.ext (hv 1)
  obtain rfl : z = z' := Subtype.ext (hv 2)
  obtain rfl : v = v' := Subtype.ext (hv 3)
  obtain rfl : R = R' := hc.symm.trans hc'
  rfl

/-- A triangle, whatever its vertices, is determined by its map. -/
theorem trianglePoints_injective (Q : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop)
    (K : D.FamilyOn) :
    Function.Injective fun q : Σ w : D.Generator i j × D.Generator j l × D.Generator i l,
        D.SelectedTriangles Q K w.1 w.2.1 w.2.2 => q.2.2.1 := by
  rintro ⟨⟨x, y, v⟩, ⟨ψ, hψ⟩, ⟨q, hq⟩⟩ ⟨⟨x', y', v'⟩, ⟨ψ', hψ'⟩, ⟨q', hq'⟩⟩ (e : q = q')
  subst e
  obtain ⟨W, hc, -⟩ := id hq
  obtain ⟨W', hc', -⟩ := id hq'
  obtain rfl : x = x' := Subtype.ext
    ((W.1 (vertexPoint 2) rfl).symm.trans (W'.1 (vertexPoint 2) rfl))
  obtain rfl : y = y' := Subtype.ext
    ((W.2.1 (vertexPoint 1) rfl).symm.trans (W'.2.1 (vertexPoint 1) rfl))
  obtain rfl : v = v' := Subtype.ext
    ((W.2.2.1 (vertexPoint 0) rfl).symm.trans (W'.2.2.1 (vertexPoint 0) rfl))
  obtain rfl : ψ = ψ' := hc.symm.trans hc'
  rfl

/-- The classes whose configurations are counted at the ends of the rectangles of a quadruple:
discs of index one at each of the four vertices, rectangles, and the two pairs of triangles. -/
structure EndSelection (i j l o : Fin n) where
  /-- The discs at the first vertex. -/
  disc₁ : ∀ p q : D.Generator i j, D.DiscClass p q → Prop
  /-- The discs at the second vertex. -/
  disc₂ : ∀ p q : D.Generator j l, D.DiscClass p q → Prop
  /-- The discs at the third vertex. -/
  disc₃ : ∀ p q : D.Generator l o, D.DiscClass p q → Prop
  /-- The discs at the last vertex. -/
  disc₄ : ∀ p q : D.Generator i o, D.DiscClass p q → Prop
  /-- The rectangles. -/
  rect : ∀ x y z v, D.RectClass (i := i) (j := j) (l := l) (o := o) x y z v → Prop
  /-- The first triangles of the pairs of the first kind. -/
  upper₁ : ∀ x y w, D.TriClass (i := i) (j := j) (l := l) x y w → Prop
  /-- The second triangles of the pairs of the first kind. -/
  upper₂ : ∀ w z v, D.TriClass (i := i) (j := l) (l := o) w z v → Prop
  /-- The first triangles of the pairs of the second kind. -/
  lower₁ : ∀ y z w, D.TriClass (i := j) (j := l) (l := o) y z w → Prop
  /-- The second triangles of the pairs of the second kind. -/
  lower₂ : ∀ x w v, D.TriClass (i := i) (j := j) (l := o) x w v → Prop
  /-- The discs at the first vertex have index one. -/
  index₁ : ∀ p q φ, disc₁ p q φ → IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1
  /-- The discs at the second vertex have index one. -/
  index₂ : ∀ p q φ, disc₂ p q φ → IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1
  /-- The discs at the third vertex have index one. -/
  index₃ : ∀ p q φ, disc₃ p q φ → IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1
  /-- The discs at the last vertex have index one. -/
  index₄ : ∀ p q φ, disc₄ p q φ → IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1

/-- The selection of the classes counted by the hat theory: without windings about the
basepoints, and rectangles counted for the levels. -/
abbrev countedSelection (Z : Finset D.Surface) (A : ∀ a b, D.Generator a b → ℚ) :
    D.EndSelection i j l o where
  disc₁ _ _ φ := IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
    IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1
  disc₂ _ _ φ := IsWFree (range ∘ D.curve j) (range ∘ D.curve l) D.w φ ∧
    IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1
  disc₃ _ _ φ := IsWFree (range ∘ D.curve l) (range ∘ D.curve o) D.w φ ∧
    IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1
  disc₄ _ _ φ := IsWFree (range ∘ D.curve i) (range ∘ D.curve o) D.w φ ∧
    IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1
  rect _ _ _ _ R := D.IsCountedRectangle Z A (-1) R
  upper₁ _ _ _ ψ := IsWFreeTriangle D.w ψ ∧
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧ True
  upper₂ _ _ _ ψ := IsWFreeTriangle D.w ψ ∧
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0 ∧ True
  lower₁ _ _ _ ψ := IsWFreeTriangle D.w ψ ∧
    IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0 ∧ True
  lower₂ _ _ _ ψ := IsWFreeTriangle D.w ψ ∧
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) ψ 0 ∧ True
  index₁ _ _ _ h := h.2
  index₂ _ _ _ h := h.2
  index₃ _ _ _ h := h.2
  index₄ _ _ _ h := h.2

/-- **The ends of the rectangles of the class `k`** of the family `Jr`, with the paths `J` at the
vertices and the four families `K₁, K₂, K₃, K₄` over triangles at the two degenerations, in the
metric of an embedding `e`, for a selection `S`: the space is a curve, the selected configurations
that splice to `k` form ends, and every sequence without limit has a subsequence that tends to one
of them. -/
structure HasEndsOver {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) 
    (S : D.EndSelection i j l o) (J : Fin n → Fin n → D.PathOn)
    (Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
    (K₁ K₂ K₃ K₄ : D.FamilyOn) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} (k : D.RectClass x y z v) : Prop where
  /-- The space is a curve. -/
  chart : ∀ a : ↥(rectangleModuli Jr k),
    ∃ Φ : OpenPartialHomeomorph ↥(rectangleModuli Jr k) ℝ, a ∈ Φ.source
  /-- A disc at the first vertex gives an end. -/
  first : ∀ x' (φ : D.DiscClass x x') (R : D.RectClass x' y z v),
    S.disc₁ x x' φ → S.rect _ _ _ _ R → spliceRectangleFirst φ R = k →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 x'.1 φ, ∀ q ∈ rectangleModuli Jr R,
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 0 q.1 q.2
      (Duality.halfTurn u))
  /-- A disc at the second vertex gives an end. -/
  second : ∀ y' (φ : D.DiscClass y y') (R : D.RectClass x y' z v),
    S.disc₂ y y' φ → S.rect _ _ _ _ R → spliceRectangleSecond φ R = k →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) y.1 y'.1 φ, ∀ q ∈ rectangleModuli Jr R,
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 1 q.1 q.2
      (Duality.halfTurn u))
  /-- A disc at the third vertex gives an end. -/
  third : ∀ z' (φ : D.DiscClass z z') (R : D.RectClass x y z' v),
    S.disc₃ z z' φ → S.rect _ _ _ _ R → spliceRectangleThird φ R = k →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) z.1 z'.1 φ, ∀ q ∈ rectangleModuli Jr R,
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 2 q.1 q.2
      (Duality.halfTurn u))
  /-- A disc at the last vertex gives an end. -/
  last : ∀ v' (φ : D.DiscClass v' v) (R : D.RectClass x y z v'),
    S.disc₄ v' v φ → S.rect _ _ _ _ R → spliceRectangleLast R φ = k →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve o)) v'.1 v.1 φ, ∀ q ∈ rectangleModuli Jr R,
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 3 q.1 q.2
      u)
  /-- A pair of the first kind gives an end at large heights. -/
  upper : ∀ w (ψ : D.TriClass x y w) (ψ' : D.TriClass w z v), S.upper₁ x y w ψ →
    S.upper₂ w z v ψ' →
    spliceFirstPair ψ ψ' = k →
    ∀ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ ψ, ∀ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ ψ',
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsGluedEnd (neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U U')
  /-- A pair of the second kind gives an end at small heights. -/
  lower : ∀ w (ψ : D.TriClass y z w) (ψ' : D.TriClass x w v), S.lower₁ y z w ψ →
    S.lower₂ x w v ψ' →
    spliceSecondPair ψ ψ' = k →
    ∀ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ ψ, ∀ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ ψ',
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsGluedEnd (lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U
      (turnedUpperTriangle U'))
  /-- Every sequence without limit has a subsequence that tends to a configuration. -/
  breaking : ∀ w : ℕ → ↥(rectangleModuli Jr k),
    (∃ p, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (w ∘ s) atTop (𝓝 p)) ∨
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    ∃ s : ℕ → ℕ, StrictMono s ∧
    ((∃ (x' : D.Generator i j) (φ : D.DiscClass x x') (R : D.RectClass x' y z v),
      S.disc₁ x x' φ ∧ S.rect _ _ _ _ R ∧ spliceRectangleFirst φ R = k ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 x'.1 φ, ∃ q ∈ rectangleModuli Jr R,
      ∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) 0 q.1 q.2 (Duality.halfTurn u) ε) ∨
    (∃ (y' : D.Generator j l) (φ : D.DiscClass y y') (R : D.RectClass x y' z v),
      S.disc₂ y y' φ ∧ S.rect _ _ _ _ R ∧ spliceRectangleSecond φ R = k ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) y.1 y'.1 φ, ∃ q ∈ rectangleModuli Jr R,
      ∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) 1 q.1 q.2 (Duality.halfTurn u) ε) ∨
    (∃ (z' : D.Generator l o) (φ : D.DiscClass z z') (R : D.RectClass x y z' v),
      S.disc₃ z z' φ ∧ S.rect _ _ _ _ R ∧ spliceRectangleThird φ R = k ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) z.1 z'.1 φ, ∃ q ∈ rectangleModuli Jr R,
      ∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) 2 q.1 q.2 (Duality.halfTurn u) ε) ∨
    (∃ (v' : D.Generator i o) (φ : D.DiscClass v' v) (R : D.RectClass x y z v'),
      S.disc₄ v' v φ ∧ S.rect _ _ _ _ R ∧ spliceRectangleLast R φ = k ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve o)) v'.1 v.1 φ, ∃ q ∈ rectangleModuli Jr R,
      ∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) 3 q.1 q.2 u ε) ∨
    (∃ (p : D.Generator i l) (ψ : D.TriClass x y p) (ψ' : D.TriClass p z v),
      S.upper₁ x y p ψ ∧ S.upper₂ p z v ψ' ∧
      spliceFirstPair ψ ψ' = k ∧ ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ ψ,
      ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ ψ', ∀ ε > 0, ∀ᶠ N in atTop,
        w (s N) ∈ neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U U' ε) ∨
    ∃ (p : D.Generator j o) (ψ : D.TriClass y z p) (ψ' : D.TriClass x p v),
      S.lower₁ y z p ψ ∧ S.lower₂ x p v ψ' ∧
      spliceSecondPair ψ ψ' = k ∧ ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ ψ,
      ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ ψ', ∀ ε > 0, ∀ᶠ N in atTop,
        w (s N) ∈ lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U
          (turnedUpperTriangle U') ε)

/-- The ends of the rectangles of a class for the counted classes. -/
abbrev HasRectangleEnds {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) (Z : Finset D.Surface)
    (A : ∀ a b, D.Generator a b → ℚ) (J : Fin n → Fin n → D.PathOn)
    (Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
    (K₁ K₂ K₃ K₄ : D.FamilyOn) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} (k : D.RectClass x y z v) : Prop :=
  D.HasEndsOver he (D.countedSelection Z A) J Jr K₁ K₂ K₃ K₄ k

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} {he : IsEmbedding e} {S : D.EndSelection i j l o}
  {Z : Finset D.Surface} {A : ∀ a b, D.Generator a b → ℚ} {J : Fin n → Fin n → D.PathOn}
  {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
  {K₁ K₂ K₃ K₄ : D.FamilyOn} {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
  {v : D.Generator i o} {k : D.RectClass x y z v}

/-- A map of a disc of index one is not constant. -/
theorem exists_ne_of_index_one {a b : Fin n} (hab : a ≠ b) {p p' : D.Generator a b}
    {φ : D.DiscClass p p'} (hφ : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ 1)
    {J : D.PathOn} {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 p'.1 φ) : ∃ c c', u c ≠ u c' := by
  obtain ⟨-, h, hc, -⟩ := hu
  exact GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve a) (D.isCurveFamily_curve b)
    (D.pair a b hab).crosses p.2 hφ one_ne_zero h hc

/-- **Evenly many ends in a class.**  If the rectangles of the class `k` have ends as above and
the selected points counted by the ends are finitely many, the six kinds of configurations that
splice to `k` are evenly many in all. -/
theorem natCast_card_ends_eq_zero (hij : i < j) (hjl : j < l) (hlo : l < o)
    (h : D.HasEndsOver he S J Jr K₁ K₂ K₃ K₄ k)
    [Finite {t : Σ p : D.Generator i l,
      D.SelectedTriangles S.upper₁ K₁ x y p × D.SelectedTriangles S.upper₂ K₂ p z v //
      spliceFirstPair t.2.1.1.1 t.2.2.1.1 = k}]
    [Finite {t : Σ p : D.Generator j o,
      D.SelectedTriangles S.lower₁ K₃ y z p × D.SelectedTriangles S.lower₂ K₄ x p v //
      spliceSecondPair t.2.1.1.1 t.2.2.1.1 = k}]
    [Finite {t : Σ x' : D.Generator i j,
      D.SelectedDiscs S.disc₁ (J i j) x x' × D.SelectedRectangles S.rect Jr x' y z v //
      spliceRectangleFirst t.2.1.1.1 t.2.2.1.1 = k}]
    [Finite {t : Σ y' : D.Generator j l,
      D.SelectedDiscs S.disc₂ (J j l) y y' × D.SelectedRectangles S.rect Jr x y' z v //
      spliceRectangleSecond t.2.1.1.1 t.2.2.1.1 = k}]
    [Finite {t : Σ z' : D.Generator l o,
      D.SelectedDiscs S.disc₃ (J l o) z z' × D.SelectedRectangles S.rect Jr x y z' v //
      spliceRectangleThird t.2.1.1.1 t.2.2.1.1 = k}]
    [Finite {t : Σ v' : D.Generator i o,
      D.SelectedRectangles S.rect Jr x y z v' × D.SelectedDiscs S.disc₄ (J i o) v' v //
      spliceRectangleLast t.2.1.1.1 t.2.2.1.1 = k}] :
    (Nat.card {t : Σ p : D.Generator i l,
        D.SelectedTriangles S.upper₁ K₁ x y p × D.SelectedTriangles S.upper₂ K₂ p z v //
        spliceFirstPair t.2.1.1.1 t.2.2.1.1 = k} : ZMod 2) +
      (Nat.card {t : Σ p : D.Generator j o,
        D.SelectedTriangles S.lower₁ K₃ y z p × D.SelectedTriangles S.lower₂ K₄ x p v //
        spliceSecondPair t.2.1.1.1 t.2.2.1.1 = k} : ZMod 2) +
      (Nat.card {t : Σ x' : D.Generator i j,
        D.SelectedDiscs S.disc₁ (J i j) x x' × D.SelectedRectangles S.rect Jr x' y z v //
        spliceRectangleFirst t.2.1.1.1 t.2.2.1.1 = k} : ZMod 2) +
      (Nat.card {t : Σ y' : D.Generator j l,
        D.SelectedDiscs S.disc₂ (J j l) y y' × D.SelectedRectangles S.rect Jr x y' z v //
        spliceRectangleSecond t.2.1.1.1 t.2.2.1.1 = k} : ZMod 2) +
      (Nat.card {t : Σ z' : D.Generator l o,
        D.SelectedDiscs S.disc₃ (J l o) z z' × D.SelectedRectangles S.rect Jr x y z' v //
        spliceRectangleThird t.2.1.1.1 t.2.2.1.1 = k} : ZMod 2) +
      (Nat.card {t : Σ v' : D.Generator i o,
        D.SelectedRectangles S.rect Jr x y z v' × D.SelectedDiscs S.disc₄ (J i o) v' v //
        spliceRectangleLast t.2.1.1.1 t.2.2.1.1 = k} : ZMod 2) = 0 := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have hil : i < l := hij.trans hjl
  have hio : i < o := hil.trans hlo
  have hjo : j < o := hjl.trans hlo
  have : Finite (D.Generator i j) := (D.pair i j hij.ne).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl.ne).finite_generator
  have : Finite (D.Generator l o) := (D.pair l o hlo.ne).finite_generator
  have : Finite (D.Generator i o) := (D.pair i o hio.ne).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil.ne).finite_generator
  have : Finite (D.Generator j o) := (D.pair j o hjo.ne).finite_generator
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let P := {t : Σ p : D.Generator i l,
      D.SelectedTriangles S.upper₁ K₁ x y p × D.SelectedTriangles S.upper₂ K₂ p z v //
      spliceFirstPair t.2.1.1.1 t.2.2.1.1 = k}
  let P' := {t : Σ p : D.Generator j o,
      D.SelectedTriangles S.lower₁ K₃ y z p × D.SelectedTriangles S.lower₂ K₄ x p v //
      spliceSecondPair t.2.1.1.1 t.2.2.1.1 = k}
  let A₀ := {t : Σ x' : D.Generator i j,
      D.SelectedDiscs S.disc₁ (J i j) x x' × D.SelectedRectangles S.rect Jr x' y z v //
      spliceRectangleFirst t.2.1.1.1 t.2.2.1.1 = k}
  let A₁ := {t : Σ y' : D.Generator j l,
      D.SelectedDiscs S.disc₂ (J j l) y y' × D.SelectedRectangles S.rect Jr x y' z v //
      spliceRectangleSecond t.2.1.1.1 t.2.2.1.1 = k}
  let A₂ := {t : Σ z' : D.Generator l o,
      D.SelectedDiscs S.disc₃ (J l o) z z' × D.SelectedRectangles S.rect Jr x y z' v //
      spliceRectangleThird t.2.1.1.1 t.2.2.1.1 = k}
  let A₃ := {t : Σ v' : D.Generator i o,
      D.SelectedRectangles S.rect Jr x y z v' × D.SelectedDiscs S.disc₄ (J i o) v' v //
      spliceRectangleLast t.2.1.1.1 t.2.2.1.1 = k}
  -- the representatives of the discs
  have r₀ := fun t : A₀ => t.1.2.1.2.2
  have r₁ := fun t : A₁ => t.1.2.1.2.2
  have r₂ := fun t : A₂ => t.1.2.1.2.2
  have r₃ := fun t : A₃ => t.1.2.2.2.2
  choose u₀ hu₀ hO₀ using r₀
  choose u₁ hu₁ hO₁ using r₁
  choose u₂ hu₂ hO₂ using r₂
  choose u₃ hu₃ hO₃ using r₃
  let ι := ((A₀ ⊕ A₁) ⊕ A₂) ⊕ A₃
  let m : ι → Fin 4 :=
    Sum.elim (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 2) fun _ => 3
  let rect : ι → ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim (Sum.elim (Sum.elim (fun t => t.1.2.2.2.1) fun t => t.1.2.2.2.1) fun t => t.1.2.2.2.1)
      fun t => t.1.2.1.2.1
  let disc : ι → C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim (Sum.elim (Sum.elim (fun t => Duality.halfTurn (u₀ t))
      fun t => Duality.halfTurn (u₁ t)) fun t => Duality.halfTurn (u₂ t)) fun t => u₃ t
  have hh₀ : ∀ c, 0 < (rect c).1 := by
    rintro (((t | t) | t) | t)
    exacts [t.1.2.2.2.2.1, t.1.2.2.2.2.1, t.1.2.2.2.2.1, t.1.2.1.2.2.1]
  -- the values of the rectangles at their vertices
  have hval : ∀ {a b c d} {R : D.RectClass (i := i) (j := j) (l := l) (o := o) a b c d} {q},
      q ∈ rectangleModuli Jr R → ∀ μ : Fin 4,
        q.2 (rectangleVertex q.1 μ) = ![a.1, b.1, c.1, d.1] μ :=
    fun ⟨_, hu, _⟩ μ => apply_rectangleVertex hu μ
  have hturn : ∀ (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      Duality.halfTurn u (vertexPoint 2) = u (vertexPoint 0) ∧
        Duality.halfTurn u (vertexPoint 0) = u (vertexPoint 2) := fun u =>
    ⟨congrArg u (Subtype.ext (by simp [vertexPoint, Duality.negDisk])),
      congrArg u (Subtype.ext (by simp [vertexPoint, Duality.negDisk]))⟩
  -- consecutive vertices of a rectangle differ
  have hne : ∀ c : ι, (rect c).2 (rectangleVertex (rect c).1 (m c)) ≠
      (rect c).2 (rectangleVertex (rect c).1 (m c + 1)) := by
    rintro (((t | t) | t) | t)
    · simp only [rect, m, Sum.elim_inl, hval t.1.2.2.2.2]
      exact fun e => D.notMem_torus_of_mem hij.ne hjl.ne hil.ne (t.1.1.2.1) t.1.1.2.2
        (show t.1.1.1 ∈ torus (range ∘ D.curve l) by
          rw [show t.1.1.1 = y.1 from e]; exact y.2.2)
    · simp only [rect, m, Sum.elim_inl, Sum.elim_inr, hval t.1.2.2.2.2]
      exact fun e => D.notMem_torus_of_mem hjl.ne hlo.ne hjo.ne (t.1.1.2.1) t.1.1.2.2
        (show t.1.1.1 ∈ torus (range ∘ D.curve o) by
          rw [show t.1.1.1 = z.1 from e]; exact z.2.2)
    · simp only [rect, m, Sum.elim_inl, Sum.elim_inr, hval t.1.2.2.2.2]
      exact fun e => D.notMem_torus_of_mem hlo.ne hio.ne' hil.ne' (t.1.1.2.1) t.1.1.2.2
        (show t.1.1.1 ∈ torus (range ∘ D.curve i) by
          rw [show t.1.1.1 = v.1 from e]; exact v.2.1)
    · simp only [rect, m, Sum.elim_inr, hval t.1.2.1.2.2]
      exact fun e => D.notMem_torus_of_mem hij.ne hjo.ne hio.ne x.2.1 x.2.2
        (show x.1 ∈ torus (range ∘ D.curve o) by
          rw [← show t.1.1.1 = x.1 from e]; exact t.1.1.2.2)
  have hU : ∀ c, ∃ s t, (rect c).2 (rectangleReading (m c) (rect c).1 s t) ≠
      (rect c).2 (rectangleVertex (rect c).1 (m c + 1)) := fun c => by
    refine GLUB.exists_stripCurve_ne (e := id) Function.injective_id
      (u := (rect c).2.comp (vertexTurn (m c) (rect c).1)) ⟨vertexPoint 0, vertexPoint 2, ?_⟩ _
    simp only [ContinuousMap.comp_apply]
    rw [vertexTurn_I _ (hh₀ c) (by simp [vertexPoint]),
      vertexTurn_negI _ (hh₀ c) (by simp [vertexPoint])]
    exact hne c
  have hnode : ∀ c, disc c (vertexPoint 2) = (rect c).2 (rectangleVertex (rect c).1 (m c)) := by
    rintro (((t | t) | t) | t)
    · obtain ⟨-, hW, -⟩ := hu₀ t
      exact ((hturn _).1.trans (hW.2.1 _ rfl)).trans (hval t.1.2.2.2.2 0).symm
    · obtain ⟨-, hW, -⟩ := hu₁ t
      exact ((hturn _).1.trans (hW.2.1 _ rfl)).trans (hval t.1.2.2.2.2 1).symm
    · obtain ⟨-, hW, -⟩ := hu₂ t
      exact ((hturn _).1.trans (hW.2.1 _ rfl)).trans (hval t.1.2.2.2.2 2).symm
    · obtain ⟨-, hW, -⟩ := hu₃ t
      exact (hW.1 _ rfl).trans (hval t.1.2.1.2.2 3).symm
  have hlast : ∀ c, disc c (vertexPoint 0) = ![x.1, y.1, z.1, v.1] (m c) := by
    rintro (((t | t) | t) | t)
    · obtain ⟨-, hW, -⟩ := hu₀ t
      exact (hturn _).2.trans (hW.1 _ rfl)
    · obtain ⟨-, hW, -⟩ := hu₁ t
      exact (hturn _).2.trans (hW.1 _ rfl)
    · obtain ⟨-, hW, -⟩ := hu₂ t
      exact (hturn _).2.trans (hW.1 _ rfl)
    · obtain ⟨-, hW, -⟩ := hu₃ t
      exact hW.2.1 _ rfl
  have hfirst : ∀ c, (rect c).2 (rectangleVertex (rect c).1 (m c + 1)) =
      ![y.1, z.1, v.1, x.1] (m c) := by
    rintro (((t | t) | t) | t)
    exacts [hval t.1.2.2.2.2 1, hval t.1.2.2.2.2 2, hval t.1.2.2.2.2 3, hval t.1.2.1.2.2 0]
  have hD : ∀ c, ∃ q q', disc c q ≠ disc c q' := by
    have hback : ∀ {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
        (∃ q q', u q ≠ u q') → ∃ q q', Duality.halfTurn u q ≠ Duality.halfTurn u q' := by
      rintro u ⟨q, q', hq⟩
      refine ⟨Duality.negDisk q, Duality.negDisk q', fun e => hq ?_⟩
      have := Duality.halfTurn_halfTurn u
      rw [← this]
      exact e
    rintro (((t | t) | t) | t)
    exacts [hback (D.exists_ne_of_index_one hij.ne (S.index₁ _ _ _ t.1.2.1.1.2) (hu₀ t)),
      hback (D.exists_ne_of_index_one hjl.ne (S.index₂ _ _ _ t.1.2.1.1.2) (hu₁ t)),
      hback (D.exists_ne_of_index_one hlo.ne (S.index₃ _ _ _ t.1.2.1.1.2) (hu₂ t)),
      D.exists_ne_of_index_one hio.ne (S.index₄ _ _ _ t.1.2.2.1.2) (hu₃ t)]
  have hinj : ∀ c c', m c = m c' → (rect c).1 = (rect c').1 → (rect c).2 = (rect c').2 →
      (∃ r : ℝ, ∀ s t, disc c (stripPointIn s t) = disc c' (stripPointIn s (t - r))) → c = c' := by
    rintro (((t | t) | t) | t) (((t' | t') | t') | t') hm h₁ h₂ ⟨r, hr⟩ <;>
      first
        | (exfalso; revert hm; simp [m]; done)
        | skip
    · refine congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Subtype.ext ?_)
      have hp := D.discPoints_ext_of_start (p := ⟨t'.1.1, t'.1.2.1⟩) (p' := ⟨t.1.1, t.1.2.1⟩)
        (hu₀ t') (hO₀ t') (hu₀ t) (hO₀ t) (isTranslate_of_halfTurn hr)
      have hq := D.rectanglePoints_injective S.rect Jr
        (a₁ := ⟨⟨t.1.1, y, z, v⟩, t.1.2.2⟩) (a₂ := ⟨⟨t'.1.1, y, z, v⟩, t'.1.2.2⟩) (Prod.ext h₁ h₂)
      exact sigma_prod_ext hp.symm (Sigma.mk.inj hq).2
    · refine congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Subtype.ext ?_)
      have hp := D.discPoints_ext_of_start (p := ⟨t'.1.1, t'.1.2.1⟩) (p' := ⟨t.1.1, t.1.2.1⟩)
        (hu₁ t') (hO₁ t') (hu₁ t) (hO₁ t) (isTranslate_of_halfTurn hr)
      have hq := D.rectanglePoints_injective S.rect Jr
        (a₁ := ⟨⟨x, t.1.1, z, v⟩, t.1.2.2⟩) (a₂ := ⟨⟨x, t'.1.1, z, v⟩, t'.1.2.2⟩) (Prod.ext h₁ h₂)
      exact sigma_prod_ext hp.symm (Sigma.mk.inj hq).2
    · refine congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext ?_)
      have hp := D.discPoints_ext_of_start (p := ⟨t'.1.1, t'.1.2.1⟩) (p' := ⟨t.1.1, t.1.2.1⟩)
        (hu₂ t') (hO₂ t') (hu₂ t) (hO₂ t) (isTranslate_of_halfTurn hr)
      have hq := D.rectanglePoints_injective S.rect Jr
        (a₁ := ⟨⟨x, y, t.1.1, v⟩, t.1.2.2⟩) (a₂ := ⟨⟨x, y, t'.1.1, v⟩, t'.1.2.2⟩) (Prod.ext h₁ h₂)
      exact sigma_prod_ext hp.symm (Sigma.mk.inj hq).2
    · refine congrArg Sum.inr (Subtype.ext ?_)
      have hp := D.discPoints_ext_of_end (p := ⟨t'.1.1, t'.1.2.2⟩) (p' := ⟨t.1.1, t.1.2.2⟩)
        (hu₃ t') (hO₃ t') (hu₃ t) (hO₃ t) (isTranslate_of_readings hr)
      have hq := D.rectanglePoints_injective S.rect Jr
        (a₁ := ⟨⟨x, y, z, t.1.1⟩, t.1.2.1⟩) (a₂ := ⟨⟨x, y, z, t'.1.1⟩, t'.1.2.1⟩) (Prod.ext h₁ h₂)
      have hb : (⟨t.1.1, t.1.2.1⟩ : Σ v', D.SelectedRectangles S.rect Jr x y z v') =
          ⟨t'.1.1, t'.1.2.1⟩ := Sigma.ext (congrArg Sigma.fst hp.symm :) (Sigma.mk.inj hq).2
      exact sigma_prod_ext hb (Sigma.mk.inj hp.symm).2
  -- the pairs are determined by their triangles
  have hV : Function.Injective fun q : P => (q.1.2.1.2.1, q.1.2.2.2.1) := by
    rintro ⟨⟨p, T, T'⟩, hk⟩ ⟨⟨p', V, V'⟩, hk'⟩ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have e₁ := D.trianglePoints_injective S.upper₁ K₁
      (a₁ := ⟨⟨x, y, p⟩, T⟩) (a₂ := ⟨⟨x, y, p'⟩, V⟩) h₁
    have e₂ := D.trianglePoints_injective S.upper₂ K₂
      (a₁ := ⟨⟨p, z, v⟩, T'⟩) (a₂ := ⟨⟨p', z, v⟩, V'⟩) h₂
    cases e₁
    cases e₂
    rfl
  have hW : Function.Injective fun q : P' =>
      (q.1.2.1.2.1, turnedUpperTriangle q.1.2.2.2.1) := by
    rintro ⟨⟨p, T, T'⟩, hk⟩ ⟨⟨p', V, V'⟩, hk'⟩ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have e₁ := D.trianglePoints_injective S.lower₁ K₃
      (a₁ := ⟨⟨y, z, p⟩, T⟩) (a₂ := ⟨⟨y, z, p'⟩, V⟩) h₁
    have e₂ := D.trianglePoints_injective S.lower₂ K₄
      (a₁ := ⟨⟨x, p, v⟩, T'⟩) (a₂ := ⟨⟨x, p', v⟩, V'⟩)
      (injective_turnedUpperTriangle h₂)
    cases e₁
    cases e₂
    rfl
  have key := natCast_card_rectangle_ends_eq_zero (A := ↥(rectangleModuli Jr k))
    (ev := fun a => a.1.2) (ℓ := fun a => a.1.1) h.chart height_pos_of_mem
    (ι := ι) (κ := P) (κ' := P') (m := m) (h₀ := fun c => (rect c).1) hh₀
    (U := fun c => (rect c).2) (D := disc)
    (V₁ := fun q => q.1.2.1.2.1) (V₂ := fun q => q.1.2.2.2.1)
    (W₁ := fun q => q.1.2.1.2.1) (W₂ := fun q => turnedUpperTriangle q.1.2.2.2.1)
    hnode (fun c c' hm => (hfirst c).trans (hm ▸ (hfirst c').symm))
    (fun c c' hm => (hlast c).trans (hm ▸ (hlast c').symm)) hU hD hinj hV hW ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ key
    simp only [ι, Nat.card_sum, Nat.cast_add]
    change (Nat.card P : ZMod 2) + Nat.card P' + Nat.card A₀ + Nat.card A₁ + Nat.card A₂ +
      Nat.card A₃ = _
    abel
  · rintro (((t | t) | t) | t)
    exacts [h.first _ _ _ t.1.2.1.1.2 t.1.2.2.1.2 t.2 _ (hu₀ t) _ t.1.2.2.2.2,
      h.second _ _ _ t.1.2.1.1.2 t.1.2.2.1.2 t.2 _ (hu₁ t) _ t.1.2.2.2.2,
      h.third _ _ _ t.1.2.1.1.2 t.1.2.2.1.2 t.2 _ (hu₂ t) _ t.1.2.2.2.2,
      h.last _ _ _ t.1.2.2.1.2 t.1.2.1.1.2 t.2 _ (hu₃ t) _ t.1.2.1.2.2]
  · rintro ⟨⟨p, T, T'⟩, hk⟩
    exact h.upper p _ _ T.1.2 T'.1.2 hk _ T.2.2 _ T'.2.2
  · rintro ⟨⟨p, T, T'⟩, hk⟩
    exact h.lower p _ _ T.1.2 T'.1.2 hk _ T.2.2 _ T'.2.2
  intro w
  rcases h.breaking w with hl | ⟨s, hs, hb⟩
  · exact Or.inl hl
  -- a subsequence near a translate of a chosen disc is near the chosen configuration
  have hshift : ∀ (c : ι) {D' : C(Metric.closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d)} {r : ℝ},
      (∀ a b, D' (stripPointIn a b) = disc c (stripPointIn a (b + r))) →
      (∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) (m c) (rect c).1 (rect c).2 D' ε) →
      ∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) (m c) (rect c).1 (rect c).2 (disc c) ε := by
    intro c D' r hD' he' ε hε
    obtain ⟨ε', hε', hsub⟩ := exists_vertexEndSet_subset_of_shift (hh₀ c) (hnode c) hD' hε
    exact (he' ε' hε').mono fun N hN => hsub hN
  right
  rcases hb with ⟨x', φ, R, hw, hR, hk, u, hu, q, hq, hev⟩ |
      ⟨y', φ, R, hw, hR, hk, u, hu, q, hq, hev⟩ |
      ⟨z', φ, R, hw, hR, hk, u, hu, q, hq, hev⟩ |
      ⟨v', φ, R, hw, hR, hk, u, hu, q, hq, hev⟩ |
      ⟨p, ψ, ψ', hw, hw', hk, U, hU, U', hU', hev⟩ |
      ⟨p, ψ, ψ', hw, hw', hk, U, hU, U', hU', hev⟩
  · let t : A₀ := ⟨⟨x', ⟨⟨φ, hw⟩, ⟨_, u, hu, rfl⟩⟩, ⟨⟨R, hR⟩, ⟨q, hq⟩⟩⟩, hk⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show IsTranslate (u₀ t) u from (Set.ext_iff.1 (hO₀ t) u).1 (IsTranslate.refl u))
    exact Or.inl ⟨.inl (.inl (.inl t)), s, hs, hshift (.inl (.inl (.inl t)))
      (D' := Duality.halfTurn u)
      (r := -τ)
      (fun a b => (congrArg (fun U => Duality.halfTurn U (stripPointIn a b)) hτ.symm).trans
        ((halfTurn_translate_stripPointIn τ _ a b).trans (by rw [sub_eq_add_neg]; rfl))) hev⟩
  · let t : A₁ := ⟨⟨y', ⟨⟨φ, hw⟩, ⟨_, u, hu, rfl⟩⟩, ⟨⟨R, hR⟩, ⟨q, hq⟩⟩⟩, hk⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show IsTranslate (u₁ t) u from (Set.ext_iff.1 (hO₁ t) u).1 (IsTranslate.refl u))
    exact Or.inl ⟨.inl (.inl (.inr t)), s, hs, hshift (.inl (.inl (.inr t)))
      (D' := Duality.halfTurn u)
      (r := -τ)
      (fun a b => (congrArg (fun U => Duality.halfTurn U (stripPointIn a b)) hτ.symm).trans
        ((halfTurn_translate_stripPointIn τ _ a b).trans (by rw [sub_eq_add_neg]; rfl))) hev⟩
  · let t : A₂ := ⟨⟨z', ⟨⟨φ, hw⟩, ⟨_, u, hu, rfl⟩⟩, ⟨⟨R, hR⟩, ⟨q, hq⟩⟩⟩, hk⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show IsTranslate (u₂ t) u from (Set.ext_iff.1 (hO₂ t) u).1 (IsTranslate.refl u))
    exact Or.inl ⟨.inl (.inr t), s, hs, hshift (.inl (.inr t)) (D' := Duality.halfTurn u)
      (r := -τ)
      (fun a b => (congrArg (fun U => Duality.halfTurn U (stripPointIn a b)) hτ.symm).trans
        ((halfTurn_translate_stripPointIn τ _ a b).trans (by rw [sub_eq_add_neg]; rfl))) hev⟩
  · let t : A₃ := ⟨⟨v', ⟨⟨R, hR⟩, ⟨q, hq⟩⟩, ⟨⟨φ, hw⟩, ⟨_, u, hu, rfl⟩⟩⟩, hk⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show IsTranslate (u₃ t) u from (Set.ext_iff.1 (hO₃ t) u).1 (IsTranslate.refl u))
    exact Or.inl ⟨.inr t, s, hs, hshift (.inr t) (D' := u) (r := τ)
      (fun a b => (congrArg (fun U => U (stripPointIn a b)) hτ.symm).trans
        (GLUB.translate_stripPointIn τ _ a b)) hev⟩
  · exact Or.inr (Or.inl ⟨⟨⟨p, ⟨⟨ψ, hw⟩, U, hU⟩, ⟨⟨ψ', hw'⟩, U', hU'⟩⟩,
      hk⟩, s, hs, hev⟩)
  · exact Or.inr (Or.inr ⟨⟨⟨p, ⟨⟨ψ, hw⟩, U, hU⟩, ⟨⟨ψ', hw'⟩, U', hU'⟩⟩,
      hk⟩, s, hs, hev⟩)

/-- **Evenly many ends in a counted class.**  If the rectangles of the class `k` have ends as
above and the points counted by the ends are finitely many, the configurations that splice to `k`
are evenly many. -/
theorem natCast_card_associativityClass_eq_zero (hij : i < j) (hjl : j < l) (hlo : l < o)
    (h : D.HasRectangleEnds he Z A J Jr K₁ K₂ K₃ K₄ k)
    [∀ a b : D.Generator i j, Finite (D.DiscPoints (J i j) a b)]
    [∀ a b : D.Generator j l, Finite (D.DiscPoints (J j l) a b)]
    [∀ a b : D.Generator l o, Finite (D.DiscPoints (J l o) a b)]
    [∀ a b : D.Generator i o, Finite (D.DiscPoints (J i o) a b)]
    [∀ a b c, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K₁)
      (i := i) (j := j) (l := l) a b c)]
    [∀ a b c, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K₂)
      (i := i) (j := l) (l := o) a b c)]
    [∀ a b c, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K₃)
      (i := j) (j := l) (l := o) a b c)]
    [∀ a b c, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K₄)
      (i := i) (j := j) (l := o) a b c)]
    [∀ a b c d, Finite (D.RectanglePoints Z A (-1) (fun _ _ _ _ R => ↥(rectangleModuli Jr R))
      (i := i) (j := j) (l := l) (o := o) a b c d)] :
    (Nat.card {t // D.associativityClass Z A (J i j) (J j l) (J l o) (J i o) (D.ModuliPoints K₁)
      (D.ModuliPoints K₂) (D.ModuliPoints K₃) (D.ModuliPoints K₄)
      (fun _ _ _ _ R => ↥(rectangleModuli Jr R)) t = k} : ZMod 2) = 0 := by
  have : Finite (D.Generator i j) := (D.pair i j hij.ne).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl.ne).finite_generator
  have : Finite (D.Generator l o) := (D.pair l o hlo.ne).finite_generator
  have : Finite (D.Generator i o) := (D.pair i o ((hij.trans hjl).trans hlo).ne).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l (hij.trans hjl).ne).finite_generator
  have : Finite (D.Generator j o) := (D.pair j o (hjl.trans hlo).ne).finite_generator
  refine Eq.trans ?_ (D.natCast_card_ends_eq_zero hij hjl hlo h)
  have hs : ∀ {α β : Type} [Finite α] [Finite β] (p : α ⊕ β → Prop),
      (Nat.card {c // p c} : ZMod 2) =
        (Nat.card {a // p (Sum.inl a)} : ZMod 2) + Nat.card {b // p (Sum.inr b)} := fun p => by
    rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.cast_add]
  rw [hs, hs, hs, hs, hs]
  rfl

end MultiDiagram

end FloerAnalysis
