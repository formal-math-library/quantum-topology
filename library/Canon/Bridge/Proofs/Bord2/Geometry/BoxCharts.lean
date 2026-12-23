/-
Parametrisations of the parts over the unit interval and the unit square of cylindrical curves
and surfaces.
-/
import Canon.Lemmas.Manifold.DomainChart
import Canon.Other.Proofs.TQFT.Extended.Transport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Parametrisations of boxed curves and surfaces

A signed curve in `ℝ × V` which is cylindrical near and beyond the ends of `[0, 1]` has, over
`[0, 1]`, parametrisations by the half line; a signed surface in `ℝ × (ℝ × V)` which is cylindrical
near and beyond the edges of `[0, 1]²` has, over the square, parametrisations by the quadrant.

## Main results

* `Manifold.DomainChart.exists_of_curve`, `Manifold.DomainChart.exists_of_surface`.
* `Manifold.DomainChart.isInteriorPoint_of_mem_interior`: the interior points.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.DomainChart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The parametrisation of `[0, 1]` near `0`. -/
def intervalLeft : DomainChart (𝓡∂ 1) (Icc (0 : ℝ) 1) where
  source := Iio 1
  domain := {z | z 0 < 1}
  coord t := EuclideanSpace.single 0 t
  param z := z 0
  isOpen_source := isOpen_Iio
  isOpen_domain := isOpen_lt (by fun_prop) continuous_const
  contDiffOn_coord := (contDiff_euclidean.2 fun i => by
    simp only [Subsingleton.elim i 0, PiLp.single_apply, if_true]
    exact contDiff_id).contDiffOn
  contDiffOn_param := (contDiff_euclidean.1 contDiff_id (0 : Fin 1)).contDiffOn
  coord_mem x hx := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact ⟨by simpa using hx.2, by simpa using hx.1.1⟩
  param_mem z hz := by
    rw [range_modelWithCornersEuclideanHalfSpace] at hz
    exact ⟨⟨hz.2, hz.1.le⟩, hz.1⟩
  param_coord x _ := by simp
  coord_param z _ := by
    ext i
    obtain rfl := Subsingleton.elim i 0
    simp

/-- The parametrisation of `[0, 1]` near `1`. -/
def intervalRight : DomainChart (𝓡∂ 1) (Icc (0 : ℝ) 1) where
  source := Ioi 0
  domain := {z | z 0 < 1}
  coord t := EuclideanSpace.single 0 (1 - t)
  param z := 1 - z 0
  isOpen_source := isOpen_Ioi
  isOpen_domain := isOpen_lt (by fun_prop) continuous_const
  contDiffOn_coord := (contDiff_euclidean.2 fun i => by
    simp only [Subsingleton.elim i 0, PiLp.single_apply, if_true]
    exact contDiff_const.sub contDiff_id).contDiffOn
  contDiffOn_param :=
    (contDiff_const.sub (contDiff_euclidean.1 contDiff_id (0 : Fin 1))).contDiffOn
  coord_mem x hx := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact ⟨by simpa using hx.2, by simpa using hx.1.2⟩
  param_mem z hz := by
    rw [range_modelWithCornersEuclideanHalfSpace] at hz
    have h1 : z 0 < 1 := hz.1
    have h2 : 0 ≤ z 0 := hz.2
    exact ⟨⟨by linarith, by linarith⟩, show (0 : ℝ) < 1 - z 0 by linarith⟩
  param_coord x _ := by simp
  coord_param z _ := by
    ext i
    obtain rfl := Subsingleton.elim i 0
    simp

/-- Every point of `[0, 1]` has a parametrisation. -/
theorem exists_interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ c : DomainChart (𝓡∂ 1) (Icc (0 : ℝ) 1), t ∈ c.source := by
  rcases ht.2.lt_or_eq with h | h
  · exact ⟨intervalLeft, mem_Iio.2 h⟩
  · exact ⟨intervalRight, mem_Ioi.2 (by linarith)⟩

variable {d : ℕ} {S : Set V} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H]

/-- A parametrisation of a submanifold gives one for every model of the same dimension, by
parameters in the interior of the range of the model. -/
theorem exists_of_submanifoldChart (I : ModelWithCorners ℝ E H) (T : E ≃L[ℝ] (Fin d → ℝ))
    (c : Canon.SubmanifoldChart d S) {x : V} (hx : x ∈ S ∩ c.source) :
    ∃ c' : DomainChart I S, x ∈ c'.source ∧ c'.coord x ∈ interior (range I) := by
  obtain ⟨z₀, hz₀⟩ := I.nonempty_interior
  refine ⟨{
    source := c.source ∩ (fun q => z₀ + T.symm (c.coord q - c.coord x)) ⁻¹' interior (range I)
    domain := interior (range I) ∩ (fun z => c.coord x + T (z - z₀)) ⁻¹' c.domain
    coord := fun q => z₀ + T.symm (c.coord q - c.coord x)
    param := fun z => c.param (c.coord x + T (z - z₀))
    isOpen_source := ContinuousOn.isOpen_inter_preimage
      (continuousOn_const.add (T.symm.continuous.comp_continuousOn
        (c.contDiffOn_coord.continuousOn.sub continuousOn_const)))
      c.isOpen_source isOpen_interior
    isOpen_domain := isOpen_interior.inter (c.isOpen_domain.preimage (by fun_prop))
    contDiffOn_coord := (contDiffOn_const.add (T.symm.contDiff.comp_contDiffOn
      (c.contDiffOn_coord.sub contDiffOn_const))).mono inter_subset_left
    contDiffOn_param := c.contDiffOn_param.comp
      ((contDiff_const.add (T.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn)
      fun _ hz => hz.2
    coord_mem := fun q hq => ⟨⟨hq.2.2, ?_⟩, interior_subset hq.2.2⟩
    param_mem := fun z hz => ⟨(c.param_mem _ hz.1.2).1, (c.param_mem _ hz.1.2).2, ?_⟩
    param_coord := fun q hq => ?_
    coord_param := fun z hz => ?_ }, ⟨hx.2, ?_⟩, ?_⟩
  · simpa using c.coord_mem q hq.2.1
  · rw [mem_preimage, c.coord_param _ hz.1.2]
    simpa using hz.1.1
  · simpa using c.param_coord q ⟨hq.1, hq.2.1⟩
  · rw [c.coord_param _ hz.1.2]
    simp
  · simpa using hz₀
  · simpa using hz₀

/-- The points in which a submanifold meets the interior of a box are interior points. -/
theorem isInteriorPoint_of_mem_interior {B : Set V} {I : ModelWithCorners ℝ E H}
    (h : ∀ x : ↥(S ∩ B), ∃ c : DomainChart I (S ∩ B), (x : V) ∈ c.source)
    (T : E ≃L[ℝ] (Fin d → ℝ)) (hS : Canon.IsSubmanifold d S) (x : ↥(S ∩ B))
    (hx : (x : V) ∈ interior B) :
    letI := chartedSpace h
    I.IsInteriorPoint x := by
  let _ := chartedSpace h
  obtain ⟨c₀, hc₀⟩ := hS x x.2.1
  obtain ⟨c, hc, hc'⟩ := exists_of_submanifoldChart I T c₀ ⟨x.2.1, hc₀⟩
  exact ((c.congr (K' := S ∩ B) isOpen_interior
    fun z hz => ⟨fun h => ⟨h, interior_subset hz⟩, And.left⟩).isInteriorPoint_iff h x
      ⟨hc, hx⟩).2 hc'

/-- The linear isomorphism which forgets the coordinates of a point. -/
def forgetPoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × EuclideanSpace ℝ (Fin 0)) ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin 0)))
    (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin 0)))
    (fun _ => Prod.ext rfl (Subsingleton.elim _ _)) fun _ => rfl

/-- Every point of a zero-dimensional submanifold has a parametrisation by the point. -/
theorem exists_point {P : Set V} (hP : Canon.IsSubmanifold 0 P) {x : V} (hx : x ∈ P) :
    ∃ c : DomainChart (𝓡 0) P, x ∈ c.source := by
  obtain ⟨c, hc⟩ := hP x hx
  obtain ⟨c', hc', -⟩ :=
    exists_of_submanifoldChart (𝓡 0) (EuclideanSpace.equiv (Fin 0) ℝ) c ⟨hx, hc⟩
  exact ⟨c', hc'⟩

/-- A point of the interval and a parametrisation of a point set give one of their product. -/
theorem exists_interval_prod_point {P : Set V} (hP : Canon.IsSubmanifold 0 P) {q : ℝ × V}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ P) :
    ∃ c : DomainChart (𝓡∂ 1) (Icc (0 : ℝ) 1 ×ˢ P), q ∈ c.source := by
  obtain ⟨c₁, h₁⟩ := exists_interval hq.1
  obtain ⟨c₂, h₂⟩ := exists_point hP hq.2
  exact ⟨(c₁.prod c₂).changeModel (𝓡∂ 1) (forgetPoint _) (fun z => by
    rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id, mem_prod]
    exact and_iff_left (mem_univ _)), h₁, h₂⟩

/-- The part over `[0, 1]` of a curve which is cylindrical near both ends has parametrisations by
the half line. -/
theorem exists_of_curve {C : Set (ℝ × V)} (hC : Canon.IsSubmanifold 1 C) {P₀ P₁ : Set V}
    (hP₀ : Canon.IsSubmanifold 0 P₀) (hP₁ : Canon.IsSubmanifold 0 P₁) {δ : ℝ} (hδ : 0 < δ)
    (h₀ : ∀ q : ℝ × V, q.1 < δ → (q ∈ C ↔ q.2 ∈ P₀))
    (h₁ : ∀ q : ℝ × V, 1 - δ < q.1 → (q ∈ C ↔ q.2 ∈ P₁))
    (x : ↥(C ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set V))) :
    ∃ c : DomainChart (𝓡∂ 1) (C ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set V)), (x : ℝ × V) ∈ c.source := by
  obtain ⟨q, hq, ht, -⟩ := x
  rcases lt_or_ge q.1 δ with hl | hl
  · obtain ⟨c, hc⟩ := exists_interval_prod_point hP₀ (q := q) ⟨ht, (h₀ q hl).1 hq⟩
    exact ⟨c.congr (K' := C ∩ Icc (0 : ℝ) 1 ×ˢ univ) (W := Iio δ ×ˢ univ)
      (isOpen_Iio.prod isOpen_univ) (fun z hz =>
        ⟨fun h => ⟨(h₀ z hz.1).2 h.2, h.1, trivial⟩, fun h => ⟨h.2.1, (h₀ z hz.1).1 h.1⟩⟩),
      hc, hl, trivial⟩
  rcases lt_or_ge (1 - δ) q.1 with hr | hr
  · obtain ⟨c, hc⟩ := exists_interval_prod_point hP₁ (q := q) ⟨ht, (h₁ q hr).1 hq⟩
    exact ⟨c.congr (K' := C ∩ Icc (0 : ℝ) 1 ×ˢ univ) (W := Ioi (1 - δ) ×ˢ univ)
      (isOpen_Ioi.prod isOpen_univ) (fun z hz =>
        ⟨fun h => ⟨(h₁ z hz.1).2 h.2, h.1, trivial⟩, fun h => ⟨h.2.1, (h₁ z hz.1).1 h.1⟩⟩),
      hc, hr, trivial⟩
  obtain ⟨c₀, hc₀⟩ := hC q hq
  obtain ⟨c, hc, -⟩ := exists_of_submanifoldChart (𝓡∂ 1) (EuclideanSpace.equiv (Fin 1) ℝ) c₀
    ⟨hq, hc₀⟩
  exact ⟨c.congr (K' := C ∩ Icc (0 : ℝ) 1 ×ˢ univ) (W := Ioo 0 1 ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ)
    (fun z hz => ⟨fun h => ⟨h, Ioo_subset_Icc_self hz.1, trivial⟩, And.left⟩),
    hc, ⟨hδ.trans_le hl, by linarith⟩, trivial⟩

/-- The linear isomorphism which forgets the point of a point of the square. -/
def forgetSquarePoint : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
    EuclideanSpace ℝ (Fin 0)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))).prodCongr (forgetPoint _)

/-- The coordinates of a point of the square as two real numbers. -/
def squareCoord : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Fin 2 → ℝ) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).prodCongr
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))
    |>.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

/-- The part over the unit square of a surface which is cylindrical near all four edges has
parametrisations by the quadrant. -/
theorem exists_of_surface {S : Set (ℝ × ℝ × V)} (hS : Canon.IsSubmanifold 2 S)
    {C₀ C₁ : Set (ℝ × V)}
    (hC₀ : ∀ x : ↥(C₀ ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set V)),
      ∃ c : DomainChart (𝓡∂ 1) (C₀ ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set V)), (x : ℝ × V) ∈ c.source)
    (hC₁ : ∀ x : ↥(C₁ ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set V)),
      ∃ c : DomainChart (𝓡∂ 1) (C₁ ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set V)), (x : ℝ × V) ∈ c.source)
    {P₀ P₁ : Set V} (hP₀ : Canon.IsSubmanifold 0 P₀) (hP₁ : Canon.IsSubmanifold 0 P₁) {δ : ℝ}
    (hδ : 0 < δ) (hb : ∀ q : ℝ × ℝ × V, q.1 < δ → (q ∈ S ↔ q.2 ∈ C₀))
    (ht : ∀ q : ℝ × ℝ × V, 1 - δ < q.1 → (q ∈ S ↔ q.2 ∈ C₁))
    (hl : ∀ q : ℝ × ℝ × V, q.2.1 < δ → (q ∈ S ↔ q.2.2 ∈ P₀))
    (hr : ∀ q : ℝ × ℝ × V, 1 - δ < q.2.1 → (q ∈ S ↔ q.2.2 ∈ P₁))
    (x : ↥(S ∩ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)))) :
    ∃ c : DomainChart ((𝓡∂ 1).prod (𝓡∂ 1))
      (S ∩ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set V))), (x : ℝ × ℝ × V) ∈ c.source := by
  obtain ⟨q, hq, hs, hu, -⟩ := x
  -- beside a vertical edge the surface is the product of the square with points
  have side : ∀ {P : Set V}, Canon.IsSubmanifold 0 P → ∀ {W : Set ℝ}, IsOpen W → q.2.1 ∈ W →
      (∀ z : ℝ × ℝ × V, z.2.1 ∈ W → (z ∈ S ↔ z.2.2 ∈ P)) →
      ∃ c : DomainChart ((𝓡∂ 1).prod (𝓡∂ 1))
        (S ∩ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set V))), q ∈ c.source := by
    intro P hP W hW hqW hSP
    obtain ⟨c₁, h₁⟩ := exists_interval hs
    obtain ⟨c₂, h₂⟩ := exists_interval hu
    obtain ⟨c₃, h₃⟩ := exists_point hP ((hSP q hqW).1 hq)
    refine ⟨((c₁.prod (c₂.prod c₃)).changeModel ((𝓡∂ 1).prod (𝓡∂ 1)) forgetSquarePoint
      (fun z => ?_)).congr (K' := S ∩ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))
      (W := univ ×ˢ (W ×ˢ univ)) (isOpen_univ.prod (hW.prod isOpen_univ)) (fun z hz =>
        ⟨fun h => ⟨(hSP z hz.2.1).2 h.2.2, h.1, h.2.1, trivial⟩,
          fun h => ⟨h.2.1, h.2.2.1, (hSP z hz.2.1).1 h.1⟩⟩),
      ⟨h₁, h₂, h₃⟩, trivial, hqW, trivial⟩
    simp only [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id, mem_prod,
      mem_univ, and_true]
    rfl
  -- beside a horizontal edge it is the product of the interval with a curve
  have level : ∀ {C : Set (ℝ × V)}, (∀ y : ↥(C ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set V)),
      ∃ c : DomainChart (𝓡∂ 1) (C ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set V)), (y : ℝ × V) ∈ c.source) →
      ∀ {W : Set ℝ}, IsOpen W → q.1 ∈ W →
      (∀ z : ℝ × ℝ × V, z.1 ∈ W → (z ∈ S ↔ z.2 ∈ C)) →
      ∃ c : DomainChart ((𝓡∂ 1).prod (𝓡∂ 1))
        (S ∩ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set V))), q ∈ c.source := by
    intro C hC W hW hqW hSC
    obtain ⟨c₁, h₁⟩ := exists_interval hs
    obtain ⟨c₂, h₂⟩ := hC ⟨q.2, (hSC q hqW).1 hq, hu, trivial⟩
    exact ⟨(c₁.prod c₂).congr (K' := S ∩ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))
      (W := W ×ˢ univ) (hW.prod isOpen_univ) (fun z hz =>
        ⟨fun h => ⟨(hSC z hz.1).2 h.2.1, h.1, h.2.2.1, trivial⟩,
          fun h => ⟨h.2.1, (hSC z hz.1).1 h.1, h.2.2.1, trivial⟩⟩),
      ⟨h₁, h₂⟩, hqW, trivial⟩
  rcases lt_or_ge q.2.1 δ with h₁ | h₁
  · exact side hP₀ isOpen_Iio h₁ fun z hz => hl z hz
  rcases lt_or_ge (1 - δ) q.2.1 with h₂ | h₂
  · exact side hP₁ isOpen_Ioi h₂ fun z hz => hr z hz
  rcases lt_or_ge q.1 δ with h₃ | h₃
  · exact level hC₀ isOpen_Iio h₃ fun z hz => hb z hz
  rcases lt_or_ge (1 - δ) q.1 with h₄ | h₄
  · exact level hC₁ isOpen_Ioi h₄ fun z hz => ht z hz
  obtain ⟨c₀, hc₀⟩ := hS q hq
  obtain ⟨c, hc, -⟩ := exists_of_submanifoldChart ((𝓡∂ 1).prod (𝓡∂ 1)) squareCoord c₀ ⟨hq, hc₀⟩
  exact ⟨c.congr (K' := S ∩ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))
    (W := Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ univ)) (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ))
    (fun z hz => ⟨fun h => ⟨h, Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2.1, trivial⟩,
      And.left⟩),
    hc, ⟨hδ.trans_le h₃, by linarith⟩, ⟨hδ.trans_le h₁, by linarith⟩, trivial⟩

end Manifold.DomainChart
