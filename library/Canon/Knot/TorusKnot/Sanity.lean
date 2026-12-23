/-
Tests for torus knots in the 3-sphere.
-/
import Canon.Knot.SphereUnknot
import Canon.Knot.TorusKnot
import Canon.Lemmas.Knot.CliffordCurveTame
import Canon.Lemmas.Knot.SphereStretch
import Canon.Lemmas.Knot.SphereTrefoil
import Canon.Lemmas.Knot.TorusKnotCurve
import Canon.Lemmas.Knot.WildKnot
import Canon.Lemmas.Topology.CliffordTorus

/-!
# Tests for `Knot.IsTorusKnot`

A point `x` of the 3-sphere has the complex coordinates `z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃`.

The torus of the definition is the set of the points `(u, v)/√2` with `u`, `v` on the unit
circle; it is homeomorphic to `S¹ × S¹` and it is unknotted: it is the frontier of a solid torus
that is a neighbourhood of the unknot `z₂ = 0` and has this unknot as its core, and the other side
is a solid torus as well.  Examples of torus knots: the curves `z ↦ (z ^ q, z ^ p)/√2` for coprime
`p` and `q`, among them the trefoil, which is knotted; the sets `z₁ ^ p = z₂ ^ q`; the carrier of
the parametrised torus knot `Knot.torusKnot p q`; the unknot.  Properties: a torus knot is a
simple closed curve and lies on an unknotted torus; the torus may be moved instead of the knot,
and the radius of the tube about the unknot does not matter; invariance under ambient isotopy,
under the homeomorphisms of the sphere that preserve the torus and under the mirror; a torus
knot is tame.
Non-examples: the empty set, a point, the Hopf link, a wild knot.
-/

namespace Knot

open Topology

/-! ### The torus of the definition -/

/-- Value. The torus on which the curves of the definition lie is the product of the circles
`|z₁| = 1/√2` and `|z₂| = 1/√2`: its points are the `(u, v)/√2` with `u` and `v` on the unit
circle, it is homeomorphic to `S¹ × S¹`, and a set is a torus knot exactly when it is ambient
isotopic to a simple closed curve all of whose points have this form. -/
theorem mem_cliffordTorus_iff_exists_circle_and_isTorusKnot_iff :
    (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∈ cliffordTorus ↔ ∃ u v : Circle,
        (⟨x.1 0, x.1 1⟩ : ℂ) = (u : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = (v : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) ∧
      Nonempty (Circle × Circle ≃ₜ cliffordTorus) ∧
      ∀ K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsTorusKnot K ↔
        ∃ γ : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding γ ∧
          (∀ z, ∃ u v : Circle,
            (⟨(γ z).1 0, (γ z).1 1⟩ : ℂ) = (u : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) ∧
              (⟨(γ z).1 2, (γ z).1 3⟩ : ℂ) = (v : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) ∧
          AmbientIsotopic K (Set.range γ) := by
  have hmem : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∈ cliffordTorus ↔
      ∃ u v : Circle, (⟨x.1 0, x.1 1⟩ : ℂ) = (u : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) ∧
        (⟨x.1 2, x.1 3⟩ : ℂ) = (v : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    intro x
    have h : x ∈ cliffordTorus ↔ ∃ u v : Circle, cliffordMap u v = x :=
      (exists_cliffordMap_eq_iff x).symm
    rw [h]
    constructor
    · rintro ⟨u, v, huv⟩
      exact ⟨u, v, (cliffordMap_eq_iff u v x).1 huv⟩
    · rintro ⟨u, v, huv⟩
      exact ⟨u, v, (cliffordMap_eq_iff u v x).2 huv⟩
  have hhomeo : Nonempty (Circle × Circle ≃ₜ cliffordTorus) := by
    have h : Set.range (fun p : Circle × Circle => cliffordMap p.1 p.2) = cliffordTorus := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact (exists_cliffordMap_eq_iff _).1 ⟨p.1, p.2, rfl⟩
      · intro hx
        obtain ⟨u, v, rfl⟩ := (exists_cliffordMap_eq_iff x).2 hx
        exact ⟨(u, v), rfl⟩
    exact ⟨isEmbedding_cliffordMap.toHomeomorph.trans (Homeomorph.setCongr h)⟩
  refine ⟨hmem, hhomeo, fun K => ⟨?_, ?_⟩⟩
  · rintro ⟨γ, hγ, hT, hK⟩
    exact ⟨γ, hγ, fun z => (hmem (γ z)).1 (hT ⟨z, rfl⟩), hK⟩
  · rintro ⟨γ, hγ, hT, hK⟩
    refine ⟨γ, hγ, ?_, hK⟩
    rintro _ ⟨z, rfl⟩
    exact (hmem (γ z)).2 (hT z)

/-- The closed side `|z₁| ≤ |z₂|` of the torus `|z₁| = |z₂|` in the 3-sphere. -/
def cliffordSideFst : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 0 ^ 2 + x.1 1 ^ 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2}

/-- The closed side `|z₂| ≤ |z₁|` of the torus `|z₁| = |z₂|` in the 3-sphere. -/
def cliffordSideSnd : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2}

/-- Property. The torus of the definition is unknotted, the boundary of a neighbourhood of an
unknot. The solid torus `|z₂| ≤ |z₁|` is a neighbourhood of the unknot `Knot.sphereUnknot`, the
circle `z₂ = 0`, and its frontier is the torus; it is homeomorphic to `D² × S¹` by a homeomorphism
under which the points of the unknot are those going to the core `{0} × S¹` and the points of the
torus are those going to the boundary `S¹ × S¹`. The other side `|z₁| ≤ |z₂|` is a solid torus
with the same boundary, and the two sides cover the 3-sphere. A set is a torus knot exactly when
it is ambient isotopic to a simple closed curve lying in both solid tori. -/
theorem exists_homeomorph_solidTorus_sides_and_isTorusKnot_iff :
    cliffordSideSnd ∈ nhdsSet sphereUnknot ∧ frontier cliffordSideSnd = cliffordTorus ∧
      (∃ e : ↥cliffordSideSnd ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle,
        (∀ x, ((e x).1 : ℂ) = 0 ↔
          (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ sphereUnknot) ∧
        ∀ x, ‖((e x).1 : ℂ)‖ = 1 ↔
          (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ cliffordTorus) ∧
      (∃ e : ↥cliffordSideFst ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle,
        ∀ x, ‖((e x).1 : ℂ)‖ = 1 ↔
          (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ cliffordTorus) ∧
      cliffordSideFst ∪ cliffordSideSnd = Set.univ ∧
      ∀ K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsTorusKnot K ↔
        ∃ γ : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding γ ∧
          Set.range γ ⊆ cliffordSideFst ∩ cliffordSideSnd ∧ AmbientIsotopic K (Set.range γ) := by
  have hf : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2 :=
    ((continuous_apply_sphere 0).pow 2).add ((continuous_apply_sphere 1).pow 2)
  have hg : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 2 ^ 2 + x.1 3 ^ 2 :=
    ((continuous_apply_sphere 2).pow 2).add ((continuous_apply_sphere 3).pow 2)
  have hnhds : cliffordSideSnd ∈ nhdsSet sphereUnknot := by
    have hsub : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 ^ 2 + x.1 3 ^ 2 < x.1 0 ^ 2 + x.1 1 ^ 2} ⊆ cliffordSideSnd := fun x hx =>
      le_of_lt (show x.1 2 ^ 2 + x.1 3 ^ 2 < x.1 0 ^ 2 + x.1 1 ^ 2 from hx)
    refine Filter.mem_of_superset ((isOpen_lt hg hf).mem_nhdsSet.2 ?_) hsub
    rintro x ⟨h2, h3⟩
    have hs := sum_sq_apply_sphere x
    have h2' : x.1 2 = 0 := h2
    have h3' : x.1 3 = 0 := h3
    show x.1 2 ^ 2 + x.1 3 ^ 2 < x.1 0 ^ 2 + x.1 1 ^ 2
    rw [h2', h3'] at hs ⊢
    norm_num at hs ⊢
    linarith
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_sphere_complexSphere
  have hn : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have hle : ∀ a b c d : ℝ, ‖(⟨a, b⟩ : ℂ)‖ ≤ ‖(⟨c, d⟩ : ℂ)‖ ↔ a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 :=
    fun a b c d => by
      rw [← hn, ← hn, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have heq : ∀ a b c d : ℝ, ‖(⟨a, b⟩ : ℂ)‖ = ‖(⟨c, d⟩ : ℂ)‖ ↔ a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 :=
    fun a b c d => by
      rw [← hn, ← hn, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsnd : ∃ e : ↥cliffordSideSnd ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle,
      (∀ x, ((e x).1 : ℂ) = 0 ↔
        (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ sphereUnknot) ∧
      ∀ x, ‖((e x).1 : ℂ)‖ = 1 ↔
        (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ cliffordTorus := by
    obtain ⟨e₁, he₁, hc₁⟩ := exists_homeomorph_cliffordSolidTorus'_core
    let f : ↥cliffordSideSnd ≃ₜ
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} :=
      e₀.subtype fun x => by
        show x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2 ↔
          ‖(e₀ x : ℂ × ℂ).2‖ ≤ ‖(e₀ x : ℂ × ℂ).1‖
        rw [he₀ x]
        exact (hle _ _ _ _).symm
    refine ⟨f.trans e₁, fun x => ?_, fun x => ?_⟩
    · rw [Homeomorph.trans_apply, ← hc₁ (f x)]
      show (e₀ x.1 : ℂ × ℂ).2 = 0 ↔ x.1.1 2 = 0 ∧ x.1.1 3 = 0
      rw [he₀ x.1]
      exact Complex.ext_iff
    · rw [Homeomorph.trans_apply, ← he₁ (f x)]
      show ‖(e₀ x.1 : ℂ × ℂ).1‖ = ‖(e₀ x.1 : ℂ × ℂ).2‖ ↔
        x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = x.1.1 2 ^ 2 + x.1.1 3 ^ 2
      rw [he₀ x.1]
      exact heq _ _ _ _
  have hfst : ∃ e : ↥cliffordSideFst ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle,
      ∀ x, ‖((e x).1 : ℂ)‖ = 1 ↔
        (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ cliffordTorus := by
    obtain ⟨e₁, he₁⟩ := exists_homeomorph_cliffordSolidTorus
    let f : ↥cliffordSideFst ≃ₜ
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} :=
      e₀.subtype fun x => by
        show x.1 0 ^ 2 + x.1 1 ^ 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2 ↔
          ‖(e₀ x : ℂ × ℂ).1‖ ≤ ‖(e₀ x : ℂ × ℂ).2‖
        rw [he₀ x]
        exact (hle _ _ _ _).symm
    refine ⟨f.trans e₁, fun x => ?_⟩
    rw [Homeomorph.trans_apply, ← he₁ (f x)]
    show ‖(e₀ x.1 : ℂ × ℂ).1‖ = ‖(e₀ x.1 : ℂ × ℂ).2‖ ↔
      x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = x.1.1 2 ^ 2 + x.1.1 3 ^ 2
    rw [he₀ x.1]
    exact heq _ _ _ _
  refine ⟨hnhds, frontier_setOf_sq_add_sq_le, hsnd, hfst, ?_, fun K => ⟨?_, ?_⟩⟩
  · ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact le_total (x.1 0 ^ 2 + x.1 1 ^ 2) (x.1 2 ^ 2 + x.1 3 ^ 2)
  · rintro ⟨γ, hγ, hT, hK⟩
    refine ⟨γ, hγ, ?_, hK⟩
    rintro _ ⟨z, rfl⟩
    have hz : (γ z).1 0 ^ 2 + (γ z).1 1 ^ 2 = (γ z).1 2 ^ 2 + (γ z).1 3 ^ 2 := hT ⟨z, rfl⟩
    exact ⟨hz.le, hz.ge⟩
  · rintro ⟨γ, hγ, hT, hK⟩
    refine ⟨γ, hγ, ?_, hK⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨h1, h2⟩ := hT ⟨z, rfl⟩
    exact le_antisymm h1 h2

/-! ### Properties -/

/-- Property. Being a torus knot is invariant under ambient isotopy. -/
theorem isTorusKnot_iff_of_ambientIsotopic
    {K K' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : AmbientIsotopic K K') :
    IsTorusKnot K ↔ IsTorusKnot K' := by
  constructor
  · rintro ⟨γ, hγ, hT, hK⟩
    exact ⟨γ, hγ, hT, h.symm.trans hK⟩
  · rintro ⟨γ, hγ, hT, hK⟩
    exact ⟨γ, hγ, hT, h.trans hK⟩

/-- Property. A torus knot is a knot: it is the image of a topological embedding of the circle
in the 3-sphere. -/
theorem exists_isEmbedding_range_eq_of_isTorusKnot
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTorusKnot K) :
    ∃ γ : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding γ ∧ Set.range γ = K := by
  obtain ⟨γ, hγ, -, H, -, -, h1⟩ := h
  refine ⟨(H 1).symm ∘ γ, (H 1).symm.isEmbedding.comp hγ, ?_⟩
  rw [Set.range_comp, ← h1, ← Set.image_comp]
  simp

/-- Property. A torus knot lies on an unknotted torus: the 3-sphere is the union of two solid
tori `V₁` and `V₂`, each of them homeomorphic to `D² × S¹` by a homeomorphism under which the
points of the other one are those going to the boundary `S¹ × S¹`, and the knot is contained in
both of them. -/
theorem exists_solidTori_of_isTorusKnot
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTorusKnot K) :
    ∃ V₁ V₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      V₁ ∪ V₂ = Set.univ ∧ K ⊆ V₁ ∩ V₂ ∧
      (∃ e : ↥V₁ ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle,
        ∀ x, ‖((e x).1 : ℂ)‖ = 1 ↔ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ V₂) ∧
      ∃ e : ↥V₂ ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle,
        ∀ x, ‖((e x).1 : ℂ)‖ = 1 ↔ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ V₁ := by
  obtain ⟨γ, hγ, hT, H, -, -, h1⟩ := h
  obtain ⟨-, -, ⟨e₂, -, he₂⟩, ⟨e₁, he₁⟩, hU, -⟩ :=
    exists_homeomorph_solidTorus_sides_and_isTorusKnot_iff
  have hmem : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∈ cliffordTorus ↔
      y ∈ cliffordSideFst ∧ y ∈ cliffordSideSnd := fun y =>
    ⟨fun hy => ⟨le_of_eq hy, ge_of_eq hy⟩, fun hy => le_antisymm hy.1 hy.2⟩
  refine ⟨H 1 ⁻¹' cliffordSideFst, H 1 ⁻¹' cliffordSideSnd, ?_, ?_, ?_, ?_⟩
  · rw [← Set.preimage_union, hU, Set.preimage_univ]
  · intro x hx
    have hx' : H 1 x ∈ Set.range γ := h1 ▸ Set.mem_image_of_mem _ hx
    exact (hmem _).1 (hT hx')
  · refine ⟨((H 1).subtype fun x => Iff.rfl).trans e₁, fun x => ?_⟩
    rw [Homeomorph.trans_apply, he₁]
    exact ⟨fun hx => ((hmem _).1 hx).2, fun hx => (hmem _).2 ⟨x.2, hx⟩⟩
  · refine ⟨((H 1).subtype fun x => Iff.rfl).trans e₂, fun x => ?_⟩
    rw [Homeomorph.trans_apply, he₂]
    exact ⟨fun hx => ((hmem _).1 hx).1, fun hx => (hmem _).2 ⟨hx, x.2⟩⟩

/-- Property. The torus may be moved instead of the knot: a set is a torus knot exactly when it
is a simple closed curve lying on a subset of the 3-sphere ambient isotopic to the Clifford
torus. -/
theorem isTorusKnot_iff_exists_ambientIsotopic_cliffordTorus
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsTorusKnot K ↔ ∃ T : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      AmbientIsotopic T cliffordTorus ∧ K ⊆ T ∧
        ∃ γ : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          IsEmbedding γ ∧ Set.range γ = K := by
  constructor
  · intro h
    obtain ⟨γ', hγ', hK'⟩ := exists_isEmbedding_range_eq_of_isTorusKnot h
    obtain ⟨γ, hγ, hT, H, hc, h0, h1⟩ := h
    refine ⟨H 1 ⁻¹' cliffordTorus, ⟨H, hc, h0, ?_⟩, ?_, γ', hγ', hK'⟩
    · exact Set.image_preimage_eq _ (H 1).surjective
    · intro x hx
      exact hT (h1 ▸ Set.mem_image_of_mem _ hx)
  · rintro ⟨T, ⟨H, hc, h0, h1⟩, hKT, γ, hγ, rfl⟩
    refine ⟨H 1 ∘ γ, (H 1).isEmbedding.comp hγ, ?_, H, hc, h0, ?_⟩
    · rw [Set.range_comp, ← h1]
      exact Set.image_mono hKT
    · rw [Set.range_comp]

/-- Property. The radius of the tube about the unknot does not matter: for `0 < c < 1`, a set is
a torus knot exactly when it is ambient isotopic to a simple closed curve lying on the torus
`|z₁|² = c`, the boundary of a round tube about the unknot `z₂ = 0`; the torus of the definition
is the case `c = 1/2`. -/
theorem isTorusKnot_iff_exists_range_subset_setOf_sq_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsTorusKnot K ↔ ∃ γ : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding γ ∧ Set.range γ ⊆ {x | x.1 0 ^ 2 + x.1 1 ^ 2 = c} ∧
        AmbientIsotopic K (Set.range γ) := by
  obtain ⟨s, hs⟩ := exists_stretch_sq_eq_iff hc0 hc1
  constructor
  · rintro ⟨γ, hγ, hT, hK⟩
    refine ⟨(stretch s).symm ∘ γ, (stretch s).symm.isEmbedding.comp hγ, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      refine (hs _).1 ?_
      rw [Function.comp_apply, Homeomorph.apply_symm_apply]
      exact hT ⟨z, rfl⟩
    · have h := ambientIsotopic_stretch_image s ((stretch s).symm '' Set.range γ)
      rw [Homeomorph.image_symm, Homeomorph.image_preimage] at h
      rw [Set.range_comp, Homeomorph.image_symm]
      exact hK.trans h.symm
  · rintro ⟨γ, hγ, hT, hK⟩
    refine ⟨stretch s ∘ γ, (stretch s).isEmbedding.comp hγ, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact (hs _).2 (hT ⟨z, rfl⟩)
    · rw [Set.range_comp]
      exact hK.trans (ambientIsotopic_stretch_image s _)

/-- Property. A torus knot is homeomorphic to the circle. -/
theorem nonempty_homeomorph_circle_of_isTorusKnot
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTorusKnot K) :
    Nonempty (K ≃ₜ Circle) := by
  obtain ⟨γ, hγ, -, hK⟩ := h
  obtain ⟨e⟩ := hK.nonempty_homeomorph
  exact ⟨e.trans hγ.toHomeomorph.symm⟩

/-- Property. A homeomorphism of the 3-sphere that maps the Clifford torus into itself carries
torus knots to torus knots. -/
theorem isTorusKnot_image_of_image_cliffordTorus_subset
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : e '' cliffordTorus ⊆ cliffordTorus)
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTorusKnot K) :
    IsTorusKnot (e '' K) := by
  obtain ⟨γ, hγ, hT, hK⟩ := h
  refine ⟨e ∘ γ, e.isEmbedding.comp hγ, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact he ⟨γ z, hT ⟨z, rfl⟩, rfl⟩
  · rw [Set.range_comp]
    exact hK.image e

/-- Property. The mirror image of a torus knot, under the reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂, -x₃)` of the 3-sphere, is a torus knot. -/
theorem isTorusKnot_mirror {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsTorusKnot K) :
    IsTorusKnot {x | ∃ y ∈ K, x.1 0 = y.1 0 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2 ∧ x.1 3 = -y.1 3} := by
  rw [← sphereMirror_image]
  refine isTorusKnot_image_of_image_cliffordTorus_subset sphereMirror ?_ h
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := hx
  obtain ⟨h0, h1, h2, h3⟩ := sphereMirror_apply x
  show (sphereMirror x).1 0 ^ 2 + (sphereMirror x).1 1 ^ 2 =
    (sphereMirror x).1 2 ^ 2 + (sphereMirror x).1 3 ^ 2
  rw [h0, h1, h2, h3, neg_sq]
  exact hx'

/-! ### Examples of torus knots -/

/-- Example. For coprime integers `p` and `q` the curve `z ↦ (z ^ q, z ^ p)/√2`, `z` on the unit
circle, the curve of type `(p, q)`, lies on the torus of the definition and is a torus knot. -/
theorem isTorusKnot_torusCurve {p q : ℤ} (hpq : IsCoprime p q) :
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ z : Circle,
        (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ q / ((Real.sqrt 2 : ℝ) : ℂ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ p / ((Real.sqrt 2 : ℝ) : ℂ)} ⊆ cliffordTorus ∧
      IsTorusKnot {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ z : Circle,
        (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ q / ((Real.sqrt 2 : ℝ) : ℂ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ p / ((Real.sqrt 2 : ℝ) : ℂ)} := by
  rw [← range_cliffordCurve]
  have hT : Set.range (cliffordCurve p q) ⊆ cliffordTorus := by
    rintro _ ⟨z, rfl⟩
    exact (exists_cliffordMap_eq_iff _).1 ⟨z ^ q, z ^ p, rfl⟩
  exact ⟨hT, cliffordCurve p q, isEmbedding_cliffordCurve hpq, hT, AmbientIsotopic.refl _⟩

/-- Example. For coprime integers `p` and `q` the points of the torus `|z₁| = |z₂|` with
`(√2 z₁) ^ p = (√2 z₂) ^ q` form a torus knot. -/
theorem isTorusKnot_setOf_zpow_eq_zpow {p q : ℤ} (hpq : IsCoprime p q) :
    IsTorusKnot {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 ∧
        (((Real.sqrt 2 : ℝ) : ℂ) * ⟨x.1 0, x.1 1⟩) ^ p =
          (((Real.sqrt 2 : ℝ) : ℂ) * ⟨x.1 2, x.1 3⟩) ^ q} := by
  rw [← range_cliffordCurve_eq_setOf_zpow_eq hpq, range_cliffordCurve]
  exact (isTorusKnot_torusCurve hpq).2

/-- Example. For coprime positive integers `p` and `q` the points `(z₁, z₂)` of the 3-sphere with
`z₁ ^ p = z₂ ^ q` form a torus knot: they form the curve `z ↦ (r z ^ q, r' z ^ p)` on the torus
`|z₁| = r`, where `r ^ p = r' ^ q` and `r² + r'² = 1`. -/
theorem isTorusKnot_setOf_pow_eq_pow {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : Nat.Coprime p q) :
    IsTorusKnot {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q} := by
  obtain ⟨r, r', hr, hr', h, hrr⟩ := exists_pos_sq_add_sq_eq_one_and_pow_eq_pow hp hq
  obtain ⟨hemb, hrange⟩ := isEmbedding_roundMap_pow_and_range_eq hp hq hpq hr hr' h hrr
  rw [← hrange]
  have hc1 : r ^ 2 < 1 := by nlinarith
  refine (isTorusKnot_iff_exists_range_subset_setOf_sq_eq (pow_pos hr 2) hc1 _).2
    ⟨_, hemb, ?_, AmbientIsotopic.refl _⟩
  rintro _ ⟨z, rfl⟩
  exact roundMap_sq_fst r r' h _ _

/-- Example. The great circle `z₂ = 0` of the 3-sphere, an unknot, is a torus knot, although it
does not meet the torus of the definition: a rotation of the sphere moves it onto the curve of
type `(1, 1)` on the torus. -/
theorem isTorusKnot_greatCircle :
    IsTorusKnot {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∧
      Disjoint {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
        cliffordTorus := by
  have h : AmbientIsotopic {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 = 0 ∧ x.1 3 = 0} (Set.range (cliffordCurve 1 1)) := by
    rw [← tilt_image_greatCircle]
    exact ambientIsotopic_tilt_image _ _
  refine ⟨?_, ?_⟩
  · rw [isTorusKnot_iff_of_ambientIsotopic h, range_cliffordCurve]
    exact (isTorusKnot_torusCurve isCoprime_one_left).2
  · rw [Set.disjoint_left]
    rintro x ⟨h2, h3⟩ hx
    have h1 := sum_sq_apply_sphere x
    have hx' : x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := hx
    have h2' : x.1 2 = 0 := h2
    have h3' : x.1 3 = 0 := h3
    rw [h2', h3'] at hx' h1
    norm_num at hx' h1
    linarith

/-- Example. The unknot `Knot.sphereUnknot` of the 3-sphere is a torus knot. -/
theorem isTorusKnot_sphereUnknot : IsTorusKnot sphereUnknot :=
  isTorusKnot_greatCircle.1

/-- Example. The trefoil `z ↦ (z ^ 2, z ^ 3)/√2` on the Clifford torus is a torus knot, and it is
knotted: it is not ambient isotopic to the great circle `z₂ = 0`. -/
theorem isTorusKnot_trefoil_and_not_ambientIsotopic_greatCircle :
    IsTorusKnot {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ z : Circle,
        (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ 2 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ 3 / ((Real.sqrt 2 : ℝ) : ℂ)} ∧
      ¬ AmbientIsotopic {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ z : Circle,
        (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ 2 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ 3 / ((Real.sqrt 2 : ℝ) : ℂ)}
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} := by
  have hset : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ z : Circle,
      (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ 2 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
        (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ 3 / ((Real.sqrt 2 : ℝ) : ℂ)} =
      Set.range (cliffordCurve 3 2) := by
    rw [range_cliffordCurve]
    rfl
  have hs : ∀ s : Circle, SphereTrefoil.curve s = cliffordCurve 3 2 s := by
    intro s
    have h2 : ((s ^ (2 : ℤ) : Circle) : ℂ) = (s : ℂ) ^ 2 := by
      rw [zpow_ofNat, Circle.coe_pow]
    have h3 : ((s ^ (3 : ℤ) : Circle) : ℂ) = (s : ℂ) ^ 3 := by
      rw [zpow_ofNat, Circle.coe_pow]
    apply sphere_ext_apply <;>
      simp only [cliffordCurve, cliffordMap, sphereMk_apply_zero, sphereMk_apply_one,
        sphereMk_apply_two, sphereMk_apply_three, h2, h3, cliffordRadius] <;>
      simp [SphereTrefoil.curve, SphereTrefoil.pt, div_eq_inv_mul]
  have hr : Set.range (cliffordCurve 3 2) = Set.range SphereTrefoil.curve := by
    congr 1
    funext s
    exact (hs s).symm
  rw [hset]
  refine ⟨?_, ?_⟩
  · rw [range_cliffordCurve]
    exact (isTorusKnot_torusCurve ⟨1, -1, by norm_num⟩).2
  · rw [hr]
    exact SphereTrefoil.not_ambientIsotopic_range_curve_greatCircle

/-- Example. The carrier of the torus knot `T(p, q)` of `Knot.torusKnot`, for coprime `p` and
`q`, is a torus knot. -/
theorem isTorusKnot_carrier_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    IsTorusKnot (torusKnot p q h).carrier := by
  rw [carrier_torusKnot_eq_range_cliffordCurve, range_cliffordCurve]
  exact (isTorusKnot_torusCurve (Int.isCoprime_iff_gcd_eq_one.2 h)).2

/-! ### Non-examples -/

/-- Non-example. The empty set is not a torus knot. -/
theorem not_isTorusKnot_empty :
    ¬ IsTorusKnot (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  intro h
  obtain ⟨e⟩ := nonempty_homeomorph_circle_of_isTorusKnot h
  exact (e.symm 1).2

/-- Non-example. A single point is not a torus knot. -/
theorem not_isTorusKnot_singleton (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsTorusKnot ({x} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  intro h
  obtain ⟨e⟩ := nonempty_homeomorph_circle_of_isTorusKnot h
  have h1 : (e.symm 1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x := (e.symm 1).2
  have h2 : (e.symm (-1) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x := (e.symm (-1)).2
  have h3 : e.symm 1 = e.symm (-1) := Subtype.ext (h1.trans h2.symm)
  have h4 : (1 : Circle) = -1 := e.symm.injective h3
  have h5 := congrArg (fun z : Circle => (z : ℂ).re) h4
  norm_num at h5

/-- Non-example. The Hopf link, the union of the great circles `z₂ = 0` and `z₁ = 0`, is not a
torus knot: it is not connected. -/
theorem not_isTorusKnot_hopfLink :
    ¬ IsTorusKnot ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∪
      {x | x.1 0 = 0 ∧ x.1 1 = 0}) := by
  intro h
  obtain ⟨e⟩ := nonempty_homeomorph_circle_of_isTorusKnot h
  have hc : ConnectedSpace ↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have hpre := isPreconnected_iff_preconnectedSpace.2 hc.toPreconnectedSpace
  have hf : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2 :=
    ((continuous_apply_sphere 0).pow 2).add ((continuous_apply_sphere 1).pow 2)
  have himg := hpre.image _ hf.continuousOn
  have h0 : (0 : ℝ) ∈ (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2) '' ({x | x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
    ⟨sphereMk 0 0 1 0 (by norm_num), Or.inr ⟨rfl, rfl⟩, by simp⟩
  have h1 : (1 : ℝ) ∈ (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2) '' ({x | x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
    ⟨sphereMk 1 0 0 0 (by norm_num), Or.inl ⟨rfl, rfl⟩, by simp⟩
  obtain ⟨x, hx, hfx⟩ :=
    himg.Icc_subset h0 h1 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
  have hs := sum_sq_apply_sphere x
  have hfx' : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 := hfx
  rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have h2' : x.1 2 = 0 := h2
    have h3' : x.1 3 = 0 := h3
    rw [h2', h3'] at hs
    norm_num at hs
    linarith
  · have h2' : x.1 0 = 0 := h2
    have h3' : x.1 1 = 0 := h3
    rw [h2', h3'] at hfx'
    norm_num at hfx'

/-- Property. A torus knot is tame: a simple closed curve of the Clifford torus has a band on the
torus, which thickens to a solid torus of the sphere. -/
theorem isTame_of_isTorusKnot {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsTorusKnot K) : IsTame K := by
  obtain ⟨γ, hγ, hT, hK⟩ := h
  exact isTame_of_ambientIsotopic_cliffordCurve hγ (fun z => hT ⟨z, rfl⟩) hK

/-- Non-example. Some simple closed curve of the 3-sphere is not a torus knot: a wild knot, since
torus knots are tame. -/
theorem exists_isEmbedding_circle_not_isTorusKnot :
    ∃ γ : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding γ ∧ ¬ IsTorusKnot (Set.range γ) := by
  obtain ⟨γ, hγ, hwild⟩ := exists_isEmbedding_circle_not_isTame
  exact ⟨γ, hγ, fun h => hwild (isTame_of_isTorusKnot h)⟩

end Knot
