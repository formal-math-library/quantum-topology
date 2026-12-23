/-
Tests for the knot of an element of the fundamental group in the product with the circle.
-/
import Canon.Knot.LoopGraph
import Canon.Lemmas.Knot.LoopGraph
import Canon.Lemmas.Knot.RoughShear
import Canon.Lemmas.Knot.TorusBand
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.WRT.HopfFibreTrace
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Manifold3.Models.Standard

/-!
# The knot of an element of the fundamental group in `Σ × S¹`: tests

Tests for `Knot.Tube.IsGraphOf`, the banded knot of an element of the fundamental group, and for
the condition `Knot.Link.IsGraphOf` on its knot, which makes sense in every dimension.

* Banded knots: the banded structure is arbitrary, the condition bearing on the core of the band;
  in the product `S₂ × S¹` of a surface and the circle itself, charted over `ℝ³`, with the
  identity as identification, a banded knot is a banded knot of `γ` exactly when its core is the
  graph of a closed curve that represents `γ`;
  in the 3-torus, the product of the torus and the circle charted over `ℝ³`, an explicit band
  around the graph of the meridian of the torus is a banded knot of an element that the
  meridian represents, and only of elements of winding numbers `(1, 0)`: not of the trivial
  element, and not of the inverse of such an element; it is not one for a map that forgets the
  torus coordinate;
  in every 3-manifold diffeomorphic to `S² × S¹`, such as the product charted over `ℝ³`, a
  circle fibre with its product band is a banded knot of the trivial element and of no other; it
  is not one when the circle factor is run through backwards, nor for a map that forgets the
  sphere coordinate; the elements of which a banded knot is a banded knot form one conjugacy
  class, and the core of the band meets every fibre `S × {z}` in one point.

* Examples: the graph of every smooth closed curve is a knot of every element that the curve
  represents; the circle fibre `{x} × S¹` is the knot of the trivial element, and of no other
  element, in every manifold and so in the closed surfaces of every genus; in the torus
  `S¹ × S¹` the diagonal is the knot of the elements of winding number `1`; in the 3-torus the
  graph of the meridian of the torus is the knot of the elements of winding numbers `(1, 0)`.
* Non-examples: the reverse of a knot of an element is the knot of no element; a map that is
  not injective exhibits no knot, such as the map that forgets the first coordinate.
* Properties: the elements of which a given knot is a knot form one conjugacy class; the knot
  meets every fibre `S × {z}` in exactly one point; a knot of `γ` represents, in the fundamental
  group of the product, the elements that project to the conjugates of `γ` in the surface and to
  the generator of the circle; the notion is carried along diffeomorphisms; in the product
  itself it is the graph condition of the source.
-/

namespace Knot.Link.LoopGraphSanity

open scoped Manifold ContDiff
open FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {S : Type*} [TopologicalSpace S] [ChartedSpace G S]

/-! ### The product itself -/

/-- The source's form.  In the product `S × S¹` itself, with the identity as identification, a
knot is a knot of `γ` exactly when it is the graph `t ↦ (c (e^{it}), e^{it})` of a closed curve
`c` that represents `γ`. -/
theorem isGraphOf_id_iff (K : Link (J.prod (𝓡 1)) (S × Circle) 1) {x₀ : S}
    (γ : FundamentalGroup S x₀) :
    K.IsGraphOf J id γ ↔ ∃ c : C(Circle, S), RepresentsLoop γ c ∧
      ∀ t : ℝ, K 0 t = (c (Circle.exp t), Circle.exp t) :=
  ⟨fun h => h.2, fun h => ⟨⟨Diffeomorph.refl _ _ _, rfl⟩, h⟩⟩

/-- Example.  The graph of a smooth closed curve `c` in `S` is a knot of every element of the
fundamental group that `c` represents. -/
theorem isGraphOf_graphKnot [IsManifold J ∞ S] [T2Space S] (c : C(Circle, S))
    (hc : ContMDiff (𝓡 1) J ∞ c) {x₀ : S}
    {γ : FundamentalGroup S x₀} (hγ : RepresentsLoop γ c) :
    (graphKnot c hc).IsGraphOf J id γ :=
  (isGraphOf_id_iff _ γ).2 ⟨c, hγ, fun _ => rfl⟩

/-- Example.  The graph of a smooth closed curve `c` is a knot of the class of the loop
`t ↦ c (e^{2πit})` at the point `c 1`. -/
theorem isGraphOf_graphKnot_circleClass [IsManifold J ∞ S] [T2Space S] (c : C(Circle, S))
    (hc : ContMDiff (𝓡 1) J ∞ c) :
    (graphKnot c hc).IsGraphOf J id (circleClass c) :=
  isGraphOf_graphKnot c hc (representsLoop_circleClass c)

/-- A closed curve is determined by its graph. -/
theorem eq_of_graph_eq {c c' : C(Circle, S)}
    (h : ∀ t : ℝ, ((c (Circle.exp t), Circle.exp t) : S × Circle) =
      (c' (Circle.exp t), Circle.exp t)) : c = c' := by
  ext z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact congrArg Prod.fst (h t)

/-- Value.  The graph of a smooth closed curve `c` is a knot of exactly the elements that `c`
represents. -/
theorem isGraphOf_graphKnot_iff [IsManifold J ∞ S] [T2Space S] (c : C(Circle, S))
    (hc : ContMDiff (𝓡 1) J ∞ c) {x₀ : S}
    (γ : FundamentalGroup S x₀) :
    (graphKnot c hc).IsGraphOf J id γ ↔ RepresentsLoop γ c := by
  refine ⟨fun h => ?_, isGraphOf_graphKnot c hc⟩
  obtain ⟨c', hc', hK⟩ := (isGraphOf_id_iff _ γ).1 h
  have : c = c' := eq_of_graph_eq fun t => hK t
  rwa [this]

/-! ### The circle fibre -/

/-- Example and non-example.  The circle fibre `{x} × S¹`, the graph of the constant curve, is
the knot of the trivial element of the fundamental group at every base point that a path joins
to `x`, and of no other element. -/
theorem isGraphOf_fibre_iff [IsManifold J ∞ S] [T2Space S] (x : S) {x₀ : S}
    (γ : FundamentalGroup S x₀) :
    (graphKnot (J := J) (ContinuousMap.const Circle x) contMDiff_const).IsGraphOf J id γ ↔
      Joined x₀ x ∧ γ = 1 := by
  exact (isGraphOf_graphKnot_iff _ _ γ).trans (representsLoop_const_iff x)

/-- Example of the source's kind.  In the product of the closed surface of genus `g` with the
circle, for every `g`, the fibre over a point is the knot of the trivial element of the
fundamental group at that point, and of no other element. -/
theorem isGraphOf_fibre_standard_iff (g : ℕ) (x : Surface.standard g)
    (γ : FundamentalGroup (Surface.standard g) x) :
    (graphKnot (J := 𝓡 2) (ContinuousMap.const Circle x) contMDiff_const).IsGraphOf (𝓡 2) id γ ↔
      γ = 1 := by
  exact (isGraphOf_fibre_iff x γ).trans (and_iff_right (Joined.refl x))

/-! ### The torus -/

/-- Value.  In the torus `S¹ × S¹`, the diagonal `t ↦ (e^{it}, e^{it})`, the graph of the identity
map of the circle, is the knot of exactly the elements of winding number `1`: not of the trivial
element, and not of the elements of winding number `-1`. -/
theorem isGraphOf_diagonal_iff {z : Circle} (γ : FundamentalGroup Circle z) :
    (graphKnot (J := 𝓡 1) (ContinuousMap.id Circle) contMDiff_id).IsGraphOf (𝓡 1) id γ ↔
      Circle.fundamentalGroupEquiv z γ = Multiplicative.ofAdd 1 := by
  refine (isGraphOf_graphKnot_iff _ _ γ).trans ?_
  rw [Circle.representsLoop_iff, Circle.degree_id]

/-! ### A closed surface: the torus `S¹ × S¹`, in the 3-torus -/

/-- Example on a closed surface, with a non-trivial element.  In the 3-torus, the product of the
torus `S¹ × S¹` with the circle, the graph `t ↦ ((e^{it}, 1), e^{it})` of the meridian is the knot
of the class of the meridian loop. -/
theorem isGraphOf_meridian :
    (graphKnot meridian contMDiff_meridian).IsGraphOf ((𝓡 1).prod (𝓡 1)) id
      (circleClass meridian) :=
  isGraphOf_graphKnot_circleClass meridian contMDiff_meridian

/-- Value.  An element of the fundamental group of the torus of which the graph of the meridian
is the knot has winding number `1` around the first circle and `0` around the second; so it is not
the trivial element, nor the class of the longitude. -/
theorem winding_of_isGraphOf_meridian {a b : Circle}
    {γ : FundamentalGroup (Circle × Circle) (a, b)}
    (h : (graphKnot meridian contMDiff_meridian).IsGraphOf ((𝓡 1).prod (𝓡 1)) id γ) :
    Circle.fundamentalGroupEquiv a (FundamentalGroup.map ContinuousMap.fst (a, b) γ) =
        Multiplicative.ofAdd 1 ∧
      Circle.fundamentalGroupEquiv b (FundamentalGroup.map ContinuousMap.snd (a, b) γ) =
        Multiplicative.ofAdd 0 := by
  have hγ := (isGraphOf_graphKnot_iff _ _ γ).1 h
  have h1 : ContinuousMap.fst.comp meridian = ContinuousMap.id Circle := rfl
  have h2 : ContinuousMap.snd.comp meridian = ContinuousMap.const Circle 1 := rfl
  refine ⟨?_, ?_⟩
  · have := hγ.map ContinuousMap.fst
    rw [h1, Circle.representsLoop_iff, Circle.degree_id] at this
    exact this
  · have := hγ.map ContinuousMap.snd
    rw [h2, Circle.representsLoop_iff, Circle.degree_const] at this
    exact this

/-- Non-example.  The graph of the meridian of the torus is not the knot of the trivial
element. -/
theorem not_isGraphOf_meridian_one (a b : Circle) :
    ¬ (graphKnot meridian contMDiff_meridian).IsGraphOf ((𝓡 1).prod (𝓡 1)) id
      (1 : FundamentalGroup (Circle × Circle) (a, b)) := by
  intro h
  have h1 := (winding_of_isGraphOf_meridian h).1
  have h0 : Circle.fundamentalGroupEquiv a (FundamentalGroup.map ContinuousMap.fst (a, b)
      (1 : FundamentalGroup (Circle × Circle) (a, b))) = 1 :=
    (congrArg (Circle.fundamentalGroupEquiv a)
      (map_one (FundamentalGroup.map ContinuousMap.fst (a, b)))).trans (map_one _)
  have h2 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd (h0.symm.trans h1)
  exact absurd h2 (by decide)

/-! ### Non-examples -/

/-- Non-example.  A knot of an element runs around the circle factor counterclockwise: its
reverse is the knot of no element. -/
theorem not_isGraphOf_reverse {K : Link I M 1} {φ : M → S × Circle} {x₀ x₁ : S}
    {γ : FundamentalGroup S x₀} (h : K.IsGraphOf J φ γ) (γ' : FundamentalGroup S x₁) :
    ¬ K.reverse.IsGraphOf J φ γ' := by
  rintro ⟨-, c', -, h'⟩
  obtain ⟨-, c, -, hK⟩ := h
  have h1 : φ (K 0 (-(Real.pi / 2))) = (c' (Circle.exp (Real.pi / 2)), Circle.exp (Real.pi / 2)) :=
    h' (Real.pi / 2)
  have h2 := congrArg Prod.snd ((hK (-(Real.pi / 2))).symm.trans h1)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
  have hpi := Real.pi_pos
  have h3 : (-1 : ℝ) = 2 * m := by
    have : -Real.pi = 2 * m * Real.pi := by linarith
    have h4 : (-1 : ℝ) * Real.pi = 2 * m * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' h4
  have h5 : ((-1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; exact h3
  have h6 : (-1 : ℤ) = 2 * m := by exact_mod_cast h5
  omega

/-- Non-example.  The identification with the product is a bijection: a map that is not injective
exhibits no knot. -/
theorem not_isGraphOf_of_not_injective {K : Link I M 1} {φ : M → S × Circle} {x₀ : S}
    (γ : FundamentalGroup S x₀) (hφ : ¬ Function.Injective φ) : ¬ K.IsGraphOf J φ γ := by
  rintro ⟨⟨ψ, rfl⟩, -⟩
  exact hφ ψ.injective

/-- Non-example.  In the torus `S¹ × S¹`, the map `(w, z) ↦ (1, z)` that forgets the first
coordinate carries the fibre `{1} × S¹` to the graph of a constant curve, but it is no
identification with the product: for it, the fibre is not the knot of the trivial element. -/
theorem not_isGraphOf_forget :
    ¬ (graphKnot (J := 𝓡 1) (ContinuousMap.const Circle (1 : Circle)) contMDiff_const).IsGraphOf
      (𝓡 1) (fun p : Circle × Circle => ((1 : Circle), p.2)) (1 : FundamentalGroup Circle 1) := by
  apply not_isGraphOf_of_not_injective
  intro hinj
  have h : ((1 : Circle), (1 : Circle)) = (Circle.exp Real.pi, (1 : Circle)) := hinj rfl
  have h1 : Circle.exp 0 = Circle.exp Real.pi := by
    rw [Circle.exp_zero]
    exact congrArg Prod.fst h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hpi := Real.pi_pos
  have h3 : (-1 : ℝ) = 2 * m := by
    have h4 : (-1 : ℝ) * Real.pi = 2 * m * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' h4
  have h5 : ((-1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; exact h3
  have h6 : (-1 : ℤ) = 2 * m := by exact_mod_cast h5
  omega

/-! ### Properties -/

/-- Property.  The elements of which a given knot is a knot form a full conjugacy class: given one
of them, the others are its conjugates. -/
theorem isGraphOf_iff_isConj {K : Link I M 1} {φ : M → S × Circle} {x₀ : S}
    {γ γ' : FundamentalGroup S x₀} (h : K.IsGraphOf J φ γ) :
    K.IsGraphOf J φ γ' ↔ IsConj γ γ' := by
  obtain ⟨hφ, c, hc, hK⟩ := h
  constructor
  · rintro ⟨-, c', hc', hK'⟩
    have : c = c' := eq_of_graph_eq fun t => (hK t).symm.trans (hK' t)
    rw [← this] at hc'
    exact hc.iff_isConj.1 hc'
  · intro hconj
    exact ⟨hφ, c, hc.iff_isConj.2 hconj, hK⟩

/-- Property.  Conjugate elements have the same knots. -/
theorem isGraphOf_conj_iff (K : Link I M 1) (φ : M → S × Circle) {x₀ : S}
    (a γ : FundamentalGroup S x₀) :
    K.IsGraphOf J φ (a * γ * a⁻¹) ↔ K.IsGraphOf J φ γ := by
  constructor
  · rintro ⟨hφ, c, hc, hK⟩
    have := hc.conj a⁻¹
    rw [show a⁻¹ * (a * γ * a⁻¹) * a⁻¹⁻¹ = γ by group] at this
    exact ⟨hφ, c, this, hK⟩
  · rintro ⟨hφ, c, hc, hK⟩
    exact ⟨hφ, c, hc.conj a, hK⟩

/-- Property.  A knot of an element meets every fibre `S × {z}` of the product in exactly one
point. -/
theorem existsUnique_mem_carrier_snd_eq {K : Link I M 1} {φ : M → S × Circle} {x₀ : S}
    {γ : FundamentalGroup S x₀} (h : K.IsGraphOf J φ γ) (z : Circle) :
    ∃! p : M, p ∈ K.carrier ∧ (φ p).2 = z := by
  obtain ⟨-, c, -, hK⟩ := h
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨K 0 t, ⟨Set.mem_iUnion.2 ⟨0, t, rfl⟩, by rw [hK t]⟩, ?_⟩
  rintro p ⟨hp, hpz⟩
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hp
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [hK s] at hpz
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hpz
  rw [hm]
  exact (K.periodic 0).int_mul m t

/-- Property.  The class of a knot of `γ` in the fundamental group of the product: an element of
the fundamental group of `S × S¹` that represents the knot, as a closed curve, projects to a
conjugate of `γ` in the fundamental group of `S`, and to the generator of winding number `1` in
that of the circle. -/
theorem isConj_map_fst_and_map_snd {K : Link I M 1} {φ : M → S × Circle} {x₀ : S}
    {γ : FundamentalGroup S x₀} (h : K.IsGraphOf J φ γ) (q : C(Circle, S × Circle))
    (hq : ∀ t : ℝ, q (Circle.exp t) = φ (K 0 t)) {z₀ : Circle}
    (g : FundamentalGroup (S × Circle) (x₀, z₀)) (hg : RepresentsLoop g q) :
    IsConj γ (FundamentalGroup.map ContinuousMap.fst (x₀, z₀) g) ∧
      Circle.fundamentalGroupEquiv z₀ (FundamentalGroup.map ContinuousMap.snd (x₀, z₀) g) =
        Multiplicative.ofAdd 1 := by
  obtain ⟨-, c, hc, hK⟩ := h
  have hq' : ∀ z : Circle, q z = (c z, z) := by
    intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hq t, hK t]
  have h1 : ContinuousMap.fst.comp q = c := by
    ext z
    show (q z).1 = c z
    rw [hq' z]
  have h2 : ContinuousMap.snd.comp q = ContinuousMap.id Circle := by
    ext z
    show ((q z).2 : ℂ) = z
    rw [hq' z]
  refine ⟨?_, ?_⟩
  · have := hg.map ContinuousMap.fst
    rw [h1] at this
    exact hc.iff_isConj.1 this
  · have := hg.map ContinuousMap.snd
    rw [h2, Circle.representsLoop_iff, Circle.degree_id] at this
    exact this

/-- Property.  The notion is carried along diffeomorphisms: if a diffeomorphism `e` from `M'`
onto `M` carries the knot `K'` to the knot `K`, then `K'` is a knot of `γ` for the identification
`φ ∘ e` exactly when `K` is one for `φ`. -/
theorem isGraphOf_comp_diffeomorph_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] (e : M' ≃ₘ^∞⟮I', I⟯ M) {K' : Link I' M' 1}
    {K : Link I M 1} (hK : ∀ t, e (K' 0 t) = K 0 t) (φ : M → S × Circle) {x₀ : S}
    (γ : FundamentalGroup S x₀) :
    K'.IsGraphOf J (φ ∘ e) γ ↔ K.IsGraphOf J φ γ := by
  constructor
  · rintro ⟨⟨ψ, hψ⟩, c, hc, h⟩
    refine ⟨⟨e.symm.trans ψ, ?_⟩, c, hc, fun t => ?_⟩
    · funext p
      show ψ (e.symm p) = φ p
      rw [hψ]
      show φ (e (e.symm p)) = φ p
      rw [e.apply_symm_apply]
    · rw [← hK t]
      exact h t
  · rintro ⟨⟨ψ, hψ⟩, c, hc, h⟩
    refine ⟨⟨e.trans ψ, ?_⟩, c, hc, fun t => ?_⟩
    · funext p
      show ψ (e p) = φ (e p)
      rw [hψ]
    · show φ (e (K' 0 t)) = _
      rw [hK t]
      exact h t

/-! ### Banded knots -/

section Banded

open Metric

variable {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃]

/-- The source's form, with the band.  A banded knot is a banded knot of `γ` exactly when the
identification is a diffeomorphism that carries the core `t ↦ TK 0 (t, 0)` of the band to the
graph `t ↦ (c (e^{it}), e^{it})` of a closed curve `c` that represents `γ`. -/
theorem tube_isGraphOf_iff_core {K : Link (𝓡 3) M₃ 1} (TK : Knot.Tube K) (φ : M₃ → S × Circle)
    {x₀ : S} (γ : FundamentalGroup S x₀) :
    TK.IsGraphOf J φ γ ↔ (∃ ψ : M₃ ≃ₘ^∞⟮𝓡 3, J.prod (𝓡 1)⟯ S × Circle, ⇑ψ = φ) ∧
      ∃ c : C(Circle, S), RepresentsLoop γ c ∧
        ∀ t : ℝ, φ (TK 0 (t, 0)) = (c (Circle.exp t), Circle.exp t) := by
  simp only [Knot.Tube.IsGraphOf, Link.IsGraphOf, TK.core]

/-- A linear isomorphism of the model `ℝ² × ℝ¹` of a product of a surface and the circle onto
`ℝ³`. -/
noncomputable abbrev prodLin :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The linear isomorphism `prodLin` of `ℝ² × ℝ¹` onto `ℝ³`, as a change of charts. -/
noncomputable abbrev prodModel :
    OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace ℝ (Fin 3)) :=
  prodLin.toHomeomorph.toOpenPartialHomeomorph

/-- The change of charts `prodModel` is defined everywhere. -/
theorem chartAt_mem_source_prodModel (S₂ : Type*) [TopologicalSpace S₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₂] (x : S₂ × Circle) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) x x ∈
      prodModel.source :=
  Set.mem_univ _

/-- The product `S₂ × S¹` of a surface and the circle as a 3-manifold: the same points, charted
over `ℝ³` through a linear isomorphism of `ℝ² × ℝ¹` onto `ℝ³`. -/
noncomputable abbrev ProdCircle (S₂ : Type*) [TopologicalSpace S₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₂] : Type _ :=
  Manifold.ModelChange prodModel (S₂ × Circle) (chartAt_mem_source_prodModel S₂)

/-- The points of the 3-manifold `ProdCircle S₂` are the points of `S₂ × S¹`: the identity. -/
noncomputable abbrev ProdCircle.toProd (S₂ : Type*) [TopologicalSpace S₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₂] : ProdCircle S₂ → S₂ × Circle :=
  (Manifold.ModelChange.equiv prodModel (S₂ × Circle) (chartAt_mem_source_prodModel S₂)).symm

/-- The source's product.  In the product `S₂ × S¹` of a surface and the circle itself, taken as
a 3-manifold with the same points (`ProdCircle S₂`, charted over `ℝ³` through a linear
isomorphism of `ℝ² × ℝ¹` onto `ℝ³`) and identified with `S₂ × S¹` by the identity, a banded
knot is a banded knot of `γ` exactly when its core is the knot `t ↦ (c (e^{it}), e^{it})` of a
closed curve `c` that represents `γ`, whatever the band. -/
theorem tube_isGraphOf_prodCircle_iff {S₂ : Type*} [TopologicalSpace S₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₂] [IsManifold (𝓡 2) ∞ S₂]
    {K : Link (𝓡 3) (ProdCircle S₂) 1} (TK : Knot.Tube K) {x₀ : S₂}
    (γ : FundamentalGroup S₂ x₀) :
    TK.IsGraphOf (𝓡 2) (ProdCircle.toProd S₂) γ ↔
      ∃ c : C(Circle, S₂), RepresentsLoop γ c ∧
        ∀ t : ℝ, ProdCircle.toProd S₂ (TK 0 (t, 0)) = (c (Circle.exp t), Circle.exp t) := by
  rw [tube_isGraphOf_iff_core]
  refine and_iff_right ?_
  have hψ : ContMDiffOn ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ prodModel prodModel.source :=
    Manifold.contMDiffOn_of_model_eq (Φ := prodLin) (U := Set.univ)
      prodLin.continuous.continuousOn prodLin.contDiff.contDiffOn (Set.subset_univ _)
      fun x _ => rfl
  have hψ' : ContMDiffOn (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ prodModel.symm prodModel.target :=
    Manifold.contMDiffOn_of_model_eq (Φ := prodLin.symm) (U := Set.univ)
      prodLin.symm.continuous.continuousOn prodLin.symm.contDiff.contDiffOn (Set.subset_univ _)
      fun x _ => rfl
  exact ⟨(Manifold.ModelChange.diffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) hψ hψ' (S₂ × Circle)
    (chartAt_mem_source_prodModel S₂)).symm, rfl⟩

/-- Property.  The banded structure is arbitrary: two bands on the same knot are banded knots of
the same elements. -/
theorem tube_isGraphOf_congr {K : Link (𝓡 3) M₃ 1} (TK TK' : Knot.Tube K) (φ : M₃ → S × Circle)
    {x₀ : S} (γ : FundamentalGroup S x₀) : TK.IsGraphOf J φ γ ↔ TK'.IsGraphOf J φ γ :=
  Iff.rfl

/-- Property.  The elements of which a given banded knot is a banded knot form a full conjugacy
class. -/
theorem tube_isGraphOf_iff_isConj {K : Link (𝓡 3) M₃ 1} {TK : Knot.Tube K} {φ : M₃ → S × Circle}
    {x₀ : S} {γ γ' : FundamentalGroup S x₀} (h : TK.IsGraphOf J φ γ) :
    TK.IsGraphOf J φ γ' ↔ IsConj γ γ' :=
  isGraphOf_iff_isConj h

/-- Property.  The core of a banded knot of an element meets every fibre `S × {z}` of the product
in exactly one point: the points of the core over `z` are the `TK 0 (t, 0)` with `e^{it} = z`,
and they are one point. -/
theorem tube_existsUnique_core_snd_eq {K : Link (𝓡 3) M₃ 1} {TK : Knot.Tube K}
    {φ : M₃ → S × Circle} {x₀ : S} {γ : FundamentalGroup S x₀} (h : TK.IsGraphOf J φ γ)
    (z : Circle) : ∃! p : M₃, (∃ t : ℝ, p = TK 0 (t, 0)) ∧ (φ p).2 = z := by
  obtain ⟨p, ⟨hp, hpz⟩, huniq⟩ := existsUnique_mem_carrier_snd_eq h z
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hp
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  refine ⟨K 0 s, ⟨⟨s, (TK.core 0 s).symm⟩, hpz⟩, ?_⟩
  rintro q ⟨⟨t, rfl⟩, hq⟩
  rw [TK.core 0 t] at hq ⊢
  exact huniq _ ⟨Set.mem_iUnion.2 ⟨0, t, rfl⟩, hq⟩

/-- Value.  Let `φ` be a diffeomorphism of a 3-manifold `M₃` onto `S¹ × S²`, and let `TK` be a
product band around a circle fibre, the point with the circle coordinate `t` and the disc
coordinate `w` going to `(e^{it}, ψ w)`.  For the identification of `M₃` with `S² × S¹` that
exchanges the two coordinates, it is a banded knot of the trivial element of the fundamental
group of the sphere at `ψ 0`, and of no other element. -/
theorem tube_isGraphOf_fibre_iff
    (φ : M₃ ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {K : Link (𝓡 3) M₃ 1} (TK : Knot.Tube K) (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hψ : ∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w))
    (γ : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ψ 0)) :
    TK.IsGraphOf (𝓡 2) (Prod.swap ∘ φ) γ ↔ γ = 1 := by
  have hK : ∀ t : ℝ, (Prod.swap ∘ φ) (K 0 t) = (ψ 0, Circle.exp t) := fun t => by
    rw [← TK.core 0 t, Function.comp_apply, hψ t 0, Prod.swap_prod_mk]
  constructor
  · rintro ⟨-, c, hc, h⟩
    have hconst : c = ContinuousMap.const Circle (ψ 0) := by
      ext1 z
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact (congrArg Prod.fst ((h t).symm.trans (hK t)))
    rw [hconst] at hc
    exact ((representsLoop_const_iff (ψ 0)).1 hc).2
  · rintro rfl
    exact ⟨⟨φ.trans (Diffeomorph.prodComm (𝓡 1) (𝓡 2) Circle
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞), rfl⟩,
      ContinuousMap.const Circle (ψ 0),
      (representsLoop_const_iff (ψ 0)).2 ⟨Joined.refl _, rfl⟩, hK⟩

/-- Example of the source's kind, with its band.  In every oriented 3-manifold `(M₃, o)` with a
diffeomorphism `φ` onto `S¹ × S²` there is a banded knot, a circle fibre with a product band,
which for the identification of `M₃` with `S² × S¹` is a banded knot of the trivial element of
the fundamental group of the sphere, and of no other element. -/
theorem exists_tube_isGraphOf_iff_eq_one [IsManifold (𝓡 3) ∞ M₃]
    (o : Manifold.Orientation (𝓡 3) M₃)
    (φ : M₃ ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (K : Link (𝓡 3) M₃ 1) (TK : Knot.Tube K) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∀ γ : FundamentalGroup _ x, TK.IsGraphOf (𝓡 2) (Prod.swap ∘ φ) γ ↔ γ = 1 := by
  obtain ⟨K, TK, ψ, hψ, -⟩ := WRT.exists_isLinkTrace_circle_prod_sphere_fibre o φ
  exact ⟨K, TK, ψ 0, tube_isGraphOf_fibre_iff φ TK ψ hψ⟩

/-- Example of the source's kind, a closed surface times the circle.  The product `S¹ × S²`
charted over `ℝ³`, identified with `S² × S¹` by the exchange of the two coordinates, contains a
banded knot of the trivial element of the fundamental group of the sphere. -/
theorem exists_tube_isGraphOf_circleSphere :
    ∃ (K : Link (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere) 1) (TK : Knot.Tube K)
      (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      TK.IsGraphOf (𝓡 2) (Prod.swap ∘ (Manifold3.CircleSphere.ofProd.trans
        (Manifold.OverEuclidean.diffeomorph 3 Manifold3.CircleSphere ∞)).symm)
        (1 : FundamentalGroup _ x) := by
  obtain ⟨K, TK, x, h⟩ := exists_tube_isGraphOf_iff_eq_one
    (Manifold.OverEuclidean.orientation 3 Manifold3.CircleSphere.orientation)
    (Manifold3.CircleSphere.ofProd.trans
      (Manifold.OverEuclidean.diffeomorph 3 Manifold3.CircleSphere ∞)).symm
  exact ⟨K, TK, x, (h 1).2 rfl⟩

/-- Non-example.  A banded knot of an element runs around the circle factor counterclockwise: a
product band around a circle fibre is a banded knot of no element when the circle factor of the
identification is read backwards. -/
theorem not_tube_isGraphOf_fibre_inv
    (φ : M₃ ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {K : Link (𝓡 3) M₃ 1} (TK : Knot.Tube K) (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hψ : ∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w))
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (γ : FundamentalGroup _ x) :
    ¬ TK.IsGraphOf (𝓡 2) (fun m => ((φ m).2, (φ m).1⁻¹)) γ := by
  rintro ⟨-, c, -, h⟩
  have h1 := congrArg Prod.snd (h (Real.pi / 2))
  rw [← TK.core 0 (Real.pi / 2)] at h1
  simp only [hψ] at h1
  rw [← Circle.exp_neg] at h1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hpi := Real.pi_pos
  have h3 : (-1 : ℝ) = 2 * m := by
    have h4 : (-1 : ℝ) * Real.pi = 2 * m * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' h4
  have h5 : ((-1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; exact h3
  have h6 : (-1 : ℤ) = 2 * m := by exact_mod_cast h5
  omega

/-- Non-example.  The identification with the product is a diffeomorphism: for the map that
forgets the sphere coordinate, which still carries the core of a product band around a circle
fibre to the graph of a constant curve, the band is a banded knot of no element. -/
theorem not_tube_isGraphOf_fibre_forget
    (φ : M₃ ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {K : Link (𝓡 3) M₃ 1} (TK : Knot.Tube K)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (γ : FundamentalGroup _ x) :
    ¬ TK.IsGraphOf (𝓡 2) (fun m => (x, (φ m).1)) γ := by
  apply not_isGraphOf_of_not_injective
  intro hinj
  have h := hinj (a₁ := φ.symm (1, x)) (a₂ := φ.symm (1, -x)) (by simp)
  have h2 : ((1 : Circle), x) = (1, -x) := by
    simpa using congrArg φ h
  have h3 : (x : EuclideanSpace ℝ (Fin 3)) = -x :=
    congrArg (fun q => (q.2 : EuclideanSpace ℝ (Fin 3))) h2
  have h4 : (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h3]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have h5 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere x
  rw [h4, norm_zero] at h5
  exact zero_ne_one h5

/-! ### A banded knot of a non-trivial element, in the 3-torus -/

/-- Example on a closed surface, with a non-trivial element and an explicit band.  In the 3-torus
`Knot.Torus3`, the product `(S¹ × S¹) × S¹` of the torus and the circle charted over `ℝ³` and
identified with the product by the identity, the band `Knot.meridianBand`, whose point with the
circle coordinate `t` and the disc coordinate `w = a + b i` is
`((e^{i (t + arctan a)}, e^{i arctan b}), e^{it})`, is a band around the graph
`t ↦ ((e^{it}, 1), e^{it})` of the meridian `z ↦ (z, 1)` of the torus; it is a banded knot of an
element of the fundamental group of the torus that the meridian represents. -/
theorem tube_isGraphOf_meridianBand :
    (∀ (t : ℝ) (w : ℂ), Torus3.ofProd.symm (meridianBand 0 (t, w)) =
        ((Circle.exp (t + Real.arctan w.re), Circle.exp (Real.arctan w.im)), Circle.exp t)) ∧
      (∀ z : Circle, meridian z = (z, 1)) ∧
      ∃ γ : FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle)),
        RepresentsLoop γ meridian ∧
          meridianBand.IsGraphOf ((𝓡 1).prod (𝓡 1)) Torus3.ofProd.symm γ :=
  ⟨meridianBand_apply, fun _ => rfl, circleClass meridian, representsLoop_circleClass meridian,
    ⟨Torus3.ofProd.symm, rfl⟩, meridian, representsLoop_circleClass meridian,
    fun _ => Torus3.ofProd.symm_apply_apply _⟩

/-- Value.  An element of the fundamental group of the torus of which the band around the graph
of the meridian is a banded knot has winding number `1` around the first circle and `0` around
the second: it is not the trivial element, nor the class of the longitude, nor the inverse of the
class of the meridian. -/
theorem tube_winding_of_isGraphOf_meridianBand {a b : Circle}
    {γ : FundamentalGroup (Circle × Circle) (a, b)}
    (h : meridianBand.IsGraphOf ((𝓡 1).prod (𝓡 1)) Torus3.ofProd.symm γ) :
    Circle.fundamentalGroupEquiv a (FundamentalGroup.map ContinuousMap.fst (a, b) γ) =
        Multiplicative.ofAdd 1 ∧
      Circle.fundamentalGroupEquiv b (FundamentalGroup.map ContinuousMap.snd (a, b) γ) =
        Multiplicative.ofAdd 0 :=
  winding_of_isGraphOf_meridian
    ((isGraphOf_comp_diffeomorph_iff Torus3.ofProd.symm (K' := meridianKnot)
      (K := graphKnot meridian contMDiff_meridian)
      (fun _ => Torus3.ofProd.symm_apply_apply _) id γ).1 h)

/-- Non-example.  The direction of the loop matters: the band around the graph of the meridian
is not a banded knot of the inverse of an element of which it is a banded knot. -/
theorem not_tube_isGraphOf_meridianBand_inv {a b : Circle}
    {γ : FundamentalGroup (Circle × Circle) (a, b)}
    (h : meridianBand.IsGraphOf ((𝓡 1).prod (𝓡 1)) Torus3.ofProd.symm γ) :
    ¬ meridianBand.IsGraphOf ((𝓡 1).prod (𝓡 1)) Torus3.ofProd.symm γ⁻¹ := by
  intro h'
  have h1 := (tube_winding_of_isGraphOf_meridianBand h').1
  have h2 := (tube_winding_of_isGraphOf_meridianBand h).1
  have e1 : FundamentalGroup.map ContinuousMap.fst (a, b) γ⁻¹ =
      (FundamentalGroup.map ContinuousMap.fst (a, b) γ)⁻¹ := map_inv _ _
  have e2 := ((congrArg (Circle.fundamentalGroupEquiv a) e1).trans (map_inv _ _)).trans
    (congrArg Inv.inv h2)
  have h3 : (1 : ℤ) = -1 := congrArg Multiplicative.toAdd (h1.symm.trans e2)
  exact absurd h3 (by decide)

/-- Non-example.  The band around the graph of the meridian is not a banded knot of the trivial
element. -/
theorem not_tube_isGraphOf_meridianBand_one (a b : Circle) :
    ¬ meridianBand.IsGraphOf ((𝓡 1).prod (𝓡 1)) Torus3.ofProd.symm
      (1 : FundamentalGroup (Circle × Circle) (a, b)) := by
  intro h
  have h1 := (tube_winding_of_isGraphOf_meridianBand h).1
  have h0 : Circle.fundamentalGroupEquiv a (FundamentalGroup.map ContinuousMap.fst (a, b)
      (1 : FundamentalGroup (Circle × Circle) (a, b))) = 1 :=
    (congrArg (Circle.fundamentalGroupEquiv a)
      (map_one (FundamentalGroup.map ContinuousMap.fst (a, b)))).trans (map_one _)
  have h2 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd (h0.symm.trans h1)
  exact absurd h2 (by decide)

/-- Non-example.  The identification with the product is a diffeomorphism: for the map that
forgets the torus coordinate, which still carries the core of the band around the graph of the
meridian to the graph of a constant curve, the band is a banded knot of no element. -/
theorem not_tube_isGraphOf_meridianBand_forget {x : Circle × Circle}
    (γ : FundamentalGroup (Circle × Circle) x) :
    ¬ meridianBand.IsGraphOf ((𝓡 1).prod (𝓡 1))
      (fun m : Torus3 => (x, (Torus3.ofProd.symm m).2)) γ := by
  apply not_isGraphOf_of_not_injective
  intro hinj
  have h := hinj (a₁ := Torus3.ofProd ((1, 1), 1))
    (a₂ := Torus3.ofProd ((Circle.exp Real.pi, 1), 1)) (by simp)
  have h1 : Circle.exp 0 = Circle.exp Real.pi := by
    rw [Circle.exp_zero]
    exact congrArg (fun q : (Circle × Circle) × Circle => q.1.1) (Torus3.ofProd.injective h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hpi := Real.pi_pos
  have h3 : (-1 : ℝ) = 2 * m := by
    have h4 : (-1 : ℝ) * Real.pi = 2 * m * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' h4
  have h5 : ((-1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; exact h3
  have h6 : (-1 : ℤ) = 2 * m := by exact_mod_cast h5
  omega

/-- Non-example.  The identification with the product is smooth: composed with the shear
`((a, b), z) ↦ ((g z * a, b), z)` of the 3-torus, a `C¹` diffeomorphism that still carries the core
of the band around the graph of the meridian to the graph of a closed curve, the band is a banded
knot of no element. -/
theorem not_tube_isGraphOf_meridianBand_roughShear {x : Circle × Circle}
    (γ : FundamentalGroup (Circle × Circle) x) :
    ¬ meridianBand.IsGraphOf ((𝓡 1).prod (𝓡 1))
      (fun m : Torus3 => roughShear (Torus3.ofProd.symm m)) γ := by
  rintro ⟨⟨ψ, hψ⟩, -⟩
  exact not_contMDiff_roughShear ((ψ.contMDiff.comp Torus3.ofProd.contMDiff).congr fun p => by
    rw [Function.comp_apply, hψ]
    exact congrArg roughShear (Torus3.ofProd.symm_apply_apply p).symm)

end Banded

end Knot.Link.LoopGraphSanity
