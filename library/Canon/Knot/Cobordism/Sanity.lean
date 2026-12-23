import Canon.Knot.Cobordism
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismStack
import Canon.Knot.Complement
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Knot.Cobordism.CylinderChart
import Canon.Lemmas.Knot.Cobordism.Examples
import Canon.Lemmas.Knot.Cobordism.FullTurn
import Canon.Lemmas.Knot.Cobordism.InvertedTorus
import Canon.Lemmas.Knot.Cobordism.SwapTrack
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Knot.NonSmoothCurve
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Tests for link cobordisms

* The exterior product of two forms is the determinant on the standard basis of the plane, and
  the identity parametrizes the plane positively while the swap of the coordinates does not.
* The cylinder over a link `L` is a link cobordism from `L` to `L`, with surface `L × [0, 1]`,
  oriented by the velocity of `L` followed by the direction of the interval; it is not a link
  cobordism from `L` to the empty link.
* The oriented boundary of a link cobordism from `L₀` to `L₁` is `L₀` minus `L₁`: with the
  outward normal first, `L₀` carries the orientation of the boundary and `L₁` the opposite one.
* The birth and the death of a circle are link cobordisms between the empty link and the round
  unknot: one point at the height `1 / 2`, round circles on one side of it, nothing on the other.
* A surface that is not compact is not a link cobordism: a whole plane at the height `1 / 2` is
  not one between empty links.
* The track of an isotopy of links is a link cobordism whose slice at the time `t` is the link of
  that time.
* Two positive parametrizations through one point orient the tangent plane in the same way.
* The orientation is a datum of the whole surface: the cylinder over a link `L` carries no link
  cobordism from `L` to the reverse of `L`, and two cobordisms that differ only in the orientation
  of a closed component need not be isotopic.
* The surface of a link cobordism is compact, its slices at the heights `0` and `1` are the two
  links, near which it is a product, and isotopic link cobordisms have homeomorphic surfaces.
* Isotopy of link cobordisms is an equivalence relation.
* The cylinder over the round unknot is not isotopic to the death of the circle followed by its
  birth: the first surface is connected, and the second one has no point at the height `1 / 2`.
* The cylinder over the Hopf link is not isotopic to the track of a full turn of this link, though a
  diffeomorphism that fixes both ends carries one onto the other: an isotopy starts at the identity
  and fixes both ends all the time.
-/

namespace Knot

open scoped Manifold ContDiff

section Wedge

/-- Value. On the standard basis of the plane the exterior product of the two coordinate forms
is `1`. -/
theorem wedge_fst_snd_basis :
    wedge (ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) (0, 1) = 1 := by
  simp [wedge]

/-- Value. The exterior product of the two coordinate forms of the plane is the determinant. -/
theorem wedge_fst_snd_det (a b c d : ℝ) :
    wedge (ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ) (a, c) (b, d) =
      a * d - b * c := by
  simp [wedge]

/-- Property. The exterior product is antisymmetric in the two vectors. -/
theorem wedge_antisymm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (u w : E) : wedge ab u w = -wedge ab w u := by
  simp only [wedge]
  ring

/-- Property. The exterior product vanishes on a pair of equal vectors. -/
theorem wedge_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (u : E) : wedge ab u u = 0 := by
  simp only [wedge]
  ring

/-- Property. The exterior product is linear in the first vector. -/
theorem wedge_add_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (a b : ℝ) (u u' w : E) :
    wedge ab (a • u + b • u') w = a * wedge ab u w + b * wedge ab u' w := by
  simp only [wedge, map_add, map_smul, smul_eq_mul]
  ring

end Wedge

section Charts

/-- Example. The identity is a positive parametrization of the plane for the pair of the
coordinate forms. -/
theorem isPositiveChart_id :
    IsPositiveChart (Set.univ : Set (ℝ × ℝ))
      (fun _ => (ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ)) Set.univ id := by
  refine ⟨isOpen_univ, contDiff_id.contDiffOn, Function.injective_id.injOn,
    fun V' _ hV' => ⟨V', hV', by simp⟩, fun q _ => ?_⟩
  rw [fderiv_id]
  simp [wedge]

/-- Non-example. The swap of the coordinates parametrizes the plane, but not positively for the
pair of the coordinate forms: it reverses the orientation. -/
theorem not_isPositiveChart_swap :
    ¬ IsPositiveChart (Set.univ : Set (ℝ × ℝ))
      (fun _ => (ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ)) Set.univ
      Prod.swap := by
  intro h
  have h0 := h.2.2.2.2 (0, 0) (Set.mem_univ _)
  have hd : HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  rw [hd.fderiv] at h0
  simp [wedge] at h0
  exact absurd h0 (by norm_num)

/-- Non-example. The shear `(x, y) ↦ (x, y + sin x |sin x|)` is a bijection of the plane with
a continuous positive differential, and it is not a positive parametrization: pieces of a link
cobordism are smooth, and this map is not twice differentiable on the axis `x = 0`. -/
theorem not_isPositiveChart_rough :
    ¬ IsPositiveChart (Set.univ : Set (ℝ × ℝ))
      (fun _ => (ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ)) Set.univ
      fun q => (q.1, q.2 + roughHeight q.1) := by
  intro h
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, q.2 + roughHeight q.1) :=
    contDiffOn_univ.1 h.2.1
  have h2 : ContDiff ℝ ∞ roughHeight := by
    simpa [Function.comp_def] using
      (contDiff_snd.comp h1).comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  exact not_contDiff_two_roughHeight (h2.of_le (WithTop.coe_le_coe.2 le_top))

/-- The pieces of a link cobordism are smooth: the shear of `not_isPositiveChart_rough` is no
piece, and every point of a link cobordism lies in a piece whose parametrization has derivatives
of all orders. -/
theorem linkCobordism_pieces_smooth :
    (¬ IsPositiveChart (Set.univ : Set (ℝ × ℝ))
        (fun _ => (ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ)) Set.univ
        fun q => (q.1, q.2 + roughHeight q.1)) ∧
      ∀ {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
        {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
        (S : LinkCobordism L₀ L₁), ∀ p ∈ S.carrier,
          ∃ V φ, IsPositiveChart S.carrier S.coframe V φ ∧ ContDiffOn ℝ ∞ φ V ∧ p ∈ φ '' V :=
  ⟨not_isPositiveChart_rough, fun S p hp =>
    let ⟨V, φ, h, hV⟩ := S.exists_chart' p hp
    ⟨V, φ, h, h.2.1, hV⟩⟩

/-- Non-example. A constant map is not a parametrization of a piece of a surface. -/
theorem not_isPositiveChart_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (p : E) :
    ¬ IsPositiveChart S c Set.univ (fun _ => p) := by
  intro h
  have := h.2.2.1 (Set.mem_univ (0, 0)) (Set.mem_univ (1, 0)) rfl
  simp at this

/-- Property. A positive parametrization of a piece of `S` takes its values in `S`. -/
theorem IsPositiveChart.mapsTo' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E}
    (h : IsPositiveChart S c V φ) : Set.MapsTo φ V S := by
  intro q hq
  obtain ⟨U, -, hU⟩ := h.2.2.2.1 V subset_rfl h.1
  have : φ q ∈ φ '' V := ⟨q, hq, rfl⟩
  rw [hU] at this
  exact this.1

/-- Property. The two partial derivatives of a positive parametrization are linearly independent
at every point. -/
theorem IsPositiveChart.linearIndependent_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → E} (h : IsPositiveChart S c V φ) {q : ℝ × ℝ} (hq : q ∈ V) :
    LinearIndependent ℝ ![fderiv ℝ φ q (1, 0), fderiv ℝ φ q (0, 1)] := by
  have hpos := h.2.2.2.2 q hq
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 := congrArg (fun u => wedge (c (φ q)) u (fderiv ℝ φ q (0, 1))) hab
  have h2 := congrArg (fun u => wedge (c (φ q)) (fderiv ℝ φ q (1, 0)) u) hab
  simp only [wedge, map_add, map_smul, smul_eq_mul, map_zero] at h1 h2 hpos
  constructor
  · by_contra ha
    have : a * ((c (φ q)).1 (fderiv ℝ φ q (1, 0)) * (c (φ q)).2 (fderiv ℝ φ q (0, 1)) -
        (c (φ q)).1 (fderiv ℝ φ q (0, 1)) * (c (φ q)).2 (fderiv ℝ φ q (1, 0))) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact ha h0
    · linarith
  · by_contra hb
    have : b * ((c (φ q)).1 (fderiv ℝ φ q (1, 0)) * (c (φ q)).2 (fderiv ℝ φ q (0, 1)) -
        (c (φ q)).1 (fderiv ℝ φ q (0, 1)) * (c (φ q)).2 (fderiv ℝ φ q (1, 0))) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hb h0
    · linarith

/-- Property. The orientation that positive parametrizations give to the tangent plane does not
depend on the parametrization: for two positive parametrizations of pieces of `S` through one
point, a pair of linear forms is positive on the partial derivatives of the first exactly when it
is positive on those of the second. -/
theorem IsPositiveChart.wedge_pos_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V W : Set (ℝ × ℝ)} {φ ξ : ℝ × ℝ → E}
    (hφ : IsPositiveChart S c V φ) (hξ : IsPositiveChart S c W ξ) {q r : ℝ × ℝ} (hq : q ∈ V)
    (hr : r ∈ W) (hqr : φ q = ξ r) (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) :
    0 < wedge ab (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) ↔
      0 < wedge ab (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) := by
  obtain ⟨a, b, c', d, hdet, h1, h2⟩ := hφ.exists_fderiv_eq hξ hq hr hqr
  have key : wedge ab (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) =
      (a * d - b * c') * wedge ab (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) := by
    rw [h1, h2]
    simp only [wedge, map_add, map_smul, smul_eq_mul]
    ring
  rw [key]
  exact mul_pos_iff_of_pos_left hdet

end Charts

section Coframes

/-- Value. The pair of forms of a collar over a curve with velocity `v` takes the value `‖v‖ ^ 2`
on the pair (`v`, upward vector): this pair is a positive frame. -/
theorem wedge_collarCoframe_velocity_up (v : EuclideanSpace ℝ (Fin 3)) :
    wedge (collarCoframe v) (v, 0) (0, 1) = ‖v‖ ^ 2 := by
  simp [wedge, collarCoframe]

/-- Value. On the pair (upward vector, `v`) the pair of forms of a collar takes the value
`-‖v‖ ^ 2`: this pair is a negative frame. -/
theorem wedge_collarCoframe_up_velocity (v : EuclideanSpace ℝ (Fin 3)) :
    wedge (collarCoframe v) (0, 1) (v, 0) = -‖v‖ ^ 2 := by
  simp [wedge, collarCoframe]

/-- Value. The pair of forms of a collar over a curve with velocity `v` is the pair (inner
product with `v`, height): on a vector `(x, t)` its forms take the values `⟪v, x⟫` and `t`. -/
theorem collarCoframe_apply (v : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3) × ℝ) :
    (collarCoframe v).1 u = inner ℝ v u.1 ∧ (collarCoframe v).2 u = u.2 := by
  simp [collarCoframe]

/-- Value. The exterior product of a rescaled pair of forms is the exterior product of the pair
on the vectors with their heights multiplied by `a`, divided by `a`. -/
theorem wedge_rescaleCoframe_apply (a : ℝ)
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ))
    (u w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    wedge (rescaleCoframe a ab) u w = a⁻¹ * wedge ab (u.1, a * u.2) (w.1, a * w.2) := by
  have e1 : ∀ u : EuclideanSpace ℝ (Fin 3) × ℝ, (rescaleCoframe a ab).1 u =
      ab.1 (u.1, a * u.2) := fun _ => rfl
  have e2 : ∀ u : EuclideanSpace ℝ (Fin 3) × ℝ, (rescaleCoframe a ab).2 u =
      a⁻¹ * ab.2 (u.1, a * u.2) := fun _ => rfl
  simp only [wedge, e1, e2]
  ring

/-- Property. Rescaling by a nonzero factor keeps the pair of forms of a collar. -/
theorem rescaleCoframe_collarCoframe_eq {a : ℝ} (ha : a ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    rescaleCoframe a (collarCoframe v) = collarCoframe v := by
  refine Prod.ext ?_ ?_
  · ext u
    · simp [rescaleCoframe, collarCoframe]
    · simp [rescaleCoframe, collarCoframe]
  · ext u
    · simp [rescaleCoframe, collarCoframe]
    · simp [rescaleCoframe, collarCoframe, ha]

/-- Value. The second form of the rescaled pair of a collar is the height form, for the factor
`2`: `(x, t) ↦ t`. -/
theorem rescaleCoframe_two_collarCoframe_snd (v : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) × ℝ) : (rescaleCoframe 2 (collarCoframe v)).2 u = u.2 := by
  simp [rescaleCoframe, collarCoframe]

end Coframes

section Cobordisms

variable {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Example. The cylinder over any link `L` of `ℝ³` is a link cobordism from `L` to `L`: its
carrier is the set of the points `(x, t)` with `x` on `L`, and its surface is `L × [0, 1]`. -/
theorem exists_cylinder {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ S : LinkCobordism L L, S.carrier = {p | p.1 ∈ L.carrier} ∧
      S.surface = L.carrier ×ˢ Set.Icc (0 : ℝ) 1 := by
  classical
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    if h : ∃ i s, L i s = x then deriv (L h.choose) h.choose_spec.choose else 0
  have hv : ∀ i s, v (L i s) = deriv (L i) s := by
    intro i s
    have h : ∃ j s', L j s' = L i s := ⟨i, s, rfl⟩
    show (if h : ∃ j s', L j s' = L i s then deriv (L h.choose) h.choose_spec.choose else 0) = _
    rw [dif_pos h]
    exact L.deriv_eq_of_apply_eq h.choose_spec.choose_spec
  have hsurf : {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ L.carrier} ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
      L.carrier ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext p
    rfl
  refine ⟨{ carrier := {p | p.1 ∈ L.carrier}
            coframe := fun p => collarCoframe (v p.1)
            exists_chart' := ?_
            isCompact' := ?_
            bottom' := ⟨1, one_pos, fun _ _ => ⟨fun _ => Iff.rfl, fun i s => by rw [hv]⟩⟩
            top' := ⟨1, one_pos, fun _ _ => ⟨fun _ => Iff.rfl, fun i s => by rw [hv]⟩⟩ },
    rfl, hsurf⟩
  · intro p hp
    obtain ⟨i, s₀, hs₀⟩ := Set.mem_iUnion.1 hp
    refine ⟨Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ Set.univ, fun q => (L i q.1, q.2),
      ⟨isOpen_Ioo.prod isOpen_univ, (L.contDiff_cylinderMap i).contDiffOn,
        L.injOn_cylinderMap i Set.univ s₀ le_rfl,
        fun V' hV' hV'o => L.exists_isOpen_image_cylinderMap i s₀ le_rfl hV'o hV', fun q _ => ?_⟩,
      (s₀, p.2), ⟨by constructor <;> linarith [Real.pi_pos], Set.mem_univ _⟩, Prod.ext hs₀ rfl⟩
    rw [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd]
    show 0 < wedge (collarCoframe (v (L i q.1))) (deriv (L i) q.1, 0) (0, 1)
    rw [hv, wedge_collarCoframe_velocity_up]
    have := L.deriv_ne_zero i q.1
    positivity
  · rw [hsurf]
    exact L.isCompact_carrier.prod isCompact_Icc

/-- Example. The cylinder over the right-handed trefoil is a link cobordism. -/
theorem exists_cylinder_rightTrefoil :
    ∃ S : LinkCobordism rightTrefoil rightTrefoil,
      S.surface = rightTrefoil.carrier ×ˢ Set.Icc (0 : ℝ) 1 :=
  let ⟨S, _, hS⟩ := exists_cylinder rightTrefoil
  ⟨S, hS⟩

/-- Example. The product cobordism is oriented by its parametrizations by (parameter of a
component, height), that is, by the velocity of the link followed by the direction of the
interval: the cylinder over any link `L` is a link cobordism from `L` to `L` on which every map
`(s, τ) ↦ (L i s, τ)`, with `s` in an open interval of length `2π`, is a positive
parametrization. -/
theorem exists_cylinder_isPositiveChart {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ S : LinkCobordism L L, S.carrier = {p | p.1 ∈ L.carrier} ∧
      ∀ (i : Fin n) (s₀ : ℝ), IsPositiveChart S.carrier S.coframe
        (Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ Set.univ) (fun q => (L i q.1, q.2)) := by
  refine ⟨LinkCobordism.cylinder L, rfl, fun i s₀ =>
    isPositiveChart_cylinderMap L _ i isOpen_univ s₀ le_rfl fun τ _ s => ?_⟩
  show 0 < wedge (collarCoframe (L.velocityAt (L i s))) (deriv (L i) s, 0) (0, 1)
  rw [L.velocityAt_apply]
  exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)

/-- Non-example. The cylinder over a link with at least one component is not a link cobordism
from this link to the empty link: its slice at the height `1` is not empty. -/
theorem not_exists_cylinder_to_empty {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    ¬ ∃ S : LinkCobordism L (unlink 0), S.carrier = {p | p.1 ∈ L.carrier} := by
  rintro ⟨S, hS⟩
  obtain ⟨ε, hε, h⟩ := S.top'
  have h1 := ((h 1 (by linarith)).1 (L 0 0)).1 (by
    rw [hS]
    exact Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 h1
  exact i.elim0

/-- Non-example. A surface that is not compact is not a link cobordism: the plane of the first
two coordinates at the height `1 / 2`, a smooth oriented surface that is closed in `ℝ³ × ℝ` and
meets neither end, is not the carrier of a link cobordism from the empty link to itself, because
it is unbounded in the direction of the first coordinate. -/
theorem not_exists_carrier_eq_plane :
    ¬ ∃ S : LinkCobordism (unlink 0) (unlink 0), S.carrier = {p | p.2 = 1 / 2 ∧ p.1 2 = 0} := by
  rintro ⟨S, hS⟩
  obtain ⟨M, hM⟩ := (S.isCompact'.image
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst)).bddAbove
  have hmem : ((EuclideanSpace.single (0 : Fin 3) (M + 1), 1 / 2) :
      EuclideanSpace ℝ (Fin 3) × ℝ) ∈ S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
    rw [hS]
    exact ⟨⟨rfl, by simp⟩, by norm_num, by norm_num⟩
  have h1 : (M + 1 : ℝ) ≤ M := by simpa using hM ⟨_, hmem, rfl⟩
  linarith

/-- Example. The track of an isotopy of links is a link cobordism: a family of links `Φ t` that is
smooth in the time `t` and the parameter of the circles together, and that does not depend on `t`
before a positive time and after a time less than `1`, sweeps out a link cobordism from `Φ 0` to
`Φ 1` whose slice at every time `t` is the link `Φ t`. -/
theorem exists_track {n : ℕ}
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t < ε, Φ t = Φ 0) (h1 : ∀ t > 1 - ε, Φ t = Φ 1) :
    ∃ S : LinkCobordism (Φ 0) (Φ 1), ∀ x t, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier :=
  ⟨LinkCobordism.ofFamily Φ hΦ hε h0 h1, fun _ _ => Iff.rfl⟩

/-- Example. The empty set is a link cobordism from the empty link to itself. -/
theorem exists_empty : ∃ S : LinkCobordism (unlink 0) (unlink 0), S.carrier = ∅ :=
  ⟨emptyCobordism, rfl⟩

/-- Example. A closed surface: the torus that is the product of the unit circle of the first two
coordinates with the circle of radius `1 / 4` around `(0, 1 / 2)` in the last two coordinates is
the surface of a link cobordism from the empty link to itself. -/
theorem exists_torus :
    ∃ S : LinkCobordism (unlink 0) (unlink 0),
      S.surface = {p | p.1 0 ^ 2 + p.1 1 ^ 2 = 1 ∧ p.1 2 ^ 2 + (p.2 - 1 / 2) ^ 2 = 1 / 16} :=
  ⟨torusCobordism, torusCobordism_surface⟩

/-- Example. The birth of a circle: there is a link cobordism from the empty link to the round
unknot whose surface has no point below the height `1 / 2`, a single point at the height `1 / 2`,
and a round circle of the plane `x₂ = 0` at every height above it. -/
theorem exists_birth :
    ∃ S : LinkCobordism (unlink 0) unknot,
      (∀ x t, t < 1 / 2 → (x, t) ∉ S.surface) ∧
      (∀ x, (x, (1 / 2 : ℝ)) ∈ S.surface ↔ x = 0) ∧
      ∀ t, 1 / 2 < t → t ≤ 1 →
        ∃ r > 0, ∀ x, (x, t) ∈ S.surface ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := by
  have hmem : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), (x, t) ∈ capCobordism.surface ↔
      (x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ∧ 0 ≤ t ∧ t ≤ 1 := fun x t => Iff.rfl
  refine ⟨capCobordism, fun x t ht h => ?_, fun x => ?_, fun t ht ht1 => ?_⟩
  · have h1 := ((hmem x t).1 h).1.2
    have hneg := capProfile_neg ht
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · rw [hmem, capProfile_of_le (by norm_num)]
    constructor
    · rintro ⟨⟨h2, h01⟩, -, -⟩
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    · rintro rfl
      norm_num
  · have hpos := capProfile_pos ht
    refine ⟨Real.sqrt (capProfile t), Real.sqrt_pos.2 hpos, fun x => ?_⟩
    rw [hmem, Real.sq_sqrt hpos.le]
    exact ⟨fun h => h.1, fun h => ⟨h, by linarith, ht1⟩⟩

/-- Example. The death of a circle: there is a link cobordism from the round unknot to the empty
link whose surface has a round circle of the plane `x₂ = 0` at every height below `1 / 2`, a
single point at the height `1 / 2`, and no point above it. -/
theorem exists_death :
    ∃ S : LinkCobordism unknot (unlink 0),
      (∀ t, 0 ≤ t → t < 1 / 2 →
        ∃ r > 0, ∀ x, (x, t) ∈ S.surface ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = r ^ 2) ∧
      (∀ x, (x, (1 / 2 : ℝ)) ∈ S.surface ↔ x = 0) ∧
      ∀ x t, 1 / 2 < t → (x, t) ∉ S.surface := by
  have hmem : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), (x, t) ∈ cupCobordism.surface ↔
      (x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)) ∧ 0 ≤ t ∧ t ≤ 1 := fun x t => by
    rw [← mem_image_capFlip_iff]
    exact Iff.rfl
  refine ⟨cupCobordism, fun t ht0 ht => ?_, fun x => ?_, fun x t ht h => ?_⟩
  · have hpos := capProfile_pos (show 1 / 2 < 1 - t by linarith)
    refine ⟨Real.sqrt (capProfile (1 - t)), Real.sqrt_pos.2 hpos, fun x => ?_⟩
    rw [hmem, Real.sq_sqrt hpos.le]
    exact ⟨fun h => h.1, fun h => ⟨h, ht0, by linarith⟩⟩
  · rw [hmem, capProfile_of_le (by norm_num)]
    constructor
    · rintro ⟨⟨h2, h01⟩, -, -⟩
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    · rintro rfl
      norm_num
  · have h1 := ((hmem x t).1 h).1.2
    have hneg := capProfile_neg (show 1 - t < 1 / 2 by linarith)
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

namespace LinkCobordism

/-- Property. The surface of a link cobordism is compact. -/
theorem isCompact_surface (S : LinkCobordism L₀ L₁) : IsCompact S.surface := S.isCompact'

/-- Property. The surface of a link cobordism lies between the heights `0` and `1`. -/
theorem surface_subset_slab (S : LinkCobordism L₀ L₁) :
    S.surface ⊆ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := Set.inter_subset_right

/-- Property. Below the height `0` a link cobordism is the cylinder over its source. -/
theorem mem_carrier_iff_of_nonpos (S : LinkCobordism L₀ L₁) {t : ℝ} (ht : t ≤ 0)
    (x : EuclideanSpace ℝ (Fin 3)) : (x, t) ∈ S.carrier ↔ x ∈ L₀.carrier := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  exact (h t (by linarith)).1 x

/-- Property. Above the height `1` a link cobordism is the cylinder over its target. -/
theorem mem_carrier_iff_of_one_le (S : LinkCobordism L₀ L₁) {t : ℝ} (ht : 1 ≤ t)
    (x : EuclideanSpace ℝ (Fin 3)) : (x, t) ∈ S.carrier ↔ x ∈ L₁.carrier := by
  obtain ⟨ε, hε, h⟩ := S.top'
  exact (h t (by linarith)).1 x

/-- Property. The boundary of the surface at the height `0` is the source link. -/
theorem surface_slice_zero (S : LinkCobordism L₀ L₁) :
    {x | (x, (0 : ℝ)) ∈ S.surface} = L₀.carrier := by
  ext x
  constructor
  · rintro ⟨h, -⟩
    exact (S.mem_carrier_iff_of_nonpos le_rfl x).1 h
  · intro h
    exact ⟨(S.mem_carrier_iff_of_nonpos le_rfl x).2 h, le_rfl, zero_le_one⟩

/-- Property. The boundary of the surface at the height `1` is the target link. -/
theorem surface_slice_one (S : LinkCobordism L₀ L₁) :
    {x | (x, (1 : ℝ)) ∈ S.surface} = L₁.carrier := by
  ext x
  constructor
  · rintro ⟨h, -⟩
    exact (S.mem_carrier_iff_of_one_le le_rfl x).1 h
  · intro h
    exact ⟨(S.mem_carrier_iff_of_one_le le_rfl x).2 h, zero_le_one, le_rfl⟩

/-- Property. The surface of a link cobordism is a product near its boundary: below some positive
height it is the product of the source with an interval, and above some height less than `1` it is
the product of the target with an interval. -/
theorem exists_surface_eq_prod (S : LinkCobordism L₀ L₁) : ∃ ε > 0,
    S.surface ∩ {p | p.2 < ε} = L₀.carrier ×ˢ Set.Ico 0 ε ∧
      S.surface ∩ {p | 1 - ε < p.2} = L₁.carrier ×ˢ Set.Ioc (1 - ε) 1 := by
  obtain ⟨a, ha, h0⟩ := S.bottom'
  obtain ⟨b, hb, h1⟩ := S.top'
  have hle := min_le_right (min a b) 1
  refine ⟨min (min a b) 1, by positivity, Set.ext fun ⟨x, t⟩ => ⟨?_, ?_⟩,
    Set.ext fun ⟨x, t⟩ => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨hx, ht, -⟩, hlt⟩
    exact ⟨((h0 t (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1 x).1 hx, ht, hlt⟩
  · rintro ⟨hx, ht, hlt⟩
    exact ⟨⟨((h0 t (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1 x).2 hx, ht,
      (hlt.trans_le hle).le⟩, hlt⟩
  · rintro ⟨⟨hx, -, ht⟩, hlt⟩
    exact ⟨((h1 t (lt_of_le_of_lt (sub_le_sub_left ((min_le_left _ _).trans (min_le_right _ _)) 1)
      hlt)).1 x).1 hx, hlt, ht⟩
  · rintro ⟨hx, hlt, ht⟩
    exact ⟨⟨((h1 t (lt_of_le_of_lt (sub_le_sub_left ((min_le_left _ _).trans (min_le_right _ _)) 1)
      hlt)).1 x).2 hx, ((sub_nonneg.2 hle).trans_lt hlt).le, ht⟩, hlt⟩

/-- Property. The surface of a link cobordism from a link with at least one component is not
empty. -/
theorem surface_nonempty (S : LinkCobordism L₀ L₁) (i : Fin n₀) : S.surface.Nonempty := by
  have h : L₀ i 0 ∈ {x | (x, (0 : ℝ)) ∈ S.surface} := by
    rw [S.surface_slice_zero]
    exact Set.mem_iUnion.2 ⟨i, 0, rfl⟩
  exact ⟨_, h⟩

/-- Property. At the source, the pair (velocity of the link, upward vector) is a positive frame
of the surface. -/
theorem wedge_coframe_bottom_pos (S : LinkCobordism L₀ L₁) (i : Fin n₀) (s : ℝ) :
    0 < wedge (S.coframe (L₀ i s, 0)) (deriv (L₀ i) s, 0) (0, 1) := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  rw [(h 0 hε).2 i s, wedge_collarCoframe_velocity_up]
  have := L₀.deriv_ne_zero i s
  positivity

/-- Property. At the target, the pair (velocity of the link, upward vector) is a positive frame
of the surface. -/
theorem wedge_coframe_top_pos (S : LinkCobordism L₀ L₁) (i : Fin n₁) (s : ℝ) :
    0 < wedge (S.coframe (L₁ i s, 1)) (deriv (L₁ i) s, 0) (0, 1) := by
  obtain ⟨ε, hε, h⟩ := S.top'
  rw [(h 1 (by linarith)).2 i s, wedge_collarCoframe_velocity_up]
  have := L₁.deriv_ne_zero i s
  positivity

/-- Property. The source carries the orientation of the boundary: at the height `0` the outward
normal of the surface is the downward vector, and the pair (downward vector, velocity of `L₀`)
is a positive frame. -/
theorem wedge_coframe_bottom_outward_pos (S : LinkCobordism L₀ L₁) (i : Fin n₀) (s : ℝ) :
    0 < wedge (S.coframe (L₀ i s, 0)) (0, -1) (deriv (L₀ i) s, 0) := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  have hv : 0 < ‖deriv (L₀ i) s‖ ^ 2 := by
    have := L₀.deriv_ne_zero i s
    positivity
  have e : wedge (collarCoframe (deriv (L₀ i) s)) (0, -1) (deriv (L₀ i) s, 0) =
      ‖deriv (L₀ i) s‖ ^ 2 := by
    simp [wedge, collarCoframe]
  rw [(h 0 hε).2 i s, e]
  exact hv

/-- Property. The target carries the opposite of the orientation of the boundary: at the height
`1` the outward normal of the surface is the upward vector, and the pair (upward vector,
velocity of `L₁`) is a negative frame.  So the oriented boundary of the surface is `L₀` minus
`L₁`. -/
theorem wedge_coframe_top_outward_neg (S : LinkCobordism L₀ L₁) (i : Fin n₁) (s : ℝ) :
    wedge (S.coframe (L₁ i s, 1)) (0, 1) (deriv (L₁ i) s, 0) < 0 := by
  obtain ⟨ε, hε, h⟩ := S.top'
  rw [(h 1 (by linarith)).2 i s, wedge_collarCoframe_up_velocity]
  have := L₁.deriv_ne_zero i s
  have hv : 0 < ‖deriv (L₁ i) s‖ ^ 2 := by positivity
  linarith

/-- Property. The positive parametrizations of a link cobordism form an oriented atlas of its
surface: two of them through one point give the same orientation to the tangent plane there,
that is, a pair of linear forms is positive on the partial derivatives of the first exactly when
it is positive on those of the second. -/
theorem wedge_pos_iff_of_isPositiveChart (S : LinkCobordism L₀ L₁) {V W : Set (ℝ × ℝ)}
    {φ ξ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : IsPositiveChart S.carrier S.coframe V φ) (hξ : IsPositiveChart S.carrier S.coframe W ξ)
    {q r : ℝ × ℝ} (hq : q ∈ V) (hr : r ∈ W) (hqr : φ q = ξ r)
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)) :
    0 < wedge ab (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) ↔
      0 < wedge ab (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) :=
  hφ.wedge_pos_iff hξ hq hr hqr ab

/-- Property. The carrier of a link cobordism is a closed subset of `ℝ³ × ℝ`. -/
theorem isClosed_carrier (S : LinkCobordism L₀ L₁) : IsClosed S.carrier := by
  have h : S.carrier =
      S.surface ∪ L₀.carrier ×ˢ Set.Iic (0 : ℝ) ∪ L₁.carrier ×ˢ Set.Ici (1 : ℝ) := by
    ext p
    constructor
    · intro hp
      rcases le_or_gt p.2 0 with h0 | h0
      · exact Or.inl (Or.inr ⟨(S.mem_carrier_iff_of_nonpos h0 p.1).1 hp, h0⟩)
      rcases le_or_gt 1 p.2 with h1 | h1
      · exact Or.inr ⟨(S.mem_carrier_iff_of_one_le h1 p.1).1 hp, h1⟩
      · exact Or.inl (Or.inl ⟨hp, h0.le, h1.le⟩)
    · rintro ((hp | hp) | hp)
      · exact hp.1
      · exact (S.mem_carrier_iff_of_nonpos hp.2 p.1).2 hp.1
      · exact (S.mem_carrier_iff_of_one_le hp.2 p.1).2 hp.1
  rw [h]
  exact (S.isCompact_surface.isClosed.union (L₀.isClosed_carrier.prod isClosed_Iic)).union
    (L₁.isClosed_carrier.prod isClosed_Ici)

/-- Property. Every link cobordism is isotopic to itself. -/
theorem IsotopicB.refl (S : LinkCobordism L₀ L₁) : S.IsotopicB S := by
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, ?_,
    fun V φ hφ => hφ⟩
  exact Set.image_id _

/-- Property. Isotopy sees the coframe only through the orientation that it gives: two cobordisms
with the same carrier and the same positive parametrized pieces are isotopic, whatever their
coframes are elsewhere. -/
theorem IsotopicB.of_carrier_eq {S S' : LinkCobordism L₀ L₁} (h : S.carrier = S'.carrier)
    (h' : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart S'.carrier S'.coframe V φ) : S.IsotopicB S' := by
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, ?_,
    fun V φ hφ => h' V φ hφ⟩
  exact (Set.image_id _).trans h

/-- Property. Isotopic link cobordisms have homeomorphic surfaces. -/
theorem IsotopicB.nonempty_homeomorph_surface {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') :
    Nonempty (S.surface ≃ₜ S'.surface) := by
  obtain ⟨ψ, -, -, hfix, him, -⟩ := h
  have hnot : ∀ t : ℝ, ¬(t ≤ 0 ∨ 1 ≤ t) → 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rw [not_or, not_le, not_le] at ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hslab : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      (0 ≤ (ψ 1 p).2 ∧ (ψ 1 p).2 ≤ 1) ↔ (0 ≤ p.2 ∧ p.2 ≤ 1) := by
    intro p
    constructor
    · intro hin
      by_contra hcon
      have hp : p.2 ≤ 0 ∨ 1 ≤ p.2 := by
        by_contra hcon'
        exact hcon (hnot _ hcon')
      rw [hfix 1 p hp] at hin
      exact hcon hin
    · intro hin
      by_contra hcon
      have hq : (ψ 1 p).2 ≤ 0 ∨ 1 ≤ (ψ 1 p).2 := by
        by_contra hcon'
        exact hcon (hnot _ hcon')
      have hpp : ψ 1 p = p := (ψ 1).injective (hfix 1 (ψ 1 p) hq)
      rw [hpp] at hcon
      exact hcon hin
  have himage : (ψ 1).toHomeomorph '' S.surface = S'.surface := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
      refine ⟨?_, (hslab p).2 hp2⟩
      rw [← him]
      exact ⟨p, hp, rfl⟩
    · rintro ⟨hq, hq2⟩
      rw [← him] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨p, ⟨hp, (hslab p).1 hq2⟩, rfl⟩
  exact ⟨((ψ 1).toHomeomorph.image S.surface).trans (Homeomorph.setCongr himage)⟩

/-- Property. A link cobordism is a surface: every point of it has an open neighbourhood in which
the cobordism is homeomorphic to an open subset of the plane. -/
theorem exists_homeomorph_nhds (S : LinkCobordism L₀ L₁) {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ S.carrier) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3) × ℝ), IsOpen U ∧ p ∈ U ∧
      ∃ V : Set (ℝ × ℝ), IsOpen V ∧ Nonempty (V ≃ₜ ↥(S.carrier ∩ U)) := by
  obtain ⟨V, φ, hφ, hpV⟩ := S.exists_chart' p hp
  obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image subset_rfl hφ.isOpen
  have hpU : p ∈ S.carrier ∩ U := hUeq ▸ hpV
  refine ⟨U, hU, hpU.2, V, hφ.isOpen, ?_⟩
  have hmaps : ∀ q : V, φ q ∈ S.carrier ∩ U := fun q => hUeq ▸ ⟨q, q.2, rfl⟩
  have hbij : Function.Bijective (fun q : V => (⟨φ q, hmaps q⟩ : ↥(S.carrier ∩ U))) := by
    constructor
    · intro q q' h
      exact Subtype.ext (hφ.injOn q.2 q'.2 (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      rw [← hUeq] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact ⟨⟨q, hq⟩, rfl⟩
  have hcont : Continuous (fun q : V => (⟨φ q, hmaps q⟩ : ↥(S.carrier ∩ U))) :=
    Continuous.subtype_mk
      (hφ.contDiffOn.continuousOn.comp_continuous continuous_subtype_val fun q => q.2) _
  have hopen : IsOpenMap (fun q : V => (⟨φ q, hmaps q⟩ : ↥(S.carrier ∩ U))) := by
    intro W hW
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    obtain ⟨U', hU', hU'eq⟩ := hφ.exists_isOpen_image (V' := V ∩ W') Set.inter_subset_left
      (hφ.isOpen.inter hW')
    have : (fun q : V => (⟨φ q, hmaps q⟩ : ↥(S.carrier ∩ U))) '' (Subtype.val ⁻¹' W') =
        Subtype.val ⁻¹' U' := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        have : φ q ∈ S.carrier ∩ U' := hU'eq ▸ ⟨q, ⟨q.2, hq⟩, rfl⟩
        exact this.2
      · intro hx
        have hx' : (x : EuclideanSpace ℝ (Fin 3) × ℝ) ∈ φ '' (V ∩ W') := hU'eq ▸ ⟨x.2.1, hx⟩
        obtain ⟨q, ⟨hqV, hqW⟩, hq⟩ := hx'
        exact ⟨⟨q, hqV⟩, hqW, Subtype.ext hq⟩
    rw [this]
    exact hU'.preimage continuous_subtype_val
  exact ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen hcont hopen⟩

/-- Example. Isotopic link cobordisms need not be equal: over every link with at least one
component there are two isotopic cobordisms with different carriers, the product and a product
pushed sideways in the middle. -/
theorem exists_isotopic_carrier_ne {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    ∃ S S' : LinkCobordism L L, S.IsotopicB S' ∧ S.carrier ≠ S'.carrier := by
  have he : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp at this
  exact ⟨_, _, isotopic_cylinder_shearedCylinder L _, shearedCylinder_carrier_ne L he⟩

/-- Property. Isotopy of link cobordisms is transitive. -/
theorem IsotopicB.trans {S S' S'' : LinkCobordism L₀ L₁} (h : S.IsotopicB S')
    (h' : S'.IsotopicB S'') : S.IsotopicB S'' := by
  obtain ⟨ψ, hψ, h0, hfix, him, hch⟩ := h
  obtain ⟨χ, hχ, h0', hfix', him', hch'⟩ := h'
  refine ⟨fun u => (ψ u).trans (χ u), hχ.comp (contDiff_fst.prodMk hψ), fun p => ?_,
    fun u p hp => ?_, ?_, fun V φ hφ => hch' V _ (hch V φ hφ)⟩
  · show χ 0 (ψ 0 p) = p
    rw [h0, h0']
  · show χ u (ψ u p) = p
    rw [hfix u p hp, hfix' u p hp]
  · show (fun p => χ 1 (ψ 1 p)) '' S.carrier = S''.carrier
    rw [← him', ← him, Set.image_image]

/-- Property. Isotopy of link cobordisms is symmetric: if the diffeomorphisms `ψ u` form an
isotopy from `S` to `S'`, then the diffeomorphisms `ψ (1 - u) ∘ (ψ 1)⁻¹` form one from `S'` to
`S`. -/
theorem isotopic_comm {S S' : LinkCobordism L₀ L₁} : S.IsotopicB S' ↔ S'.IsotopicB S :=
  ⟨IsotopicB.symm, IsotopicB.symm⟩

/-- Property. Isotopy is an equivalence relation on the link cobordisms from `L₀` to `L₁`. -/
theorem isotopic_equivalence : Equivalence (IsotopicB (L₀ := L₀) (L₁ := L₁)) :=
  ⟨IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-- Non-example. A link cobordism without points is not isotopic to one with a point. -/
theorem not_isotopic_of_carrier_eq_empty {S S' : LinkCobordism L₀ L₁} (h : S.carrier = ∅)
    (h' : S'.carrier.Nonempty) : ¬ S.IsotopicB S' := by
  rintro ⟨ψ, -, -, -, him, -⟩
  rw [h, Set.image_empty] at him
  exact h'.ne_empty him.symm

/-- Non-example. There are two link cobordisms from the empty link to itself that are not
isotopic: the empty one and a torus. -/
theorem exists_not_isotopic :
    ∃ S S' : LinkCobordism (unlink 0) (unlink 0), S.carrier = ∅ ∧ ¬ S.IsotopicB S' :=
  ⟨emptyCobordism, torusCobordism, rfl,
    not_isotopic_of_carrier_eq_empty rfl torusCarrier_nonempty⟩

/-- Non-example. Between two links with a component, a link cobordism whose surface is connected
is not isotopic to one that has no point at some height between `0` and `1`: the surface of the
latter is cut in two by that height, and isotopic cobordisms have homeomorphic surfaces. -/
theorem not_isotopic_of_isConnected_surface {S S' : LinkCobordism L₀ L₁} (i₀ : Fin n₀)
    (i₁ : Fin n₁) (hS : IsConnected S.surface) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hS' : ∀ x, (x, c) ∉ S'.surface) : ¬ S.IsotopicB S' := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph_surface
  have hconn : IsPreconnected S'.surface := by
    have : ConnectedSpace S.surface := isConnected_iff_connectedSpace.1 hS
    have : ConnectedSpace S'.surface := e.surjective.connectedSpace e.continuous
    exact (isConnected_iff_connectedSpace.2 inferInstance).isPreconnected
  have h0 : (L₀ i₀ 0, (0 : ℝ)) ∈ S'.surface := by
    have h' : L₀ i₀ 0 ∈ {x | (x, (0 : ℝ)) ∈ S'.surface} := by
      rw [S'.surface_slice_zero]
      exact Set.mem_iUnion.2 ⟨i₀, 0, rfl⟩
    exact h'
  have h1 : (L₁ i₁ 0, (1 : ℝ)) ∈ S'.surface := by
    have h' : L₁ i₁ 0 ∈ {x | (x, (1 : ℝ)) ∈ S'.surface} := by
      rw [S'.surface_slice_one]
      exact Set.mem_iUnion.2 ⟨i₁, 0, rfl⟩
    exact h'
  have himg : IsPreconnected (Prod.snd '' S'.surface) :=
    hconn.image _ continuous_snd.continuousOn
  obtain ⟨p, hp, rfl⟩ := himg.Icc_subset ⟨_, h0, rfl⟩ ⟨_, h1, rfl⟩ ⟨hc0, hc1⟩
  exact hS' p.1 hp

/-- Non-example. Two link cobordisms with points, from the round unknot to itself, that are not
isotopic: the cylinder over the circle, and the death of the circle followed by its birth, which
has no point at the height `1 / 2`. -/
theorem exists_not_isotopic_cylinder :
    ∃ S S' : LinkCobordism unknot unknot,
      S.surface = unknot.carrier ×ˢ Set.Icc (0 : ℝ) 1 ∧
      (∀ x, (x, (1 / 2 : ℝ)) ∉ S'.surface) ∧ ¬ S.IsotopicB S' := by
  have hsurf : (cylinder unknot).surface = unknot.carrier ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext p
    rfl
  have hempty : ∀ x, (x, (1 / 2 : ℝ)) ∉ (cupCobordism.stack capCobordism).surface := by
    rintro x ⟨⟨-, h⟩ | ⟨-, h⟩, -⟩
    · have h' : (x, (1 : ℝ)) ∈ cupCobordism.carrier := by
        have e : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        rwa [e] at h
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 ((cupCobordism.mem_carrier_iff_of_one_le le_rfl x).1 h')
      exact i.elim0
    · have h' : (x, (0 : ℝ)) ∈ capCobordism.carrier := by
        have e : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
        rwa [e] at h
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 ((capCobordism.mem_carrier_iff_of_nonpos le_rfl x).1 h')
      exact i.elim0
  refine ⟨cylinder unknot, cupCobordism.stack capCobordism, hsurf, hempty,
    not_isotopic_of_isConnected_surface 0 0 ?_ (c := 1 / 2) (by norm_num) (by norm_num) hempty⟩
  rw [hsurf]
  have hk : IsConnected unknot.carrier := by
    have hr : unknot.carrier = Set.range (unknot 0) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
        rwa [Subsingleton.elim i 0] at hi
      · intro hx
        exact Set.mem_iUnion.2 ⟨0, hx⟩
    rw [hr]
    exact isConnected_range (unknot.contDiff 0).continuous
  exact hk.prod (isConnected_Icc zero_le_one)

/-- Value. The isotopy class of a link cobordism without points: such a cobordism is isotopic
exactly to the cobordisms without points, whatever their coframes are. -/
theorem isotopic_iff_of_carrier_eq_empty {S S' : LinkCobordism L₀ L₁} (h : S.carrier = ∅) :
    S.IsotopicB S' ↔ S'.carrier = ∅ := by
  constructor
  · rintro ⟨ψ, -, -, -, him, -⟩
    rw [h, Set.image_empty] at him
    exact him.symm
  · intro h'
    refine IsotopicB.of_carrier_eq (h.trans h'.symm) fun V φ hφ => ?_
    obtain ⟨hV, -, -, him, -⟩ := hφ
    have hVe : V = ∅ := by
      obtain ⟨U, -, hU⟩ := him V subset_rfl hV
      rw [h, Set.empty_inter, Set.image_eq_empty] at hU
      exact hU
    subst hVe
    refine ⟨isOpen_empty, contDiffOn_empty, Set.injOn_empty _,
      fun V' hV' _ => ⟨∅, isOpen_empty, ?_⟩, fun q hq => hq.elim⟩
    rw [Set.subset_empty_iff.1 hV', Set.image_empty, Set.inter_empty]

open scoped Topology in
/-- Non-example. The orientation is a datum of the whole surface, not only of its two ends. The
cylinder over a link `L` with at least one component, which is the carrier of the product
cobordism from `L` to `L`, is not the carrier of any link cobordism from `L` to the reverse of
`L`: along an annulus the orientation cannot pass from the pair (velocity of `L`, upward vector)
at the bottom to the pair (opposite velocity, upward vector) at the top. -/
theorem not_exists_cylinder_to_reverse {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    ¬ ∃ S : LinkCobordism L L.reverse, S.carrier = {p | p.1 ∈ L.carrier} := by
  rintro ⟨S, hS⟩
  set Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => (L 0 q.1, q.2) with hΦ
  set g : ℝ × ℝ → ℝ := fun q => wedge (S.coframe (Φ q)) (deriv (L 0) q.1, 0) (0, 1) with hg
  have hΦS : ∀ q, Φ q ∈ S.carrier := fun q => by
    rw [hS]
    exact Set.mem_iUnion.2 ⟨0, q.1, rfl⟩
  have hΦd : ∀ q, DifferentiableAt ℝ Φ q := fun q =>
    ((L.contDiff_cylinderMap 0).differentiable (by simp)).differentiableAt
  have hΦc : Continuous Φ := (L.contDiff_cylinderMap 0).continuous
  have hd : Continuous (deriv (L 0)) := (L.contDiff 0).continuous_deriv (by simp)
  -- near every point the sign of `g` is constant
  have hloc : ∀ q₀ : ℝ × ℝ, (∀ᶠ q in 𝓝 q₀, 0 < g q) ∨ (∀ᶠ q in 𝓝 q₀, g q < 0) := by
    intro q₀
    obtain ⟨W, ξ, hξ, r₀, hr₀, hr₀q⟩ := S.exists_chart' (Φ q₀) (hΦS q₀)
    set ab₀ := S.coframe (Φ q₀) with hab₀
    set Efun : ℝ × ℝ → ℝ :=
      fun r => wedge ab₀ (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) with hE
    have hEc : ContinuousOn Efun W := by
      have hf : ContinuousOn (fderiv ℝ ξ) W :=
        hξ.contDiffOn.continuousOn_fderiv_of_isOpen hξ.isOpen (by simp)
      have h10 : ContinuousOn (fun r => fderiv ℝ ξ r (1, 0)) W := hf.clm_apply continuousOn_const
      have h01 : ContinuousOn (fun r => fderiv ℝ ξ r (0, 1)) W := hf.clm_apply continuousOn_const
      exact ((ab₀.1.continuous.comp_continuousOn h10).mul
        (ab₀.2.continuous.comp_continuousOn h01)).sub
        ((ab₀.1.continuous.comp_continuousOn h01).mul (ab₀.2.continuous.comp_continuousOn h10))
    have hE0 : 0 < Efun r₀ := by
      have := hξ.wedge_pos hr₀
      rwa [hr₀q] at this
    obtain ⟨U, hU, hWU⟩ := hξ.exists_isOpen_image (V' := W ∩ Efun ⁻¹' Set.Ioi 0)
      Set.inter_subset_left (hEc.isOpen_inter_preimage hξ.isOpen isOpen_Ioi)
    have hq₀U : Φ q₀ ∈ U := by
      have : ξ r₀ ∈ ξ '' (W ∩ Efun ⁻¹' Set.Ioi 0) := ⟨r₀, ⟨hr₀, hE0⟩, rfl⟩
      rw [hWU, hr₀q] at this
      exact this.2
    set D : ℝ × ℝ → ℝ := fun q => wedge ab₀ (deriv (L 0) q.1, 0) (0, 1) with hD
    have hDc : Continuous D := by
      have hv : Continuous fun q : ℝ × ℝ =>
          ((deriv (L 0) q.1, (0 : ℝ)) : EuclideanSpace ℝ (Fin 3) × ℝ) :=
        (hd.comp continuous_fst).prodMk continuous_const
      exact ((ab₀.1.continuous.comp hv).mul (ab₀.2.continuous.comp continuous_const)).sub
        ((ab₀.1.continuous.comp continuous_const).mul (ab₀.2.continuous.comp hv))
    have hrel : ∀ q, Φ q ∈ U → ∃ m : ℝ, 0 < m ∧ g q = m * D q := by
      intro q hqU
      have hmem : Φ q ∈ ξ '' (W ∩ Efun ⁻¹' Set.Ioi 0) := by
        rw [hWU]
        exact ⟨hΦS q, hqU⟩
      obtain ⟨r, hr, hrq⟩ := hmem
      obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul (hΦd q) (Filter.Eventually.of_forall hΦS) hr.1
        hrq.symm
      have h1 := hm (S.coframe (Φ q))
      have h2 := hm ab₀
      rw [L.fderiv_cylinderMap_fst 0 q, L.fderiv_cylinderMap_snd 0 q] at h1 h2
      have hpos := hξ.wedge_pos hr.1
      rw [hrq] at hpos
      have hEr : 0 < Efun r := hr.2
      refine ⟨wedge (S.coframe (Φ q)) (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) / Efun r,
        div_pos hpos hEr, ?_⟩
      show wedge (S.coframe (Φ q)) (deriv (L 0) q.1, 0) (0, 1) =
        _ * wedge ab₀ (deriv (L 0) q.1, 0) (0, 1)
      rw [h1, h2]
      have hE' : wedge ab₀ (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) = Efun r := rfl
      rw [hE']
      field_simp
    have hD0 : D q₀ ≠ 0 := by
      obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul (hΦd q₀) (Filter.Eventually.of_forall hΦS) hr₀
        hr₀q.symm
      have h1 := hm (collarCoframe (deriv (L 0) q₀.1))
      have h2 := hm ab₀
      rw [L.fderiv_cylinderMap_fst 0 q₀, L.fderiv_cylinderMap_snd 0 q₀] at h1 h2
      rw [wedge_collarCoframe] at h1
      have hv : 0 < ‖deriv (L 0) q₀.1‖ ^ 2 := by
        have := L.deriv_ne_zero 0 q₀.1
        positivity
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [zero_mul] at h1
        exact hv.ne' h1
      show wedge ab₀ (deriv (L 0) q₀.1, 0) (0, 1) ≠ 0
      rw [h2]
      exact mul_ne_zero hm0 hE0.ne'
    have hN : Φ ⁻¹' U ∈ 𝓝 q₀ := (hU.preimage hΦc).mem_nhds hq₀U
    rcases lt_or_gt_of_ne hD0 with hneg | hpos
    · right
      filter_upwards [hN, hDc.continuousAt.eventually (gt_mem_nhds hneg)] with q hqU hDq
      obtain ⟨m, hm, hgq⟩ := hrel q hqU
      rw [hgq]
      exact mul_neg_of_pos_of_neg hm hDq
    · left
      filter_upwards [hN, hDc.continuousAt.eventually (lt_mem_nhds hpos)] with q hqU hDq
      obtain ⟨m, hm, hgq⟩ := hrel q hqU
      rw [hgq]
      exact mul_pos hm hDq
  -- the set where `g` is positive is open and closed
  have hPo : IsOpen {q | 0 < g q} := by
    rw [isOpen_iff_eventually]
    intro q₀ hq₀
    rcases hloc q₀ with h | h
    · exact h
    · exact absurd h.self_of_nhds (not_lt.2 (le_of_lt hq₀))
  have hNo : IsOpen {q | g q < 0} := by
    rw [isOpen_iff_eventually]
    intro q₀ hq₀
    rcases hloc q₀ with h | h
    · exact absurd h.self_of_nhds (not_lt.2 (le_of_lt hq₀))
    · exact h
  have hcompl : {q | 0 < g q}ᶜ = {q | g q < 0} := by
    ext q
    constructor
    · intro hq
      rcases hloc q with h | h
      · exact absurd h.self_of_nhds hq
      · exact h.self_of_nhds
    · intro hq hq'
      exact lt_asymm (show g q < 0 from hq) (show 0 < g q from hq')
  have hclopen : IsClopen {q | 0 < g q} :=
    ⟨by rw [← isOpen_compl_iff, hcompl]; exact hNo, hPo⟩
  rcases isClopen_iff.1 hclopen with h | h
  · have h0 : ((0 : ℝ), (0 : ℝ)) ∈ {q | 0 < g q} := S.wedge_coframe_bottom_pos 0 0
    rw [h] at h0
    exact h0
  · have h1 : ((0 : ℝ), (1 : ℝ)) ∈ {q | 0 < g q} := by
      rw [h]
      trivial
    have h1' : 0 < wedge (S.coframe (L 0 0, 1)) (deriv (L 0) 0, 0) (0, 1) := h1
    have htop := S.wedge_coframe_top_pos 0 0
    have hrev : deriv (L.reverse 0) 0 = -deriv (L 0) 0 := by
      have : L.reverse 0 = fun t => L 0 (-t) := rfl
      rw [this, deriv_comp_neg, neg_zero]
    have hpt : L.reverse 0 0 = L 0 0 := by
      show L 0 (-0) = L 0 0
      rw [neg_zero]
    rw [hrev, hpt] at htop
    have hneg : ((-deriv (L 0) 0, (0 : ℝ)) : EuclideanSpace ℝ (Fin 3) × ℝ) =
        -(deriv (L 0) 0, (0 : ℝ)) := by simp
    rw [hneg] at htop
    simp only [wedge, map_neg] at htop h1'
    linarith

/-- Non-example. The orientation of a closed component counts: there are two link cobordisms
with the same carrier that are not isotopic. They are the cylinder over a Hopf link with a torus
between the two components, oriented in the two possible ways. -/
theorem exists_not_isotopic_of_carrier_eq :
    ∃ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (S S' : LinkCobordism L L), S.carrier = S'.carrier ∧ ¬ S.IsotopicB S' :=
  ⟨2, InvertedTorus.hopf, InvertedTorus.pos, InvertedTorus.neg, InvertedTorus.carrier_eq,
    InvertedTorus.not_isotopicB⟩

/-- Non-example. An isotopy relative to the boundary fixes both ends: for two circles that are
exchanged by a half turn, families of diffeomorphisms that fix all points of height at most `0`,
or all of height at least `1`, carry the cylinder onto the track of the half turn with its
orientation, and the two cobordisms are not isotopic: they join the circles at the two ends
differently. -/
theorem exists_not_isotopic_swap :
    ∃ (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
      (S S' : LinkCobordism L L')
      (ψ χ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ)),
      (ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => χ p.1 p.2)) ∧
      (∀ p, ψ 0 p = p ∧ χ 0 p = p) ∧
      (∀ u p, (p.2 ≤ 0 → ψ u p = p) ∧ (1 ≤ p.2 → χ u p = p)) ∧
      (ψ 1 '' S.carrier = S'.carrier ∧ χ 1 '' S.carrier = S'.carrier) ∧
      (∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ) ∧
          IsPositiveChart S'.carrier S'.coframe V (χ 1 ∘ φ)) ∧
      ¬ S.IsotopicB S' :=
  SwapTrack.exists_not_isotopicB

/-- Non-example. Both ends are fixed during the whole isotopy, and not only at its end: a smooth
family of diffeomorphisms that starts at the identity and fixes all points of height at most `0`
carries the cylinder over the Hopf link onto the track of a full turn of this link with its
orientation, and its last member fixes both ends; but the two cobordisms are not isotopic, since the
frames over the upper end turn once around during the family. -/
theorem exists_not_isotopic_fullTurn :
    ∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
      (S S' : LinkCobordism L L)
      (ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ)),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
      (∀ p, ψ 0 p = p) ∧ (∀ u p, p.2 ≤ 0 → ψ u p = p) ∧ (∀ p, 1 ≤ p.2 → ψ 1 p = p) ∧
      ψ 1 '' S.carrier = S'.carrier ∧
      (∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ)) ∧
      ¬ S.IsotopicB S' :=
  FullTurn.exists_not_isotopicB

end LinkCobordism

end Cobordisms

end Knot
