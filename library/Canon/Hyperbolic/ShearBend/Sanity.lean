/-
Tests for the exponential shear-bend parameters of a pleated surface.
-/
import Canon.Hyperbolic.ShearBend
import Canon.Teichmuller.Shear
import Canon.Lemmas.Hyperbolic.FuchsianShearBend
import Canon.Lemmas.Hyperbolic.MonogonVertices
import Canon.Lemmas.Hyperbolic.SphereVertices
import Canon.Lemmas.Teichmuller.SphereShear

/-!
# Tests for `Hyperbolic.IsShearBendParameter`

* The cross-ratio `Hyperbolic.shearBendRatio`: its formula on points of the plane and with one
  point at `∞` (`shearBendRatio_coe`, `shearBendRatio_coe_infty`), the normal form in which the
  first triangle has the vertices `-1`, `0`, `∞` and the second `0`, `t`, `∞`
  (`shearBendRatio_zero_infty`), the other direction of the edge (`shearBendRatio_swap`), the
  other orientation of the surface (`shearBendRatio_exchange`), the Möbius transformations
  (`shearBendRatio_smul`), the shape parameter of an ideal tetrahedron
  (`shearBendRatio_eq_neg_shapeParameter`) and the values that do not vanish
  (`shearBendRatio_ne_zero`).
* The ideal vertices `Hyperbolic.HasIdealVertex`: limits in coordinates (`hasIdealVertex_coe_iff`,
  `hasIdealVertex_infty_iff`), the ideal triangle with vertices `0`, `1`, `∞`
  (`triangleChart_idealVertices`), uniqueness (`hasIdealVertex_unique`), constant maps
  (`not_hasIdealVertex_const`) and affine maps (`hasIdealVertex_affine`).
* The parameter, on examples: the punctured monogon bent by a unit complex number `u` has the
  parameter `u²` along its interior edge and no other (`isShearBendParameter_monogon`,
  `isShearBendParameter_monogon_iff`, `isShearBendParameter_monogon_flat`,
  `isShearBendParameter_monogon_bent`); the sphere with three punctures, with its complete
  hyperbolic structure, has the parameter `1` along its three edges and no other
  (`isShearBendParameter_sphere`, `isShearBendParameter_sphere_iff`), and these are the shear
  parameters of this structure (`isShearBendParameter_sphere_isShearCoordinates`).
* The parameter, in general: the shear parameters of a hyperbolic structure are the exponential
  shear-bend parameters of its pleated surface without bending
  (`isShearBendParameter_of_isShearCoordinates`); a parameter is unique and does not vanish
  (`isShearBendParameter_unique`, `isShearBendParameter_ne_zero`); it does not depend on the
  lifted faces nor on the direction of the edge, so that one pair of lifted faces with ideal
  vertices gives it (`isShearBendParameter_of_pair`); it is read on any two lifted faces along
  the edge, by the formula of the source and in the normal form of the shear parameters
  (`isShearBendParameter_eq_shearBendRatio`, `isShearBendParameter_formula`,
  `isShearBendParameter_normalForm`), also with the ideal vertices read as limits of the
  coordinates (`isShearBendParameter_normalForm_coords`); it is unchanged by the isometries of
  hyperbolic space (`isShearBendParameter_conj`).
* No parameter: along a boundary edge (`not_isShearBendParameter_of_isBoundaryEdge`,
  `not_isShearBendParameter_monogon_boundary`), and for a homomorphism that carries no pleated
  surface (`not_isShearBendParameter_monogon_trivial`).
-/

namespace Hyperbolic

namespace ShearBendSanity

open Matrix Topology Filter UpperHalfSpace Pleated Surface Teichmuller

open scoped OnePoint

section Ratio

/-- Value. For four points of the plane the cross-ratio is
`-(zl - zp) (zr - zm) / ((zl - zm) (zr - zp))`. -/
theorem shearBendRatio_coe (zm zp zl zr : ℂ) :
    shearBendRatio (zm : OnePoint ℂ) (zp : OnePoint ℂ) (zl : OnePoint ℂ) (zr : OnePoint ℂ) =
      -((zl - zp) * (zr - zm)) / ((zl - zm) * (zr - zp)) := by
  simp only [shearBendRatio, idealBracket_coe_coe]

/-- Value. When the forward end point is `∞` the cross-ratio is `-(zr - zm) / (zl - zm)`: the two
factors with `∞` are left out. -/
theorem shearBendRatio_coe_infty (zm zl zr : ℂ) :
    shearBendRatio (zm : OnePoint ℂ) ∞ (zl : OnePoint ℂ) (zr : OnePoint ℂ) =
      -(zr - zm) / (zl - zm) := by
  simp only [shearBendRatio, idealBracket_coe_coe, idealBracket_coe_infty]
  rw [show -(-1 * (zr - zm)) = -(-(zr - zm)) by ring, show (zl - zm) * -1 = -(zl - zm) by ring,
    neg_div_neg_eq]

/-- Value. The normal form: for the edge from `0` to `∞`, with the ideal triangle with vertices
`-1`, `0`, `∞` on its left and the ideal triangle with vertices `0`, `t`, `∞` on its right, the
cross-ratio is `t`. -/
theorem shearBendRatio_zero_infty (t : ℂ) :
    shearBendRatio ((0 : ℂ) : OnePoint ℂ) ∞ ((-1 : ℂ) : OnePoint ℂ) (t : OnePoint ℂ) = t := by
  rw [shearBendRatio_coe_infty]
  ring

/-- Law. The cross-ratio does not depend on the direction of the edge: reversing it exchanges
the two end points and the two sides. -/
theorem shearBendRatio_swap (zm zp zl zr : OnePoint ℂ) :
    shearBendRatio zp zm zr zl = shearBendRatio zm zp zl zr :=
  crossRatio_swap zm zp zl zr

/-- Law. The cross-ratio depends on the orientation of the surface: exchanging the two sides of
the edge without reversing it inverts the cross-ratio. -/
theorem shearBendRatio_exchange (zm zp zl zr : OnePoint ℂ) :
    shearBendRatio zm zp zr zl = (shearBendRatio zm zp zl zr)⁻¹ := by
  unfold shearBendRatio
  rw [neg_div, neg_div, inv_neg, inv_div, mul_comm (idealBracket zr zp),
    mul_comm (idealBracket zr zm)]

/-- Law. The cross-ratio is unchanged when a Möbius transformation is applied to the four
points. -/
theorem shearBendRatio_smul (g : SpecialLinearGroup (Fin 2) ℂ) (zm zp zl zr : OnePoint ℂ) :
    shearBendRatio (SpecialLinearGroup.toGL g • zm) (SpecialLinearGroup.toGL g • zp)
        (SpecialLinearGroup.toGL g • zl) (SpecialLinearGroup.toGL g • zr) =
      shearBendRatio zm zp zl zr :=
  crossRatio_smul g zm zp zl zr

/-- Law. The cross-ratio is the opposite of the shape parameter of the ideal tetrahedron with
vertices `zl`, `zr`, `zp`, `zm`, read at its edge from `zl` to `zr`. -/
theorem shearBendRatio_eq_neg_shapeParameter (zm zp zl zr : OnePoint ℂ) :
    shearBendRatio zm zp zl zr = -shapeParameter ![zl, zr, zp, zm] := by
  simp only [shearBendRatio, shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [neg_div]

/-- Property. The cross-ratio does not vanish when the two points `zl`, `zr` are different from
the two end points. -/
theorem shearBendRatio_ne_zero {zm zp zl zr : OnePoint ℂ} (h1 : zl ≠ zp) (h2 : zl ≠ zm)
    (h3 : zr ≠ zp) (h4 : zr ≠ zm) : shearBendRatio zm zp zl zr ≠ 0 :=
  crossRatio_ne_zero h1 h2 h3 h4

end Ratio

section IdealVertex

/-- Value. A map from the ideal triangle has the point `b` of the plane as ideal vertex at a
corner exactly when, at that corner, its complex coordinate tends to `b` and its height to
`0`. -/
theorem hasIdealVertex_coe_iff (h : idealTriangle → UpperHalfSpace) (i : Fin 3) (b : ℂ) :
    HasIdealVertex h i (b : OnePoint ℂ) ↔
      Tendsto (fun y => (h y).z)
          (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single i 1))) (𝓝 b) ∧
        Tendsto (fun y => (h y).t)
          (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single i 1))) (𝓝 0) := by
  unfold HasIdealVertex
  rw [tendsto_idealNhds_coe_iff, nhds_prod_eq, tendsto_prod_iff']

/-- Value. A map from the ideal triangle has the ideal vertex `∞` at a corner exactly when, at
that corner, the larger of the modulus of its complex coordinate and of its height tends to
infinity. -/
theorem hasIdealVertex_infty_iff (h : idealTriangle → UpperHalfSpace) (i : Fin 3) :
    HasIdealVertex h i ∞ ↔
      Tendsto (fun y => max ‖(h y).z‖ (h y).t)
        (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single i 1))) atTop := by
  unfold HasIdealVertex
  rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  refine iff_of_eq (congrArg (fun F => Tendsto F _ atTop) (funext fun y => ?_))
  rw [Prod.norm_def, Real.norm_eq_abs, abs_of_pos (h y).t_pos]

/-- Example. The chart of the ideal triangle with vertices `0`, `1`, `∞` of the upper half-space
has the ideal vertices `0`, `1`, `∞` at the corners `0`, `1`, `2`. -/
theorem triangleChart_idealVertices (i : Fin 3) :
    HasIdealVertex triangleChart i (![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] i) :=
  hasIdealVertex_triangleChart i

/-- Law. A map from the ideal triangle has at most one ideal vertex at each corner. -/
theorem hasIdealVertex_unique {h : idealTriangle → UpperHalfSpace} {i : Fin 3}
    {w w' : OnePoint ℂ} (hw : HasIdealVertex h i w) (hw' : HasIdealVertex h i w') : w = w' :=
  hw.unique hw'

/-- Non-example. A constant map has no ideal vertex: its value is a point of hyperbolic space,
not a point at infinity. -/
theorem not_hasIdealVertex_const (q : UpperHalfSpace) (i : Fin 3) (w : OnePoint ℂ) :
    ¬ HasIdealVertex (fun _ : idealTriangle => q) i w := by
  intro h
  have := Teichmuller.idealVertex_neBot i
  unfold HasIdealVertex idealNhds at h
  rw [tendsto_comap_iff] at h
  have h1 : OnePoint.map (fun b : ℂ => ((b, 0) : ℂ × ℝ)) w =
      (((q.z, q.t) : ℂ × ℝ) : OnePoint (ℂ × ℝ)) := tendsto_nhds_unique h tendsto_const_nhds
  induction w using OnePoint.rec with
  | infty => exact OnePoint.infty_ne_coe _ h1
  | coe b => exact q.t_pos.ne (congrArg Prod.snd (OnePoint.coe_injective h1))

/-- Law. An upper triangular matrix `!![a, b; 0, d]` of `SL(2, ℂ)`, which acts on the plane at
infinity by `z ↦ (a z + b) / d`, carries the ideal vertex `z` of a map to the ideal vertex
`(a z + b) / d` of the moved map, and the ideal vertex `∞` to `∞`. -/
theorem hasIdealVertex_affine {h : idealTriangle → UpperHalfSpace} {i : Fin 3}
    (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0) :
    (∀ z : ℂ, HasIdealVertex h i (z : OnePoint ℂ) →
      HasIdealVertex (fun y => g • h y) i (((g 0 0 * z + g 0 1) / g 1 1 : ℂ) : OnePoint ℂ)) ∧
      (HasIdealVertex h i ∞ → HasIdealVertex (fun y => g • h y) i ∞) :=
  ⟨fun _ hz => hz.smul_of_lower_left_eq_zero g hc, fun hz => hz.smul_of_lower_left_eq_zero g hc⟩

end IdealVertex

section Parameter

universe u

variable {S : Type u} [TopologicalSpace S] {F E : Type*} {X : Type*} [TopologicalSpace X]

/-- Example. The punctured monogon, covered by the fan and bent by the unit complex number `u`:
its developing map sends the triangles of the fan to the images of the ideal triangle with
vertices `0`, `1`, `∞` under the powers of `z ↦ u² z + 1`.  Along the interior edge its
exponential shear-bend parameter is `u²`: there is no shear, and the bending angle is the
argument of `u²`. -/
theorem isShearBendParameter_monogon (u : ℂ) (hu : Complex.normSq u = 1) :
    IsShearBendParameter monogonTriangulation fanProj fanBase
      (monogonHolonomy (bendMatrix u hu)) (fanDev (bendMatrix u hu)) 0 (u ^ 2) := by
  refine ⟨isPleatedSurface_fanDev_bendMatrix u hu, not_isBoundaryEdge_monogon_zero, ?_⟩
  rintro ⟨⟩ ⟨⟩ k k' hne hk hk' J J' hJ hJ' hadj
  exact exists_fan_crossRatio u hu (fun h => hne (by rw [h])) (hk.trans hk'.symm) hJ hJ' hadj

/-- Law. A pleated surface has at most one exponential shear-bend parameter along an edge. -/
theorem isShearBendParameter_unique {T : IdealTriangulation S F E} {p : C(X, S)} {x₀' : X}
    {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} {e : E} {x x' : ℂ} (h : IsShearBendParameter T p x₀' ρ f e x)
    (h' : IsShearBendParameter T p x₀' ρ f e x') : x = x' := by
  obtain ⟨φ, φ', k, k', J, J', hne, hk, hk', hJ, hJ', hadj⟩ :=
    exists_adjacent_isFaceLift T h.1.1 h.1.2.1 h.2.1
  obtain ⟨zm, zp, zl, zr, hm, hp, hl, hr, -, -, -, -, rfl⟩ :=
    h.2.2 φ φ' k k' hne hk hk' J J' hJ hJ' hadj
  obtain ⟨zm', zp', zl', zr', hm', hp', hl', hr', -, -, -, -, rfl⟩ :=
    h'.2.2 φ φ' k k' hne hk hk' J J' hJ hJ' hadj
  rw [hm.unique hm', hp.unique hp', hl.unique hl', hr.unique hr']

/-- Choice. The parameter does not depend on the two lifted faces nor on the direction of the
edge: for a pleated surface, if one pair of lifted faces that meet along a lift of the edge has
ideal vertices `v` and `v'` at its corners, the third vertices `v (k + 2)` and `v' (k' + 2)`
being different from the end points `v k` and `v (k + 1)` of the developed edge, then the
cross-ratio read on this one pair is the exponential shear-bend parameter along the edge. -/
theorem isShearBendParameter_of_pair {T : IdealTriangulation S F E} {p : C(X, S)} {x₀' : X}
    {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} (h : IsPleatedSurface T p x₀' ρ f) {e : E} {φ φ' : F}
    {k k' : Fin 3} (hne : (φ, k) ≠ (φ', k')) (hk : T.side φ k = e) (hk' : T.side φ' k' = e)
    {J J' : idealTriangle → X} (hJ : IsFaceLift T p φ J) (hJ' : IsFaceLift T p φ' J')
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      T.faceMap φ y = T.faceMap φ' y' → J y = J' y')
    {v v' : Fin 3 → OnePoint ℂ} (hv : ∀ i, HasIdealVertex (fun y => f (J y)) i (v i))
    (hv' : ∀ i, HasIdealVertex (fun y => f (J' y)) i (v' i))
    (h1 : v (k + 2) ≠ v (k + 1)) (h2 : v (k + 2) ≠ v k) (h3 : v' (k' + 2) ≠ v (k + 1))
    (h4 : v' (k' + 2) ≠ v k) :
    IsShearBendParameter T p x₀' ρ f e
      (shearBendRatio (v k) (v (k + 1)) (v (k + 2)) (v' (k' + 2))) := by
  refine ⟨h, ?_, fun ψ ψ' m m' hne' hm hm' K K' hK hK' hadj' =>
    exists_crossRatio_eq_of_pair h hne hk hk' hJ hJ' hadj hv hv' h1 h2 h3 h4 hne' hm hm' hK hK'
      hadj'⟩
  rintro ⟨q, -, hq⟩
  exact hne ((hq (φ, k) hk).trans (hq (φ', k') hk').symm)

/-- Value. The parameter is read on any two lifted faces that meet along a lift of the edge: it
is the cross-ratio of the ideal vertices `zm`, `zp`, `zl` of the first developed face at its
corners `k`, `k + 1`, `k + 2` and of the ideal vertex `zr` of the second at its corner
`k' + 2`. -/
theorem isShearBendParameter_eq_shearBendRatio {T : IdealTriangulation S F E} {p : C(X, S)}
    {x₀' : X} {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} {e : E} {x : ℂ} (h : IsShearBendParameter T p x₀' ρ f e x)
    {φ φ' : F} {k k' : Fin 3} (hne : (φ, k) ≠ (φ', k')) (hk : T.side φ k = e)
    (hk' : T.side φ' k' = e) {J J' : idealTriangle → X} (hJ : IsFaceLift T p φ J)
    (hJ' : IsFaceLift T p φ' J')
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      T.faceMap φ y = T.faceMap φ' y' → J y = J' y')
    {zm zp zl zr : OnePoint ℂ} (hm : HasIdealVertex (fun y => f (J y)) k zm)
    (hp : HasIdealVertex (fun y => f (J y)) (k + 1) zp)
    (hl : HasIdealVertex (fun y => f (J y)) (k + 2) zl)
    (hr : HasIdealVertex (fun y => f (J' y)) (k' + 2) zr) :
    x = shearBendRatio zm zp zl zr := by
  obtain ⟨zm', zp', zl', zr', hm', hp', hl', hr', -, -, -, -, rfl⟩ :=
    h.2.2 φ φ' k k' hne hk hk' J J' hJ hJ' hadj
  rw [hm.unique hm', hp.unique hp', hl.unique hl', hr.unique hr']

/-- Value. The formula of the parameter when the four ideal vertices are points of the plane:
with `zm`, `zp` the backward and forward end points of the developed edge, `zl` the third vertex
of the face on its left and `zr` the third vertex of the face on its right,
`x = -(zl - zp) (zr - zm) / ((zl - zm) (zr - zp))`. -/
theorem isShearBendParameter_formula {T : IdealTriangulation S F E} {p : C(X, S)}
    {x₀' : X} {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} {e : E} {x : ℂ} (h : IsShearBendParameter T p x₀' ρ f e x)
    {φ φ' : F} {k k' : Fin 3} (hne : (φ, k) ≠ (φ', k')) (hk : T.side φ k = e)
    (hk' : T.side φ' k' = e) {J J' : idealTriangle → X} (hJ : IsFaceLift T p φ J)
    (hJ' : IsFaceLift T p φ' J')
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      T.faceMap φ y = T.faceMap φ' y' → J y = J' y')
    {zm zp zl zr : ℂ} (hm : HasIdealVertex (fun y => f (J y)) k (zm : OnePoint ℂ))
    (hp : HasIdealVertex (fun y => f (J y)) (k + 1) (zp : OnePoint ℂ))
    (hl : HasIdealVertex (fun y => f (J y)) (k + 2) (zl : OnePoint ℂ))
    (hr : HasIdealVertex (fun y => f (J' y)) (k' + 2) (zr : OnePoint ℂ)) :
    x = -((zl - zp) * (zr - zm)) / ((zl - zm) * (zr - zp)) := by
  rw [isShearBendParameter_eq_shearBendRatio h hne hk hk' hJ hJ' hadj hm hp hl hr,
    shearBendRatio_coe]

/-- Value. The normal form: if a lifted face is developed onto the ideal triangle with vertices
`-1`, `0`, `∞`, its side on the edge running from `0` to `∞`, and the lifted face across the
edge has its third vertex at `t`, then the parameter is `t`.  For a positive real number `t`
this is the position of the two triangles for the shear parameter `t` of a hyperbolic
structure, whose faces are developed in the upper half-plane. -/
theorem isShearBendParameter_normalForm {T : IdealTriangulation S F E} {p : C(X, S)}
    {x₀' : X} {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} {e : E} {x : ℂ} (h : IsShearBendParameter T p x₀' ρ f e x)
    {φ φ' : F} {k k' : Fin 3} (hne : (φ, k) ≠ (φ', k')) (hk : T.side φ k = e)
    (hk' : T.side φ' k' = e) {J J' : idealTriangle → X} (hJ : IsFaceLift T p φ J)
    (hJ' : IsFaceLift T p φ' J')
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      T.faceMap φ y = T.faceMap φ' y' → J y = J' y')
    {t : ℂ} (hm : HasIdealVertex (fun y => f (J y)) k ((0 : ℂ) : OnePoint ℂ))
    (hp : HasIdealVertex (fun y => f (J y)) (k + 1) ∞)
    (hl : HasIdealVertex (fun y => f (J y)) (k + 2) ((-1 : ℂ) : OnePoint ℂ))
    (hr : HasIdealVertex (fun y => f (J' y)) (k' + 2) (t : OnePoint ℂ)) : x = t := by
  rw [isShearBendParameter_eq_shearBendRatio h hne hk hk' hJ hJ' hadj hm hp hl hr,
    shearBendRatio_zero_infty]

/-- Value. The normal form, with the ideal vertices read in coordinates.  A developed face has
the ideal vertex `b`, a point of the plane at infinity, at a corner when its complex coordinate
tends to `b` and its height tends to `0` as the point of the triangle tends to the missing
vertex, and it has the ideal vertex `∞` when its height tends to infinity.  If the developed
face `f ∘ J` tends to `0`, `∞`, `-1` at its corners `k`, `k + 1`, `k + 2`, and the developed
face across the edge tends to the point `t` of the plane at its corner `k' + 2`, then the
parameter is `t`. -/
theorem isShearBendParameter_normalForm_coords {T : IdealTriangulation S F E} {p : C(X, S)}
    {x₀' : X} {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} {e : E} {x : ℂ} (h : IsShearBendParameter T p x₀' ρ f e x)
    {φ φ' : F} {k k' : Fin 3} (hne : (φ, k) ≠ (φ', k')) (hk : T.side φ k = e)
    (hk' : T.side φ' k' = e) {J J' : idealTriangle → X} (hJ : IsFaceLift T p φ J)
    (hJ' : IsFaceLift T p φ' J')
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      T.faceMap φ y = T.faceMap φ' y' → J y = J' y')
    {t : ℂ}
    (hm : Tendsto (fun y : idealTriangle => ((f (J y)).z, (f (J y)).t))
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single k 1))) (𝓝 (0, 0)))
    (hp : Tendsto (fun y : idealTriangle => (f (J y)).t)
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single (k + 1) 1))) atTop)
    (hl : Tendsto (fun y : idealTriangle => ((f (J y)).z, (f (J y)).t))
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single (k + 2) 1))) (𝓝 (-1, 0)))
    (hr : Tendsto (fun y : idealTriangle => ((f (J' y)).z, (f (J' y)).t))
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single (k' + 2) 1))) (𝓝 (t, 0))) :
    x = t :=
  isShearBendParameter_normalForm h hne hk hk' hJ hJ' hadj (tendsto_idealNhds_coe_iff.2 hm)
    (tendsto_idealNhds_infty_of_t hp) (tendsto_idealNhds_coe_iff.2 hl)
    (tendsto_idealNhds_coe_iff.2 hr)

/-- Law. The parameter does not depend on the position in hyperbolic space: moving the map by
an isometry, the Poincaré extension of a matrix `g` of `SL(2, ℂ)`, and conjugating the
homomorphism by `g` keeps the exponential shear-bend parameters. -/
theorem isShearBendParameter_conj {T : IdealTriangulation S F E} {p : C(X, S)} {x₀' : X}
    {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} {e : E} {x : ℂ} (g : SpecialLinearGroup (Fin 2) ℂ)
    (h : IsShearBendParameter T p x₀' ρ f e x) :
    IsShearBendParameter T p x₀' ((MulAut.conj g).toMonoidHom.comp ρ) (fun y => g • f y) e x := by
  refine ⟨h.1.conj g, h.2.1, fun φ φ' k k' hne hk hk' J J' hJ hJ' hadj => ?_⟩
  obtain ⟨zm, zp, zl, zr, hm, hp, hl, hr, h1, h2, h3, h4, rfl⟩ :=
    h.2.2 φ φ' k k' hne hk hk' J J' hJ hJ' hadj
  have hinj := MulAction.injective (SpecialLinearGroup.toGL g) (β := OnePoint ℂ)
  exact ⟨_, _, _, _, hm.smul g, hp.smul g, hl.smul g, hr.smul g, hinj.ne h1, hinj.ne h2,
    hinj.ne h3, hinj.ne h4, (crossRatio_smul g zm zp zl zr).symm⟩

/-- Value. Along the interior edge of the punctured monogon bent by the unit complex number `u`,
the number `u²` is the only exponential shear-bend parameter. -/
theorem isShearBendParameter_monogon_iff (u : ℂ) (hu : Complex.normSq u = 1) (x : ℂ) :
    IsShearBendParameter monogonTriangulation fanProj fanBase
      (monogonHolonomy (bendMatrix u hu)) (fanDev (bendMatrix u hu)) 0 x ↔ x = u ^ 2 :=
  ⟨fun h => isShearBendParameter_unique h (isShearBendParameter_monogon u hu),
    fun h => h ▸ isShearBendParameter_monogon u hu⟩

/-- Value. The flat fan, the punctured monogon developed in the vertical half-plane over the
real axis by the powers of `z ↦ z + 1`, has the exponential shear-bend parameter `1`: no shear
and no bending. -/
theorem isShearBendParameter_monogon_flat (h1 : Complex.normSq 1 = 1) :
    IsShearBendParameter monogonTriangulation fanProj fanBase
      (monogonHolonomy (bendMatrix 1 h1)) (fanDev (bendMatrix 1 h1)) 0 1 := by
  have h := isShearBendParameter_monogon 1 h1
  rwa [one_pow] at h

/-- Value. The fan bent by a right angle, developed by the powers of `z ↦ i z + 1`, has the
exponential shear-bend parameter `i`, and neither `-i` nor `1`. -/
theorem isShearBendParameter_monogon_bent (u : ℂ) (hu : Complex.normSq u = 1)
    (h2 : u ^ 2 = Complex.I) (x : ℂ) :
    IsShearBendParameter monogonTriangulation fanProj fanBase
      (monogonHolonomy (bendMatrix u hu)) (fanDev (bendMatrix u hu)) 0 x ↔ x = Complex.I := by
  rw [isShearBendParameter_monogon_iff, h2]

/-- Example. The sphere with three punctures, glued from two ideal triangles, with its complete
hyperbolic structure: the upper half-plane, included in hyperbolic space as the vertical
half-plane over the real axis, is a pleated surface without bending for the inclusion of the
level two group of `SL(2, ℤ)` in `SL(2, ℂ)`.  Its exponential shear-bend parameters along the
three edges are all `1`: two lifted faces with a common side are placed like the ideal
triangles with vertices `0`, `1`, `∞` and `-1`, `0`, `∞`. -/
theorem isShearBendParameter_sphere (e : Fin 3) :
    IsShearBendParameter sphereTriangulation sphereProj UpperHalfPlane.I sphereHolonomy
      verticalPlane e 1 :=
  ⟨isPleatedSurface_verticalPlane, not_isBoundaryEdge_sphere e,
    fun _ _ _ _ hne hk hk' _ _ hJ hJ' hadj => exists_sphere_crossRatio hne hk hk' hJ hJ' hadj⟩

/-- Value. Along each edge of the sphere with three punctures the number `1` is the only
exponential shear-bend parameter of the pleated surface without bending: not `-1`, the value
of the cross-ratio without its sign. -/
theorem isShearBendParameter_sphere_iff (e : Fin 3) (x : ℂ) :
    IsShearBendParameter sphereTriangulation sphereProj UpperHalfPlane.I sphereHolonomy
      verticalPlane e x ↔ x = 1 :=
  ⟨fun h => isShearBendParameter_unique h (isShearBendParameter_sphere e),
    fun h => h ▸ isShearBendParameter_sphere e⟩

/-- Value. Without bending the parameters are the shear parameters: let `x` be the shear
parameters, along the edges of `T`, of a hyperbolic structure on `S` with developing map `dev`
into the upper half-plane (`Teichmuller.IsShearCoordinates`).  If the developing map followed by
the inclusion of the upper half-plane in hyperbolic space, as the vertical half-plane over the
real axis, is a pleated surface for a homomorphism `ρ`, then its exponential shear-bend
parameter along an edge `e` that is not a boundary edge is the positive real number `x e`. -/
theorem isShearBendParameter_of_isShearCoordinates {T : IdealTriangulation S F E} {p : C(X, S)}
    {x₀' : X} {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {dev : X → UpperHalfPlane} {x : E → ℝ} (hx : IsShearCoordinates T p dev x)
    (h : IsPleatedSurface T p x₀' ρ fun y => verticalPlane (dev y)) {e : E}
    (he : ¬ T.IsBoundaryEdge e) :
    IsShearBendParameter T p x₀' ρ (fun y => verticalPlane (dev y)) e (x e : ℂ) := by
  refine ⟨h, he, fun f f' k k' hne hk hk' J J' hJ hJ' hadj => ?_⟩
  have h1 := exists_crossRatio_of_isShearCoordinates hx hne (hk.trans hk'.symm) hJ hJ' hadj
  rwa [hk] at h1

/-- Value. The complete hyperbolic structure of the sphere with three punctures, developed in
the upper half-plane, its universal covering space, by the identity, has shear parameters along the edges of the triangulation
(`Teichmuller.IsShearCoordinates`), and these are the exponential shear-bend parameters of the
pleated surface obtained by including the upper half-plane in hyperbolic space: both are `1`
along the three edges. -/
theorem isShearBendParameter_sphere_isShearCoordinates :
    (∃ x : Fin 3 → ℝ, IsShearCoordinates sphereTriangulation sphereProj id x) ∧
      ∀ x : Fin 3 → ℝ, IsShearCoordinates sphereTriangulation sphereProj id x → ∀ e : Fin 3,
        x e = 1 ∧ IsShearBendParameter sphereTriangulation sphereProj UpperHalfPlane.I
          sphereHolonomy verticalPlane e (x e : ℂ) := by
  refine ⟨⟨fun _ => 1, isShearCoordinates_sphereProj⟩, fun x hx e => ?_⟩
  have h : IsShearBendParameter sphereTriangulation sphereProj UpperHalfPlane.I sphereHolonomy
      (fun y => verticalPlane (id y)) e (x e : ℂ) :=
    isShearBendParameter_of_isShearCoordinates hx isPleatedSurface_verticalPlane
      (not_isBoundaryEdge_sphere e)
  have h1 : ((x e : ℝ) : ℂ) = 1 := isShearBendParameter_unique h (isShearBendParameter_sphere e)
  exact ⟨by exact_mod_cast h1, h⟩

/-- Property. An exponential shear-bend parameter is not zero. -/
theorem isShearBendParameter_ne_zero {T : IdealTriangulation S F E} {p : C(X, S)} {x₀' : X}
    {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} {e : E} {x : ℂ} (h : IsShearBendParameter T p x₀' ρ f e x) :
    x ≠ 0 := by
  obtain ⟨φ, φ', k, k', J, J', hne, hk, hk', hJ, hJ', hadj⟩ :=
    exists_adjacent_isFaceLift T h.1.1 h.1.2.1 h.2.1
  obtain ⟨zm, zp, zl, zr, -, -, -, -, h1, h2, h3, h4, rfl⟩ :=
    h.2.2 φ φ' k k' hne hk hk' J J' hJ hJ' hadj
  exact crossRatio_ne_zero h1 h2 h3 h4

/-- Non-example. There is no exponential shear-bend parameter along a boundary edge, which has a
face on one side only. -/
theorem not_isShearBendParameter_of_isBoundaryEdge {T : IdealTriangulation S F E} {p : C(X, S)}
    {x₀' : X} {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} {e : E} (he : T.IsBoundaryEdge e) (x : ℂ) :
    ¬ IsShearBendParameter T p x₀' ρ f e x :=
  fun h => h.2.1 he

/-- Non-example. The bent punctured monogon has no exponential shear-bend parameter along its
boundary edge. -/
theorem not_isShearBendParameter_monogon_boundary (u : ℂ) (hu : Complex.normSq u = 1) (x : ℂ) :
    ¬ IsShearBendParameter monogonTriangulation fanProj fanBase
      (monogonHolonomy (bendMatrix u hu)) (fanDev (bendMatrix u hu)) 1 x :=
  not_isShearBendParameter_of_isBoundaryEdge isBoundaryEdge_monogon_one x

/-- Non-example. With the trivial homomorphism no map of the fan has an exponential shear-bend
parameter along the interior edge of the punctured monogon, not even the bent developing maps:
the pair is not a pleated surface. -/
theorem not_isShearBendParameter_monogon_trivial (f : fan → UpperHalfSpace) (x : ℂ) :
    ¬ IsShearBendParameter monogonTriangulation fanProj fanBase
      (1 : FundamentalGroup (IdealRealization monogonSide) (fanProj fanBase) →*
        SpecialLinearGroup (Fin 2) ℂ) f 0 x :=
  fun h => not_isPleatedSurface_fan_one f h.1

end Parameter

end ShearBendSanity

end Hyperbolic
