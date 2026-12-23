/-
The coordinates of a ball centre and the images of its parts.
-/
import Canon.Lemmas.CassonGordon.Gadget.LegMap
import Canon.Lemmas.CassonGordon.StarFilling.CircleProduct
import Canon.Lemmas.CassonGordon.StarFilling.LegCohomology
import Canon.Lemmas.Knot.PretzelCover.Outer

/-!
# The coordinates of a ball centre

The centre for a character which is a unit on the fibre is the product of a star-shaped part of
space with the circle.  In an arm the angle is a power of the unit of the first coordinate and the
position is that of a point of the cone over a disc of the pretzel cover, in the two invariant
coordinates of the region; far out a circle round the second coordinate goes to a circle round the
centre of the disc.

## Main definitions

* `CassonGordon.BallCoords K σ m`: such coordinates on a centre.
* `CassonGordon.BallCoords.centreMap`, `CassonGordon.BallCoords.regionMap`,
  `CassonGordon.Gadget.legIn`: the parts in a space containing the gadget.

## Main results

* `CassonGordon.BallCoords.range_regionMap`: a region is the meeting of the centre with a leg.
* `CassonGordon.BallCoords.legIn_eq_centreMap`: how a leg meets the centre.
-/

open Set Function Topology Manifold
open Knot.CassonGordon.SquareSurface (pairEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- The distance from the origin of `ℂ × ℝ`. -/
def ballRadius (q : ℂ × ℝ) : ℝ := √(‖q.1‖ ^ 2 + q.2 ^ 2)

/-- It is continuous. -/
theorem continuous_ballRadius : Continuous ballRadius := by
  unfold ballRadius
  fun_prop

/-- On a multiple of a point of the sphere it is the factor. -/
theorem ballRadius_smul {R : ℝ} (hR : 0 ≤ R) {q : ℂ × ℝ}
    (hq : q ∈ Knot.PretzelCover.sphereTwo) : ballRadius (R • q) = R := by
  have h : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq
  rw [ballRadius, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hR, smul_eq_mul,
    mul_pow, mul_pow, ← mul_add, h, mul_one, Real.sqrt_sq hR]

/-- The half space of the invariant coordinates of a region: a positive length and a complex
number. -/
abbrev regionDomain : Set (ℝ × ℂ) := Ioi (0 : ℝ) ×ˢ univ

/-- The half space is star-shaped about each of its points. -/
theorem starConvex_regionDomain (q : regionDomain) :
    StarConvex ℝ (q : ℝ × ℂ) regionDomain :=
  ((convex_Ioi (0 : ℝ)).prod convex_univ).starConvex q.2

variable {G : Type} [CommGroup G] {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]

/-- The invariant coordinates of a point of the region, as a point of the half space. -/
def Leg.regionPoint (L' : Leg G) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region) :
    regionDomain :=
  ⟨(‖(L'.coord v).1‖, (L'.coord v).2), norm_pos_iff.2 (L'.coord_fst_ne_zero hv), mem_univ _⟩

/-- Coordinates of a ball centre with discs of height `σ` and exponents `m`. -/
structure BallCoords (K : Centre L C) (σ : ℝ) (m : Fin 3 → ℕ) where
  /-- The positions. -/
  domain : Set (ℂ × ℝ)
  /-- They contain the origin. -/
  zero_mem : (0 : ℂ × ℝ) ∈ domain
  /-- They are star-shaped about it. -/
  starConvex : StarConvex ℝ (0 : ℂ × ℝ) domain
  /-- Position and angle. -/
  coords : C ≃ₜ domain × Circle
  /-- The rotation of the angle by an element of the group. -/
  twist : G → Circle
  /-- The group rotates the angle. -/
  coords_smul : ∀ g x, coords (g • x) = ((coords x).1, twist g * (coords x).2)
  /-- The position of an arm in the invariant coordinates. -/
  regionPos : Fin 3 → C(regionDomain, domain)
  /-- It is an embedding. -/
  isEmbedding_regionPos : ∀ i, IsEmbedding (regionPos i)
  /-- The position of a point of an arm. -/
  pos_arm : ∀ i, ∀ v ∈ Leg.region, ∀ h : 0 < ‖((L i).coord v).1‖,
    (coords (K.arm i v)).1 = regionPos i ⟨(‖((L i).coord v).1‖, ((L i).coord v).2), h, mem_univ _⟩
  /-- The angle of a point of an arm. -/
  angle_arm : ∀ i, ∀ v ∈ Leg.region, ((coords (K.arm i v)).2 : ℂ) = Leg.unit v ^ m i
  /-- The radius of the circles in the discs. -/
  radius : ℝ
  /-- It is positive. -/
  radius_pos : 0 < radius
  /-- It is less than one. -/
  radius_lt_one : radius < 1
  /-- The level beyond which the arms are conical. -/
  level : ℝ
  /-- It is at least one. -/
  one_le_level : 1 ≤ level
  /-- Beyond the level the positions contain the sphere without the three centres. -/
  smul_mem : ∀ R, level ≤ R → ∀ q ∈ Knot.PretzelCover.sphereTwo,
    (∀ i, q ≠ Knot.PretzelCover.disc σ i 0) → R • q ∈ domain
  /-- There a circle round the second coordinate is one round the centre of a disc. -/
  regionPos_circle : ∀ i R, level ≤ R → ∀ (z : Circle) (h : ((1 : ℝ), (R : ℂ) * z) ∈ regionDomain),
    (regionPos i ⟨((1 : ℝ), (R : ℂ) * z), h⟩ : ℂ × ℝ) =
      R • Knot.PretzelCover.disc σ i ((radius : ℂ) * z)
  /-- Beyond the level the distance is the length of the second coordinate. -/
  lt_ballRadius_regionPos : ∀ i R, level ≤ R → ∀ p : regionDomain,
    R < ballRadius (regionPos i p) ↔ R < ‖(p : ℝ × ℂ).2‖
  /-- A ball is compact up to the bounded parts of the arms. -/
  exists_isCompact_cover : ∀ R : ℝ, ∃ Kc : Set C, IsCompact Kc ∧
    {x | ballRadius ((coords x).1 : ℂ × ℝ) ≤ R} ⊆
      Kc ∪ ⋃ i, K.arm i '' (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ 2})

variable {K : Centre L C} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [MulAction G W]
  {X : Type} [TopologicalSpace X]

/-- A leg in a space containing the gadget. -/
def Gadget.legIn (Γ : Gadget K W) (j : C(W, X)) (i : Fin 3) : C((L i).Plane, X) :=
  j.comp (Γ.legMap i 1)

/-- The part of the leg in a space containing the gadget. -/
def Gadget.legSet (Γ : Gadget K W) (j : C(W, X)) (i : Fin 3) : Set X := j '' range (Γ.leg i)

/-- The centre in a space containing the gadget. -/
def Gadget.centreSet (Γ : Gadget K W) (j : C(W, X)) : Set X := j '' range Γ.centre

variable (Γ : Gadget K W) (j : C(W, X))

/-- A point of a leg in the ambient space. -/
theorem Gadget.legIn_apply (i : Fin 3) (v : (L i).Plane) :
    Γ.legIn j i v = j (Γ.leg i (inducedClass (L i).char 1 v)) := rfl

/-- The map of a leg is a local homeomorphism. -/
theorem Gadget.isLocalHomeomorph_legIn (hj : IsOpenEmbedding j) (i : Fin 3) :
    IsLocalHomeomorph (Γ.legIn j i) :=
  hj.isLocalHomeomorph.comp (Γ.isLocalHomeomorph_legMap i 1)

/-- Its fibres are the orbits of the kernel of the character. -/
theorem Gadget.legIn_eq_iff (hj : IsOpenEmbedding j) (i : Fin 3) (v v' : (L i).Plane) :
    Γ.legIn j i v = Γ.legIn j i v' ↔ ∃ h ∈ (L i).char.ker, h • v' = v :=
  hj.injective.eq_iff.trans (Γ.legMap_eq_iff i 1 v v')

/-- If the character is onto, the whole leg is covered. -/
theorem Gadget.range_legIn {i : Fin 3} (hsurj : Surjective (L i).char) :
    range (Γ.legIn j i) = Γ.legSet j i := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact mem_image_of_mem _ (mem_range_self _)
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq q
    obtain ⟨h, rfl⟩ := hsurj g
    refine ⟨h • v, ?_⟩
    rw [Γ.legIn_apply, inducedClass_eq_iff.2 ⟨h, mul_inv_cancel ((L i).char h), rfl⟩]

namespace BallCoords

variable {σ : ℝ} {m : Fin 3 → ℕ} (D : BallCoords K σ m)

/-- The centre in a space containing the gadget, in the coordinates. -/
def centreMap : C(D.domain × Circle, X) :=
  j.comp ((⟨Γ.centre, Γ.isOpenEmbedding_centre.continuous⟩ : C(C, W)).comp
    ⟨D.coords.symm, D.coords.symm.continuous⟩)

/-- The map of the centre is an open embedding. -/
theorem isOpenEmbedding_centreMap (hj : IsOpenEmbedding j) :
    IsOpenEmbedding (D.centreMap Γ j) :=
  hj.comp (Γ.isOpenEmbedding_centre.comp D.coords.symm.isOpenEmbedding)

/-- Its range is the centre. -/
theorem range_centreMap : range (D.centreMap Γ j) = Γ.centreSet j := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact mem_image_of_mem _ (mem_range_self _)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨D.coords x, congrArg (fun y => j (Γ.centre y)) (D.coords.symm_apply_apply x)⟩

/-- A point of the centre in the coordinates. -/
theorem centreMap_coords (x : C) : D.centreMap Γ j (D.coords x) = j (Γ.centre x) :=
  congrArg (fun y => j (Γ.centre y)) (D.coords.symm_apply_apply x)

/-- The group rotates the centre. -/
theorem smul_centreMap [MulAction G X] (hg : ∀ (g : G) w, j (g • w) = g • j w) (g : G)
    (p : D.domain × Circle) : g • D.centreMap Γ j p = D.centreMap Γ j (p.1, D.twist g * p.2) := by
  show g • j (Γ.centre (D.coords.symm p)) = _
  rw [← hg, ← Γ.centre_smul, ← D.centreMap_coords Γ j, D.coords_smul,
    D.coords.apply_symm_apply]

/-- A region in the coordinates. -/
def regionMap (i : Fin 3) : C(regionDomain × Circle, X) :=
  (D.centreMap Γ j).comp ((D.regionPos i).prodMap (ContinuousMap.id Circle))

/-- It is an embedding. -/
theorem isEmbedding_regionMap (hj : IsOpenEmbedding j) (i : Fin 3) :
    IsEmbedding (D.regionMap Γ j i) :=
  (D.isOpenEmbedding_centreMap Γ j hj).isEmbedding.comp
    ((D.isEmbedding_regionPos i).prodMap IsEmbedding.id)

/-- **A leg meets the centre in the arm.** -/
theorem legIn_eq_centreMap (i : Fin 3) {v : (L i).Plane}
    (hv : (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region) :
    Γ.legIn j i v = D.centreMap Γ j (D.coords (K.arm i v)) := by
  rw [Γ.legIn_apply, D.centreMap_coords, (Γ.leg_eq_centre_iff i 1 v (K.arm i v)).2
    ⟨hv, one_smul G _⟩]

/-- A point of a leg in the centre is in the region. -/
theorem mem_region_of_legIn_eq (hj : IsOpenEmbedding j) (i : Fin 3) {v : (L i).Plane}
    {p : D.domain × Circle} (e : Γ.legIn j i v = D.centreMap Γ j p) :
    (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region ∧ D.coords (K.arm i v) = p := by
  obtain ⟨hv, hx⟩ := (Γ.leg_eq_centre_iff i 1 v (D.coords.symm p)).1 (hj.injective e)
  rw [one_smul] at hx
  exact ⟨hv, by rw [hx, D.coords.apply_symm_apply]⟩

/-- The coordinates of the arm. -/
theorem coords_arm (i : Fin 3) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region) :
    D.coords (K.arm i v) = (D.regionPos i ((L i).regionPoint hv), (D.coords (K.arm i v)).2) :=
  Prod.ext (D.pos_arm i v hv (norm_pos_iff.2 ((L i).coord_fst_ne_zero hv))) rfl

/-- **A region is the meeting of the centre with a leg.** -/
theorem range_regionMap (hj : IsOpenEmbedding j) (hm : ∀ i, 0 < m i) {i : Fin 3}
    (hsurj : Surjective (L i).char) :
    range (D.regionMap Γ j i) = Γ.centreSet j ∩ Γ.legSet j i := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨p, z⟩, rfl⟩
    refine ⟨(D.range_centreMap Γ j).subset (mem_range_self _), (Γ.range_legIn j hsurj).subset ?_⟩
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((z : Circle) : ℂ) (hm i)
    have hu1 : ‖u‖ = 1 := by
      have h := congrArg norm hu
      rw [norm_pow, Circle.norm_coe] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) (hm i).ne').1 h
    set r : ℝ := 1 + (p : ℝ × ℂ).1⁻¹ with hr
    have hr1 : 1 < r := by rw [hr]; linarith [inv_pos.2 (show 0 < (p : ℝ × ℂ).1 from p.2.1)]
    set v := pairEquiv ((r : ℂ) * u, (p : ℝ × ℂ).2 * u ^ (L i).weight) with hvdef
    have hf : ‖Leg.fst v‖ = r := by
      rw [hvdef, Leg.fst_pairEquiv, norm_mul, Complex.norm_real, hu1, mul_one,
        Real.norm_of_nonneg (zero_le_one.trans hr1.le)]
    have hv : v ∈ Leg.region := by rw [Leg.mem_region, hf]; exact hr1
    have hunit : Leg.unit v = u := by
      rw [Leg.unit, hf, hvdef, Leg.fst_pairEquiv, mul_div_cancel_left₀ _
        (by exact_mod_cast (zero_lt_one.trans hr1).ne')]
    have hp : (L i).regionPoint hv = p := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show ‖((L i).coord v).1‖ = _
        rw [(L i).norm_coord_fst hv, hf, hr, add_sub_cancel_left, inv_inv]
      · show Leg.snd v * Leg.unit v ^ (-(L i).weight) = _
        rw [hunit, hvdef, Leg.snd_pairEquiv, mul_assoc, ← zpow_add₀ (norm_ne_zero_iff.1
          (hu1.trans_ne one_ne_zero)), add_neg_cancel, zpow_zero, mul_one]
    clear_value v
    refine ⟨⟨v, (L i).mem_points_of_mem_region hv⟩, ?_⟩
    refine (D.legIn_eq_centreMap Γ j i (v := ⟨v, (L i).mem_points_of_mem_region hv⟩) hv).trans
      (congrArg (D.centreMap Γ j) ((D.coords_arm i hv).trans (Prod.ext ?_ (Subtype.ext ?_))))
    · exact congrArg (D.regionPos i) hp
    show ((D.coords (K.arm i v)).2 : ℂ) = (z : ℂ)
    rw [D.angle_arm i v hv, hunit, hu]
  · rintro y ⟨hy, hy'⟩
    obtain ⟨p, rfl⟩ := (D.range_centreMap Γ j).symm.subset hy
    obtain ⟨v, e⟩ := (Γ.range_legIn j hsurj).symm.subset hy'
    obtain ⟨hv, rfl⟩ := D.mem_region_of_legIn_eq Γ j hj i e
    exact ⟨((L i).regionPoint hv, (D.coords (K.arm i v)).2),
      congrArg (D.centreMap Γ j) (D.coords_arm i hv).symm⟩

end BallCoords

end CassonGordon
