/-
Tests of fibred knots and of fibre surfaces.
-/
import Canon.Knot.Fibred
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.Torus
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Knot.FibreSequence
import Canon.Lemmas.Knot.Fibred
import Canon.Lemmas.Knot.FibredAlexander
import Canon.Lemmas.Knot.NonFibred
import Canon.Lemmas.Knot.OpenBookCharts
import Canon.Lemmas.Knot.OpenBookFibration
import Canon.Lemmas.Knot.OpenBookGreatSphere
import Canon.Lemmas.Knot.SeifertDisc
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Topology.FibersOverCircle

/-!
# Tests of fibred knots and of fibre surfaces

* Examples: the unknot of the 3-sphere is fibred, by the open book whose pages are the closed
  halves of the great 2-spheres through it; every page is a fibre surface, and every fibre
  surface of this unknot is a disc.  The trefoil, the
  torus knot `T(3, 2)` of the 3-sphere, is fibred by the Milnor map of `Z₁³ - Z₂²`; its fibre
  surfaces, the closed Milnor fibres, are tori with one boundary circle, and none of its fibre
  surfaces is a disc; the two trefoils of `ℝ³` are fibred in the 3-sphere.
* Non-examples: a page with the knot removed, a great 2-sphere through the unknot and the empty
  set are not fibre surfaces; a torus with one hole bounded by the unknot is a Seifert surface
  of the unknot but not a fibre surface; a knot in a manifold that is not connected, or in a
  Hausdorff manifold that is not compact, such as `ℝ³`, is not fibred; in real projective
  three-space, a closed 3-manifold, the projective line that is the image of the great circle
  of the quaternions `a + b i` is not fibred; in the 3-sphere, the closed braids of the word
  `σ₀ σ₀ σ₁ σ₀⁻¹ σ₂⁻¹ σ₁ σ₂⁻¹` on four strands, a braid word of the knot `6₁`, are knots that
  are not fibred.
* Properties: the ambient manifold of a fibred knot is connected and, when Hausdorff, compact;
  a fibre surface is a compact Seifert surface of the knot, the closure of a fibre;
  a knot is fibred exactly when it has a fibre surface; both notions depend only on the image of
  the knot and are invariant under diffeomorphisms of the ambient manifold, isotopic knots of
  the 3-sphere are fibred together, and so are mirror images; the complement of a fibred knot
  fibres over the circle in the sense of `Topology.FibersOverCircle`; a fibre surface minus the
  knot is connected, its inclusion into the complement of the knot is injective on fundamental
  groups with image the kernel of a homomorphism of the group of the knot onto the integers,
  and for the unknot of the 3-sphere it is simply connected; a fibred knot of the
  3-sphere with cyclic group is carried onto the unknot by a homeomorphism of the sphere; the
  Alexander polynomials of a fibred knot of the 3-sphere are monic, with highest and lowest
  coefficient `1` or `-1`, so that a knot with an Alexander polynomial whose leading coefficient
  is neither `1` nor `-1` is not fibred.
-/

namespace Knot

namespace FibredSanity

open scoped Manifold ContDiff

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']

/-! ### Examples -/

/-- The angular coordinate of the open book of the 3-sphere is a fibration of the complement of
the unknot by Seifert surfaces. -/
theorem isFibration_unknotProj : IsFibration Knot.unknot.toSphere Knot.OpenBook.unknotProj :=
  Knot.OpenBook.isFibration_unknotProj

/-- The unknot of the 3-sphere is fibred. -/
theorem isFibred_unknot_toSphere : IsFibred Knot.unknot.toSphere :=
  ⟨_, isFibration_unknotProj⟩

/-- Every page of the open book of the 3-sphere is a fibre surface of the unknot of the
3-sphere. -/
theorem isFibreSurface_unknot_toSphere_page (θ : Circle) :
    IsFibreSurface Knot.unknot.toSphere (Knot.OpenBook.page θ) :=
  Knot.OpenBook.isFibreSurface_page θ

/-- The closed half `x₃ = 0`, `x₂ ≥ 0` of a great 2-sphere of the 3-sphere, one of the pages, is a
fibre surface of the unknot of the 3-sphere, the great circle `x₂ = x₃ = 0`. -/
theorem isFibreSurface_unknot_toSphere_halfGreatSphere :
    IsFibreSurface Knot.unknot.toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 2} := by
  have h : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 2} =
      Knot.OpenBook.page 1 := Set.ext fun x => Knot.OpenBook.mem_page_one_iff.symm
  rw [h]
  exact isFibreSurface_unknot_toSphere_page 1

/-- Every fibre surface of the unknot of the 3-sphere is a disc: a surface of genus zero with
one boundary circle. -/
theorem isOfType_zero_of_isFibreSurface_unknot_toSphere
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsFibreSurface Knot.unknot.toSphere F) : Surface.IsOfType F 0 1 0 :=
  h.isOfType_zero_unknot

/-- The trefoil is fibred: the torus knot `T(3, 2)` of the 3-sphere is a fibred knot. -/
theorem isFibred_torusKnot_three_two (h : Int.gcd 3 2 = 1) : IsFibred (Knot.torusKnot 3 2 h) :=
  Knot.TrefoilFibre.isFibred_torusKnot_three_two h

/-- The curve `Z₁³ = Z₂²` of the 3-sphere, the trefoil, in the complex coordinates
`Z₁ = √2 (x₀ + i x₁)`, `Z₂ = √2 (x₂ + i x₃)`. -/
abbrev cuspLink : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x |
    (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 0 + (x : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I)) ^ 3 =
      (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 * Complex.I)) ^ 2}

/-- The closed Milnor fibre of the trefoil over the point `θ` of the unit circle: the set of the
3-sphere where `Z₁³ - Z₂²`, in the coordinates `Z₁ = √2 (x₀ + i x₁)`, `Z₂ = √2 (x₂ + i x₃)`, is
a non-negative multiple of `θ`. -/
abbrev milnorFibre (θ : Circle) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ∃ c : ℝ, 0 ≤ c ∧
    (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 0 + (x : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I)) ^ 3 -
      (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 3 * Complex.I)) ^ 2 = c * θ}

/-- The Milnor fibration of the trefoil.  Let `K` be a knot of the 3-sphere whose image is the
curve `cuspLink`, the trefoil `Z₁³ = Z₂²`.  For every point `θ` of the unit circle, the set
`milnorFibre θ` where `Z₁³ - Z₂²` is a non-negative multiple of `θ` is a fibre surface of `K`,
and it is a torus with one boundary circle. -/
theorem isFibreSurface_trefoil_milnorFibre
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.carrier = cuspLink) (θ : Circle) :
    IsFibreSurface K (milnorFibre θ) ∧ Surface.IsOfType (milnorFibre θ) 1 1 0 := by
  have h : Int.gcd 3 2 = 1 := by decide
  have hK' : K.carrier = (Knot.torusKnot 3 2 h).carrier := by
    rw [hK, Knot.TrefoilFibre.carrier_torusKnot_three_two]
    exact Set.ext fun x => sub_eq_zero.symm
  exact ⟨(Knot.isFibreSurface_congr hK').2 (Knot.TrefoilFibre.isFibreSurface_closedFibre h θ),
    Knot.Milnor.isOfType_closedFibre θ⟩

/-- No fibre surface of the trefoil `T(3, 2)` is a disc, unlike those of the unknot. -/
theorem not_isOfType_zero_of_isFibreSurface_torusKnot_three_two (h : Int.gcd 3 2 = 1)
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hF : IsFibreSurface (Knot.torusKnot 3 2 h) F) : ¬ Surface.IsOfType F 0 1 0 := fun h0 =>
  Knot.not_isSeifertSurface_torusKnot_three_two_disc h ⟨F, hF.isSeifertSurface, h0⟩

/-- The right-handed trefoil of `ℝ³`, carried to the 3-sphere by the inverse stereographic
projection, is fibred: it is isotopic to the torus knot `T(3, 2)`. -/
theorem isFibred_rightTrefoil_toSphere : IsFibred Knot.rightTrefoil.toSphere :=
  (Knot.isFibred_iff_of_isotopic_sphere
    (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide))).2
    (Knot.TrefoilFibre.isFibred_torusKnot_three_two (by decide))

/-- The left-handed trefoil of `ℝ³` is fibred in the 3-sphere as well: its mirror image is the
right-handed trefoil. -/
theorem isFibred_leftTrefoil_toSphere : IsFibred Knot.leftTrefoil.toSphere :=
  (Knot.isFibred_mirror_toSphere_iff Knot.leftTrefoil).1 isFibred_rightTrefoil_toSphere

/-! ### Non-examples -/

/-- A page of the open book with the unknot removed, a fibre of the fibration itself, is not a
fibre surface of the unknot: a fibre surface contains the knot. -/
theorem not_isFibreSurface_unknot_toSphere_page_diff_axis (θ : Circle) :
    ¬ IsFibreSurface Knot.unknot.toSphere (Knot.OpenBook.page θ \ Knot.OpenBook.axis) := by
  intro h
  obtain ⟨p, hp⟩ := carrier_nonempty Knot.unknot.toSphere
  exact (h.1 hp).2 (Knot.OpenBook.carrier_unknot_toSphere ▸ hp)

/-- The open half `x₃ = 0`, `x₂ > 0` of a great 2-sphere of the 3-sphere, a fibre of the open book
without the knot, is not a fibre surface of the unknot of the 3-sphere. -/
theorem not_isFibreSurface_unknot_toSphere_openHalfGreatSphere :
    ¬ IsFibreSurface Knot.unknot.toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ 0 < (x : EuclideanSpace ℝ (Fin 4)) 2} := by
  intro h
  obtain ⟨p, hp⟩ := carrier_nonempty Knot.unknot.toSphere
  have h2 : (p : EuclideanSpace ℝ (Fin 4)) 2 = 0 :=
    (Knot.OpenBook.mem_axis_iff.1 (Knot.OpenBook.carrier_unknot_toSphere ▸ hp)).1
  exact absurd (h.1 hp).2 (by rw [h2]; exact lt_irrefl 0)

/-- The great 2-sphere `x₃ = 0` of the 3-sphere, a closed surface through the unknot, is not a
fibre surface of the unknot. -/
theorem not_isFibreSurface_unknot_toSphere_greatSphere :
    ¬ IsFibreSurface Knot.unknot.toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} :=
  fun h => not_isSeifertSurface_greatSphere h.isSeifertSurface

/-- A torus with one hole bounded by the unknot of the 3-sphere.  The torus
`q₁² (7 + q₀²) = (9 - s) (s - 1)`, where `s = 8 (1 + q₂)² + q₀²`, of `ℝ³` meets the plane `q₂ = 0`
in the unit circle; this is the image in the 3-sphere, by the inverse of the stereographic
projection, of its part `q₂ ≤ 0`. -/
abbrev holedTorusSphere : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Knot.stereoInv '' {q : EuclideanSpace ℝ (Fin 3) | q 1 ^ 2 * (7 + q 0 ^ 2) -
    (9 - (8 * (1 + q 2) ^ 2 + q 0 ^ 2)) * (8 * (1 + q 2) ^ 2 + q 0 ^ 2 - 1) = 0 ∧ q 2 ≤ 0}

/-- A Seifert surface of a fibred knot need not be a fibre surface.  The torus with one hole
`holedTorusSphere` is a Seifert surface of the unknot of the 3-sphere, which is fibred, but it is
not a fibre surface of the unknot: a loop around its handle is not contractible in it, while the
fibres of the unknot are simply connected. -/
theorem isSeifertSurface_and_not_isFibreSurface_unknot_toSphere_holedTorus :
    IsSeifertSurface Knot.unknot.toSphere holedTorusSphere ∧
      ¬ IsFibreSurface Knot.unknot.toSphere holedTorusSphere :=
  ⟨Knot.isSeifertSurface_unknot_toSphere_handleSurface,
    Knot.not_isFibreSurface_unknot_toSphere_handleSurface⟩

/-- The empty set is not a fibre surface of any knot. -/
theorem not_isFibreSurface_empty (K : Link (𝓡 3) M 1) : ¬ IsFibreSurface K (∅ : Set M) :=
  fun h => not_isSeifertSurface_empty h.isSeifertSurface

/-- A knot in a manifold that is not connected is not fibred. -/
theorem not_isFibred_of_not_connectedSpace (hM : ¬ ConnectedSpace M) (K : Link (𝓡 3) M 1) :
    ¬ IsFibred K :=
  Knot.not_isFibred_of_not_connectedSpace hM

/-- No knot of a Hausdorff manifold that is not compact is fibred. -/
theorem not_isFibred_of_noncompactSpace [T2Space M] [NoncompactSpace M] (K : Link (𝓡 3) M 1) :
    ¬ IsFibred K :=
  Knot.not_isFibred_of_noncompactSpace

/-- In particular no knot of `ℝ³` is fibred in `ℝ³`: fibred knots are knots of compact manifolds,
such as the 3-sphere. -/
theorem not_isFibred_euclidean (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : ¬ IsFibred K :=
  Knot.not_isFibred_of_noncompactSpace

/-- A knot of a closed 3-manifold that is not fibred.  In real projective three-space, the
quotient of the unit quaternions by `{1, -1}`, the image of the great circle of the quaternions
`a + b i` is a knot, a projective line, and no knot with this image is fibred: its group is
cyclic, so a fibre surface would be a disc, but run once the line lifts to half a great
circle. -/
theorem not_isFibred_projectiveLine :
    (∃ K : Link (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup) 1,
      K.carrier = Manifold3.SphereQuotient.mk Quaternion.signSubgroup ''
        {x : Metric.sphere (0 : Quaternion ℝ) 1 |
          (x : Quaternion ℝ).imJ = 0 ∧ (x : Quaternion ℝ).imK = 0}) ∧
      ∀ K : Link (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup) 1,
        K.carrier = Manifold3.SphereQuotient.mk Quaternion.signSubgroup ''
          {x : Metric.sphere (0 : Quaternion ℝ) 1 |
            (x : Quaternion ℝ).imJ = 0 ∧ (x : Quaternion ℝ).imK = 0} →
        ¬ IsFibred K :=
  ⟨⟨Knot.projectiveLine, Knot.carrier_projectiveLine⟩, fun _ hK h =>
    Knot.not_isFibred_projectiveLine
      ((Knot.isFibred_congr (hK.trans Knot.carrier_projectiveLine.symm)).1 h)⟩

/-- Not every knot of the 3-sphere is fibred.  The braid word `σ₀ σ₀ σ₁ σ₀⁻¹ σ₂⁻¹ σ₁ σ₂⁻¹` on four
strands, a braid word of the knot `6₁` of the tables, has a closed braid that is a knot of `ℝ³`,
and no closed braid of this word is fibred as a knot of the 3-sphere: the commutator subgroup
of its group is not finitely generated, while that of a fibred knot is the group of the
fibre. -/
theorem exists_isClosedBraid_and_forall_not_isFibred_toSphere :
    (∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid (n := 4)
        [(0, true), (0, true), (1, true), (0, false), (2, false), (1, true), (2, false)] L) ∧
      ∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        Braid.IsClosedBraid (n := 4)
          [(0, true), (0, true), (1, true), (0, false), (2, false), (1, true), (2, false)] L →
        ¬ IsFibred L.toSphere :=
  ⟨Knot.exists_isClosedBraid_stevedoreWord, fun _ hL =>
    Knot.not_isFibred_toSphere_of_isClosedBraid_stevedoreWord hL⟩

/-! ### Properties -/

/-- The ambient manifold of a fibred knot is compact, when it is Hausdorff: the closures of the
fibres are compact, and they cover the manifold. -/
theorem compactSpace_of_isFibred [T2Space M] {K : Link (𝓡 3) M 1} (h : IsFibred K) :
    CompactSpace M :=
  h.compactSpace

/-- The complement of a fibred knot has a continuous map onto the circle. -/
theorem exists_surjective_of_isFibred {K : Link (𝓡 3) M 1} (h : IsFibred K) :
    ∃ p : ↥(K.carrierᶜ) → Circle, Continuous p ∧ Function.Surjective p := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp.continuous, hp.surjective⟩

/-- A fibration of the complement of a knot is a continuous map, and a knot whose complement has
a fibration is fibred. -/
theorem continuous_of_isFibration {K : Link (𝓡 3) M 1} {p : ↥(K.carrierᶜ) → Circle}
    (h : IsFibration K p) : Continuous p ∧ IsFibred K :=
  ⟨h.continuous, p, h⟩

/-- The complement of a fibred knot fibres over the circle in the sense of
`Topology.FibersOverCircle`: it carries a continuous map `p` to the circle such that the class of
the complement that sends a loop to the winding number of its image under `p` fibres over the
circle. -/
theorem exists_fibersOverCircle_of_isFibred {K : Link (𝓡 3) M 1} (h : IsFibred K)
    (x₀ : ↥(K.carrierᶜ)) :
    ∃ p : C(↥(K.carrierᶜ), Circle), Topology.FibersOverCircle
      ((Circle.windingNumber (p x₀)).comp (FundamentalGroup.map p x₀)) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨⟨p, hp.continuous⟩, ⟨p, hp.continuous⟩, hp.1, fun _ => rfl⟩

/-- The fibre of a fibred knot is injective on fundamental groups: for a fibre surface `F` of a
knot `K`, the inclusion of `F \ K` into the complement of the knot induces an injective
homomorphism of fundamental groups, the beginning `1 → π₁(F \ K) → π₁(M \ K)` of the exact
sequence of a fibred knot. -/
theorem injective_fundamentalGroup_map_of_isFibreSurface {K : Link (𝓡 3) M 1} {F : Set M}
    (h : IsFibreSurface K F) (x : ↥(F \ K.carrier)) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion (Set.sdiff_subset_compl F K.carrier), continuous_inclusion _⟩ :
        C(↥(F \ K.carrier), ↥(K.carrierᶜ))) x) :=
  h.injective_fundamentalGroup_map_inclusion x

/-- The exact sequence `1 → π₁(F \ K) → π₁(M \ K) → ℤ → 1` of a fibred knot with fibre surface
`F` is exact in the middle and on the right: there is a homomorphism from the group of the knot
onto the integers whose kernel is the image of the fundamental group of `F \ K`. -/
theorem exists_surjective_ker_eq_range_of_isFibreSurface {K : Link (𝓡 3) M 1} {F : Set M}
    (h : IsFibreSurface K F) (x : ↥(F \ K.carrier)) :
    ∃ φ : FundamentalGroup ↥(K.carrierᶜ) (Set.inclusion (Set.sdiff_subset_compl F K.carrier) x) →*
        Multiplicative ℤ,
      Function.Surjective φ ∧
        φ.ker = (FundamentalGroup.map
          (⟨Set.inclusion (Set.sdiff_subset_compl F K.carrier), continuous_inclusion _⟩ :
            C(↥(F \ K.carrier), ↥(K.carrierᶜ))) x).range :=
  h.exists_surjective_ker_eq_range x

/-- The fibre surfaces of the unknot of the 3-sphere are simply connected off the knot: the
group of the unknot is infinite cyclic, so the fibre of a fibration of its complement has trivial
fundamental group. -/
theorem subsingleton_fundamentalGroup_of_isFibreSurface_unknot_toSphere
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsFibreSurface Knot.unknot.toSphere F) (x : ↥(F \ Knot.unknot.toSphere.carrier)) :
    Subsingleton (FundamentalGroup ↥(F \ Knot.unknot.toSphere.carrier) x) :=
  h.subsingleton_fundamentalGroup_diff_unknot x

/-- The unknot is the only fibred knot of the 3-sphere with cyclic group: a fibred knot of the
3-sphere whose complement is path-connected with cyclic fundamental group is carried onto the
great circle `x₂ = x₃ = 0` by a homeomorphism of the sphere. -/
theorem exists_homeomorph_image_carrier_eq_greatCircle_of_isFibred_of_isCyclic
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    [PathConnectedSpace ↥(K.carrierᶜ)]
    (hc : ∀ x : ↥(K.carrierᶜ), IsCyclic (FundamentalGroup ↥(K.carrierᶜ) x)) (h : IsFibred K) :
    ∃ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ '' K.carrier = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  obtain ⟨ψ, hψ⟩ := h.coarseEquivalent_unknot_toSphere_of_isCyclic hc
  refine ⟨ψ, hψ.trans ?_⟩
  rw [Knot.OpenBook.carrier_unknot_toSphere]
  exact Set.ext fun x => Knot.OpenBook.mem_axis_iff

/-- The Alexander polynomial of a fibred knot is monic.  Every Alexander polynomial of a fibred
knot of the 3-sphere, an order of the Alexander module of its complement, is the product of a
unit of the ring of Laurent polynomials and a monic polynomial whose constant coefficient is `1`
or `-1`: its highest and its lowest coefficient are `1` or `-1`. -/
theorem exists_monic_associated_of_isFibred_of_isAlexanderPolynomial
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsFibred K)
    {Δ : LaurentPolynomial ℤ} (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ) :
    ∃ f : Polynomial ℤ, f.Monic ∧ IsUnit (f.coeff 0) ∧ Associated Δ (Polynomial.toLaurent f) :=
  h.exists_monic_associated_of_isAlexanderPolynomial hΔ

/-- A knot whose Alexander polynomial is not monic is not fibred: if an Alexander polynomial of
a knot of the 3-sphere is a polynomial whose leading coefficient is neither `1` nor `-1`, the
knot is not fibred. -/
theorem not_isFibred_of_isAlexanderPolynomial_toLaurent
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : Polynomial ℤ}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement (Polynomial.toLaurent p))
    (hp : ¬ IsUnit p.leadingCoeff) : ¬ IsFibred K :=
  Knot.not_isFibred_of_isAlexanderPolynomial_toLaurent hΔ hp

/-- A fibre surface without the knot, a fibre of the fibration, is connected. -/
theorem isPreconnected_diff_carrier {K : Link (𝓡 3) M 1} {F : Set M} (h : IsFibreSurface K F) :
    IsPreconnected (F \ K.carrier) :=
  h.isSeifertSurface.isPreconnected_diff

/-- A fibre surface of a knot contains the knot. -/
theorem carrier_subset {K : Link (𝓡 3) M 1} {F : Set M} (h : IsFibreSurface K F) :
    K.carrier ⊆ F :=
  h.1

/-- A fibre surface of a knot is a Seifert surface of that knot. -/
theorem isSeifertSurface {K : Link (𝓡 3) M 1} {F : Set M} (h : IsFibreSurface K F) :
    IsSeifertSurface K F :=
  h.isSeifertSurface

/-- A fibre surface is compact. -/
theorem isCompact {K : Link (𝓡 3) M 1} {F : Set M} (h : IsFibreSurface K F) : IsCompact F :=
  h.isCompact

/-- A knot is fibred exactly when it has a fibre surface. -/
theorem isFibred_iff_exists_isFibreSurface {K : Link (𝓡 3) M 1} :
    IsFibred K ↔ ∃ F : Set M, IsFibreSurface K F :=
  Knot.isFibred_iff_exists_isFibreSurface

/-- The fibre surfaces of a fibred knot fill the ambient manifold: every point lies on one. -/
theorem exists_isFibreSurface_mem {K : Link (𝓡 3) M 1} (h : IsFibred K) (x : M) :
    ∃ F : Set M, IsFibreSurface K F ∧ x ∈ F := by
  obtain ⟨p, hp⟩ := h
  have hx : x ∈ ⋃ z : Circle, closure (Subtype.val '' (p ⁻¹' {z})) := by
    rw [hp.iUnion_closure_fibre]
    exact Set.mem_univ x
  obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hx
  exact ⟨_, hp.isFibreSurface z, hz⟩

/-- The ambient manifold of a fibred knot is connected. -/
theorem connectedSpace_of_isFibred {K : Link (𝓡 3) M 1} (h : IsFibred K) : ConnectedSpace M :=
  h.connectedSpace

/-- Whether a knot is fibred depends only on its image. -/
theorem isFibred_congr {K K' : Link (𝓡 3) M 1} (h : K.carrier = K'.carrier) :
    IsFibred K ↔ IsFibred K' :=
  Knot.isFibred_congr h

/-- A knot is fibred exactly when the knot with the opposite orientation is. -/
theorem isFibred_reverse_iff {K : Link (𝓡 3) M 1} : IsFibred K.reverse ↔ IsFibred K :=
  Knot.isFibred_reverse_iff

/-- A knot and the knot with the opposite orientation have the same fibre surfaces. -/
theorem isFibreSurface_reverse_iff {K : Link (𝓡 3) M 1} {F : Set M} :
    IsFibreSurface K.reverse F ↔ IsFibreSurface K F :=
  Knot.isFibreSurface_reverse_iff

/-- Being fibred is a property of the isotopy class of a knot of the 3-sphere: of two isotopic
knots, one is fibred exactly when the other is. -/
theorem isFibred_iff_of_isotopic_sphere
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    IsFibred K ↔ IsFibred K' :=
  Knot.isFibred_iff_of_isotopic_sphere h

/-- A knot of `ℝ³` is fibred in the 3-sphere exactly when its mirror image is. -/
theorem isFibred_mirror_toSphere_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsFibred K.mirror.toSphere ↔ IsFibred K.toSphere :=
  Knot.isFibred_mirror_toSphere_iff K

/-- A diffeomorphism of the ambient manifolds carries fibred knots to fibred knots. -/
theorem isFibred_mapDiffeo_iff [IsManifold (𝓡 3) ∞ M] [T2Space M'] [IsManifold (𝓡 3) ∞ M']
    (K : Link (𝓡 3) M 1) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') : IsFibred (K.mapDiffeo Φ) ↔ IsFibred K :=
  Knot.isFibred_mapDiffeo_iff K Φ

/-- A diffeomorphism of the ambient manifolds carries the fibre surfaces of a knot to fibre
surfaces of the image knot. -/
theorem isFibreSurface_mapDiffeo [IsManifold (𝓡 3) ∞ M] [T2Space M'] [IsManifold (𝓡 3) ∞ M']
    (K : Link (𝓡 3) M 1) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') {F : Set M} (h : IsFibreSurface K F) :
    IsFibreSurface (K.mapDiffeo Φ) (Φ '' F) :=
  h.image Φ le_rfl (Link.carrier_mapDiffeo K Φ)

end FibredSanity

end Knot
