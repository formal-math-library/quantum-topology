/-
Tests for surfaces in the four-ball and their isotopies.
-/
import Canon.Knot.BallSurface
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Knot.CobordismReverse
import Canon.Knot.CobordismStack
import Canon.Knot.FourBallGenus.Sanity
import Canon.Knot.SliceKnot.Sanity
import Canon.Lemmas.Checks.BallSurfaceIsotopy
import Canon.Lemmas.KhovanovStudies.BallSurface.Values
import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.Knot.BallSurfaceChart
import Canon.Lemmas.Knot.Cobordism.CupDisc
import Canon.Lemmas.Knot.Cobordism.SurfaceColour
import Canon.Lemmas.Knot.Cobordism.SweptIsotopy
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Lee.KnotValues
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherNotions.BallIsotopies
import Canon.Lemmas.FurtherNotions.BallSymmetry
import Canon.Lemmas.FurtherNotions.CubicDisc
import Canon.Lemmas.FurtherNotions.HaydenSundberg.BandDisc
import Canon.Lemmas.FurtherNotions.PositiveFrames
import Canon.Lemmas.Skein.ProjectiveSpace.Symmetries
import Canon.Models.FurtherNotions.HaydenSundberg.DiscPair

/-!
# Tests for surfaces in the four-ball

* Every knot bounds a surface in the ball.  The flat disc is one of genus zero bounded by the round
  unknot, and the two discs of Hayden and Sundberg are two different ones for their knot; the
  trefoil bounds no disc, and neither a disc tangent to the sphere nor one that is not smooth at a
  single point qualifies; the torus knots `T(2, 2 g + 1)` bound surfaces of every genus; a surface
  has one genus, which Rasmussen's invariant bounds from below, and one boundary.
* The surface of a cobordism lies in the shell `1 / 2 ≤ ‖x‖ ≤ 1` and meets the sphere in the link;
  none of it is at radius `1 / 2`, and it determines the surface of the cobordism, with the
  orientation of each part that is joined within it to the link; its positive frames sit over its
  points, are an orientation of each tangent plane, and induce the orientation of the link;
  the point `(x, t)` is found at distance `1 - t / 2` on the ray of the image of `x`; the cup gives
  a properly embedded disc bounded by the great circle, and a cobordism of genus `g` from a knot to
  the empty link a surface of genus `g` bounded by it.
* The isotopies are equivalence relations.  Smooth isotopy rel boundary implies topological isotopy
  rel boundary and smooth isotopy in the ball; topological isotopy rel boundary means that a
  homeomorphism of the ball that fixes the sphere carries one set onto the other.  Isotopic sets
  have equal boundary points, respectively are homeomorphic; isotopic surfaces have one genus and
  the same boundary, respectively equivalent boundary knots.  Isotopic cobordisms give isotopic
  surfaces.
* A twist of the interior moves a point rel boundary; the flat disc is smoothly isotopic rel
  boundary to a bowl, but only topologically to a cone; a rotation carries it to a disc with another
  boundary, so this one is isotopic to it in the ball, but not rel boundary.
* Isotopies of the ball keep the orientation, so no surface of the left-handed trefoil is isotopic
  in the ball to one of its mirror image.
* A knot with trivial symmetry group has only symmetries that keep the orientations of the sphere
  and of the knot.  So the great circle, fixed by a reflection, has non-trivial symmetry group, and
  so do the trefoils and the figure-eight knot, which are invertible.  The surfaces of the
  cobordisms from a knot with trivial symmetry group to the empty link are isotopic rel boundary as
  soon as they are isotopic in the ball.
-/

noncomputable section

namespace Knot

open scoped Manifold ContDiff Topology
open Metric Set Filter FurtherNotions

section Surfaces

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S S' : Set (EuclideanSpace ℝ (Fin 4))} {g g' : ℕ}

/-- The notion is that of the surfaces of the four-ball genus and of the slice genus. -/
theorem isProperBallSurface_iff :
    (IsProperBallSurface K S g ↔ IsSurfaceInBall K S g) ∧
      (IsProperBallSurface K S g ↔ IsSliceSurface K S g) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- **Example.**  The flat disc is a disc in the ball bounded by the round unknot. -/
theorem isProperBallSurface_flatDisc :
    IsProperBallSurface unknot.toSphere {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} 0 :=
  isSliceSurface_flatDisc.1

/-- **Every knot bounds a surface in the ball**: each Seifert surface of the knot, pushed into the
ball, is one of the same genus. -/
theorem exists_isProperBallSurface
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ S g, IsProperBallSurface K S g) ∧
      ∀ F g, IsSeifertSurface K F → Surface.IsOfType F g 1 0 → ∃ S, IsProperBallSurface K S g :=
  ⟨exists_isSliceSurface K, fun _ _ hF hg => hF.exists_isSliceSurface hg⟩

/-- **Examples: the discs `D` and `D'`.**  The knot `J` of Hayden and Sundberg bounds the two discs
that are drawn by its two band moves, and they are different. -/
theorem exists_isProperBallSurface_discPair :
    ∃ (J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D D' : Set (EuclideanSpace ℝ (Fin 4))), HaydenSundberg.IsDiscPair J D D' ∧ D ≠ D' ∧
        IsProperBallSurface J D 0 ∧ IsProperBallSurface J D' 0 := by
  obtain ⟨J, F, G, D, hJ, hD, hne, h⟩ := FurtherNotions.HaydenSundberg.exists_isDiscPair
  exact ⟨J, D 0, D 1, hD, hne,
    FurtherNotions.HaydenSundberg.isProperBallSurface_of_isBandDisc hJ (h 0).1,
    FurtherNotions.HaydenSundberg.isProperBallSurface_of_isBandDisc hJ (h 1).1⟩

/-- **Non-example.**  The trefoil bounds no disc in the ball. -/
theorem not_isProperBallSurface_trefoil (h : Int.gcd 2 3 = 1)
    (S : Set (EuclideanSpace ℝ (Fin 4))) : ¬ IsProperBallSurface (torusKnot 2 3 h) S 0 :=
  fun hS => not_isSlice_trefoil h (isSlice_iff_exists_isSliceSurface.2 ⟨S, hS⟩)

/-- Non-example.  The half ellipsoid `x₀² + x₁² + 2 x₂² = 1`, `x₂ ≥ 0`, of the hyperplane `x₃ = 0`
is a disc in the ball bounded by the unknot, but tangent to the sphere there: it is not properly
embedded, so it is no surface of the unknot of any genus. -/
theorem not_isProperBallSurface_tangentDisc (g : ℕ) :
    ¬ IsProperBallSurface unknot.toSphere
      {x | x 3 = 0 ∧ 0 ≤ x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 = 1} g :=
  (not_isSliceSurface_tangentDisc rfl).2.2 g

/-- **Example and non-examples: one rough point.**  The disc `x₂³ = r²ᵏ (1 - r²)³` over the flat
disc, where `r² = x₀² + x₁²`, is bounded by the unknot, transverse to the sphere and smooth off its
centre.  There it has a cusp for `k = 1`, is once but not twice differentiable for `k = 2`, and is
smooth for `k = 3`; only the last one is a surface in the ball. -/
theorem exists_isProperBallSurface_cubicDisc_iff : ∀ k ∈ Icc 1 3,
    ((∃ g, IsProperBallSurface unknot.toSphere
      {x | x 2 ^ 3 = (x 0 ^ 2 + x 1 ^ 2) ^ k * (1 - (x 0 ^ 2 + x 1 ^ 2)) ^ 3 ∧ x 3 = 0 ∧
        x 0 ^ 2 + x 1 ^ 2 ≤ 1} g) ↔ k = 3) := by
  rintro k ⟨h1, h3⟩
  constructor
  · rintro ⟨g, h⟩
    by_contra hk
    exact CubicDisc.not_isSliceSurface_disc (k := k) (by omega) h
  · rintro rfl
    exact ⟨0, CubicDisc.isSliceSurface_disc_three⟩

/-- A surface in the ball lies in the ball, is compact and connected, and has the knot as its
points on the sphere. -/
theorem IsProperBallSurface.subset_inter (h : IsProperBallSurface K S g) :
    S ⊆ closedBall 0 1 ∧ IsCompact S ∧ IsConnected S ∧
      S ∩ sphere 0 1 = Subtype.val '' K.carrier :=
  ⟨isSliceSurface_subset_closedBall h, (isSliceSurface_isCompact h).1,
    (isSliceSurface_isCompact h).2, h.2.1⟩

/-- A surface in the ball has one genus and one boundary: the genus and the points of the knot can
be read off from it. -/
theorem IsProperBallSurface.genus_eq_and_carrier_eq (h : IsProperBallSurface K S g)
    (h' : IsProperBallSurface K' S g') : g = g' ∧ K.carrier = K'.carrier :=
  ⟨h.2.2.genus_eq_of_isOfType h'.2.2, carrier_eq_of_isSliceSurface h h'⟩

/-- **Examples of every genus.**  The torus knot `T(2, 2 g + 1)` bounds a surface of genus `g` in
the ball and none of smaller genus. -/
theorem isLeast_isProperBallSurface_torusKnot_two (g : ℕ)
    (h : Int.gcd ((2 : ℕ) : ℤ) ((2 * g + 1 : ℕ) : ℤ) = 1) :
    IsLeast {g' | ∃ S, IsProperBallSurface
      (torusKnot ((2 : ℕ) : ℤ) ((2 * g + 1 : ℕ) : ℤ) h) S g'} g := by
  have e := isLeast_fourBallGenus (torusKnot ((2 : ℕ) : ℤ) ((2 * g + 1 : ℕ) : ℤ) h)
  rwa [fourBallGenus_torusKnot_two g h] at e

/-- **Rasmussen's bound.**  Rasmussen's invariant of a diagram of the knot is at most twice the genus
of a surface that the knot bounds in the ball, in absolute value. -/
theorem IsProperBallSurface.abs_rasmussenS_le (h : IsProperBallSurface K S g) {P : Diagram.PD}
    {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) : |KhovanovB.rasmussenS P o| ≤ 2 * g := by
  have e : sliceGenus K ≤ g := Nat.sInf_le ⟨S, h⟩
  exact (KhovanovB.abs_rasmussenS_le_of_isDiagramOfSphere hP).trans (by exact_mod_cast by omega)

/-- The unknot bounds surfaces of more than one genus: besides the flat disc, one of genus one. -/
theorem exists_isProperBallSurface_unknot_one :
    ∃ S, IsProperBallSurface unknot.toSphere S 1 :=
  exists_isSliceSurface_unknot_genus_one.1

end Surfaces

section BallSurface

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
  {C : LinkCobordism L E}

/-- The surface is the image of the compact surface of the cobordism. -/
theorem ballSurface_eq : C.ballSurface = slabToBall '' C.surface := rfl

/-- The point of `(x, t)`: at distance `1 - t / 2` on the ray of the image of `x`. -/
theorem mem_ballSurface_iff {p : EuclideanSpace ℝ (Fin 4)} :
    p ∈ C.ballSurface ↔ ∃ x t, (x, t) ∈ C.surface ∧
      p = (1 - t / 2) • (stereoInv x : EuclideanSpace ℝ (Fin 4)) :=
  ⟨fun ⟨⟨x, t⟩, h, e⟩ => ⟨x, t, h, e.symm⟩, fun ⟨x, t, h, e⟩ => ⟨(x, t), h, e.symm⟩⟩

/-- The surface lies in the shell of radii `1 / 2` and `1`. -/
theorem norm_mem_of_mem_ballSurface {p : EuclideanSpace ℝ (Fin 4)} (h : p ∈ C.ballSurface) :
    1 / 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 1 := by
  obtain ⟨x, t, ⟨-, h0, h1⟩, rfl⟩ := mem_ballSurface_iff.1 h
  simp only at h0 h1
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  constructor <;> linarith

/-- The surface meets the sphere exactly in the link, carried to the sphere. -/
theorem ballSurface_inter_sphere :
    C.ballSurface ∩ sphere 0 1 = Subtype.val '' L.toSphere.carrier := by
  obtain ⟨ε, hε, hb⟩ := C.bottom'
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨x, t, ⟨hc, h0, h1⟩, rfl⟩ := mem_ballSurface_iff.1 hp
    simp only at h0 h1
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)] at hn
    obtain rfl : t = 0 := by linarith
    refine ⟨stereoInv x, ?_, by simp⟩
    rw [Link.carrier_toSphere]
    exact ⟨x, ((hb 0 hε).1 x).1 hc, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rw [Link.carrier_toSphere] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact ⟨mem_ballSurface_iff.2
      ⟨x, 0, ⟨((hb 0 hε).1 x).2 hx, le_rfl, zero_le_one⟩, by simp⟩, (stereoInv x).2⟩

/-- The removed ball is a ball of the complement: every point of the surface is further out. -/
theorem one_half_lt_norm (C : LinkCobordism L E) {p : EuclideanSpace ℝ (Fin 4)}
    (h : p ∈ C.ballSurface) : 1 / 2 < ‖p‖ :=
  LinkCobordism.one_half_lt_norm_of_mem_ballSurface h

/-- The surface in the ball forgets nothing: it determines the surface of the cobordism. -/
theorem ballSurface_inj (C C' : LinkCobordism L E) :
    C.ballSurface = C'.ballSurface ↔ C.surface = C'.surface :=
  LinkCobordism.ballSurface_eq_iff C C'

/-- The set in the ball gets its orientation back from the link: if every point of the surface is
joined within it to the bottom, two cobordisms that give one set in the ball have the same
positive parametrisations. -/
theorem isPositiveChart_of_ballSurface_eq (C C' : LinkCobordism L E)
    (h : C.ballSurface = C'.ballSurface)
    (hconn : ∀ p ∈ C.surface, ∃ T ⊆ C.surface, IsPreconnected T ∧ p ∈ T ∧ ∃ x, (x, (0 : ℝ)) ∈ T)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : IsPositiveChart C.carrier C.coframe V φ) :
    IsPositiveChart C.carrier C'.coframe V φ := by
  have hS : C.surface = C'.surface := (ballSurface_inj C C').1 h
  obtain ⟨ε, hε, hb⟩ := C.bottom'
  obtain ⟨ε', hε', hb'⟩ := C'.bottom'
  obtain ⟨δ, hδ, ht⟩ := C.top'
  obtain ⟨δ', hδ', ht'⟩ := C'.top'
  have hcar : C'.carrier = C.carrier := by
    ext ⟨x, t⟩
    rcases lt_or_ge t 0 with h0 | h0
    · exact ((hb' t (h0.trans hε')).1 x).trans ((hb t (h0.trans hε)).1 x).symm
    rcases lt_or_ge 1 t with h1 | h1
    · exact ((ht' t (by linarith)).1 x).trans ((ht t (by linarith)).1 x).symm
    have hh := Set.ext_iff.1 hS (x, t)
    exact ⟨fun hx => (hh.2 ⟨hx, h0, h1⟩).1, fun hx => (hh.1 ⟨hx, h0, h1⟩).1⟩
  have hc' := LinkCobordism.exists_chart_of_carrier C' hcar
  have hout : ∀ p ∈ C.carrier, p.2 ≤ 0 ∨ 1 ≤ p.2 →
      orientationTurn C.carrier C.coframe C'.coframe p = false := fun p hp hh =>
    orientationTurn_turnCoframe C.exists_chart' hp (C.coframe_eq_of_outside C' hp hh)
  refine hφ.of_orientationTurn_eq C.exists_chart' C.exists_chart' hc' fun p hp => ?_
  rw [orientationTurn_turnCoframe C.exists_chart' hp (b := false) rfl]
  rcases lt_or_ge p.2 0 with h0 | h0
  · exact (hout p hp (Or.inl h0.le)).symm
  rcases lt_or_ge 1 p.2 with h1 | h1
  · exact (hout p hp (Or.inr h1.le)).symm
  obtain ⟨T, hT, hTc, hpT, x, hx⟩ := hconn p ⟨hp, h0, h1⟩
  have hcont := (continuousOn_orientationTurn C.exists_chart' hc').mono
    (fun q hq => (hT hq).1 : T ⊆ C.carrier)
  exact ((hTc.constant hcont hpT hx).trans (hout _ (hT hx).1 (Or.inl le_rfl))).symm

/-- The surface is the set of points of the oriented one. -/
theorem carrier_orientedBallSurface (C : LinkCobordism L E) :
    C.orientedBallSurface.carrier = C.ballSurface := rfl

/-- The points of the frames are the points of the surface: every point has a positive frame. -/
theorem exists_frame_iff (C : LinkCobordism L E) (p : EuclideanSpace ℝ (Fin 4)) :
    (∃ u v, (p, u, v) ∈ C.orientedBallSurface.frames) ↔ p ∈ C.ballSurface := by
  constructor
  · rintro ⟨u, v, V, φ, q, hφ, hq, hI, h⟩
    simp only [Prod.mk.injEq] at h
    exact ⟨φ q, ⟨hφ.mapsTo hq, hI⟩, h.1.symm⟩
  · rintro ⟨z, ⟨hz, hI⟩, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := C.exists_chart' z hz
    exact ⟨_, _, V, φ, q, hφ, hq, hI, rfl⟩

/-- The frames are one orientation: a positive frame in the other order is not positive. -/
theorem frames_swap_notMem (C : LinkCobordism L E) {p u v : EuclideanSpace ℝ (Fin 4)}
    (h : (p, u, v) ∈ C.orientedBallSurface.frames) : (p, v, u) ∉ C.orientedBallSurface.frames := by
  rintro ⟨W, ξ, r, hξ, hr, hrI, he'⟩
  obtain ⟨V, φ, q, hφ, hq, hqI, he⟩ := h
  simp only [Prod.mk.injEq] at he he'
  have hpt : ξ r = φ q := injOn_slabToBall (lt_of_le_of_lt hrI.2 one_lt_two)
    (lt_of_le_of_lt hqI.2 one_lt_two) (he'.1.symm.trans he.1)
  have hd : DifferentiableAt ℝ slabToBall (φ q) :=
    (contDiff_slabToBall.differentiable (by simp)) _
  have hi := injective_fderiv_slabToBall (lt_of_le_of_lt hqI.2 one_lt_two : (φ q).2 < 2)
  have eφ : ∀ w, fderiv ℝ (slabToBall ∘ φ) q w = fderiv ℝ slabToBall (φ q) (fderiv ℝ φ q w) :=
    fun w => by rw [fderiv_comp q hd (hφ.differentiableAt hq)]; rfl
  have eξ : ∀ w, fderiv ℝ (slabToBall ∘ ξ) r w = fderiv ℝ slabToBall (φ q) (fderiv ℝ ξ r w) :=
    fun w => by
      rw [fderiv_comp r (hpt ▸ hd) (hξ.differentiableAt hr), hpt]; rfl
  have e1 : fderiv ℝ ξ r (1, 0) = fderiv ℝ φ q (0, 1) :=
    hi (by rw [← eξ, ← eφ]; exact he'.2.1.symm.trans he.2.2)
  have e2 : fderiv ℝ ξ r (0, 1) = fderiv ℝ φ q (1, 0) :=
    hi (by rw [← eξ, ← eφ]; exact he'.2.2.symm.trans he.2.1)
  have h1 := hξ.wedge_pos hr
  rw [hpt, e1, e2] at h1
  have h2 := hφ.wedge_pos hq
  simp only [wedge] at h1 h2
  linarith

/-- The frames of a parametrization are the images of its partial derivatives. -/
theorem fderiv_slabToBall_comp {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : IsPositiveChart C.carrier C.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V) (w : ℝ × ℝ) :
    fderiv ℝ (slabToBall ∘ φ) q w = fderiv ℝ slabToBall (φ q) (fderiv ℝ φ q w) := by
  rw [fderiv_comp q (contDiff_slabToBall.differentiable (by simp) _) (hφ.differentiableAt hq)]
  rfl

/-- **The frames at a point are an orientation of the tangent plane**: with one basis they contain
exactly the bases of the same plane that are related to it by a matrix of positive determinant. -/
theorem mem_frames_iff (C : LinkCobordism L E) {p u v u' v' : EuclideanSpace ℝ (Fin 4)}
    (h : (p, u, v) ∈ C.orientedBallSurface.frames) :
    (p, u', v') ∈ C.orientedBallSurface.frames ↔
      ∃ a b c d : ℝ, 0 < a * d - b * c ∧ u' = a • u + c • v ∧ v' = b • u + d • v := by
  obtain ⟨V, φ, q, hφ, hq, hqI, he⟩ := h
  rw [fderiv_slabToBall_comp hφ hq, fderiv_slabToBall_comp hφ hq] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  constructor
  · rintro ⟨W, ξ, r, hξ, hr, hrI, he'⟩
    rw [fderiv_slabToBall_comp hξ hr, fderiv_slabToBall_comp hξ hr] at he'
    simp only [Prod.mk.injEq] at he'
    have hpt : ξ r = φ q := injOn_slabToBall (lt_of_le_of_lt hrI.2 one_lt_two)
      (lt_of_le_of_lt hqI.2 one_lt_two) he'.1.symm
    obtain ⟨a, b, c, d, hdet, e1, e2⟩ := hξ.exists_fderiv_eq hφ hr hq hpt
    exact ⟨a, b, c, d, hdet, by rw [he'.2.1, hpt, e1, map_add, map_smul, map_smul],
      by rw [he'.2.2, hpt, e2, map_add, map_smul, map_smul]⟩
  · rintro ⟨a, b, c, d, hdet, rfl, rfl⟩
    obtain ⟨W, ξ, r, hξ, hr, hpt, e1, e2⟩ := PositiveFrames.exists_isPositiveChart hφ hq hdet
    refine ⟨W, ξ, r, hξ, hr, hpt ▸ hqI, ?_⟩
    rw [fderiv_slabToBall_comp hξ hr, fderiv_slabToBall_comp hξ hr, e1, e2, hpt, map_add, map_smul,
      map_smul, map_add, map_smul, map_smul]

/-- The orientation induces that of the link: at a point of the link the velocity of the link
followed by the inward radial vector is positive, so the outward vector followed by the velocity
is positive. -/
theorem boundary_frame_mem (C : LinkCobordism L E) (i : Fin n) (s : ℝ) :
    let p : EuclideanSpace ℝ (Fin 4) := stereoInv (L i s)
    (p, deriv (fun a => (stereoInv (L i a) : EuclideanSpace ℝ (Fin 4))) s, -(1 / 2 : ℝ) • p) ∈
      C.orientedBallSurface.frames := by
  intro p
  obtain ⟨ε, hε, hb⟩ := C.bottom'
  have hγ : ContDiff ℝ ∞ (L i) := contMDiff_iff_contDiff.1 (L.contMDiff i)
  have hγd : HasDerivAt (L i) (deriv (L i) s) s := (hγ.differentiable (by simp) s).hasDerivAt
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun z => (L i z.1, z.2)
  have hΦ : HasFDerivAt Φ (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (L i) s)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, (0 : ℝ)) := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    have h := HasFDerivAt.comp (f := Prod.fst) (s, (0 : ℝ)) hγd.hasFDerivAt hasFDerivAt_fst
    refine h.congr_fderiv ?_
    ext <;> simp
  have hΦC : ∀ᶠ z in 𝓝 (s, (0 : ℝ)), Φ z ∈ C.carrier := by
    filter_upwards [(continuous_snd (X := ℝ) (Y := ℝ)).continuousAt.eventually
      (gt_mem_nhds (show ((s, (0 : ℝ)) : ℝ × ℝ).2 < ε from hε))] with z hz
    exact ((hb _ hz).1 _).2 (mem_iUnion.2 ⟨i, z.1, rfl⟩)
  obtain ⟨W, ξ, hξ, r, hr, hrp⟩ := C.exists_chart' (L i s, 0) hΦC.self_of_nhds
  obtain ⟨⟨a, c⟩, h1⟩ :=
    hξ.fderiv_mem_range_of_eventually_mem hΦ.differentiableAt hΦC hr hrp.symm (1, 0)
  obtain ⟨⟨b, d⟩, h2⟩ :=
    hξ.fderiv_mem_range_of_eventually_mem hΦ.differentiableAt hΦC hr hrp.symm (0, 1)
  have h1' : fderiv ℝ ξ r (a, c) = (deriv (L i) s, 0) := by
    refine h1.trans ?_
    rw [hΦ.fderiv]; simp
  have h2' : fderiv ℝ ξ r (b, d) = (0, 1) := by
    refine h2.trans ?_
    rw [hΦ.fderiv]; simp
  have hlin : ∀ x y : ℝ, fderiv ℝ ξ r (x, y) =
      x • fderiv ℝ ξ r (1, 0) + y • fderiv ℝ ξ r (0, 1) :=
    fun x y => continuousLinearMap_apply_prodMk _ x y
  have hcol : C.coframe (L i s, 0) = collarCoframe (deriv (L i) s) := (hb 0 hε).2 i s
  have hne : deriv (L i) s ≠ 0 := fun h => by
    apply L.mfderiv_ne_zero i s
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    rw [fderiv_apply_one_eq_deriv]
    exact h
  have hdet : 0 < a * d - b * c := by
    have hp := hξ.wedge_pos hr
    rw [hrp, hcol] at hp
    have he : wedge (collarCoframe (deriv (L i) s)) (fderiv ℝ ξ r (a, c)) (fderiv ℝ ξ r (b, d)) =
        (a * d - b * c) *
          wedge (collarCoframe (deriv (L i) s)) (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) := by
      rw [hlin a c, hlin b d]
      simp only [wedge, map_add, map_smul, smul_eq_mul]
      ring
    rw [h1', h2'] at he
    have hpos : 0 < wedge (collarCoframe (deriv (L i) s)) (deriv (L i) s, (0 : ℝ)) (0, 1) := by
      simp [wedge, collarCoframe, hne]
    rw [he] at hpos
    exact (mul_pos_iff_of_pos_right hp).1 hpos
  let f : ℝ × ℝ → ℝ × ℝ := fun z => (r.1 + (z.1 * a + z.2 * b), r.2 + (z.1 * c + z.2 * d))
  let g : ℝ × ℝ → ℝ × ℝ := fun w =>
    (((w.1 - r.1) * d - (w.2 - r.2) * b) / (a * d - b * c),
      ((w.2 - r.2) * a - (w.1 - r.1) * c) / (a * d - b * c))
  have hinv : (a * d - b * c) * (a * d - b * c)⁻¹ = 1 := mul_inv_cancel₀ hdet.ne'
  have hfg : ∀ w, f (g w) = w := fun w => by
    refine Prod.ext ?_ ?_ <;> simp only [f, g, div_eq_mul_inv]
    · linear_combination (w.1 - r.1) * hinv
    · linear_combination (w.2 - r.2) * hinv
  have hgf : ∀ z, g (f z) = z := fun z => by
    refine Prod.ext ?_ ?_ <;> simp only [f, g, div_eq_mul_inv]
    · linear_combination z.1 * hinv
    · linear_combination z.2 * hinv
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hf0 : f 0 = r := by simp [f]
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfd : ∀ z, HasFDerivAt f A z := fun z => by
    have hfA : f = fun z => r + A z := by
      funext z; simp [f, A, Prod.ext_iff]; constructor <;> ring
    rw [hfA]
    exact A.hasFDerivAt.const_add r
  have hd' : ∀ z, f z ∈ W → ∀ w, fderiv ℝ (ξ ∘ f) z w = fderiv ℝ ξ (f z) (A w) := fun z hz w => by
    rw [((hξ.differentiableAt hz).hasFDerivAt.comp z (hfd z)).fderiv]; rfl
  have hA1 : A (1, 0) = (a, c) := by simp [A]
  have hA2 : A (0, 1) = (b, d) := by simp [A]
  have hchart : IsPositiveChart C.carrier C.coframe (f ⁻¹' W) (ξ ∘ f) := by
    refine ⟨hξ.isOpen.preimage hf.continuous,
      hξ.contDiffOn.comp hf.contDiffOn fun _ h => h, ?_, ?_, ?_⟩
    · intro z hz z' hz' he
      rw [← hgf z, hξ.injOn hz hz' he, hgf]
    · intro V' hV' ho
      have him : f '' V' = g ⁻¹' V' := by
        ext w
        exact ⟨fun ⟨z, hz, e⟩ => by rw [← e, mem_preimage, hgf]; exact hz,
          fun h => ⟨g w, h, hfg w⟩⟩
      rw [image_comp]
      exact hξ.exists_isOpen_image (image_subset_iff.2 hV') (him ▸ ho.preimage hg)
    · intro z hz
      rw [hd' z hz, hd' z hz, hA1, hA2, continuousLinearMap_apply_prodMk _ a,
        continuousLinearMap_apply_prodMk _ b]
      have h := hξ.wedge_pos (show f z ∈ W from hz)
      simp only [wedge, map_add, map_smul, smul_eq_mul, Function.comp] at h ⊢
      nlinarith [mul_pos hdet h]
  have hφ0 : (ξ ∘ f) 0 = (L i s, (0 : ℝ)) := by simp [hf0, hrp]
  have hs : DifferentiableAt ℝ slabToBall (L i s, (0 : ℝ)) :=
    contDiff_slabToBall.differentiable (by simp) _
  have hcomp : ∀ w, fderiv ℝ (slabToBall ∘ (ξ ∘ f)) 0 w =
      fderiv ℝ slabToBall (L i s, 0) (fderiv ℝ (ξ ∘ f) 0 w) := fun w => by
    rw [fderiv_comp 0 (hφ0.symm ▸ hs)
      (hchart.differentiableAt (show (0 : ℝ × ℝ) ∈ f ⁻¹' W by simpa [hf0] using hr)), hφ0]
    rfl
  have hfW : f 0 ∈ W := by simpa [hf0] using hr
  refine ⟨f ⁻¹' W, ξ ∘ f, 0, hchart, hfW, by rw [hφ0]; simp, ?_⟩
  rw [hcomp, hcomp, hd' 0 hfW, hd' 0 hfW, hA1, hA2, hf0, h1', h2', hφ0]
  refine Prod.ext (by simp [p, slabToBall]) (Prod.ext ?_ ?_)
  · show _ = fderiv ℝ slabToBall (L i s, 0) (deriv (L i) s, (0 : ℝ))
    have h := hs.hasFDerivAt.comp_hasDerivAt s (hγd.prodMk (hasDerivAt_const s (0 : ℝ)))
    refine Eq.trans ?_ h.deriv
    show deriv (fun a => (stereoInv (L i a) : EuclideanSpace ℝ (Fin 4))) s = _
    congr 1
    funext x
    simp [slabToBall]
  · show _ = fderiv ℝ slabToBall (L i s, 0) (0, (1 : ℝ))
    have h := hs.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (L i s)).prodMk (hasDerivAt_id (0 : ℝ)))
    have h' : HasDerivAt (fun t : ℝ => (1 - t / 2) • p) (-(1 / 2 : ℝ) • p) 0 :=
      (((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub 1).smul_const p |>.congr_deriv (by simp)
    exact (h.unique h').symm

/-- **Example.**  The cup gives a surface in the ball that meets the sphere in the great circle
of the flat disc. -/
theorem ballSurface_cup_inter_sphere :
    cupCobordism.ballSurface ∩ sphere 0 1 =
      {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∩ sphere 0 1 := by
  rw [ballSurface_inter_sphere]
  exact flatDisc_inter_sphere.symm

/-- The surface of the cup lies in the ball. -/
theorem ballSurface_cup_subset : cupCobordism.ballSurface ⊆ closedBall 0 1 := fun _ hp =>
  mem_closedBall_zero_iff.2 (norm_mem_of_mem_ballSurface hp).2

/-- **Example.**  The cup gives a disc properly embedded in the ball and bounded by the round
unknot: the collar of a cobordism to the empty link meets the sphere transversely. -/
theorem isProperBallSurface_ballSurface_cup :
    IsProperBallSurface unknot.toSphere cupCobordism.ballSurface 0 :=
  cupCobordism.isProperBallSurface_ballSurface isOfType_cupCobordism_surface

/-- The surface in the ball of a cobordism from a knot to the empty link whose surface has genus
`g` is a surface of genus `g` bounded by the knot. -/
theorem isProperBallSurface_ballSurface_of_isOfType
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (C : LinkCobordism K E) {g : ℕ} (hg : Surface.IsOfType C.surface g 1 0) :
    IsProperBallSurface K.toSphere C.ballSurface g :=
  C.isProperBallSurface_ballSurface hg

/-- **Example with no boundary.**  The sphere made of a cup and its reverse, a cobordism of the
empty link to itself, gives a closed surface in the interior of the ball that is not empty. -/
theorem ballSurface_closedSphere :
    (cupCobordism.reverse.stack cupCobordism).ballSurface ∩ sphere 0 1 = ∅ ∧
      (cupCobordism.reverse.stack cupCobordism).ballSurface.Nonempty := by
  refine ⟨?_, ?_⟩
  · rw [ballSurface_inter_sphere, Link.carrier_toSphere]
    simp [Link.carrier]
  · obtain ⟨ε, hε, hb⟩ := cupCobordism.bottom'
    obtain ⟨x, hx⟩ : (unknot : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) _ 1).carrier.Nonempty :=
      ⟨_, Set.mem_iUnion.2 ⟨0, Set.mem_range_self 0⟩⟩
    have hmem : (x, (1 / 2 : ℝ)) ∈ (cupCobordism.reverse.stack cupCobordism).carrier := by
      refine Or.inr ⟨le_rfl, ?_⟩
      norm_num
      exact ((hb 0 hε).1 x).2 hx
    exact ⟨_, mem_ballSurface_iff.2 ⟨x, 1 / 2, ⟨hmem, by norm_num, by norm_num⟩, rfl⟩⟩

/-- The lowest point of the cup, at time `1 / 2`, is found half way through the shell. -/
theorem apex_mem_ballSurface_cup :
    !₂[(0 : ℝ), 0, 0, -(3 / 4)] ∈ cupCobordism.ballSurface := by
  refine mem_ballSurface_iff.2 ⟨0, 1 / 2, ⟨(mem_image_capFlip_iff _ _).2 ⟨by simp, ?_⟩,
    by norm_num, by norm_num⟩, ?_⟩
  · rw [capProfile_of_le (by norm_num)]
    simp
    norm_num
  · ext i
    fin_cases i <;> simp [stereoInv, stereoVec, EuclideanSpace.norm_eq, Fin.sum_univ_four] <;>
      norm_num

end BallSurface

section Isotopy

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S S' S'' : Set (EuclideanSpace ℝ (Fin 4))} {g g' : ℕ}

/-- The constant family is an isotopy of the ball. -/
theorem isBallIsotopy_id : IsBallIsotopy fun _ x => x :=
  ⟨contDiffOn_snd, fun _ _ => rfl, fun _ => ⟨mapsTo_id _, id, contDiffOn_id, mapsTo_id _,
    fun _ _ => ⟨rfl, rfl⟩⟩⟩

/-- Smooth isotopy rel boundary is reflexive on subsets of the ball. -/
theorem smoothlyIsotopicRelBoundary_refl (h : S ⊆ closedBall 0 1) :
    SmoothlyIsotopicRelBoundary S S :=
  ⟨h, h, _, isBallIsotopy_id, fun _ _ _ => rfl, image_id' _⟩

/-- Topological isotopy rel boundary is reflexive on subsets of the ball. -/
theorem topologicallyIsotopicRelBoundary_refl (h : S ⊆ closedBall 0 1) :
    TopologicallyIsotopicRelBoundary S S := by
  refine ⟨h, h, fun _ => Homeomorph.refl _, continuous_snd, rfl, fun _ _ _ => rfl, ?_⟩
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, h hx⟩, hx, rfl⟩⟩

/-- Only subsets of the ball are compared. -/
theorem not_smoothlyIsotopic_of_not_subset (h : ¬ S ⊆ closedBall 0 1) :
    ¬ SmoothlyIsotopicRelBoundary S S ∧ ¬ SmoothlyIsotopicInBall S S ∧
      ¬ TopologicallyIsotopicRelBoundary S S :=
  ⟨fun h' => h h'.1, fun h' => h h'.1, fun h' => h h'.1⟩

/-- Smooth isotopy rel boundary is a smooth isotopy in the ball. -/
theorem SmoothlyIsotopicRelBoundary.inBall (h : SmoothlyIsotopicRelBoundary S S') :
    SmoothlyIsotopicInBall S S' := by
  obtain ⟨hS, hS', ψ, hψ, -, e⟩ := h
  exact ⟨hS, hS', ψ, hψ, e⟩

/-- Smooth isotopy rel boundary gives topological isotopy rel boundary. -/
theorem SmoothlyIsotopicRelBoundary.topological (h : SmoothlyIsotopicRelBoundary S S') :
    TopologicallyIsotopicRelBoundary S S' := by
  obtain ⟨hS, hS', ψ, ⟨hc, h0, hd⟩, hfix, e⟩ := h
  choose hm φ hφ hφm hinv using hd
  refine ⟨hS, hS', fun t =>
    { toFun := fun x => ⟨ψ t x, hm t x.2⟩
      invFun := fun x => ⟨φ t x, hφm t x.2⟩
      left_inv := fun x => Subtype.ext (hinv t x x.2).1
      right_inv := fun x => Subtype.ext (hinv t x x.2).2
      continuous_toFun := Continuous.subtype_mk (hc.continuousOn.comp_continuous
        (continuous_const.prodMk continuous_subtype_val) fun x => ⟨mem_univ _, x.2⟩) _
      continuous_invFun := Continuous.subtype_mk
        ((hφ t).continuousOn.comp_continuous continuous_subtype_val fun x => x.2) _ },
    ?_, ?_, fun t x hx => Subtype.ext (hfix _ _ (mem_sphere_zero_iff_norm.2 hx)), ?_⟩
  · exact Continuous.subtype_mk (hc.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun p => ⟨mem_univ _, p.2.2⟩) _
  · exact Homeomorph.ext fun x => Subtype.ext (h0 x x.2)
  · rw [← e]
    ext y
    exact ⟨fun ⟨x, hx, hy⟩ => ⟨x, hx, hy⟩, fun ⟨x, hx, hy⟩ => ⟨⟨x, hS hx⟩, hx, hy⟩⟩

/-- Sets that are smoothly isotopic rel boundary have the same points on the sphere. -/
theorem inter_sphere_eq_of_smoothlyIsotopicRelBoundary
    (S S' : Set (EuclideanSpace ℝ (Fin 4))) (h : SmoothlyIsotopicRelBoundary S S') :
    S ∩ sphere 0 1 = S' ∩ sphere 0 1 := by
  obtain ⟨hS, -, ψ, ⟨-, -, hd⟩, hfix, rfl⟩ := h
  obtain ⟨-, φ, -, -, hinv⟩ := hd 1
  ext x
  refine ⟨fun ⟨hx, hn⟩ => ⟨⟨x, hx, hfix 1 x hn⟩, hn⟩, ?_⟩
  rintro ⟨⟨y, hy, rfl⟩, hn⟩
  have h1 := hfix 1 _ hn
  have h2 : φ (ψ 1 y) = y := (hinv y (hS hy)).1
  have h3 : φ (ψ 1 (ψ 1 y)) = ψ 1 y := (hinv _ (sphere_subset_closedBall hn)).1
  rw [h1, h2] at h3
  exact ⟨h3 ▸ hy, hn⟩

/-- Sets that are topologically isotopic rel boundary have the same points on the sphere. -/
theorem inter_sphere_eq_of_topologicallyIsotopicRelBoundary
    (S S' : Set (EuclideanSpace ℝ (Fin 4))) (h : TopologicallyIsotopicRelBoundary S S') :
    S ∩ sphere 0 1 = S' ∩ sphere 0 1 := by
  obtain ⟨hS, -, h, -, -, hfix, rfl⟩ := h
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨⟨⟨x, hS hx⟩, hx, ?_⟩, hn⟩
    exact congrArg Subtype.val (hfix 1 ⟨x, hS hx⟩ (mem_sphere_zero_iff_norm.1 hn))
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    have e := (h 1).injective (hfix 1 (h 1 y) (mem_sphere_zero_iff_norm.1 hn))
    refine ⟨?_, hn⟩
    show (h 1 y : EuclideanSpace ℝ (Fin 4)) ∈ S
    rw [e]
    exact hy

/-- Sets that are smoothly isotopic in the ball are homeomorphic. -/
theorem nonempty_homeomorph_of_smoothlyIsotopicInBall
    (S S' : Set (EuclideanSpace ℝ (Fin 4))) (h : SmoothlyIsotopicInBall S S') :
    Nonempty (S ≃ₜ S') := by
  obtain ⟨hS, -, ψ, ⟨hc, -, hd⟩, rfl⟩ := h
  obtain ⟨hmaps, φ, hφ, -, hinv⟩ := hd 1
  have hback : ∀ x : ψ 1 '' S, φ x ∈ S ∧ (x : EuclideanSpace ℝ (Fin 4)) ∈ closedBall 0 1 := by
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨(hinv y (hS hy)).1.symm ▸ hy, hmaps (hS hy)⟩
  exact ⟨{ toFun := fun x => ⟨ψ 1 x, mem_image_of_mem _ x.2⟩
           invFun := fun x => ⟨φ x, (hback x).1⟩
           left_inv := fun x => Subtype.ext (hinv x (hS x.2)).1
           right_inv := fun x => Subtype.ext (hinv x (hback x).2).2
           continuous_toFun := Continuous.subtype_mk (hc.continuousOn.comp_continuous
             (continuous_const.prodMk continuous_subtype_val)
             fun x => ⟨mem_univ _, hS x.2⟩) _
           continuous_invFun := Continuous.subtype_mk
             (hφ.continuousOn.comp_continuous continuous_subtype_val fun x => (hback x).2) _ }⟩

/-- The maps of an isotopy of the ball carry no interior point to the sphere and no point of the
sphere inside. -/
theorem IsBallIsotopy.norm_eq_one_iff {ψ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hψ : IsBallIsotopy ψ) (t : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ closedBall 0 1) :
    ‖ψ t x‖ = 1 ↔ ‖x‖ = 1 := by
  have key : ∀ f g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ContDiffOn ℝ ∞ f (closedBall 0 1) → ContDiffOn ℝ ∞ g (closedBall 0 1) →
      MapsTo f (closedBall 0 1) (closedBall 0 1) →
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g (f y) = y) →
      ∀ y, ‖y‖ < 1 → ‖f y‖ ≠ 1 := by
    intro f g hf hg hm hinv y hy hq
    have hb : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ nhds y :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)) ball_subset_closedBall
    have hdf : HasFDerivAt f (fderiv ℝ f y) y :=
      ((hf.contDiffAt hb).differentiableAt (by norm_num)).hasFDerivAt
    have hdg := (hg.differentiableOn (by norm_num) (f y)
      (mem_closedBall_zero_iff.2 hq.le)).hasFDerivWithinAt
    have hid := (((hdg.comp y hdf.hasFDerivWithinAt hm).hasFDerivAt hb).congr_of_eventuallyEq
      (f₁ := id) (Filter.mem_of_superset hb fun z hz => (hinv z hz).symm)).unique
      (hasFDerivAt_id y)
    have hinj : Function.Injective (fderiv ℝ f y) := Function.LeftInverse.injective
      (g := fderivWithin ℝ g (closedBall 0 1) (f y))
      fun v => DFunLike.congr_fun hid v
    have hmax : IsLocalMax (fun z => inner ℝ (f y) (f z)) y :=
      Filter.mem_of_superset hb fun z hz => by
        have h1 := real_inner_le_norm (f y) (f z)
        have h2 := mem_closedBall_zero_iff.1 (hm hz)
        simp only [mem_setOf_eq, real_inner_self_eq_norm_sq, hq]
        rw [hq] at h1
        linarith
    have h0 := hmax.hasFDerivAt_eq_zero ((innerSL ℝ (f y)).hasFDerivAt.comp y hdf)
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hinj (f y)
    have h1 := DFunLike.congr_fun h0 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
      innerSL_apply_apply] at h1
    rw [show fderiv ℝ f y v = f y from hv, real_inner_self_eq_norm_sq, hq] at h1
    norm_num at h1
  obtain ⟨hc, -, hd⟩ := hψ
  obtain ⟨hm, φ, hφ, hφm, hinv⟩ := hd t
  have hf : ContDiffOn ℝ ∞ (ψ t) (closedBall 0 1) :=
    hc.comp (contDiff_prodMk_right t).contDiffOn fun y hy => ⟨mem_univ _, hy⟩
  have hx' := mem_closedBall_zero_iff.1 hx
  have hy := mem_closedBall_zero_iff.1 (hm hx)
  refine ⟨fun h => hx'.antisymm (le_of_not_gt fun h' => ?_),
    fun h => hy.antisymm (le_of_not_gt fun h' => ?_)⟩
  · exact key (ψ t) φ hf hφ hm (fun z hz => (hinv z hz).1) x h' h
  · exact key φ (ψ t) hφ hf hφm (fun z hz => (hinv z hz).2) (ψ t x) h'
      (by rw [(hinv x hx).1, h])

/-- The maps of an isotopy of the ball keep the orientation: their Jacobian determinants are
positive. -/
theorem IsBallIsotopy.det_fderiv_pos
    {ψ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hψ : IsBallIsotopy ψ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ < 1) : 0 < (fderiv ℝ (ψ t) x).det := by
  obtain ⟨hc, h0, hd⟩ := hψ
  have hb : ∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ < 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 y := fun y hy =>
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)) ball_subset_closedBall
  let F : ℝ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun p => ψ p.1 p.2
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ ball 0 1) :=
    hc.mono (prod_mono subset_rfl ball_subset_closedBall)
  have hU : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isOpen_univ.prod isOpen_ball
  have hm : ∀ s, (s, x) ∈ (univ : Set ℝ) ×ˢ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun s => ⟨mem_univ _, mem_ball_zero_iff.2 hx⟩
  have hfd : ∀ s, HasFDerivAt (ψ s)
      ((fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 4)))) x :=
    fun s => HasFDerivAt.comp x
      (((hF.contDiffAt (hU.mem_nhds (hm s))).differentiableAt (by simp)).hasFDerivAt)
      (hasFDerivAt_prodMk_right s x)
  have hcont : Continuous fun s => (fderiv ℝ (ψ s) x).det := by
    have h1 : Continuous fun s : ℝ => fderiv ℝ F (s, x) :=
      (hF.continuousOn_fderiv_of_isOpen hU (by simp)).comp_continuous (by fun_prop) hm
    simp only [fun s => (hfd s).fderiv]
    exact ContinuousLinearMap.continuous_det.comp (h1.clm_comp continuous_const)
  have hne : ∀ s, (fderiv ℝ (ψ s) x).det ≠ 0 := fun s h => by
    obtain ⟨hm', φ, hφ, -, hi⟩ := hd s
    have hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_closedBall_zero_iff.2 hx.le
    have hy : ‖ψ s x‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hm' hxB)) fun h' =>
      hx.ne ((IsBallIsotopy.norm_eq_one_iff ⟨hc, h0, hd⟩ s hxB).1 h')
    have hid := (((hφ.contDiffAt (hb _ hy)).differentiableAt (by simp)).hasFDerivAt.comp x
      (hfd s)).unique ((hasFDerivAt_id x).congr_of_eventuallyEq
        (mem_of_superset (hb x hx) fun z hz => (hi z hz).1))
    rw [← (hfd s).fderiv] at hid
    have h1 : (fderiv ℝ φ (ψ s x)).det * (fderiv ℝ (ψ s) x).det = 1 :=
      (LinearMap.det_comp _ _).symm.trans ((congrArg ContinuousLinearMap.det hid).trans
        LinearMap.det_id)
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  refine lt_of_not_ge fun h => ?_
  have h1 : (fderiv ℝ (ψ 0) x).det = 1 := by
    rw [((hasFDerivAt_id x).congr_of_eventuallyEq (mem_of_superset (hb x hx) h0)).fderiv]
    exact LinearMap.det_id
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t, h⟩ ⟨0, h1 ▸ zero_le_one⟩
  exact hne s hs

/-- Smooth isotopy in the ball carries the points of the sphere onto those of the sphere. -/
theorem inter_sphere_nonempty_iff_of_smoothlyIsotopicInBall
    (S S' : Set (EuclideanSpace ℝ (Fin 4))) (h : SmoothlyIsotopicInBall S S') :
    (S ∩ sphere 0 1).Nonempty ↔ (S' ∩ sphere 0 1).Nonempty := by
  obtain ⟨hS, -, ψ, hψ, rfl⟩ := h
  constructor
  · rintro ⟨x, hx, hn⟩
    exact ⟨ψ 1 x, mem_image_of_mem _ hx, mem_sphere_zero_iff_norm.2
      ((hψ.norm_eq_one_iff 1 (hS hx)).2 (mem_sphere_zero_iff_norm.1 hn))⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, hx, mem_sphere_zero_iff_norm.2
      ((hψ.norm_eq_one_iff 1 (hS hx)).1 (mem_sphere_zero_iff_norm.1 hn))⟩

/-- **Non-example.**  The flat disc is not isotopic in the ball to the concentric disc of half its
radius, nor a point of the sphere to the centre, though they are homeomorphic. -/
theorem not_smoothlyIsotopicInBall_interior :
    ¬ SmoothlyIsotopicInBall {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
        {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 4} ∧
      ¬ SmoothlyIsotopicInBall {!₂[(1 : ℝ), 0, 0, 0]} {0} := by
  have he : ‖(!₂[(1 : ℝ), 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  constructor <;> intro h <;>
    obtain ⟨x, hx, hn⟩ := (inter_sphere_nonempty_iff_of_smoothlyIsotopicInBall _ _ h).1
      ⟨!₂[(1 : ℝ), 0, 0, 0], by simp, mem_sphere_zero_iff_norm.2 he⟩ <;>
    rw [mem_sphere_zero_iff_norm] at hn
  · obtain ⟨h2, h3, h4⟩ := hx
    have := EuclideanSpace.norm_sq_eq x
    simp [Fin.sum_univ_four, hn, h2, h3] at this
    linarith
  · rw [mem_singleton_iff.1 hx, norm_zero] at hn
    exact zero_ne_one hn

/-- The map that turns the planes `(x₀, x₁)` and `(x₂, x₃)` by the angles `a` and `b`. -/
def doubleTurn4 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos a * x 0 - Real.sin a * x 1, Real.sin a * x 0 + Real.cos a * x 1,
    Real.cos b * x 2 - Real.sin b * x 3, Real.sin b * x 2 + Real.cos b * x 3]

/-- A turn keeps the norm. -/
theorem norm_doubleTurn4 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ‖doubleTurn4 a b x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [doubleTurn4, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq a +
    (x 2 ^ 2 + x 3 ^ 2) * Real.sin_sq_add_cos_sq b

/-- Opposite turns cancel. -/
theorem doubleTurn4_neg (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    doubleTurn4 (-a) (-b) (doubleTurn4 a b x) = x := by
  ext i
  fin_cases i <;> simp [doubleTurn4]
  · linear_combination x 0 * Real.sin_sq_add_cos_sq a
  · linear_combination x 1 * Real.sin_sq_add_cos_sq a
  · linear_combination x 2 * Real.sin_sq_add_cos_sq b
  · linear_combination x 3 * Real.sin_sq_add_cos_sq b

/-- A family of turns by angles that depend smoothly on the time and the square of the norm, and
vanish at time `0`, is an isotopy of the ball. -/
theorem isBallIsotopy_doubleTurn4 {a b : ℝ → ℝ → ℝ} (ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 p.2)
    (hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2) (h0 : ∀ s, a 0 s = 0 ∧ b 0 s = 0) :
    IsBallIsotopy fun t x => doubleTurn4 (a t (‖x‖ ^ 2)) (b t (‖x‖ ^ 2)) x := by
  have hf : ∀ (a b : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (fun p : ℝ × ℝ => a p.1 p.2) →
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => b p.1 p.2) →
      ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
        doubleTurn4 (a p.1 (‖p.2‖ ^ 2)) (b p.1 (‖p.2‖ ^ 2)) p.2 := by
    intro a b ha hb
    have hn : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, ‖p.2‖ ^ 2) :=
      contDiff_fst.prodMk (contDiff_snd.norm_sq ℝ)
    have ha' := ha.comp hn
    have hb' := hb.comp hn
    refine contDiff_piLp' 2 fun i => ?_
    have hx : ∀ j : Fin 4, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => p.2 j :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
    fin_cases i <;> simp [doubleTurn4] <;> fun_prop
  have hm : ∀ (a b : ℝ → ℝ → ℝ) (t : ℝ), MapsTo
      (fun x : EuclideanSpace ℝ (Fin 4) => doubleTurn4 (a t (‖x‖ ^ 2)) (b t (‖x‖ ^ 2)) x)
      (closedBall 0 1) (closedBall 0 1) := fun a b t x hx => by
    simpa [mem_closedBall_zero_iff, norm_doubleTurn4] using hx
  refine ⟨(hf a b ha hb).contDiffOn, fun x _ => ?_, fun t => ⟨hm a b t,
    fun x => doubleTurn4 (-a t (‖x‖ ^ 2)) (-b t (‖x‖ ^ 2)) x, ?_,
    hm (fun t s => -a t s) (fun t s => -b t s) t, fun x _ => ⟨?_, ?_⟩⟩⟩
  · ext i
    fin_cases i <;> simp [doubleTurn4, (h0 _).1, (h0 _).2]
  · exact ((hf (fun t s => -a t s) (fun t s => -b t s) ha.neg hb.neg).comp
      (contDiff_prodMk_right t)).contDiffOn
  · simp only [norm_doubleTurn4]
    exact doubleTurn4_neg _ _ x
  · simp only [norm_doubleTurn4]
    simpa using doubleTurn4_neg (-a t (‖x‖ ^ 2)) (-b t (‖x‖ ^ 2)) x

/-- **Example.**  A twist of the interior carries the point `(1/2, 0, 0, 0)` to its opposite, rel
boundary, smoothly and topologically. -/
theorem smoothlyIsotopicRelBoundary_antipode :
    SmoothlyIsotopicRelBoundary {!₂[(1 / 2 : ℝ), 0, 0, 0]} {!₂[-(1 / 2 : ℝ), 0, 0, 0]} ∧
      TopologicallyIsotopicRelBoundary {!₂[(1 / 2 : ℝ), 0, 0, 0]} {!₂[-(1 / 2 : ℝ), 0, 0, 0]} := by
  suffices h : SmoothlyIsotopicRelBoundary {!₂[(1 / 2 : ℝ), 0, 0, 0]}
      {!₂[-(1 / 2 : ℝ), 0, 0, 0]} from ⟨h, h.topological⟩
  have hn : ∀ c : ℝ, ‖(!₂[c, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = c ^ 2 := fun c => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four]
  have hball : ∀ c : ℝ, c ^ 2 ≤ 1 →
      ({!₂[c, 0, 0, 0]} : Set (EuclideanSpace ℝ (Fin 4))) ⊆ closedBall 0 1 := fun c hc => by
    rw [singleton_subset_iff, mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (!₂[c, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)), hn c]
  refine ⟨hball _ (by norm_num), hball _ (by norm_num), _,
    isBallIsotopy_doubleTurn4 (a := fun t s => 4 * Real.pi / 3 * t * (1 - s)) (b := fun _ _ => 0)
      (by fun_prop) contDiff_const (fun s => by simp), fun t x hx => ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm] at hx
    ext i
    fin_cases i <;> simp [doubleTurn4, hx]
  · rw [image_singleton, hn, show 4 * Real.pi / 3 * 1 * (1 - (1 / 2 : ℝ) ^ 2) = Real.pi by ring]
    congr 1
    ext i
    fin_cases i <;> simp [doubleTurn4]

/-- **Example and non-example.**  A half turn carries a point of the sphere to its opposite in
the ball; no isotopy rel boundary does. -/
theorem smoothlyIsotopicInBall_not_relBoundary :
    SmoothlyIsotopicInBall {!₂[(1 : ℝ), 0, 0, 0]} {!₂[-(1 : ℝ), 0, 0, 0]} ∧
      ¬ SmoothlyIsotopicRelBoundary {!₂[(1 : ℝ), 0, 0, 0]} {!₂[-(1 : ℝ), 0, 0, 0]} ∧
      ¬ TopologicallyIsotopicRelBoundary {!₂[(1 : ℝ), 0, 0, 0]} {!₂[-(1 : ℝ), 0, 0, 0]} := by
  have hn : ∀ c : ℝ, ‖(!₂[c, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = c ^ 2 := fun c => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four]
  have hs : ∀ c : ℝ, c ^ 2 = 1 →
      (!₂[c, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun c hc => by
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (!₂[c, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)), hn c]
  have hne : ¬ ({!₂[(1 : ℝ), 0, 0, 0]} : Set (EuclideanSpace ℝ (Fin 4))) ∩ sphere 0 1 =
      {!₂[-(1 : ℝ), 0, 0, 0]} ∩ sphere 0 1 := fun h => by
    have h1 := (h.subset ⟨rfl, hs 1 (by norm_num)⟩).1
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) (mem_singleton_iff.1 h1)
    simp at h2
    linarith
  refine ⟨⟨singleton_subset_iff.2 (sphere_subset_closedBall (hs 1 (by norm_num))),
    singleton_subset_iff.2 (sphere_subset_closedBall (hs (-1) (by norm_num))), _,
    isBallIsotopy_doubleTurn4 (a := fun t _ => Real.pi * t) (b := fun _ _ => 0) (by fun_prop)
      contDiff_const (fun s => by simp), ?_⟩,
    fun h => hne (inter_sphere_eq_of_smoothlyIsotopicRelBoundary _ _ h),
    fun h => hne (inter_sphere_eq_of_topologicallyIsotopicRelBoundary _ _ h)⟩
  rw [image_singleton]
  congr 1
  ext i
  fin_cases i <;> simp [doubleTurn4]

/-- Smooth isotopy rel boundary is symmetric. -/
theorem SmoothlyIsotopicRelBoundary.symm (h : SmoothlyIsotopicRelBoundary S S') :
    SmoothlyIsotopicRelBoundary S' S := by
  obtain ⟨hS, hS', ψ, hψ, hfix, rfl⟩ := h
  obtain ⟨χ, hχ, h1, hf⟩ := BallIsotopies.exists_isBallIsotopy_symm hψ
  refine ⟨hS', hS, χ, hχ, fun t x hx => hf x (sphere_subset_closedBall hx)
    (fun t => hfix t x hx) t, ?_⟩
  rw [image_image]
  exact (image_congr fun x hx => h1 x (hS hx)).trans (image_id' S)

/-- Smooth isotopy rel boundary is transitive. -/
theorem SmoothlyIsotopicRelBoundary.trans (h : SmoothlyIsotopicRelBoundary S S')
    (h' : SmoothlyIsotopicRelBoundary S' S'') : SmoothlyIsotopicRelBoundary S S'' := by
  obtain ⟨hS, -, ψ, hψ, hfix, rfl⟩ := h
  obtain ⟨-, hS'', χ, hχ, hfix', rfl⟩ := h'
  exact ⟨hS, hS'', _, BallIsotopies.isBallIsotopy_comp hψ hχ, fun t x hx =>
    (congrArg (χ t) (hfix t x hx)).trans (hfix' t x hx), (image_image _ _ _).symm⟩

/-- Smooth isotopy in the ball is symmetric. -/
theorem SmoothlyIsotopicInBall.symm (h : SmoothlyIsotopicInBall S S') :
    SmoothlyIsotopicInBall S' S := by
  obtain ⟨hS, hS', ψ, hψ, rfl⟩ := h
  obtain ⟨χ, hχ, h1, -⟩ := BallIsotopies.exists_isBallIsotopy_symm hψ
  refine ⟨hS', hS, χ, hχ, ?_⟩
  rw [image_image]
  exact (image_congr fun x hx => h1 x (hS hx)).trans (image_id' S)

/-- Smooth isotopy in the ball is transitive. -/
theorem SmoothlyIsotopicInBall.trans (h : SmoothlyIsotopicInBall S S')
    (h' : SmoothlyIsotopicInBall S' S'') : SmoothlyIsotopicInBall S S'' := by
  obtain ⟨hS, -, ψ, hψ, rfl⟩ := h
  obtain ⟨-, hS'', χ, hχ, rfl⟩ := h'
  exact ⟨hS, hS'', _, BallIsotopies.isBallIsotopy_comp hψ hχ, (image_image _ _ _).symm⟩

/-- **Isotopies and homeomorphisms.**  By the Alexander trick, subsets of the ball are
topologically isotopic rel boundary as soon as a homeomorphism of the ball that fixes the sphere
carries one onto the other. -/
theorem topologicallyIsotopicRelBoundary_iff_exists_homeomorph :
    TopologicallyIsotopicRelBoundary S S' ↔
      S ⊆ closedBall 0 1 ∧ S' ⊆ closedBall 0 1 ∧
        ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
            closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
          (∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
            ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 → f x = x) ∧
          (fun x => (f x : EuclideanSpace ℝ (Fin 4))) '' (Subtype.val ⁻¹' S) = S' :=
  FarFloer.HaydenSundberg.topologicallyIsotopicRelBoundary_iff_exists_homeomorph

/-- Topological isotopy rel boundary is symmetric. -/
theorem TopologicallyIsotopicRelBoundary.symm (h : TopologicallyIsotopicRelBoundary S S') :
    TopologicallyIsotopicRelBoundary S' S := by
  obtain ⟨hS, hS', f, hf, rfl⟩ := topologicallyIsotopicRelBoundary_iff_exists_homeomorph.1 h
  refine topologicallyIsotopicRelBoundary_iff_exists_homeomorph.2
    ⟨hS', hS, f.symm, fun x hx => f.symm_apply_eq.2 (hf x hx).symm, ?_⟩
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, e⟩, rfl⟩
    obtain rfl : f z = y := Subtype.ext e
    simpa using hz
  · exact fun hx => ⟨f ⟨x, hS hx⟩, ⟨⟨x, hS hx⟩, hx, rfl⟩, by simp⟩

/-- Topological isotopy rel boundary is transitive. -/
theorem TopologicallyIsotopicRelBoundary.trans (h : TopologicallyIsotopicRelBoundary S S')
    (h' : TopologicallyIsotopicRelBoundary S' S'') : TopologicallyIsotopicRelBoundary S S'' := by
  obtain ⟨hS, -, f, hf, rfl⟩ := topologicallyIsotopicRelBoundary_iff_exists_homeomorph.1 h
  obtain ⟨-, hS'', f', hf', rfl⟩ := topologicallyIsotopicRelBoundary_iff_exists_homeomorph.1 h'
  refine topologicallyIsotopicRelBoundary_iff_exists_homeomorph.2 ⟨hS, hS'', f.trans f',
    fun x hx => (congrArg f' (hf x hx)).trans (hf' x hx), ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨z, hz, e⟩, rfl⟩
    obtain rfl : f z = y := Subtype.ext e
    exact ⟨z, hz, rfl⟩

/-- **Equivalence relations.**  Each of the three isotopy relations is an equivalence relation on
the subsets of the ball. -/
theorem isotopy_equivalences :
    (Equivalence fun S S' : {S : Set (EuclideanSpace ℝ (Fin 4)) // S ⊆ closedBall 0 1} =>
      SmoothlyIsotopicRelBoundary S.1 S'.1) ∧
    (Equivalence fun S S' : {S : Set (EuclideanSpace ℝ (Fin 4)) // S ⊆ closedBall 0 1} =>
      SmoothlyIsotopicInBall S.1 S'.1) ∧
    Equivalence fun S S' : {S : Set (EuclideanSpace ℝ (Fin 4)) // S ⊆ closedBall 0 1} =>
      TopologicallyIsotopicRelBoundary S.1 S'.1 :=
  ⟨⟨fun S => smoothlyIsotopicRelBoundary_refl S.2, fun h => h.symm, fun h h' => h.trans h'⟩,
    ⟨fun S => (smoothlyIsotopicRelBoundary_refl S.2).inBall, fun h => h.symm,
      fun h h' => h.trans h'⟩,
    ⟨fun S => (smoothlyIsotopicRelBoundary_refl S.2).topological, fun h => h.symm,
      fun h h' => h.trans h'⟩⟩

/-- **Isotopic cobordisms give isotopic surfaces.**  Two cobordisms from a link to the empty link
that are isotopic relative to their ends give surfaces in the ball that are smoothly isotopic rel
boundary. -/
theorem smoothlyIsotopicRelBoundary_ballSurface {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    {C C' : LinkCobordism L E} (h : C.IsotopicB C') :
    SmoothlyIsotopicRelBoundary C.ballSurface C'.ballSurface :=
  Checks.BallSurface.smoothlyIsotopicRelBoundary_of_isotopicB h

/-- Sets that are topologically isotopic rel boundary are homeomorphic and have homeomorphic
complements in the ball. -/
theorem nonempty_homeomorph_of_topologicallyIsotopicRelBoundary
    (h : TopologicallyIsotopicRelBoundary S S') :
    Nonempty (S ≃ₜ S') ∧
      Nonempty (↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ S) ≃ₜ
        ↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ S')) := by
  obtain ⟨hS, hS', f, -, rfl⟩ := topologicallyIsotopicRelBoundary_iff_exists_homeomorph.1 h
  have hm : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (f x : EuclideanSpace ℝ (Fin 4)) ∈
        (fun x => (f x : EuclideanSpace ℝ (Fin 4))) '' (Subtype.val ⁻¹' S) ↔
          (x : EuclideanSpace ℝ (Fin 4)) ∈ S := fun x =>
    ⟨fun ⟨y, hy, e⟩ => f.injective (Subtype.ext e) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  exact ⟨BallIsotopies.nonempty_homeomorph_of_forall_iff f hS hS' hm,
    BallIsotopies.nonempty_homeomorph_of_forall_iff f sdiff_subset sdiff_subset fun x =>
      and_congr ⟨fun _ => x.2, fun _ => (f x).2⟩ (not_congr (hm x))⟩

/-- **The surfaces of a knot that are topologically isotopic rel boundary have one genus**, and
only surfaces with the same boundary are isotopic in this way. -/
theorem genus_eq_of_topologicallyIsotopicRelBoundary (hS : IsProperBallSurface K S g)
    (hS' : IsProperBallSurface K' S' g') (h : TopologicallyIsotopicRelBoundary S S') :
    g = g' ∧ K.carrier = K'.carrier := by
  obtain ⟨e⟩ := (nonempty_homeomorph_of_topologicallyIsotopicRelBoundary h).1
  refine ⟨(hS.2.2.of_homeomorph e).genus_eq_of_isOfType hS'.2.2,
    image_injective.2 Subtype.val_injective (hS.2.1.symm.trans
      ((inter_sphere_eq_of_topologicallyIsotopicRelBoundary S S' h).trans hS'.2.1))⟩

/-- A set that is smoothly isotopic rel boundary to a surface of a knot is a surface of the same
knot and the same genus. -/
theorem IsProperBallSurface.of_smoothlyIsotopicRelBoundary (hS : IsProperBallSurface K S g)
    (h : SmoothlyIsotopicRelBoundary S S') : IsProperBallSurface K S' g := by
  obtain ⟨K', -, h'⟩ := BallIsotopies.exists_isotopicB_isProperBallSurface hS h.inBall
  exact ⟨h'.1, (inter_sphere_eq_of_smoothlyIsotopicRelBoundary S S' h).symm.trans hS.2.1, h'.2.2⟩

/-- **Surfaces that are smoothly isotopic in the ball have equivalent boundary knots.** -/
theorem unorientedEquivalent_of_smoothlyIsotopicInBall (hS : IsProperBallSurface K S g)
    (hS' : IsProperBallSurface K' S' g') (h : SmoothlyIsotopicInBall S S') :
    K.UnorientedEquivalent K' :=
  BallIsotopies.unorientedEquivalent_of_smoothlyIsotopicInBall hS hS' h

/-- **Non-example.**  The trefoil and the unknot both bound surfaces of genus one in the ball, but
no surface of the one is isotopic in the ball to a surface of the other. -/
theorem not_smoothlyIsotopicInBall_trefoil_unknot (h : Int.gcd 2 3 = 1)
    (hS : IsProperBallSurface (torusKnot 2 3 h) S g)
    (hS' : IsProperBallSurface unknot.toSphere S' g') : ¬ SmoothlyIsotopicInBall S S' := by
  intro hi
  have e := sliceGenus_eq_of_unorientedEquivalent
    (unorientedEquivalent_of_smoothlyIsotopicInBall hS hS' hi)
  rw [isSliceSurface_flatDisc.2, sliceGenus_torusKnot_two_three h] at e
  exact one_ne_zero e

/-- **Non-example: mirror images.**  No surface of the left-handed trefoil is isotopic in the ball
to a surface of the right-handed one, though a reflection of the ball exchanges them. -/
theorem not_smoothlyIsotopicInBall_trefoils
    (hS : IsProperBallSurface leftTrefoil.toSphere S g)
    (hS' : IsProperBallSurface rightTrefoil.toSphere S' g') : ¬ SmoothlyIsotopicInBall S S' := by
  intro h
  have e := Link.unorientedEquivalent_toSphere_iff.1
    (unorientedEquivalent_of_smoothlyIsotopicInBall hS hS' h)
  rcases Link.unorientedEquivalent_iff.1 e with e | e
  · exact not_isotopic_leftTrefoil_rightTrefoil e
  · exact not_isotopic_leftTrefoil_rightTrefoil (leftTrefoil_isotopic_reverse.trans e)

/-- **Example.**  The flat disc and the bowl `x₂ = (1 - r²) / 4` over it are two discs in the ball
bounded by the round unknot; they are smoothly isotopic rel boundary. -/
theorem isProperBallSurface_bowl :
    IsProperBallSurface unknot.toSphere
        {x | x 2 = (1 - (x 0 ^ 2 + x 1 ^ 2)) / 4 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} 0 ∧
      SmoothlyIsotopicRelBoundary {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
        {x | x 2 = (1 - (x 0 ^ 2 + x 1 ^ 2)) / 4 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} :=
  ⟨isProperBallSurface_flatDisc.of_smoothlyIsotopicRelBoundary
    BallIsotopies.smoothlyIsotopicRelBoundary_bowl, BallIsotopies.smoothlyIsotopicRelBoundary_bowl⟩

/-- **Example and non-example.**  A rotation of the ball carries the flat disc onto the disc in the
complementary plane; no isotopy rel boundary does, as the two boundary circles are disjoint. -/
theorem smoothlyIsotopicInBall_complementaryDisc :
    SmoothlyIsotopicInBall {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
        {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 1} ∧
      ¬ SmoothlyIsotopicRelBoundary {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
        {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 1} ∧
      ¬ TopologicallyIsotopicRelBoundary {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
        {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 1} := by
  have hne : ¬ {x : EuclideanSpace ℝ (Fin 4) | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∩
      sphere 0 1 = {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 1} ∩ sphere 0 1 := fun h => by
    have h1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ∈
        {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 1} ∩ sphere 0 1 := h ▸ ⟨by simp, by simp⟩
    simp at h1
  refine ⟨⟨isProperBallSurface_flatDisc.subset_inter.1, fun x ⟨h0, h1, h⟩ => ?_, _,
    BallIsotopies.isBallIsotopy_conj
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 4) 2))
      (isBallIsotopy_doubleTurn4 (a := fun t _ => Real.pi / 2 * t)
        (b := fun t _ => Real.pi / 2 * t) (by fun_prop) (by fun_prop) fun s => by simp), ?_⟩,
    fun h => hne (inter_sphere_eq_of_smoothlyIsotopicRelBoundary _ _ h),
    fun h => hne (inter_sphere_eq_of_topologicallyIsotopicRelBoundary _ _ h)⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simpa [Fin.sum_univ_four, h0, h1] using h
  · have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    have e : ∀ x : EuclideanSpace ℝ (Fin 4),
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 4) 2)).symm
          (doubleTurn4 (Real.pi / 2 * 1) (Real.pi / 2 * 1)
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 4) 2) x)) =
          !₂[-x 2, -x 3, x 0, x 1] := fun x => by
      ext i
      fin_cases i <;> simp [doubleTurn4, LinearIsometryEquiv.piLpCongrLeft_apply, h0, h3]
    simp only [e]
    ext y
    constructor
    · rintro ⟨x, ⟨h2, h3, h⟩, rfl⟩
      exact ⟨by simp [h2], by simp [h3], by simpa using h⟩
    · exact fun ⟨h0, h1, h⟩ => ⟨!₂[y 2, y 3, 0, 0], ⟨by simp, by simp, by simpa using h⟩, by
        ext i
        fin_cases i <;> simp [h0, h1]⟩

/-- **Topological and smooth isotopy differ.**  The flat disc and the cone over its boundary with
apex `(0, 0, 1/2, 0)` are topologically isotopic rel boundary; as the cone is not smooth at the
apex, no smooth isotopy carries one onto the other, even if it may move the boundary. -/
theorem topologicallyIsotopicRelBoundary_not_smoothly :
    TopologicallyIsotopicRelBoundary {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
        {x | x 2 = (1 - √(x 0 ^ 2 + x 1 ^ 2)) / 2 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∧
      ¬ SmoothlyIsotopicRelBoundary {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
        {x | x 2 = (1 - √(x 0 ^ 2 + x 1 ^ 2)) / 2 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∧
      ¬ SmoothlyIsotopicInBall {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
        {x | x 2 = (1 - √(x 0 ^ 2 + x 1 ^ 2)) / 2 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} :=
  ⟨BallIsotopies.topologicallyIsotopicRelBoundary_cone,
    fun h => BallIsotopies.not_smoothlyIsotopicInBall_cone h.inBall,
    BallIsotopies.not_smoothlyIsotopicInBall_cone⟩

end Isotopy

section Symmetry

/-- A symmetry of a knot with trivial symmetry group keeps the orientation of the sphere. -/
theorem HasTrivialSymmetryGroup.preserves
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : HasTrivialSymmetryGroup K)
    (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : f '' K.carrier = K.carrier) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) f := by
  obtain ⟨ψ, hψ, h0, h1, -⟩ := h f hf
  rw [← h1]
  exact Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ h0 1

/-- Only the image of the knot counts. -/
theorem hasTrivialSymmetryGroup_congr
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.carrier = K'.carrier) : HasTrivialSymmetryGroup K ↔ HasTrivialSymmetryGroup K' := by
  unfold HasTrivialSymmetryGroup
  rw [h]

/-- **Non-example.**  The great circle has a reflection as symmetry, so its symmetry group is
not trivial. -/
theorem not_hasTrivialSymmetryGroup_unknot : ¬ HasTrivialSymmetryGroup unknot.toSphere := by
  intro h
  have hfix : ∀ x ∈ unknot.toSphere.carrier, Kirby.conjDiffeomorph x = x := fun x hx => by
    have hx' : (x : EuclideanSpace ℝ (Fin 4)) ∈ flatDisc :=
      (flatDisc_inter_sphere.symm.subset ⟨x, hx, rfl⟩).1
    refine Subtype.ext ?_
    rw [Kirby.coe_conjDiffeomorph]
    ext i
    fin_cases i <;> simp [hx'.2.1]
  have hp := h.preserves Kirby.conjDiffeomorph (by rw [image_congr hfix, image_id'])
  have hr : (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv Kirby.conjSecond) := by
    have e : Kirby.conjSecond = Skein.RP3.conjLast := LinearIsometryEquiv.ext fun v =>
      (Kirby.conjSecond_apply v).trans (Skein.RP3.conjLast_apply v).symm
    exact (Manifold.reverses_sphereEquiv_iff 3 Kirby.conjSecond).2
      (e ▸ Skein.RP3.det_conjLast_neg)
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨A, hA, hA'⟩ := hp x₀
  obtain ⟨B, hB, hB'⟩ := hr x₀
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact Module.Ray.ne_neg_self _ (hA'.symm.trans hB')

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot with trivial symmetry group is not invertible: it is not isotopic to the knot with the
opposite orientation. -/
theorem HasTrivialSymmetryGroup.not_isotopicB_reverse (h : HasTrivialSymmetryGroup K) :
    ¬ K.IsotopicB K.reverse :=
  BallIsotopies.not_isotopicB_reverse_of_hasTrivialSymmetryGroup h

/-- **Non-examples.**  The two trefoils and the figure-eight knot are invertible, so their symmetry
groups are not trivial. -/
theorem not_hasTrivialSymmetryGroup_trefoil :
    ¬ HasTrivialSymmetryGroup leftTrefoil.toSphere ∧
      ¬ HasTrivialSymmetryGroup rightTrefoil.toSphere ∧
      ¬ HasTrivialSymmetryGroup figureEight.toSphere :=
  ⟨fun h => h.not_isotopicB_reverse leftTrefoil_isotopic_reverse.toSphere,
    fun h => h.not_isotopicB_reverse rightTrefoil_isotopic_reverse.toSphere,
    fun h => h.not_isotopicB_reverse figureEight_isotopic_reverse.toSphere⟩

/-- **Isotopies made to fix the boundary.**  If a knot has trivial symmetry group, then the surfaces
of two cobordisms from it to the empty link are smoothly isotopic rel boundary as soon as they are
smoothly isotopic in the ball, the boundary free to move. -/
theorem HasTrivialSymmetryGroup.smoothlyIsotopicRelBoundary_iff
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    (h : HasTrivialSymmetryGroup L.toSphere) {C C' : LinkCobordism L E} :
    SmoothlyIsotopicRelBoundary C.ballSurface C'.ballSurface ↔
      SmoothlyIsotopicInBall C.ballSurface C'.ballSurface :=
  ⟨SmoothlyIsotopicRelBoundary.inBall,
    BallSymmetry.smoothlyIsotopicRelBoundary_of_hasTrivialSymmetryGroup h⟩

/-- The symmetry group depends only on the pair of the sphere and the knot: a diffeomorphism of the
sphere, whatever it does to the orientation, carries knots with trivial symmetry group to such
knots. -/
theorem HasTrivialSymmetryGroup.of_diffeomorph (h : HasTrivialSymmetryGroup K)
    (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : f '' K.carrier = K'.carrier) : HasTrivialSymmetryGroup K' := by
  intro φ hφ
  have hi : ∀ x, f.symm (f x) = x := f.symm_apply_apply
  have hi' : ∀ x, f (f.symm x) = x := f.apply_symm_apply
  obtain ⟨ψ, hψ, h0, h1, hK⟩ := h ((f.trans φ).trans f.symm) (by
    show (fun x => f.symm (φ (f x))) '' K.carrier = K.carrier
    rw [← image_image (g := f.symm), ← image_image (g := φ), hf, hφ, ← hf, image_image]
    simp [hi])
  refine ⟨fun t => (f.symm.trans (ψ t)).trans f, ?_, ?_, ?_, fun t => ?_⟩
  · exact f.contMDiff.comp (hψ.comp (contMDiff_fst.prodMk (f.symm.contMDiff.comp contMDiff_snd)))
  · ext1 x
    show f (ψ 0 (f.symm x)) = x
    rw [h0]
    exact hi' x
  · ext1 x
    show f (ψ 1 (f.symm x)) = φ x
    rw [h1]
    show f (f.symm (φ (f (f.symm x)))) = φ x
    rw [hi', hi']
  · have e : (fun x => f (ψ t (f.symm x))) ∘ f = f ∘ ψ t := funext fun x => by
      show f (ψ t (f.symm (f x))) = f (ψ t x)
      rw [hi]
    show (fun x => f (ψ t (f.symm x))) '' K'.carrier = K'.carrier
    rw [← hf, ← image_comp, e, image_comp, hK t]

end Symmetry

end Knot

end
