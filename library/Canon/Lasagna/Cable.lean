/-
Cables of a framed link and the cobordisms between them.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Lasagna.HomologyClass
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeCoreField
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cables of a framed link and their cobordisms

A tube of a link in the 3-sphere frames it.  For numbers `k⁺`, `k⁻` of copies of each component the
cable `L(k⁺, k⁻)` consists of parallels of the tube, `k⁺ i` of them directed like the `i`-th
component and `k⁻ i` against it, framed along the tube.  Between cables there are the braid
cobordisms, which move the parallels of a component around each other, and the annuli born along
a component, each with a dot, which add a pair of parallels of opposite directions.  In the
2-handlebody of the link a cable bounds parallel copies of the cores of the handles.

A dot of weight `N - 1` is not a decoration of the surface here: it is an input ball that meets
the surface in a flat disc, to be labelled by the top class of the round unknot.

## Main definitions

* `Lasagna.cable T k`: the framed oriented link `L(k⁺, k⁻)`.
* `Lasagna.roundUnknot`: the round unknot with framing `0`.
* `Lasagna.CableBraid k`: geometric braids of the strands of a cable.
* `Lasagna.Diagram.IsBraid T b E`: `E` is the cobordism `S¹ × b` of the geometric braid `b`.
* `Lasagna.Diagram.IsDottedAnnulus T i E`: `E` is the identity with an annulus born along the
  `i`-th component, and a ball on it.
* `Lasagna.IsHandleMaps o T g η`: `g` and the `η i` exhibit `(W, o)` as the 2-handlebody of `T`.
* `Lasagna.IsCoreFilling g η T F`: `F` is made of parallel copies of the cores of the handles and
  of the cylinder over the link in the boundary.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

variable {m : ℕ}

/-- The disc coordinate of the `j`-th copy of a component: it is real, lies in `(0, 1)` and does
not depend on the number of copies. -/
def copyRadius (j : ℕ) : ℝ := (j + 1) / (j + 2)

/-- The strands of a cable: for each component its copies directed like it and those directed
against it. -/
abbrev Strand (k : (Fin m → ℕ) × (Fin m → ℕ)) : Type :=
  Σ i : Fin m, Fin (k.1 i) ⊕ Fin (k.2 i)

namespace Strand

variable {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The disc coordinate of a strand: positive for copies directed like the component, negative
for those directed against it. -/
def point (a : Strand k) : ℂ :=
  Sum.elim (fun j : Fin (k.1 a.1) => (copyRadius j : ℂ))
    (fun j : Fin (k.2 a.1) => -(copyRadius j : ℂ)) a.2

/-- The direction of a strand along its component, `1` or `-1`. -/
def direction (a : Strand k) : ℝ :=
  Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) a.2

theorem copyRadius_pos (j : ℕ) : 0 < copyRadius j := by
  unfold copyRadius; positivity

theorem copyRadius_injective {i j : ℕ} (h : copyRadius i = copyRadius j) : i = j := by
  unfold copyRadius at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  exact_mod_cast (by linarith : (i : ℝ) = j)

/-- Different strands of one component have different disc coordinates. -/
theorem point_injective {a b : Strand k} (hi : a.1 = b.1) (h : a.point = b.point) : a = b := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  obtain rfl : i = j := hi
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [point, Sum.elim_inl, Sum.elim_inr] at h
  · rw [Fin.ext (copyRadius_injective (Complex.ofReal_injective h))]
  · have := congrArg Complex.re h
    simp at this
    linarith [copyRadius_pos x, copyRadius_pos y]
  · have := congrArg Complex.re h
    simp at this
    linarith [copyRadius_pos x, copyRadius_pos y]
  · rw [Fin.ext (copyRadius_injective (Complex.ofReal_injective (neg_injective h)))]

theorem direction_eq (a : Strand k) : a.direction = 1 ∨ a.direction = -1 := by
  obtain ⟨i, x | x⟩ := a <;> simp [direction]

theorem direction_ne_zero (a : Strand k) : a.direction ≠ 0 := by
  rcases a.direction_eq with h | h <;> simp [h]

end Strand

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The parametrisation of a strand of the cable. -/
def strandCurve (T : Knot.Tube L) {k : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand k) (t : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  T a.1 (a.direction * t, a.point)

/-- A strand has period `2π`. -/
theorem periodic_strandCurve (T : Knot.Tube L) {k : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand k) :
    Function.Periodic (strandCurve T a) (2 * Real.pi) := by
  intro t
  have h : Function.Periodic (fun u : ℝ => T a.1 (u, a.point)) (2 * Real.pi) :=
    fun u => T.periodic _ u _
  rcases a.direction_eq with hd | hd <;> simp only [strandCurve, hd]
  · simpa using h t
  · simpa [sub_eq_add_neg, add_comm] using h.sub_eq (-t)

/-- The cable as a parametrised link, its strands numbered in some order. -/
def cableLink (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Fintype.card (Strand k)) where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun j := strandCurve T ((Fintype.equivFin (Strand k)).symm j)
  contMDiff' j := Knot.Tube.contMDiff_comp_curve (c₁ := fun t =>
      ((Fintype.equivFin (Strand k)).symm j).direction * t) (T.contMDiff _)
    (contDiff_const.mul contDiff_id) contDiff_const
  periodic' j := periodic_strandCurve T _
  mfderiv_ne_zero' j t := by
    have h := (hasDerivAt_id t).const_mul ((Fintype.equivFin (Strand k)).symm j).direction
    exact Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff _) h (hasDerivAt_const t _)
      (Or.inl (by simpa using ((Fintype.equivFin (Strand k)).symm j).direction_ne_zero))
      (T.mfderiv_injective _ _)
  injective' i j s t h := by
    obtain ⟨h1, h2, n, hn⟩ := T.injective h
    have e := Strand.point_injective h1 h2
    refine ⟨(Fintype.equivFin (Strand k)).symm.injective e, ?_⟩
    rw [e] at hn
    rcases ((Fintype.equivFin (Strand k)).symm j).direction_eq with hd | hd <;> rw [hd] at hn
    · exact ⟨n, by linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩

/-- The cable `L(k⁺, k⁻)` of the link framed by the tube `T`: for each component `i`, the `k⁺ i`
parallels `t ↦ T i (t, p)` at fixed positive disc coordinates `p` and the `k⁻ i` parallels at the
opposite negative ones run backwards, each framed by the image of the vector `I` of the disc.  So
the copies are framing-parallel, and framed like the component.

See more: sullivan-zhang-kirby-belts-categorified p.24
See more: sullivan-zhang-kirby-belts-categorified p.23
See more: ren-willis-khovanov-homology-exotic p.18
Convention: `k.1 i` copies are directed like the component and `k.2 i` against it; the `j`-th copy has disc coordinate `±(j + 1)/(j + 2)`, so it does not move when copies are added; the framing is a field of the product structure of the tube. -/
def cable (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) : SphereLink where
  tangents := {v | ∃ (a : Strand k) (t c : ℝ), 0 < c ∧
    v = ⟨strandCurve T a t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t (1 : ℝ)⟩}
  framing := {v | ∃ (a : Strand k) (t : ℝ), v = T.parallelField a.point Complex.I a.1 t}
  exists_parametrization' := by
    refine ⟨_, cableLink T k, fun j t => T.parallelField
      ((Fintype.equivFin (Strand k)).symm j).point Complex.I
      ((Fintype.equivFin (Strand k)).symm j).1
      (((Fintype.equivFin (Strand k)).symm j).direction * t), fun j => ?_, fun j t => ?_,
      fun _ _ => rfl, fun j t c => T.parallelField_ne Complex.I_ne_zero _ _ _ t c, ?_, ?_⟩
    · exact (T.contMDiff_parallelField _ _ _).comp
        (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id))
    · have h := T.periodic_parallelField ((Fintype.equivFin (Strand k)).symm j).point Complex.I
        ((Fintype.equivFin (Strand k)).symm j).1
      rcases ((Fintype.equivFin (Strand k)).symm j).direction_eq with hd | hd <;> simp only [hd]
      · rw [one_mul, one_mul]; exact h t
      · rw [neg_one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]; exact h.sub_eq _
    · ext v
      constructor
      · rintro ⟨a, t, c, hc, rfl⟩
        obtain ⟨j, rfl⟩ := (Fintype.equivFin (Strand k)).symm.surjective a
        exact ⟨j, t, c, hc, rfl⟩
      · rintro ⟨j, t, c, hc, rfl⟩
        exact ⟨_, t, c, hc, rfl⟩
    · ext v
      constructor
      · rintro ⟨a, t, rfl⟩
        obtain ⟨j, rfl⟩ := (Fintype.equivFin (Strand k)).symm.surjective a
        refine ⟨j, ((Fintype.equivFin (Strand k)).symm j).direction * t, ?_⟩
        rcases ((Fintype.equivFin (Strand k)).symm j).direction_eq with hd | hd <;> simp [hd]
      · rintro ⟨j, t, rfl⟩
        exact ⟨_, _, rfl⟩

/-- The permutations of the copies in a cable that keep component and direction: the group
`∏ᵢ (S_{k⁺ i} × S_{k⁻ i})`. -/
abbrev CablePerm (k : (Fin m → ℕ) × (Fin m → ℕ)) : Type :=
  ∀ i : Fin m, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))

/-- The permutation of the strands given by permutations of the copies. -/
def CablePerm.onStrands {k : (Fin m → ℕ) × (Fin m → ℕ)} (σ : CablePerm k) :
    Equiv.Perm (Strand k) :=
  Equiv.sigmaCongrRight fun i => Equiv.sumCongr (σ i).1 (σ i).2

/-- A vector of the 3-sphere moved to the sphere of radius `ρ` by scaling. -/
def radialField (ρ : ℝ)
    (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
  tangentMap (𝓡 4) (𝓡 4) (fun q : EuclideanSpace ℝ (Fin 4) => ρ • q)
    (tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : _)) v)

/-- The ball `φ` is the scaling of the unit ball by `1/2`. -/
def IsHalfBall (φ : Ball (Manifold.Orientation.euclidean 4)) : Prop :=
  ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, φ.toFun p = (1 / 2 : ℝ) • p

/-- The paths `γ` make a braid of the strands of a cable with the permutations `σ`: smooth paths
in the open disc over `[1/2, 1]` that never meet on one component and lead from the coordinate of
each strand to that of its image. -/
def IsBraidPath {k : (Fin m → ℕ) × (Fin m → ℕ)} (σ : CablePerm k) (γ : Strand k → ℝ → ℂ) : Prop :=
  (∀ a, ContDiff ℝ ∞ (γ a)) ∧
    (∀ a, γ a (1 / 2) = a.point ∧ γ a 1 = (σ.onStrands a).point) ∧
    (∀ a, ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, ‖γ a ρ‖ < 1) ∧
    ∀ a b, ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, a.1 = b.1 → γ a ρ = γ b ρ → a = b

/-- The points `ρ • T i (t, γ ρ)` of the shell `1/2 ≤ ρ ≤ 1` swept out by the strands of a cable
moving along the paths `γ`; for constant paths, the product of the cable and the shell. -/
def strandCylinders (T : Knot.Tube L) {k : (Fin m → ℕ) × (Fin m → ℕ)} (γ : Strand k → ℝ → ℂ) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Set.Icc (1 / 2 : ℝ) 1,
    x = ρ • (T a.1 (t, γ a ρ) : EuclideanSpace ℝ (Fin 4))}

/-- The fields of the moving strands: the scaled images of the vector `I` of the disc. -/
def strandCylinderField (T : Knot.Tube L) {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (γ : Strand k → ℝ → ℂ) : Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Set.Icc (1 / 2 : ℝ) 1,
    x = radialField ρ (T.parallelField (γ a ρ) Complex.I a.1 t)}

/-- A geometric braid of the strands of a cable: the permutation at its ends, of the group
`∏ᵢ (S_{k⁺ i} × S_{k⁻ i})`, and paths of the strands in the disc that make a braid with this
permutation.  It is a representative of an element of the braid group of the strands of each
component that keeps their directions; braids with the same permutation may differ.

See more: paris-braid-groups-artin p.4
See more: hrw-kirby-color-khovanov p.71
See more: sullivan-zhang-kirby-belts-categorified p.25
Convention: a braid is a tuple of paths as on Paris p.4, here smooth, in the open disc, over the times from `1/2` to `1`, one per component, permuting only strands of one direction, though opposite ones may wind: wider than HRW's `Br_m × Br_n`; braids are not identified up to homotopy. -/
structure CableBraid (k : (Fin m → ℕ) × (Fin m → ℕ)) where
  /-- The permutation of the copies. -/
  perm : CablePerm k
  /-- The place of each strand at each time, the time running over `[1/2, 1]`. -/
  path : Strand k → ℝ → ℂ
  /-- The paths never meet and realise the permutation. -/
  isBraidPath : IsBraidPath perm path

/-- The diagram `E` is **the braid cobordism `S¹ × b`** of the cable `L(k⁺, k⁻)`, for a geometric
braid `b` of its strands: one ball of radius `1/2`, and in the shell `1/2 ≤ ρ ≤ 1` the annuli
`ρ • T i (t, b a ρ)`, one for each strand `a`, framed by the images of the vector `I` of the disc.
The automorphism `βᵢ(b)` of the homology of the cable is the map of this diagram, which exists
for every `b`.

See more: sullivan-zhang-kirby-belts-categorified p.24
See more: hrw-kirby-color-khovanov p.71
Convention: the cobordism alone, by which the page's braid groups act once a lasagna algebra evaluates it; `b` is a geometric representative keeping components and directions; `S¹ × b` is drawn in the shell, the radius as time, inner sphere first; framed by the constant field of the disc. -/
def Diagram.IsBraid (T : Knot.Tube L) {k : (Fin m → ℕ) × (Fin m → ℕ)} (b : CableBraid k)
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) : Prop :=
  IsHalfBall (E.ball ()) ∧
    E.surface.carrier = strandCylinders T b.path ∧
    E.surface.normal = strandCylinderField T b.path

/-- The round unknot of the 3-sphere with framing `0`: the great circle of the plane
`x₂ = x₃ = 0`, run anticlockwise, with the field of its untwisted tube, the boundary of the flat
disc framed by `e₂`.

See more: mww-invariants-4-manifolds p.22
Convention: the standard framed unknot of `S³ ⊂ ℝ⁴` is the great circle in `x₂ = x₃ = 0` with the constant field `e₂`. -/
def roundUnknot : SphereLink where
  tangents := {v | ∃ t c : ℝ, 0 < c ∧ v = ⟨Knot.SphereTube.greatCircle 0 t,
    c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) t (1 : ℝ)⟩}
  framing := Set.range ((Knot.SphereTube.tube 0).coreField 1 0)
  exists_parametrization' := ⟨1, Knot.SphereTube.greatCircle,
    (Knot.SphereTube.tube 0).coreField 1, (Knot.SphereTube.tube 0).contMDiff_coreField 1,
    (Knot.SphereTube.tube 0).periodic_coreField 1, (Knot.SphereTube.tube 0).proj_coreField 1,
    (Knot.SphereTube.tube 0).coreField_ne one_ne_zero,
    by ext v; simp [Fin.exists_fin_one],
    by ext v; simp [Fin.exists_fin_one, eq_comm]⟩

/-- The closed disc in the plane `x₂ = x₃ = 0` of `ℝ⁴`. -/
def flatDisc : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ‖x‖ ≤ 1 ∧ x 2 = 0 ∧ x 3 = 0}

/-- The cable with one more pair of copies of opposite directions of the `i`-th component. -/
def addPair (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : (Fin m → ℕ) × (Fin m → ℕ) :=
  (k.1 + Pi.single i 1, k.2 + Pi.single i 1)

/-- The arc of the disc from the new positive to the new negative coordinate of the `i`-th
component, through the upper half plane. -/
def bornArc (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (s : ℝ) : ℂ :=
  ((1 - s) * copyRadius (k.1 i) + s * copyRadius (k.2 i) : ℝ) *
    Complex.exp ((Real.pi * s : ℝ) * Complex.I)

/-- The time of the arc: its two ends are on the outer sphere, and it is born at radius `3/4`. -/
def bornRadius (s : ℝ) : ℝ := 1 - Real.sin (Real.pi * s) / 4

/-- The diagram `E` is the cobordism from `L(k⁺, k⁻)` to `L(k⁺ + eᵢ, k⁻ + eᵢ)` made of the product
of the old strands and an **annulus born along the `i`-th component, with one dot ball**: the
annulus is the product of the component and an arc that is born inside the shell and ends in the
new pair of strands, and the second ball meets the surface in a flat disc lying in the annulus,
along the round unknot.

See more: sullivan-zhang-kirby-belts-categorified p.24
See more: ren-willis-khovanov-homology-exotic p.18
See more: ren-willis-khovanov-homology-exotic p.17
Convention: diagrams carry no labels: the dots are an extra input ball meeting the annulus in a flat disc, labelled later by the top class of the unknot (Ren–Willis p.17), as in `IsDottedAnnulusCobordism`; the cable enters at radius `1/2`; the arc runs through the upper half disc, off the old strands. -/
def Diagram.IsDottedAnnulus (T : Knot.Tube L) {k : (Fin m → ℕ) × (Fin m → ℕ)} (i : Fin m)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) : Prop :=
  let cylinders := strandCylinders T fun (a : Strand k) _ => a.point
  let annulus := {x : EuclideanSpace ℝ (Fin 4) | ∃ t : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
    x = bornRadius s • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))}
  let dot := (E.ball none).toFun
  IsHalfBall (E.ball (some ())) ∧
  dot '' closedBall 0 1 ∩ (cylinders ∪ annulus) = dot '' flatDisc ∧
  dot '' flatDisc ⊆ annulus ∧
  E.surface.carrier = (cylinders ∪ annulus) \ dot '' Metric.ball 0 1 ∧
  E.surface.normal = {x | x.proj ∉ dot '' Metric.ball 0 1 ∧
    (x ∈ strandCylinderField T (fun (a : Strand k) _ => a.point) ∨
      ∃ t : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
        x = radialField (bornRadius s) (T.parallelField (bornArc k i s) Complex.I i t))}

/-- The positive number `δ` separates the strands of a cable in the disc: the closed discs of radius
`δ` about their coordinates lie in the closed unit disc, and the open ones of the strands of one
component are disjoint. -/
def IsSeparating (k : (Fin m → ℕ) × (Fin m → ℕ)) (δ : ℝ) : Prop :=
  0 < δ ∧ (∀ a : Strand k, ‖a.point‖ + δ ≤ 1) ∧
    ∀ a b : Strand k, a.1 = b.1 → a ≠ b → 2 * δ ≤ ‖a.point - b.point‖

/-- The maps `z` of the closed disc give parallel copies of a core: each is continuous and smooth
on the open disc, is the coordinate of its strand on the rim, and stays closer to it than a
separating distance.  So the copy is a section over the core, with no vertical tangents inside
the handle. -/
def IsCoreProfile (k : (Fin m → ℕ) × (Fin m → ℕ)) (z : Strand k → ℂ → ℂ) : Prop :=
  ∃ δ : ℝ, IsSeparating k δ ∧
    (∀ a, ContinuousOn (z a) (closedBall 0 1) ∧ ContDiffOn ℝ ∞ (z a) (ball 0 1)) ∧
    (∀ a, ∀ w ∈ sphere (0 : ℂ) 1, z a w = a.point) ∧
    ∀ a, ∀ w ∈ closedBall (0 : ℂ) 1, ‖z a w - a.point‖ < δ

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- The map `g` of the ball and the maps `η i` of the handles exhibit `(W, o)` as the 2-handlebody
of the link framed by the tube `T`: they are the restrictions to the 0-handle and to the 2-handles
of a homeomorphism with `W` of the trace of the tube, smooth off the rounded corners and
orientation-preserving on the ball.

See more: ren-willis-khovanov-homology-exotic p.18
See more: sullivan-zhang-kirby-belts-categorified p.25
Convention: handle maps with the rules of `Kirby.IsTwoHandlebody`; the framed link is given by the tube, whose parallels are its framing. -/
def IsHandleMaps (o : Manifold.Orientation I W) (T : Knot.Tube L)
    (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W) : Prop :=
  haveI : IsManifold I 1 W := IsManifold.of_le (n := ∞) (by simp)
  ∃ φ, Kirby.IsTwoHandlebodyData o T φ g η

/-- The filling `F` of `W` relative to the link `K` in its boundary is made of **parallel copies of
the cores** of the handles and of the cylinder over `K`: `g` and `η` exhibit `W` as the
2-handlebody of the tube `T`, being the maps of the 0-handle and of the 2-handles, and

* the one ball of `F` is the 0-handle shrunk by some factor `r`;
* its input link `J` is a cable of `T` together with a link `C` off the closed tube, and `K` is the
  image of `C`;
* between this ball and the boundary of the 0-handle the surface is radial: an annulus over each
  component of `J`, so a cylinder from `C` to `K`; this cylinder is a framed product, its framing
  at every radius being the image of that of `C`;
* in the `i`-th handle it is, for every strand of the cable along the `i`-th component, a disc
  `w ↦ η i (w, z w)`, smooth inside, that leaves the rim at the coordinate of the strand and stays
  within a distance of it smaller than half the distance to the others and than the distance to the
  edge of the disc.

With the empty link `K` there are only the parallel cores. The input link determines the numbers of
copies in the cable and the link `C`.  Its framing extends over the annulus and disc of each strand
of the cable, in one way up to homotopy, so there the framing is not prescribed.

See more: ren-willis-khovanov-homology-exotic p.42
See more: sullivan-zhang-kirby-belts-categorified p.25
Convention: ball inside the 0-handle (any `r < 1`); `g`, `η` are handle maps of `T`; the boundary link is drawn off the attaching region; cores `D² × {p}`, bent near the rim as smoothness requires: smooth graphs over the open core in disjoint tubes, so isotopic; framing, orientation extend the input link's. -/
def IsCoreFilling (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W) (T : Knot.Tube L)
    {K : OrientedFramedLink I W} {J : SphereLink} (F : Filling o K fun _ : Fin 1 => J) : Prop :=
  IsHandleMaps o T g η ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1,
    (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p)) ∧
    ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (C : SphereLink) (z : Strand k → ℂ → ℂ),
      (J.tangents = (cable T k).tangents ∪ C.tangents ∧
        J.framing = (cable T k).framing ∪ C.framing ∧ Disjoint C.carrier T.closedTube ∧
        C.IsMappedTo (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g p) K ∧
        ∀ ρ ∈ Set.Icc r 1, tangentMap (𝓡 3) I
          (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
            g (ρ • (p : EuclideanSpace ℝ (Fin 4)))) '' C.framing ⊆ F.surface.normal) ∧
      IsCoreProfile k z ∧
        F.surface.carrier =
          {x | ∃ p ∈ J.carrier, ∃ ρ ∈ Set.Icc r 1,
              x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))} ∪
            {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = η a.1 (w, z a w)}

end Lasagna

end
