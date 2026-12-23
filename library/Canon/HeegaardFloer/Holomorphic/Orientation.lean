/-
Coherent systems of orientations and signed counts of rigid holomorphic disks.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Coherent orientations

An orientation of the determinant line of a Cauchy-Riemann operator is given by saying which of
its framings are positive.  A coherent system of orientations does so for every class of Whitney
disks and every operator over it, compatibly with deformations, with gluing and with sums with
spheres, whose operators are complex linear and so canonically oriented.  A rigid disk modulo
translation then has a sign, the orientation of its linearised operator compared with the
direction of translation, and the disks of Maslov index one are counted with these signs.

Deformations are continuous uniformly up to the two ends, so that they are paths of Fredholm
operators.  Placing the framings of two glued disks one after the other changes the sign by the
parity of the number of unknowns of the first times the index of the second, as the identification
`det D ⊗ det D' = det (D ⊕ D')` of graded lines does; only so is gluing compatible with adding an
unknown and an equation to the first framing.

A representative `r'` is the sum of `r` with a sphere when inside a disc in the interior of the
strip its map is, up to homotopy relative to the rest, that of `r` with the sphere attached at the
centre.  The identification of determinant lines that this gives is written by a map `M` of the
bundles along the two maps: it is complex linear, is the identity of tangent spaces outside the
disc, has simple zeros at finitely many points of the disc and carries one operator to the other.
The determinant line of `r'` is then that of `r` times the complex lines that are the cokernels of
`M` at those points, the part of the operator of the sphere.

## Main definitions

* `HeegaardFloer.StripRep.IsSphereSum`: a representative is another with a sphere spliced in.
* `HeegaardFloer.CoherentOrientation 𝒥 Tα Tβ`: a coherent system of orientations for the paths
  of almost complex structures in `𝒥`.
* `HeegaardFloer.CoherentOrientation.HasDiskSign`: the sign of a rigid disk modulo translation.
* `HeegaardFloer.CoherentOrientation.signedHomology`: the homology over `ℤ` of the complex of a
  set of generators with the signed count of disks as differential.
-/

open scoped Manifold ContDiff
open Set SingularInstanton

noncomputable section

namespace HeegaardFloer

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

namespace StripRep

/-- The distance of the point `q` of the strip from `c`, read in the plane of `s + i t`. -/
def distFrom (c q : ℝ × ℝ) : ℝ :=
  ‖Complex.equivRealProd.symm q - Complex.equivRealProd.symm c‖

/-- The map `u` with the sphere `S` attached at `c`: outside the disc of radius `ρ` about `c` it
is `u`; on the outer half of the disc it is `u` squeezed radially; the inner half is sent, with
its orientation, onto the sphere, its boundary to the point at infinity. -/
def attachSphere (u : ℝ × ℝ → X) (S : OnePoint ℂ → X) (c : ℝ × ℝ) (ρ : ℝ) (q : ℝ × ℝ) : X :=
  let z : ℂ := Complex.equivRealProd.symm q - Complex.equivRealProd.symm c
  if ρ ≤ ‖z‖ then u q
  else if ρ / 2 ≤ ‖z‖ then u (c + (2 - ρ / ‖z‖) • (q - c))
  else S ((z / ((ρ / 2 - ‖z‖ : ℝ) : ℂ) : ℂ) : OnePoint ℂ)

/-- The map `u'` is `u` with the sphere `S` spliced in at `c`: the closed disc of radius `ρ` about
`c` lies in the interior of the strip, the point at infinity of the sphere goes to `u c`, and `u'`
is homotopic to `u` with `S` attached, by a homotopy that is `u` outside the open disc. -/
def IsSpliced (u u' : ℝ × ℝ → X) (S : C(OnePoint ℂ, X)) (c : ℝ × ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (∀ q, distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ) ∧
    S OnePoint.infty = u c ∧
    ∃ H : ℝ → ℝ × ℝ → X, ContinuousOn (fun a : ℝ × ℝ × ℝ => H a.1 a.2) (Icc 0 1 ×ˢ strip) ∧
      ∀ q ∈ strip, H 0 q = attachSphere u S c ρ q ∧ H 1 q = u' q ∧
        (ρ ≤ distFrom c q → ∀ τ ∈ Icc (0 : ℝ) 1, H τ q = u q)

/-- The frame of the representative is smooth and invertible on the strip. -/
def IsFramed (r : StripRep d X) : Prop :=
  (∀ q ∈ strip, (r.frame q).comp (r.coframe q) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe q).comp (r.frame q) = ContinuousLinearMap.id ℝ _) ∧
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (strip ×ˢ univ)

/-- The representative `r'` is the sum `r ∗ S` of `r` with a sphere `S` for the almost complex
structures `J`: in a disc in the interior of the strip its map is that of `r` with `S` spliced
in, both having smooth frames.  Every splicing is such a sum, read forwards or backwards, for
suitable potentials of the operators (`HeegaardFloer.SphereSplicing.exists_isSphereSum`), and the
orientation that `StripRep.sphereSumBorder` carries over is that of the splicing, the sphere having
its complex orientation (`HeegaardFloer.SphereSplicing.exists_areSpheresApart_of_isSpliced`).  The
map `M`, from coordinates in the frame of `r` to those in the frame of `r'`, exhibits the sum on the
operators: it is complex linear, is the identity of tangent spaces outside the disc, is invertible
except at simple zeros `p k`, positively oriented, in the disc, where `v k` is a complex coordinate
on its cokernel, and it carries the operator of `r` to that of `r'`.

See more: ozsvath-szabo-holomorphic-disks p.29
Convention: the sphere's operator is read linearly, by `M`, the identity outside the disc between smooth frames: its simple zeros number the sphere's first Chern number, so the spheres, or sums of spheres, here have c₁ ≥ 0; one with c₁ < 0 is the same relation read backwards. -/
structure IsSphereSum [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {n : ℕ}
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X)
    (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
    (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) : Prop where
  /-- The structures are almost complex. -/
  almostComplex : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (w : Fin d → ℂ),
    (show Fin d → ℂ from J s x (J s x w)) = -w
  /-- Both frames are smooth and invertible. -/
  isFramed : r.IsFramed ∧ r'.IsFramed
  /-- A sphere is spliced in inside a disc, which contains the points; outside it the maps agree
  and `M` changes the frame. -/
  exists_sphere : ∃ (S : C(OnePoint ℂ, X)) (c : ℝ × ℝ) (ρ : ℝ), IsSpliced r.map r'.map S c ρ ∧
    (∀ k, distFrom c (p k) < ρ) ∧
    ∀ q ∈ strip, ρ ≤ distFrom c q →
      r'.map q = r.map q ∧ M q = (r'.coframe q).comp (r.frame q)
  /-- The points are distinct. -/
  injective : Function.Injective p
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ M strip
  /-- The map is complex linear. -/
  map_complexStructure : ∀ q ∈ strip, ∀ w,
    M q (r.coframe q (J q.1 (r.map q) (r.frame q w))) =
      r'.coframe q (J q.1 (r'.map q) (r'.frame q (M q w)))
  /-- It is invertible off the points. -/
  bijective : ∀ q ∈ strip, q ∉ range p → Function.Bijective (M q)
  /-- At each point the cokernel is a line, with the coordinate `v k`. -/
  surjective : ∀ k, Function.Surjective (v k)
  /-- The coordinate vanishes exactly on the image of `M`. -/
  eq_zero_iff : ∀ k w, v k w = 0 ↔ w ∈ range (M (p k))
  /-- The zero at each point is simple, and positive: in the coordinate the derivative on the
  kernel is not zero and is complex linear in `s + i t`. -/
  simpleZero : ∀ k, ∃ w, M (p k) w = 0 ∧ v k (fderivWithin ℝ M strip (p k) (1, 0) w) ≠ 0 ∧
    v k (fderivWithin ℝ M strip (p k) (0, 1) w) =
      Complex.I * v k (fderivWithin ℝ M strip (p k) (1, 0) w)
  /-- The coordinate is complex linear for the almost complex structure. -/
  apply_complexStructure : ∀ k w,
    v k (r'.coframe (p k) (J (p k).1 (r'.map (p k)) (r'.frame (p k) w))) = Complex.I * v k w
  /-- The map carries the one operator to the other. -/
  operator_comp : ∀ ξ ∈ stripSections d,
    r'.operator J (fun q => M q (ξ q)) = fun q => M q (r.operator J ξ q)

/-- The border of the sum with spheres: the vectors of `b` carried by `M`, its equations written
as `Q`, and for each point the real and the imaginary part of the coordinate on the cokernel
there. -/
def sphereSumBorder {n : ℕ} (b : StripBorder d) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ) (p : Fin n → ℝ × ℝ)
    (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) : StripBorder d :=
  Border.append (⟨b.m, b.n, fun j q => M q (b.ψ j q), Q, b.M⟩ : StripBorder d)
    (Border.ofComplex id 0 n Fin.elim0 (fun ξ k => v k (ξ (p k))) 0)

/-- At the end `σ` the representatives `r τ`, `0 ≤ τ ≤ 1`, settle down uniformly in `τ`: their late
maps stay in the chart at `z`, and late values of the map, of the frame and of the potential, read
there, are uniformly close.  For representatives over a class the limit of the maps is then `z`. -/
def HasUniformEnd (r : ℝ → StripRep d X) (z : X) (σ : ℤˣ) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
    R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
      (r τ).map (s, t) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
      ‖extChartAt 𝓘(ℝ, Fin d → ℂ) z ((r τ).map (s, t)) -
          extChartAt 𝓘(ℝ, Fin d → ℂ) z ((r τ).map (s, t'))‖ < ε ∧
      ‖(r τ).frameInChart z (s, t) - (r τ).frameInChart z (s, t')‖ < ε ∧
      ‖(r τ).potential (s, t) - (r τ).potential (s, t')‖ < ε

/-- The representatives `r τ`, `0 ≤ τ ≤ 1`, of disks from `x` to `y` vary continuously, uniformly
up to the two ends: their maps, frames and potentials are continuous in all variables and converge
at the ends uniformly in `τ`.  Their operators then form a norm continuous path. -/
def IsContinuousFamily (r : ℝ → StripRep d X) (x y : X) : Prop :=
  ContinuousOn (fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) =>
      (⟨(r a.1).map a.2.1, (r a.1).frame a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
    (Icc 0 1 ×ˢ (strip ×ˢ univ)) ∧
  ContinuousOn (fun a : ℝ × ℝ × ℝ => (r a.1).potential a.2) (Icc 0 1 ×ˢ strip) ∧
  HasUniformEnd r x (-1) ∧ HasUniformEnd r y 1

/-- The orientation `z = o ∧ o'` of a glued operator read in the framing made of `b` followed by
`b'`: the unknowns of `b` pass the kernel and the cokernel of the second operator, so `z` is
multiplied by `(-1) ^ (m (m' + n'))`.  In dimension zero all indices vanish and nothing changes. -/
@[simp]
def gluingSign (b b' : StripBorder d) (z : ℤ) : ℤ :=
  if d = 0 then z else (-1) ^ (b.m * (b'.m + b'.n)) * z

/-- The representative lies over the class `φ`, and at both ends its frame, in the chart there,
tends exponentially with all derivatives to a smooth function of `s`. -/
def IsSmoothlyOver {Tα Tβ : Set X} {x y : X} (r : StripRep d X) (φ : WhitneyClass Tα Tβ x y) :
    Prop :=
  r.IsOver φ ∧ ∀ (z : X) (σ : ℤˣ), r.HasEnd z σ →
    ∃ l, ContDiffOn ℝ ∞ l (Icc 0 1) ∧ ConvergesAtEnd (r.frameInChart z) l σ

/-- The section `v` is the velocity `∂u/∂t` of the map in the frame of `r`, and the operator kills
it: it is the element of the kernel given by translations. -/
def IsTranslationVelocity (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (v : ℝ × ℝ → Fin d → ℂ) : Prop :=
  (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), r.frame p (v p) =
      fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p (0, 1)) ∧
    r.operator J v = 0

end StripRep

/-- A *coherent system of orientations* for the subsets `Tα`, `Tβ` of `X` and the paths of almost
complex structures in `𝒥`: for all intersection points `x`, `y`, every class of Whitney disks from
`x` to `y` and every Cauchy-Riemann operator over it, a sign for each framing of the operator, which
is the choice of an orientation of its determinant line.  For a Heegaard diagram these are the
source's choices of continuous orientations of the determinant lines over all classes, compatible
with gluing and spheres: `HeegaardFloer.LineSection.isCoherent_iff_exists`,
`HeegaardFloer.AnalyticDiagram.isCoherent_iff_exists`.  The rule for sums with spheres is the
source's rule for spheres spliced into disks
(`HeegaardFloer.AnalyticDiagram.isCoherent_iff_isKeptBySplicing`).

Convention: general `X`, `Tα`, `Tβ`, `𝒥`, all Spin^c at once; framing signs record a section; gluing puts the first disk's unknowns and equations first, with sign (-1)^(its unknowns · second's index); a sphere of c₁ ≥ 0 reads `det r' = det r ⊗` complex cokernels of an intertwining map, c₁ < 0 backwards. 

Two framings of one operator have signs in the ratio of their relative sign; the orientation is
continuous along deformations of the operator, uniformly up to the ends, and depends neither on the
frame in which it is written nor on the origin of time; and gluing multiplies it, with the sign of
reordering (`StripRep.gluingSign`) when the unknowns and equations of the first disk are written
first; and splicing in spheres changes it by their complex orientation, the complex equations coming
last.

See more: ozsvath-szabo-holomorphic-disks p.29 ; juhasz-holomorphic-discs-sutured p.17 -/
structure CoherentOrientation
    (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (Tα Tβ : Set X) where
  /-- The sign of a framing of the operator of a representative over a class. -/
  sign : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄, WhitneyClass Tα Tβ (x : X) y →
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → StripRep d X → StripBorder d → ℤ
  /-- A framing has a sign `1` or `-1`. -/
  sign_eq_one_or : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d),
    J ∈ 𝒥 → r.IsOver φ →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      sign φ J r b = 1 ∨ sign φ J r b = -1
  /-- Two framings of one operator differ by their relative sign. -/
  sign_mul_relSign : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b b' : StripBorder d),
    J ∈ 𝒥 → r.IsOver φ →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
    b'.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      sign φ J r b' = sign φ J r b *
        relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d) b b'
  /-- Along a deformation of the operator the signs change by the transport sign. -/
  sign_transport : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ → StripRep d X)
    (b b' : StripBorder d) (σ : ℤ),
    (∀ τ ∈ Icc (0 : ℝ) 1, J τ ∈ 𝒥 ∧ (r τ).IsOver φ) →
    ContinuousOn J (Icc 0 1) →
    StripRep.IsContinuousFamily r (x : X) y →
    b.IsFraming ((r 0).operator (J 0)) (stripSections d) (stripTargets d) (stripForms d) →
    b'.IsFraming ((r 1).operator (J 1)) (stripSections d) (stripTargets d) (stripForms d) →
    TransportSign (fun τ => (r τ).operator (J τ)) (stripSections d) (stripTargets d)
        (stripForms d) b b' σ →
      sign φ (J 1) (r 1) b' = σ * sign φ (J 0) (r 0) b
  /-- The orientation depends neither on the frame nor on the origin of time: `q` is a second
  representative and the time by which its map is moved. -/
  sign_reframe : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (q : StripRep d X × ℝ)
    (b : StripBorder d),
    J ∈ 𝒥 → r.IsOver φ → q.1.IsOver φ →
    (∀ p ∈ strip, q.1.map p = r.map (p.1, p.2 - q.2)) →
    (∀ ξ ∈ stripSections d, ∀ p ∈ strip,
      q.1.operator J (r.reframe q.1 q.2 ξ) p = r.reframe q.1 q.2 (r.operator J ξ) p) →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      sign φ J q.1 (b.transport (r.reframe q.1 q.2) (q.1.reframe r (-q.2))) = sign φ J r b
  /-- Gluing multiplies the orientations. -/
  sign_glue : ∀ ⦃x y z : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (φ' : WhitneyClass Tα Tβ (y : X) z) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (r r' : StripRep d X) (b b' : StripBorder d) (R : ℝ),
    J ∈ 𝒥 → r.IsOver φ → r'.IsOver φ' → r.IsStaticBeyond R → r'.IsStaticBeyond R →
    (∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
    b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ ψ : WhitneyClass Tα Tβ (x : X) z, (r.glue r' T).IsOver ψ →
        sign ψ J (r.glue r' T)
            ((b.transport (stripShift (-T)) (stripShift T)).append
              (b'.transport (stripShift T) (stripShift (-T)))) =
          StripRep.gluingSign b b' (sign φ J r b * sign φ' J r' b')
  /-- A sum with spheres keeps the orientation, spheres being oriented by the complex structure. -/
  sign_sphereSum : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ φ' : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (b : StripBorder d) (n : ℕ)
    (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
    (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ),
    J ∈ 𝒥 → r.IsOver φ → r'.IsOver φ' → r.IsSphereSum J r' M p v →
    (∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = b.Q ξ) →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
    (StripRep.sphereSumBorder b M Q p v).IsFraming (r'.operator J) (stripSections d)
        (stripTargets d) (stripForms d) →
      sign φ' J r' (StripRep.sphereSumBorder b M Q p v) = sign φ J r b

namespace CoherentOrientation

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
  (o : CoherentOrientation 𝒥 Tα Tβ)

/-- Every equation of the border `b` is positive on the section `v`. -/
def IsPositiveOn (b : StripBorder d) (v : ℝ × ℝ → Fin d → ℂ) : Prop :=
  ∀ i, 0 < b.Q v i

/-- The orbit `O` of rigid `J`-holomorphic disks in the class `φ`, a point of the unparametrised
moduli space of a path `J` in `𝒥`, has the sign `ε`: for a disk `u` of the orbit and a frame along
it, the linearised operator has a framing with no unknown and one equation that is positive on
the velocity `∂u/∂t` of translation, which spans the kernel, and `ε` is the sign that `o` gives to
this framing.  It is the same for every disk of the orbit, frame and framing.  A disk has at most
one sign, whatever is chosen (`FloerAnalysis.Orientation.hasDiskSign_unique`), and every rigid disk
has one (`FloerAnalysis.Orientation.existsUnique_hasDiskSign`).  So `ε` compares the orientation
that `o` gives to the determinant line with that of the velocity of translation, a generator of the
line: `HeegaardFloer.LineSection.IsOf.hasDiskSign_iff`.

See more: ozsvath-szabo-holomorphic-disks p.29 ; juhasz-holomorphic-discs-sutured p.17
Convention: the quotient by translation is oriented by the kernel followed by the direction t ↦ t + c, so a disk counts 1 when o orients its kernel along ∂u/∂t; the frame has smooth limits at the ends, as the frames along smooth tori do. -/
def HasDiskSign {x y : ↥(Tα ∩ Tβ)} (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (φ : WhitneyClass Tα Tβ (x : X) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℤ) :
    Prop :=
  J ∈ 𝒥 ∧ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ ∧
  ∃ u ∈ O, ∃ (r : StripRep d X) (b : StripBorder d), r.IsSmoothlyOver φ ∧
    (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧ r.IsLinearization J ∧
    b.m = 0 ∧ b.n = 1 ∧
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
    (∃ v ∈ stripSections d, r.IsTranslationVelocity J v ∧ IsPositiveOn b v) ∧
    o.sign φ J r b = ε

open Classical in
/-- The sign of an orbit of disks; zero if it has none. -/
def diskSign {x y : ↥(Tα ∩ Tβ)} (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (φ : WhitneyClass Tα Tβ (x : X) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) : ℤ :=
  if o.HasDiskSign J φ O 1 then 1 else if o.HasDiskSign J φ O (-1) then -1 else 0

open Classical in
/-- The signed number of rigid disks from `x` to `y` in the classes that satisfy `P`. -/
def signedCount (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : ↥(Tα ∩ Tβ))
    (P : WhitneyClass Tα Tβ (x : X) y → Prop) : ℤ :=
  ∑ᶠ φ : WhitneyClass Tα Tβ (x : X) y,
    if P φ then
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ, o.diskSign J φ O
    else 0

/-- The differential on the free abelian group of the generators in `G`: a generator goes to the
sum of the generators `y` in `G` weighted by the signed number of rigid disks from it to `y` in
the classes that satisfy `P`. -/
def signedDifferential (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) (G : Set ↥(Tα ∩ Tβ)) :
    (↥G →₀ ℤ) →ₗ[ℤ] (↥G →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x : ↥G =>
    ∑ᶠ y : ↥G, Finsupp.single y (o.signedCount J x y (P x y))

/-- The homology of the signed complex on the generators in `G`: the cycles modulo those
boundaries that are cycles, which are all boundaries when the square of the differential is
zero. -/
def signedHomology (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) (G : Set ↥(Tα ∩ Tβ)) :
    ModuleCat ℤ :=
  ModuleCat.of ℤ (↥(LinearMap.ker (o.signedDifferential J P G)) ⧸
    (LinearMap.range (o.signedDifferential J P G)).submoduleOf
      (LinearMap.ker (o.signedDifferential J P G)))

end CoherentOrientation

end HeegaardFloer
