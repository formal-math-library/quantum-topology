/-
Coherent orientations of triangle classes and signed counts of rigid holomorphic triangles.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator

/-!
# Signs of holomorphic triangles

The linearised Cauchy–Riemann operators over a class of Whitney triangles have a determinant line
bundle.  A coherent system of orientations for a triple of subsets orients these lines over every
class that represents a `Spin^c` structure, compatibly with splicing of Whitney disks at the three
corners, for systems of orientations of the three pairs.  A rigid triangle has no automorphism: its
linearised operator is invertible and its sign is that of the empty framing.

## Main definitions

* `FarFloer.ContactIndependence.DetLineSign`: the determinant line bundle over a component of
  triangles, by the signs between framings of its operators.
* `FarFloer.ContactIndependence.IsTriangleDetOrientation`: the signs of framings are a coherent
  system for triangles, compatible with three systems for disks.
* `FarFloer.ContactIndependence.TriangleOrientation`: a coherent system for triangles.
* `FarFloer.ContactIndependence.IsTriangleLinearization`: the operator of a representative is
  the linearised equation at its map.
* `FarFloer.ContactIndependence.TriangleOrientation.HasTriangleSign`: the sign of a rigid triangle.
* `FarFloer.ContactIndependence.TriangleOrientation.signedCount`: the signed count of triangles
  in selected classes.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SingularInstanton

noncomputable section

namespace FarFloer.ContactIndependence

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The operator of `r` is, inside the triangle, the derivative at the map of the equation
`∂u/∂s + K ∂u/∂t = 0` times the weight, written in the chart at each point. -/
def IsTriangleLinearization (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    Prop :=
  ∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    r.frame p (triangleOperator r K ξ p) = triangleWeight p •
      (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (1, 0) +
        (show Fin d → ℂ from K (stripPoint p) (r.map p)
          (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (0, 1))) +
        fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K (r.map p) (stripPoint p, e))
            (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p)) (r.frame p (ξ p))
          (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p (0, 1)))

namespace TriangleOrientation

/-- The strip `r'`, moved down to the time `-2 T`, in front of the triangle `r` at the first
corner. -/
def glueIncoming (r' r : StripRep d X) (T : ℝ) : StripRep d X :=
  (fun p => if p.2 ≤ -T then r'.map (p.1, p.2 + 2 * T) else r.map p,
    fun p => if p.2 ≤ -T then r'.frame (p.1, p.2 + 2 * T) else r.frame p,
    fun p => if p.2 ≤ -T then r'.coframe (p.1, p.2 + 2 * T) else r.coframe p,
    fun p => if p.2 ≤ -T then r'.potential (p.1, p.2 + 2 * T) else r.potential p)

/-- The triangle `r` followed at the last corner by the strip `r'`, moved up to the time `2 T`. -/
def glueOutgoing (r r' : StripRep d X) (T : ℝ) : StripRep d X :=
  (fun p => if T ≤ p.2 then r'.map (p.1, p.2 - 2 * T) else r.map p,
    fun p => if T ≤ p.2 then r'.frame (p.1, p.2 - 2 * T) else r.frame p,
    fun p => if T ≤ p.2 then r'.coframe (p.1, p.2 - 2 * T) else r.coframe p,
    fun p => if T ≤ p.2 then r'.potential (p.1, p.2 - 2 * T) else r.potential p)

/-- The coordinates, in a strip that sits at the time `-2 T` of the third end, of the point `p`. -/
def stripPointAtCorner (T : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((cornerCoordinate p).1, (cornerCoordinate p).2 + 2 * T)

/-- The triangle `r` with the strip `r'` at the middle corner, for the path `J` there.  The
potential of `r'` is rewritten in the coordinates of the triangle. -/
def glueCorner (r r' : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (T : ℝ) :
    StripRep d X :=
  (fun p => if (cornerCoordinate p).2 ≤ -T then r'.map (stripPointAtCorner T p) else r.map p,
    fun p => if (cornerCoordinate p).2 ≤ -T then r'.frame (stripPointAtCorner T p) else r.frame p,
    fun p => if (cornerCoordinate p).2 ≤ -T then r'.coframe (stripPointAtCorner T p)
      else r.coframe p,
    fun p =>
      let q := stripPointAtCorner T p
      if (cornerCoordinate p).2 ≤ -T then
        (scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹
          ((r'.coframe q).comp ((J q.1 (r'.map q) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
            (r'.frame q)))).comp (r'.potential q)
      else r.potential p)

/-- The framing `b'` of a strip read on the triangle at the first corner, cut off away from it. -/
def incomingBorder (b' : StripBorder d) (T : ℝ) : StripBorder d :=
  b'.transport (fun f p => Real.smoothTransition (-p.2) • f (p.1, p.2 + 2 * T))
    (stripShift (2 * T))

/-- The framing `b'` of a strip read on the triangle at the last corner, cut off away from it. -/
def outgoingBorder (b' : StripBorder d) (T : ℝ) : StripBorder d :=
  b'.transport (fun f p => Real.smoothTransition p.2 • f (p.1, p.2 - 2 * T))
    (stripShift (-(2 * T)))

/-- The framing `b'` of the strip `r'` read on the triangle at the middle corner: a right-hand
side is rewritten in the coordinates of the triangle, with the weight, and cut off away from the
corner. -/
def cornerBorder (r' : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (b' : StripBorder d) (T : ℝ) : StripBorder d :=
  b'.transport
    (fun f => triangleStrip.indicator fun p =>
      let q := stripPointAtCorner T p
      (Real.smoothTransition (-1 - (cornerCoordinate p).2) * triangleWeight p) •
        scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹
          ((r'.coframe q).comp ((J q.1 (r'.map q) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
            (r'.frame q))) (f q))
    (fun ξ q => ξ (cornerPoint (q.1, q.2 - 2 * T)))

end TriangleOrientation

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The border `b` is a framing of the operator `D_u` of the representative `r` over the component
`ψ` of Whitney triangles, for a family `K` in `𝒦`. -/
def IsFramingOver {Tα Tβ Tγ : Set X} {x y v : X}
    (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)) (ψ : TriangleClass Tα Tβ Tγ x y v)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d) : Prop :=
  K ∈ 𝒦 ∧ IsOverTriangle r K ψ ∧
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d) (triangleForms d)

/-- The *determinant line bundle* `det(D_u)` over the component `ψ` of Whitney triangles, for the
families of almost complex structures in `𝒦`, read in framings of the operators: the framing `b'`
for `r'` and `K'` gives `σ` times the orientation that the framing `b` for `r` and `K` gives.
Framings are carried along deformations of the operators over `ψ`, uniformly up to the three
corners, and from one frame along a map to another. Signs of framings that respect it are the
continuous sections of the orientations of the determinant lines `det (ker D) ⊗ (det (coker D))^*`
of the operators over `ψ`: `FarFloer.ContactIndependence.forall_detLineSign_iff_exists_ray`.

See more: ozsvath-szabo-holomorphic-disks p.66 ; ozsvath-szabo-holomorphic-disks p.26
Convention: the line bundle of the family of operators over the component, up to positive factors, by the signs between framings (stabilisations) of its members instead of a total space; an operator is the linearised equation with any term of order zero; general `𝒦`. Single-valued where systems exist; `𝒦` is meant almost complex. -/
inductive DetLineSign {Tα Tβ Tγ : Set X} {x y v : X}
    (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)) (ψ : TriangleClass Tα Tβ Tγ x y v) :
    EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → StripRep d X → StripBorder d →
      EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → StripRep d X → StripBorder d → ℤˣ → Prop
  /-- Two framings of one operator differ by their relative sign. -/
  | compare (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b b' : StripBorder d)
      (σ : ℤˣ) : IsFramingOver 𝒦 ψ K r b → IsFramingOver 𝒦 ψ K r b' →
      relSign (triangleOperator r K) (triangleSections d) (triangleTargets d) (triangleForms d)
        b b' = σ → DetLineSign 𝒦 ψ K r b K r b' σ
  /-- A deformation of operators over `ψ` carries the one framing to the other. -/
  | deform (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ → StripRep d X)
      (b b' : StripBorder d) (σ : ℤˣ) :
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒦 ∧ IsOverTriangle (r τ) (K τ) ψ) → ContinuousOn K (Icc 0 1) →
      IsContinuousTriangleFamily r K x y v →
      IsFramingOver 𝒦 ψ (K 0) (r 0) b → IsFramingOver 𝒦 ψ (K 1) (r 1) b' →
      TransportSign (fun τ => triangleOperator (r τ) (K τ)) (triangleSections d)
        (triangleTargets d) (triangleForms d) b b' σ →
      DetLineSign 𝒦 ψ (K 0) (r 0) b (K 1) (r 1) b' σ
  /-- One operator is written in two frames along its map, and a framing of it in both. -/
  | reframe (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (b : StripBorder d) :
      IsFramingOver 𝒦 ψ K r b →
      IsFramingOver 𝒦 ψ K r' (b.transport (r.reframe r' 0) (r'.reframe r 0)) →
      (∀ p ∈ triangleStrip, r'.map p = r.map p) →
      (∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        triangleOperator r' K (r.reframe r' 0 ξ) p =
          r.reframe r' 0 (triangleOperator r K ξ) p) →
      DetLineSign 𝒦 ψ K r b K r' (b.transport (r.reframe r' 0) (r'.reframe r 0)) 1
  /-- Signs multiply. -/
  | trans (K K' K'' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' r'' : StripRep d X)
      (b b' b'' : StripBorder d) (σ σ' : ℤˣ) : DetLineSign 𝒦 ψ K r b K' r' b' σ →
      DetLineSign 𝒦 ψ K' r' b' K'' r'' b'' σ' → DetLineSign 𝒦 ψ K r b K'' r'' b'' (σ * σ')

open TriangleOrientation in
/-- The signs `sgn` are a *coherent system of orientations* of the triangles that represent a
`Spin^c` structure, compatible with coherent systems `oab`, `obc`, `oac` for the three pairs of
`Tα`, `Tβ`, `Tγ`: over each class `ψ` of Whitney triangles in `s` they are a section of the
determinant line bundle `det(D_u)`, given by the signs of its framings, and disks spliced at the
corners multiply them.  By `FarFloer.ContactIndependence.forall_detLineSign_iff_exists_ray` such a
section is a continuous family of orientations of the determinant lines of the operators.  Such
systems are the coherent orientations of the determinant lines of the operators over the classes of
Whitney triangles: `FarFloer.ContactIndependence.TriangleSection.isCoherent_iff_exists`.

Convention: read literally, the signs on pp. 66 and 69 differ at disks of odd index; here they follow p. 69 (`φ ∗ ψ`, natural differential of the tensor product): disks into x and y come before the triangle, those out of w after, and φ₂ passes x with (-1)^(|x| μ(φ₂)), |x| some degree mod 2 that disks change by μ. 

The `Spin^c` structure is given as the set `s` of the classes that represent it, and the set `𝒦` is
meant to consist of families of almost complex structures.  A disk comes before the triangle at the
first two corners and after it at the last.  At the middle corner it also passes the first corner
`x`, which has a degree modulo two, as in the differential of a tensor product.

See more: ozsvath-szabo-holomorphic-disks p.66 ; ozsvath-szabo-holomorphic-disks p.69 -/
structure IsTriangleDetOrientation {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {Tα Tβ Tγ : Set X} (oab : CoherentOrientation 𝒥ab Tα Tβ)
    (obc : CoherentOrientation 𝒥bc Tβ Tγ) (oac : CoherentOrientation 𝒥ac Tα Tγ)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X))
    (s : ∀ ⦃x y v : X⦄, TriangleClass Tα Tβ Tγ x y v → Prop)
    (sgn : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
      TriangleClass Tα Tβ Tγ (x : X) y v → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X →
        StripRep d X → StripBorder d → ℤ) : Prop where
  /-- A framing has a sign `1` or `-1`. -/
  eq_one_or : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b, s ψ → IsFramingOver 𝒦 ψ K r b →
      sgn ψ K r b = 1 ∨ sgn ψ K r b = -1
  /-- Over each class the signs are a section of the determinant line bundle. -/
  eq_mul : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b K' r' b' σ, s ψ →
    DetLineSign 𝒦 ψ K r b K' r' b' σ → sgn ψ K' r' b' = σ * sgn ψ K r b
  /-- A disk spliced at the first corner multiplies the orientation. -/
  glue_incoming : ∀ ⦃x' x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (φ : WhitneyClass Tα Tβ (x' : X) x) (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
    K (r' r : StripRep d X) (b' b : StripBorder d) R, s ψ → Jab ∈ 𝒥ab → r'.IsOver φ →
    r'.IsStaticBeyond R →
    b'.IsFraming (r'.operator Jab) (stripSections d) (stripTargets d) (stripForms d) →
    IsFramingOver 𝒦 ψ K r b → IsTriangleStatic r K Jab Jbc Jac R →
    (∀ t ∈ Icc (0 : ℝ) 1, r'.frame (t, R) = r.frame (t, -R)) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x' : X) y v, s χ →
        IsOverTriangle (glueIncoming r' r T) K χ →
          sgn χ K (glueIncoming r' r T) ((incomingBorder b' T).append b) =
            StripRep.gluingSign b' b (sgn ψ K r b * oab.sign φ Jab r' b')
  /-- A disk spliced at the last corner multiplies the orientation. -/
  glue_outgoing : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v v' : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tα Tγ (v : X) v')
    K (r r' : StripRep d X) (b b' : StripBorder d) R, s ψ → Jac ∈ 𝒥ac → r'.IsOver φ →
    r'.IsStaticBeyond R →
    b'.IsFraming (r'.operator Jac) (stripSections d) (stripTargets d) (stripForms d) →
    IsFramingOver 𝒦 ψ K r b → IsTriangleStatic r K Jab Jbc Jac R →
    (∀ t ∈ Icc (0 : ℝ) 1, r.frame (t, R) = r'.frame (t, -R)) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y v', s χ →
        IsOverTriangle (glueOutgoing r r' T) K χ →
          sgn χ K (glueOutgoing r r' T) (b.append (outgoingBorder b' T)) =
            StripRep.gluingSign b b' (sgn ψ K r b * oac.sign φ Jac r' b')
  /-- For some degree of the first corners, a disk spliced at the middle corner multiplies the
  orientation and passes the first corner. -/
  exists_degree : ∃ degree : ↥(Tα ∩ Tβ) → ZMod 2,
    (∀ ⦃x' x : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x' : X) x) (r' : StripRep d X)
      (b' : StripBorder d), r'.IsOver φ →
      b'.IsFraming (r'.operator Jab) (stripSections d) (stripTargets d) (stripForms d) →
        degree x' = degree x + (b'.m + b'.n : ℕ)) ∧
    ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y' y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tβ Tγ (y' : X) y)
      K (r r' : StripRep d X) (b b' : StripBorder d) R, s ψ → Jbc ∈ 𝒥bc → r'.IsOver φ →
      r'.IsStaticBeyond R →
      b'.IsFraming (r'.operator Jbc) (stripSections d) (stripTargets d) (stripForms d) →
      IsFramingOver 𝒦 ψ K r b → IsTriangleStatic r K Jab Jbc Jac R →
      (∀ t ∈ Icc (0 : ℝ) 1, r'.frame (t, R) = (cornerRep r K).frame (t, -R)) →
        ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y' v, s χ →
          IsOverTriangle (glueCorner r r' Jbc T) K χ →
            sgn χ K (glueCorner r r' Jbc T) ((cornerBorder r' Jbc b' T).append b) =
              (-1) ^ ((degree x).val * (b'.m + b'.n)) *
                StripRep.gluingSign b' b (sgn ψ K r b * obc.sign φ Jbc r' b')

open TriangleOrientation in
/-- A *coherent system of orientations of triangles*, compatible with coherent systems `oab`,
`obc`, `oac` for the three pairs of `Tα`, `Tβ`, `Tγ`, for the families of structures in `𝒦` with
the paths `Jab`, `Jbc`, `Jac` at the vertices: the signs of the framings of all operators over the
classes of Whitney triangles in `s`.  For the classes that represent one `Spin^c` structure it is a
system for this structure; by default `s` holds all classes, in all structures at once.  Such signs
are orientations of the determinant lines of the operators, continuous along families
(`FarFloer.ContactIndependence.forall_detLineSign_iff_exists_ray`).  These systems are the coherent
orientations of the determinant lines of the operators over the classes of Whitney triangles:
`FarFloer.ContactIndependence.TriangleSection.isCoherent_iff_exists_triangleOrientation`.  Three
families of smooth circles that cross pairwise and have no common point have such systems:
`FloerTheory.TriangleSystems.exists_systems`.

Convention: the sections as signs of framings, with the laws and the signs of splicing of `IsTriangleDetOrientation`; by default all `Spin^c` structures at once; `G`, by default empty, is a set of first corners that are to have even degree. `s` is the set of classes that represent the `Spin^c` structure. 

The first corners in `G`, by default none, are even: a disk at the middle corner passes them without
a sign.  Where a fixed cycle sits in the first corner, its terms are put in `G`; with `G` empty the
system is any coherent one.

See more: ozsvath-szabo-holomorphic-disks p.66 ; ozsvath-szabo-holomorphic-disks p.69 -/
structure TriangleOrientation {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {Tα Tβ Tγ : Set X} (oab : CoherentOrientation 𝒥ab Tα Tβ)
    (obc : CoherentOrientation 𝒥bc Tβ Tγ) (oac : CoherentOrientation 𝒥ac Tα Tγ)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)) (G : Set ↥(Tα ∩ Tβ) := ∅)
    (s : ∀ ⦃x y v : X⦄, TriangleClass Tα Tβ Tγ x y v → Prop := fun _ _ _ _ => True) where
  /-- The sign of a framing of the operator of a representative over a class. -/
  sign : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
    TriangleClass Tα Tβ Tγ (x : X) y v → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X →
      StripRep d X → StripBorder d → ℤ
  /-- The signs are a coherent system of orientations. -/
  isCoherent : IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sign
  /-- A disk spliced at the middle corner passes a first corner in `G` without a sign. -/
  glue_corner : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y' y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tβ Tγ (y' : X) y)
    K (r r' : StripRep d X) (b b' : StripBorder d) R, x ∈ G → s ψ → Jbc ∈ 𝒥bc → r'.IsOver φ →
    r'.IsStaticBeyond R →
    b'.IsFraming (r'.operator Jbc) (stripSections d) (stripTargets d) (stripForms d) →
    IsFramingOver 𝒦 ψ K r b → IsTriangleStatic r K Jab Jbc Jac R →
    (∀ t ∈ Icc (0 : ℝ) 1, r'.frame (t, R) = (cornerRep r K).frame (t, -R)) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y' v, s χ →
        IsOverTriangle (glueCorner r r' Jbc T) K χ →
          sign χ K (glueCorner r r' Jbc T) ((cornerBorder r' Jbc b' T).append b) =
            StripRep.gluingSign b' b (sign ψ K r b * obc.sign φ Jbc r' b')

namespace TriangleOrientation

variable {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ Tγ : Set X} {oab : CoherentOrientation 𝒥ab Tα Tβ}
  {obc : CoherentOrientation 𝒥bc Tβ Tγ} {oac : CoherentOrientation 𝒥ac Tα Tγ}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)

/-- The rigid holomorphic triangle `u` of the class `ψ`, for a family `K` in `𝒦`, has the *sign*
`ε`: for a frame along it the linearised operator is invertible, that is the border with no
unknown and no equation is a framing, and `ε` is the sign that `o` gives to this framing.  So `ε`
compares the orientation that `o` gives to the determinant line of the operator with the canonical
one of an isomorphism:
`FarFloer.ContactIndependence.TriangleOrientation.exists_ray_hasTriangleSign_iff`.

See more: ozsvath-szabo-holomorphic-disks p.66 ; ozsvath-szabo-holomorphic-disks p.68
Convention: the point of a moduli space of dimension zero counts with the sign of its orientation against the canonical one of a zero determinant line; independence of the frame is that of the system. -/
def HasTriangleSign {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℤ) : Prop :=
  K ∈ 𝒦 ∧ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ ∧
  ∃ (r : StripRep d X) (b : StripBorder d), IsOverTriangle r K ψ ∧
    (∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p)) ∧
    IsTriangleLinearization r K ∧ b.m = 0 ∧ b.n = 0 ∧
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) ∧
    o.sign ψ K r b = ε

open Classical in
/-- The sign of a triangle; zero if it has none. -/
def triangleSign {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : ℤ :=
  if o.HasTriangleSign K ψ u 1 then 1 else if o.HasTriangleSign K ψ u (-1) then -1 else 0

open Classical in
/-- The *signed number of holomorphic triangles* connecting `x`, `y`, `v` in the classes that
satisfy `P`: the sum of `#M(ψ)` over these classes.  For a regular family on an admissible
multi-diagram this is, modulo two, the count of triangles without signs
(`FurtherProofs.OpenBook.cast_levelCount`).  For the classes of a `Spin^c` structure with Maslov
index zero and multiplicity `n` at the basepoint it is the coefficient of `[v, i + j - n]` in the
value of the map of the structure on `[x, i] ⊗ [y, j]`.

See more: ozsvath-szabo-holomorphic-disks p.68
Convention: meant for classes of index zero, an admissible triple and a generic family; an infinite sum is zero and a triangle without a sign counts zero. The coefficient in (21) of one w, not the map: `P` picks the ψ with s_z(ψ) = s, μ(ψ) = 0 and the wanted n_z(ψ). -/
def signedCount (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (x : ↥(Tα ∩ Tβ)) (y : ↥(Tβ ∩ Tγ))
    (v : ↥(Tα ∩ Tγ)) (P : TriangleClass Tα Tβ Tγ (x : X) y v → Prop) : ℤ :=
  ∑ᶠ ψ : TriangleClass Tα Tβ Tγ (x : X) y v,
    if P ψ then ∑ᶠ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ, o.triangleSign K ψ u else 0

end TriangleOrientation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus a ∩ torus b)}

/-- The signed number of triangles connecting `x`, `y`, `v` in classes of Maslov index zero and
multiplicity `n` at `z`: the lift to the integers of `FloerAnalysis.triangleLevelCount`. -/
def TriangleOrientation.levelCount (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (z : S)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) (n : ℤ) : ℤ :=
  o.signedCount K x y v fun ψ =>
    (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ ∀ m, IsTriangleMultiplicity z ψ m ↔ m = n

end FarFloer.ContactIndependence
