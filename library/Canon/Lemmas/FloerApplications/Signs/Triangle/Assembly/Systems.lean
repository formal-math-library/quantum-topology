/-
Systems of orientations of triangles of a framed triple from the transported signs.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Transported
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FramedTriple
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Degree
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Class

/-!
# Systems of orientations of triangles

The frames of a framed triple orient the disks of the three pairs on all tamed paths and the
triangles of all tamed families, both by transport to the complex structure.  The degree of a
first corner is the parity of its angles, which changes along a disk by the index.  If the
transported signs of triangles multiply under the three splicings, these make a coherent system of
orientations of triangles for all tamed paths at the vertices.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Definition 8.6 and Lemma 8.7.

## Main definitions

* `FarFloer.Signs.HasTriangleGlueLaws`: the three laws of splicing for transported signs.

## Main results

* `FarFloer.Signs.isTriangleDegree_endParity`: the degree of a framed triple.
* `FarFloer.Signs.nonempty_triangleOrientation`: the system of a framed triple.
* `FarFloer.Signs.exists_systems_triangleOrientation`: systems for three families of circles.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (IsTamedPath IsSignSystem orientationSign)
open FarFloer.ContactIndependence
open FarFloer.ContactIndependence.TriangleOrientation (incomingBorder outgoingBorder cornerBorder
  glueIncoming glueOutgoing glueCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

section Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}

/-- At tamed paths and tamed families the transported signs of triangles multiply, for the
transported signs of disks, when a disk is spliced at each of the three corners; one at the middle
corner passes the first with the parity of its angles. -/
structure HasTriangleGlueLaws (s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d)
    (sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d)
    (F : FramedTriple (d := d) Tα Tβ Tγ) : Prop where
  /-- At the first corner. -/
  incoming : ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) ⦃x' x : ↥(Tα ∩ Tβ)⦄
      ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (φ : WhitneyClass Tα Tβ (x' : X) x) (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
      (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r' r : StripRep d X) (b' b : StripBorder d)
      (R : ℝ),
    IsTamedPath Tα Tβ Jab → IsTamedTriangleFamily Tα Tβ Tγ K → r'.IsOver φ →
    IsOverTriangle r K ψ → r'.IsStaticBeyond R → IsTriangleStatic r K Jab Jbc Jac R →
    (∀ u ∈ Icc (0 : ℝ) 1, r'.frame (u, R) = r.frame (u, -R)) →
    b'.IsFraming (r'.operator Jab) (stripSections d) (stripTargets d) (stripForms d) →
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x' : X) y v,
        IsOverTriangle (glueIncoming r' r T) K χ →
          triangleOrientationSign sgn F x' y v K (glueIncoming r' r T)
              ((incomingBorder b' T).append b) =
            StripRep.gluingSign b' b (orientationSign s F.ab (x' : X) x Jab r' b' *
              triangleOrientationSign sgn F x y v K r b)
  /-- At the last corner. -/
  outgoing : ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) ⦃x : ↥(Tα ∩ Tβ)⦄
      ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v v' : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tα Tγ (v : X) v')
      (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (b b' : StripBorder d)
      (R : ℝ),
    IsTamedPath Tα Tγ Jac → IsTamedTriangleFamily Tα Tβ Tγ K → IsOverTriangle r K ψ →
    r'.IsOver φ → IsTriangleStatic r K Jab Jbc Jac R → r'.IsStaticBeyond R →
    (∀ u ∈ Icc (0 : ℝ) 1, r.frame (u, R) = r'.frame (u, -R)) →
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
    b'.IsFraming (r'.operator Jac) (stripSections d) (stripTargets d) (stripForms d) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y v',
        IsOverTriangle (glueOutgoing r r' T) K χ →
          triangleOrientationSign sgn F x y v' K (glueOutgoing r r' T)
              (b.append (outgoingBorder b' T)) =
            StripRep.gluingSign b b' (triangleOrientationSign sgn F x y v K r b *
              orientationSign s F.ac (v : X) v' Jac r' b')
  /-- At the middle corner. -/
  corner : ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) ⦃x : ↥(Tα ∩ Tβ)⦄
      ⦃y' y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tβ Tγ (y' : X) y)
      (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (b b' : StripBorder d)
      (R : ℝ),
    IsTamedPath Tβ Tγ Jbc → IsTamedTriangleFamily Tα Tβ Tγ K → IsOverTriangle r K ψ →
    r'.IsOver φ → IsTriangleStatic r K Jab Jbc Jac R → r'.IsStaticBeyond R →
    (∀ u ∈ Icc (0 : ℝ) 1, r'.frame (u, R) = (cornerRep r K).frame (u, -R)) →
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
    b'.IsFraming (r'.operator Jbc) (stripSections d) (stripTargets d) (stripForms d) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y' v,
        IsOverTriangle (glueCorner r r' Jbc T) K χ →
          triangleOrientationSign sgn F x y' v K (glueCorner r r' Jbc T)
              ((cornerBorder r' Jbc b' T).append b) =
            StripRep.gluingSign b' b ((-1) ^ ((endParity (F.ab.angle x)).val * (b'.m + b'.n)) *
              (orientationSign s F.bc (y' : X) y Jbc r' b' *
                triangleOrientationSign sgn F x y v K r b))

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {F : FramedTriple (d := d) Tα Tβ Tγ}

/-- **The degree of a framed triple.**  For an orientation of the determinant lines by transported
signs, with the laws of splicing, and the transported systems of disks on any tamed paths, the parity
of the angles of a first corner is a degree, at any paths at the vertices of which the first is
tamed. -/
theorem isTriangleDegree_endParity (hF : F.ExtendsLocally) (hs : IsSignSystem s)
    (hins : IsNormalised s)
    {o : TriangleDeterminantOrientation Tα Tβ Tγ {K | IsTamedTriangleFamily Tα Tβ Tγ K}}
    (ho : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b,
        o.sign ψ K r b = triangleOrientationSign sgn F (x : X) y v K r b)
    (hglue : HasTriangleGlueLaws s sgn F) {P₁ P₂ P₃ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (h₁ : ∀ J ∈ P₁, IsTamedPath Tα Tβ J) (h₂ : ∀ J ∈ P₂, IsTamedPath Tβ Tγ J)
    (h₃ : ∀ J ∈ P₃, IsTamedPath Tα Tγ J) {Jab : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJab : IsTamedPath Tα Tβ Jab) (Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    IsTriangleDegree o (orientationOfSigns hs hins hF.1 h₁) (orientationOfSigns hs hins hF.2.1 h₂)
      (orientationOfSigns hs hins hF.2.2 h₃) Jab Jbc Jac fun x => endParity (F.ab.angle x) where
  of_framing _ _ _ _ _ hr hb := endParity_eq_add hJab hF.1 hr hb
  incoming _ _ _ _ φ ψ K r' r b' b R hJ hK hr' hr hst' hst hseam hb' hb := by
    simpa [ho, orientationOfSigns] using
      hglue.incoming Jab Jbc Jac φ ψ K r' r b' b R (h₁ _ hJ) hK hr' hr hst' hst hseam hb' hb
  outgoing _ _ _ _ ψ φ K r r' b b' R hJ hK hr hr' hst hst' hseam hb hb' := by
    simpa [ho, orientationOfSigns] using
      hglue.outgoing Jab Jbc Jac ψ φ K r r' b b' R (h₃ _ hJ) hK hr hr' hst hst' hseam hb hb'
  corner _ _ _ _ ψ φ K r r' b b' R hJ hK hr hr' hst hst' hseam hb hb' := by
    simpa [ho, orientationOfSigns] using
      hglue.corner Jab Jbc Jac ψ φ K r r' b b' R (h₂ _ hJ) hK hr hr' hst hst' hseam hb hb'

/-- **The system of a framed triple**: an orientation of the determinant lines by transported
signs, with the laws of splicing, is a coherent system with the transported systems of disks, at
any paths at the vertices of which the first is tamed, on any set of first corners of even
angles. -/
theorem nonempty_triangleOrientation (hF : F.ExtendsLocally) (hs : IsSignSystem s)
    (hins : IsNormalised s)
    (o : TriangleDeterminantOrientation Tα Tβ Tγ {K | IsTamedTriangleFamily Tα Tβ Tγ K})
    (ho : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b,
        o.sign ψ K r b = triangleOrientationSign sgn F (x : X) y v K r b)
    (hglue : HasTriangleGlueLaws s sgn F) {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJab : IsTamedPath Tα Tβ Jab) {G : Set ↥(Tα ∩ Tβ)}
    (hG : ∀ x ∈ G, endParity (F.ab.angle x) = 0) :
    Nonempty (TriangleOrientation
      (orientationOfSigns (P := {J | IsTamedPath Tα Tβ J}) hs hins hF.1 fun _ h => h)
      (orientationOfSigns (P := {J | IsTamedPath Tβ Tγ J}) hs hins hF.2.1 fun _ h => h)
      (orientationOfSigns (P := {J | IsTamedPath Tα Tγ J}) hs hins hF.2.2 fun _ h => h)
      Jab Jbc Jac {K | IsTamedTriangleFamily Tα Tβ Tγ K} G) :=
  have h := isTriangleDegree_endParity hF hs hins ho hglue (fun _ h => h) (fun _ h => h)
    (fun _ h => h) hJab Jbc Jac
  ⟨.ofDegree o h fun x hx => hG x hx ▸ h.corner x⟩

end Manifold

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c : Fin d → Circle → S}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [T2Space (SymmetricProductSpace S d)]

/-- **Systems for three families of circles.**  Some systems of orientations of disks for all
tamed paths of the three pairs carry, at any paths at the vertices of which the first is tamed, a
system for triangles on all tamed families. -/
theorem exists_systems_triangleOrientation (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hno : torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅)
    {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    (hs : IsSignSystem s) (hins : IsNormalised s)
    (hdet : ∀ F : FramedTriple (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)),
      F.ExtendsLocally →
      ∃ o : TriangleDeterminantOrientation (torus (range ∘ a)) (torus (range ∘ b))
          (torus (range ∘ c))
          {K | IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K},
        ∀ ⦃x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
          ⦃y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
          ⦃v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄
          (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
            (x : SymmetricProductSpace S d) y v) K r β,
            o.sign ψ K r β = triangleOrientationSign sgn F
              (x : SymmetricProductSpace S d) y v K r β)
    (hglue : ∀ F : FramedTriple (d := d) (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)), F.ExtendsLocally → HasTriangleGlueLaws s sgn F) :
    ∃ (Oab : CoherentOrientation
        {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
        (torus (range ∘ a)) (torus (range ∘ b)))
      (Obc : CoherentOrientation
        {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J}
        (torus (range ∘ b)) (torus (range ∘ c)))
      (Oac : CoherentOrientation
        {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J}
        (torus (range ∘ a)) (torus (range ∘ c))),
      ∀ Jab Jbc Jac, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) Jab →
        Nonempty (TriangleOrientation Oab Obc Oac Jab Jbc Jac
          {K | IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b))
            (torus (range ∘ c)) K} ∅) := by
  obtain ⟨F, hF⟩ := exists_framedTriple ha hb hc hab hbc hac has hbs hcs hno
  obtain ⟨o, ho⟩ := hdet F hF
  exact ⟨_, _, _, fun Jab Jbc Jac hJ =>
    nonempty_triangleOrientation hF hs hins o ho (hglue F hF) hJ fun x hx => hx.elim⟩

end Surface

end FarFloer.Signs

end
