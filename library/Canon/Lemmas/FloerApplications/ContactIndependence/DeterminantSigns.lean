/-
Signs over all classes of Whitney triangles that orient each determinant line.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.Signs.Triangle.OperatorLinear
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Orientations over all classes of triangles

Arguments that use only the orientations of the determinant lines, and not the laws of splicing,
are stated for signs that are a section of the determinant line bundle over each class.  A coherent
system of orientations of triangles gives such signs; its laws over one class are restated for use
with dot notation.  Conversely such signs make a coherent system as soon as disks spliced at the
corners multiply them, for some degree of the first corners.

## Main definitions

* `FarFloer.ContactIndependence.TriangleDeterminantOrientation`: signs orienting every line.
* `FarFloer.ContactIndependence.TriangleDeterminantOrientation.HasIncomingLaw`, `HasOutgoingLaw`,
  `HasCornerLaw`: splicing at the three corners multiplies.
* `FarFloer.ContactIndependence.IsTriangleDegree`: a degree of the first corners.
* `FarFloer.ContactIndependence.TriangleOrientation.ofDegree`: the coherent system with given signs.
* `FarFloer.ContactIndependence.TriangleOrientation.toTriangleDeterminantOrientation`: the signs of
  a coherent system.
* `FarFloer.ContactIndependence.TriangleOrientation.degree`: degrees for a coherent system.

## Main results

* `FarFloer.ContactIndependence.TriangleOrientation.sign_eq_one_or`, `sign_mul_relSign`,
  `sign_transport`, `sign_reframe`: the laws of the orientation over one class.
* `FarFloer.ContactIndependence.TriangleOrientation.hasIncomingLaw`, `hasOutgoingLaw`,
  `hasCornerLaw`: the laws of splicing.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis

noncomputable section

namespace FarFloer.ContactIndependence

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A sign between framings for the families in a set is one for a larger set. -/
theorem DetLineSign.mono {Tα Tβ Tγ : Set X} {x y v : X}
    {𝒦 𝒦' : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} (h𝒦 : 𝒦 ⊆ 𝒦')
    {ψ : TriangleClass Tα Tβ Tγ x y v} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {r r' : StripRep d X} {b b' : StripBorder d} {σ : ℤˣ} (h : DetLineSign 𝒦 ψ K r b K' r' b' σ) :
    DetLineSign 𝒦' ψ K r b K' r' b' σ := by
  induction h with
  | compare K r b b' σ hb hb' hσ =>
    exact .compare K r b b' σ ⟨h𝒦 hb.1, hb.2⟩ ⟨h𝒦 hb'.1, hb'.2⟩ hσ
  | deform K r b b' σ hr hK hc hb hb' hσ =>
    exact .deform K r b b' σ (fun τ hτ => ⟨h𝒦 (hr τ hτ).1, (hr τ hτ).2⟩) hK hc ⟨h𝒦 hb.1, hb.2⟩
      ⟨h𝒦 hb'.1, hb'.2⟩ hσ
  | reframe K r r' b hb hb' hmap hop =>
    exact .reframe K r r' b ⟨h𝒦 hb.1, hb.2⟩ ⟨h𝒦 hb'.1, hb'.2⟩ hmap hop
  | trans K K' K'' r r' r'' b b' b'' σ σ' _ _ h h' =>
    exact .trans K K' K'' r r' r'' b b' b'' σ σ' h h'

/-- Signs over every class of Whitney triangles that orient its determinant line, no law of
splicing being asked. -/
structure TriangleDeterminantOrientation (Tα Tβ Tγ : Set X)
    (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)) where
  /-- The sign of a framing of the operator of a representative over a class. -/
  sign : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
    TriangleClass Tα Tβ Tγ (x : X) y v → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X →
      StripRep d X → StripBorder d → ℤ
  /-- A framing has a sign `1` or `-1`. -/
  eq_one_or : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b, IsFramingOver 𝒦 ψ K r b →
      sign ψ K r b = 1 ∨ sign ψ K r b = -1
  /-- Over each class the signs are a section of the determinant line bundle. -/
  eq_mul : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b K' r' b' σ,
    DetLineSign 𝒦 ψ K r b K' r' b' σ → sign ψ K' r' b' = σ * sign ψ K r b

namespace TriangleDeterminantOrientation

variable {Tα Tβ Tγ : Set X} {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)

/-- The signs read for fewer families. -/
def restrict {𝒦' : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} (h : 𝒦' ⊆ 𝒦) :
    TriangleDeterminantOrientation Tα Tβ Tγ 𝒦' where
  sign := o.sign
  eq_one_or _ _ _ ψ K r b hb := o.eq_one_or ψ K r b ⟨h hb.1, hb.2⟩
  eq_mul _ _ _ ψ K r b K' r' b' σ hσ := o.eq_mul ψ K r b K' r' b' σ (hσ.mono h)

/-- The signs multiplied by a unit for each class. -/
def twist (ε : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
      TriangleClass Tα Tβ Tγ (x : X) y v → ℤˣ) : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦 where
  sign _ _ _ ψ K r b := ε ψ * o.sign ψ K r b
  eq_one_or _ _ _ ψ K r b hb := by
    rcases o.eq_one_or ψ K r b hb with h | h <;> rcases Int.units_eq_one_or (ε ψ) with h' | h' <;>
      simp [h, h']
  eq_mul _ _ _ ψ K r b K' r' b' σ hσ := by
    rw [o.eq_mul ψ K r b K' r' b' σ hσ, mul_left_comm]

section Laws

variable {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)

/-- A framing has a sign `1` or `-1`. -/
theorem sign_eq_one_or (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X)
    (b : StripBorder d) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    o.sign ψ K r b = 1 ∨ o.sign ψ K r b = -1 :=
  o.eq_one_or ψ K r b ⟨hK, hr, hb⟩

/-- Two framings of one operator differ by their relative sign. -/
theorem sign_mul_relSign (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X)
    (b b' : StripBorder d) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    o.sign ψ K r b' = o.sign ψ K r b *
      relSign (triangleOperator r K) (triangleSections d) (triangleTargets d) (triangleForms d)
        b b' := by
  obtain ⟨σ, hσ⟩ := isUnit_relSign (U0 := Signs.triangleSectionSubmodule d)
    (T0 := Signs.triangleTargetSubmodule d) (Signs.isLinearMap_triangleOperator r K) hb hb'
  rw [o.eq_mul ψ K r b K r b' σ (.compare K r b b' σ ⟨hK, hr, hb⟩ ⟨hK, hr, hb'⟩ hσ.symm), mul_comm]
  exact congrArg _ hσ

/-- Along a deformation of the operator the signs change by the transport sign. -/
theorem sign_transport (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ → StripRep d X)
    (b b' : StripBorder d) (σ : ℤ)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒦 ∧ IsOverTriangle (r τ) (K τ) ψ)
    (hK : ContinuousOn K (Icc 0 1)) (hc : IsContinuousTriangleFamily r K (x : X) y v)
    (hb : b.IsFraming (triangleOperator (r 0) (K 0)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (triangleOperator (r 1) (K 1)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hσ : TransportSign (fun τ => triangleOperator (r τ) (K τ)) (triangleSections d)
      (triangleTargets d) (triangleForms d) b b' σ) :
    o.sign ψ (K 1) (r 1) b' = σ * o.sign ψ (K 0) (r 0) b := by
  have h₀ := hr 0 (left_mem_Icc.2 zero_le_one)
  have h₁ := hr 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨σ, rfl⟩ := hσ.isUnit (U0 := Signs.triangleSectionSubmodule d)
    (T0 := Signs.triangleTargetSubmodule d)
    (fun τ _ => Signs.isLinearMap_triangleOperator (r τ) (K τ)) hb hb'
  exact o.eq_mul ψ _ _ b _ _ b' σ
    (.deform K r b b' σ hr hK hc ⟨h₀.1, h₀.2, hb⟩ ⟨h₁.1, h₁.2, hb'⟩ hσ)

/-- The orientation does not depend on the frame. -/
theorem sign_reframe (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X)
    (b : StripBorder d) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hmap : ∀ p ∈ triangleStrip, r'.map p = r.map p)
    (hop : ∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : (b.transport (r.reframe r' 0) (r'.reframe r 0)).IsFraming (triangleOperator r' K)
      (triangleSections d) (triangleTargets d) (triangleForms d)) :
    o.sign ψ K r' (b.transport (r.reframe r' 0) (r'.reframe r 0)) = o.sign ψ K r b :=
  (o.eq_mul ψ K r b K r' _ 1
    (.reframe K r r' b ⟨hK, hr, hb⟩ ⟨hK, hr', hb'⟩ hmap hop)).trans (one_mul _)

end Laws

end TriangleDeterminantOrientation

open TriangleOrientation

variable {𝒥 𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}

/-- Splicing a disk at the first corner, written first, multiplies the orientation `o` by that of
the disk in `oab`. -/
def TriangleDeterminantOrientation.HasIncomingLaw (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
    (oab : CoherentOrientation 𝒥 Tα Tβ) (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∀ ⦃x' x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (φ : WhitneyClass Tα Tβ (x' : X) x) (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r' r : StripRep d X) (b' b : StripBorder d)
    (R : ℝ),
    Jab ∈ 𝒥 → K ∈ 𝒦 → r'.IsOver φ → IsOverTriangle r K ψ → r'.IsStaticBeyond R →
    IsTriangleStatic r K Jab Jbc Jac R →
    (∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = r.frame (s, -R)) →
    b'.IsFraming (r'.operator Jab) (stripSections d) (stripTargets d) (stripForms d) →
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x' : X) y v,
        IsOverTriangle (glueIncoming r' r T) K χ →
          o.sign χ K (glueIncoming r' r T) ((incomingBorder b' T).append b) =
            StripRep.gluingSign b' b (oab.sign φ Jab r' b' * o.sign ψ K r b)

/-- Splicing a disk at the last corner, written last, multiplies the orientation `o` by that of
the disk in `oac`. -/
def TriangleDeterminantOrientation.HasOutgoingLaw (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
    (oac : CoherentOrientation 𝒥 Tα Tγ) (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v v' : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tα Tγ (v : X) v')
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (b b' : StripBorder d)
    (R : ℝ),
    Jac ∈ 𝒥 → K ∈ 𝒦 → IsOverTriangle r K ψ → r'.IsOver φ →
    IsTriangleStatic r K Jab Jbc Jac R → r'.IsStaticBeyond R →
    (∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, R) = r'.frame (s, -R)) →
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
    b'.IsFraming (r'.operator Jac) (stripSections d) (stripTargets d) (stripForms d) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y v',
        IsOverTriangle (glueOutgoing r r' T) K χ →
          o.sign χ K (glueOutgoing r r' T) (b.append (outgoingBorder b' T)) =
            StripRep.gluingSign b b' (o.sign ψ K r b * oac.sign φ Jac r' b')

/-- Splicing a disk at the middle corner, written first, multiplies the orientation `o` by that of
the disk in `obc` and passes the first corner `x`, of degree `a`. -/
def TriangleDeterminantOrientation.HasCornerLaw (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
    (obc : CoherentOrientation 𝒥 Tβ Tγ) (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (x : ↥(Tα ∩ Tβ)) (a : ZMod 2) : Prop :=
  ∀ ⦃y' y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tβ Tγ (y' : X) y)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (b b' : StripBorder d)
    (R : ℝ),
    Jbc ∈ 𝒥 → K ∈ 𝒦 → IsOverTriangle r K ψ → r'.IsOver φ →
    IsTriangleStatic r K Jab Jbc Jac R → r'.IsStaticBeyond R →
    (∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R)) →
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
    b'.IsFraming (r'.operator Jbc) (stripSections d) (stripTargets d) (stripForms d) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y' v,
        IsOverTriangle (glueCorner r r' Jbc T) K χ →
          o.sign χ K (glueCorner r r' Jbc T) ((cornerBorder r' Jbc b' T).append b) =
            StripRep.gluingSign b' b ((-1) ^ (a.val * (b'.m + b'.n)) *
              (obc.sign φ Jbc r' b' * o.sign ψ K r b))

/-- The function `g` is a *degree* of the first corners for the orientation `o` and the systems
`oab`, `obc`, `oac` for disks: along a disk it changes by the index, and with it disks spliced at
the three corners multiply the orientation. -/
structure IsTriangleDegree (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
    (oab : CoherentOrientation 𝒥ab Tα Tβ) (obc : CoherentOrientation 𝒥bc Tβ Tγ)
    (oac : CoherentOrientation 𝒥ac Tα Tγ) (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (g : ↥(Tα ∩ Tβ) → ZMod 2) : Prop where
  /-- Along a disk the degree changes by the index, read modulo two from a framing. -/
  of_framing : ∀ ⦃x' x : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x' : X) x)
    (r' : StripRep d X) (b' : StripBorder d), r'.IsOver φ →
    b'.IsFraming (r'.operator Jab) (stripSections d) (stripTargets d) (stripForms d) →
      g x' = g x + (b'.m + b'.n : ℕ)
  /-- A disk spliced at the first corner multiplies the orientation. -/
  incoming : o.HasIncomingLaw oab Jab Jbc Jac
  /-- A disk spliced at the last corner multiplies the orientation. -/
  outgoing : o.HasOutgoingLaw oac Jab Jbc Jac
  /-- A disk spliced at the middle corner multiplies the orientation and passes the first one. -/
  corner : ∀ x, o.HasCornerLaw obc Jab Jbc Jac x (g x)

/-- A factor of the sign of a spliced framing can be taken out. -/
theorem gluingSign_mul (b b' : StripBorder d) (c z : ℤ) :
    StripRep.gluingSign b b' (c * z) = c * StripRep.gluingSign b b' z := by
  simp only [StripRep.gluingSign]
  split_ifs <;> ring

namespace TriangleOrientation

variable {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ Tγ : Set X} {oab : CoherentOrientation 𝒥ab Tα Tβ}
  {obc : CoherentOrientation 𝒥bc Tβ Tγ} {oac : CoherentOrientation 𝒥ac Tα Tγ}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}

/-- An orientation with a degree makes a coherent system, in which the first corners in `G` are even
if disks at the middle corner pass them without a sign. -/
def ofDegree (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) {g : ↥(Tα ∩ Tβ) → ZMod 2}
    (h : IsTriangleDegree o oab obc oac Jab Jbc Jac g)
    (hG : ∀ x ∈ G, o.HasCornerLaw obc Jab Jbc Jac x 0) :
    TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G where
  sign := o.sign
  isCoherent :=
    { eq_one_or := fun _ _ _ ψ K r b _ hb => o.eq_one_or ψ K r b hb
      eq_mul := fun _ _ _ ψ K r b K' r' b' σ _ hσ => o.eq_mul ψ K r b K' r' b' σ hσ
      glue_incoming := fun _ _ _ _ φ ψ K r' r b' b R _ hJ hr' hst' hb' hb hst hfr =>
        let ⟨T₀, hT₀⟩ := h.incoming φ ψ K r' r b' b R hJ hb.1 hr' hb.2.1 hst' hst hfr hb' hb.2.2
        ⟨T₀, fun T hT χ _ hχ => (hT₀ T hT χ hχ).trans (congrArg _ (mul_comm _ _))⟩
      glue_outgoing := fun _ _ _ _ ψ φ K r r' b b' R _ hJ hr' hst' hb' hb hst hfr =>
        let ⟨T₀, hT₀⟩ := h.outgoing ψ φ K r r' b b' R hJ hb.1 hb.2.1 hr' hst hst' hfr hb.2.2 hb'
        ⟨T₀, fun T hT χ _ hχ => hT₀ T hT χ hχ⟩
      exists_degree := ⟨g, h.of_framing,
        fun x _ _ _ ψ φ K r r' b b' R _ hJ hr' hst' hb' hb hst hfr =>
          let ⟨T₀, hT₀⟩ := h.corner x ψ φ K r r' b b' R hJ hb.1 hb.2.1 hr' hst hst' hfr hb.2.2 hb'
          ⟨T₀, fun T hT χ _ hχ => (hT₀ T hT χ hχ).trans ((gluingSign_mul b' b _ _).trans
            (congrArg (_ * StripRep.gluingSign b' b ·) (mul_comm _ _)))⟩⟩ }
  glue_corner x _ _ _ ψ φ K r r' b b' R hx _ hJ hr' hst' hb' hb hst hfr :=
    let ⟨T₀, hT₀⟩ := hG x hx ψ φ K r r' b b' R hJ hb.1 hb.2.1 hr' hst hst' hfr hb.2.2 hb'
    ⟨T₀, fun T hT χ _ hχ => (hT₀ T hT χ hχ).trans (by
      rw [ZMod.val_zero, zero_mul, pow_zero, one_mul, mul_comm (obc.sign φ Jbc r' b')])⟩

variable (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)

/-- The signs of a coherent system, without its laws of splicing. -/
def toTriangleDeterminantOrientation : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦 where
  sign := o.sign
  eq_one_or _ _ _ ψ K r b := o.isCoherent.eq_one_or ψ K r b trivial
  eq_mul _ _ _ ψ K r b K' r' b' σ := o.isCoherent.eq_mul ψ K r b K' r' b' σ trivial

/-- A coherent system has a degree. -/
theorem exists_isTriangleDegree :
    ∃ g, IsTriangleDegree o.toTriangleDeterminantOrientation oab obc oac Jab Jbc Jac g := by
  obtain ⟨g, hg, h⟩ := o.isCoherent.exists_degree
  exact ⟨g, {
    of_framing := hg
    incoming := fun _ _ _ _ φ ψ K r' r b' b R hJ hK hr' hr hst' hst hfr hb' hb =>
      let ⟨T₀, hT₀⟩ := o.isCoherent.glue_incoming φ ψ K r' r b' b R trivial hJ hr' hst' hb'
        ⟨hK, hr, hb⟩ hst hfr
      ⟨T₀, fun T hT χ hχ => (hT₀ T hT χ trivial hχ).trans (congrArg _ (mul_comm _ _))⟩
    outgoing := fun _ _ _ _ ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb' =>
      let ⟨T₀, hT₀⟩ := o.isCoherent.glue_outgoing ψ φ K r r' b b' R trivial hJ hr' hst' hb'
        ⟨hK, hr, hb⟩ hst hfr
      ⟨T₀, fun T hT χ hχ => hT₀ T hT χ trivial hχ⟩
    corner := fun _ _ _ _ ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb' =>
      let ⟨T₀, hT₀⟩ := h ψ φ K r r' b b' R trivial hJ hr' hst' hb' ⟨hK, hr, hb⟩ hst hfr
      ⟨T₀, fun T hT χ hχ => (hT₀ T hT χ trivial hχ).trans
        ((congrArg (_ * StripRep.gluingSign b' b ·) (mul_comm _ _)).trans
          (gluingSign_mul b' b _ _).symm)⟩ }⟩

/-- Disks at the middle corner pass the first corners in `G` without a sign. -/
theorem hasCornerLaw_zero {x : ↥(Tα ∩ Tβ)} (hx : x ∈ G) :
    o.toTriangleDeterminantOrientation.HasCornerLaw obc Jab Jbc Jac x 0 :=
  fun _ _ _ ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb' =>
    let ⟨T₀, hT₀⟩ := o.glue_corner ψ φ K r r' b b' R hx trivial hJ hr' hst' hb' ⟨hK, hr, hb⟩ hst hfr
    ⟨T₀, fun T hT χ hχ => (hT₀ T hT χ trivial hχ).trans (by
      rw [ZMod.val_zero, zero_mul, pow_zero, one_mul, mul_comm (obc.sign φ Jbc r' b')]
      rfl)⟩

open Classical in
/-- A degree modulo two of each first corner, zero on `G`, with which disks at the middle corner pass
it. -/
def degree (x : ↥(Tα ∩ Tβ)) : ZMod 2 :=
  if x ∈ G then 0 else o.exists_isTriangleDegree.choose x

/-- The degree is zero on `G`. -/
theorem degree_eq_zero : ∀ x ∈ G, o.degree x = 0 :=
  fun _ hx => if_pos hx

/-- Disks at the middle corner pass each first corner with its degree. -/
theorem hasCornerLaw (x : ↥(Tα ∩ Tβ)) :
    o.toTriangleDeterminantOrientation.HasCornerLaw obc Jab Jbc Jac x (o.degree x) := by
  unfold degree
  split_ifs with hx
  · exact o.hasCornerLaw_zero hx
  · exact o.exists_isTriangleDegree.choose_spec.corner x

/-- Disks at the first corner multiply the orientation. -/
theorem hasIncomingLaw : o.toTriangleDeterminantOrientation.HasIncomingLaw oab Jab Jbc Jac :=
  o.exists_isTriangleDegree.choose_spec.incoming

/-- Disks at the last corner multiply the orientation. -/
theorem hasOutgoingLaw : o.toTriangleDeterminantOrientation.HasOutgoingLaw oac Jab Jbc Jac :=
  o.exists_isTriangleDegree.choose_spec.outgoing

/-- If no first corners are asked to be even, the degrees change along disks by the index. -/
theorem isTriangleDegree (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦) :
    IsTriangleDegree o.toTriangleDeterminantOrientation oab obc oac Jab Jbc Jac o.degree :=
  have h : o.degree = o.exists_isTriangleDegree.choose := funext fun x => if_neg (notMem_empty x)
  h ▸ o.exists_isTriangleDegree.choose_spec

/-- The system read for fewer families, with other even first corners. -/
def restrict {𝒦' : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G' : Set ↥(Tα ∩ Tβ)} (h𝒦 : 𝒦' ⊆ 𝒦)
    (hG : ∀ x ∈ G', o.degree x = 0) : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦' G' :=
  have h := o.exists_isTriangleDegree.choose_spec
  have hcorner (x a) (h : o.toTriangleDeterminantOrientation.HasCornerLaw obc Jab Jbc Jac x a) :
      (o.toTriangleDeterminantOrientation.restrict h𝒦).HasCornerLaw obc Jab Jbc Jac x a :=
    fun _ _ _ ψ φ K r r' b b' R hJ hK => h ψ φ K r r' b b' R hJ (h𝒦 hK)
  .ofDegree (o.toTriangleDeterminantOrientation.restrict h𝒦)
    { of_framing := h.of_framing
      incoming := fun _ _ _ _ φ ψ K r' r b' b R hJ hK => h.incoming φ ψ K r' r b' b R hJ (h𝒦 hK)
      outgoing := fun _ _ _ _ ψ φ K r r' b b' R hJ hK => h.outgoing ψ φ K r r' b b' R hJ (h𝒦 hK)
      corner := fun x => hcorner x _ (h.corner x) }
    fun x hx => hcorner x 0 (hG x hx ▸ o.hasCornerLaw x)

section Laws

variable {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)

/-- A framing has a sign `1` or `-1`. -/
theorem sign_eq_one_or (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X)
    (b : StripBorder d) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    o.sign ψ K r b = 1 ∨ o.sign ψ K r b = -1 :=
  o.toTriangleDeterminantOrientation.sign_eq_one_or ψ K r b hK hr hb

/-- Two framings of one operator differ by their relative sign. -/
theorem sign_mul_relSign (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X)
    (b b' : StripBorder d) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    o.sign ψ K r b' = o.sign ψ K r b *
      relSign (triangleOperator r K) (triangleSections d) (triangleTargets d) (triangleForms d)
        b b' :=
  o.toTriangleDeterminantOrientation.sign_mul_relSign ψ K r b b' hK hr hb hb'

/-- Along a deformation of the operator the signs change by the transport sign. -/
theorem sign_transport (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ → StripRep d X)
    (b b' : StripBorder d) (σ : ℤ)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒦 ∧ IsOverTriangle (r τ) (K τ) ψ)
    (hK : ContinuousOn K (Icc 0 1)) (hc : IsContinuousTriangleFamily r K (x : X) y v)
    (hb : b.IsFraming (triangleOperator (r 0) (K 0)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (triangleOperator (r 1) (K 1)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hσ : TransportSign (fun τ => triangleOperator (r τ) (K τ)) (triangleSections d)
      (triangleTargets d) (triangleForms d) b b' σ) :
    o.sign ψ (K 1) (r 1) b' = σ * o.sign ψ (K 0) (r 0) b :=
  o.toTriangleDeterminantOrientation.sign_transport ψ K r b b' σ hr hK hc hb hb' hσ

/-- The orientation does not depend on the frame. -/
theorem sign_reframe (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X)
    (b : StripBorder d) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hmap : ∀ p ∈ triangleStrip, r'.map p = r.map p)
    (hop : ∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : (b.transport (r.reframe r' 0) (r'.reframe r 0)).IsFraming (triangleOperator r' K)
      (triangleSections d) (triangleTargets d) (triangleForms d)) :
    o.sign ψ K r' (b.transport (r.reframe r' 0) (r'.reframe r 0)) = o.sign ψ K r b :=
  o.toTriangleDeterminantOrientation.sign_reframe ψ K r r' b hK hr hr' hmap hop hb hb'

end Laws

end TriangleOrientation

end FarFloer.ContactIndependence

end
