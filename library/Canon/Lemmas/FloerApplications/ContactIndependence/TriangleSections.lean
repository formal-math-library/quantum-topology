/-
Coherent systems of orientations of triangles are coherent sections of the determinant lines.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleRay
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Nonempty
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Laws
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.HeegaardFloer.Orientation.LineSections

/-!
# Coherent orientations of triangles and determinant line bundles

The library writes a coherent system of orientations of triangles by the signs of framings.  Here it
is compared with the determinant lines themselves: a system is a choice of orientations of the
determinant lines of all Cauchy-Riemann operators over all classes of Whitney triangles in a set
`s`, which is continuous as a section of the determinant line bundle over each class and compatible
with splicing of disks at the three corners.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Definition 8.6.

## Main definitions

* `FarFloer.ContactIndependence.TriangleSection 𝒦 s`: orientations of all determinant lines.
* `FarFloer.ContactIndependence.TriangleSection.IsCoherent`: the coherent ones.

## Main results

* `FarFloer.ContactIndependence.IsTriangleDetOrientation.existsUnique_triangleSection`: a coherent
  system of orientations is one choice of orientations of the determinant lines.
* `FarFloer.ContactIndependence.TriangleSection.isCoherent_iff_exists`: these choices are the
  coherent ones.
* `FarFloer.ContactIndependence.isCoherent_iff_exists_of_isCurveFamily`: both for three families of
  circles.
-/

open scoped Manifold ContDiff
open Set Module SingularInstanton HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Supplements.DeterminantLine FarFloer.Signs
open FloerAnalysis.Orientation (IsTamedPath exists_isSignSystem_insertion
  orientationSign_eq_one_or gluingSign_eq_pow isLinearMap_operator IsFraming.even_of_dim_zero)
open FarFloer.ContactIndependence.TriangleOrientation

noncomputable section

namespace FarFloer.ContactIndependence

section Manifold

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}

/-- Orientations of the determinant lines of all operators over the classes of Whitney triangles in
`s`, for the families of almost complex structures in `𝒦`. -/
abbrev TriangleSection (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X))
    (s : ∀ ⦃x y v : X⦄, TriangleClass Tα Tβ Tγ x y v → Prop) : Type _ :=
  ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄ (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X),
    s ψ → K ∈ 𝒦 → IsOverTriangle r K ψ → Ray ℝ (TriangleLine K r)

variable {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {s : ∀ ⦃x y v : X⦄, TriangleClass Tα Tβ Tγ x y v → Prop}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- The orientations `ν` of the determinant lines over classes of triangles are *coherent*, for
orientations `νab`, `νbc` and `νac` of those over classes of disks: over each class they are a
continuous section of the line bundle of the determinant lines, which does not depend on the frame
in which an operator is written, and disks spliced at the three corners multiply them. -/
structure TriangleSection.IsCoherent (ν : TriangleSection 𝒦 s) (νab : LineSection 𝒥ab Tα Tβ)
    (νbc : LineSection 𝒥bc Tβ Tγ) (νac : LineSection 𝒥ac Tα Tγ)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop where
  /-- The orientations are continuous along every deformation. -/
  isContinuousAt : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (r : ℝ → StripRep d X) (hψ : s ψ)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒦 ∧ IsOverTriangle (r τ) (K τ) ψ), ContinuousOn K (Icc 0 1) →
    IsContinuousTriangleFamily r K x y v → ∀ τ : Icc (0 : ℝ) 1,
      IsContinuousAt (triangleSpaces d)
        (D := fun τ : Icc (0 : ℝ) 1 => triangleOperator (r τ) (K τ))
        (fun τ => isLinearMap_triangleOperator (r τ) (K τ))
        (fun τ => ν ψ (K τ) (r τ) hψ (h τ τ.2).1 (h τ τ.2).2) τ
  /-- A change of frame keeps them. -/
  reframe : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (r r' : StripRep d X) (b : StripBorder d) (hψ : s ψ) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hr' : IsOverTriangle r' K ψ) (σ : ℤˣ),
    (∀ p ∈ triangleStrip, r'.map p = r.map p) →
    (∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p) →
    IsFramingOver 𝒦 ψ K r b →
    IsFramingOver 𝒦 ψ K r' (b.transport (r.reframe r' 0) (r'.reframe r 0)) →
    IsInducedBy b (σ • ν ψ K r hψ hK hr) →
      IsInducedBy (b.transport (r.reframe r' 0) (r'.reframe r 0)) (σ • ν ψ K r' hψ hK hr')
  /-- A disk spliced at the first corner multiplies them. -/
  glue_incoming : ∀ ⦃x' x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
    (φ : WhitneyClass Tα Tβ (x' : X) x) (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r' r : StripRep d X) (b' b : StripBorder d) (R : ℝ)
    (hψ : s ψ) (hJ : Jab ∈ 𝒥ab) (hr' : r'.IsOver φ) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (σ' σ : ℤˣ), r'.IsStaticBeyond R → IsTriangleStatic r K Jab Jbc Jac R →
    (∀ t ∈ Icc (0 : ℝ) 1, r'.frame (t, R) = r.frame (t, -R)) →
    b'.IsFraming (r'.operator Jab) (stripSections d) (stripTargets d) (stripForms d) →
    IsFramingOver 𝒦 ψ K r b → IsInducedBy b' (σ' • νab φ Jab r' hJ hr') →
    IsInducedBy b (σ • ν ψ K r hψ hK hr) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ (χ : TriangleClass Tα Tβ Tγ (x' : X) y v) (hχ : s χ)
        (h : IsOverTriangle (glueIncoming r' r T) K χ),
          IsInducedBy ((incomingBorder b' T).append b)
            (((-1) ^ (b'.m * (b.m + b.n)) * (σ' * σ)) • ν χ K (glueIncoming r' r T) hχ hK h)
  /-- A disk spliced at the last corner multiplies them. -/
  glue_outgoing : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v v' : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tα Tγ (v : X) v')
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (b b' : StripBorder d) (R : ℝ)
    (hψ : s ψ) (hJ : Jac ∈ 𝒥ac) (hr' : r'.IsOver φ) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (σ σ' : ℤˣ), r'.IsStaticBeyond R → IsTriangleStatic r K Jab Jbc Jac R →
    (∀ t ∈ Icc (0 : ℝ) 1, r.frame (t, R) = r'.frame (t, -R)) →
    b'.IsFraming (r'.operator Jac) (stripSections d) (stripTargets d) (stripForms d) →
    IsFramingOver 𝒦 ψ K r b → IsInducedBy b (σ • ν ψ K r hψ hK hr) →
    IsInducedBy b' (σ' • νac φ Jac r' hJ hr') →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ (χ : TriangleClass Tα Tβ Tγ (x : X) y v') (hχ : s χ)
        (h : IsOverTriangle (glueOutgoing r r' T) K χ),
          IsInducedBy (b.append (outgoingBorder b' T))
            (((-1) ^ (b.m * (b'.m + b'.n)) * (σ * σ')) • ν χ K (glueOutgoing r r' T) hχ hK h)
  /-- For some degree of the first corners, a disk spliced at the middle corner multiplies them and
  passes the first corner. -/
  exists_degree : ∃ degree : ↥(Tα ∩ Tβ) → ZMod 2,
    (∀ ⦃x' x : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x' : X) x) (r' : StripRep d X)
      (b' : StripBorder d), r'.IsOver φ →
      b'.IsFraming (r'.operator Jab) (stripSections d) (stripTargets d) (stripForms d) →
        degree x' = degree x + (b'.m + b'.n : ℕ)) ∧
    ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y' y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tβ Tγ (y' : X) y)
      (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (b b' : StripBorder d)
      (R : ℝ) (hψ : s ψ) (hJ : Jbc ∈ 𝒥bc) (hr' : r'.IsOver φ) (hK : K ∈ 𝒦)
      (hr : IsOverTriangle r K ψ) (σ σ' : ℤˣ), r'.IsStaticBeyond R →
      IsTriangleStatic r K Jab Jbc Jac R →
      (∀ t ∈ Icc (0 : ℝ) 1, r'.frame (t, R) = (cornerRep r K).frame (t, -R)) →
      b'.IsFraming (r'.operator Jbc) (stripSections d) (stripTargets d) (stripForms d) →
      IsFramingOver 𝒦 ψ K r b → IsInducedBy b (σ • ν ψ K r hψ hK hr) →
      IsInducedBy b' (σ' • νbc φ Jbc r' hJ hr') →
        ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ (χ : TriangleClass Tα Tβ Tγ (x : X) y' v) (hχ : s χ)
          (h : IsOverTriangle (glueCorner r r' Jbc T) K χ),
            IsInducedBy ((cornerBorder r' Jbc b' T).append b)
              (((-1) ^ ((degree x).val * (b'.m + b'.n)) * (-1) ^ (b'.m * (b.m + b.n)) * (σ' * σ)) •
                ν χ K (glueCorner r r' Jbc T) hχ hK h)

/-- The orientations `ν` are those of the signs `sgn`: a framing with the sign `σ` induces `σ` times
the orientation of `ν`. -/
def TriangleSection.IsOf (ν : TriangleSection 𝒦 s)
    (sgn : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
      TriangleClass Tα Tβ Tγ (x : X) y v → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X →
        StripRep d X → StripBorder d → ℤ) : Prop :=
  ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄ (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d) (hψ : s ψ)
    (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ), IsFramingOver 𝒦 ψ K r b →
      ∀ σ : ℤˣ, sgn ψ K r b = σ ↔ IsInducedBy b (σ • ν ψ K r hψ hK hr)

/-- A continuous family of triangles stays one when the parameter is changed. -/
theorem IsContinuousTriangleFamily.comp {r : ℝ → StripRep d X}
    {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {x y v : X}
    (h : IsContinuousTriangleFamily r K x y v) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hm : MapsTo g (Icc 0 1) (Icc 0 1)) :
    IsContinuousTriangleFamily (fun τ => r (g τ)) (fun τ => K (g τ)) x y v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have he {q : ℝ → StripRep d X} {z : X} {σ : ℤˣ} (h : StripRep.HasUniformEnd q z σ) :
      StripRep.HasUniformEnd (fun τ => q (g τ)) z σ := fun ε hε =>
    (h ε hε).imp fun _ hR τ hτ => hR _ (hm hτ)
  have hs {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ} (h : HasUniformStructure r K e σ) :
      HasUniformStructure (fun τ => r (g τ)) (fun τ => K (g τ)) e σ := fun ε hε =>
    (h ε hε).imp fun _ hR τ hτ => hR _ (hm hτ)
  exact ⟨h1.comp ((hg.comp continuousOn_fst fun _ ha => ha.1).prodMk continuousOn_snd)
      fun _ ha => ⟨hm ha.1, ha.2⟩,
    h2.comp ((hg.comp continuousOn_fst fun _ ha => ha.1).prodMk continuousOn_snd)
      fun _ ha => ⟨hm ha.1, ha.2⟩, he h3, he h4, he h5, hs h6, hs h7, hs h8⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTriple (d := d) Tα Tβ Tγ}

section Analysis

variable {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- **Continuity and transport.** Along a deformation of tamed operators orientations of the
determinant lines are continuous if and only if transport compares them. -/
theorem isContinuousAt_triangle_iff_transport (hF : F.ExtendsLocally)
    {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r : ℝ → StripRep d X}
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedTriangleFamily Tα Tβ Tγ (K τ) ∧ IsOverTriangle (r τ) (K τ) ψ)
    (hK : ContinuousOn K (Icc 0 1)) (hc : IsContinuousTriangleFamily r K x y v)
    (μ : ∀ τ : Icc (0 : ℝ) 1, Ray ℝ (TriangleLine (K τ) (r τ))) :
    (∀ τ : Icc (0 : ℝ) 1, IsContinuousAt (triangleSpaces d)
        (D := fun τ : Icc (0 : ℝ) 1 => triangleOperator (r τ) (K τ))
        (fun τ => isLinearMap_triangleOperator (r τ) (K τ)) μ τ) ↔
      ∀ (t : Icc (0 : ℝ) 1) (f g : StripBorder d) (σ ρ : ℤˣ),
        f.IsFraming (triangleOperator (r 0) (K 0)) (triangleSections d) (triangleTargets d)
          (triangleForms d) →
        g.IsFraming (triangleOperator (r t) (K t)) (triangleSections d) (triangleTargets d)
          (triangleForms d) →
        TransportSign (fun τ => triangleOperator (r (τ * t)) (K (τ * t))) (triangleSections d)
          (triangleTargets d) (triangleForms d) f g ρ →
          IsInducedBy f (σ • μ 0) → IsInducedBy g ((σ * ρ) • μ t) := by
  obtain ⟨L, hL, hL'⟩ := (isTriangleFredholmFamily_scaled h
    (continuousOn_coefficients_family hK fun τ hτ => (h τ hτ).1) hc hF).comp
      (γ := fun τ => (τ, (1 : ℝ))) (by fun_prop) fun τ hτ => ⟨hτ, right_mem_Icc.2 zero_le_one⟩
  exact forall_isContinuousAt_iff (R := triangleSpaces d)
    (D := fun τ => triangleOperator (r τ) (K τ)) (L := L)
    (fun τ hτ => (h τ hτ).1.triangleOperator_scaled_one (h τ hτ).2 ▸ (hL' τ hτ).1)
    (fun τ hτ => (hL' τ hτ).2) hL

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A border with a transported sign is a framing. -/
theorem isFraming_of_isUnit_sign {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} {b : StripBorder d}
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
    (h : IsUnit (triangleOrientationSign sgn F x y v K r b)) :
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) := by
  unfold triangleOrientationSign at h
  split_ifs at h with h'
  · obtain ⟨k, G, f, σ, -, -, hσ, e⟩ := h'.choose_spec
    rw [e] at h
    obtain ⟨τ, rfl⟩ := isUnit_of_mul_isUnit_left h
    have hb := ((transportSign_iff_exists_ray (U0 := triangleSectionSubmodule d)
      (T0 := triangleTargetSubmodule d) τ).1 hσ).2.1
    rwa [show triangleScalingOperator r K 1 = triangleOperator r K from
      hK.triangleOperator_scaled_one hr] at hb
  · exact absurd h not_isUnit_zero

end Analysis

/-- The sign of the gluing of two framings is a unit. -/
theorem isUnit_gluingSign {b b' : StripBorder d} {z : ℤ} (h : IsUnit z) :
    IsUnit (StripRep.gluingSign b b' z) := by
  unfold StripRep.gluingSign
  split
  exacts [h, (isUnit_one.neg.pow _).mul h]

section Splicing

variable [T2Space X] {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X}
  {b b' : StripBorder d} {R : ℝ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **Spliced borders frame** the operator of a triangle with a disk far out at the first corner. -/
theorem exists_isFraming_glueIncoming (hF : F.ExtendsLocally) {x' x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)}
    {v : ↥(Tα ∩ Tγ)} {φ : WhitneyClass Tα Tβ (x' : X) x} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
    (hJ : IsTamedPath Tα Tβ Jab) (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr' : r'.IsOver φ)
    (hr : IsOverTriangle r K ψ) (hst' : r'.IsStaticBeyond R)
    (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hseam : ∀ t ∈ Icc (0 : ℝ) 1, r'.frame (t, R) = r.frame (t, -R))
    (hb' : b'.IsFraming (r'.operator Jab) (stripSections d) (stripTargets d) (stripForms d))
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x' : X) y v,
      IsOverTriangle (glueIncoming r' r T) K χ →
        ((incomingBorder b' T).append b).IsFraming (triangleOperator (glueIncoming r' r T) K)
          (triangleSections d) (triangleTargets d) (triangleForms d) := by
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion d
  obtain ⟨sgn, hsgn⟩ := exists_isTriangleSignSystem hs hins
  obtain ⟨o, ho⟩ := exists_triangleDeterminantOrientation hF hsgn.isModelSign
  obtain ⟨T₀, h⟩ := (hasTriangleGlueLaws hF hs hsgn).incoming Jab Jbc Jac φ ψ K r' r b' b R hJ hK
    hr' hr hst' hst hseam hb' hb
  refine ⟨T₀, fun T hT χ hχ => isFraming_of_isUnit_sign (sgn := sgn) (F := F) hK hχ ?_⟩
  rw [h T hT χ hχ, ← ho]
  exact isUnit_gluingSign ((Int.isUnit_iff.2 (orientationSign_eq_one_or hJ hF.1 hr'
    hs.isModelSign hb')).mul (Int.isUnit_iff.2 (o.eq_one_or ψ K r b ⟨hK, hr, hb⟩)))

/-- **Spliced borders frame** the operator of a triangle with a disk far out at the last corner. -/
theorem exists_isFraming_glueOutgoing (hF : F.ExtendsLocally) {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)}
    {v v' : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
    {φ : WhitneyClass Tα Tγ (v : X) v'} (hJ : IsTamedPath Tα Tγ Jac)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ t ∈ Icc (0 : ℝ) 1, r.frame (t, R) = r'.frame (t, -R))
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (r'.operator Jac) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y v',
      IsOverTriangle (glueOutgoing r r' T) K χ →
        (b.append (outgoingBorder b' T)).IsFraming (triangleOperator (glueOutgoing r r' T) K)
          (triangleSections d) (triangleTargets d) (triangleForms d) := by
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion d
  obtain ⟨sgn, hsgn⟩ := exists_isTriangleSignSystem hs hins
  obtain ⟨o, ho⟩ := exists_triangleDeterminantOrientation hF hsgn.isModelSign
  obtain ⟨T₀, h⟩ := (hasTriangleGlueLaws hF hs hsgn).outgoing Jab Jbc Jac ψ φ K r r' b b' R hJ hK
    hr hr' hst hst' hseam hb hb'
  refine ⟨T₀, fun T hT χ hχ => isFraming_of_isUnit_sign (sgn := sgn) (F := F) hK hχ ?_⟩
  rw [h T hT χ hχ, ← ho]
  exact isUnit_gluingSign ((Int.isUnit_iff.2 (o.eq_one_or ψ K r b ⟨hK, hr, hb⟩)).mul
    (Int.isUnit_iff.2 (orientationSign_eq_one_or hJ hF.2.2 hr' hs.isModelSign hb')))

/-- **Spliced borders frame** the operator of a triangle with a disk far out at the middle
corner. -/
theorem exists_isFraming_glueCorner (hF : F.ExtendsLocally) {x : ↥(Tα ∩ Tβ)} {y' y : ↥(Tβ ∩ Tγ)}
    {v : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {φ : WhitneyClass Tβ Tγ (y' : X) y}
    (hJ : IsTamedPath Tβ Tγ Jbc) (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ t ∈ Icc (0 : ℝ) 1, r'.frame (t, R) = (cornerRep r K).frame (t, -R))
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (r'.operator Jbc) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y' v,
      IsOverTriangle (glueCorner r r' Jbc T) K χ →
        ((cornerBorder r' Jbc b' T).append b).IsFraming (triangleOperator (glueCorner r r' Jbc T) K)
          (triangleSections d) (triangleTargets d) (triangleForms d) := by
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion d
  obtain ⟨sgn, hsgn⟩ := exists_isTriangleSignSystem hs hins
  obtain ⟨o, ho⟩ := exists_triangleDeterminantOrientation hF hsgn.isModelSign
  obtain ⟨T₀, h⟩ := (hasTriangleGlueLaws hF hs hsgn).corner Jab Jbc Jac ψ φ K r r' b b' R hJ hK
    hr hr' hst hst' hseam hb hb'
  refine ⟨T₀, fun T hT χ hχ => isFraming_of_isUnit_sign (sgn := sgn) (F := F) hK hχ ?_⟩
  rw [h T hT χ hχ, ← ho]
  exact isUnit_gluingSign ((isUnit_one.neg.pow _).mul ((Int.isUnit_iff.2
    (orientationSign_eq_one_or hJ hF.2.1 hr' hs.isModelSign hb')).mul
      (Int.isUnit_iff.2 (o.eq_one_or ψ K r b ⟨hK, hr, hb⟩))))

end Splicing

variable {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {sgn : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
    TriangleClass Tα Tβ Tγ (x : X) y v → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X →
      StripRep d X → StripBorder d → ℤ}
  (hF : F.ExtendsLocally) (hT : ∀ K ∈ 𝒦, IsTamedTriangleFamily Tα Tβ Tγ K)
include hF hT

/-- **A coherent system of orientations of triangles is a choice of orientations of the determinant
lines**: there is exactly one such that every framing with the sign `σ` induces `σ` times the chosen
orientation. -/
theorem IsTriangleDetOrientation.existsUnique_triangleSection
    (h : IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sgn) :
    ∃! ν : TriangleSection 𝒦 s, ν.IsOf sgn := by
  have key ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (hψ : s ψ) :
      ∃ ν : ∀ K r, Ray ℝ (TriangleLine K r), ∀ K r b, IsFramingOver 𝒦 ψ K r b →
        ∀ σ : ℤˣ, sgn ψ K r b = σ ↔ IsInducedBy b (σ • ν K r) := by
    obtain ⟨ν, hν, -⟩ := (forall_detLineSign_iff_exists_ray 𝒦 ψ (sgn := sgn ψ)
      fun K r b hb => h.eq_one_or ψ K r b hψ hb).1 fun K r b K' r' b' σ hσ =>
        h.eq_mul ψ K r b K' r' b' σ hψ hσ
    exact ⟨ν, hν⟩
  choose ν hν using key
  refine ⟨fun x y v ψ K r hψ hK hr => ν ψ hψ K r,
    fun x y v ψ K r b hψ hK hr hb => hν ψ hψ K r b hb, fun ν' hν' => ?_⟩
  funext x y v ψ K r hψ hK hr
  obtain ⟨b, hb⟩ := (triangleSpaces d).exists_framing ((hT K hK).realises hF hr)
    ((hT K hK).isFredholm hF hr)
  have hb' : IsFramingOver 𝒦 ψ K r b := ⟨hK, hr, hb⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, sgn ψ K r b = σ := by
    rcases h.eq_one_or ψ K r b hψ hb' with h | h
    exacts [⟨1, h⟩, ⟨-1, h⟩]
  exact smul_left_cancel σ (((hν' ψ K r b hψ hK hr hb' σ).1 hσ).unique hb
    ((hν ψ hψ K r b hb' σ).1 hσ))

variable [T2Space X] {ν : TriangleSection 𝒦 s} {νab : LineSection 𝒥ab Tα Tβ}
  {νbc : LineSection 𝒥bc Tβ Tγ} {νac : LineSection 𝒥ac Tα Tγ}
  (hTab : ∀ J ∈ 𝒥ab, IsTamedPath Tα Tβ J) (hTbc : ∀ J ∈ 𝒥bc, IsTamedPath Tβ Tγ J)
  (hTac : ∀ J ∈ 𝒥ac, IsTamedPath Tα Tγ J)
  (hab : νab.IsOf oab) (hbc : νbc.IsOf obc) (hac : νac.IsOf oac)
include hTab hTbc hTac hab hbc hac

/-- The orientations of a coherent system of orientations of triangles are coherent. -/
theorem TriangleSection.IsOf.isCoherent (hν : ν.IsOf sgn)
    (h : IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sgn) :
    ν.IsCoherent νab νbc νac Jab Jbc Jac where
  isContinuousAt x y v ψ K r hψ hr hK hc := (isContinuousAt_triangle_iff_transport hF
    (fun τ hτ => ⟨hT _ (hr τ hτ).1, (hr τ hτ).2⟩) hK hc _).2 fun t f g σ ρ hf hg htr hσ => by
      have hk : ContinuousOn (fun τ : ℝ => τ * t) (Icc 0 1) := by fun_prop
      have hm : MapsTo (fun τ : ℝ => τ * t) (Icc 0 1) (Icc 0 1) := fun τ hτ =>
        ⟨mul_nonneg hτ.1 t.2.1, mul_le_one₀ hτ.2 t.2.1 t.2.2⟩
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have hf' : IsFramingOver 𝒦 ψ (K 0) (r 0) f := ⟨(hr 0 h0).1, (hr 0 h0).2, hf⟩
      have hg' : IsFramingOver 𝒦 ψ (K t) (r t) g := ⟨(hr t t.2).1, (hr t t.2).2, hg⟩
      have hs := h.eq_mul ψ _ _ _ _ _ _ ρ hψ (.deform (fun τ => K (τ * t)) (fun τ => r (τ * t)) f g
        ρ (fun τ hτ => hr _ (hm hτ)) (hK.comp hk hm) (hc.comp hk hm) (by rwa [zero_mul])
        (by rwa [one_mul]) htr)
      simp only [zero_mul, one_mul] at hs
      rw [(hν ψ _ _ f hψ _ _ hf' σ).2 hσ, ← Units.val_mul, mul_comm] at hs
      exact (hν ψ _ _ g hψ _ _ hg' _).1 hs
  reframe x y v ψ K r r' b hψ hK hr hr' σ hm hop hb hb' hσ := (hν ψ K r' _ hψ hK hr' hb' σ).1 (by
    rw [h.eq_mul ψ K r b K r' _ 1 hψ (.reframe K r r' b hb hb' hm hop), Units.val_one, one_mul]
    exact (hν ψ K r b hψ hK hr hb σ).2 hσ)
  glue_incoming x' x y v φ ψ K r' r b' b R hψ hJ hr' hK hr σ' σ hst' hst hseam hb' hb hσ' hσ := by
    obtain ⟨T₀, hT₀⟩ := h.glue_incoming φ ψ K r' r b' b R hψ hJ hr' hst' hb' hb hst hseam
    obtain ⟨T₁, hT₁⟩ := exists_isFraming_glueIncoming hF (hTab _ hJ) (hT K hK) hr' hr hst' hst hseam
      hb' hb.2.2
    refine ⟨max T₀ T₁, fun T hTm χ hχ hov => (hν χ K _ _ hχ hK hov
      ⟨hK, hov, hT₁ T (le_of_max_le_right hTm) χ hov⟩ _).1 ?_⟩
    rw [hT₀ T (le_of_max_le_left hTm) χ hχ hov, gluingSign_eq_pow fun hd =>
      even_of_isFraming_triangle_dim_zero hd (isLinearMap_triangleOperator r K) hb.2.2,
      (hν ψ K r b hψ hK hr hb σ).2 hσ, (hab φ Jab r' b' hJ hr' hb' σ').2 hσ']
    push_cast
    ring
  glue_outgoing x y v v' ψ φ K r r' b b' R hψ hJ hr' hK hr σ σ' hst' hst hseam hb' hb hσ hσ' := by
    obtain ⟨T₀, hT₀⟩ := h.glue_outgoing ψ φ K r r' b b' R hψ hJ hr' hst' hb' hb hst hseam
    obtain ⟨T₁, hT₁⟩ := exists_isFraming_glueOutgoing hF (hTac _ hJ) (hT K hK) hr hr' hst hst' hseam
      hb.2.2 hb'
    refine ⟨max T₀ T₁, fun T hTm χ hχ hov => (hν χ K _ _ hχ hK hov
      ⟨hK, hov, hT₁ T (le_of_max_le_right hTm) χ hov⟩ _).1 ?_⟩
    rw [hT₀ T (le_of_max_le_left hTm) χ hχ hov, gluingSign_eq_pow fun hd =>
      IsFraming.even_of_dim_zero hd (isLinearMap_operator r' Jac) hb',
      (hν ψ K r b hψ hK hr hb σ).2 hσ, (hac φ Jac r' b' hJ hr' hb' σ').2 hσ']
    push_cast
    ring
  exists_degree := by
    obtain ⟨degree, hd, hc⟩ := h.exists_degree
    refine ⟨degree, hd, fun x y' y v ψ φ K r r' b b' R hψ hJ hr' hK hr σ σ' hst' hst hseam hb' hb hσ
      hσ' => ?_⟩
    obtain ⟨T₀, hT₀⟩ := hc ψ φ K r r' b b' R hψ hJ hr' hst' hb' hb hst hseam
    obtain ⟨T₁, hT₁⟩ := exists_isFraming_glueCorner hF (hTbc _ hJ) (hT K hK) hr hr' hst hst' hseam
      hb.2.2 hb'
    refine ⟨max T₀ T₁, fun T hTm χ hχ hov => (hν χ K _ _ hχ hK hov
      ⟨hK, hov, hT₁ T (le_of_max_le_right hTm) χ hov⟩ _).1 ?_⟩
    rw [hT₀ T (le_of_max_le_left hTm) χ hχ hov, gluingSign_eq_pow fun hd =>
      even_of_isFraming_triangle_dim_zero hd (isLinearMap_triangleOperator r K) hb.2.2,
      (hν ψ K r b hψ hK hr hb σ).2 hσ, (hbc φ Jbc r' b' hJ hr' hb' σ').2 hσ']
    push_cast
    ring

/-- Coherent orientations of the determinant lines are those of a coherent system. -/
theorem TriangleSection.IsCoherent.exists_isOf (h : ν.IsCoherent νab νbc νac Jab Jbc Jac) :
    ∃ sgn, IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sgn ∧ ν.IsOf sgn := by
  classical
  let sgn ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
      (r : StripRep d X) (b : StripBorder d) : ℤ :=
    if ∃ (hψ : s ψ) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ), IsInducedBy b (ν ψ K r hψ hK hr)
      then 1 else -1
  have key ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
      {r : StripRep d X} {b : StripBorder d} (hψ : s ψ) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
      (hb : IsFramingOver 𝒦 ψ K r b) (σ : ℤˣ) :
      sgn ψ K r b = σ ↔ IsInducedBy b (σ • ν ψ K r hψ hK hr) := by
    obtain ⟨ρ, hρ⟩ := exists_isInducedBy_smul hb.2.2 (ν ψ K r hψ hK hr)
    have h1 := isInducedBy_smul_iff_eq hb.2.2 hρ 1
    rw [one_smul] at h1
    rw [isInducedBy_smul_iff_eq hb.2.2 hρ]
    have h2 : sgn ψ K r b = if 1 = ρ then 1 else -1 := if_congr
      ⟨fun ⟨_, _, _, h⟩ => h1.1 h, fun h => ⟨hψ, hK, hr, h1.2 h⟩⟩ rfl rfl
    have h3 : ∀ σ ρ : ℤˣ, (if 1 = ρ then (1 : ℤ) else -1) = σ ↔ σ = ρ := by decide
    rw [h2, h3]
  have hex ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
      {r : StripRep d X} {b : StripBorder d} (hψ : s ψ) (hb : IsFramingOver 𝒦 ψ K r b) :
      ∃ σ : ℤˣ, sgn ψ K r b = σ ∧ IsInducedBy b (σ • ν ψ K r hψ hb.1 hb.2.1) := by
    obtain ⟨ρ, hρ⟩ := exists_isInducedBy_smul hb.2.2 (ν ψ K r hψ hb.1 hb.2.1)
    exact ⟨ρ, (key hψ hb.1 hb.2.1 hb ρ).2 hρ, hρ⟩
  refine ⟨sgn,
    { eq_one_or := fun x y v ψ K r b hψ hb => ?_
      eq_mul := fun x y v ψ K r b K' r' b' σ hψ hσ => ?_
      glue_incoming := fun x' x y v φ ψ K r' r b' b R hψ hJ hr' hst' hb' hb hst hseam => ?_
      glue_outgoing := fun x y v v' ψ φ K r r' b b' R hψ hJ hr' hst' hb' hb hst hseam => ?_
      exists_degree := ?_ },
    fun x y v ψ K r b hψ hK hr hb σ => key hψ hK hr hb σ⟩
  · obtain ⟨σ, hσ, -⟩ := hex hψ hb
    rw [hσ]
    exact Int.isUnit_iff.1 σ.isUnit
  · induction hσ with
    | compare K r b b' σ hb hb' hσ =>
      obtain ⟨τ, hτ, h1⟩ := hex hψ hb
      rw [hτ, ← Units.val_mul]
      refine (key hψ hb.1 hb.2.1 hb' _).2 ?_
      rw [← smul_smul]
      exact (isInducedBy_smul_iff hb.2.2 hb'.2.2 h1 σ).2 hσ
    | deform K r b b' σ hr hK hc hb hb' hσ =>
      obtain ⟨τ, hτ, h1⟩ := hex hψ hb
      have h2 := (isContinuousAt_triangle_iff_transport hF
        (fun τ hτ => ⟨hT _ (hr τ hτ).1, (hr τ hτ).2⟩) hK hc _).1
          (h.isContinuousAt ψ K r hψ hr hK hc) 1 b b' τ σ hb.2.2 hb'.2.2 (by
            simpa only [Icc.coe_one, mul_one] using hσ) h1
      rw [hτ, ← Units.val_mul, mul_comm]
      exact (key hψ hb'.1 hb'.2.1 hb' _).2 h2
    | reframe K r r' b hb hb' hm hop =>
      obtain ⟨τ, hτ, h1⟩ := hex hψ hb
      rw [hτ, Units.val_one, one_mul]
      exact (key hψ hb'.1 hb'.2.1 hb' τ).2
        (h.reframe ψ K r r' b hψ hb.1 hb.2.1 hb'.2.1 τ hm hop hb hb' h1)
    | trans K K' K'' r r' r'' b b' b'' σ σ' _ _ ih ih' =>
      rw [ih', ih, Units.val_mul]
      ring
  · obtain ⟨σ, hσ, h1⟩ := hex hψ hb
    obtain ⟨σ', hσ', h1'⟩ : ∃ σ' : ℤˣ, oab.sign φ Jab r' b' = σ' ∧
        IsInducedBy b' (σ' • νab φ Jab r' hJ hr') := by
      obtain ⟨σ', hσ'⟩ := exists_sign_eq oab hJ hr' hb'
      exact ⟨σ', hσ', (hab φ Jab r' b' hJ hr' hb' σ').1 hσ'⟩
    obtain ⟨T₀, hT₀⟩ := h.glue_incoming φ ψ K r' r b' b R hψ hJ hr' hb.1 hb.2.1 σ' σ hst' hst hseam
      hb' hb h1' h1
    obtain ⟨T₁, hT₁⟩ := exists_isFraming_glueIncoming hF (hTab _ hJ) (hT K hb.1) hr' hb.2.1 hst' hst
      hseam hb' hb.2.2
    refine ⟨max T₀ T₁, fun T hTm χ hχ hov => ((key hχ hb.1 hov
      ⟨hb.1, hov, hT₁ T (le_of_max_le_right hTm) χ hov⟩ _).2
        (hT₀ T (le_of_max_le_left hTm) χ hχ hov)).trans ?_⟩
    rw [gluingSign_eq_pow fun hd => even_of_isFraming_triangle_dim_zero hd
      (isLinearMap_triangleOperator r K) hb.2.2, hσ, hσ']
    push_cast
    ring
  · obtain ⟨σ, hσ, h1⟩ := hex hψ hb
    obtain ⟨σ', hσ', h1'⟩ : ∃ σ' : ℤˣ, oac.sign φ Jac r' b' = σ' ∧
        IsInducedBy b' (σ' • νac φ Jac r' hJ hr') := by
      obtain ⟨σ', hσ'⟩ := exists_sign_eq oac hJ hr' hb'
      exact ⟨σ', hσ', (hac φ Jac r' b' hJ hr' hb' σ').1 hσ'⟩
    obtain ⟨T₀, hT₀⟩ := h.glue_outgoing ψ φ K r r' b b' R hψ hJ hr' hb.1 hb.2.1 σ σ' hst' hst hseam
      hb' hb h1 h1'
    obtain ⟨T₁, hT₁⟩ := exists_isFraming_glueOutgoing hF (hTac _ hJ) (hT K hb.1) hb.2.1 hr' hst hst'
      hseam hb.2.2 hb'
    refine ⟨max T₀ T₁, fun T hTm χ hχ hov => ((key hχ hb.1 hov
      ⟨hb.1, hov, hT₁ T (le_of_max_le_right hTm) χ hov⟩ _).2
        (hT₀ T (le_of_max_le_left hTm) χ hχ hov)).trans ?_⟩
    rw [gluingSign_eq_pow fun hd => IsFraming.even_of_dim_zero hd (isLinearMap_operator r' Jac) hb',
      hσ, hσ']
    push_cast
    ring
  · obtain ⟨degree, hd, hc⟩ := h.exists_degree
    refine ⟨degree, hd, fun x y' y v ψ φ K r r' b b' R hψ hJ hr' hst' hb' hb hst hseam => ?_⟩
    obtain ⟨σ, hσ, h1⟩ := hex hψ hb
    obtain ⟨σ', hσ', h1'⟩ : ∃ σ' : ℤˣ, obc.sign φ Jbc r' b' = σ' ∧
        IsInducedBy b' (σ' • νbc φ Jbc r' hJ hr') := by
      obtain ⟨σ', hσ'⟩ := exists_sign_eq obc hJ hr' hb'
      exact ⟨σ', hσ', (hbc φ Jbc r' b' hJ hr' hb' σ').1 hσ'⟩
    obtain ⟨T₀, hT₀⟩ := hc ψ φ K r r' b b' R hψ hJ hr' hb.1 hb.2.1 σ σ' hst' hst hseam hb' hb h1 h1'
    obtain ⟨T₁, hT₁⟩ := exists_isFraming_glueCorner hF (hTbc _ hJ) (hT K hb.1) hb.2.1 hr' hst hst'
      hseam hb.2.2 hb'
    refine ⟨max T₀ T₁, fun T hTm χ hχ hov => ((key hχ hb.1 hov
      ⟨hb.1, hov, hT₁ T (le_of_max_le_right hTm) χ hov⟩ _).2
        (hT₀ T (le_of_max_le_left hTm) χ hχ hov)).trans ?_⟩
    rw [gluingSign_eq_pow fun hd => even_of_isFraming_triangle_dim_zero hd
      (isLinearMap_triangleOperator r K) hb.2.2, hσ, hσ']
    push_cast
    ring

/-- **The coherent systems of orientations of triangles are the coherent orientations of the
determinant line bundles.** -/
theorem TriangleSection.isCoherent_iff_exists : ν.IsCoherent νab νbc νac Jab Jbc Jac ↔
    ∃ sgn, IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sgn ∧ ν.IsOf sgn :=
  ⟨fun h => h.exists_isOf hF hT hTab hTbc hTac hab hbc hac, fun ⟨_, h, hν⟩ =>
    hν.isCoherent hF hT hTab hTbc hTac hab hbc hac h⟩

/-- **The coherent systems of orientations of triangles**, as structures of signs, are the coherent
orientations of the determinant line bundles. -/
theorem TriangleSection.isCoherent_iff_exists_triangleOrientation :
    ν.IsCoherent νab νbc νac Jab Jbc Jac ↔
      ∃ o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 ∅ s, ν.IsOf o.sign :=
  (isCoherent_iff_exists hF hT hTab hTbc hTac hab hbc hac).trans
    ⟨fun ⟨sgn, h, hν⟩ => ⟨⟨sgn, h, fun _ _ _ _ _ _ _ _ _ _ _ _ hx => hx.elim⟩, hν⟩,
      fun ⟨o, hν⟩ => ⟨o.sign, o.isCoherent, hν⟩⟩

end Manifold

section Circles

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [T2Space (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {s : ∀ ⦃x y v : SymmetricProductSpace S d⦄,
    TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v → Prop}

/-- **The coherent systems of orientations of the triangles of three families of circles** are the
coherent orientations of the determinant lines over their classes of Whitney triangles: each system
has exactly one choice of orientations, and these choices are the coherent ones.  The circles are
smooth, cross pairwise and have no point in common, and the almost complex structures are tamed. -/
theorem isCoherent_iff_exists_of_isCurveFamily (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hno : torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅)
    (hTab : ∀ J ∈ 𝒥ab, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (hTbc : ∀ J ∈ 𝒥bc, IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J)
    (hTac : ∀ J ∈ 𝒥ac, IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J)
    (hT : ∀ K ∈ 𝒦,
      IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K)
    (oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
    (obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c)))
    (oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c)))
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    (∀ sgn, IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sgn →
      ∃! ν : TriangleSection 𝒦 s, ν.IsOf sgn) ∧
    ∀ νab νbc νac, νab.IsOf oab → νbc.IsOf obc → νac.IsOf oac → ∀ ν : TriangleSection 𝒦 s,
      ν.IsCoherent νab νbc νac Jab Jbc Jac ↔
        ∃ sgn, IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sgn ∧ ν.IsOf sgn := by
  obtain ⟨F, hF⟩ := exists_framedTriple ha hb hc hab hbc hac has hbs hcs hno
  exact ⟨fun _ h => h.existsUnique_triangleSection hF hT, fun _ _ _ h h' h'' _ =>
    TriangleSection.isCoherent_iff_exists hF hT hTab hTbc hTac h h' h''⟩

end Circles

end FarFloer.ContactIndependence
