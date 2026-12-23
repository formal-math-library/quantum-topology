/-
Zeros of the glued equation and triangles of a space near a splice.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleClose
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSectionExists
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued
import Canon.Lemmas.FloerAnalysis.TRI.ZeroTriangle

/-!
# The triangles of a space and the zeros of the glued equation

For an arbitrary family over the triangle with coefficients in the glued chart family, a small
zero of the glued equation is a holomorphic triangle, so a space that has all holomorphic
triangles near the splice contains it; the triangles in the class of the splice are such a space.
Conversely a triangle of a piece with small reading in the glued family is a zero.  These are the
hypotheses of existence and of uniqueness of glued triangles.

## Main results

* `FloerAnalysis.exists_member_of_glued_zero`: zeros give members.
* `FloerAnalysis.exists_mem_triangleModuli_of_close`: the triangles of the spliced class.
* `FloerAnalysis.exists_section_of_member`: members give zeros.
* `FloerAnalysis.exists_spliced_and_eq_of_centre`: existence and uniqueness of glued triangles.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer MeasureTheory

noncomputable section

namespace FloerAnalysis

open Punctured

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X} {x y v z : X} {ρ R r : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {C : Bool → Finset ℝ}
  {hC : ∀ k, IsSpaced (C k)} {A : Type*} {ev : A → C(closedBall (0 : ℂ) 1, X)}

/-- The triangles of a space `A` near the splice of `u₀` and `D` at the time `2T`: every
holomorphic triangle there is a member. -/
def HasCloseTriangles (Tα Tβ Tγ : Set X) (x y z : X) (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (ev : A → C(closedBall (0 : ℂ) 1, X)) (u₀ D : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u, IsWhitneyTriangle Tα Tβ Tγ x y z u →
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) →
    (∀ w ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) w Complex.I =
      J w (diskExtension u w)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) w (1 : ℂ))) →
    (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
      dist (u (GLUB.stripPointIn s t)) (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
        (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
    ∃ a, ev a = u

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (hJ : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
  (hr : r < ρ) (hC₁ : C false = {0}) (hC₂ : C true = ∅)
  (hJsq : ∀ w ∈ ball (0 : ℂ) 1, ∀ (q : X) (t : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
    J w q (J w q t) = -t)

include hJ hr hC₁ hC₂ hJsq

/-- **Zeros give members.**  A small zero of the glued equation near the splice is read by a
member of a space with all holomorphic triangles near the splice. -/
theorem exists_member_of_glued_zero (hp : 2 < p) (hp' : p ≠ ⊤) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tβ ∩ Tγ) (hz : z ∈ Tα ∩ Tγ) {u₀ D : C(closedBall (0 : ℂ) 1, X)}
    (hab : ∀ᶠ T in atTop, ∃ R', IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hA : HasCloseTriangles Tα Tβ Tγ x y z J ev u₀ D) :
    ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hN.isSpaced hC) p), (∀ q, ‖rep ξ q‖ ≤ r) →
      gluedEquation Φ₁ Φ₂ J T ξ = 0 →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        dist (glueTop T Φ₁ Φ₂ (((s : ℝ), t), rep ξ ((s : ℝ), t)))
          (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
            (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      ∃ a, ∀ q ∈ triangleStrip, stripForm (ev a) q = glueTop T Φ₁ Φ₂ (q, rep ξ q) := by
  obtain ⟨e, he, T₀, hclose⟩ := hA
  obtain ⟨T₁, hab⟩ := eventually_atTop.1 (hab.and (eventually_ge_atTop (R + 1)))
  refine ⟨e, he, max T₀ T₁, fun T hT hN ξ hξ hop hdist => ?_⟩
  obtain ⟨⟨R', hab⟩, hTR⟩ := hab T ((le_max_right _ _).trans hT.le)
  have key : ∀ (C' : Finset ℝ) (h : IsSpaced C') (ξ : PuncturedSections d h p), C' = {0} →
      (∀ q, ‖rep ξ q‖ ≤ r) → gluedEquation Φ₁ Φ₂ J T ξ = 0 →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        dist (glueTop T Φ₁ Φ₂ (((s : ℝ), t), rep ξ ((s : ℝ), t)))
          (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
            (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      ∃ a, ∀ q ∈ triangleStrip, stripForm (ev a) q = glueTop T Φ₁ Φ₂ (q, rep ξ q) := by
    rintro C' h ξ rfl hξ hop hdist
    obtain ⟨u, hu, hsm, heq, hsec⟩ := exists_triangle_of_zero hp hp'
      (hJ.isTriangleChart_glue hTR) hab hJsq hx hy hz ⟨r, hr, hξ⟩ hop
    obtain ⟨a, ha⟩ := hclose T ((le_max_left _ _).trans_lt hT) u hu hsm heq fun s t hst => by
      rw [GLUB.apply_stripPointIn, hsec.2 _ hst]
      exact hdist s t hst
    exact ⟨a, fun q hq => ha ▸ hsec.2 q hq⟩
  exact key _ _ ξ (by simp [gluePunctures, hC₁, hC₂]) hξ hop hdist

/-- **Members give zeros.**  A triangle of a piece with small reading in the glued family is a
section that solves the glued equation. -/
theorem exists_section_of_member {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {e : X → E} {T₀' T₁' : Set X}
    (he : IsStripTarget (E := Fin d → ℂ) T₀' T₁' e) (hp' : p ≠ ⊤)
    (hA : ∀ a, IsWhitneyTriangle Tα Tβ Tγ x y z (ev a) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension (ev a)) puncturedTriangle ∧
      (∀ w ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension (ev a)) w Complex.I =
          J w (diskExtension (ev a) w)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension (ev a)) w (1 : ℂ))) ∧
      ∃ K > 0, IsPieceTriangle e x y z K (ev a)) :
    ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : A),
      (∀ q ∈ triangleStrip, (q, stripForm (ev a) q) ∈ glueTopSet T R W₁ W₂ ∧
        ‖glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q)‖ ≤ r) →
      ∃ ξ : PuncturedSections d (hN.isSpaced hC) p,
        EqOn (rep ξ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q)) triangleStrip ∧
        gluedEquation Φ₁ Φ₂ J T ξ = 0 := by
  refine ⟨R + 1, fun T hT hN a hread => ?_⟩
  have key : ∀ (C' : Finset ℝ) (h : IsSpaced C'), C' = {0} → ∃ ξ : PuncturedSections d h p,
      EqOn (rep ξ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q)) triangleStrip ∧
        gluedEquation Φ₁ Φ₂ J T ξ = 0 := by
    rintro C' h rfl
    obtain ⟨hW, hsm, heq, K, hK, hu⟩ := hA a
    exact (hJ.isTriangleChart_glue hT.le).exists_section_of_pieceTriangle he hp' hr hK hJsq hW
      hsm heq hu hread
  exact key _ _ (by simp [gluePunctures, hC₁, hC₂])

omit hJ hr hC₁ hC₂ hJsq

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
open CloseMaps in
/-- **The triangles of the spliced class.**  Every holomorphic triangle near the splice is in the
space of the class of the triangle spliced with the disc. -/
theorem exists_mem_triangleModuli_of_close [CompactSpace X] {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Tα, Tβ, Tγ] N) (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    {u₀ D : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u₀)
    (hD : IsWhitneyDisk Tα Tγ v z D) :
    HasCloseTriangles Tα Tβ Tγ x y z J
      (Subtype.val : triangleModuli 𝓘(ℝ, Fin d → ℂ) J
        (spliceThird (Quot.mk _ ⟨u₀, hu⟩) (Quot.mk _ ⟨D, hD⟩) :
          TriangleClass Tα Tβ Tγ x y z) → C(closedBall (0 : ℂ) 1, X)) u₀ D := by
  obtain ⟨e, he, T₀, hT₀⟩ := exists_triangleClass_eq_spliceThird hN hopen hdiag hu hD
  exact ⟨e, he, T₀, fun T hT u hW hsm heq hclose =>
    ⟨⟨u, hW, hT₀ T hT u hW hclose, hsm, heq⟩, rfl⟩⟩

/-- **Existence and uniqueness of glued triangles.**  In joined charts, with glued zeros, a space
of triangles of pieces that has all holomorphic triangles near the splice and a centre that is
near the disc the pairing of the weight of the normalisation with differences of readings has,
at every late time, exactly one triangle spliced there with centred disc. -/
theorem exists_spliced_and_eq_of_centre {G : Bool → Type*}
    [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)] [Subsingleton (G false)]
    {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
    {u₀ D : C(closedBall (0 : ℂ) 1, X)}
    (hJ : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hC₁ : C false = {0}) (hC₂ : C true = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
    (hsol₁ : ∀ q ∈ triangleStrip, stripForm u₀ q = Φ₁ (q, rep (P false).sol q))
    (hsol₂ : ∀ q ∈ strip, stripForm D q = Φ₂ (q, rep (P true).sol q))
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJsq : ∀ w ∈ ball (0 : ℂ) 1, ∀ (q : X) (t : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J w q (J w q t) = -t)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ) (hz : z ∈ Tα ∩ Tγ)
    (hu₀ : IsWhitneyTriangle Tα Tβ Tγ x y v u₀) (hglue : HasGluedZeros P Φ₁ Φ₂ J)
    (hab : ∀ᶠ T in atTop, ∃ R', IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hnear : HasCloseTriangles Tα Tβ Tγ x y z J ev u₀ D) (hev : Function.Injective ev)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : X → E}
    {T₀' T₁' : Set X} (he : IsStripTarget (E := Fin d → ℂ) T₀' T₁' e)
    (hA : ∀ a, IsWhitneyTriangle Tα Tβ Tγ x y z (ev a) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension (ev a)) puncturedTriangle ∧
      (∀ w ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension (ev a)) w Complex.I =
          J w (diskExtension (ev a) w)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension (ev a)) w (1 : ℂ))) ∧
      ∃ K > 0, IsPieceTriangle e x y z K (ev a))
    {Φc : A → ℝ → ℝ} {ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ} {R' ε' : ℝ} (hε' : 0 < ε')
    (hsupp : ∀ q ∉ Ioo (0 : ℝ) 1 ×ˢ Icc (-R') R', ψ q = 0)
    (hid : ∀ (a : A) (b : ℝ) (g : ℝ × ℝ → X),
      (∀ (s : Icc (0 : ℝ) 1) t, g ((s : ℝ), t) = ev a (GLUB.stripPointIn s (t + b))) →
      (∀ (s : Icc (0 : ℝ) 1) t, |t| ≤ R' → dist (g ((s : ℝ), t)) (stripForm D ((s : ℝ), t)) < ε') →
      Φc a b = ∫ q in strip, ψ q (Ψ₂ (q, g q) - Ψ₂ (q, stripForm D q)))
    (hfun : ∀ ξ, (P true).functional ξ = 0 ↔ ∫ q in strip, ψ q (rep ξ q) = 0) :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a,
      GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
        (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a (GLUB.stripPointIn s t)) ∧
      Φc a T = 0) ∧
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a',
      GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a (GLUB.stripPointIn s t)) →
        Φc a T = 0 →
      GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a' (GLUB.stripPointIn s t)) →
        Φc a' T = 0 → a = a' :=
  have hcen := exists_centre_iff hJ hr hC₁ hC₂ hrad hsol₂ hε' hsupp hid hfun
  ⟨exists_spliced_of_centre hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ hp hp' hu₀ hglue (fun a => (hA a).1)
      (exists_member_of_glued_zero (hC := hC) hJ hr hC₁ hC₂ hJsq hp hp' hx hy hz hab hnear) hcen,
    exists_forall_eq_of_centre hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ hp hp' hglue hev
      (fun a => (hA a).1) (exists_section_of_member (hC := hC) hJ hr hC₁ hC₂ hJsq he hp' hA) hcen⟩

end FloerAnalysis
