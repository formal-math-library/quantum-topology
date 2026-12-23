/-
Nearly symmetric families over the triangle are tamed.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedRepresentatives
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Class
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndCoordinates

/-!
# Nearly symmetric families over the triangle are tamed

Off the open set `V` the form of the metric, summed over the factors of the point, tames all the
members of a nearly symmetric family over the triangle at once and vanishes on the tori of smooth
circles; in `V` they are `i`.  Far out at the three ends the family is the path of that vertex at
the abscissa of the strip.  So nearly symmetric families are among the tamed ones, with the paths
of the data at their ends.

## Main results

* `FarFloer.Signs.exists_endPaths_of_ends`: the paths at the three ends.
* `FarFloer.Signs.isTamedTriangleFamily_of_ends`: families with one form at every point.
* `FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily`: the family is tamed.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open HeegaardFloer.ClassMaslov
open FarFloer.ContactIndependence (triangleStrip cornerPoint add_one_ne_zero
  halfPlanePoint_cornerPoint)

noncomputable section

namespace FarFloer.Signs

section Ends

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (hin : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → K z = Jab (stripCoordinate z))
  (hcor : ∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
    K z = Jbc (stripCoordinate (Complex.I * z)))
  (hout : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → K z = Jac (stripCoordinate z))
include hin hcor hout

/-- **The paths at the ends.**  Beyond some time a family that is a path in each end of the disc is
this path at the abscissa, in the coordinates of that end. -/
theorem exists_endPaths_of_ends :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R,
      K (HeegaardFloer.stripPoint (s, t)) = Jab s ∧
        K (HeegaardFloer.stripPoint (s, -t)) = Jac s ∧
        K (HeegaardFloer.stripPoint (cornerPoint (s, t))) = Jbc s := by
  refine ⟨max T 0 + 1, by linarith [le_max_right T 0], fun s hs t ht => ?_⟩
  have hT : T < -t ∧ t < 0 := ⟨by linarith [le_max_left T 0], by linarith [le_max_right T 0]⟩
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ triangleStrip →
      HeegaardFloer.stripPoint p ∈ puncturedTriangle := fun hp =>
    continuousOn_stripPoint_triangle.2 hp
  have htri : ∀ r : ℝ, r ≠ 0 → ((s, r) : ℝ × ℝ) ∈ triangleStrip := fun r hr =>
    ⟨⟨hs, trivial⟩, fun h => hr (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  have hcoord : ∀ r : ℝ, stripCoordinate (HeegaardFloer.stripPoint (s, r)) = s := fun r => by
    rw [stripPoint_eq_stripMap]
    exact IsTriangleEnd.stripCoordinate_trianglePoint (w := (s, r)) ⟨hs, trivial⟩
  have hin' : HeegaardFloer.stripPoint (s, t) ∈ incomingEnd T := by
    rw [stripPoint_eq_stripMap]
    exact stripMap_mem_incomingEnd (by simpa using hs) (by simp; linarith [hT.1])
  have hout' : HeegaardFloer.stripPoint (s, -t) ∈ outgoingEnd T := by
    rw [stripPoint_eq_stripMap]
    exact stripMap_mem_outgoingEnd (by simpa using hs) (by simp; linarith [hT.1])
  refine ⟨?_, ?_, ?_⟩
  · rw [hin _ (hmem (htri t (by linarith [hT.2]))) hin', hcoord]
  · rw [hout _ (hmem (htri (-t) (by linarith [hT.2]))) hout', hcoord]
  · have e : Complex.I * HeegaardFloer.stripPoint (cornerPoint (s, t)) =
        HeegaardFloer.stripPoint (s, t) := by
      rw [stripPoint_eq_of_halfPlanePoint (add_one_ne_zero hT.2)
        (halfPlanePoint_cornerPoint hT.2), ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hcor _ (hmem (cornerPoint_mem_triangleStrip hT.2 hs)) (by rwa [e]), e, hcoord]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **A smooth family that is a path in each end** is tamed when at every point one form tames its
members, the tangent vectors of the three subsets being isotropic. -/
theorem isTamedTriangleFamily_of_ends {Tα Tβ Tγ : Set X} (hK : IsSmoothTriangleFamily K)
    (hsq : ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      K z q (K z q w) = -w)
    (htamed : ∀ q : X, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, IsTamingForm β ∧
      (∀ z ∈ puncturedTriangle, ∀ w : Fin d → ℂ, w ≠ 0 →
        0 < β w (GLUB.flatPath (fun _ => K z) 0 q w)) ∧
      ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), q ∈ T →
        ∀ u ∈ tangentVectors T q, ∀ w ∈ tangentVectors T q, β u w = 0) :
    IsTamedTriangleFamily Tα Tβ Tγ K := by
  have hmem : MapsTo HeegaardFloer.stripPoint triangleStrip puncturedTriangle :=
    continuousOn_stripPoint_triangle.2
  have hsmooth : ContDiffOn ℝ ∞ HeegaardFloer.stripPoint triangleStrip := by
    intro p hp
    rw [show HeegaardFloer.stripPoint = fun q : ℝ × ℝ =>
      stripMap ((q.1 : ℂ) + q.2 * Complex.I) from funext stripPoint_eq_stripMap]
    refine (ContDiffAt.comp (g := stripMap) p (StripDisc.contDiffAt_stripMap ?_) ?_)
      |>.contDiffWithinAt
    · exact exp_pi_I_mul_add_I_ne_zero (by simpa using hp.1.1.1) (by simpa using hp.1.1.2)
    · exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt
  refine ⟨fun x₀ => ?_, fun p hp => hsq _ (hmem hp), fun q => ?_, ?_⟩
  · exact ((contDiffOn_coefficients_family hK x₀).comp
      (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (HeegaardFloer.stripPoint a.1, a.2))
      ((hsmooth.comp contDiff_fst.contDiffOn fun a ha => ha.1).prodMk contDiff_snd.contDiffOn)
      fun a ha => ⟨hmem ha.1, ha.2⟩).congr fun a _ => rfl
  · obtain ⟨β, hβ, hpos, hiso⟩ := htamed q
    exact ⟨β, hβ, fun p hp => hpos _ (hmem hp), hiso⟩
  · obtain ⟨R, hR, h⟩ := exists_endPaths_of_ends hin hcor hout
    refine ⟨R, hR, fun s hs t ht => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := h s hs t ht
    obtain ⟨g₁, g₂, g₃⟩ := h s hs (-R) le_rfl
    exact ⟨h₁.trans g₁.symm, h₂.trans (neg_neg R ▸ g₂).symm, h₃.trans g₃.symm⟩

end Ends

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The paths at the ends** of a nearly symmetric family. -/
theorem exists_endPaths_of_isTriangleFamily {a b c : Fin d → Set S}
    (hK : IsTriangleFamily a b c B V g Jab Jbc Jac T K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R,
      K (HeegaardFloer.stripPoint (s, t)) = Jab s ∧
        K (HeegaardFloer.stripPoint (s, -t)) = Jac s ∧
        K (HeegaardFloer.stripPoint (cornerPoint (s, t))) = Jbc s :=
  exists_endPaths_of_ends hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2

variable {a b c : Fin d → Circle → S}

/-- **A nearly symmetric family over the triangle is tamed** for the tori of three families of
smooth circles. -/
theorem isTamedTriangleFamily_of_isTriangleFamily (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hK : IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac T K) :
    IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K := by
  have h0 : (0 : ℂ) ∈ puncturedTriangle := ⟨by simp, by simp [eq_comm]⟩
  obtain ⟨⟨⟨-, -, -, hdiag, -, hVab, hg⟩, hJ₁⟩, ⟨⟨-, -, -, -, -, hVbc, -⟩, -⟩⟩ := hK.2.1 _ h0
  have hpath : ∀ z ∈ puncturedTriangle, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      fun _ => K z := fun z hz => (hK.2.1 z hz).1.2
  refine isTamedTriangleFamily_of_ends hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2 hK.1
    (fun z hz => (hpath z hz).1.1 0 (by simp)) fun q => ?_
  by_cases hq : q ∈ V
  · refine ⟨standardForm d, isTamingForm_standardForm d, fun z hz w hw => ?_, fun T hT hqT => ?_⟩
    · rw [show GLUB.flatPath (fun _ => K z) 0 q w = Complex.I • w from
        (hpath z hz).2.1 0 (by simp) q hq w]
      exact (isTamingForm_standardForm d).pos w hw
    · rcases hT with rfl | rfl | rfl
      exacts [absurd (Or.inl hqT) (disjoint_left.1 hVab hq),
        absurd (Or.inr hqT) (disjoint_left.1 hVab hq),
        absurd (Or.inr hqT) (disjoint_left.1 hVbc hq)]
  · obtain ⟨β, hβ, -, hform⟩ := exists_productForm hdiag hg hJ₁ hq
    refine ⟨β, hβ, fun z hz w hw => ?_, fun T hT hqT u hu w hw => ?_⟩
    · -- the form does not depend on the member
      obtain ⟨β', -, hpos', hform'⟩ := exists_productForm hdiag hg (hpath z hz) hq
      obtain ⟨σ, hσ⟩ := SymmetricProductSpace.mk_surjective q
      have hinj : Function.Injective σ := by
        by_contra h
        exact hq (hdiag ⟨σ, h, hσ⟩)
      have hsurj := (SymmetricProductSpace.bijective_mfderiv_mk hinj).2
      obtain rfl : β = β' := ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => by
        obtain ⟨u', rfl⟩ := hsurj u
        obtain ⟨v', rfl⟩ := hsurj v
        exact (hform σ hσ u' v').trans (hform' σ hσ u' v').symm
      exact hpos' 0 (by simp) w hw
    · rcases hT with rfl | rfl | rfl
      exacts [isotropic_torus hg ha has hqT hform hu hw,
        isotropic_torus hg hb hbs hqT hform hu hw, isotropic_torus hg hc hcs hqT hform hu hw]

end FarFloer.Signs

end
