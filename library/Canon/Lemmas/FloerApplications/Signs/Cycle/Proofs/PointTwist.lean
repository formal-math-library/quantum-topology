/-
Systems of orientations twisted at points make a generator a cycle over the integers.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FloerAnalysis.Orientation.Twist

/-!
# Twists at points and cycles over the integers

For points off the curves and a sign at each of them there is a system of orientations whose
ratio to a given one, on a class, is the product of the signs to the multiplicities at the points
less the one at a fixed point.  So a generator whose rigid disks come in pairs, one disk in each of
two classes, is a cycle for some system as soon as each pair has a point at which only its two
multiplicities differ by an odd number: this is how the top generator of a small translate is a
cycle over `ℤ` (Ozsváth and Szabó, Proposition 9.4).

## Main results

* `FarFloer.Signs.exists_orientation_twist_at_points`: the twisted system.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [PreconnectedSpace S] {d : ℕ} [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b : Fin d → Circle → S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

/-- **The twist at points.**  The system with sign `s i` at the point `p i`, less that at `z`. -/
theorem exists_orientation_twist_at_points (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
    (o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))) {ι : Type*} [Fintype ι]
    {p : ι → S} (hp : ∀ i, p i ∈ offCurves (range ∘ a) (range ∘ b)) {z : S}
    (hz : z ∈ offCurves (range ∘ a) (range ∘ b)) (s : ι → ℤˣ) :
    ∃ o' : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b)),
      ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y)
        (f : S → ℤ), IsDomain (range ∘ a) (range ∘ b) φ f →
          HasSignRatio o o' φ (∏ i, s i ^ (f (p i) - f z)) := by
  choose dom hdom using fun (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y) =>
      exists_isDomain φ
  refine ⟨twist o (fun x y φ => ∏ i, s i ^ (dom x y φ (p i) - dom x y φ z))
    (fun x y w φ φ' ψ r r' R T hr hr' hs hs' _ hT hψ => ?_)
    (fun x y φ φ' J r r' n N q v hr hr' hss => ?_), fun x y φ f hf J r _ _ c _ => ?_⟩
  · have e := (hdom _ _ ψ).eqOn
      (isDomain_add_of_isOver_glue x.2 y.2 w.2 hr hr' hs hs' hT hψ (hdom _ _ φ) (hdom _ _ φ'))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_add, e (hp i), e hz]
    congr 1
    simp only [Pi.add_apply]
    ring
  · obtain ⟨k, hk⟩ := exists_eq_add_const_of_isSphereSum ha hb hab hr hr' hss (hdom _ _ φ)
      (hdom _ _ φ')
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hk _ (hp i), hk _ hz]
    congr 1
    ring
  · have e := hf.eqOn (hdom x y φ)
    simp only [twist, e (hp _), e hz]

end FarFloer.Signs
