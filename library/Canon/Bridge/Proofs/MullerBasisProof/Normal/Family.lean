/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.Family
import Canon.Lemmas.Skein.MullerBasisProof.Normal.Member
import Canon.Bridge.Proofs.MullerBasisProof.Normal.Simple
import Canon.Lemmas.Surface.NormalCurve.Unique

/-!
# The class of a simple diagram with the states `+` is determined by its totals

The class of a simple diagram of a glued space of ideal triangles with all states `+`, in the
positive order, is the class of a plus normal tangle with the states `+`, and it depends only on
the numbers of points of that tangle on the edges: these give the numbers of strands on the
boundary sides, so the closure, and the numbers of the closure, and two normal multicurves with
the same numbers are isotopic.

## Main statements

* `Surface.IdealTriangulation.IsNormalCurve.curveClass_eq`: the class is determined by the
  numbers.
* `Surface.ClosurePattern.exists_forall_exists_isPlusNormal_mk_eq`: the class of a diagram is a
  function of the totals.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [BoundarylessManifold (𝓡∂ 2) S] {F : Type*} [Finite F]
  {E : Type*} {lam : IdealTriangulation S F E} {o : Manifold.Orientation (𝓡∂ 2) S}

/-- Two normal curves with the same edge numbers have the same class in the skein algebra. -/
theorem IsNormalCurve.curveClass_eq (h : lam.IsSmooth (𝓡∂ 2) o) (R : Type*) [CommRing R]
    (A : Rˣ) {C C' : Set S} {k : E → ℤ} (hC : lam.IsNormalCurve C k)
    (hC' : lam.IsNormalCurve C' k) : curveClass o R A C = curveClass o R A C' := by
  have := Fintype.ofFinite F
  obtain ⟨N, γ, hγ, rfl, hk⟩ := id hC
  obtain ⟨N', γ', hγ', rfl, hk'⟩ := id hC'
  have hm : IsSmoothMulticurve (⋃ i, range (γ i)) := ⟨N, fun i => range (γ i), fun i =>
    ⟨hγ.toIsCurveSystem.isSmoothSimpleClosedCurve i, hγ.not_boundsSmoothDisk_range h i⟩,
    hγ.toIsCurveSystem.pairwise_disjoint_range, rfl⟩
  have hm' : IsSmoothMulticurve (⋃ i, range (γ' i)) := ⟨N', fun i => range (γ' i), fun i =>
    ⟨hγ'.toIsCurveSystem.isSmoothSimpleClosedCurve i, hγ'.not_boundsSmoothDisk_range h i⟩,
    hγ'.toIsCurveSystem.pairwise_disjoint_range, rfl⟩
  exact curveClass_eq_of_smoothIsotopic o R A hγ.toIsCurveSystem.isSmoothSimpleClosedCurve
    hγ.toIsCurveSystem.pairwise_disjoint_range
    ((SmoothMulticurveClass.mk_eq_mk_iff hm hm').1 (hC.mk_eq_mk h hm hm' hC'))

end IdealTriangulation

namespace ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [hs₀ : Fact (SideLeTwo side₀)]
  [Finite F]

/-- **The class of a simple diagram with the states `+` is a function of its totals.**  There
is one function `f` of the edges' totals such that every vertical diagram with all states `+`
over a simple diagram, with the ends numbered along the sides by decreasing height, has the class
of a plus normal tangle `X` with the states `+` of a type `(tot, 0)`, and this class is `f tot`. -/
theorem exists_forall_exists_isPlusNormal_mk_eq (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ f : (E → ℕ) → StatedSkein (orientation (side := side₀)) R r,
      ∀ {num : BoundarySide side₀ → ℕ}
        {hev : Even (Nat.card (Σ b : BoundarySide side₀, Fin (num b)))} {n m : ℕ}
        {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
        {e : Fin m × Bool ≃ (ofNum num hev).End},
      (ofNum num hev).IsFanInput hsurj c γ e →
      IsSimpleDiagram (𝓡∂ 2) ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1) →
      ∀ {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ}, 0 < ρ →
        (∀ i, ContDiff ℝ ∞ (ζ i)) → (∀ i, Function.Periodic (ζ i) 1) →
        (∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1)) →
      ∀ h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
          (fun i => verticalBand (c i) (ζ i) ρ) (fun k => verticalBand (γ k) (η k) ρ),
        (∀ q q' : Fin m × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
          η q'.1 (endParam q'.2) < η q.1 (endParam q.2)) →
        ∃ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (tot : E → ℕ),
          IsPlusNormal (IdealTriangulation.ofSide side₀ hsurj hs₀.out) χ X
            (fun l => (tot l, 0)) ∧
          X.1.2 (-1) = ∅ ∧
          StatedSkein.mk (orientation (side := side₀)) R r
              (StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)) =
            StatedSkein.mk (orientation (side := side₀)) R r X ∧
          StatedSkein.mk (orientation (side := side₀)) R r X = f tot := by
  classical
  have := fun P : ClosurePattern side₀ => (P.triangulation hsurj).t2Space
  choose Φ hΦ using fun P : ClosurePattern side₀ =>
    P.exists_linearMap_forall_exists_isPlusNormal hsurj hχ R r
  -- the data which a total determines
  let Data : (E → ℕ) → StatedSkein (orientation (side := side₀)) R r → Prop := fun tot z =>
    ∃ (num : BoundarySide side₀ → ℕ)
      (hev : Even (Nat.card (Σ b : BoundarySide side₀, Fin (num b))))
      (C : Set (IdealRealization (ofNum num hev).side)) (k : (ofNum num hev).Label → ℕ),
      ((ofNum num hev).triangulation hsurj).IsNormalCurve C (fun l => (k l : ℤ)) ∧
      (ofNum num hev).IsClosed (fun l => (k l : ℤ)) ∧ (∀ l, k (Label.old l) = tot l) ∧
      z = Φ (ofNum num hev)
        (curveClass (orientation (side := (ofNum num hev).side)) R (r ^ 2) C)
  have hfun : ∀ tot z z', Data tot z → Data tot z' → z = z' := by
    rintro tot _ _ ⟨num, hev, C, k, hn, hcl, htot, rfl⟩
      ⟨num', hev', C', k', hn', hcl', htot', rfl⟩
    obtain rfl : num = num' := funext fun b => by
      have h1 : ((k (Label.old (side₀ b.1.1 b.1.2)) : ℕ) : ℤ) = (num b : ℕ) := hcl.1 b
      have h2 : ((k' (Label.old (side₀ b.1.1 b.1.2)) : ℕ) : ℤ) = (num' b : ℕ) := hcl'.1 b
      have h3 := htot (side₀ b.1.1 b.1.2)
      have h4 := htot' (side₀ b.1.1 b.1.2)
      omega
    have hkk : (fun l => (k l : ℤ)) = fun l => (k' l : ℤ) :=
      IsClosed.eq_of_old _ hcl hcl' fun l => by simp only [htot l, htot' l]
    have := ((ofNum num hev).triangulation hsurj).t2Space
    have : BoundarylessManifold (𝓡∂ 2) (IdealRealization (ofNum num hev).side) :=
      ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 (ofNum num hev).boundary_eq_empty
    exact congrArg _ (IdealTriangulation.IsNormalCurve.curveClass_eq
      (IdealTriangulation.isSmooth_ofSide ((ofNum num hev).side_surjective hsurj)) R (r ^ 2) hn
      (hkk ▸ hn'))
  refine ⟨fun tot => if hz : ∃ z, Data tot z then hz.choose else 0,
    fun {num hev n m c γ e} hin hD {ζ η ρ} hρ hζ hζp hη h hord => ?_⟩
  obtain ⟨X, C, k, hn, hcl, hpn, hneg, hTX, hXC⟩ := hΦ (ofNum num hev) hin
    (hin.not_exists_homotopic_sideSet hD) (hin.not_exists_loopHomotopic_const hD)
    hρ hζ hζp hη h hord
  refine ⟨X, fun l => k (Label.old l), hpn, hneg, hTX, ?_⟩
  have hd : Data (fun l => k (Label.old l))
      (StatedSkein.mk (orientation (side := side₀)) R r X) :=
    ⟨num, hev, C, k, hn, hcl, fun _ => rfl, hXC⟩
  have hz : ∃ z, Data (fun l => k (Label.old l)) z := ⟨_, hd⟩
  simp only [dif_pos hz]
  exact hfun _ _ _ hd hz.choose_spec

end ClosurePattern

end Surface
