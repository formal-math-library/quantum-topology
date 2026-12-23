/-
Exteriors of links of the 3-sphere and of tubes about them given on circles times the plane.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TubeUnique
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Knot.TubeExteriorMap
import Canon.Other.Proofs.Knot.Sphere.Basic

/-!
# Exteriors of circle tubes

Disjoint tubes `Circle × ℂ → S³` about the components of a link, read on the universal covers of
the circles, are a tube of the link, so the space outside their open unit tubes is an exterior of
every isotopic link.

## Main results

* `Knot.Link.nonempty_homeomorph_circleTubes`
-/

open Set Metric
open Canon (SphereThree)
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n k : ℕ}

/-- Circle tubes about the components of a link are the exterior of a tube of the link. -/
theorem Link.exists_tube_exterior_eq_circleTubes (L : Link (𝓡 3) SphereThree n)
    (t : Fin k → Circle × ℂ → SphereThree) (e : Fin n ≃ Fin k)
    (hloc : ∀ j, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (t j))
    (hinj : ∀ j, Function.Injective (t j))
    (hdisj : Pairwise fun i j => Disjoint (range (t i)) (range (t j)))
    (hcore : ∀ i s, t (e i) (Circle.exp s, 0) = L i s) :
    ∃ T : Tube L, (∀ i p, T i p = t (e i) (Circle.exp p.1, p.2)) ∧
      T.exterior = (⋃ j, t j '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ := by
  have hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    Manifold.isLocalDiffeomorph_circleExp.prodMap (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph
  let T : Tube L :=
    { toFun := fun i p => t (e i) (Circle.exp p.1, p.2)
      contMDiff' := fun i => (hloc (e i)).contMDiff.comp hc.contMDiff
      periodic' := fun i s w => by simp [Circle.periodic_exp.eq]
      mfderiv_injective' := fun i p => by
        have h := ((hloc (e i)) (Circle.exp p.1, p.2)).mfderivToContinuousLinearEquiv (by simp)
          |>.injective.comp ((hc p).mfderivToContinuousLinearEquiv (by simp)).injective
        rw [show (fun p : ℝ × ℂ => t (e i) (Circle.exp p.1, p.2)) =
          t (e i) ∘ Prod.map Circle.exp id from rfl,
          mfderiv_comp p ((hloc (e i)).contMDiff.mdifferentiable (by simp) _)
            (hc.contMDiff.mdifferentiable (by simp) p)]
        exact h
      injective' := fun i j a b w w' h => by
        obtain rfl : i = j := by
          by_contra hij
          exact Set.disjoint_left.1 (hdisj fun he => hij (e.injective he)) ⟨_, rfl⟩ ⟨_, h.symm⟩
        obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ hinj (e i) h
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
        exact ⟨rfl, h2, m, by linarith⟩
      core' := hcore }
  refine ⟨T, fun _ _ => rfl, congrArg compl ?_⟩
  refine Eq.trans ?_ (e.surjective.iUnion_comp fun j => t j '' (univ ×ˢ ball (0 : ℂ) 1))
  refine iUnion_congr fun i => ?_
  ext x
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    exact ⟨(Circle.exp p.1, p.2), ⟨mem_univ _, hp⟩, rfl⟩
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨(s, w), ⟨mem_univ _, hw⟩, rfl⟩

/-- The exterior of every tube of a link is homeomorphic to the space outside circle tubes about
an isotopic link. -/
theorem Link.nonempty_homeomorph_circleTubes {J L : Link (𝓡 3) SphereThree n} (h : J.IsotopicB L)
    (T : Tube J) (t : Fin k → Circle × ℂ → SphereThree) (e : Fin n ≃ Fin k)
    (hloc : ∀ j, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (t j))
    (hinj : ∀ j, Function.Injective (t j))
    (hdisj : Pairwise fun i j => Disjoint (range (t i)) (range (t j)))
    (hcore : ∀ i s, t (e i) (Circle.exp s, 0) = L i s) :
    Nonempty (↥T.exterior ≃ₜ ↥(⋃ j, t j '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ) := by
  obtain ⟨T₁, -, hT₁⟩ := L.exists_tube_exterior_eq_circleTubes t e hloc hinj hdisj hcore
  obtain ⟨Φ, hΦ⟩ := h.exists_mapDiffeo_sphere
  obtain ⟨f⟩ := T.nonempty_homeomorph_exterior_mapDiffeo Φ
  have key : ∀ {L' : Link (𝓡 3) SphereThree n}, L' = L → ∀ T' : Tube L',
      Nonempty (T'.exterior ≃ₜ T₁.exterior) := by
    rintro _ rfl T'
    exact T'.nonempty_homeomorph_exterior T₁
  exact ⟨(f.trans (key hΦ (T.mapDiffeo Φ)).some).trans (Homeomorph.setCongr hT₁)⟩

end Knot

end
