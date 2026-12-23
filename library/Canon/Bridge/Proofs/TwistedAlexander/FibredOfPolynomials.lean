/-
Fibring of a class with finitely generated kernel and non-zero twisted Alexander polynomials.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.KneserMilnor.Nonseparating
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.TwistedAlexander.FibredOfKernel
import Canon.Bridge.Proofs.TwistedAlexander.Irreducible
import Canon.Lemmas.CircleFibration.SphereProduct

/-!
# Fibring without irreducibility

When the twisted Alexander polynomials of a class of an oriented compact 3-manifold with residually
finite group are non-zero, the manifold is irreducible or the product of a circle and a sphere, as
soon as spheres with a simply connected side bound balls.  On the product every non-trivial class
fibres, so a class with finitely generated kernel fibres in either case.

* `TwistedAlexanderB.isIrreducible_or_homeomorph_circle_prod_sphere`: the dichotomy.
* `TwistedAlexanderB.fibersOverCircle_of_fg_ker_of_ne_zero`: the class fibres.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace TwistedAlexanderB

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **The dichotomy.**  If all twisted polynomials of a non-trivial class of an oriented compact
manifold with residually finite group are non-zero and spheres with a side on which loops are
null-homotopic bound balls, then the manifold is irreducible or is the product of a circle and a
sphere. -/
theorem isIrreducible_or_homeomorph_circle_prod_sphere (o : Manifold.Orientation (𝓡∂ 3) N)
    {x₀ : N} [Group.ResiduallyFinite (FundamentalGroup N x₀)]
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : φ ≠ 1)
    (hΔ : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ ≠ 0)
    (hball : ∀ (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N)
      (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), IsOpenEmbedding c →
      ¬ JoinedIn (range fun y => c (y, 0))ᶜ (c (p, -1)) (c (p, 1)) →
      ((∀ l : Path (c (p, -1)) (c (p, -1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
          l.Homotopic (Path.refl _)) ∨
        ∀ l : Path (c (p, 1)) (c (p, 1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
          l.Homotopic (Path.refl _)) →
      Manifold3.BoundsBall (range fun y => c (y, 0))) :
    Manifold3.IsIrreducible N ∨
      Nonempty (N ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine or_iff_not_imp_left.2 fun h => ?_
  have : IsManifold (𝓡∂ 3) 1 N := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have hO := Bridge.isOrientableManifold_of_isOrientableB_halfSpace (n := 3) (M := N) ⟨o⟩
  obtain ⟨oT⟩ := Export.nonempty_orientation_of_isOrientableManifold hO
  let M : TopManifold.OrientedManifold.{0} 3 :=
    { carrier := N
      isTopologicalManifold := TopManifold.IsTopologicalManifold.ofOther hO.1
      orientation := oT }
  have : CompactSpace M.carrier := ‹CompactSpace N›
  have : ConnectedSpace M.carrier := ‹ConnectedSpace N›
  have hsep := fun (d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N) (hd : IsOpenEmbedding d) =>
    boundsBall_of_not_isPreconnected hφ hΔ hball hd
  obtain ⟨c, hc, hcb⟩ : ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N,
      IsOpenEmbedding c ∧ ¬ Manifold3.BoundsBall (range fun y => c (y, 0)) := by
    by_contra hne
    exact h fun c hc => by_contra fun hb => hne ⟨c, hc, hb⟩
  exact KneserMilnor.nonempty_homeomorph_circle_prod_sphere_of_nonseparating (N := M) hsep hc
    (by_contra fun hs => hcb (hsep c hc hs)) hcb

/-- **Fibring without irreducibility.**  An epimorphism onto the integers with finitely generated
kernel, whose twisted polynomials are non-zero, fibres when spheres with a side on which loops are
null-homotopic bound balls. -/
theorem fibersOverCircle_of_fg_ker_of_ne_zero (o : Manifold.Orientation (𝓡∂ 3) N)
    {x₀ : N} [Group.ResiduallyFinite (FundamentalGroup N x₀)]
    {ψ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hψ : Surjective ψ) (hfg : ψ.ker.FG)
    (hΔ : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder ψ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ ≠ 0)
    (hball : ∀ (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N)
      (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), IsOpenEmbedding c →
      ¬ JoinedIn (range fun y => c (y, 0))ᶜ (c (p, -1)) (c (p, 1)) →
      ((∀ l : Path (c (p, -1)) (c (p, -1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
          l.Homotopic (Path.refl _)) ∨
        ∀ l : Path (c (p, 1)) (c (p, 1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
          l.Homotopic (Path.refl _)) →
      Manifold3.BoundsBall (range fun y => c (y, 0))) :
    Manifold3.FibersOverCircle ψ := by
  have hne : ψ ≠ 1 := by
    rintro rfl
    obtain ⟨g, hg⟩ := hψ (Multiplicative.ofAdd 1)
    exact absurd (congrArg Multiplicative.toAdd hg) (by simp)
  rcases isIrreducible_or_homeomorph_circle_prod_sphere o hne hΔ hball with h | ⟨⟨e⟩⟩
  · exact fibersOverCircle_of_fg_ker o h hψ hfg
  exact Manifold3.fibersOverCircle_of_homeomorph_circle_prod_sphere e hψ

end TwistedAlexanderB
