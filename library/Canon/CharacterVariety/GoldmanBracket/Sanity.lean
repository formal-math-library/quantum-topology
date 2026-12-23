/-
Tests for the Goldman bracket on the character ring.
-/
import Canon.CharacterVariety.GoldmanBracket
import Canon.Lemmas.CharacterVariety.TorusCrossing
import Canon.Lemmas.Supplements.GoldmanBracket.ClosedSurface
import Canon.Lemmas.Supplements.GoldmanBracket.SurfaceWithBoundary
import Canon.Lemmas.Supplements.GoldmanBracket.Torus
import Canon.Lemmas.Skein.GoldmanCommutator
import Mathlib.Analysis.Convex.Contractible

/-!
# The Goldman bracket on the character ring: tests

On the flat torus the meridian and the longitude cross once, positively, so a Goldman bracket
takes at the diagonal representation of weights `2, 2` the value `17/4 - 25/8 = 9/8` on their
trace functions and `-9/8` in the other order; the zero bracket is therefore not Goldman's.
Such a bracket exists on the torus for every form, by the skein algebra, and is unique.  On
simply connected surfaces, whose characters are constants, the zero bracket is.

On every compact surface the bracket is the Poisson bracket of the symplectic form that the cup
product gives on the first cohomology: on closed surfaces of genus at least two, on tori, and on
surfaces with boundary.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Manifold Goldman

namespace CharacterVariety

namespace GoldmanBracketSanity


section Torus

open Goldman.Torus TorusCrossing

/-- At the representation of weights `2, 2` the bracket of the trace functions of the meridian and
the longitude for the form `c tr (X Y)` is `c⁻¹ * (9/8)`, and its negative in the other order. -/
theorem bracket_meridian_longitude_form (c : ℂ)
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup (FlatTorus 2) 0)))
    (hP : IsGoldmanBracket (FlatTorus.orientation 2) 0 c P) :
    (P.bracket (traceElt meridianElt) (traceElt longitudeElt)).1 sumRep = c⁻¹ * (9 / 8) ∧
      (P.bracket (traceElt longitudeElt) (traceElt meridianElt)).1 sumRep = -(c⁻¹ * (9 / 8)) := by
  constructor
  · rw [hP meridian longitude meetsInGeneralPosition.1 meridianElt longitudeElt
      (representsLoop_based _ _) (representsLoop_based _ _)
      (fun st => based _ (product_one_of_meridian_eq_longitude st))
      (fun st => representsLoop_based _ _) _ _ (fun _ => rfl) (fun _ => rfl) sumRep,
      finsum_meridian_longitude, (intersectionSign_meridian_longitude 1 1).1, trace_product.1,
      trace_meridian_longitude.1, trace_meridian_longitude.2]
    norm_num
  · rw [hP longitude meridian meetsInGeneralPosition.2 longitudeElt meridianElt
      (representsLoop_based _ _) (representsLoop_based _ _)
      (fun st => based _ (product_one_of_longitude_eq_meridian st))
      (fun st => representsLoop_based _ _) _ _ (fun _ => rfl) (fun _ => rfl) sumRep,
      finsum_longitude_meridian, (intersectionSign_meridian_longitude 1 1).2, trace_product.2,
      trace_meridian_longitude.1, trace_meridian_longitude.2]
    norm_num

/-- For Goldman's trace form the value is `9/8`, and `-9/8` in the other order. -/
theorem bracket_meridian_longitude
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup (FlatTorus 2) 0)))
    (hP : IsGoldmanBracket (FlatTorus.orientation 2) 0 1 P) :
    (P.bracket (traceElt meridianElt)
        (traceElt longitudeElt)).1 sumRep = 9 / 8 ∧
      (P.bracket (traceElt longitudeElt)
        (traceElt meridianElt)).1 sumRep = -(9 / 8) := by
  simpa using bracket_meridian_longitude_form 1 P hP

/-- For the form of Bullock, Frohman and Kania-Bartoszyńska, `c = -1`, the value is half of
`tr (a b⁻¹) - tr (a b)`, that is `(2 - 17/4) / 2`, as their formula (3.8) has it. -/
theorem bracket_meridian_longitude_neg_one
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup (FlatTorus 2) 0)))
    (hP : IsGoldmanBracket (FlatTorus.orientation 2) 0 (-1) P) :
    (P.bracket (traceElt meridianElt)
        (traceElt longitudeElt)).1 sumRep = 1 / 2 * (2 - 17 / 4) := by
  rw [(bracket_meridian_longitude_form (-1) P hP).1]
  norm_num

/-- Doubling the form halves the bracket. -/
theorem bracket_meridian_longitude_two
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup (FlatTorus 2) 0)))
    (hP : IsGoldmanBracket (FlatTorus.orientation 2) 0 2 P) :
    (P.bracket (traceElt meridianElt)
        (traceElt longitudeElt)).1 sumRep = 9 / 16 := by
  rw [(bracket_meridian_longitude_form 2 P hP).1]
  norm_num

/-- The zero bracket is not the Goldman bracket of the torus. -/
theorem not_isGoldmanBracket_zero
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup (FlatTorus 2) 0)))
    (h : P.bracket = 0) : ¬ IsGoldmanBracket (FlatTorus.orientation 2) 0 1 P := by
  intro hP
  have h1 := (bracket_meridian_longitude P hP).1
  rw [h] at h1
  norm_num at h1

/-- The flat torus carries a Goldman bracket for every form, namely the one that the skein
algebra induces divided by `c`, and it takes the values computed above. -/
theorem exists_isGoldmanBracket_torus (c : ℂ) :
    ∃ P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup (FlatTorus 2) 0)),
      IsGoldmanBracket (FlatTorus.orientation 2) 0 c P ∧
      (P.bracket (traceElt meridianElt) (traceElt longitudeElt)).1 sumRep = c⁻¹ * (9 / 8) ∧
      (P.bracket (traceElt longitudeElt) (traceElt meridianElt)).1 sumRep = -(c⁻¹ * (9 / 8)) := by
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  obtain ⟨P, -, hP, -⟩ :=
    Skein.exists_quantization_isGoldmanBracket (FlatTorus.orientation 2) (0 : FlatTorus 2)
  let P' : PoissonAlgebra ℂ (invariantRing (FundamentalGroup (FlatTorus 2) 0)) :=
    { bracket := c⁻¹ • P.bracket
      bracket_self := fun a => by simp [P.bracket_self]
      jacobi := fun a b d => by
        simp only [LinearMap.smul_apply, map_smul, ← smul_add]
        rw [← P.jacobi]
      leibniz := fun a b d => by
        simp only [LinearMap.smul_apply, P.leibniz, smul_add, smul_mul_assoc, mul_smul_comm] }
  have hP' : IsGoldmanBracket (FlatTorus.orientation 2) 0 c P' := by
    intro α β h γα γβ hα hβ g hg a b ha hb ρ
    show c⁻¹ * (P.bracket a b).1 ρ = _
    rw [hP α β h γα γβ hα hβ g hg a b ha hb ρ, inv_one, one_mul]
  exact ⟨P', hP', bracket_meridian_longitude_form c P' hP'⟩

/-- On the torus there is exactly one Goldman bracket for each form. -/
theorem existsUnique_isGoldmanBracket_torus (c : ℂ) :
    ∃! P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup (FlatTorus 2) 0)),
      IsGoldmanBracket (FlatTorus.orientation 2) 0 c P := by
  obtain ⟨P, hP, -⟩ := exists_isGoldmanBracket_torus c
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have : LocallyPathConnectedSpace (FlatTorus 2) :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) (FlatTorus 2)
  have : PathConnectedSpace (FlatTorus 2) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact ⟨P, hP, fun P' hP' => hP'.unique hP⟩

end Torus

/-- On a simply connected surface every representation is trivial, every term of the formula
vanishes and the zero bracket is Goldman's. -/
theorem isGoldmanBracket_zero_of_subsingleton {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (x : F) [Subsingleton (FundamentalGroup F x)] (c : ℂ)
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup F x))) (hP : P.bracket = 0) :
    IsGoldmanBracket o x c P := by
  intro α β _ γα γβ _ _ g _ a b _ _ ρ
  have h2 : ∀ γ, traceFun (Matrix.SpecialLinearGroup.coeMonoidHom) γ ρ = 2 := by
    intro γ
    show Matrix.trace (ρ γ).1 = 2
    rw [Subsingleton.elim γ 1, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
    simp
  simp only [h2, hP, LinearMap.zero_apply]
  rw [finsum_eq_zero_of_forall_eq_zero fun st => by norm_num, mul_zero]
  exact Pi.zero_apply _

/-- The plane has the zero bracket as a Goldman bracket. -/
theorem exists_isGoldmanBracket_plane :
    ∃ (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup (EuclideanSpace ℝ (Fin 2)) 0))),
      IsGoldmanBracket o 0 1 P := by
  have : Subsingleton (FundamentalGroup (EuclideanSpace ℝ (Fin 2)) 0) := inferInstance
  exact ⟨Manifold.Orientation.ofModel (𝓡 2) ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation, _,
    isGoldmanBracket_zero_of_subsingleton _ _ 1
      ⟨0, fun _ => rfl, fun _ _ _ => by simp, fun _ _ _ => by simp⟩ rfl⟩

end GoldmanBracketSanity

end CharacterVariety

namespace Supplements.GoldmanBracketSanity

open CharacterVariety ComparisonTheorems.GoldmanBracket

/-- **The bracket comes from Goldman's symplectic form.**  On a closed surface of genus at least
two a Poisson structure satisfies the crossing formula exactly when at every irreducible
representation `ρ` its value on two functions is the Poisson bracket of their differentials for the
cup product form on the first cohomology of `Ad ∘ ρ`. -/
theorem isGoldmanBracket_iff_symplectic {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) (x : S) {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) {c : ℂ} (hc : c ≠ 0)
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup S x))) :
    IsGoldmanBracket o x c P ↔ ∀ a b ρ,
      IsAbsolutelyIrreducible (Matrix.SpecialLinearGroup.toGL.comp ρ) →
        IsBracketAt o x c ρ a b ((P.bracket a b).1 ρ) :=
  isGoldmanBracket_iff_isBracketAt o x hS hg hc P

/-- **The same on a torus.**  The group of a torus is commutative and has no irreducible
representation.  There the diagonal representations with a value that has two different eigenvalues
take their place: a Poisson structure satisfies the crossing formula exactly when at each of them
its value is the Poisson bracket of the differentials for the symplectic form. -/
theorem isGoldmanBracket_iff_symplectic_torus {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) (x : S) (hS : Surface.IsOfType S 1 0 0) {c : ℂ} (hc : c ≠ 0)
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup S x))) :
    IsGoldmanBracket o x c P ↔
      ∀ a b (ρ : FundamentalGroup S x →* Matrix.SpecialLinearGroup (Fin 2) ℂ),
        (∃ γ, (ρ γ).1.trace ^ 2 ≠ 4) →
          ∃ Ω da db, IsGoldmanForm o x (A := Rep.of (adjoint.comp ρ))
              (c • LieModule.traceForm ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (Fin 2 → ℂ)) Ω ∧
            IsDifferential ρ a da ∧ IsDifferential ρ b db ∧
            Ω.IsPoissonBracket da db ((P.bracket a b).1 ρ) :=
  isGoldmanBracket_iff_of_torus o x hS hc P

/-- **The same on a surface with boundary.**  The representations for which the conjugacy classes of
the boundary values are fixed have the parabolic classes as tangent vectors, the classes of the
cocycles that are a coboundary on every boundary loop.  The cup product relative to the boundary is
a symplectic form on them.  A Poisson structure satisfies the crossing formula exactly when at every
representation its value is the Poisson bracket for this form of the differentials along the
parabolic classes. -/
theorem isGoldmanBracket_iff_symplectic_boundary {F : Type} [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ConnectedSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F)
    (hF : ((𝓡∂ 2).boundary F).Nonempty) (x : F) {c : ℂ} (hc : c ≠ 0)
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup F x))) :
    IsGoldmanBracket o x c P ↔
      ∀ a b (ρ : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ),
        ∃ (r : ℕ) (ℓ : Fin r → FundamentalGroup F x)
          (Ω : LinearMap.BilinForm ℂ (parabolicClasses (Rep.of (adjoint.comp ρ)) ℓ))
          (da db : groupCohomology.H1 (Rep.of (adjoint.comp ρ)) →ₗ[ℂ] ℂ),
          IsRelativeGoldmanForm o x (A := Rep.of (adjoint.comp ρ))
              (c • LieModule.traceForm ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (Fin 2 → ℂ)) ℓ Ω ∧
            IsDifferential ρ a da ∧ IsDifferential ρ b db ∧
            Ω.IsPoissonBracket (da.domRestrict _) (db.domRestrict _) ((P.bracket a b).1 ρ) :=
  isGoldmanBracket_iff_of_boundary o hF x hc P

end Supplements.GoldmanBracketSanity

end
