/-
The formal pentagonators, 2-unitors, hexagonators and syllepses are modifications.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.FreeEquivalences

/-!
# Modifications among the formal composites

The classes of formal composites of 2-cells satisfy the fourth layer of laws.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

namespace CellTypes

variable (X : CellTypes)

set_option maxHeartbeats 2000000 in
/-- The formal pentagonators are the components of a modification. -/
theorem freeOps_laws₄_pentagonator : ∃ π : Pentagonator (SymOps.tensorAssociator X.freeOps_laws₃),
    π.app = fun a b c d => SymOps.cellIso X.freeOps_laws₁ (.pentagonator a b c d) := by
  refine ⟨⟨_, @fun _ _ _ _ _ _ _ _ f g h k => ?_⟩, rfl⟩
  refine Quot.sound fun N φ => ?_
  have e := N.pentagonator.naturality (φ.val₁ f) (φ.val₁ g) (φ.val₁ h) (φ.val₁ k)
  exact e

set_option maxHeartbeats 2000000 in
/-- The formal 2-unitors are the components of modifications. -/
theorem freeOps_laws₄_unitors : ∃ ν : TwoUnitors (SymOps.tensorUnit X.freeOps_laws₃),
    ν.lambda = (fun a b => SymOps.cellIso X.freeOps_laws₁ (.lambda a b)) ∧
    ν.mu = (fun a b => SymOps.cellIso X.freeOps_laws₁ (.mu a b)) ∧
    ν.rho = fun a b => SymOps.cellIso X.freeOps_laws₁ (.rho a b) := by
  refine ⟨⟨_, @fun _ _ _ _ f g => ?_, _, @fun _ _ _ _ f g => ?_, _, @fun _ _ _ _ f g => ?_⟩,
    rfl, rfl, rfl⟩
  · refine Quot.sound fun N φ => ?_
    have e := N.unitors.lambda_naturality (φ.val₁ f) (φ.val₁ g)
    exact e
  · refine Quot.sound fun N φ => ?_
    have e := N.unitors.mu_naturality (φ.val₁ f) (φ.val₁ g)
    exact e
  · refine Quot.sound fun N φ => ?_
    have e := N.unitors.rho_naturality (φ.val₁ f) (φ.val₁ g)
    exact e

set_option maxHeartbeats 2000000 in
/-- The formal hexagonators are the components of modifications. -/
theorem freeOps_laws₄_hexagonators : ∃ H : Hexagonators (SymOps.braiding X.freeOps_laws₃),
    H.hexR = (fun a b c => SymOps.cellIso X.freeOps_laws₁ (.hexR a b c)) ∧
    H.hexS = fun a b c => SymOps.cellIso X.freeOps_laws₁ (.hexS a b c) := by
  refine ⟨⟨_, @fun _ _ _ _ _ _ f g h => ?_, _, @fun _ _ _ _ _ _ f g h => ?_⟩, rfl, rfl⟩
  · refine Quot.sound fun N φ => ?_
    have e := N.str.hexagonators.hexR_naturality (φ.val₁ f) (φ.val₁ g) (φ.val₁ h)
    exact e
  · refine Quot.sound fun N φ => ?_
    have e := N.str.hexagonators.hexS_naturality (φ.val₁ f) (φ.val₁ g) (φ.val₁ h)
    exact e

set_option maxHeartbeats 2000000 in
/-- The formal syllepses are the components of a modification. -/
theorem freeOps_laws₄_syllepsis : ∃ σ : Syllepsis (SymOps.braiding X.freeOps_laws₃),
    σ.app = fun a b => SymOps.cellIso X.freeOps_laws₁ (.syllepsis a b) := by
  refine ⟨⟨_, @fun _ _ _ _ f g => ?_⟩, rfl⟩
  refine Quot.sound fun N φ => ?_
  have e := N.str.syllepsis.naturality (φ.val₁ f) (φ.val₁ g)
  exact e

/-- The classes of formal composites satisfy the fourth layer of laws. -/
theorem freeOps_laws₄ : SymOps.Laws₄ X.freeOps_laws₃ :=
  ⟨X.freeOps_laws₄_pentagonator, X.freeOps_laws₄_unitors, X.freeOps_laws₄_hexagonators,
    X.freeOps_laws₄_syllepsis⟩

end CellTypes

end ComplementaryLemmas
