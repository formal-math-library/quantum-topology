/-
Well-definedness of Lescop's invariant from the invariance of the formula.
-/
import Canon.Bridge.Proofs.Lescop.BlowDownSpace
import Canon.Bridge.Proofs.Lescop.Invariance
import Canon.Bridge.Proofs.Lescop.SurgerySide
import Canon.Bridge.Proofs.Lescop.Twist
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Well-definedness of Lescop's invariant

The theorems of Lickorish–Wallace and of Fenn–Rourke turn invariance of `(-1)^(b₋) F` under
blow-downs into an invariant of closed connected oriented 3-manifolds.

## Main results

* `Lescop.wellDefined_of_blowDown`.
* `Lescop.wellDefined`: Lescop's invariant is well defined.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Lescop

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A manifold is diffeomorphic to itself with its orientation. -/
theorem diffeomorphic_self (M : BordismB.ClosedOrientedManifold 3) :
    M.orientation.Diffeomorphic M.orientation :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _⟩

/-- **The invariant from invariance under blow-downs.** -/
theorem wellDefined_of_blowDown
    (hZ : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) S3 n), 0 < n → ∃! z, IsZeta L z)
    (hrev : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) S3 n) (ε : Fin n → Bool) (z : ℚ),
      IsZeta L z → IsZeta (L.reorient ε) z)
    (hB : ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) S3 m) (L' : Knot.IntFramedLink (𝓡 3) S3 n)
      (x x' : ℚ), Kirby.IsFennRourkeBlowDown L L' → IsFormulaValue L x → IsFormulaValue L' x' →
      IsLescopInvariant.ofFormulaValue L x = IsLescopInvariant.ofFormulaValue L' x') :
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) S3 n), ∃! x : ℚ, IsFormulaValue L x) ∧
    (∀ (n n' : ℕ) (L : Knot.IntFramedLink (𝓡 3) S3 n) (L' : Knot.IntFramedLink (𝓡 3) S3 n')
      (M M' : BordismB.ClosedOrientedManifold 3),
      Kirby.IsSurgery L M.carrier M.orientation → Kirby.IsSurgery L' M'.carrier M'.orientation →
      M.orientation.Diffeomorphic M'.orientation →
      ∀ x x' : ℚ, IsFormulaValue L x → IsFormulaValue L' x' →
        IsLescopInvariant.ofFormulaValue L x = IsLescopInvariant.ofFormulaValue L' x') ∧
    ∀ M : BordismB.ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      (∃! z : ℚ, IsLescopInvariant M z) ∧
        ∀ M' : BordismB.ClosedOrientedManifold 3, M.orientation.Diffeomorphic M'.orientation →
          ∀ z : ℚ, IsLescopInvariant M z ↔ IsLescopInvariant M' z := by
  have hF := fun n L => existsUnique_isFormulaValue (n := n) hZ L
  have hI : ∀ (n n' : ℕ) (L : Knot.IntFramedLink (𝓡 3) S3 n)
      (L' : Knot.IntFramedLink (𝓡 3) S3 n') (M M' : BordismB.ClosedOrientedManifold 3),
      Kirby.IsSurgery L M.carrier M.orientation → Kirby.IsSurgery L' M'.carrier M'.orientation →
      M.orientation.Diffeomorphic M'.orientation →
      ∀ x x' : ℚ, IsFormulaValue L x → IsFormulaValue L' x' →
        IsLescopInvariant.ofFormulaValue L x = IsLescopInvariant.ofFormulaValue L' x' :=
    fun _ _ _ _ _ _ h h' hd _ _ hx hx' => ofFormulaValue_eq_of_fennRourkeEquivalent hZ hrev hB
      (Kirby.fennRourkeEquivalent_of_diffeomorphic h h' hd) hx hx'
  refine ⟨hF, hI, fun M hM => ?_⟩
  obtain ⟨m, L, hL⟩ := Aarhus.exists_isSurgery M
  obtain ⟨x, hx⟩ := (hF _ L.toSphere).exists
  have huniq : ∀ z, IsLescopInvariant M z ↔
      z = IsLescopInvariant.ofFormulaValue L.toSphere x := fun z => by
    refine ⟨?_, fun h => ⟨m, L.toSphere, x, hL, hx, h⟩⟩
    rintro ⟨n, L', y, hL', hy, rfl⟩
    exact (hI _ _ _ _ M M hL hL' (diffeomorphic_self M) _ _ hx hy).symm
  refine ⟨⟨_, (huniq _).2 rfl, fun z hz => (huniq z).1 hz⟩, fun M' hd z => ⟨fun hz => ?_, ?_⟩⟩
  · rw [(huniq z).1 hz]
    exact ⟨m, L.toSphere, x, hL.of_diffeomorphic hd, hx, rfl⟩
  · rintro ⟨n, L', y, hL', hy, rfl⟩
    rw [huniq]
    exact (hI _ _ _ _ M M' hL hL' hd _ _ hx hy).symm

/-- **Lescop's invariant is well defined.** -/
theorem wellDefined :
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) S3 n), ∃! x : ℚ, IsFormulaValue L x) ∧
    (∀ (n n' : ℕ) (L : Knot.IntFramedLink (𝓡 3) S3 n) (L' : Knot.IntFramedLink (𝓡 3) S3 n')
      (M M' : BordismB.ClosedOrientedManifold 3),
      Kirby.IsSurgery L M.carrier M.orientation → Kirby.IsSurgery L' M'.carrier M'.orientation →
      M.orientation.Diffeomorphic M'.orientation →
      ∀ x x' : ℚ, IsFormulaValue L x → IsFormulaValue L' x' →
        IsLescopInvariant.ofFormulaValue L x = IsLescopInvariant.ofFormulaValue L' x') ∧
    ∀ M : BordismB.ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      (∃! z : ℚ, IsLescopInvariant M z) ∧
        ∀ M' : BordismB.ClosedOrientedManifold 3, M.orientation.Diffeomorphic M'.orientation →
          ∀ z : ℚ, IsLescopInvariant M z ↔ IsLescopInvariant M' z :=
  wellDefined_of_blowDown (fun _ L hn => existsUnique_isZeta L hn)
    (fun _ _ ε _ hz => hz.reorient ε) fun _ _ _ _ _ _ hd hx hx' => by
    obtain ⟨k, f, σ, L₀, L₀', T, hf, hε, hk, hσ, hL, hL', hM, hU, hsrc, htgt⟩ := hd.exists_twistData
    exact ofFormulaValue_eq_of_twistData hL hL' hf hε hM hk hσ T hU hsrc htgt hx hx'

end Lescop
