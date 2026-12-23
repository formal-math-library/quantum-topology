import Canon.Bridge.Proofs.DerivedGeometry.CoherentCofibres
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientTruncation

/-!
# Truncations of coherent modules

In a null pushout square `x ⟶ y ⟶ z` of modules over a semifree algebra with `x` without
homology below a degree `c` and `z` without homology from `c` on, `x` and `z` are coherent as
soon as `y` is.

## Main results

* `DerivedGeometry.isCoherent_truncation`: truncations of coherent modules are coherent.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {v : (DGAlgebra k) _⦋0⦌}

/-- **Truncations of coherent modules are coherent.** -/
theorem isCoherent_truncation
    {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying (modProj v) : SSet.{u + 1})}
    (hz : IsZeroVertex (underlying (modProj v) : SSet.{u + 1})
      (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    {c : ℤ}
    (hlow : ∀ n, n < c → ∀ a,
      ((tupleOf (z.app _ (unitSquareVertex 0 0)).1.1).obj a).toDGModule.HomologyVanishes n)
    (hhigh : ∀ n, c ≤ n → ∀ a,
      ((tupleOf (z.app _ (unitSquareVertex 1 1)).1.1).obj a).toDGModule.HomologyVanishes n)
    (hmid : ∀ a,
      ((tupleOf (z.app _ (unitSquareVertex 1 0)).1.1).obj a).toDGModule.IsCoherent) :
    (∀ a, ((tupleOf (z.app _ (unitSquareVertex 0 0)).1.1).obj a).toDGModule.IsCoherent) ∧
      (∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 1)).1.1).obj a).toDGModule.IsCoherent) ∧
      ∀ n, (∀ a,
          ((tupleOf (z.app _ (unitSquareVertex 1 0)).1.1).obj a).toDGModule.HomologyVanishes n) →
        (∀ a,
          ((tupleOf (z.app _ (unitSquareVertex 0 0)).1.1).obj a).toDGModule.HomologyVanishes n) ∧
        ∀ a,
          ((tupleOf (z.app _ (unitSquareVertex 1 1)).1.1).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain ⟨L, K, P, i, q, h, e, hq, ⟨eL⟩, ⟨eK⟩, ⟨eP⟩⟩ :=
    exists_cellQuotient_of_isPushoutSquare (R := R) hz hpo
  have hmod : ∀ (x : (moduleCategory R) _⦋0⦌) (p : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop),
      (∀ a, p ((tupleOf x.1.1).obj a).toDGModule) ↔ p (moduleOf R x).toDGModule := fun x p => by
    rw [show tupleOf x.1.1 = _ from tupleOf_moduleCategoryIncl R x]
    exact ⟨fun h => h (⟨0, Nat.one_pos⟩ : Fin 1), fun h _ => h⟩
  have hcoh : ∀ {x y : (moduleCategory R) _⦋0⦌}, (hoObj x ≅ hoObj y) →
      (moduleOf R x).toDGModule.IsCoherent → (moduleOf R y).toDGModule.IsCoherent := fun e hx => by
    obtain ⟨g, h, hgh⟩ := exists_maps_of_retract
      ({ i := e.inv, r := e.hom, retract := e.inv_hom_id } : Retract (hoObj _) (hoObj _))
    exact hx.of_maps g h hgh
  have hL : ∀ n, n < c → L.toDGModule.HomologyVanishes n := fun n hn => by
    simpa only [moduleOf_moduleObject] using
      homologyVanishes_moduleOf_of_iso eL ((hmod _ fun M => M.HomologyVanishes n).1 (hlow n hn))
  have hP : ∀ n, c ≤ n → P.toDGModule.HomologyVanishes n := fun n hn => by
    simpa only [moduleOf_moduleObject] using
      homologyVanishes_moduleOf_of_iso eP ((hmod _ fun M => M.HomologyVanishes n).1 (hhigh n hn))
  have hK : K.toDGModule.IsCoherent := by
    simpa only [moduleOf_moduleObject] using
      hcoh eK ((hmod _ fun M => M.IsCoherent).1 hmid)
  obtain ⟨h₁, h₂⟩ := hq.isCoherent_of_homologyVanishes hL hP hK
  rw [← moduleOf_moduleObject L] at h₁
  rw [← moduleOf_moduleObject P] at h₂
  refine ⟨(hmod _ fun M => M.IsCoherent).2 (hcoh eL.symm h₁),
    (hmod _ fun M => M.IsCoherent).2 (hcoh eP.symm h₂), fun n hn => ?_⟩
  obtain ⟨v₁, v₂⟩ := hq.homologyVanishes_of_middle (n := n) hL hP (by
    simpa only [moduleOf_moduleObject] using
      homologyVanishes_moduleOf_of_iso eK ((hmod _ fun M => M.HomologyVanishes n).1 hn))
  rw [← moduleOf_moduleObject L] at v₁
  rw [← moduleOf_moduleObject P] at v₂
  exact ⟨(hmod _ fun M => M.HomologyVanishes n).2 (homologyVanishes_moduleOf_of_iso eL.symm v₁),
    (hmod _ fun M => M.HomologyVanishes n).2 (homologyVanishes_moduleOf_of_iso eP.symm v₂)⟩

end DerivedGeometry
