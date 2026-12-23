import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.CategoryTheory.Triangulated.DetectedMaps
import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Coherent sheaves are bounded and tested on finitely many elements

For a t-structure on quasi-coherent sheaves detected by homology at finitely many affine opens,
coherent sheaves are bounded, and finitely many homology classes test whether a map from a
coherent sheaf that is connective to a coconnective sheaf vanishes.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.2.

## Main results

* `DerivedGeometry.Prestack.exists_bounds_of_coherent`;
* `DerivedGeometry.Prestack.exists_finite_elements_of_coherent`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {β : Type*} {y : β → (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  (hy : ∀ b, IsAffineOpenPoint Z (y b).1.1)
  {h : β → (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ⥤ AddCommGrpCat.{v}}
  {t : TStructure (hoFunctor.obj (QCoh Z : SSet.{u + 1}))}
  (hle : ∀ Y, t.le 0 Y ↔ ∀ b (n : ℤ), 0 < n → IsZero ((h b).obj (Y⟦n⟧)))
  (hge : ∀ Y, t.ge 0 Y ↔ ∀ b (n : ℤ), n < 0 → IsZero ((h b).obj (Y⟦n⟧)))

include hy hle hge

/-- Coherent sheaves are bounded. -/
theorem exists_bounds_of_coherent
    (hh : ∀ b (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌) (n : ℤ), IsZero ((h b).obj ((hoObj F)⟦n⟧)) ↔
      ∀ a, ((valueTuple Z F (y b)).obj a).toDGModule.HomologyVanishes (-n))
    {s : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hs : s ∈ coherentObjects Z) :
    ∃ a b : ℤ, t.ge a (hoObj s) ∧ t.le b (hoObj s) := by
  obtain ⟨⟨c, d, hcd⟩, -⟩ := hs
  have key : ∀ (e : ℤ) b (n : ℤ), (n + e < -d ∨ -c < n + e) →
      IsZero ((h b).obj (((hoObj s : hoFunctor.obj (QCoh Z : SSet.{u + 1}))⟦e⟧)⟦n⟧)) :=
    fun e b n hn => IsZero.of_iso ((hh b s (n + e)).2 fun a => hcd _ (hy b) a _ (by omega))
      ((h b).mapIso ((shiftFunctorAdd' _ e n (n + e) (add_comm e n)).app _).symm)
  refine ⟨-d, -c, ?_, ?_⟩
  · have : t.IsGE ((hoObj s : hoFunctor.obj (QCoh Z : SSet.{u + 1}))⟦-d⟧) 0 :=
      ⟨(hge _).2 fun b n hn => key _ b n (Or.inl (by omega))⟩
    exact (t.isGE_of_shift _ (-d) (-d) 0).ge
  · have : t.IsLE ((hoObj s : hoFunctor.obj (QCoh Z : SSet.{u + 1}))⟦-c⟧) 0 :=
      ⟨(hle _).2 fun b n hn => key _ b n (Or.inr (by omega))⟩
    exact (t.isLE_of_shift _ (-c) (-c) 0).le

/-- Finitely many elements test maps out of a coherent connective sheaf to coconnective ones. -/
theorem exists_finite_elements_of_coherent [Finite β] [∀ b, (h b).IsHomological]
    (htest : ∀ b (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌),
      (∀ a, ((valueTuple Z F (y b)).obj a).toDGModule.HasFiniteHomology 0) →
        ∃ G : Finset ((h b).obj (hoObj F)), ∀ Y (f : hoObj F ⟶ Y),
          (∀ g ∈ G, (h b).map f g = 0) → (h b).map f = 0)
    {s : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hs : s ∈ coherentObjects Z) (hs₀ : t.le 0 (hoObj s)) :
    ∃ E : Finset (Σ b, (h b).obj (hoObj s)), ∀ Y, t.ge 0 Y →
      ∀ f : hoObj s ⟶ Y, (∀ p ∈ E, (h p.1).map f p.2 = 0) → f = 0 := by
  cases nonempty_fintype β
  choose G hG using fun b => htest b s fun a => hs.2 _ (hy b) a 0
  exact ⟨Finset.univ.sigma G, fun Y hY f hf =>
    eq_zero_of_forall_map_eq_zero h t hle hge hs₀ hY f fun b => hG b Y f fun g hg =>
      hf ⟨b, g⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ b, hg⟩)⟩

end DerivedGeometry.Prestack

end
