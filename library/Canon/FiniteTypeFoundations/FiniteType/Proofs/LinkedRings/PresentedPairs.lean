/-
Clasped pairs of deep slots for presented classes.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.ClaspedPair
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepInsertion

/-!
# Clasped pairs for presented classes

For the classes presented by tangles up to `Y_k`-equivalence a deep endomorphism of bands is
removable and two linked rings are a clasp, so clasped pairs of deep slots are deleted.

## Main results

* `FiniteTypeFoundations.claspedPair_presentedUpTo`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open FiniteTypeFoundations.LinkedRings
open Canon.BraidGroup (pureBraidGroup)
open Braid (PureBraidGroup)

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ} {v u : List Bool}

/-- **Deep endomorphisms of bands are removable** for the presented classes. -/
theorem slotEq_presentedUpTo_of_isDeepMap {k : ℕ} (hk : 1 ≤ k) {L : List RibbonCat}
    {F : prodList L ⟶ prodList L} (h : IsDeepMap k L F) :
    SlotEq (presentedUpTo g f k (v := v) (u := u)) F (𝟙 _) := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x, hx'⟩ := x
  obtain ⟨w, rfl⟩ : ∃ w, Braid.BraidGroup.mk L.length (FreeGroup.mk w) = x := by
    obtain ⟨q, rfl⟩ := Braid.BraidGroup.mk_surjective L.length x
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  let φ : ↥(PureBraidGroup L.length) →* ↥(pureBraidGroup L.length) :=
    ((Bridge.Braid.groupEquiv L.length).toMonoidHom.comp (PureBraidGroup L.length).subtype
      ).codRestrict _ fun p => by
        rw [← Braid.map_groupEquiv_pureBraidGroup]
        exact Subgroup.mem_map_of_mem _ p.2
  have hm := mem_removable_presentedUpTo (g := g) (f := f) (v := v) (u := u) hk
    (Subgroup.map_mem_lowerCentralSeries φ le_top hx)
  have e : ((φ ⟨_, hx'⟩ : ↥(pureBraidGroup L.length)) : Canon.BraidGroup L.length) =
      Canon.BraidGroup.ofWord w := Braid.groupEquiv_mk w
  rw [e] at hm
  rw [bandsHom_mk, wordMap_positions_eq_pureMap hm.1 rfl]
  exact hm.2 L rfl

/-- Two linked rings are a clasp, for the presented classes up to `Y_k`-equivalence. -/
theorem presentedUpTo_linkedPair (k : ℕ) (σ : Bool) (B E : RibbonCat) :
    SlotEq (presentedUpTo g f k (v := v) (u := u))
      (linkedPair (cup false) (cap' false) σ B E) (clasp σ B E) :=
  linkedPair_slotEq _ _ (θ := twist) twistApp_tensor (cup_comp_twistSign false)
    (fun e τ X => presentedUpTo_ring e τ X) σ B E

/-- **Clasped pairs of deep slots are deleted** for the presented classes: the depths add. -/
theorem claspedPair_presentedUpTo {i j : ℕ} (hj : 1 ≤ j) (Lx Ly : List RibbonCat)
    {c : ↥(PureBraidGroup (Lx.length + 1))} (hc : c ∈ Braid.pureLCS (Lx.length + 1) i)
    {d : ↥(PureBraidGroup (Ly.length + 1))} (hd : d ∈ Braid.pureLCS (Ly.length + 1) j) :
    SlotEq (presentedUpTo g f (i + j) (v := v) (u := u))
      (chain (cup false) (cap' false) (slotFamily Lx c (pt false))
        (chain (cup false) (cap' false) (clasp false (pt true) (pt false))
          (braidMap (pt true :: Ly) rfl d)))
      (((ρ_ (prodList Lx)).inv ≫ slotFamily Lx c (𝟙_ RibbonCat) ≫ (ρ_ (prodList Lx)).hom) ⊗ₘ
        ((λ_ (prodList Ly)).inv ≫ braidMap (𝟙_ RibbonCat :: Ly) rfl d ≫
          (λ_ (prodList Ly)).hom)) :=
  claspedPair_slotEq (presentedUpTo_linkedPair _) hj
    (fun _ _ h => slotEq_presentedUpTo_of_isDeepMap (by omega) h) Lx Ly hc hd

end FiniteTypeFoundations

end
