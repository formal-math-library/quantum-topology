/-
Regions of an arc diagram from the one-cycles that they bound.
-/
import Canon.Lemmas.BarNatan.RegionCocycle
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion

/-!
# Regions from bounded cycles

Regions given at the marked points of a wiring diagram and on the sides of its closed arcs are
the regions of a picture in the plane as soon as they are constant along the faces, connected,
and every one-cycle with two values and every function on the closed arcs are the differences of
a function on the regions: the diagram is then drawable, by Euler's inequality, and the count of
regions holds.

## Main results

* `BarNatan.ArcDiagram.isRegions_of_forall_exists_regionCoboundary_eq`.
-/

open CombinatorialMapB Module

namespace BarNatan.ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {G : ArcDiagram ι ks k}
  {n : ℕ} {region : ArcEnd ι ks k → Fin n} {base : Option ι → Fin n}
  {sides : Fin G.loops → Sym2 (Fin n)}

/-- **Regions that bound every cycle.**  Regions that are the same along each face, at the base
points and connected are those of a picture, if every one-cycle and every function on the closed
arcs are the differences of a function on them. -/
theorem isRegions_of_forall_exists_regionCoboundary_eq
    (hface : ∀ x, region (rotPerm ι ks k (G.pair x)) = region x)
    (hbase : (∀ q : Fin k, (q : ℕ) + 1 = k → region (Sum.inl q) = base none) ∧
      ∀ (i : ι) (p : Fin (ks i)), (p : ℕ) = 0 → region (Sum.inr ⟨i, p⟩) = base (some i))
    (hconn : ∀ f : Fin n → Bool, (∀ x, f (region (G.pair x)) = f (region x)) →
      (∀ l, ((sides l).map f).IsDiag) → ∀ r r', f r = f r')
    (hsurj : ∀ z ∈ oneCycles (ZMod 2) (rotPerm ι ks k) G.pairPerm, ∀ m : Fin G.loops → ZMod 2,
      ∃ f : Fin n → ZMod 2, G.regionCoboundary region sides f = (z, m)) :
    G.IsRegions n region base sides := by
  have hsub : oneCycles (ZMod 2) (rotPerm ι ks k) G.pairPerm ≤
      LinearMap.range (faceCoboundary (ZMod 2) (rotPerm ι ks k) G.pairPerm) := by
    intro z hz
    obtain ⟨f, hf⟩ := hsurj z hz 0
    refine ⟨⟨fun x => f (region x), ?_⟩, funext fun x => ?_⟩
    · intro p hp x
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact congrArg f (hface x)
    · rw [faceCoboundary_apply, CharTwo.sub_eq_add]
      exact congrFun (congrArg Prod.fst hf) x
  have hd : G.IsDrawable := by
    rw [isDrawable_iff_euler]
    have h1 := Submodule.finrank_mono hsub
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (faceCoboundary (ZMod 2) (rotPerm ι ks k) G.pairPerm)
    have h3 := le_finrank_ker_faceCoboundary (K := ZMod 2) (rotPerm ι ks k) G.pairPerm
    have h4 := le_finrank_oneCycles (K := ZMod 2) (σ := rotPerm ι ks k) (α := G.pairPerm)
      G.pair_pair G.pair_ne
    have h5 := euler_le (rotPerm ι ks k) G.pairPerm G.pair_pair G.pair_ne
    have hF := finrank_fixedFunctions (ZMod 2)
      ({rotPerm ι ks k * G.pairPerm} : Set (Equiv.Perm (ArcEnd ι ks k)))
    omega
  exact ⟨hd, hface, hbase, hconn,
    card_regions_of_exists_regionCoboundary_eq hd (base none) hface hconn hsurj⟩

end BarNatan.ArcDiagram
