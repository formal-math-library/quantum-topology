import Canon.Lemmas.DerivedGeometry.DGModule.ConnectiveCover
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure

/-!
# Truncations of semifree modules as cones

Over an algebra without elements of negative degree every semifree module `M` receives, for each
`n`, a map from a semifree module without homology below `n` whose cone has no homology from `n`
on.  If `M` is coherent and the homology of the algebra in degree zero is Noetherian, both ends
are coherent.  This is the truncation of the standard t-structure on modules.

## Main results

* `DerivedGeometry.SemifreeModule.homologyVanishes_cone_of_bijOn`;
* `DerivedGeometry.SemifreeModule.exists_truncation_cone`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- A cone has no homology in degree `n` when its map is surjective on homology in degree `n` and
injective in degree `n - 1`. -/
theorem homologyVanishes_cone_of_bijOn {M N : SemifreeModule R.obj}
    (f : M.toDGModule ⟶ N.toDGModule) {n : ℤ}
    (hsurj : ∀ y ∈ N.toDGModule.cycles n, ∃ x ∈ M.toDGModule.cycles n,
      f.toLinearMap x - y ∈ N.toDGModule.boundaries n)
    (hinj : ∀ x ∈ M.toDGModule.cycles (n - 1), f.toLinearMap x ∈ N.toDGModule.boundaries (n - 1) →
      x ∈ M.toDGModule.boundaries (n - 1)) :
    (cone f).toDGModule.HomologyVanishes n := by
  intro x hx
  obtain ⟨ha, hb⟩ := cone_cycle_parts f hx
  have hfb : f.toLinearMap (coneSnd f x) ∈ N.toDGModule.boundaries (n - 1) :=
    ⟨-coneFst f x, neg_mem (by simpa using coneFst_mem f hx.1), by
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_right ha⟩
  obtain ⟨e, he, hed⟩ := hinj _ hb hfb
  have hac : coneFst f x + f.toLinearMap e ∈ N.toDGModule.cycles n := by
    refine ⟨add_mem (coneFst_mem f hx.1) (by simpa using f.map_mem he), ?_⟩
    show N.toDGModule.d _ = 0
    rw [map_add, ← f.map_d, hed, ha]
  obtain ⟨c, hc, hcb⟩ := hsurj _ hac
  have hxe : x = (cone f).toDGModule.d (coneInr f c) -
      coneInl f (f.toLinearMap c - (coneFst f x + f.toLinearMap e)) -
      (cone f).toDGModule.d (coneInr f e) := by
    rw [d_coneInr, d_coneInr, hed, show M.toDGModule.d c = 0 from hc.2, map_zero, sub_zero,
      map_sub, map_add]
    nth_rw 1 [← coneInl_add_coneInr f x]
    abel
  rw [hxe]
  refine sub_mem (sub_mem ⟨_, coneInr_mem f ?_, rfl⟩ (coneInl_mem_boundaries f hcb))
    ⟨_, coneInr_mem f (by rwa [show n + 1 - 1 = n - 1 + 1 by ring]), rfl⟩
  rw [show n + 1 - 1 = n by ring]
  exact hc.1

/-- Every semifree module over an algebra without negative degrees has truncations, which are
coherent with it when the homology of degree zero is Noetherian. -/
theorem exists_truncation_cone (hR : ∀ e < 0, R.obj.deg e = ⊥) (M : SemifreeModule R.obj) (n : ℤ) :
    ∃ (P : SemifreeModule R.obj) (f : P.toDGModule ⟶ M.toDGModule),
      (∀ i < n, P.toDGModule.HomologyVanishes i) ∧
      (∀ i, n ≤ i → (cone f).toDGModule.HomologyVanishes i) ∧
      (M.toDGModule.IsCoherent → P.toDGModule.IsCoherent ∧
        (IsNoetherianRing (CommDGAlgCat.zeroHomology R) → (cone f).toDGModule.IsCoherent)) := by
  obtain ⟨P, f, hlow, hiso, -, hcoh⟩ := exists_semifree_connectiveCover M.toDGModule n hR
  refine ⟨P, f, hlow, fun i hi => homologyVanishes_cone_of_bijOn f (hiso i hi).1 ?_,
    fun hM => ⟨hcoh hM, fun _ => isCoherent_cone f (hcoh hM) hM⟩⟩
  rcases hi.lt_or_eq with h | rfl
  · exact (hiso (i - 1) (by omega)).2
  · exact fun x hx _ => hlow _ (by omega) hx

end DerivedGeometry.SemifreeModule
