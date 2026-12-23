/-
The second homotopy set of the symmetric products of a punctured surface.
-/
import Canon.Lemmas.FloerAnalysis.NICE.WedgeDomination
import Canon.Lemmas.FloerAnalysis.NICE.WedgeSym

/-!
# Spheres in the symmetric product of a punctured surface

For a closed surface of genus `g` minus a point, the maps of the two-sphere into its `d`-fold
symmetric product are null-homotopic when `3 ≤ d` or `2 g ≤ d`: the punctured surface is
dominated by a wedge of `2 g` circles, and the symmetric product of the wedge by the skeleton of
a torus.  The sphere is the unit sphere of `ℂ × ℝ` for the maximum norm.

## Main results

* `FloerAnalysis.homotopic_sym_map`: the symmetric product keeps homotopies.
* `FloerAnalysis.nullhomotopic_punctured_sym`: the spheres are null-homotopic.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace FloerAnalysis

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {d : ℕ}

/-- The map of symmetric products induced by a continuous map is continuous. -/
theorem continuous_sym_map (f : C(S, T)) :
    Continuous (SymmetricProductSpace.map f :
      SymmetricProductSpace S d → SymmetricProductSpace T d) := by
  refine SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2 ?_
  rw [show SymmetricProductSpace.map f ∘ SymmetricProductSpace.mk =
    SymmetricProductSpace.mk ∘ fun p : Fin d → S => f ∘ p from
    funext fun p => SymmetricProductSpace.map_mk f p]
  fun_prop

/-- The map of symmetric products induced by a continuous map. -/
def symMap (f : C(S, T)) : C(SymmetricProductSpace S d, SymmetricProductSpace T d) :=
  ⟨SymmetricProductSpace.map f, continuous_sym_map f⟩

/-- Homotopic maps induce homotopic maps of the symmetric products. -/
theorem homotopic_sym_map {f g : C(S, T)} (h : f.Homotopic g) :
    (symMap f : C(SymmetricProductSpace S d, _)).Homotopic (symMap g) := by
  obtain ⟨H⟩ := h
  have hmk : IsOpenQuotientMap
      (Prod.map id SymmetricProductSpace.mk : I × (Fin d → S) → I × SymmetricProductSpace S d) :=
    IsOpenQuotientMap.id.prodMap SymmetricProductSpace.isOpenQuotientMap_mk
  refine ⟨{
    toFun := fun q => SymmetricProductSpace.map (fun x => H (q.1, x)) q.2
    continuous_toFun := hmk.continuous_comp_iff.1 ?_
    map_zero_left := fun s => by simp [symMap]
    map_one_left := fun s => by simp [symMap] }⟩
  rw [show (fun q : I × SymmetricProductSpace S d =>
      SymmetricProductSpace.map (fun x => H (q.1, x)) q.2) ∘ Prod.map id SymmetricProductSpace.mk =
      SymmetricProductSpace.mk ∘ fun q : I × (Fin d → S) => fun k => H (q.1, q.2 k) from
    funext fun q => SymmetricProductSpace.map_mk _ q.2]
  fun_prop

/-- The maps of the two-sphere into the `d`-fold symmetric product of a closed surface of genus
`g` minus a point are null-homotopic when `3 ≤ d` or `2 g ≤ d`. -/
theorem nullhomotopic_punctured_sym {g : ℕ} (hS : Surface.IsOfType S g 0 0) (p : S) (hd : 0 < d)
    (h : 3 ≤ d ∨ 2 * g ≤ d)
    (f : C(sphere (0 : ℂ × ℝ) 1, SymmetricProductSpace {x : S // x ≠ p} d)) :
    f.Nullhomotopic := by
  obtain ⟨toW, back, hback⟩ := exists_wedge_domination hS p
  have he : ∀ a : Fin (2 * g) → Circle, (∀ i j, a i ≠ 1 → a j ≠ 1 → i = j) ↔
      a ∈ torusSkeleton (2 * g) 1 := fun a =>
    ((ncard_le_one_iff (toFinite {i | a i ≠ 1})).trans
      ⟨fun h i j hi hj => h hi hj, fun h _ _ hi hj => h _ _ hi hj⟩).symm
  let toW' : C({x : S // x ≠ p}, torusSkeleton (2 * g) 1) :=
    ⟨fun x => ⟨(toW x).1, (he _).1 (toW x).2⟩, by fun_prop⟩
  let back' : C(torusSkeleton (2 * g) 1, {x : S // x ≠ p}) :=
    back.comp ⟨fun a => ⟨a.1, (he _).2 a.2⟩, by fun_prop⟩
  have hb : (back'.comp toW').Homotopic (ContinuousMap.id _) := hback
  obtain ⟨y, hy⟩ := nullhomotopic_wedge_sym hd h ((symMap toW').comp f)
  refine ⟨symMap back' y, ?_⟩
  have h1 : ((symMap (back'.comp toW')).comp f).Homotopic f := by
    have h2 := (homotopic_sym_map (d := d) hb).comp (.refl f)
    rwa [show (symMap (ContinuousMap.id {x : S // x ≠ p}) :
      C(SymmetricProductSpace _ d, _)).comp f = f from
      ContinuousMap.ext fun z => SymmetricProductSpace.map_id' _] at h2
  rw [show (symMap (back'.comp toW')).comp f = (symMap back').comp ((symMap toW').comp f) from
    ContinuousMap.ext fun z => (SymmetricProductSpace.map_map back' toW' (f z)).symm] at h1
  exact h1.symm.trans (ContinuousMap.Homotopic.comp (.refl (symMap back')) hy)

end FloerAnalysis
