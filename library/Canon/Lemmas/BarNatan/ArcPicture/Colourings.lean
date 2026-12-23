/-
Regions of an arc diagram from integral flows.
-/
import Canon.Lemmas.BarNatan.CycleLift
import Canon.Lemmas.BarNatan.RegionCriterion

/-!
# Regions from colourings

Numbered regions at the marked points and on the sides of the closed arcs of a wiring diagram are
those of a picture if they are connected and carry enough functions.

## Main result

* `BarNatan.ArcDiagram.isRegions_of_colourings`
-/

namespace BarNatan.ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- Regions that are the same along each face, at the base points and connected are those of a
picture, if every integral flow through the arcs that vanishes on every hole is the difference of a
function on the regions that does not change across the closed arcs, and if for every closed arc
there is a function with two values on the regions that changes across this arc only. -/
theorem isRegions_of_colourings (D : ArcDiagram ι ks k) {n : ℕ} (region : ArcEnd ι ks k → Fin n)
    (base : Option ι → Fin n) (sides : Fin D.loops → Sym2 (Fin n))
    (h2 : ∀ x, region (rotPerm ι ks k (D.pair x)) = region x)
    (h3 : (∀ q : Fin k, (q : ℕ) + 1 = k → region (Sum.inl q) = base none) ∧
      ∀ (i : ι) (p : Fin (ks i)), (p : ℕ) = 0 → region (Sum.inr ⟨i, p⟩) = base (some i))
    (h4 : ∀ f : Fin n → Bool, (∀ x, f (region (D.pair x)) = f (region x)) →
      (∀ l, ((sides l).map f).IsDiag) → ∀ r r', f r = f r')
    (h5 : ∀ Z : ArcEnd ι ks k → ℤ, (∀ x, Z (D.pair x) = -Z x) →
      (∀ i, ∑ p : Fin (ks i), Z (Sum.inr ⟨i, p⟩) = 0) →
      ∃ f : Fin n → ℤ, (∀ x, f (region (rotPerm ι ks k x)) - f (region x) = Z x) ∧
        ∀ l, ((sides l).map f).IsDiag)
    (h6 : ∀ l, ∃ f : Fin n → ZMod 2, (∀ x, f (region (rotPerm ι ks k x)) = f (region x)) ∧
      sideSum f (sides l) = 1 ∧ ∀ l' ≠ l, sideSum f (sides l') = 0) :
    D.IsRegions n region base sides := by
  have hp : ∀ x, region (D.pair x) = region (rotPerm ι ks k x) := fun x => by
    rw [← h2 (D.pair x), D.pair_pair]
  have hd : D.IsDrawable := isDrawable_of_forall_exists_potential fun z hz _ hin => by
    obtain ⟨f, hf, -⟩ := h5 z hz hin
    refine ⟨fun x => -(f (region x) : ℚ), fun x => by simp only [h2], fun x => ?_⟩
    simp only [← hf x, hp]
    push_cast
    ring
  refine isRegions_of_forall_exists_regionCoboundary_eq h2 h3 h4 fun z hz m => ?_
  obtain ⟨Z, hZ, -, hin, hZz⟩ := hd.exists_int_cycle hz
  obtain ⟨f, hf, hs⟩ := h5 Z hZ hin
  choose e he he1 he0 using h6
  have hf' : D.regionCoboundary region sides (fun r => (f r : ZMod 2)) = (z, 0) := by
    refine Prod.ext (funext fun x => ?_) (funext fun l => ?_)
    · change _ = z x
      rw [regionCoboundary_fst, hp, ← hZz, ← hf, Int.cast_sub, CharTwo.sub_eq_add, add_comm]
    · exact (sideSum_eq_zero_iff _ _).2 (isDiag_map_comp f (fun a : ℤ => (a : ZMod 2)) (hs l))
  have he' : ∀ l, D.regionCoboundary region sides (e l) = (0, Pi.single l 1) := fun l => by
    refine Prod.ext (funext fun x => ?_) (funext fun l' => ?_)
    · rw [regionCoboundary_fst, hp, he]
      exact CharTwo.add_self_eq_zero _
    · change _ = (Pi.single l 1 : Fin D.loops → ZMod 2) l'
      rw [regionCoboundary_snd]
      rcases eq_or_ne l' l with rfl | h
      · rw [he1, Pi.single_eq_same]
      · rw [he0 l l' h, Pi.single_eq_of_ne h]
  refine ⟨(fun r => (f r : ZMod 2)) + ∑ l, m l • e l, ?_⟩
  rw [map_add, map_sum, hf']
  simp only [map_smul, he']
  refine Prod.ext ?_ (funext fun l => ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

end BarNatan.ArcDiagram
