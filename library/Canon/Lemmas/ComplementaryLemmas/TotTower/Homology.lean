/-
Each page of the homotopy spectral sequence of a tower is the homology of the page before it.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.Exact

/-!
# The pages of the homotopy spectral sequence as homology

The term `E_{r+2}^{s,t}` of the homotopy spectral sequence of a tower of based spaces is the
homology of `E_{r+1}` at `E_{r+1}^{s,t}`, for `t > s`. An element of `E_{r+2}^{s,t}` is the image of
an element of `E_{r+1}^{s,t}` with trivial differential. Two elements of `E_{r+1}^{s,t}` have the
same image if and only if they differ by the differential of an element of `E_{r+1}^{s-r-1,t-r}`.
If `s ≤ r`, no differential ends in `E_{r+1}^{s,t}`, and the map is injective.
-/

universe u

open CategoryTheory Opposite
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.PointedTower

variable (T : ℕᵒᵖ ⥤ PointedTop.{u})

/-- The map `πₙ F(s + 1, s - r) → πₙ F(s + 1, s - r - 1)`. It sends the term `E_{r+1}^{s,s+n}` to a
group that contains the term `E_{r+2}^{s,s+n}`. -/
def toNextPage (r s n : ℕ) : HomotopyGroup (Fin n) (fiber T (show s - r ≤ s + 1 by omega))
    (fiber T (show s - r ≤ s + 1 by omega)).base →
      HomotopyGroup (Fin n) (fiber T (show s - (r + 1) ≤ s + 1 by omega))
        (fiber T (show s - (r + 1) ≤ s + 1 by omega)).base :=
  basedHomotopyMap (fiberMap T _ _ le_rfl (by omega)) n

/-- The differential of an element of `E_{r+1}^{s,s+n+1}` is trivial if and only if the element
comes from the homotopy fibre `F(s + r + 2, s)`. -/
theorem differential_eq_const_iff (r s n : ℕ) (x : page T r s (n + 1)) :
    (differential T r s n x).1 = Quotient.mk' GenLoop.const ↔
      ∃ y : HomotopyGroup (Fin (n + 1)) (fiber T (show s ≤ s + r + 2 by omega))
        (fiber T (show s ≤ s + r + 2 by omega)).base,
        basedHomotopyMap (fiberMap T _ _ (by omega) (by omega)) (n + 1) y = x.1 := by
  refine ⟨fun h => ?_, fun ⟨y, hy⟩ => differential_eq_const T r s n x y hy⟩
  obtain ⟨y, hx⟩ := x.2
  have hs : s ≤ s + 1 := by omega
  have hr : s + 1 ≤ s + r + 2 := by omega
  have hg : s - r ≤ s + 1 := by omega
  have hg' : s + r + 1 - r ≤ s + r + 1 + 1 := by omega
  set y' := basedHomotopyMap (fiberMap T _ hs (by omega) le_rfl) (n + 1) y with hy'
  have hy : basedHomotopyMap (fiberMap T hs hg le_rfl (by omega)) (n + 1) y' = x.1 := by
    rw [hy', ← basedHomotopyMap_comp, fiberMap_comp, ← hx]
  obtain ⟨w, hw⟩ := exists_fiberMap_eq T hs hr n y' (by
    have e := boundary_fiberMap T hs hr le_rfl hg hg' (by omega) le_rfl (by omega) le_rfl (by omega)
      n y'
    rw [hy] at e
    have e' := congrArg (basedHomotopyMap (fiberMap T hg' hr le_rfl (by omega)) n) (e.symm.trans h)
    rwa [← basedHomotopyMap_comp, fiberMap_comp, fiberMap_self, basedHomotopyMap_id,
      basedHomotopyMap_const] at e')
  exact ⟨w, by rw [← hy, ← hw, ← basedHomotopyMap_comp, fiberMap_comp]⟩

/-- An element of `E_{r+1}^{s,t}`, `t > s`, `s > r`, becomes trivial in `E_{r+2}^{s,t}` if and only
if it is the differential of an element of `E_{r+1}^{s-r-1,t-r}`. -/
theorem toNextPage_eq_const_iff (r s n : ℕ) (a : page T r (s + r + 1) (n + 1)) :
    toNextPage T r (s + r + 1) (n + 1) a.1 = Quotient.mk' GenLoop.const ↔
      ∃ x, differential T r s (n + 1) x = a := by
  have hs : s ≤ s + r + 1 := by omega
  have hr : s + r + 1 ≤ s + r + 1 + 1 := by omega
  have hg : s + r + 1 - r ≤ s + r + 1 + 1 := by omega
  have hn : s + r + 1 - (r + 1) ≤ s + r + 1 + 1 := by omega
  constructor
  · intro h
    obtain ⟨y, hy⟩ := a.2
    set a₁ := basedHomotopyMap (fiberMap T _ hr (by omega) le_rfl) (n + 1) y with ha₁
    have ha : basedHomotopyMap (fiberMap T hr hg le_rfl (by omega)) (n + 1) a₁ = a.1 := by
      rw [ha₁, ← basedHomotopyMap_comp, fiberMap_comp, ← hy]
    obtain ⟨v, hv⟩ := exists_boundary_eq T hs hr n a₁ (by
      have e := congrArg
        (basedHomotopyMap (fiberMap T hn (hs.trans hr) le_rfl (by omega)) (n + 1)) h
      rwa [toNextPage, ← ha, ← basedHomotopyMap_comp, fiberMap_comp, ← basedHomotopyMap_comp,
        fiberMap_comp, basedHomotopyMap_const] at e)
    exact ⟨⟨_, v, rfl⟩, Subtype.ext ((boundary_fiberMap T hs hr le_rfl (by omega) hg (by omega)
      (by omega) (by omega) le_rfl (by omega) (n + 1) v).trans (by rw [hv, ha]))⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := x.2
    refine (fiberMap_boundary T _ hg (by omega) hn le_rfl (by omega) (n + 1) x.1).trans ?_
    rw [← hv, boundary_fiberMap T hs hn (by omega) _ hn _ _ _ le_rfl le_rfl,
      boundary_eq_const T hs hn (by omega), basedHomotopyMap_const]

/-- Two elements of `E_{r+1}^{s,t}`, `t > s`, `s > r`, are equal in `E_{r+2}^{s,t}` if and only if
they differ by the differential of an element of `E_{r+1}^{s-r-1,t-r}`. -/
theorem toNextPage_eq_iff (r s n : ℕ) (a b : page T r (s + r + 1) (n + 1)) :
    toNextPage T r (s + r + 1) (n + 1) a.1 = toNextPage T r (s + r + 1) (n + 1) b.1 ↔
      ∃ x, b.1 = a.1 * (differential T r s (n + 1) x).1 := by
  let φ := basedHomotopyHom (fiberMap T (show s + r + 1 - r ≤ s + r + 1 + 1 by omega)
    (show s + r + 1 - (r + 1) ≤ s + r + 1 + 1 by omega) le_rfl (by omega)) n
  have hc : a.1⁻¹ * b.1 ∈ page T r (s + r + 1) (n + 1) :=
    mul_mem (s := (basedHomotopyHom _ n).range) (inv_mem a.2) b.2
  change φ a.1 = φ b.1 ↔ _
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  refine (toNextPage_eq_const_iff T r s n ⟨_, hc⟩).trans (exists_congr fun x => ?_)
  rw [Subtype.ext_iff, eq_inv_mul_iff_mul_eq, eq_comm]

/-- If `s ≤ r`, elements of `E_{r+1}^{s,t}` that are equal in `E_{r+2}^{s,t}` are equal. -/
theorem toNextPage_injective (r s n : ℕ) (h : s ≤ r) : Function.Injective (toNextPage T r s n) := by
  refine Function.LeftInverse.injective (g := basedHomotopyMap (fiberMap T _ _ le_rfl (by omega)) n)
    fun x => ?_
  rw [toNextPage, ← basedHomotopyMap_comp, fiberMap_comp, fiberMap_self, basedHomotopyMap_id]

/-- The elements of `E_{r+2}^{s,t}`, `t > s`, are the images of the elements of `E_{r+1}^{s,t}` with
trivial differential. -/
theorem mem_page_succ_iff (r s n : ℕ) (y : HomotopyGroup (Fin (n + 1))
    (fiber T (show s - (r + 1) ≤ s + 1 by omega))
      (fiber T (show s - (r + 1) ≤ s + 1 by omega)).base) :
    y ∈ page T (r + 1) s (n + 1) ↔ ∃ x : page T r s (n + 1),
      (differential T r s n x).1 = Quotient.mk' GenLoop.const ∧
        toNextPage T r s (n + 1) x.1 = y := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨basedHomotopyMap (fiberMap T _ _ (by omega) (by omega)) (n + 1) w,
      basedHomotopyMap (fiberMap T _ _ (by omega) le_rfl) (n + 1) w, ?_⟩,
      differential_eq_const T r s n _ w rfl, ?_⟩
    · rw [← basedHomotopyMap_comp, fiberMap_comp]
    · rw [toNextPage, ← basedHomotopyMap_comp, fiberMap_comp]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := (differential_eq_const_iff T r s n x).1 hx
    exact ⟨w, by rw [toNextPage, ← hw, ← basedHomotopyMap_comp, fiberMap_comp]⟩

end ComplementaryLemmas.PointedTower
