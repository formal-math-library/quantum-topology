import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.SumFamily
import Canon.CobordismSingularities.Proofs.Excision.Slices
import Canon.CobordismSingularities.Proofs.Excision.StandIn
import Canon.CobordismSingularities.Proofs.Excision.StrataExt

/-!
# Families of stand-ins

The points which start with a stand-in of codimension `j` and read, in the coordinates of the
double, a point of a family of bordisms of dimension `n - j` form a family of bordisms, tangent to
the lifts of the tangent vectors of that family.  Those of different codimensions are disjoint, so
finitely many of them together are one family.

## Main definitions

* `CobordismSingularities.Excision.standInPoints n j D`: the points.

## Main results

* `CobordismSingularities.Excision.isBordismFamily_standInPoints`: they form a family.
* `CobordismSingularities.Excision.liftVector_mem_verticalTangent_standInPoints`: its tangents.
* `CobordismSingularities.Excision.isBordismFamily_iUnion_standInPoints`: several codimensions.
-/

open Set Canon Canon.Bordism
open CobordismSingularities.Collar (push push_apply push_apply_of_notMem push_zero sumFamily
  isBordismFamilyOfDim_sumFamily mem_verticalTangent_sumFamily_left)
open HigherBord (extendZero)

noncomputable section

namespace CobordismSingularities.Excision

variable {n l r j : ℕ} {K : Fin n → ℕ} {I : IntervalGrid K l} {D : Set (Point n l)}

/-- The points with stand-ins of codimension `j` over the points of `D`. -/
def standInPoints (n j : ℕ) (D : Set (Point n l)) : Set (Point n l) :=
  {p | IsStandIn n j p.1.1 ∧ dropPoint p ∈ D}

/-- Stand-ins of different codimensions are different. -/
theorem disjoint_standInPoints {j' : ℕ} (h : j ≠ j') (D D' : Set (Point n l)) :
    Disjoint (standInPoints n j D) (standInPoints n j' D') :=
  Set.disjoint_left.2 fun _ hp hp' ↦ h (Nat.cast_injective (hp.1.tag.symm.trans hp'.1.tag))

/-- A sequence supported below `r` and the coordinates of a sphere, in the coordinates of a
stand-in family. -/
theorem push_slot_apply (hj : j ≤ n) {x : ℕ → ℝ} (hx : ∀ q, r ≤ q → x q = 0)
    (u : Fin (j + 2) → ℝ) (c : ℕ) :
    (push (doubleSlot n r) x + push (standInSlot n r) (extendZero (j + 2) u)) c =
      if c < n + 2 then extendZero (j + 2) u c else x (c - (n + 2)) := by
  have hι := injective_doubleSlot n r
  have hL := injective_standInSlot n r
  rw [Pi.add_apply]
  by_cases hc : c < n + 2
  · rw [if_pos hc, push_apply_of_notMem (fun ⟨q, hq⟩ ↦ by
      simp only [doubleSlot] at hq; split_ifs at hq <;> omega), zero_add]
    have h := push_apply hL (extendZero (j + 2) u) c
    rwa [standInSlot, if_pos hc] at h
  · have hsphere : push (standInSlot n r) (extendZero (j + 2) u) c = 0 := by
      by_cases h : c ∈ range (standInSlot n r)
      · obtain ⟨q, rfl⟩ := h
        rw [push_apply hL, extendZero, dif_neg fun hq ↦ hc (by
          simp only [standInSlot, if_pos (show q < n + 2 by omega)]; omega)]
      · exact push_apply_of_notMem h _
    rw [if_neg hc, hsphere, add_zero]
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hc)
    rw [Nat.add_sub_cancel_left]
    by_cases hp : p < r
    · have h := push_apply hι x p
      rwa [doubleSlot, if_pos hp] at h
    · rw [hx p (not_lt.1 hp)]
      by_cases h : n + 2 + p ∈ range (doubleSlot n r)
      · obtain ⟨q, hq⟩ := h
        rw [← hq, push_apply hι]
        refine hx q (not_lt.1 fun hqr ↦ hp ?_)
        simp only [doubleSlot, if_pos hqr] at hq
        omega
      · exact push_apply_of_notMem h _

/-- The stand-ins over a family are its product with the tagged sphere. -/
theorem standInPoints_eq_sumFamily (hj : j ≤ n) (hD : ∀ p ∈ D, ∀ q, r ≤ q → p.1.1 q = 0) :
    standInPoints n j D = sumFamily (doubleSlot n r) id (standInSlot n r) D
      (Prod.fst '' (standInPiece j).M) := by
  ext p
  constructor
  · rintro ⟨hst, hp⟩
    refine ⟨_, hp, fun q ↦ p.1.1 q, ⟨(fun q ↦ p.1.1 q, fun i ↦ i.elim0,
      HigherBord.ExtSimplex.vertex 0), ⟨hst.tag, ?_⟩, rfl⟩, funext fun c ↦ ?_, rfl, rfl⟩
    · exact (Finset.sum_range fun q ↦ p.1.1 (q + 1) ^ 2).symm.trans hst.sphere
    · rw [Function.comp_id, push_slot_apply hj (hD _ hp)]
      split_ifs with hc
      · by_cases hcj : c < j + 2
        · simp [extendZero, hcj]
        · simp [extendZero, hcj, hst.rest c (by omega) hc]
      · simp [dropPoint, coordPart, Nat.add_sub_cancel' (not_lt.1 hc)]
  · rintro ⟨w, hw, _, ⟨b, hb, rfl⟩, hp, ht, hs⟩
    rw [Function.comp_id] at hp
    have hc : ∀ c, p.1.1 c = if c < n + 2 then extendZero (j + 2) b.1 c else w.1.1 (c - (n + 2)) :=
      fun c ↦ (congrFun hp c).trans (push_slot_apply hj (hD w hw) _ c)
    refine ⟨⟨?_, ?_, fun q h₁ h₂ ↦ ?_⟩, ?_⟩
    · rw [hc, if_pos (show 0 < n + 2 by omega), extendZero, dif_pos (show 0 < j + 2 by omega)]
      exact hb.1
    · refine (Finset.sum_range fun q ↦ p.1.1 (q + 1) ^ 2).trans
        (Eq.trans (Finset.sum_congr rfl fun q _ ↦ ?_) hb.2)
      rw [hc, if_pos (show (q : ℕ) + 1 < n + 2 by omega), extendZero,
        dif_pos (show (q : ℕ) + 1 < j + 2 by omega)]
      rfl
    · rw [hc, if_pos h₂, extendZero, dif_neg (by omega)]
    · have : dropPoint p = w := Prod.ext (Prod.ext (funext fun q ↦ by
        show p.1.1 (n + 2 + q) = _
        rw [hc, if_neg (by omega), Nat.add_sub_cancel_left]) ht) hs
      rwa [this]

/-- **Stand-ins over a family of bordisms of dimension `n - j` form a family of bordisms.** -/
theorem isBordismFamily_standInPoints (hj : j ≤ n) (hD : IsBordismFamilyOfDim (n - j) I D) :
    IsBordismFamily I (standInPoints n j D) := by
  obtain ⟨r, hr, -⟩ := hD.exists_chart
  have h := isBordismFamilyOfDim_sumFamily (κ := id) hD (injective_doubleSlot n r)
    Function.injective_id (injective_standInSlot n r) (disjoint_range_slot n r)
    (fun _ _ q hq ↦ absurd ⟨q, rfl⟩ hq) (standInPiece j) (isCompact_standInPiece j)
  rw [← standInPoints_eq_sumFamily hj hr, Nat.sub_add_cancel hj] at h
  exact ⟨h.mem_box, h.exists_chart, h.isClosed, h.proper, h.bounded, h.submersive⟩

/-- **The lifts of tangent vectors are tangent to the family of stand-ins.** -/
theorem liftVector_mem_verticalTangent_standInPoints (hj : j ≤ n)
    (hD : IsBordismFamilyOfDim (n - j) I D) {p : Point n l} (hp : p ∈ standInPoints n j D)
    {e : Ambient n} (he : e ∈ verticalTangent D (dropPoint p)) :
    liftVector e ∈ verticalTangent (standInPoints n j D) p := by
  obtain ⟨r, hr, -⟩ := hD.exists_chart
  have hE : ∀ q, r ≤ q → e.1 q = 0 := fun q hq ↦
    verticalTangent_apply_eq_zero (fun x hx ↦ hr x hx q hq) hp.2 he
  rw [standInPoints_eq_sumFamily hj hr] at hp ⊢
  obtain ⟨w, hw, u, hu, hpx, ht, hs⟩ := hp
  have hwp : dropPoint p = w := Prod.ext (Prod.ext (funext fun q ↦ by
    show p.1.1 (n + 2 + q) = _
    obtain ⟨b, -, rfl⟩ := hu
    rw [hpx, Function.comp_id, push_slot_apply hj (hr w hw), if_neg (by omega),
      Nat.add_sub_cancel_left]) ht) hs
  rw [hwp] at he
  have h := mem_verticalTangent_sumFamily_left (κ := id) (K := Prod.fst '' (standInPiece j).M)
    (injective_doubleSlot n r) (injective_standInSlot n r) hu he
  rw [show p = ((push (doubleSlot n r) (w.1.1 ∘ id) + push (standInSlot n r) (extendZero (j + 2) u),
    w.1.2), w.2) from Prod.ext (Prod.ext hpx ht) hs]
  convert h using 1
  refine Prod.ext (funext fun c ↦ ?_) rfl
  have := push_slot_apply hj hE (0 : Fin (j + 2) → ℝ) c
  rw [show extendZero (j + 2) (0 : Fin (j + 2) → ℝ) = 0 from funext fun q ↦ by simp [extendZero],
    push_zero (injective_standInSlot n r), add_zero] at this
  simpa [liftVector] using this.symm

/-- Finitely many disjoint families of bordisms over the same intervals form one. -/
theorem isBordismFamily_iUnion_of_disjoint {m : ℕ} {part : Fin m → Set (Point n l)}
    (h : ∀ i, IsBordismFamily I (part i)) (hd : Pairwise (Function.onFun Disjoint part)) :
    IsBordismFamily I (⋃ i, part i) :=
  BordismFamily.isBordismFamily_total (a := SimplexCategory.mk l) ⟨I, part, h, hd⟩

/-- **Stand-ins of several codimensions form one family of bordisms.** -/
theorem isBordismFamily_iUnion_standInPoints {m : ℕ} {t : Fin m → ℕ} (ht : Function.Injective t)
    (htn : ∀ i, t i ≤ n) {D : Fin m → Set (Point n l)}
    (hD : ∀ i, IsBordismFamilyOfDim (n - t i) I (D i)) :
    IsBordismFamily I (⋃ i, standInPoints n (t i) (D i)) :=
  isBordismFamily_iUnion_of_disjoint (fun i ↦ isBordismFamily_standInPoints (htn i) (hD i))
    fun _ _ hne ↦ disjoint_standInPoints (ht.ne hne) _ _

end CobordismSingularities.Excision
