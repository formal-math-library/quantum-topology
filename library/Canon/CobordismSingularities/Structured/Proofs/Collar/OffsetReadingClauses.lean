import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingBands
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingPointwise

/-!
# Offsets and lifts read from an identification over single points

Over every point the offsets and lifts read from an identification use the coordinates of the
strata, commute with their reflections, keep their signs and embed the doubles of the links.

## Main results

* `IsPointReading.injOn`, `immersive`: the doubles are embedded.
* `IsPointReading.support`, `flip`, `sign`: coordinates and signs.
-/

open CategoryTheory Set Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData boxComb)
open CobordismSingularities.StrataSmoothing (standardCoords_radial)
open HigherBord (extendZero)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m M N r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)}
  {ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
  {hM : k ≤ M} {hr : k ≤ r}
  (H : IsPointReading σ ω Q ι h hM hr) (hω : IsIdentificationOn σ ω Q) (hk : k < n)
  (hσ : IsClassConfig σ) (hX : IsLinkData X)

include H hω hk hσ hX

/-- The offsets are injective on the doubles. -/
theorem IsPointReading.injOn (j : Fin (k + 1)) {x : Point n a.len} (hx : x ∈ doubleOn σ Q) :
    InjOn (ι j x) (pointLink σ j M x) :=
  let ⟨v, u, hl⟩ := exists_isLiftOver hσ hx
  (H.offset j x hx).2.injOn hk hX hσ hω hl hx.1 fun w hw ↦ (H.bound j x v u hl hx.1 w hw).1

/-- The offsets are immersive on the doubles. -/
theorem IsPointReading.immersive (j : Fin (k + 1)) {x : Point n a.len} (hx : x ∈ doubleOn σ Q)
    {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) :
    ∀ U ∈ Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M x) e),
      fderiv ℝ (ι j x) e U = 0 → U = 0 :=
  let ⟨v, u, hl⟩ := exists_isLiftOver hσ hx
  (H.offset j x hx).2.immersive hk hX hσ hω hl hx.1 (H.links x hx)
    (fun w hw ↦ (H.bound j x v u hl hx.1 w hw).2) he

omit hω hk hσ hX in
/-- The offsets and lifts commute with the reflections. -/
theorem IsPointReading.flip (i : Fin k) (j : Fin (k + 1)) (hji : j ≤ i.castSucc)
    {x : Point n a.len} (hx : x ∈ doubleOn σ Q) {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) :
    ι j x ((linkStrataCoords hM).flip i e) = (linkStrataCoords hr).flip i (ι j x e) ∧
      ∀ w, h j (x, (linkStrataCoords hr).flip i (ι j x e)) w =
        (linkStrataCoords hr).flip i (h j (x, ι j x e) w) :=
  ⟨(H.offset j x hx).2.2.1 i hji e, H.lift_flip i j hji x hx e he⟩

/-- The offsets keep the signs. -/
theorem IsPointReading.sign (i : Fin k) (j : Fin (k + 1)) (hji : j ≤ i.castSucc)
    {x : Point n a.len} (hx : x ∈ doubleOn σ Q) {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x)
    (hpos : 0 ≤ (linkStrataCoords hM).radial i e) :
    0 ≤ (linkStrataCoords hr).radial i (ι j x e) := by
  obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hx
  rw [standardCoords_radial] at hpos ⊢
  exact not_lt.1 fun h' ↦ hpos.not_gt
    (((H.offset j x hx).2.apply_neg_iff hk hX hσ hω hl hx.1 he hji).1 h')

/-- **The offsets and lifts use the coordinates of the strata.** -/
theorem IsPointReading.support (j : Fin (k + 1)) {x : Point n a.len} (hx : x ∈ doubleOn σ Q)
    {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) :
    (linkStrataCoords hr).proj j (ι j x e) = ι j x e ∧
      ∀ w, (linkStrataCoords hr).proj j (h j (x, ι j x e) w) = h j (x, ι j x e) w := by
  obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hx
  refine ⟨(H.offset j x hx).2.proj_eq_self hk hX hσ hω hl hx.1 he, fun w₀ ↦ ?_⟩
  rw [H.lift_fold j _ ⟨hx, e, he, rfl⟩]
  dsimp only
  rw [congrFun (H.offset j x hx).1 e]
  generalize ((fun q ↦ if (q : ℕ) = 0 ∧ x.1.1 0 < 0 then -w₀.1 q else w₀.1 q, w₀.2) :
    (Fin N → ℝ) × (Fin n → ℝ)) = w
  have hl' := isLiftOver_foldOne.2 hl
  have hQ : (foldOne x).2 ∈ Q := hx.1
  have hx' := hl'.mem_doubleOn hk hσ hQ
  have hu := hl'.pointClasses_eq hk hσ
  replace he : e ∈ pointLink σ j M (foldOne x) := by
    simpa only [pointLink, hu, hl.pointClasses_eq hk hσ] using he
  revert w
  refine pointLink_induction hu hM (P := fun y ↦ ∀ w,
    (linkStrataCoords hr).proj j (h j (foldOne x, ι j (foldOne x) y) w) =
      h j (foldOne x, ι j (foldOne x) y) w) ?_ ?_ he
  · intro y hy hP i hji w
    obtain ⟨h₁, h₂⟩ := H.flip i j hji hx' hy
    rw [h₁, h₂, StrataSmoothing.StrataCoords.proj_flip, hP]
  intro y hy hpos w
  obtain ⟨b, hb, hbw⟩ := H.exists_lift_eq hk hσ hl' hQ (foldOne_foldOne x) w
  rw [hbw j (foldOne x, ι j (foldOne x) y) ⟨hx', y, hy, rfl⟩ rfl]
  obtain ⟨rep, hrep⟩ := exists_link_of_nonneg hu hM hy hpos
  obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl' hQ hrep
    ((mem_span_vec_iff hu (H.links _ hx') hX hrep (U := ((0 : ℕ → ℝ), b))).2
      ⟨0, Submodule.zero_mem _, funext fun q ↦ by simp [extendZero], hb⟩)
  have hlift := H.lift j (foldOne x) v u hl' hQ y b _ hw
  rw [foldOne_foldOne] at hlift
  rw [hlift]
  refine StrataSmoothing.proj_eq_self hr _ j fun p hp ↦ ?_
  unfold extendZero
  split_ifs
  · exact ((hω.pointWall_support hl' hQ hw).2.2.1 p fun h' ↦ hp ⟨h', notMem_empty p⟩).2
  · rfl

end CobordismSingularities.Collar
