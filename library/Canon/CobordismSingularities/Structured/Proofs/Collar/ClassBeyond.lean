import Canon.CobordismSingularities.Proofs.Excision.Locality
import Canon.CobordismSingularities.Proofs.Generic.AdaptedBeyond
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassLinkage
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassMove

/-!
# Points of class configurations with the same adapted coordinates

Linked points of a class configuration have the same adapted coordinates.  Conversely, within the
width of the collars a point lies over one of a deeper stratum with the same adapted coordinates
and over the same point of the base, and the highest of these has its higher radials beyond the
widths.  Two of those with the same adapted coordinates and time are mirror copies of one point,
so points with the same time and adapted coordinates lie over one point of the base.

## Main results

* `CobordismSingularities.Collar.IsClassConfig.adapted_eq_of_linked`: linked points.
* `CobordismSingularities.Collar.IsClassConfig.base_eq_of_adapted_eq`: one point of the base.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision
open CobordismSingularities.Generic (InLevel adapted)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k m : ℕ} {X : SingularityShape n (k + 1)} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (classType X P)) m K a}

/-- The position of a point of a class configuration outside its stratum has no square. -/
theorem IsClassConfigPart.squareCoord_eq_zero {β : Fin m} (hσ : IsClassConfigPart σ β)
    {p : σ.family.total} (hp : p.1 ∈ σ.family.part β) {r : ℕ}
    (hr : ¬InLevel (k + 1) (classCodim (value σ p)) r) : squareCoord n (k + 1) p.1.1.1 r = 0 := by
  have h := hσ.support p hp r fun hmem ↦ hr (mem_stratumCoords_iff_inLevel.1 hmem)
  simp [squareCoord, h]

/-- **Linked points have the same adapted coordinates.** -/
theorem IsClassConfig.adapted_eq_of_linked (hσ : IsClassConfig σ) {d e : ℕ → ℝ}
    (hd : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < d i) (hde : ∀ i ∈ Finset.Icc 1 (k + 1), d i ≤ e i)
    {p q : σ.family.total}
    (hR : (pointValue σ p, pointValue σ q) ∈ positionLinkage (classType X P) (k + 1)) :
    adapted (k + 1) d e (squareCoord n (k + 1) p.1.1.1) =
      adapted (k + 1) d e (squareCoord n (k + 1) q.1.1.1) := by
  obtain ⟨j, i, hji, hpj, hqi, hwall, hcoord⟩ := hR
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  exact adapted_eq_of_foldedCoords hd hde hji hwall hcoord
    (fun r hr ↦ (hσ β).support p hβ r (by rwa [(hσ β).isTaggedPart.tag_eq hβ hpj]))
    (fun r hr ↦ (hσ γ).support q hγ r (by rwa [(hσ γ).isTaggedPart.tag_eq hγ hqi]))

variable {B : Type} [TopologicalSpace B] (π : C(P, B))
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)
  {T : Set ((Fin n → ℝ) × TopologicalSimplex a.len)} {c : ℝ} {d : ℕ → ℝ}

/-- **The deepest point below.** Within the width of the collars each point lies over one with the
same adapted coordinates and point of the base and with higher radials beyond the widths. -/
theorem IsClassConfig.exists_beyond (hσ : IsClassConfig σ) (hc : 0 < c)
    (hcol : ∀ (i : Fin (k + 1)) (β : Fin m) (z : Point n a.len × (ConfigValue X × P)),
      timeParam z.1 ∈ T → codim z.2.1 ≤ i → z.1.1.1 (radialCoord (k + 1) i) < c →
        (z ∈ liftStrata σ β ↔ (z.1, z.2.1) ∈ coneSet i (classSlice σ β z.2.2)))
    (hd : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < d i ∧ d i < c ^ 2) (p : σ.family.total)
    (hp : timeParam p.1 ∈ T) :
    ∃ q : σ.family.total, timeParam q.1 = timeParam p.1 ∧
      classPointBase π hπ (value σ q) = classPointBase π hπ (value σ p) ∧
      adapted (k + 1) d d (squareCoord n (k + 1) q.1.1.1) =
        adapted (k + 1) d d (squareCoord n (k + 1) p.1.1.1) ∧
      ∀ i, classCodim (value σ q) < i → i ≤ k + 1 →
        d i < squareCoord n (k + 1) q.1.1.1 (k + 1 - i) := by
  classical
  let s : Finset ℕ := (Finset.Icc 1 (k + 1)).filter fun i ↦
    classCodim (value σ p) < i ∧ squareCoord n (k + 1) p.1.1.1 (k + 1 - i) ≤ d i
  by_cases hs : s = ∅
  · refine ⟨p, rfl, rfl, rfl, fun i hi hik ↦ not_le.1 fun hle ↦ ?_⟩
    have : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hik⟩, hi, hle⟩
    simp [hs] at this
  -- the highest level within the width
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image id (Finset.nonempty_iff_ne_empty.2 hs)
  obtain ⟨hiI, hji, hid⟩ := Finset.mem_filter.1 hi
  obtain ⟨hi₁, hik⟩ := Finset.mem_Icc.1 hiI
  let i' : Fin (k + 1) := ⟨i - 1, by omega⟩
  have hii : (i' : ℕ) + 1 = i := Nat.sub_add_cancel hi₁
  have hrad : radialCoord (k + 1) i' = k + 1 - i := congrArg (k + 1 - ·) hii
  obtain ⟨v, u, hv⟩ := exists_classMk_eq (value σ p)
  rw [← hv, classCodim_classMk] at hji
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  have hsq : squareCoord n (k + 1) p.1.1.1 (k + 1 - i) = coordPart n p.1.1.1 (k + 1 - i) ^ 2 :=
    if_pos (by omega)
  have hzc : foldedCoord p.1.1.1 v (radialCoord (k + 1) i') < c := by
    rw [hrad]
    show fold _ _ _ < c
    rw [fold, if_pos (by omega)]
    exact abs_lt_of_sq_lt_sq ((hsq ▸ hid).trans_lt (hd i hiI).2) hc.le
  obtain ⟨pS, r, w, vS, hpS, hvS, hcS, hs', ht, hfold⟩ := exists_below_of_mem_coneSet
    ((hcol i' β (((foldedCoord p.1.1.1 v, p.1.1.2), p.1.2), (v, u)) hp
      (Nat.le_sub_one_of_lt hji) hzc).1 ⟨p.1, hβ, hv.symm, rfl⟩)
  rw [hii] at hcS
  have heq : ∀ q, InLevel (k + 1) i q →
      squareCoord n (k + 1) pS.1.1.1 q = squareCoord n (k + 1) p.1.1.1 q := fun q hq ↦ by
    have h := fold_eq_of_cone (c := codim v) i' (Nat.le_sub_one_of_lt hji) hfold
      (q := q) (by rw [hii]; exact mem_stratumCoords_iff_inLevel.2 hq)
    rw [hii] at h
    rcases hq with ⟨hq₁, hq₂⟩ | ⟨hq₁, -⟩
    · simp only [fold, if_pos (show q < k + 1 - i by omega)] at h
      simp only [squareCoord, if_pos hq₁]
      exact ((sq_eq_sq_iff_abs_eq_abs _ _).2 h).symm
    · simp only [fold, if_neg (show ¬q < k + 1 - i by omega)] at h
      simp only [squareCoord, if_neg (show ¬q < k + 1 by omega), h]
  refine ⟨pS, Prod.ext ht hs', ?_, ?_, fun l hl hlk ↦ ?_⟩
  · rw [hvS, ← hv]
    rfl
  · refine Generic.adapted_eq_of_plateau hiI (hd i hiI).1 le_rfl heq ?_ hid
    rw [(hσ β).squareCoord_eq_zero hpS (by
      rw [hcS]
      rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)]
    exact (hd i hiI).1.le
  · rw [hcS] at hl
    rw [heq _ (Or.inl ⟨by omega, by omega⟩)]
    refine not_le.1 fun hle ↦ ?_
    have hls : l ∈ s := Finset.mem_filter.2
      ⟨Finset.mem_Icc.2 ⟨by omega, hlk⟩, by rw [← hv, classCodim_classMk]; omega, hle⟩
    exact absurd (hmax l hls) (not_le.2 hl)

/-- **One point of the base.** Within the width of the collars points with the same time and
adapted coordinates lie over one point of the base. -/
theorem IsClassConfig.base_eq_of_adapted_eq (hσ : IsClassConfig σ) (hc : 0 < c)
    (hcol : ∀ (i : Fin (k + 1)) (β : Fin m) (z : Point n a.len × (ConfigValue X × P)),
      timeParam z.1 ∈ T → codim z.2.1 ≤ i → z.1.1.1 (radialCoord (k + 1) i) < c →
        (z ∈ liftStrata σ β ↔ (z.1, z.2.1) ∈ coneSet i (classSlice σ β z.2.2)))
    (hd : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < d i ∧ d i < c ^ 2) {p q : σ.family.total}
    (hp : timeParam p.1 ∈ T) (hpq : timeParam p.1 = timeParam q.1)
    (h : adapted (k + 1) d d (squareCoord n (k + 1) p.1.1.1) =
      adapted (k + 1) d d (squareCoord n (k + 1) q.1.1.1)) :
    classPointBase π hπ (value σ p) = classPointBase π hπ (value σ q) := by
  obtain ⟨p', htp, hbp, hap, hyp⟩ := hσ.exists_beyond π hπ hc hcol hd p hp
  obtain ⟨q', htq, hbq, haq, hyq⟩ := hσ.exists_beyond π hπ hc hcol hd q (hpq ▸ hp)
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p'.2
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q'.2
  have hle : ∀ w : (classType X P).Value, classCodim w ≤ k + 1 := fun w ↦ by
    obtain ⟨v, u, rfl⟩ := exists_classMk_eq w
    exact Fin.is_le _
  obtain ⟨hj, hsq⟩ := Generic.eq_of_adapted_eq_of_beyond (fun i hi ↦ (hd i hi).1) (hle _) (hle _)
    (fun r hr ↦ (hσ β).squareCoord_eq_zero hβ hr) (fun r hr ↦ (hσ γ).squareCoord_eq_zero hγ hr)
    hyp hyq (hap.trans (h.trans haq.symm))
  have hst := (hσ γ).standIn q' hγ
  rw [← hj] at hst
  obtain ⟨hmem, hval⟩ := (hσ β).isTaggedPart.invariant p' hβ q'.1.1.1 hst (funext fun r ↦ by
    have hr := congrFun hsq r
    by_cases hr' : r ∈ stratumCoords (k + 1) (classCodim (value σ p'))
    · unfold fold
      rcases hr' with hlt | ⟨hge, -⟩
      · rw [if_pos hlt, if_pos hlt]
        simp only [squareCoord, if_pos (show r < k + 1 by omega)] at hr
        exact ((sq_eq_sq_iff_abs_eq_abs _ _).1 hr).symm
      · rw [if_neg (by omega), if_neg (by omega)]
        simp only [squareCoord, if_neg (show ¬r < k + 1 by omega)] at hr
        exact hr.symm
    · simp [fold, (hσ β).support p' hβ r hr', (hσ γ).support q' hγ r (hj ▸ hr')])
  have ht : timeParam p'.1 = timeParam q'.1 := htp.trans (hpq.trans htq.symm)
  have e : ((q'.1.1.1, p'.1.1.2), p'.1.2) = q'.1 :=
    Prod.ext (Prod.ext rfl (congrArg Prod.fst ht :)) (congrArg Prod.snd ht :)
  have hpq' : value σ q' = value σ p' := by
    rw [← hval]
    exact congrArg (value σ) (Subtype.ext e.symm)
  rw [← hbp, ← hbq, hpq']

end CobordismSingularities.Collar
