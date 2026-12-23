import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarOpen
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarWallsClauses
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedStrata

/-!
# The offsets of a collar family form families of manifolds

A point of the double next to the wall and an offset over it, put in the summands of the collar
and of the link, make a point of the double of a stratum of the collar family, and every point of
this double is one such sum.  So the offsets are these doubles read in the two summands: they form
families of compact manifolds over the double next to the wall, their tangent pairs are the
tangent vectors of the doubles, and the walls give such pairs.

## Main results

* `CobordismSingularities.Collar.mem_offsetPairs_collarWalls_iff`: the offsets are the doubles.
* `CobordismSingularities.Collar.isFamilyOver_offsetPairs_collarWalls`: they form families.
* `CobordismSingularities.Collar.family_collarWalls`: the clause of identifications on families.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (collarCoords coordPart fold fold_fold placePoint placeCoord
  coordPart_placeCoord verticalTangent_apply_eq_zero)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep IsConfig IsCollarFamily
  IsLinkData boxComb boxFrame forgetCollar collarType doublePart mkValue strata map_boxComb)
open HigherBord (extendZero)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k r : ℕ}

/-! ### The two summands -/

/-- A vector of the double next to the wall and one over it, put in their summands. -/
abbrev collarLinkSum (n k r : ℕ) : Ambient n × (Fin r → ℝ) →L[ℝ] Ambient n :=
  sumPairs n r (bulkCoord k) (wallCoord_injective k) (linkCoord_injective k.le_succ)

/-- A vector read in the two summands. -/
abbrev collarLinkRead (n k r : ℕ) : Ambient n →L[ℝ] Ambient n × (Fin r → ℝ) :=
  readPairs n r (wallCoord k) (linkCoord (k + 1) k) (bulkCoord_injective k)

/-- The sum of a moved vector and an offset. -/
theorem collarLinkSum_fst (y : Ambient n × (Fin r → ℝ)) :
    (collarLinkSum n k r y).1 = collarMove k y.1.1 + linkEmb (k + 1) k (extendZero r y.2) :=
  rfl

/-- The summands of a sum are read back. -/
theorem collarLinkRead_collarLinkSum {y : Ambient n × (Fin r → ℝ)}
    (hy : ∀ p ∉ stratumCoords (k + 1) k, y.1.1 p = 0) :
    collarLinkRead n k r (collarLinkSum n k r y) = y :=
  readPairs_sumPairs (wallCoord_injective k) (bulkCoord_injective k)
    (linkCoord_injective k.le_succ) (disjoint_range_wallCoord k)
    fun q hq ↦ hy q (range_bulkCoord k ▸ hq)

/-- A vector using finitely many coordinates of the link is the sum of its summands. -/
theorem collarLinkSum_collarLinkRead {v : Ambient n}
    (hv : ∀ p, r ≤ p → v.1 (linkCoord (k + 1) k p) = 0) :
    collarLinkSum n k r (collarLinkRead n k r v) = v := by
  refine Prod.ext ?_ rfl
  rw [collarLinkSum_fst]
  have h : extendZero r (collarLinkRead n k r v).2 = linkBack k v.1 := funext fun p ↦ by
    by_cases hp : p < r
    · simp [extendZero, hp, readPairs, linkBack]
    · simp [extendZero, hp, linkBack, hv p (not_lt.1 hp)]
  rw [h]
  exact collarMove_collarBack_add v.1

/-- Below a bound lie finitely many coordinates of a link. -/
theorem exists_le_linkCoord (k N : ℕ) : ∃ r, ∀ p, r ≤ p → N ≤ linkCoord (k + 1) k p := by
  obtain ⟨M, hM⟩ :=
    ((Set.finite_Iio N).preimage (linkCoord_injective (k := k + 1) (i := k) k.le_succ).injOn
      ).bddAbove
  exact ⟨M + 1, fun p hp ↦ not_lt.1 fun h ↦ absurd (hM h) (not_le.2 hp)⟩

/-- Below a bound lie finitely many coordinates of the collar. -/
theorem exists_bulkCoord_lt (k N : ℕ) : ∃ M, ∀ q, wallCoord k q < N → bulkCoord k q < M := by
  obtain ⟨M, hM⟩ :=
    (((Set.finite_Iio N).preimage (wallCoord_injective k).injOn).image (bulkCoord k)).bddAbove
  exact ⟨M + 1, fun q hq ↦ Nat.lt_succ_of_le (hM ⟨q, hq, rfl⟩)⟩

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  (hk : k < n) (hX : IsLinkData X) (hσ : IsClassConfig σ) (hc : IsConfig (forgetCollar τ))
  (hτ : IsCollarFamily τ) (hs : IsShadow σ τ) {β : Fin m} {j : Fin (k + 1)}

include hk hX hσ hc hτ hs

/-! ### The offsets are the doubles -/

/-- **The offsets are the doubles.** A point and an offset over it are a pair of the offsets
exactly when their sum is in the double of the stratum. -/
theorem mem_offsetPairs_collarWalls_iff {x : Point n a.len × (Fin r → ℝ)} :
    x ∈ offsetPairs σ (collarWalls τ) β j r ↔
      (∀ p ∉ stratumCoords (k + 1) k, x.1.1.1 p = 0) ∧
        (collarLinkSum n k r (x.1.1, x.2), x.1.2) ∈ doublePart (forgetCollar τ) β j := by
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  have hjn : (j : ℕ) ≤ n := hjk.trans hk.le
  have hfold : ∀ w : ℕ → ℝ, (∀ p ∉ stratumCoords (k + 1) k, w p = 0) →
      ∀ p ∉ stratumCoords (k + 1) k, fold 1 w p = 0 := fun w hw p hp ↦ by
    simp [fold, hw p hp]
  constructor
  · rintro ⟨hw, z, hz, hzp, e, he⟩
    have hsupp : ∀ p ∉ stratumCoords (k + 1) k, x.1.1.1 p = 0 :=
      fun p hp ↦ (hσ β).classDouble_support hw hp
    have hwalls := isWalls_collarWalls hk hX hc hτ hs hz
    obtain ⟨rE, hE, -⟩ := (hwalls.domain j e 0).1 ⟨_, he⟩
    obtain ⟨pt, r₁, hover⟩ := hwalls.exists_offset_isOver hE
    obtain rfl := hwalls.point_eq _ _ _ _ _ _ _ _ hover.offset he
    obtain ⟨-, -, r₀, -, -, hck, -, -, hprod, -⟩ := exists_product_collarWalls hk hX hc hτ hs hz
    obtain rfl := hck rfl
    obtain ⟨hd, -⟩ := mem_doublePart_of_mem_strata (hc β) (j := j.castLE (Nat.le_succ _)) hjn
      (hprod _ ⟨_, rfl, j, e, rE, hE, _, r₁, hover, rfl, rfl⟩)
    obtain ⟨hd', -⟩ := mem_doublePart_of_fold hjn hc hd
      (c := collarMove k x.1.1.1 + linkEmb (k + 1) k (extendZero r x.2)) (by
        show fold (k + 1 - (j : ℕ)) _ = fold (k + 1 - (j : ℕ)) (_ + z.1.1.1)
        rw [hzp, add_comm (linkEmb (k + 1) k _), fold_collarMove_add hjk hsupp,
          fold_collarMove_add hjk (hfold _ hsupp), fold_fold le_rfl, fold_fold le_rfl])
    rw [hzp] at hd'
    exact ⟨hsupp, hd'⟩
  · rintro ⟨hsupp, hd⟩
    set c' := fold (k + 1 - (j : ℕ)) (collarLinkSum n k r (x.1.1, x.2)).1 with hc'
    have hc'sum : c' = collarMove k (fold 1 x.1.1.1) +
        linkEmb (k + 1) k (fold (k - (j : ℕ)) (extendZero r x.2)) :=
      fold_collarMove_add hjk hsupp _
    obtain ⟨hd', -⟩ := mem_doublePart_of_fold hjn hc hd (c := c') (fold_fold le_rfl _)
    let q' : Point n a.len := ((c', x.1.1.2), x.1.2)
    let P : τ.family.total := ⟨placePoint j q', τ.family.mem_total_of_mem_part hd'⟩
    have hcod : Structured.Excision.codim (value (forgetCollar τ) P) = j := (hc β).codim_place hd'
    obtain ⟨rec, -, -, hget⟩ := exists_collarRep hτ P (hcod.trans_le hjk)
    have hback : collarBack k c' = fold 1 x.1.1.1 := by
      rw [hc'sum, collarBack_collarMove_add (hfold _ hsupp)]
    have hcol : Excision.collarPoint k P.1 =
        ((collarMove k (fold 1 x.1.1.1), x.1.1.2), x.1.2) := by
      rw [collarPoint_placePoint]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      show collarMove k (fold 1 (collarBack k c')) = _
      rw [hback, fold_fold le_rfl]
    set z : Point n a.len × StratumRep X (Fin.last k).succ :=
      (((collarMove k (fold 1 x.1.1.1), x.1.1.2), x.1.2), rec) with hzdef
    have hz : z ∈ identifiedReps σ (collarWalls τ) β k :=
      (mem_identifiedReps_collarWalls_collar hX hc hτ hs).2 ⟨P, hd', hcol, hget⟩
    obtain ⟨-, -, r₀, -, -, hck, -, -, -, hall⟩ := exists_product_collarWalls hk hX hc hτ hs hz
    obtain rfl := hck rfl
    have hmem : (q', value (forgetCollar τ) P) ∈ strata (forgetCollar τ) β := by
      refine ⟨P.1, hd', Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl⟩
      show c' = fold (k + 1 - Structured.Excision.codim (value (forgetCollar τ) P))
        (coordPart n (placeCoord n j c'))
      rw [hcod, coordPart_placeCoord, hc', fold_fold le_rfl]
    obtain ⟨_, rfl, j', e, rE, -, pt, r', hover, h₁, h₂⟩ := hall _ hmem (hcod.trans_le hjk)
      (fun q hq ↦ by
        show c' q = collarMove k (fold 1 x.1.1.1) q
        rw [hc'sum, Pi.add_apply, linkEmb_eq_zero (fun p hp ↦
          notMem_range_linkCoord_of_mem_collarCoords hq ⟨p, hp⟩), add_zero]) rfl
    obtain rfl : j' = j :=
      Fin.ext ((congrArg Structured.Excision.codim h₂).symm.trans hcod)
    have hpt : pt = linkEmb (k + 1) k (fold (k - (j' : ℕ)) (extendZero r x.2)) := by
      have h : c' = pt + collarMove k (fold 1 x.1.1.1) :=
        congrArg (fun q : Point n a.len ↦ q.1.1) h₁
      rw [hc'sum, add_comm pt] at h
      exact (add_left_cancel h).symm
    refine ⟨?_, z, hz, rfl, e, hpt ▸ hover.offset⟩
    obtain ⟨zS, hS, hS', hcS, h₁', -, -⟩ := (hσ β).exists_mem_of_identifiedReps hk hz
    obtain ⟨hwd, -⟩ := (hσ β).mem_classDouble_of_mem_liftStrata hk.le hS hcS
    simp only [hzdef, Prod.ext_iff] at h₁'
    refine (hσ β).mem_classDouble_of_fold hk.le hwd h₁'.1.2 h₁'.2 ?_
    rw [show k + 1 - k = 1 by omega, ← collarMove_injOn (hfold _ hsupp) hS'.1 h₁'.1.1,
      fold_fold le_rfl]

/-- A point of a double read in the two summands is a pair of the offsets. -/
theorem collarLinkRead_mem_offsetPairs {q : Point n a.len}
    (hr : ∀ p, r ≤ p → q.1.1 (linkCoord (k + 1) k p) = 0)
    (hq : q ∈ doublePart (forgetCollar τ) β j) :
    ((((collarLinkRead n k r q.1).1, q.2), (collarLinkRead n k r q.1).2) :
      Point n a.len × (Fin r → ℝ)) ∈ offsetPairs σ (collarWalls τ) β j r :=
  (mem_offsetPairs_collarWalls_iff hk hX hσ hc hτ hs).2
    ⟨fun _ hp ↦ collarBack_eq_zero q.1.1 hp,
      (congrArg (fun v ↦ ((v, q.2) : Point n a.len)) (collarLinkSum_collarLinkRead hr)).symm ▸ hq⟩

omit hσ in
/-- **The vectors of the walls are tangent to the doubles.** -/
theorem mem_verticalTangent_of_mem_walls {z : Point n a.len × StratumRep X (Fin.last k).succ}
    (hz : z ∈ identifiedReps σ (collarWalls τ) β k) {e pt V : ℕ → ℝ} {U : Ambient n}
    (hw : ((e, U), (pt, V)) ∈ z.2.walls j) :
    (((pt + z.1.1.1, z.1.1.2), z.1.2) : Point n a.len) ∈ doublePart (forgetCollar τ) β j ∧
      ((V, 0) + boxComb ((Fin.last k).succ : ℕ) z.2.vec U.2 : Ambient n) ∈
        verticalTangent (doublePart (forgetCollar τ) β j)
          (((pt + z.1.1.1, z.1.1.2), z.1.2) : Point n a.len) := by
  have hjn : (j : ℕ) ≤ n := (Nat.lt_succ_iff.1 j.isLt).trans hk.le
  have hwalls := isWalls_collarWalls hk hX hc hτ hs hz
  obtain ⟨rE, hE, hU⟩ := (hwalls.domain j e U).1 ⟨_, hw⟩
  obtain ⟨pt', r₁, hover⟩ := hwalls.exists_offset_isOver hE
  obtain rfl := hwalls.point_eq _ _ _ _ _ _ _ _ hover.offset hw
  obtain ⟨-, -, r₀, -, -, hck, -, -, hprod, -⟩ := exists_product_collarWalls hk hX hc hτ hs hz
  obtain rfl := hck rfl
  have hmem := hprod (((pt' + z.1.1.1, z.1.1.2), z.1.2), mkValue (j.castLE (Nat.le_succ _)) r₁)
    ⟨_, rfl, j, e, rE, hE, _, r₁, hover, rfl, rfl⟩
  obtain ⟨hd, hv⟩ := mem_doublePart_of_mem_strata (hc β) (j := j.castLE (Nat.le_succ _)) hjn hmem
  refine ⟨hd, ?_⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hU
  obtain ⟨V', hV', hsum⟩ := hwalls.exists_sum hover.offset Finset.univ b (U := rE.vec)
    (E := r₁.vec) fun q _ ↦ hover.vec q
  obtain rfl : V = V' := (congrArg Prod.snd (hwalls.unique j _ hw _ hV' rfl) :)
  rw [← hsum]
  refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
  rw [(hc β).verticalTangent_doublePart hjn hd, Submodule.mem_comap]
  refine (((hc β).frame ⟨_, τ.family.mem_total_of_mem_part hd⟩ hd ?_ _ r₁ hv).2.1 d).1
  intro p hp
  show 0 ≤ coordPart n (placeCoord n j (pt' + z.1.1.1)) p
  rw [coordPart_placeCoord]
  exact (apply_of_mem_strata (hc β) hmem).2
    (lt_of_lt_of_eq hp (congrArg (k + 1 - ·) ((hc β).codim_place hd)))

/-! ### The family -/

/-- **The tangent pairs of the offsets** are the tangent vectors of the double, read. -/
theorem overTangent_offsetPairs_collarWalls
    (hr : ∀ q ∈ doublePart (forgetCollar τ) β j, ∀ p, r ≤ p →
      q.1.1 (linkCoord (k + 1) k p) = 0) {x : Point n a.len × (Fin r → ℝ)}
    (hx : x ∈ offsetPairs σ (collarWalls τ) β j r) :
    overTangent (offsetPairs σ (collarWalls τ) β j r) x =
      (verticalTangent (doublePart (forgetCollar τ) β j)
        (collarLinkSum n k r (x.1.1, x.2), x.1.2)).map (collarLinkRead n k r).toLinearMap := by
  obtain ⟨hsupp, hd⟩ := (mem_offsetPairs_collarWalls_iff hk hX hσ hc hτ hs).1 hx
  have hfib : fibreOver (offsetPairs σ (collarWalls τ) β j r) x.1.2 =
      collarLinkRead n k r '' fibre (doublePart (forgetCollar τ) β j) x.1.2 := by
    refine subset_antisymm (fun y hy ↦ ?_) (image_subset_iff.2 fun v hv ↦ ?_)
    · obtain ⟨hy₁, hy₂⟩ := (mem_offsetPairs_collarWalls_iff hk hX hσ hc hτ hs).1 hy
      exact ⟨_, hy₂, collarLinkRead_collarLinkSum hy₁⟩
    · exact collarLinkRead_mem_offsetPairs hk hX hσ hc hτ hs (q := (v, x.1.2)) (hr _ hv) hv
  have h := span_tangentConeAt_image_of_leftInvOn (collarLinkRead n k r) (collarLinkSum n k r)
    (S := fibre (doublePart (forgetCollar τ) β j) x.1.2)
    (fun v hv ↦ collarLinkSum_collarLinkRead (hr ((v, x.1.2) : Point n a.len) hv))
    (x := collarLinkSum n k r (x.1.1, x.2)) hd
  rw [collarLinkRead_collarLinkSum (y := (x.1.1, x.2)) hsupp, ← hfib] at h
  exact h

/-- **The offsets form a family of compact manifolds** over the double next to the wall. -/
theorem isFamilyOver_offsetPairs_collarWalls {N : ℕ} (hN : ∀ q ∈ doublePart (forgetCollar τ) β j,
      ∀ p, N ≤ p → q.1.1 p = 0)
    (hfam : IsFibrewiseSubmanifold (n - j) (inclPoint N ⁻¹' doublePart (forgetCollar τ) β j))
    (hr : ∀ p, r ≤ p → N ≤ linkCoord (k + 1) k p) :
    IsFamilyOver (n - k) (k - j) (classDouble σ β k) (offsetPairs σ (collarWalls τ) β j r) := by
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  have hD := (hc β).isBordismFamilyOfDim_doublePart (hjk.trans hk.le)
  have hclass := (hσ β).isBordismFamilyOfDim_classDouble hk.le
  have hrD : ∀ q ∈ doublePart (forgetCollar τ) β j, ∀ p, r ≤ p →
      q.1.1 (linkCoord (k + 1) k p) = 0 := fun q hq p hp ↦ hN q hq _ (hr p hp)
  refine ⟨fun x hx ↦ hx.1, ?_, fun x hx v hv ↦ ?_, fun x hx hxM ↦ ?_, ?_⟩
  · obtain ⟨B, hB⟩ := exists_bulkCoord_lt k N
    obtain ⟨M₀, hM₀⟩ := hclass.exists_chart_le
    obtain ⟨M, hMB, hMM⟩ : ∃ M, B ≤ M ∧ M₀ ≤ M :=
      ⟨max B M₀, le_max_left _ _, le_max_right _ _⟩
    refine ⟨M, (hM₀ M hMM).1, ?_⟩
    rw [show n - k + (k - (j : ℕ)) = n - j by omega]
    let g := (projPair n r M).comp ((collarLinkRead n k r).comp (inclLinear n N))
    let g' := (projLinear n N).comp ((collarLinkSum n k r).comp (inclPair n r M))
    have hincl : ∀ w, inclPair n r M (g w) = collarLinkRead n k r (inclLinear n N w) := fun w ↦ by
      refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
      by_cases hq : q < M
      · simp [g, inclPair, projPair, inclLinear, projLinear, hq]
      · have h0 : push (bulkCoord k) ((inclLinear n N w).1 ∘ wallCoord k) q = 0 := by
          by_cases hb : q ∈ range (bulkCoord k)
          · obtain ⟨p, rfl⟩ := hb
            rw [push_apply (bulkCoord_injective k)]
            have hp : ¬ wallCoord k p < N := fun h ↦ hq ((hB p h).trans_le hMB)
            simp [inclLinear, hp]
          · exact push_apply_of_notMem hb _
        rw [show (collarLinkRead n k r (inclLinear n N w)).1.1 q = 0 from h0]
        simp [inclPair, inclLinear, hq]
    have hread : ∀ w, collarLinkSum n k r (collarLinkRead n k r (inclLinear n N w)) =
        inclLinear n N w := fun w ↦ collarLinkSum_collarLinkRead fun p hp ↦ by
      simp [inclLinear, not_lt.2 (hr p hp)]
    have hback : ∀ w, g' (g w) = w := fun w ↦ by
      show projLinear n N (collarLinkSum n k r (inclPair n r M (g w))) = w
      rw [hincl, hread, projLinear_inclLinear]
    convert hfam.image_of_retraction g g' hback using 1
    ext ⟨v, s⟩
    constructor
    · intro hv
      have hv' : (inclPoint M (v.1, s), v.2) ∈ offsetPairs σ (collarWalls τ) β j r := hv
      rw [inclPoint_eq] at hv'
      obtain ⟨hsupp, hd⟩ := (mem_offsetPairs_collarWalls_iff hk hX hσ hc hτ hs).1 hv'
      let y : Point n a.len := (collarLinkSum n k r (inclPair n r M v), s)
      have hin : inclPoint N (projLinear n N y.1, s) = y := inclPoint_projLinear (hN y hd)
      refine ⟨(projLinear n N y.1, s),
        (show inclPoint N (projLinear n N y.1, s) ∈ doublePart (forgetCollar τ) β j from
          hin.symm ▸ (show y ∈ doublePart (forgetCollar τ) β j from hd)), Prod.ext ?_ rfl⟩
      rw [inclPoint_eq] at hin
      show g _ = v
      rw [← projPair_inclPair v]
      refine congrArg (projPair n r M) ?_
      show collarLinkRead n k r (inclLinear n N (projLinear n N y.1)) = _
      rw [show inclLinear n N (projLinear n N y.1) = y.1 from congrArg Prod.fst hin]
      exact collarLinkRead_collarLinkSum hsupp
    · rintro ⟨⟨w, s⟩, hw, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      have hw' : inclPoint N (w, s) ∈ doublePart (forgetCollar τ) β j := hw
      rw [inclPoint_eq] at hw'
      show (inclPoint M ((g w).1, s), (g w).2) ∈ offsetPairs σ (collarWalls τ) β j r
      have h := collarLinkRead_mem_offsetPairs hk hX hσ hc hτ hs
        (q := (inclLinear n N w, s)) (hrD _ hw') hw'
      rw [← hincl] at h
      rw [inclPoint_eq]
      exact h
  · obtain ⟨hsupp, hd⟩ := (mem_offsetPairs_collarWalls_iff hk hX hσ hc hτ hs).1 hx
    obtain ⟨-, hfr, hfin⟩ := ((hσ β).isTurnable k).verticalTangent_eq
      (σ.family.isBordismFamily β) hk.le (show x.1 ∈ placePoint k ⁻¹' σ.family.part β from hx.1)
    have hmaps : MapsTo (readCollar k) (doublePart (forgetCollar τ) β j) (classDouble σ β k) :=
      fun q hq ↦ (collarLinkRead_mem_offsetPairs (r := r) hk hX hσ hc hτ hs (hrD q hq) hq).1
    have hpt : projPoint (bulkCoord_injective k) (wallCoord k)
        ((collarLinkSum n k r (x.1.1, x.2), x.1.2) : Point n a.len) = x.1 :=
      Prod.ext (congrArg Prod.fst (collarLinkRead_collarLinkSum (y := (x.1.1, x.2)) hsupp) :) rfl
    have hle := map_verticalTangent_projPoint_le (bulkCoord_injective k) hmaps
      ((collarLinkSum n k r (x.1.1, x.2), x.1.2) : Point n a.len)
    rw [hpt] at hle
    have : FiniteDimensional ℝ (verticalTangent (classDouble σ β k) x.1) := hfin
    have heq := Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_map_readVector hk hX hc hτ hd).trans hfr.symm)
    rw [← heq] at hv
    obtain ⟨y, hy, hyv⟩ := hv
    refine ⟨collarLinkRead n k r y, ?_, hyv⟩
    rw [overTangent_offsetPairs_collarWalls hk hX hσ hc hτ hs hrD hx]
    exact ⟨y, hy, rfl⟩
  · refine (mem_offsetPairs_collarWalls_iff hk hX hσ hc hτ hs).2
      ⟨fun p hp ↦ (hσ β).classDouble_support hxM hp, hD.isClosed _ ?_ ?_⟩
    · let Φ : Point n a.len × (Fin r → ℝ) → Point n a.len :=
        fun y ↦ (collarLinkSum n k r (y.1.1, y.2), y.1.2)
      have hΦ : Continuous Φ := ((collarLinkSum n k r).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
          (continuous_snd.comp continuous_fst)
      exact map_mem_closure (f := Φ) hΦ hx
        fun y hy ↦ ((mem_offsetPairs_collarWalls_iff hk hX hσ hc hτ hs).1 hy).2
    · show timeParam x.1 ∈ τ.family.intervals.box
      rw [hs.intervals_eq]
      exact hclass.mem_box _ hxM
  · refine Bornology.forall_isBounded_image_eval_iff.1 fun p ↦ ?_
    refine (Bornology.forall_isBounded_image_eval_iff.2 hD.bounded
      (linkCoord (k + 1) k p)).subset ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨hsupp, hd⟩ := (mem_offsetPairs_collarWalls_iff hk hX hσ hc hτ hs).1 hx
    exact ⟨_, ⟨_, hd, rfl⟩,
      congrFun (congrArg Prod.snd (collarLinkRead_collarLinkSum (y := (x.1.1, x.2)) hsupp)) p⟩

/-- **The offsets of a collar family are families of manifolds**, to which its walls are
tangent. -/
theorem family_collarWalls (β : Fin m) (j : Fin (k + 1)) : ∃ r : ℕ,
    (∀ z ∈ identifiedReps σ (collarWalls τ) β k, ∀ w ∈ z.2.walls j, ∀ p, r ≤ p →
      w.2.1 (linkCoord (k + 1) k p) = 0 ∧ w.2.2 (linkCoord (k + 1) k p) = 0) ∧
    IsFamilyOver (n - k) (k - j) (classDouble σ β k) (offsetPairs σ (collarWalls τ) β j r) ∧
    ∀ x ∈ offsetPairs σ (collarWalls τ) β j r, ∀ v : Excision.ConfigValue (pointShape n k),
      ∀ u : X.Frame (Fin.last k).succ, (x.1, (v, u)) ∈ liftStrata σ β →
        Excision.codim v = k → ∀ e U V,
          ((e, U), (linkEmb (k + 1) k (extendZero r x.2), V)) ∈
              collarWalls τ ((collarMove k x.1.1.1, x.1.1.2), x.1.2) u j →
            (boxComb (k + 1) v.2 U.2, fun q : Fin r ↦ linkBack k V q) ∈
              overTangent (offsetPairs σ (collarWalls τ) β j r) x := by
  have hjn : (j : ℕ) ≤ n := (Nat.lt_succ_iff.1 j.isLt).trans hk.le
  obtain ⟨N, hN, hfam⟩ := ((hc β).isBordismFamilyOfDim_doublePart hjn).exists_chart
  obtain ⟨r, hr⟩ := exists_le_linkCoord k N
  refine ⟨r, fun z hz w hw p hp ↦ ?_, isFamilyOver_offsetPairs_collarWalls hk hX hσ hc hτ hs hN
    hfam hr, fun x hx v u hS hcv e U V hV ↦ ?_⟩
  · obtain ⟨⟨e, U⟩, pt, V⟩ := w
    obtain ⟨hd, hT⟩ := mem_verticalTangent_of_mem_walls hk hX hc hτ hs hz hw
    have hcol := notMem_range_linkCoord_of_mem_collarCoords (k := k)
      (p := linkCoord (k + 1) k p)
    have hout : linkCoord (k + 1) k p ∉ collarCoords k := fun h ↦ hcol h ⟨p, rfl⟩
    refine ⟨?_, ?_⟩
    · have h := hN _ hd _ (hr p hp)
      change pt _ + z.1.1.1 _ = 0 at h
      rwa [apply_eq_zero_of_mem_identifiedReps hz hout, add_zero] at h
    · have h := verticalTangent_apply_eq_zero (fun q hq ↦ hN q hq _ (hr p hp)) hd hT
      obtain ⟨zS, -, -, -, -, hvec, -⟩ := (hσ β).exists_mem_of_identifiedReps hk hz
      rw [hvec, show boxComb ((Fin.last k).succ : ℕ) (moveFrame k zS.2.1.2) U.2 =
        moveVector n k (boxComb (k + 1) zS.2.1.2 U.2) from map_boxComb (moveVector n k) _ _,
        Prod.fst_add, Pi.add_apply] at h
      exact (add_eq_left.2 (collarMove_eq_zero _ hout)).symm.trans h
  · obtain ⟨hsupp, -⟩ := (mem_offsetPairs_collarWalls_iff hk hX hσ hc hτ hs).1 hx
    have hz := mem_identifiedReps_of_mem_liftStrata (ω := collarWalls τ) hS hcv
    obtain ⟨-, hT⟩ := mem_verticalTangent_of_mem_walls hk hX hc hτ hs hz hV
    have hvS : ∀ q : Fin n, ∀ p ∉ stratumCoords (k + 1) k, (v.2 q).1 p = 0 :=
      ((hσ β).isPointSupported hk hS).2
    have hb : ∀ p ∉ stratumCoords (k + 1) k, (boxComb (k + 1) v.2 U.2).1 p = 0 := fun p hp ↦ by
      simp only [boxComb, boxFrame, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      split_ifs <;> simp [hvS _ p hp]
    have hwalls := isWalls_collarWalls hk hX hc hτ hs hz
    have hVs : linkEmb (k + 1) k (linkBack k V) = V :=
      linkEmb_linkBack_of_support fun p hp ↦ (hwalls.support _ _ hV p hp).2
    rw [overTangent_offsetPairs_collarWalls hk hX hσ hc hτ hs
      (fun q hq p hp ↦ hN q hq _ (hr p hp)) hx]
    dsimp only at hT
    rw [show boxComb ((Fin.last k).succ : ℕ) (moveFrame k v.2) U.2 =
      moveVector n k (boxComb (k + 1) v.2 U.2) from map_boxComb (moveVector n k) _ _,
      add_comm (linkEmb (k + 1) k _)] at hT
    refine ⟨_, hT, Prod.ext (Prod.ext ?_ (zero_add _)) (funext fun q ↦ ?_)⟩
    · show collarBack k (V + collarMove k (boxComb (k + 1) v.2 U.2).1) = _
      rw [← hVs, add_comm, collarBack_collarMove_add hb]
    · show linkBack k (V + collarMove k (boxComb (k + 1) v.2 U.2).1) q = linkBack k V q
      rw [← hVs, add_comm, linkBack_collarMove_add, hVs]

end CobordismSingularities.Collar
