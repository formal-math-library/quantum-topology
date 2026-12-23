import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarProjection
import Canon.CobordismSingularities.Structured.Proofs.Collar.ProperImage
import Canon.CobordismSingularities.Structured.Proofs.Excision.PushValue

/-!
# The projection of a collar family to the collar is open

A point of the projection near that of a point `p` of a double lies below some point, whose
recorded class is near that recorded over the projection of `p`: the links of nearby frames have
points near that of `p` and the walls move continuously, so the product over the nearby point of
the collar has a point near `p`.

## Main definitions

* `CobordismSingularities.Collar.shadowDouble τ β`: the projection of the doubles over the collar.
* `CobordismSingularities.Collar.shadowPoint k`: the point of the collar of a projected point.

## Main results

* `CobordismSingularities.Collar.collarPoint_placePoint`: projection keeps points of the collar.
* `CobordismSingularities.Collar.image_readCollar_mem_nhdsWithin`: openness.
-/

open Set Filter Function Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (collarCoords coordPart coordPart_placeCoord fold
  placeCoord placePoint dropPoint continuous_placePoint)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep IsLinkData IsCollarFamily
  IsConfig Rep collarType doublePart forgetCollar foldedCoord foldedPoint mkValue
  notMem_range_linkCoord_of_collar productSet)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k l : ℕ}

/-- The point of the collar under a projected point. -/
def shadowPoint (k : ℕ) (u : Point n l) : Point n l :=
  ((collarMove k (fold 1 u.1.1), u.1.2), u.2)

/-- The point of the collar varies continuously with the projected point. -/
theorem continuous_shadowPoint (k : ℕ) : Continuous (shadowPoint (n := n) (l := l) k) := by
  have h : Continuous fun u : Point n l ↦ fold 1 u.1.1 := continuous_pi fun q ↦ by
    simp only [fold]
    split_ifs <;> fun_prop
  exact ((((continuous_moveCoord (wallCoord_injective k) (bulkCoord k)).comp h).prodMk
    (continuous_snd.comp continuous_fst)).prodMk continuous_snd)

/-- Projection keeps the point of the collar. -/
theorem collarPoint_placePoint (k j : ℕ) (p : Point n l) :
    Excision.collarPoint k (placePoint j p) = shadowPoint k (readCollar k p) := by
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_) rfl) rfl
  show (collarCoords k).indicator (fold 1 (coordPart n (placeCoord n j p.1.1))) r =
    collarMove k (fold 1 (collarBack k p.1.1)) r
  rw [coordPart_placeCoord]
  by_cases hr : r ∈ collarCoords k
  · rw [indicator_of_mem hr]
    obtain ⟨q, rfl⟩ := (range_wallCoord k).symm.subset hr
    show _ = push (wallCoord k) (fold 1 (collarBack k p.1.1) ∘ bulkCoord k) (wallCoord k q)
    rw [push_apply (wallCoord_injective k), Function.comp_apply]
    have h : collarBack k p.1.1 (bulkCoord k q) = p.1.1 (wallCoord k q) :=
      push_apply (bulkCoord_injective k) _ q
    rcases q with - | q <;> simp [fold, h, wallCoord, bulkCoord] at h ⊢
  · rw [indicator_of_notMem hr, collarMove_eq_zero _ hr]

variable {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a} {β : Fin m}

/-- The doubles over the collar, projected to it. -/
def shadowDouble (τ : StructuredFamily (fieldStructure (collarType X)) m K a) (β : Fin m) :
    Set (Point n a.len) :=
  ⋃ j : Fin (k + 1), readCollar k '' doublePart (forgetCollar τ) β j

variable (hk : k < n) (hX : IsLinkData X) (hσ : IsConfig (forgetCollar τ)) (hτ : IsCollarFamily τ)

include hk hX hσ hτ

omit hk hX in
/-- The recorded classes near a point of a double are near that of the point. -/
theorem eventually_get_mem {i : Fin (k + 1)} {p : Point n a.len}
    (hp : p ∈ doublePart (forgetCollar τ) β i)
    {c₀ : Structured.Excision.StratumValue X (Fin.last k).succ}
    (hc₀ : (value τ ⟨_, τ.family.mem_total_of_mem_part hp⟩).2.get = some c₀)
    {W : Set (Structured.Excision.StratumValue X (Fin.last k).succ)} (hW : W ∈ 𝓝 c₀) :
    ∀ᶠ x in 𝓝[doublePart (forgetCollar τ) β i] p, ∃ (hx : x ∈ doublePart (forgetCollar τ) β i)
      (c : _), c ∈ W ∧ (value τ ⟨_, τ.family.mem_total_of_mem_part hx⟩).2.get = some c := by
  let δ : τ.family.total → Option (Structured.Excision.StratumValue X (Fin.last k).succ) :=
    fun q ↦ (value τ q).2.get
  let cls : doublePart (forgetCollar τ) β i → {q // δ q ≠ none} := fun x ↦
    ⟨⟨placePoint i x.1, τ.family.mem_total_of_mem_part x.2⟩, by
      obtain ⟨r, -, -, h⟩ := exists_collarRep hτ
        ⟨placePoint i x.1, τ.family.mem_total_of_mem_part x.2⟩
        (((hσ β).codim_place x.2).trans_le (Nat.lt_succ_iff.1 i.isLt))
      simp [δ, h]⟩
  have hcls : Continuous cls :=
    (((continuous_placePoint _).comp continuous_subtype_val).subtype_mk _).subtype_mk _
  rw [nhdsWithin_eq_map_subtype_coe hp, eventually_map]
  refine ((hτ.continuous_class.comp hcls).continuousAt.eventually_mem
    (show W ∈ 𝓝 _ by convert hW using 2; exact Option.get_of_eq_some _ hc₀)
    (x := (⟨p, hp⟩ : doublePart (forgetCollar τ) β i))).mono fun x hx ↦
      ⟨x.2, _, hx, (Option.some_get _).symm⟩

/-- **The projection is open** from every point of a double onto the projection of all. -/
theorem image_readCollar_mem_nhdsWithin {j : Fin (k + 1)} {p₀ : Point n a.len}
    (hp₀ : p₀ ∈ doublePart (forgetCollar τ) β j) {U : Set (Point n a.len)} (hU : U ∈ 𝓝 p₀) :
    readCollar k '' (U ∩ doublePart (forgetCollar τ) β j) ∈
      𝓝[shadowDouble τ β] readCollar k p₀ := by
  classical
  have hjn : ∀ i : Fin (k + 1), (i : ℕ) ≤ n := fun i ↦ (Nat.lt_succ_iff.1 i.isLt).trans hk.le
  refine eventually_image_of_fibres (f := readCollar k) (g := readCollar k p₀)
    (D := fun i : Fin (k + 1) ↦ doublePart (forgetCollar τ) β i)
    (P := fun y ↦ y ∈ readCollar k '' (U ∩ doublePart (forgetCollar τ) β j))
    (continuous_projPoint _ _) (fun _ ↦ rfl)
    τ.family.intervals.isOpen_box
    (fun i ↦ ((hσ β).isBordismFamilyOfDim_doublePart (hjn i)).proper)
    (((hσ β).isBordismFamilyOfDim_doublePart (hjn j)).mem_box p₀ hp₀)
    fun i p hp hpu ↦ ?_
  -- the class over the projected point and the point of the link of `p₀`
  set P : τ.family.total := ⟨placePoint i p, τ.family.mem_total_of_mem_part hp⟩
  have hcolP : Excision.collarPoint k (placePoint j p₀) = Excision.collarPoint k P.1 := by
    rw [collarPoint_placePoint, collarPoint_placePoint, hpu]
  obtain ⟨r₀, -, hw₀, hget₀⟩ := exists_collarRep hτ P
    (((hσ β).codim_place hp).trans_le (Nat.lt_succ_iff.1 i.isLt))
  have hcod₀ := (hσ β).codim_place hp₀
  obtain ⟨w, hw, j', e₀, rE₀, hE₀, pt₀, r₀', hover₀, h₁, h₂⟩ :=
    mem_productSet_of_get hτ (q := ⟨_, τ.family.mem_total_of_mem_part hp₀⟩) hget₀
      (hcod₀.trans_le (Nat.lt_succ_iff.1 j.isLt)) hcolP
  obtain rfl := hw
  obtain rfl : j' = j := Fin.ext ((congrArg Structured.Excision.codim h₂).symm.trans hcod₀)
  have hfold₀ : fold (k + 1 - (j' : ℕ)) p₀.1.1 =
      pt₀ + collarMove k (fold 1 (readCollar k p₀).1.1) := by
    have h := (congrArg (fun z : Point n a.len ↦ z.1.1) h₁ :)
    change fold (k + 1 - Structured.Excision.codim (value (forgetCollar τ) _))
      (coordPart n (placeCoord n j' p₀.1.1)) = pt₀ + (Excision.collarPoint k P.1).1.1 at h
    rw [show Structured.Excision.codim (value (forgetCollar τ)
        (⟨placePoint (j' : ℕ) p₀, τ.family.mem_total_of_mem_part hp₀⟩ : τ.family.total)) =
          (j' : ℕ) from hcod₀,
      coordPart_placeCoord, collarPoint_placePoint, hpu] at h
    exact h
  -- the point over a nearby projected point with the signs of `p₀`
  let c : (ℕ → ℝ) × Point n a.len → ℕ → ℝ := fun y q ↦
    if q = 0 then y.2.1.1 0 else if q < k + 1 - (j' : ℕ) ∧ p₀.1.1 q < 0 then
      -((y.1 + collarMove k (fold 1 y.2.1.1)) q) else (y.1 + collarMove k (fold 1 y.2.1.1)) q
  let Φ : (ℕ → ℝ) × Point n a.len → Point n a.len := fun y ↦ ((c y, y.2.1.2), y.2.2)
  have hΦ : Continuous Φ := by
    have hm : ∀ q, Continuous fun y : (ℕ → ℝ) × Point n a.len ↦
        (y.1 + collarMove k (fold 1 y.2.1.1)) q := fun q ↦
      ((continuous_apply q).comp continuous_fst).add ((continuous_apply q).comp
        ((continuous_fst.comp (continuous_fst.comp (continuous_shadowPoint k))).comp
          continuous_snd))
    refine ((continuous_pi fun q ↦ ?_).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
    simp only [c]
    split_ifs
    exacts [(continuous_apply 0).comp (continuous_fst.comp (continuous_fst.comp continuous_snd)),
      (hm q).neg, hm q]
  have hread0 : ∀ x : Point n a.len, (readCollar k x).1.1 0 = x.1.1 0 := fun x ↦
    push_apply (bulkCoord_injective k) (x.1.1 ∘ wallCoord k) 0
  have hΦ₀ : Φ (pt₀, readCollar k p₀) = p₀ := by
    refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    show c (pt₀, readCollar k p₀) q = _
    simp only [c, ← hfold₀]
    split_ifs with hq hneg
    · rw [hq, hread0]
    · rw [fold, if_pos hneg.1, abs_of_neg hneg.2, neg_neg]
    · simp only [fold]
      split_ifs with hlt
      · exact abs_of_nonneg (not_lt.1 fun h ↦ hneg ⟨hlt, h⟩)
      · rfl
  obtain ⟨Q, hQ, V, hV, hQV⟩ := mem_nhds_prod_iff.1
    (hΦ.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (Φ (pt₀, readCollar k p₀)) by rwa [hΦ₀]))
  -- the offsets of the walls near those of `p₀`
  obtain ⟨g, hg, hgeq⟩ := (hτ.regular_walls j').1
  set x₀ : (Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) :=
    ((P.1, r₀.frame), (e₀, 0))
  have hx₀ := hgeq (x₀, (pt₀, 0)) ⟨P.2, r₀, hget₀, rfl, hover₀.offset⟩
  obtain ⟨M, hM, hMsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((hg x₀ ⟨(x₀, (pt₀, 0)), ⟨P.2, r₀, hget₀, rfl, hover₀.offset⟩, rfl⟩).tendsto
      (show Prod.fst ⁻¹' Q ∈ 𝓝 (g x₀) from continuous_fst.continuousAt.preimage_mem_nhds
        (by rwa [← hx₀])))
  obtain ⟨M₁, hM₁, M₂, hM₂, hM₁₂⟩ := mem_nhds_prod_iff.1 hM
  obtain ⟨O, hO, N, hN, hON⟩ := mem_nhds_prod_iff.1 hM₁
  obtain ⟨A, hA, Z, hZ, hAZ⟩ := mem_nhds_prod_iff.1 hM₂
  have hN' := Filter.inter_mem hN (hX.eventually_mem _ _ _ e₀ rE₀ hE₀ A hA)
  have hW : Quotient.mk _ '' ((fun r : StratumRep X (Fin.last k).succ ↦ r.frame) ⁻¹'
      (N ∩ {f | ∃ e ∈ A, ∃ r', (e, r') ∈ X.link (Fin.last k) f j'})) ∈
        𝓝 (Quotient.mk _ r₀ : Structured.Excision.StratumValue X (Fin.last k).succ) :=
    (MulAction.isOpenQuotientMap_quotientMk
      (Γ := Matrix.orthogonalGroup (Fin (n - ((Fin.last k).succ : ℕ))) ℝ)
      (T := StratumRep X (Fin.last k).succ)).isOpenMap.image_mem_nhds
      (Rep.continuous_frame_vec.fst.continuousAt.preimage_mem_nhds hN')
  -- the classes of nearby points
  filter_upwards [eventually_get_mem hσ hτ hp hget₀ hW,
    nhdsWithin_le_nhds ((continuous_placePoint _).continuousAt.preimage_mem_nhds hO),
    nhdsWithin_le_nhds ((continuous_projPoint (bulkCoord_injective k) (wallCoord k)).continuousAt
      (x := p) |>.preimage_mem_nhds (show V ∈ 𝓝 (readCollar k p) by rwa [hpu]))]
    with x ⟨hxD, _, ⟨r, ⟨hfN, e, heA, rE, hE⟩, rfl⟩, hget⟩ hxO hxV
  set P' : τ.family.total := ⟨placePoint i x, τ.family.mem_total_of_mem_part hxD⟩
  obtain ⟨pt, r', hover⟩ := (isWalls_of_get hτ hget).exists_offset_isOver hE
  have hgx := hgeq (((P'.1, r.frame), (e, 0)), (pt, 0)) ⟨P'.2, r, hget, rfl, hover.offset⟩
  have hptQ : pt ∈ Q := by
    have h := hMsub ⟨hM₁₂ (mk_mem_prod (hON (mk_mem_prod hxO hfN))
      (hAZ (mk_mem_prod heA (mem_of_mem_nhds hZ)))),
      ⟨(((P'.1, r.frame), (e, 0)), (pt, 0)), ⟨P'.2, r, hget, rfl, hover.offset⟩, rfl⟩⟩
    rw [show pt = (g ((P'.1, r.frame), (e, 0))).1 from congrArg Prod.fst hgx]
    exact h
  have hpt : ∀ q ∈ collarCoords k, pt q = 0 := fun q hq ↦
    ((isWalls_of_get hτ hget).support _ _ hover.offset q (notMem_range_linkCoord_of_collar hq)).1
  -- the point of the product
  set u := readCollar k x
  obtain ⟨q, -, hq, hqpart⟩ := exists_of_mem_productSet_of_get hτ hget
    (z := (((pt + (Excision.collarPoint k P'.1).1.1, P'.1.1.2), P'.1.2),
      mkValue (j'.castLE (Nat.succ_le_succ k.le_succ)) r'))
    ⟨_, rfl, j', e, rE, hE, pt, r', hover, rfl, rfl⟩
  have hqv := (congrArg Prod.snd hq :)
  have hqc : Structured.Excision.codim (value (forgetCollar τ) q) = (j' : ℕ) := by
    change value (forgetCollar τ) q = _ at hqv
    rw [hqv]
    rfl
  obtain ⟨hd, -⟩ := (hσ β).place_dropPoint (hjn j') (hqpart β hxD) hqc
  have hz : fold (k + 1 - (j' : ℕ)) (coordPart n q.1.1.1) =
      pt + collarMove k (fold 1 u.1.1) := by
    have h := (congrArg (fun z : Point n a.len × Structured.Excision.ConfigValue X ↦ z.1.1.1) hq :)
    change fold (k + 1 - Structured.Excision.codim (value (forgetCollar τ) q))
      (coordPart n q.1.1.1) = pt + (Excision.collarPoint k (placePoint i x)).1.1 at h
    rwa [hqc, collarPoint_placePoint] at h
  have hmove0 : collarMove k (fold 1 u.1.1) 0 = |u.1.1 0| :=
    push_apply (wallCoord_injective k) (fold 1 u.1.1 ∘ bulkCoord k) 0
  obtain ⟨hd', -⟩ := mem_doublePart_of_fold (hjn j') hσ hd (c := c (pt, u)) (funext fun r ↦ by
    show (if r < _ then |c (pt, u) r| else c (pt, u) r) =
      fold (k + 1 - (j' : ℕ)) (coordPart n q.1.1.1) r
    have hzr := congrFun hz r
    have hpos : r < k + 1 - (j' : ℕ) → 0 ≤ (pt + collarMove k (fold 1 u.1.1)) r := fun hlt ↦ by
      rw [← hzr, fold, if_pos hlt]
      exact abs_nonneg _
    rw [hzr]
    simp only [c]
    split_ifs with hlt hr0 hneg hr0 hneg
    · rw [hr0, Pi.add_apply, hpt 0 (Or.inl rfl), hmove0, zero_add]
    · rw [abs_neg, abs_of_nonneg (hpos hlt)]
    · exact abs_of_nonneg (hpos hlt)
    · exact absurd hr0 (by have := j'.isLt; omega)
    · exact absurd hneg.1 hlt
    · rfl)
  have ht : (dropPoint q.1).1.2 = u.1.2 := (congrArg (fun z : Point n a.len ×
    Structured.Excision.ConfigValue X ↦ z.1.1.2) hq :)
  have hs : (dropPoint q.1).2 = u.2 := (congrArg (fun z : Point n a.len ×
    Structured.Excision.ConfigValue X ↦ z.1.2) hq :)
  rw [ht, hs] at hd'
  refine ⟨Φ (pt, u), ⟨hQV (mk_mem_prod hptQ hxV), hd'⟩, ?_⟩
  refine Prod.ext (Prod.ext (congrArg (push (bulkCoord k)) (funext fun r ↦ ?_)) rfl) rfl
  show c (pt, u) (wallCoord k r) = x.1.1 (wallCoord k r)
  rcases r with - | r
  · simp only [c, wallCoord, if_true]
    exact hread0 x
  · have hlt : ¬ wallCoord k (r + 1) < k + 1 - (j' : ℕ) := by
      have : k ≤ bodyCoord k r := Nat.le_add_right _ _
      simp only [wallCoord]
      omega
    simp only [c, hlt, false_and, if_false, show wallCoord k (r + 1) ≠ 0 from Nat.succ_ne_zero _]
    rw [Pi.add_apply, hpt _ ((range_wallCoord k).subset ⟨r + 1, rfl⟩), zero_add]
    show push (wallCoord k) (fold 1 u.1.1 ∘ bulkCoord k) (wallCoord k (r + 1)) = _
    rw [push_apply (wallCoord_injective k), Function.comp_apply]
    show fold 1 u.1.1 (bulkCoord k (r + 1)) = _
    rw [fold, if_neg (show ¬ bulkCoord k (r + 1) < 1 from fun h ↦
      Nat.succ_ne_zero _ (Nat.lt_one_iff.1 h))]
    exact push_apply (bulkCoord_injective k) _ _

end CobordismSingularities.Collar
