import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.SumFamily
import Canon.CobordismSingularities.Collar.Proofs.SliceLink
import Canon.CobordismSingularities.Proofs.Excision.CollarStrata
import Canon.CobordismSingularities.Proofs.Excision.EncodeConfig

/-!
# The double of a collar factor

In a collar part at a label with a point of the link in the stratum `j`, the points of the double
of codimension `j` above this position form, read in the coordinates of the point datum, a family
of dimension `n - k`; over its orthant lie exactly the points of the collar factor, and a fixed
linear combination of the values of the part gives their frames.

## Main definitions

* `CobordismSingularities.Excision.overLink k e u`: a moved point above the position `e`.
* `CobordismSingularities.Excision.factorDouble k e D`: the points of the point datum above `e`.
* `CobordismSingularities.Excision.factorFrame`: the frames from the values of the part.

## Main results

* `CobordismSingularities.Excision.isBordismFamilyOfDim_factorDouble`: it is a family.
* `CobordismSingularities.Excision.mem_verticalTangent_factorDouble`: its tangent vectors.
* `CobordismSingularities.Excision.exists_mem_doublePart_of_mem_factor`,
  `exists_mem_factor_of_mem_factorDouble`: its points are those of the factor.
-/

open Set Function Canon.Bordism
open CobordismSingularities.Collar (LinkPiece exists_linkPiece_link collarBack collarMove linkBack
  wallCoord wallCoord_injective bulkCoord bulkCoord_injective range_bulkCoord push push_apply
  push_apply_of_notMem push_zero push_comp collarMove_collarBack_add
  collarBack_collarMove collarBack_collarMove_add linkBack_collarMove_add fold_collarMove_add)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k l : ℕ} {X : SingularityShape n (k + 1)}

/-- A point of the double of the point datum, moved and placed above the position `e` in the
link. -/
def overLink (k : ℕ) (e : ℕ → ℝ) (u : Point n l) : Point n l :=
  ((collarMove k u.1.1 + linkEmb (k + 1) k e, u.1.2), u.2)

/-- The points with the coordinates of the double of the point datum whose moves above `e` lie in
a set. -/
def factorDouble (k : ℕ) (e : ℕ → ℝ) (D : Set (Point n l)) : Set (Point n l) :=
  {u | (∀ q ∉ stratumCoords (k + 1) k, u.1.1 q = 0) ∧ overLink k e u ∈ D}

/-- The frame of a collar factor with coefficients `C` in the vectors of a value, in the
coordinates of the point datum. -/
def factorFrame (k : ℕ) {j : ℕ}
    (C : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - j)))
    (v : Fin n → Ambient n) : Fin n → Ambient n := fun q ↦
  if hq : (q : ℕ) < n - (k + 1) + 1 then
    (collarBack k (∑ d, C (EuclideanSpace.single ⟨q, hq⟩ (1 : ℝ)) d •
        v (d.castLE (Nat.sub_le n j))).1,
      (∑ d, C (EuclideanSpace.single ⟨q, hq⟩ (1 : ℝ)) d • v (d.castLE (Nat.sub_le n j))).2)
  else 0

/-- Sequences supported on the coordinates of a collar are moved back and forth. -/
theorem collarMove_collarBack_of_support {c : ℕ → ℝ} (hc : ∀ p ∉ collarCoords k, c p = 0) :
    collarMove k (collarBack k c) = c := by
  have hlink : linkEmb (k + 1) k (linkBack k c) = 0 := funext fun p ↦ by
    by_cases hp : p ∈ range (linkCoord (k + 1) k)
    · obtain ⟨q, rfl⟩ := hp
      rw [linkEmb_apply_linkCoord k.le_succ]
      refine hc _ fun hm ↦ ?_
      rw [← Collar.range_wallCoord, Collar.wallCoord_eq_collarCoord] at hm
      exact disjoint_left.1 (disjoint_collarCoord_linkCoord k) hm ⟨q, rfl⟩
    · exact linkEmb_eq_zero (fun q hq ↦ hp ⟨q, hq⟩) _
  simpa [hlink] using collarMove_collarBack_add (k := k) c

/-- The link coordinates are the complement of those of a collar. -/
theorem range_linkCoord (k : ℕ) : range (linkCoord (k + 1) k) = (range (wallCoord k))ᶜ := by
  refine subset_antisymm (fun p hp hp' ↦ ?_) fun p hp ↦ ?_
  · rw [Collar.wallCoord_eq_collarCoord] at hp'
    exact disjoint_left.1 (disjoint_collarCoord_linkCoord k) hp' hp
  · by_contra h
    have he := congrFun (collarMove_collarBack_add (k := k) (Pi.single p (1 : ℝ))) p
    rw [Pi.add_apply, Pi.single_eq_same, linkEmb_eq_zero (fun q hq ↦ h ⟨q, hq⟩), add_zero,
      Collar.collarMove_eq_zero _ (Collar.range_wallCoord k ▸ hp)] at he
    exact zero_ne_one he

/-- The points above a position are the moved points of the factor above it. -/
theorem factorDouble_eq_image (e : ℕ → ℝ) (D : Set (Point n l)) :
    factorDouble k e D = (fun p : Point n l ↦ ((push (bulkCoord k) (p.1.1 ∘ id), p.1.2), p.2)) ''
      factorSet (wallCoord k) (linkCoord (k + 1) k) e D := by
  ext u
  constructor
  · rintro ⟨hu, hmem⟩
    refine ⟨((u.1.1 ∘ bulkCoord k, u.1.2), u.2), hmem, Prod.ext (Prod.ext ?_ rfl) rfl⟩
    exact push_comp (bulkCoord_injective k) (range_bulkCoord k ▸ hu)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun q hq ↦ push_apply_of_notMem (range_bulkCoord k ▸ hq) _, ?_⟩
    show ((push (wallCoord k) (push (bulkCoord k) p.1.1 ∘ bulkCoord k) + _, p.1.2), p.2) ∈ _
    rw [show push (bulkCoord k) p.1.1 ∘ bulkCoord k = p.1.1 from
      funext fun q ↦ push_apply (bulkCoord_injective k) _ q]
    exact hp

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}
  {x : X.Label (Fin.last k).succ} (hk : k < n) (hx : X.IsLink (Fin.last k) x)
  (hτ : IsConfigPart τ β) {W : Set (Point n a.len × (Fin n → Ambient n))}
  (hW : ∀ w ∈ W, (∀ p ∉ collarCoords k, w.1.1.1 p = 0) ∧ IsCollarFrame k w.2)
  (hiff : ∀ z, codim z.2 ≤ k → (z ∈ strata τ β ↔ z ∈ productSet x W))
  {j : Fin (k + 1)}
  {zE₀ : StratumGraph n j (X.Label (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))) 0}
  (hE : zE₀ ∈ X.link (Fin.last k) x j)

include hk hx hτ hW hiff hE

/-- **The double of a collar factor is a family** of dimension `n - k`. -/
theorem isBordismFamilyOfDim_factorDouble :
    IsBordismFamilyOfDim (n - k) τ.family.intervals
      (factorDouble k zE₀.1.1.1 (doublePart τ β j)) := by
  obtain ⟨r, P, hP₀⟩ := exists_linkPiece_link X (Fin.last k) x hx hk j
  have hP : X.link (Fin.last k) x j = P.graph k ∩
      {z | z.1.1.2 ∈ {y : (Fin n → ℝ) × HigherBord.ExtSimplex 0 |
        (∀ a : Fin n, (a : ℕ) < k → y.1 a = 1 / 2) ∧
          y ∈ HigherBord.boxFamily (linkIntervals n k)}} := hP₀
  obtain ⟨v₀, hv₀, -, hv₀E⟩ := exists_position_of_mem_link P hP hE
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  have hfac := isBordismFamilyOfDim_factor (ρ := wallCoord k) (L := linkCoord (k + 1) k)
    (wallCoord_injective k) (linkCoord_injective k.le_succ) (range_linkCoord k)
    (isFibrewiseSubmanifold_linkPositions P) hv₀
    (hτ.isBordismFamilyOfDim_doublePart (j := j) (by omega))
    (by simp only [Fin.val_last]; omega)
    (fun p hp ↦ doublePart_split P hP hW hiff hτ rfl hp)
    (fun p hp v hv ↦ doublePart_product P hP hW hiff hτ rfl hk hp hv)
  rw [show n - (j : ℕ) - ((Fin.last k : ℕ) - (j : ℕ)) = n - k by simp only [Fin.val_last]; omega,
    ← hv₀E] at hfac
  rw [factorDouble_eq_image]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hid : bulkCoord 0 = id := by
      funext q
      rcases q with - | q <;> simp [bulkCoord, Collar.bulkBody]
    simpa [hid, show ∀ v : ℕ → ℝ, push id v = v from fun v ↦ funext fun q ↦
      push_apply injective_id v q] using hfac
  · refine Collar.isBordismFamilyOfDim_image_push (L := fun q ↦ k + 1 + 2 * q)
      (bulkCoord_injective k) (fun q q' h ↦ by simpa using h) hfac injective_id ?_
      fun p _ q hq ↦ absurd ⟨q, rfl⟩ hq
    rw [range_bulkCoord]
    refine disjoint_left.2 ?_
    rintro _ (h | ⟨-, h⟩) ⟨q, rfl⟩
    · change k + 1 + 2 * q < k + 1 - k at h
      omega
    · rw [show k + 1 + 2 * q - (k + 1) + 1 = 2 * q + 1 by omega] at h
      have := (dvd_pow_self 2 hk0.ne').trans h
      omega

/-- A vector in the coordinates of the point datum whose move is tangent to the double of the part
is tangent to the double of the factor. -/
theorem mem_verticalTangent_factorDouble {u : Point n a.len}
    (hu : u ∈ factorDouble k zE₀.1.1.1 (doublePart τ β j)) {e : Ambient n}
    (he : ∀ q ∉ stratumCoords (k + 1) k, e.1 q = 0)
    (ht : (collarMove k e.1, e.2) ∈
      verticalTangent (doublePart τ β j) (overLink k zE₀.1.1.1 u)) :
    e ∈ verticalTangent (factorDouble k zE₀.1.1.1 (doublePart τ β j)) u := by
  obtain ⟨r, P, hP₀⟩ := exists_linkPiece_link X (Fin.last k) x hx hk j
  have hP : X.link (Fin.last k) x j = P.graph k ∩
      {z | z.1.1.2 ∈ {y : (Fin n → ℝ) × HigherBord.ExtSimplex 0 |
        (∀ a : Fin n, (a : ℕ) < k → y.1 a = 1 / 2) ∧
          y ∈ HigherBord.boxFamily (linkIntervals n k)}} := hP₀
  obtain ⟨v₀, hv₀, -, hv₀E⟩ := exists_position_of_mem_link P hP hE
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  obtain ⟨-, -, -, htan, -⟩ := exists_chart_factor (ρ := wallCoord k) (L := linkCoord (k + 1) k)
    (wallCoord_injective k) (linkCoord_injective k.le_succ) (range_linkCoord k)
    (isFibrewiseSubmanifold_linkPositions P) hv₀
    (hτ.isBordismFamilyOfDim_doublePart (j := j) (by omega))
    (by simp only [Fin.val_last]; omega)
    (fun p hp ↦ doublePart_split P hP hW hiff hτ rfl hp)
    (fun p hp v hv ↦ doublePart_product P hP hW hiff hτ rfl hk hp hv)
  rw [← hv₀E] at htan
  let p : Point n a.len := ((u.1.1 ∘ bulkCoord k, u.1.2), u.2)
  have hp : p ∈ factorSet (wallCoord k) (linkCoord (k + 1) k) zE₀.1.1.1 (doublePart τ β j) := hu.2
  have hpe : (e.1 ∘ bulkCoord k, e.2) ∈ verticalTangent
      (factorSet (wallCoord k) (linkCoord (k + 1) k) zE₀.1.1.1 (doublePart τ β j)) p := by
    rw [htan p hp]
    exact ht
  have hsupp := range_bulkCoord k ▸ he
  have husupp := range_bulkCoord k ▸ hu.1
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hid : bulkCoord 0 = id := by
      funext q
      rcases q with - | q <;> simp [bulkCoord, Collar.bulkBody]
    rw [factorDouble_eq_image]
    simpa [p, hid, show ∀ v : ℕ → ℝ, push id v = v from fun v ↦ funext fun q ↦
      push_apply injective_id v q] using hpe
  · have h := Collar.mem_verticalTangent_image_push (L := fun q ↦ k + 1 + 2 * q) (κ := id)
      (bulkCoord_injective k) (fun q q' h ↦ by simpa using h) hpe
    simp only [comp_id, p, push_comp (bulkCoord_injective k) hsupp,
      push_comp (bulkCoord_injective k) husupp] at h
    rwa [factorDouble_eq_image]

omit hx in
/-- **Points of the factor lie over the double**: they are in the orthant and above the given
position they give points of the part with the vectors of their frames. -/
theorem exists_mem_doublePart_of_mem_factor {w : Point n a.len × (Fin n → Ambient n)}
    (hw : w ∈ W) (hx : X.IsLink (Fin.last k) x) :
    0 ≤ w.1.1.1 0 ∧ ∃ hd : overLink k zE₀.1.1.1 ((collarBack k w.1.1.1, w.1.1.2), w.1.2) ∈
        doublePart τ β j,
      ∀ d : Fin (n - (j : ℕ)), IsLinkVector x j zE₀.1.1 w.2 d
        ((doubleValue τ j ⟨_, τ.family.mem_total_of_mem_part hd⟩).2
          (d.castLE (Nat.sub_le _ _))) := by
  obtain ⟨r, P, hP₀⟩ := exists_linkPiece_link X (Fin.last k) x hx hk j
  have hP : X.link (Fin.last k) x j = P.graph k ∩
      {z | z.1.1.2 ∈ {y : (Fin n → ℝ) × HigherBord.ExtSimplex 0 |
        (∀ a : Fin n, (a : ℕ) < k → y.1 a = 1 / 2) ∧
          y ∈ HigherBord.boxFamily (linkIntervals n k)}} := hP₀
  obtain ⟨val, hval, -, hin, hv⟩ := exists_mem_strata_of_factor P hP hiff hk hw hE
  have hfix : fold (k + 1 - codim val) (linkEmb (k + 1) k zE₀.1.1.1 + w.1.1.1) =
      linkEmb (k + 1) k zE₀.1.1.1 + w.1.1.1 := by
    obtain ⟨q, hq, hqe⟩ := hin
    have hc := congrArg (fun z ↦ codim z.2) hqe
    have hy := congrArg (fun z ↦ z.1.1.1) hqe
    simp only at hc hy
    rw [hy, hc]
    funext c
    simp only [foldedCoord, fold]
    split_ifs <;> simp
  have hjn : (j : ℕ) ≤ n := by omega
  obtain ⟨hp, hpv⟩ := hτ.exists_mem_of_strata (v := val) (t := w.1.1.2) (s := w.1.2)
    (y := placeCoord n j (overLink k zE₀.1.1.1 ((collarBack k w.1.1.1, w.1.1.2), w.1.2)).1.1)
    (hval.symm ▸ isStandIn_placeCoord hjn _) (by
      rw [foldedCoord, coordPart_placeCoord]
      show ((((fold _ (collarMove k (collarBack k w.1.1.1) + _), _), _) : Point n a.len), val) ∈ _
      rw [collarMove_collarBack_of_support (hW w hw).1,
        add_comm w.1.1.1 (linkEmb (k + 1) k zE₀.1.1.1), hfix]
      exact hin)
  refine ⟨?_, hp, fun d ↦ ?_⟩
  · have h0 := congrFun hfix 0
    rw [fold, if_pos (show 0 < k + 1 - codim val by have := hval; omega), Pi.add_apply,
      linkEmb_apply_of_mem_collarCoords _ (mem_insert 0 _), zero_add] at h0
    exact abs_eq_self.1 h0
  have hd := hv (d.castLE (Nat.sub_le _ _))
  rw [dif_pos (show ((d.castLE (Nat.sub_le n j) : Fin n) : ℕ) < n - (j : ℕ) from d.2)] at hd
  exact (congrArg (fun v : ConfigValue X ↦ v.2 (d.castLE (Nat.sub_le _ _))) hpv).symm ▸ hd

/-- **Points over the orthant of the double lie in the factor**, with the vectors of the value. -/
theorem exists_mem_factor_of_mem_factorDouble {u : Point n a.len}
    (hu : u ∈ factorDouble k zE₀.1.1.1 (doublePart τ β j)) (hpos : 0 ≤ u.1.1 0) :
    ∃ w ∈ W, w.1 = ((collarMove k u.1.1, u.1.2), u.2) ∧
      ∀ d : Fin (n - (j : ℕ)), IsLinkVector x j zE₀.1.1 w.2 d
        ((doubleValue τ j ⟨_, τ.family.mem_total_of_mem_part hu.2⟩).2
          (d.castLE (Nat.sub_le _ _))) := by
  obtain ⟨r, P, hP₀⟩ := exists_linkPiece_link X (Fin.last k) x hx hk j
  have hP : X.link (Fin.last k) x j = P.graph k ∩
      {z | z.1.1.2 ∈ {y : (Fin n → ℝ) × HigherBord.ExtSimplex 0 |
        (∀ a : Fin n, (a : ℕ) < k → y.1 a = 1 / 2) ∧
          y ∈ HigherBord.boxFamily (linkIntervals n k)}} := hP₀
  have hP' : X.link (Fin.last k) x j = P.graph k ∩ {z | z.1.1 ∈ Prod.snd ⁻¹'
      {y : (Fin n → ℝ) × HigherBord.ExtSimplex 0 |
        (∀ a : Fin n, (a : ℕ) < k → y.1 a = 1 / 2) ∧
          y ∈ HigherBord.boxFamily (linkIntervals n k)}} := hP₀
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  obtain ⟨v₀, -, hv₀pos, hv₀E⟩ := exists_position_of_mem_link P hP hE
  obtain ⟨hu₀, hu₁⟩ := hu
  have hc := hτ.codim_place hu₁
  set v := doubleValue τ j ⟨_, τ.family.mem_total_of_mem_part hu₁⟩
  have hfe : fold (k - j) zE₀.1.1.1 = zE₀.1.1.1 := by
    rw [hv₀E]
    refine fold_eq_self fun q hq ↦ ?_
    by_cases hqr : q < r
    · simpa [extendByZero, hqr] using hv₀pos ⟨q, hqr⟩ (by simpa using hq)
    · simp [extendByZero, hqr]
  have hmem : ((((collarMove k u.1.1 + linkEmb (k + 1) k zE₀.1.1.1, u.1.2), u.2), v) :
      Point n a.len × ConfigValue X) ∈ strata τ β := by
    refine ⟨placePoint j (overLink k zE₀.1.1.1 u), hu₁, ?_⟩
    show _ = ((((foldedCoord (placeCoord n j (overLink k zE₀.1.1.1 u).1.1) v, u.1.2), u.2) :
      Point n a.len), v)
    rw [foldedCoord, coordPart_placeCoord, hc]
    simp only [overLink, fold_collarMove_add hjk hu₀, hfe,
      fold_eq_self (c := 1) (x := u.1.1) fun q hq ↦ (Nat.lt_one_iff.1 hq) ▸ hpos]
  obtain ⟨w, hw, zE, hzE, v', -, -, hvE, hlb, hw₁, hwt, hws, -, hv⟩ :=
    exists_factor_of_mem_strata P hP hW hiff hmem hc
  rw [collarBack_collarMove_add hu₀] at hw₁
  rw [linkBack_collarMove_add] at hlb
  refine ⟨w, hw, Prod.ext (Prod.ext hw₁ hwt) hws, fun d ↦ ?_⟩
  have hd := hv (d.castLE (Nat.sub_le _ _))
  rw [dif_pos (show ((d.castLE (Nat.sub_le n j) : Fin n) : ℕ) < n - (j : ℕ) from d.2)] at hd
  exact isLinkVector_congr P hP' (hvE.trans hlb.symm) ⟨zE₀, hE, rfl⟩ hd

omit hx hτ hiff hE in
/-- **The frames of the factor** are combinations of the vectors of the values. -/
theorem moveFrame_factorFrame {zE : HigherBord.TotalInf n 0}
    {C : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - (j : ℕ)))}
    (hC : ∀ (f : Fin n → Ambient n) (v : Fin (n - (j : ℕ)) → Ambient n),
      (∀ d, IsLinkVector x j zE f d (v d)) → ∀ u, collarComb hk f u = ∑ d, C u d • v d)
    {w : Point n a.len × (Fin n → Ambient n)} (hw : w ∈ W) {v : Fin n → Ambient n}
    (hv : ∀ d : Fin (n - (j : ℕ)), IsLinkVector x j zE w.2 d (v (d.castLE (Nat.sub_le _ _)))) :
    Collar.moveFrame k (factorFrame k C v) = w.2 := by
  funext q
  by_cases hq : (q : ℕ) < n - (k + 1) + 1
  · have h := hC w.2 (fun d ↦ v (d.castLE (Nat.sub_le _ _))) hv
      (EuclideanSpace.single ⟨q, hq⟩ 1)
    have hcomb : collarComb hk w.2 (EuclideanSpace.single ⟨q, hq⟩ 1) = w.2 q := by
      rw [collarComb, Finset.sum_eq_single ⟨(q : ℕ), hq⟩]
      · simp
      · intro c _ hc
        simp [hc]
      · simp
    simp only [Collar.moveFrame, factorFrame, dif_pos hq, ← h, hcomb,
      collarMove_collarBack_of_support ((hW w hw).2 q).1]
  · simp only [Collar.moveFrame, factorFrame, dif_neg hq]
    rw [((hW w hw).2 q).2 (by omega)]
    exact Prod.ext (push_zero (wallCoord_injective k)) rfl

end CobordismSingularities.Excision
