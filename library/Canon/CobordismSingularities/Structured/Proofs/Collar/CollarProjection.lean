import Canon.CobordismSingularities.Proofs.Excision.CollarFactor
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarReps
import Canon.CobordismSingularities.Structured.Proofs.Collar.ProjectedFamily
import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarBelow
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigModels
import Canon.CobordismSingularities.Structured.Proofs.Excision.Slices

/-!
# The doubles of a collar family over the coordinates of the collar

Reading back the coordinates of the collar forgets the links.  The vectors of a point of a double
over the collar go to the combinations of those of the recorded representative, which all occur
as the box is seen in the link; so this projection has rank `n - k` on every double.

## Main definitions

* `CobordismSingularities.Collar.readCollar k`, `readVector n k`: the projections.
* `CobordismSingularities.Collar.flipCoords n s`: signs changed at some coordinates.

## Main results

* `CobordismSingularities.Collar.map_readVector_verticalTangent`: the projected tangent spaces.
* `CobordismSingularities.Collar.finrank_map_readVector`: their dimension.
-/

open Set Function Module Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (collarPoint collarCoords coordPart coordPart_placeCoord fold
  fold_eq_self isStandIn_placeCoord placeCoord placePoint collarMove_collarBack_of_support)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep IsLinkData IsCollarFamily
  IsConfig boxComb boxCombₗ boxFrame collarType configType doublePart doubleValue exists_boxComb_eq
  forgetCollar foldedCoord foldedPoint mkValue)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k l : ℕ}

/-- The coordinates of the collar of a point, read back in the double of the point datum. -/
abbrev readCollar (k : ℕ) : Point n l → Point n l :=
  projPoint (bulkCoord_injective k) (wallCoord k)

/-- The components of the collar of a vector, read back in the double of the point datum. -/
abbrev readVector (n k : ℕ) : Ambient n →L[ℝ] Ambient n :=
  projVector n (bulkCoord_injective k) (wallCoord k)

/-- Components along the link are forgotten. -/
theorem collarBack_eq_zero_of_link {V : ℕ → ℝ}
    (hV : ∀ p ∉ range (linkCoord (k + 1) k), V p = 0) : collarBack k V = 0 := by
  have h : V ∘ wallCoord k = 0 := funext fun q ↦
    hV _ fun hq ↦ disjoint_left.1 (disjoint_range_wallCoord k) ⟨q, rfl⟩ hq
  rw [collarBack, moveCoord, h]
  exact push_zero (bulkCoord_injective k)

/-- The signs changed at the coordinates in `s`. -/
def flipCoords (n : ℕ) (s : Finset ℕ) : Ambient n →L[ℝ] Ambient n where
  toFun v := (fun q ↦ if q ∈ s then -v.1 q else v.1 q, v.2)
  map_add' v w := Prod.ext (funext fun q ↦ by
    simp only [Prod.fst_add, Pi.add_apply]
    split_ifs <;> ring) rfl
  map_smul' b v := Prod.ext (funext fun q ↦ by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring) rfl
  cont := (continuous_pi fun q ↦ by
    split_ifs
    · exact ((continuous_apply q).comp continuous_fst).neg
    · exact (continuous_apply q).comp continuous_fst).prodMk continuous_snd

/-- Changing signs twice changes nothing. -/
theorem flipCoords_flipCoords (s : Finset ℕ) (v : Ambient n) :
    flipCoords n s (flipCoords n s v) = v := by
  refine Prod.ext (funext fun q ↦ ?_) rfl
  show (if q ∈ s then -(if q ∈ s then -v.1 q else v.1 q) else (if q ∈ s then -v.1 q else v.1 q)) = _
  split_ifs <;> simp

/-- Signs changed below `k` at coordinates other than the top radial are forgotten. -/
theorem readVector_flipCoords {s : Finset ℕ} (hs : ∀ q ∈ s, q < k + 1) (h0 : 0 ∉ s)
    (v : Ambient n) : readVector n k (flipCoords n s v) = readVector n k v := by
  have h : ∀ q, wallCoord k q ∉ s := fun q hq ↦ by
    rcases q with - | q
    · exact h0 hq
    · have := hs _ hq
      have : k ≤ bodyCoord k q := Nat.le_add_right _ _
      simp only [wallCoord] at *
      omega
  exact Prod.ext (congrArg (push (bulkCoord k)) (funext fun q ↦ if_neg (h q))) rfl

/-- The sign of the top radial is read back. -/
theorem readVector_flipCoords_zero (v : Ambient n) :
    readVector n k (flipCoords n {0} v) = flipCoords n {0} (readVector n k v) := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  show push (bulkCoord k)
      ((fun q ↦ if q ∈ ({0} : Finset ℕ) then -v.1 q else v.1 q) ∘ wallCoord k) p =
    if p ∈ ({0} : Finset ℕ) then -push (bulkCoord k) (v.1 ∘ wallCoord k) p
      else push (bulkCoord k) (v.1 ∘ wallCoord k) p
  by_cases hp : p ∈ range (bulkCoord k)
  · obtain ⟨q, rfl⟩ := hp
    rw [push_apply (bulkCoord_injective k), push_apply (bulkCoord_injective k)]
    rcases q with - | q <;> simp [wallCoord, bulkCoord]
  · rw [push_apply_of_notMem hp, push_apply_of_notMem hp]
    simp

/-- A set kept by an involution has moved tangent spaces at moved points. -/
theorem verticalTangent_of_involution {D : Set (Point n l)} (L : Ambient n →L[ℝ] Ambient n)
    (hL : ∀ v, L (L v) = v) (hD : ∀ x ∈ D, (L x.1, x.2) ∈ D) (p : Point n l) :
    verticalTangent D (L p.1, p.2) = (verticalTangent D p).map L.toLinearMap := by
  have h : ∀ q : Point n l,
      (verticalTangent D q).map L.toLinearMap ≤ verticalTangent D (L q.1, q.2) := fun q ↦
    Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun v hv ↦ Submodule.subset_span
      (mapsTo_tangentConeAt L (fun x hx ↦ hD (x, q.2) hx) q.1 hv))
  refine le_antisymm (fun v hv ↦ ⟨L v, ?_, hL v⟩) (h p)
  have := h (L p.1, p.2) ⟨v, hv, rfl⟩
  rwa [hL] at this

variable {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a} {β : Fin m} {j : ℕ}

/-- A point of a double gives those with the same folded coordinates. -/
theorem mem_doublePart_of_fold (hj : j ≤ n) (hσ : IsConfig (forgetCollar τ)) {p : Point n a.len}
    (hp : p ∈ doublePart (forgetCollar τ) β j) {c : ℕ → ℝ}
    (hc : fold (k + 1 - j) c = fold (k + 1 - j) p.1.1) :
    ∃ hd : ((c, p.1.2), p.2) ∈ doublePart (forgetCollar τ) β j,
      doubleValue (forgetCollar τ) j ⟨_, τ.family.mem_total_of_mem_part hd⟩ =
        doubleValue (forgetCollar τ) j ⟨p, τ.family.mem_total_of_mem_part hp⟩ := by
  have h := (hσ β).codim_place hp
  refine (hσ β).invariant ⟨_, τ.family.mem_total_of_mem_part hp⟩ hp (placeCoord n j c)
    (h.symm ▸ isStandIn_placeCoord hj _) ?_
  show fold (k + 1 - Structured.Excision.codim (doubleValue (forgetCollar τ) j
      ⟨p, τ.family.mem_total_of_mem_part hp⟩)) (coordPart n (placeCoord n j c)) =
    fold (k + 1 - Structured.Excision.codim (doubleValue (forgetCollar τ) j
      ⟨p, τ.family.mem_total_of_mem_part hp⟩)) (coordPart n (placeCoord n j p.1.1))
  rw [h, coordPart_placeCoord, coordPart_placeCoord, hc]

/-- Signs changed at radial coordinates keep a double. -/
theorem flipCoords_mem_doublePart (hj : j ≤ n) (hσ : IsConfig (forgetCollar τ)) {s : Finset ℕ}
    (hs : ∀ q ∈ s, q < k + 1 - j) {x : Point n a.len}
    (hx : x ∈ doublePart (forgetCollar τ) β j) :
    (flipCoords n s x.1, x.2) ∈ doublePart (forgetCollar τ) β j :=
  (mem_doublePart_of_fold hj hσ hx (c := (flipCoords n s x.1).1) (funext fun q ↦ by
    show (if q < _ then |(if q ∈ s then -x.1.1 q else x.1.1 q)| else
      (if q ∈ s then -x.1.1 q else x.1.1 q)) = if q < _ then |x.1.1 q| else x.1.1 q
    split_ifs with h₁ h₂ h₂
    · exact abs_neg _
    · rfl
    · exact absurd (hs q h₂) h₁
    · rfl)).1

variable (hk : k < n) (hX : IsLinkData X) (hσ : IsConfig (forgetCollar τ)) (hτ : IsCollarFamily τ)

include hk hX hσ hτ

/-- **Projected tangent spaces.** Where the top radial is not negative the vectors of a double go
onto the combinations of the vectors of the recorded representative, read back. -/
theorem map_readVector_verticalTangent {j : Fin (k + 1)} {p : Point n a.len}
    (hp : p ∈ doublePart (forgetCollar τ) β j) (h0 : 0 ≤ p.1.1 0)
    {r : StratumRep X (Fin.last k).succ}
    (hr : (value τ ⟨_, τ.family.mem_total_of_mem_part hp⟩).2.get = some (Quotient.mk _ r))
    (hzero : ∀ d : Fin n, n - k ≤ (d : ℕ) → r.vec d = 0) :
    (verticalTangent (doublePart (forgetCollar τ) β j) p).map (readVector n k).toLinearMap =
      Submodule.span ℝ (range fun d : Fin (n - k) ↦
        readVector n k (r.vec (d.castLE (Nat.sub_le n k)))) := by
  classical
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  have hjn : (j : ℕ) ≤ n := hjk.trans hk.le
  have hcod := (hσ β).codim_place hp
  obtain ⟨w, hw, j', e, rE, hE, pt, r', hover, -, h₂⟩ :=
    mem_productSet_of_get hτ (q := ⟨_, τ.family.mem_total_of_mem_part hp⟩) hr
      (hcod.trans_le hjk) rfl
  obtain rfl := hw
  obtain rfl : j' = j := Fin.ext ((congrArg Structured.Excision.codim h₂).symm.trans hcod)
  -- the point with non-negative radials
  let s : Finset ℕ := (Finset.range (k + 1 - (j' : ℕ))).filter fun q ↦ p.1.1 q < 0
  have hs : ∀ q ∈ s, q < k + 1 - (j' : ℕ) := fun q hq ↦
    Finset.mem_range.1 (Finset.mem_filter.1 hq).1
  have hs0 : 0 ∉ s := fun h ↦ not_lt.2 h0 (Finset.mem_filter.1 h).2
  let L := flipCoords n s
  have hpos : ∀ q < k + 1 - (j' : ℕ), 0 ≤ (L p.1).1 q := fun q hq ↦ by
    show 0 ≤ if q ∈ s then -p.1.1 q else p.1.1 q
    split_ifs with h
    · exact (neg_pos.2 (Finset.mem_filter.1 h).2).le
    · exact not_lt.1 fun h' ↦ h (Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, h'⟩)
  obtain ⟨hd, hdv⟩ := mem_doublePart_of_fold hjn hσ hp (c := (L p.1).1) (funext fun q ↦ by
    show (if q < _ then |(if q ∈ s then -p.1.1 q else p.1.1 q)| else
      (if q ∈ s then -p.1.1 q else p.1.1 q)) = if q < _ then |p.1.1 q| else p.1.1 q
    split_ifs with h₁ h₃ h₃
    · exact abs_neg _
    · rfl
    · exact absurd (hs q h₃) h₁
    · rfl)
  obtain ⟨-, hspan⟩ := (hσ β).span_vec (j := j'.castLE (Nat.succ_le_succ k.le_succ)) hjn hd hpos
    (r := r') (hdv.trans h₂)
  have hLD : ∀ x ∈ doublePart (forgetCollar τ) β j',
      (L x.1, x.2) ∈ doublePart (forgetCollar τ) β j' := fun x hx ↦
    flipCoords_mem_doublePart hjn hσ hs hx
  have hproj : (readVector n k).toLinearMap ∘ₗ L.toLinearMap = (readVector n k).toLinearMap :=
    LinearMap.ext fun v ↦ readVector_flipCoords (fun q hq ↦ by have := hs q hq; omega) hs0 v
  rw [← hproj, Submodule.map_comp,
    ← verticalTangent_of_involution L (flipCoords_flipCoords s) hLD p]
  refine (congrArg (fun S : Submodule ℝ (Ambient n) ↦ S.map (readVector n k).toLinearMap)
    hspan.symm).trans ?_
  -- vectors go to combinations in the box
  let Ψ : Ambient n →ₗ[ℝ] Ambient n := (readVector n k).toLinearMap ∘ₗ
    boxCombₗ (k + 1) r.vec ∘ₗ LinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ)
  have hΨ : ∀ d, readVector n k (r'.vec d) = Ψ (rE.vec d) := fun d ↦ by
    obtain ⟨V, hV, he⟩ := hover.vec d
    rw [he, map_add]
    have h : readVector n k ((V, 0) : Ambient n) = 0 := Prod.ext (collarBack_eq_zero_of_link
      fun q hq ↦ ((isWalls_of_get hτ hr).support _ _ hV q hq).2) rfl
    rw [h, zero_add]
    rfl
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    show readVector n k (r'.vec _) ∈ _
    rw [hΨ]
    show readVector n k (∑ b, (rE.vec _).2 b • boxFrame (k + 1) r.vec b) ∈ _
    rw [map_sum]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hmem : ∀ c : Fin n, readVector n k (r.vec c) ∈ Submodule.span ℝ
        (range fun d : Fin (n - k) ↦ readVector n k (r.vec (d.castLE (Nat.sub_le n k)))) :=
      fun c ↦ by
        rcases lt_or_ge (c : ℕ) (n - k) with hc | hc
        · exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
        · rw [hzero c hc, map_zero]
          exact Submodule.zero_mem _
    unfold boxFrame
    split_ifs
    · exact hmem _
    · exact hmem _
    · rw [map_zero]
      exact Submodule.zero_mem _
  · rintro _ ⟨d, rfl⟩
    obtain ⟨b, hb, hsum⟩ := exists_boxComb_eq (c := k + 1) (Nat.succ_pos k) hk
      (v := r.vec) (fun c hc ↦ hzero c (by omega))
      (fun c ↦ if c = d.castLE (Nat.sub_le n k) then 1 else 0)
    have hmem := hX.exists_mem_span hE b fun c hc ↦ hb c (by
      simp only [Fin.val_last] at hc
      omega)
    have himage : readVector n k (r.vec (d.castLE (Nat.sub_le n k))) ∈
        (Submodule.span ℝ (range rE.vec)).map Ψ := by
      refine ⟨_, hmem, ?_⟩
      show readVector n k (boxComb (k + 1) r.vec b) = _
      rw [hsum]
      simp
    rw [Submodule.map_span, ← range_comp] at himage
    refine Submodule.span_le.2 ?_ himage
    rintro _ ⟨c, rfl⟩
    show Ψ (rE.vec c) ∈ _
    rcases lt_or_ge (c : ℕ) (n - (j' : ℕ)) with hc | hc
    · exact ⟨r'.vec c, Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩, hΨ c⟩
    · rw [hX.vec_eq_zero _ _ _ e rE hE c hc, map_zero]
      exact Submodule.zero_mem _

/-- **The rank.** The projection has rank `n - k` on every double. -/
theorem finrank_map_readVector {j : Fin (k + 1)} {p : Point n a.len}
    (hp : p ∈ doublePart (forgetCollar τ) β j) :
    finrank ℝ ((verticalTangent (doublePart (forgetCollar τ) β j) p).map
      (readVector n k).toLinearMap) = n - k := by
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  have main : ∀ p ∈ doublePart (forgetCollar τ) β j, 0 ≤ p.1.1 0 →
      finrank ℝ ((verticalTangent (doublePart (forgetCollar τ) β j) p).map
        (readVector n k).toLinearMap) = n - k := fun p hp h0 ↦ by
    obtain ⟨r, hr, -, hget⟩ := exists_collarRep hτ ⟨_, τ.family.mem_total_of_mem_part hp⟩
      (((hσ β).codim_place hp).trans_le hjk)
    rw [map_readVector_verticalTangent hk hX hσ hτ hp h0 hget fun d ↦ (hr.2.1 d).2]
    have hli : LinearIndependent ℝ fun d : Fin (n - k) ↦
        readVector n k (r.vec (d.castLE (Nat.sub_le n k))) := by
      refine LinearIndependent.of_comp (moveVector n k) ?_
      convert hr.1 using 1
      exact funext fun d ↦ Prod.ext (collarMove_collarBack_of_support (hr.2.1 _).1) rfl
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  rcases le_or_gt 0 (p.1.1 0) with h0 | h0
  · exact main p hp h0
  · have hD : ∀ x ∈ doublePart (forgetCollar τ) β j,
        (flipCoords n {0} x.1, x.2) ∈ doublePart (forgetCollar τ) β j := fun x hx ↦
      flipCoords_mem_doublePart (hjk.trans hk.le) hσ
        (fun q hq ↦ by rw [Finset.mem_singleton.1 hq]; omega) hx
    have h := main _ (hD p hp) (le_of_lt (by
      show 0 < if 0 ∈ ({0} : Finset ℕ) then -p.1.1 0 else p.1.1 0
      simpa using h0))
    rw [verticalTangent_of_involution (flipCoords n {0}) (flipCoords_flipCoords _) hD p,
      ← Submodule.map_comp,
      show (readVector n k).toLinearMap ∘ₗ (flipCoords n {0}).toLinearMap =
        (flipCoords n {0}).toLinearMap ∘ₗ (readVector n k).toLinearMap from
          LinearMap.ext readVector_flipCoords_zero, Submodule.map_comp] at h
    exact (Submodule.equivMapOfInjective (flipCoords n {0}).toLinearMap
      (Function.LeftInverse.injective (flipCoords_flipCoords {0})) _).finrank_eq.trans h

end CobordismSingularities.Collar
