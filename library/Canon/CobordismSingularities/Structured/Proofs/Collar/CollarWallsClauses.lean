import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarWalls
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigMoved
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkFamily
import Canon.CobordismSingularities.Structured.Proofs.Excision.ProductValues
import Canon.CobordismSingularities.Structured.Proofs.Excision.Slices

/-!
# The walls of a collar family satisfy the pointwise laws of identifications

The products with the links over an identified point are strata, so the coordinates, the signs and
the walls of the values of the strata give those of the walls of a collar family: they are
equivariant wall maps, lie in the coordinates of the strata in the orthant and are nested.  On
the deepest stratum they vanish on the radial vector, and near the corners of the links they move
with the radial coordinates.

## Main results

* `CobordismSingularities.Collar.smul_collarWalls`, `isWalls_collarWalls`,
  `support_nonneg_collarWalls`, `radial_collarWalls`, `translated_collarWalls`,
  `nested_collarWalls`: the laws.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (collarCoords coordPart fold placeCoord placePoint
  isStandIn_placeCoord coordPart_placeCoord verticalTangent_apply_eq_zero)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep StratumValue
  Walls IsWalls IsConfig IsConfigPart IsCollarFamily IsLinkData IsLinkFamily IsTranslated IsOver
  rotWalls boxComb boxCombₗ compWalls mkValue mkValue_eq_iff forgetCollar collarType codim
  foldedPoint foldedCoord productSet wallPoint strata doublePart doubleValue)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

section Strata

variable {X : ConfigShape n k} {σ : StructuredFamily (fieldStructure
  (Structured.Excision.configType X)) m K a} {β : Fin m} {z : Point n a.len}
  {j : Fin (k + 1)} {r : StratumRep X j}

/-- A point of a stratum is in the double of that stratum. -/
theorem mem_doublePart_of_mem_strata (hσ : IsConfigPart σ β) (hj : (j : ℕ) ≤ n)
    (h : (z, mkValue j r) ∈ strata σ β) :
    ∃ hd : z ∈ doublePart σ β j,
      doubleValue σ j ⟨z, σ.family.mem_total_of_mem_part hd⟩ = mkValue j r := by
  obtain ⟨⟨⟨y, t⟩, s⟩, hp, he⟩ := h
  obtain ⟨hz, hv⟩ := Prod.ext_iff.1 he
  subst hz
  have hc : codim (value σ ⟨_, σ.family.mem_total_of_mem_part hp⟩) = j :=
    (congrArg codim hv).symm
  obtain ⟨hd, hd'⟩ := hσ.invariant ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp
    (placeCoord n j (foldedCoord y (value σ ⟨_, σ.family.mem_total_of_mem_part hp⟩)))
    (hc.symm ▸ isStandIn_placeCoord hj _) (by
      simp only [foldedCoord, coordPart_placeCoord]
      funext q
      simp only [fold]
      split_ifs <;> simp)
  exact ⟨hd, hd'.trans hv.symm⟩

/-- A point of a stratum is in the orthant and uses only the coordinates of the stratum. -/
theorem apply_of_mem_strata (hσ : IsConfigPart σ β) (h : (z, mkValue j r) ∈ strata σ β) {q : ℕ} :
    (q ∉ stratumCoords k j → z.1.1 q = 0) ∧ (q < k - (j : ℕ) → 0 ≤ z.1.1 q) := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨hz, hv⟩ := Prod.ext_iff.1 he
  have hc : codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) = j :=
    (congrArg codim hv).symm
  have hzq : z.1.1 q = fold (k - (j : ℕ)) (coordPart n p.1.1) q := by
    rw [← hc]
    exact congrArg (fun w : Point n a.len ↦ w.1.1 q) hz
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩ <;> rw [hzq] <;> simp only [fold]
  · have h0 := hσ.support ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp q (by rwa [hc])
    split_ifs <;> simp [h0]
  · rw [if_pos hq]
    exact abs_nonneg _

/-- The vectors of a representative of a stratum use only its coordinates. -/
theorem vec_apply_eq_zero_of_mem_strata (hσ : IsConfigPart σ β) (hj : (j : ℕ) ≤ n)
    (h : (z, mkValue j r) ∈ strata σ β) (d : Fin n) {q : ℕ} (hq : q ∉ stratumCoords k j) :
    (r.vec d).1 q = 0 := by
  obtain ⟨hd, hv⟩ := mem_doublePart_of_mem_strata hσ hj h
  have hpos : ∀ p < k - (j : ℕ), 0 ≤ z.1.1 p := fun p hp ↦ (apply_of_mem_strata hσ h).2 hp
  by_cases hdn : (d : ℕ) < n - j
  · refine verticalTangent_apply_eq_zero (fun x hx ↦ hσ.doublePart_support hx hq) hd ?_
    rw [← (hσ.span_vec hj hd hpos hv).2]
    exact Submodule.subset_span ⟨⟨d, hdn⟩, rfl⟩
  · obtain ⟨-, hvec, -⟩ := hσ.frame ⟨_, σ.family.mem_total_of_mem_part hd⟩ hd (by
      show ∀ p < k - codim (doubleValue σ j ⟨z, σ.family.mem_total_of_mem_part hd⟩),
        0 ≤ coordPart n (placeCoord n j z.1.1) p
      rw [hσ.codim_place hd, coordPart_placeCoord]
      exact hpos) j r hv
    rw [(hvec d).2 (not_lt.1 hdn)]
    rfl

end Strata

variable {X : ConfigShape n (k + 1)}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  (hk : k < n) (hX : IsLinkData X) (hc : IsConfig (forgetCollar τ)) (hτ : IsCollarFamily τ)
  (hs : IsShadow σ τ) {β : Fin m} {c : ℕ} {z : Point n a.len × StratumRep X (Fin.last k).succ}

/-- The coordinates of the collar are coordinates of the strata of lower codimension. -/
theorem mem_stratumCoords_of_mem_collarCoords {j : ℕ} (hj : j ≤ k) {q : ℕ}
    (hq : q ∈ collarCoords k) : q ∈ stratumCoords (k + 1) j := by
  rcases hq with rfl | (h | ⟨h, hdvd⟩)
  · exact Or.inl (by omega)
  · omega
  · exact Or.inr ⟨h, dvd_trans (pow_dvd_pow 2 (by omega)) hdvd⟩

include hX hc hτ hs

/-- Something is represented over an identified point in its frame, with its walls. -/
theorem exists_isRepresentedAt (hz : z ∈ identifiedReps σ (collarWalls τ) β c) :
    IsRepresentedAt τ z.1 z.2 := by
  rcases eq_or_eq_of_mem_identifiedReps hz with rfl | rfl
  · obtain ⟨p, -, hp, hr⟩ := (mem_identifiedReps_collarWalls_collar hX hc hτ hs).1 hz
    exact Or.inr ⟨p, hp, hr⟩
  · exact Or.inl ⟨β, (mem_identifiedReps_collarWalls_top hX hc hτ hs).1 hz⟩

/-- The walls are equivariant. -/
theorem smul_collarWalls {w : Point n a.len × ((Fin n → Ambient n) × X.Frame (Fin.last k).succ)}
    (hw : w ∈ movedLift σ β c)
    (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) :
    collarWalls τ w.1 (g • w.2.2) = rotWalls g (collarWalls τ w.1 w.2.2) :=
  collarWalls_eq (r := g • ⟨w.2.2, w.2.1, collarWalls τ w.1 w.2.2⟩) hX hc hτ
    ((exists_isRepresentedAt hX hc hτ hs ⟨w, hw, rfl⟩).smul g)

/-- On the deepest stratum they are zero on the radial vector. -/
theorem radial_collarWalls (hz : z ∈ identifiedReps σ (collarWalls τ) β (k + 1)) (j : ℕ)
    (e pt V : ℕ → ℝ) (b : Fin n → ℝ) (hb : ∀ d : Fin n, (d : ℕ) ≠ k → b d = 0)
    (h : ((e, (0, b)), (pt, V)) ∈ z.2.walls j) : V = 0 := by
  obtain ⟨p, hp, he⟩ := (mem_identifiedReps_collarWalls_top hX hc hτ hs).1 hz
  exact ((hc β).walls ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp (Fin.last k) z.2
    (congrArg Prod.snd he).symm).2 j e pt V b hb h

/-- Near the corners of the links they move with the radial coordinates. -/
theorem translated_collarWalls (i' : Fin ((Fin.last k : Fin (k + 1)) : ℕ))
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ b : ℝ, 0 < b ∧ ∀ β c, ∀ z ∈ identifiedReps σ (collarWalls τ) β c,
      timeParam z.1 ∈ O → IsTranslated (Fin.last k) i' b z.2 := by
  rw [← hs.intervals_eq] at hq₀
  obtain ⟨O₀, hO₀, hq, b₀, hb₀, htr⟩ := hτ.translated i' q₀ hq₀
  choose O hO hmem b hb htop using fun β ↦ (hc β).translated (Fin.last k) i' q₀ hq₀
  refine ⟨O₀ ∩ ⋂ β, O β, hO₀.inter (isOpen_iInter_of_finite hO), ⟨hq, mem_iInter.2 hmem⟩,
    Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim b₀ b),
    (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec hb₀ hb, fun β c z hz hzO ↦ ?_⟩
  intro j hj e U pt V hw he u v hu huc
  rcases eq_or_eq_of_mem_identifiedReps hz with rfl | rfl
  · obtain ⟨p, -, hp, hr⟩ := (mem_identifiedReps_collarWalls_collar hX hc hτ hs).1 hz
    exact htr p (show timeParam (Excision.collarPoint c p.1) ∈ O₀ by rw [hp]; exact hzO.1) z.2 hr
      j hj e U pt V hw he u v hu (huc.trans_le (Finset.inf'_le
        (fun o : Option (Fin m) ↦ o.elim b₀ b) (Finset.mem_univ none)))
  · obtain ⟨p, hp, he'⟩ := (mem_identifiedReps_collarWalls_top hX hc hτ hs).1 hz
    have htime : timeParam p = timeParam z.1 :=
      (congrArg (fun w : Point n a.len × ConfigValue X ↦ timeParam w.1) he').symm
    exact htop β ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp
      (by rw [htime]; exact mem_iInter.1 hzO.2 β)
      z.2 (congrArg Prod.snd he').symm j hj e U pt V hw he u v hu (huc.trans_le (Finset.inf'_le
        (fun o : Option (Fin m) ↦ o.elim b₀ b) (Finset.mem_univ (some β))))

include hk

/-- They are wall maps. -/
theorem isWalls_collarWalls (hz : z ∈ identifiedReps σ (collarWalls τ) β c) :
    IsWalls (Fin.last k) z.2 := by
  obtain ⟨-, -, r, hf, hw, hck, hr, -⟩ := exists_product_collarWalls hk hX hc hτ hs hz
  rcases eq_or_eq_of_mem_identifiedReps hz with rfl | rfl
  · exact hck rfl ▸ hr
  · obtain ⟨p, hp, he⟩ := (mem_identifiedReps_collarWalls_top hX hc hτ hs).1 hz
    exact ((hc β).walls ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp (Fin.last k) z.2
      (congrArg Prod.snd he).symm).1

omit hX hτ hs in
/-- The spatial vectors of a point of the product of a representative with vectors in the collar
are, away from the collar, those of the walls. -/
theorem wall_apply_eq_zero {r : StratumRep X (Fin.last k).succ} (hr : IsWalls (Fin.last k) r)
    (hvec : ∀ (q : Fin n), ∀ p ∉ collarCoords k, (r.vec q).1 p = 0)
    {y : Point n a.len} {j : Fin (k + 1)} {e pt : ℕ → ℝ}
    {rE r₁ : StratumRep X (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))}
    (hover : IsOver r e rE pt r₁)
    (hy : (y, mkValue _ r₁) ∈ strata (forgetCollar τ) β) {U : Ambient n}
    (hU : U ∈ Submodule.span ℝ (range rE.vec)) {V : ℕ → ℝ}
    (hw : ((e, U), (pt, V)) ∈ r.walls j) {p : ℕ} (hp : p ∉ stratumCoords (k + 1) j) :
    V p = 0 := by
  by_cases hpl : p ∈ range (linkCoord (k + 1) k)
  swap
  · exact (hr.support j _ hw p hpl).2
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hU
  obtain ⟨V', hV', hsum⟩ := hr.exists_sum hover.offset Finset.univ b (U := rE.vec) (E := r₁.vec)
    fun q _ ↦ hover.vec q
  obtain rfl : V = V' := (congrArg Prod.snd (hr.unique j _ hw _ hV' rfl) :)
  have hzero := congrArg (fun U : Ambient n ↦ U.1 p) hsum
  simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Prod.fst_add, Pi.add_apply] at hzero
  have hjn : ((j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le) : Fin (k + 1 + 1)) : ℕ) ≤ n :=
    (Nat.lt_succ_iff.1 j.isLt).trans hk.le
  rw [Finset.sum_eq_zero fun q _ ↦ by
    rw [vec_apply_eq_zero_of_mem_strata (hc β) hjn hy q hp, mul_zero]] at hzero
  have hbox : ∀ x : Fin n → ℝ, (boxComb ((Fin.last k).succ : ℕ) r.vec x).1 p = 0 := fun x ↦ by
    simp only [boxComb, Structured.Excision.boxFrame, Prod.fst_sum, Finset.sum_apply,
      Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs <;> simp [hvec _ p fun h ↦
      Structured.Excision.notMem_range_linkCoord_of_collar h hpl]
  rw [hbox, add_zero] at hzero
  exact hzero.symm

/-- Products of identified representatives: a point of the link gives a point of the strata. -/
theorem exists_mem_strata_collarWalls (hz : z ∈ identifiedReps σ (collarWalls τ) β c)
    {j : Fin (k + 1)} {e : ℕ → ℝ}
    {rE : StratumRep X (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))}
    (hE : (e, rE) ∈ X.link (Fin.last k) z.2.frame j) :
    ∃ (r : StratumRep X (Fin.last k).succ) (pt : ℕ → ℝ)
      (r₁ : StratumRep X (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))),
      r.walls = z.2.walls ∧ IsWalls (Fin.last k) r ∧ IsOver r e rE pt r₁ ∧
        (∀ (q : Fin n), ∀ p ∉ collarCoords k, (r.vec q).1 p = 0) ∧
        ((((pt + z.1.1.1, z.1.1.2), z.1.2) : Point n a.len), mkValue _ r₁) ∈
          strata (forgetCollar τ) β := by
  obtain ⟨-, -, r, hf, hw, -, hr, hvec, hprod, -⟩ := exists_product_collarWalls hk hX hc hτ hs hz
  rw [← hf] at hE
  obtain ⟨pt, r₁, hover⟩ := hr.exists_offset_isOver hE
  exact ⟨r, pt, r₁, hw, hr, hover, hvec,
    hprod _ ⟨_, rfl, j, e, rE, hE, pt, r₁, hover, rfl, rfl⟩⟩

/-- **Walls in the coordinates of the strata**, in the orthant. -/
theorem support_nonneg_collarWalls (hz : z ∈ identifiedReps σ (collarWalls τ) β c) (j : ℕ)
    {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))} (hw : w ∈ z.2.walls j) :
    (∀ p ∉ stratumCoords (k + 1) j, w.2.1 p = 0 ∧ w.2.2 p = 0) ∧
      ∀ q < k + 1 - j, 0 ≤ w.2.1 q := by
  have hz' := isWalls_collarWalls hk hX hc hτ hs hz
  rcases lt_or_ge (k : ℕ) j with hj | hj
  · rw [hz'.empty j (by simpa using hj)] at hw
    exact absurd hw (Set.notMem_empty _)
  obtain ⟨⟨e, U⟩, pt, V⟩ := w
  let j' : Fin (k + 1) := ⟨j, by omega⟩
  obtain ⟨rE, hE, hU⟩ := (hz'.domain j' e U).1 ⟨_, hw⟩
  obtain ⟨r, pt', r₁, hrw, hr, hover, hvec, hmem⟩ :=
    exists_mem_strata_collarWalls hk hX hc hτ hs hz hE
  have hw' : ((e, U), (pt, V)) ∈ r.walls (j' : ℕ) := hrw.symm ▸ hw
  obtain rfl := hr.point_eq _ _ _ _ _ _ _ _ hw' hover.offset
  have hz0 : ∀ p ∈ range (linkCoord (k + 1) k), z.1.1.1 p = 0 := fun p hp ↦ by
    obtain ⟨-, h0, -⟩ := exists_product_collarWalls hk hX hc hτ hs hz
    exact h0 p fun h ↦ Structured.Excision.notMem_range_linkCoord_of_collar h hp
  refine ⟨fun p hp ↦ ⟨?_, wall_apply_eq_zero hk hc hr hvec hover hmem hU hw' hp⟩,
    fun q hq ↦ ?_⟩
  · by_cases hpl : p ∈ range (linkCoord (k + 1) k)
    · have h := (apply_of_mem_strata (hc β) hmem (q := p)).1 hp
      simpa [hz0 p hpl] using h
    · exact (hr.support j _ hw' p hpl).1
  · by_cases hql : q ∈ range (linkCoord (k + 1) k)
    · have h := (apply_of_mem_strata (hc β) hmem (q := q)).2 hq
      simpa [hz0 q hql] using h
    · exact le_of_eq (hr.support j _ hw' q hql).1.symm

/-- **Nested.** Seen from a point of the link the offsets lie in the coordinates of its link. -/
theorem nested_collarWalls (hz : z ∈ identifiedReps σ (collarWalls τ) β c) (i : Fin k) (e : ℕ → ℝ)
    (rE : StratumRep X (i.succ.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)))
    (hE : (e, rE) ∈ X.link (Fin.last k) z.2.frame i.succ) (j : ℕ)
    {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))}
    (hw : w ∈ compWalls z.2.walls e rE j) :
    ∀ p ∉ range (linkCoord (k + 1) i), w.2.1 p = 0 ∧ w.2.2 p = 0 := by
  obtain ⟨r, pt, r₁, hrw, -, hover, -, hmem⟩ := exists_mem_strata_collarWalls hk hX hc hτ hs hz hE
  obtain ⟨p, hp, he⟩ := hmem
  obtain ⟨hW, -⟩ := (hc β).walls ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp i.castSucc r₁
    (congrArg Prod.snd he).symm
  exact hW.support j w (by rw [hover.walls, hrw]; exact hw)

end CobordismSingularities.Collar
