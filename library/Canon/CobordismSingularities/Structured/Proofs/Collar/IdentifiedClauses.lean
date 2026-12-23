import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedFamily
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedWidths
import Canon.CobordismSingularities.Structured.Proofs.Excision.NestedTranslations
import Canon.CobordismSingularities.Structured.Proofs.Excision.NestedWalls

/-!
# The points of the family given by an identification obey the clauses of configurations

A point of the deepest stratum has a moved representative with the identification as walls, and a
point of a lower stratum a representative over a point of a link of such a representative.  So its
coordinates are those of its stratum, its vectors are tangent, and its walls are walls, zero on the
radial vector and translated near the corners with one width near each time and parameter.

## Main results

* `CobordismSingularities.Collar.exists_top_of_value`, `exists_over_of_value`: representatives.
* `CobordismSingularities.Collar.invariant_identifiedFamily`, `support_identifiedFamily`,
  `frame_identifiedFamily`, `walls_identifiedFamily`, `translated_identifiedFamily`: the clauses.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (IsStandIn coordPart fold collarCoords liftVector)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep TopDatum Walls
  IsLinkData IsLinkFamily IsWalls IsTranslated IsOver collarType forgetCollar productSet mkValue
  mkValue_eq_iff foldedPoint foldedCoord codim)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  (hk : k < n) (hσ : IsClassConfig σ) (hω : IsIdentification σ ω) (hX : IsLinkData X)
  (hL : IsLinkFamily X) {β : Fin m}

/-- The representatives of a point of the deepest stratum are moved identified ones. -/
theorem exists_top_of_value {p : (identifiedFamily hk hσ hω hX hL).family.total}
    (hp : p.1 ∈ (identifiedFamily hk hσ hω hX hL).family.part β)
    {r : StratumRep X (Fin.last k).succ}
    (hr : (value (identifiedFamily hk hσ hω hX hL) p).1 = mkValue (Fin.last k).succ r) :
    (Excision.collarPoint k p.1, r) ∈ identifiedReps σ ω β (k + 1) ∧
      (foldedPoint p.1 (value (identifiedFamily hk hσ hω hX hL) p).1).1 =
        Excision.collarPoint k p.1 := by
  have hz := (isIdentifiedValue_value hk hσ hω hX hL p).mem_strata hk hσ hω hp
  have hc : codim (value (identifiedFamily hk hσ hω hX hL) p).1 = k + 1 := by rw [hr]; rfl
  rcases mem_identifiedStrata_codim hz with ⟨-, ⟨w₁, r'⟩, hw, h₁, h₂⟩ | ⟨hc', -⟩
  · have he := collarPoint_eq_of_top hk (hσ β) hw hc h₁
    obtain rfl : Excision.collarPoint k p.1 = w₁ := he
    obtain ⟨g, hg⟩ := mkValue_eq_iff.1 (hr.symm.trans h₂)
    subst hg
    exact ⟨hω.smul_mem hw g, h₁⟩
  · have hc'' : codim (value (identifiedFamily hk hσ hω hX hL) p).1 ≤ k := hc'
    omega

/-- The representatives of a point of a lower stratum lie over points of links of moved identified
representatives. -/
theorem exists_over_of_value {p : (identifiedFamily hk hσ hω hX hL).family.total}
    (hp : p.1 ∈ (identifiedFamily hk hσ hω hX hL).family.part β)
    {j : Fin (k + 1)} {r : StratumRep X (j.castLE (Nat.le_succ _))}
    (hr : (value (identifiedFamily hk hσ hω hX hL) p).1 = mkValue (j.castLE (Nat.le_succ _)) r) :
    ∃ w, (Excision.collarPoint k p.1, w) ∈ identifiedReps σ ω β k ∧ ∃ e r₀,
      (e, r₀) ∈ X.link (Fin.last k) w.frame j ∧ ∃ pt, IsOver w e r₀ pt r ∧
        (foldedPoint p.1 (value (identifiedFamily hk hσ hω hX hL) p).1).1 =
          ((pt + (Excision.collarPoint k p.1).1.1, p.1.1.2), p.1.2) := by
  let _ : MulAction (Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ)
      (X.Frame (j.castLE (Nat.le_succ _))) := X.action (j.castLE (Nat.le_succ _))
  have hz := (isIdentifiedValue_value hk hσ hω hX hL p).mem_strata hk hσ hω hp
  have hc : codim (value (identifiedFamily hk hσ hω hX hL) p).1 = j := by rw [hr]; rfl
  rcases mem_identifiedStrata_codim hz with
    ⟨hc', -⟩ | ⟨-, ⟨w₁, w⟩, hw, j', e, r₀, hr₀, pt, r', hover, h₁, h₂⟩
  · have hc'' : codim (value (identifiedFamily hk hσ hω hX hL) p).1 = k + 1 := hc'
    have := j.isLt
    omega
  · obtain rfl : j' = j := Fin.ext (by
      rw [← hc, show (value (identifiedFamily hk hσ hω hX hL) p).1 = _ from h₂]; rfl)
    have he : Excision.collarPoint k p.1 = w₁ := collarPoint_eq_of_product hω hw
      ⟨_, rfl, j', e, r₀, hr₀, pt, r', hover, h₁, h₂⟩
    obtain rfl := he
    obtain ⟨g, hg⟩ := mkValue_eq_iff.1 (hr.symm.trans h₂)
    exact ⟨w, hw, e, _, X.smul_mem_link (Fin.last k) w.frame j' g e r₀ hr₀, pt,
      hg ▸ hover.smul (hω.walls β k _ hw) g, h₁⟩

/-- The stand-in and the signs of the radial coordinates change nothing. -/
theorem invariant_identifiedFamily (p : (identifiedFamily hk hσ hω hX hL).family.total)
    (hp : p.1 ∈ (identifiedFamily hk hσ hω hX hL).family.part β)
    (y : ℕ → ℝ) (hy : IsStandIn n (codim (value (identifiedFamily hk hσ hω hX hL) p).1) y)
    (hfold : foldedCoord y (value (identifiedFamily hk hσ hω hX hL) p).1 =
      foldedCoord p.1.1.1 (value (identifiedFamily hk hσ hω hX hL) p).1) :
    ∃ h : ((y, p.1.1.2), p.1.2) ∈ (identifiedFamily hk hσ hω hX hL).family.part β,
      value (identifiedFamily hk hσ hω hX hL)
          ⟨_, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part h⟩ =
        value (identifiedFamily hk hσ hω hX hL) p := by
  have hval := isIdentifiedValue_value hk hσ hω hX hL p
  have he : foldedPoint ((y, p.1.1.2), p.1.2) (value (identifiedFamily hk hσ hω hX hL) p).1 =
      foldedPoint p.1 (value (identifiedFamily hk hσ hω hX hL) p).1 :=
    Prod.ext (Prod.ext (Prod.ext hfold rfl) rfl) rfl
  have hz := hval.mem_strata hk hσ hω hp
  refine ⟨⟨_, hy, he.symm ▸ hz⟩, value_identifiedFamily hk hσ hω hX hL _ ⟨hy, ?_⟩⟩
  obtain ⟨-, h⟩ := hval
  simp only [he]
  exact h

/-- A stratum uses only its coordinates. -/
theorem support_identifiedFamily (p : (identifiedFamily hk hσ hω hX hL).family.total)
    (hp : p.1 ∈ (identifiedFamily hk hσ hω hX hL).family.part β) {q : ℕ}
    (hq : q ∉ stratumCoords (k + 1) (codim (value (identifiedFamily hk hσ hω hX hL) p).1)) :
    coordPart n p.1.1.1 q = 0 := by
  obtain ⟨j, r, hr⟩ :=
    Structured.Excision.exists_mkValue (value (identifiedFamily hk hσ hω hX hL) p).1
  have hnq : ¬ q < k + 1 - codim (value (identifiedFamily hk hσ hω hX hL) p).1 :=
    fun h ↦ hq (Or.inl h)
  have hfold : foldedCoord p.1.1.1 (value (identifiedFamily hk hσ hω hX hL) p).1 q =
      coordPart n p.1.1.1 q := if_neg hnq
  rw [← hfold]
  have hc : codim (value (identifiedFamily hk hσ hω hX hL) p).1 = j := by rw [← hr]; rfl
  by_cases hj : (j : ℕ) = k + 1
  · obtain rfl : j = (Fin.last k).succ := Fin.ext hj
    obtain ⟨hw, h₁⟩ := exists_top_of_value hk hσ hω hX hL hp hr.symm
    rw [show foldedCoord p.1.1.1 (value (identifiedFamily hk hσ hω hX hL) p).1 = _ from
      congrArg (fun z : Point n a.len ↦ z.1.1) h₁]
    exact (hσ β).apply_eq_zero_top hk hw fun h ↦ hq (hc.symm ▸ h)
  · obtain ⟨j, rfl⟩ : ∃ i : Fin (k + 1), i.castLE (Nat.le_succ _) = j :=
      ⟨⟨j, by have := j.isLt; omega⟩, rfl⟩
    obtain ⟨w, hw, e, r₀, -, pt, hover, h₁⟩ := exists_over_of_value hk hσ hω hX hL hp hr.symm
    have hqj : q ∉ stratumCoords (k + 1) (j : ℕ) := fun h ↦ hq (hc.symm ▸ h)
    rw [show foldedCoord p.1.1.1 (value (identifiedFamily hk hσ hω hX hL) p).1 = pt +
        (Excision.collarPoint k p.1).1.1 from
      congrArg (fun z : Point n a.len ↦ z.1.1) h₁, Pi.add_apply,
      show pt q = 0 from (hω.support β k _ hw j _ hover.offset q hqj).1, zero_add]
    refine apply_eq_zero_of_mem_identifiedReps hw fun h ↦ hqj ?_
    rcases h with h | h
    · exact Or.inl (by have := j.isLt; omega)
    · rcases h with h | ⟨h, h'⟩
      · omega
      · exact Or.inr ⟨h, (pow_dvd_pow 2 (by have := j.isLt; omega)).trans h'⟩

/-- The vectors of representatives are independent and tangent, those of the stratum `0` have no
walls. -/
theorem frame_identifiedFamily (p : (identifiedFamily hk hσ hω hX hL).family.total)
    (hp : p.1 ∈ (identifiedFamily hk hσ hω hX hL).family.part β)
    (hpos : ∀ q < k + 1 - codim (value (identifiedFamily hk hσ hω hX hL) p).1,
      0 ≤ coordPart n p.1.1.1 q) (j : Fin (k + 2)) (r : StratumRep X j)
    (hr : (value (identifiedFamily hk hσ hω hX hL) p).1 = mkValue j r) :
    LinearIndependent ℝ (fun d : Fin (n - (j : ℕ)) ↦ r.vec (d.castLE (Nat.sub_le _ _))) ∧
      (∀ d : Fin n, liftVector (r.vec d) ∈ verticalTangent
          (identifiedFamily hk hσ hω hX hL).family.total p.1 ∧
        (n - (j : ℕ) ≤ d → r.vec d = 0)) ∧
      ((j : ℕ) = 0 → r.walls = fun _ ↦ ∅) := by
  have hval := isIdentifiedValue_value hk hσ hω hX hL p
  obtain ⟨hli, hd⟩ := frame_identifiedPart (hσ β) hω hX hk hval.1 (hval.mem_strata hk hσ hω hp)
    hpos j r hr
  refine ⟨hli, fun d ↦ ⟨?_, (hd d).2⟩, fun hj ↦ ?_⟩
  · rw [← (identifiedFamily hk hσ hω hX hL).family.verticalTangent_part hp]
    exact (hd d).1
  · obtain ⟨j', rfl⟩ : ∃ i : Fin (k + 1), i.castLE (Nat.le_succ _) = j :=
      ⟨⟨j, by omega⟩, rfl⟩
    obtain rfl : j' = 0 := Fin.ext hj
    obtain ⟨w, -, e, r₀, hr₀, pt, hover, -⟩ := exists_over_of_value hk hσ hω hX hL hp hr
    rw [hover.walls]
    funext j
    refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    obtain ⟨_, _, _, _, _, _, h, -⟩ := hx
    rw [hL.walls_zero (Fin.last k) w.frame e r₀ hr₀] at h
    exact h

/-- The walls over the points are walls, zero on the radial vector. -/
theorem walls_identifiedFamily (p : (identifiedFamily hk hσ hω hX hL).family.total)
    (hp : p.1 ∈ (identifiedFamily hk hσ hω hX hL).family.part β)
    (i : Fin (k + 1)) (r : StratumRep X i.succ)
    (hr : (value (identifiedFamily hk hσ hω hX hL) p).1 = mkValue i.succ r) :
    IsWalls i r ∧ ∀ j e pt V (b : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → b d = 0) →
      ((e, (0, b)), (pt, V)) ∈ r.walls j → V = 0 := by
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨hw, -⟩ := exists_top_of_value hk hσ hω hX hL hp hr
    exact ⟨hω.walls β _ _ hw, fun j e pt V b hb h ↦ hω.radial β _ hw j e pt V b hb h⟩
  | cast i =>
    obtain ⟨w, hw, e, r₀, hr₀, pt, hover, -⟩ :=
      exists_over_of_value hk hσ hω hX hL (j := i.succ) hp hr
    have hwalls := hω.walls β k _ hw
    exact ⟨IsWalls.of_isOver (I := Fin.last k) (i := i) hX hL hwalls hr₀ hover
        (hω.nested β k _ hw i e r₀ hr₀),
      fun j e' q V b hb h ↦
        IsWalls.radial_of_isOver (I := Fin.last k) (i := i) hX hL hwalls hr₀ hover hb h⟩

/-- Near the corners of the links the walls are translated with one width near each time and
parameter. -/
theorem translated_identifiedFamily (i : Fin (k + 1)) (i' : Fin (i : ℕ))
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ p : (identifiedFamily hk hσ hω hX hL).family.total,
      p.1 ∈ (identifiedFamily hk hσ hω hX hL).family.part β → timeParam p.1 ∈ O → ∀ r,
        (value (identifiedFamily hk hσ hω hX hL) p).1 = mkValue i.succ r →
          IsTranslated i i' c r := by
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨O, hO, hqO, c, hc, ht⟩ := hω.translated i' q₀ hq₀
    exact ⟨O, hO, hqO, c, hc, fun p hp hpO r hr ↦
      ht β _ _ (exists_top_of_value hk hσ hω hX hL hp hr).1 hpO⟩
  | cast i =>
    obtain ⟨O, hO, hqO, c, hc, ht⟩ := hω.translated (i'.castLE i.isLt.le) q₀ hq₀
    obtain ⟨O', hO', hqO', c', hc', ht'⟩ := exists_width_identifiedReps (ω := ω) hk hσ
      (P := fun f c ↦ ∀ e (r₀ : StratumRep (X.cutLength (Fin.last k)) i.succ),
        (e, r₀) ∈ X.link (Fin.last k) f i.succ → IsTranslated i i' c r₀)
      (fun f c c' hle h e r₀ hr₀ ↦ (h e r₀ hr₀).mono hle)
      (fun g f c h e r₀ hr₀ ↦
        h e (r₀.rotDirections g) (Structured.Excision.rotDirections_mem_link hr₀ g))
      (fun f₀ ↦ by
        obtain ⟨U, hU, hfU, c, hc, h⟩ := hL.translated (Fin.last k) f₀
        exact ⟨U, hU, hfU, c, hc, fun f hf e r₀ hr₀ ↦ h f hf i e r₀ hr₀ i'⟩) hq₀
    refine ⟨O ∩ O', hO.inter hO', ⟨hqO, hqO'⟩, min c c', lt_min hc hc', fun p hp hpO r hr ↦ ?_⟩
    obtain ⟨w, hw, e, r₀, hr₀, pt, hover, -⟩ :=
      exists_over_of_value hk hσ hω hX hL (j := i.succ) hp hr
    exact IsTranslated.of_isOver (I := Fin.last k) (i := i) hL hr₀ hover
      ((ht' β _ hw hpO.2 e r₀ hr₀).mono (min_le_right _ _))
      ((ht β k _ hw hpO.1).mono (min_le_left _ _))

end CobordismSingularities.Collar
