import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Collar
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedFamily
import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarBelow

/-!
# The family given by an identification is a collar family

Over each point of the collar the points of lower codimension are the product of one identified
representative with its link, and its class is recorded.  Near the wall this representative is the
one of the point of the wall below with the radial vector, as the classes are the cones over those
of the wall and the identification is constant along the cone rays.

## Main results

* `CobordismSingularities.Collar.isCollarFamily_identifiedFamily`: it is a collar family.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (coordPart collarCoords mem_stratumCoords_iff_inLevel)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep TopDatum Walls
  IsLinkData IsLinkFamily IsCollarFamily IsCollarRep IsWalls IsRegularWalls collarType forgetCollar
  productSet foldedPoint codim mkValue mkValue_eq_iff wallPoint productSet_smul)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- The moved frame with the radial vector is the moved frame of the cone. -/
theorem moveFrame_coneFrame_eq_withRadial {n k : ℕ} {f : Fin n → Ambient n}
    (hf : ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) → f d = 0) :
    moveFrame k (coneFrame k f) = Structured.Excision.withRadial (k + 1) (k + 1)
      (moveFrame k f) := by
  rw [moveFrame_coneFrame]
  funext d
  simp only [coneFrame, Structured.Excision.withRadial,
    show radialCoord (k + 1) (k + 1 - 1) = 0 from Nat.sub_self _]
  split_ifs with h₁ h₂ h₃ <;> first | rfl | omega | skip
  show (0 : Ambient n) = moveVector n k (f d)
  rw [hf d (by omega), map_zero]

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  (hk : k < n) (hσ : IsClassConfig σ) (hω : IsIdentification σ ω)

include hk hσ in
/-- **The wall below.** Near the wall a moved point is a point of the wall moved out along the
radial coordinate, and the frame and vectors of its representatives are those there with the
radial vector. -/
theorem exists_wall_of_mem_liftStrata {β : Fin m}
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ zS ∈ liftStrata σ β,
      Excision.codim zS.2.1 = k → timeParam zS.1 ∈ O → zS.1.1.1 0 < c →
        ∃ zW ∈ liftStrata σ β, Excision.codim zW.2.1 = k + 1 ∧ zW.2.2 = zS.2.2 ∧ zW.1.1.1 0 = 0 ∧
          ∃ r : ℝ, 0 ≤ r ∧ r < c ∧ timeParam zW.1 = timeParam zS.1 ∧
            ((((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) : Point n a.len) =
              ((Pi.single 0 r + collarMove k zW.1.1.1, zW.1.1.2), zW.1.2)) ∧
            zS.2.1.2 = coneFrame k zW.2.1.2 := by
  obtain ⟨O, hO, hq, c, hc, hiff⟩ := (hσ β).collar (Fin.last k) q₀ hq₀
  refine ⟨O, hO, hq, c, hc, fun zS hS hcS hzO hzc ↦ ?_⟩
  obtain ⟨-, ⟨w, v⟩, hW, hcW, r, hr, h₁, h₂⟩ := (mem_coneSet_pointShape_iff hk).1
    ((hiff zS hzO (le_of_eq hcS)
      (by rwa [show radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 from
        Nat.sub_self _])).1 hS)
  have hW' : (w, (v, zS.2.2)) ∈ liftStrata σ β := hW
  have hsupp : w.1.1 0 = 0 :=
    (hσ β).classDouble_support ((hσ β).mem_classDouble_of_mem_liftStrata (by omega) hW' hcW).1
      (Structured.Excision.zero_notMem_stratumCoords k)
  simp only [Prod.ext_iff] at h₁
  have hrc : r < c := by
    have h0 := congrFun h₁.1.1 0
    simp only [Pi.add_apply, Pi.single_eq_same, hsupp, add_zero] at h0
    linarith
  refine ⟨_, hW', hcW, rfl, hsupp, r, hr, hrc, Prod.ext h₁.1.2.symm h₁.2.symm, ?_, h₂⟩
  refine Prod.ext (Prod.ext ?_ h₁.1.2) h₁.2
  show collarMove k zS.1.1.1 = _
  rw [h₁.1.1, collarMove_add, collarMove_single_zero]

variable (hX : IsLinkData X) (hL : IsLinkFamily X)

/-- A recorded class is that of a representative over the point of the collar. -/
theorem exists_mem_identifiedReps_of_get {p : (identifiedFamily hk hσ hω hX hL).family.total}
    {r : StratumRep X (Fin.last k).succ}
    (h : (value (identifiedFamily hk hσ hω hX hL) p).2.get = some (Quotient.mk _ r)) :
    ∃ β, (Excision.collarPoint k p.1, r) ∈ identifiedReps σ ω β k := by
  have hp := isIdentifiedValue_value hk hσ hω hX hL p
  rcases le_or_gt (codim (value (identifiedFamily hk hσ hω hX hL) p).1) k with hle | hlt
  · obtain ⟨β, w, hw, e, -, hget⟩ := hp.exists_collar hω hle
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact (Option.some_injective _ (h.symm.trans hget)))
    subst hg
    exact ⟨β, e ▸ hω.smul_mem hw g⟩
  · have : codim (value (identifiedFamily hk hσ hω hX hL) p).1 ≤ k + 1 :=
      Nat.lt_succ_iff.1 (value (identifiedFamily hk hσ hω hX hL) p).1.1.isLt
    obtain ⟨-, -, -, -, -, -, hget⟩ := hp.exists_top hk hσ (by omega)
    exact absurd (h.symm.trans hget) (Option.some_ne_none _)

/-- A point of codimension at most `k` is in the part of its representative. -/
theorem mem_part_of_collarPoint_eq {p : (identifiedFamily hk hσ hω hX hL).family.total}
    (hc : codim (value (identifiedFamily hk hσ hω hX hL) p).1 ≤ k)
    {β : Fin m} {w : Point n a.len × StratumRep X (Fin.last k).succ}
    (hw : w ∈ identifiedReps σ ω β k) (e : Excision.collarPoint k p.1 = w.1) :
    p.1 ∈ (identifiedFamily hk hσ hω hX hL).family.part β := by
  have hp := isIdentifiedValue_value hk hσ hω hX hL p
  obtain ⟨β', w', hw', e', ⟨w₀, hw₀, hz⟩, -⟩ := hp.exists_collar hω hc
  obtain rfl := hσ.eq_of_fst_eq hk hw hw' (e.symm.trans e')
  exact ⟨_, hp.1, Or.inr ⟨w₀, (show w₀ = w' from hw₀) ▸ hw', hz⟩⟩

/-- **The product over a point of the collar.** -/
theorem exists_product_identifiedFamily (p : (identifiedFamily hk hσ hω hX hL).family.total)
    (hc : codim (value (identifiedFamily hk hσ hω hX hL) p).1 ≤ k) :
    ∃ r : StratumRep X (Fin.last k).succ, IsCollarRep r ∧ IsWalls (Fin.last k) r ∧
      (∀ q : (identifiedFamily hk hσ hω hX hL).family.total,
        Excision.collarPoint k q.1 = Excision.collarPoint k p.1 →
        codim (value (identifiedFamily hk hσ hω hX hL) q).1 ≤ k →
          foldedPoint q.1 (value (identifiedFamily hk hσ hω hX hL) q).1 ∈
              productSet (Fin.last k) {(Excision.collarPoint k p.1, r)} ∧
            (value (identifiedFamily hk hσ hω hX hL) q).2.get = some (Quotient.mk _ r)) ∧
      ∀ z ∈ productSet (Fin.last k) {(Excision.collarPoint k p.1, r)},
        ∃ q : (identifiedFamily hk hσ hω hX hL).family.total,
        Excision.collarPoint k q.1 = Excision.collarPoint k p.1 ∧
          foldedPoint q.1 (value (identifiedFamily hk hσ hω hX hL) q).1 = z := by
  have hval := isIdentifiedValue_value hk hσ hω hX hL
  obtain ⟨β, ⟨w₁, r⟩, hw, e, -, -⟩ := (hval p).exists_collar hω hc
  obtain rfl : Excision.collarPoint k p.1 = w₁ := e
  have hrep := hω.isCollarRep hk (hσ β) hw
  have hwalls := hω.walls β k _ hw
  refine ⟨r, hrep, hwalls, fun q hq hcq ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨β', ⟨w₂, r'⟩, hw', e', hz, hget⟩ := (hval q).exists_collar hω hcq
    obtain rfl : Excision.collarPoint k q.1 = w₂ := e'
    obtain rfl := hσ.eq_of_fst_eq hk hw hw' hq.symm
    obtain ⟨g, hg⟩ := hω.exists_smul_eq hk hσ hw hw' hq.symm
    obtain rfl : g • r = r' := hg
    have hcls : (Quotient.mk _ (g • r) : Structured.Excision.StratumValue X (Fin.last k).succ) =
        Quotient.mk _ r := Quotient.sound ⟨g, rfl⟩
    refine ⟨?_, hget.trans (congrArg some hcls)⟩
    rw [productSet_smul, hq] at hz
    exact hz
  · obtain ⟨w₀, hw₀, hz'⟩ := id hz
    have hzI : z ∈ identifiedStrata σ ω β :=
      Or.inr ⟨w₀, (show w₀ = (Excision.collarPoint k p.1, r) from hw₀) ▸ hw, hz'⟩
    obtain ⟨q, -, he⟩ := exists_foldedPoint_eq hk hσ hω hX hL hzI
    exact ⟨q, collarPoint_eq_of_product hω hw (he ▸ hz), he⟩

/-- **The class near the wall.** -/
theorem exists_wall_identifiedFamily {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p q : (identifiedFamily hk hσ hω hX hL).family.total, timeParam p.1 ∈ O →
      codim (value (identifiedFamily hk hσ hω hX hL) p).1 ≤ k → |coordPart n p.1.1.1 0| < c →
        Excision.collarPoint k q.1 = wallPoint k p.1 →
          ∀ r : StratumRep X (Fin.last k).succ,
            (value (identifiedFamily hk hσ hω hX hL) q).1 = mkValue (Fin.last k).succ r →
              (value (identifiedFamily hk hσ hω hX hL) p).2.get =
                some (Quotient.mk _ (r.addRadial (k + 1))) := by
  have hval := isIdentifiedValue_value hk hσ hω hX hL
  choose O hO hqO c hc hlift using fun β ↦ exists_wall_of_mem_liftStrata hk hσ (β := β) hq₀
  obtain ⟨O', hO', hqO', c', hc', hconst⟩ := hω.const q₀ hq₀
  refine ⟨(⋂ β, O β) ∩ O', (isOpen_iInter_of_finite hO).inter hO',
    ⟨mem_iInter.2 hqO, hqO'⟩, Finset.univ.inf' Finset.univ_nonempty
      (fun o : Option (Fin m) ↦ o.elim c' c), ?_, fun p q hpO hcp hlt hwall r hr ↦ ?_⟩
  · exact (Finset.lt_inf'_iff _).2 fun o _ ↦ by cases o; exacts [hc', hc _]
  obtain ⟨β, w, hw, e, -, hget⟩ := (hval p).exists_collar hω hcp
  obtain ⟨zS, hS, hcS, h₁, hrep⟩ := exists_lift_of_mem_identifiedReps hw
  have htp : timeParam zS.1 = timeParam p.1 := by
    have h := congrArg timeParam (e.trans h₁)
    exact h.symm
  have hrad : zS.1.1.1 0 = |coordPart n p.1.1.1 0| := by
    have h := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) (e.trans h₁)) 0
    change (collarCoords k).indicator (Excision.fold 1 (coordPart n p.1.1.1)) 0 =
      collarMove k zS.1.1.1 0 at h
    rw [indicator_of_mem (show (0 : ℕ) ∈ collarCoords k from mem_insert 0 _),
      Excision.collarMove_apply_zero] at h
    exact h.symm.trans (if_pos Nat.one_pos)
  have hle : ∀ o : Option (Fin m), Finset.univ.inf' Finset.univ_nonempty
      (fun o : Option (Fin m) ↦ o.elim c' c) ≤ o.elim c' c :=
    fun o ↦ Finset.inf'_le _ (Finset.mem_univ o)
  obtain ⟨zW, hW, hcW, hu, h0, r₀, hr₀, -, htW, hpos, hf⟩ := hlift β zS hS hcS
    (htp ▸ mem_iInter.1 hpO.1 β) (hrad ▸ hlt.trans_le (hle (some β)))
  -- the radial coordinate
  have hr₀eq : r₀ = zS.1.1.1 0 := by
    have h := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) hpos) 0
    simpa [Excision.collarMove_apply_zero, h0] using h.symm
  -- the identified representative on the wall
  have hWrep := mem_identifiedReps_of_mem_liftStrata (ω := ω) hW hcW
  have hfW : ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) → zW.2.1.2 d = 0 := fun d hd ↦
    (((hσ β).frame_mem_liftStrata hk hW hcW).2 d).2 hd
  have hωeq : ω ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) zS.2.2 =
      ω ((collarMove k zW.1.1.1, zW.1.1.2), zW.1.2) zW.2.2 := by
    rw [hpos, ← hu]
    refine hconst β (((collarMove k zW.1.1.1, zW.1.1.2), zW.1.2),
      (moveFrame k zW.2.1.2, zW.2.2)) ⟨zW, hW, hcW, rfl, rfl⟩ ?_ r₀ hr₀ ?_
    · show timeParam zW.1 ∈ O'
      rw [htW, htp]
      exact hpO.2
    · rw [hr₀eq, hrad]
      exact hlt.trans_le (hle none)
  -- the value at the point of the wall
  have hcq : codim (value (identifiedFamily hk hσ hω hX hL) q).1 = k + 1 := by
    rw [hr]
    rfl
  obtain ⟨β', ⟨w', r'⟩, hw', eq', -, hv', -⟩ := (hval q).exists_top hk hσ hcq
  have hwW : w' = ((collarMove k zW.1.1.1, zW.1.1.2), zW.1.2) := by
    change Excision.collarPoint k q.1 = w' at eq'
    rw [← eq', hwall]
    show (((Function.update (Excision.collarPoint k p.1).1.1 0 0, p.1.1.2), p.1.2) :
      Point n a.len) = _
    rw [e, h₁]
    show (((Function.update (collarMove k zS.1.1.1) 0 0, p.1.1.2), p.1.2) : Point n a.len) = _
    simp only [Prod.ext_iff] at hpos
    refine Prod.ext (Prod.ext ?_ ((Prod.ext_iff.1 htp).1.symm.trans hpos.1.2))
      ((Prod.ext_iff.1 htp).2.symm.trans hpos.2)
    show Function.update (collarMove k zS.1.1.1) 0 0 = collarMove k zW.1.1.1
    rw [hpos.1.1]
    funext d
    rcases eq_or_ne d 0 with rfl | hd
    · rw [Function.update_self, Excision.collarMove_apply_zero, h0]
    · rw [Function.update_of_ne hd, Pi.add_apply, Pi.single_eq_of_ne hd, zero_add]
  subst hwW
  obtain rfl := hσ.eq_of_fst_eq hk hWrep hw' rfl
  obtain ⟨g, hg⟩ := hω.exists_smul_eq hk hσ hWrep hw' rfl
  obtain ⟨g', hg'⟩ := mkValue_eq_iff.1 (hv'.symm.trans hr)
  refine hget.trans (congrArg some ?_)
  refine Eq.trans (congrArg (Quotient.mk _) ?_) (Quotient.sound
    ⟨g⁻¹ * g', (congrArg ((g⁻¹ * g') • ·) rfl).trans (?_ :
      (g⁻¹ * g') • r.addRadial (k + 1) = (g⁻¹ • r').addRadial (k + 1))⟩)
  · change _ • _ = r' at hg
    rw [← hg, inv_smul_smul, hrep]
    refine Structured.Excision.Rep.ext hu.symm ?_ hωeq
    show moveFrame k zS.2.1.2 = Structured.Excision.withRadial (k + 1) (k + 1)
      (moveFrame k zW.2.1.2)
    rw [hf, moveFrame_coneFrame_eq_withRadial hfW]
  · rw [← Structured.Excision.Rep.addRadial_smul, mul_smul, hg']

/-- **The family given by an identification is a collar family.** -/
theorem isCollarFamily_identifiedFamily : IsCollarFamily (identifiedFamily hk hσ hω hX hL) where
  product p hc _ := by
    obtain ⟨r, h₁, h₂, h₃, h₄⟩ := exists_product_identifiedFamily hk hσ hω hX hL p hc
    exact ⟨r, h₁, h₂, fun q hq hcq ↦ ⟨(h₃ q hq hcq).1, fun _ ↦ (h₃ q hq hcq).2⟩, h₄⟩
  part p q hcp hcq _ he β hβ := by
    obtain ⟨β', w, hw, e, -, -⟩ :=
      (isIdentifiedValue_value hk hσ hω hX hL p).exists_collar hω hcp
    have hp := mem_part_of_collarPoint_eq hk hσ hω hX hL hcp hw e
    by_cases hne : β = β'
    · exact hne ▸ mem_part_of_collarPoint_eq hk hσ hω hX hL hcq hw (he.trans e)
    · exact absurd hp (Set.disjoint_left.1 ((identifiedFamily hk hσ hω hX hL).family.disjoint hne)
        hβ)
  wall _ hq₀ := exists_wall_identifiedFamily hk hσ hω hX hL hq₀
  off p hp := by
    rcases hp with hp | hp
    · have hp' : k < codim (value (identifiedFamily hk hσ hω hX hL) p).1 := hp
      have : codim (value (identifiedFamily hk hσ hω hX hL) p).1 ≤ k + 1 :=
        Nat.lt_succ_iff.1 (value (identifiedFamily hk hσ hω hX hL) p).1.1.isLt
      obtain ⟨-, -, -, -, -, -, hget⟩ :=
        (isIdentifiedValue_value hk hσ hω hX hL p).exists_top hk hσ (by omega)
      exact hget
    · exact absurd (mem_univ _) hp
  continuous_class :=
    IsIdentifiedValue.continuous_get
      (F := fun p : (identifiedFamily hk hσ hω hX hL).family.total ↦
        value (identifiedFamily hk hσ hω hX hL) p)
      hk hσ hω (isIdentifiedValue_value hk hσ hω hX hL)
  regular_walls j := by
    refine IsRegularWalls.comap (hω.regular j) (continuous_collarPointBelow k)
      fun x ⟨h, r, hget, hf, hx⟩ ↦ ?_
    obtain ⟨β, hr⟩ := exists_mem_identifiedReps_of_get hk hσ hω hX hL hget
    exact ⟨β, k, _, hr, rfl, hf, hx⟩
  translated i q₀ hq₀ := by
    obtain ⟨O, hO, hqO, c, hc, ht⟩ := hω.translated i q₀ hq₀
    refine ⟨O, hO, hqO, c, hc, fun p hpO r hget ↦ ?_⟩
    obtain ⟨β, hr⟩ := exists_mem_identifiedReps_of_get hk hσ hω hX hL hget
    exact ht β k _ hr hpO

end CobordismSingularities.Collar
