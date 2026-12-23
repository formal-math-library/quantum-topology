import Canon.FurtherNotions.AffineHilbertRep
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.CellForm

/-!
# Positive forms on the modules of the annular category

The lowest weight modules over the annular category map to the cell modules: that of `(k, z ^ 2)`
to `W_{2k,z}`, if `z ^ 2` is a `k`-th root of unity, and those of lowest weight zero to `W_{0,z}`,
where two curves around the hole are worth `(z + z⁻¹) ^ 2`. A positive form on the cell modules
gives one on the lowest weight module.

## Main results

* `FurtherNotions.carriesPositiveForm_of_cellForm`.
-/

namespace FurtherNotions

open AnnularTL

variable {δ : ℝ} {z : ℂˣ} {b x : ShadedObj}

/-- The class of a shaded diagram in the cell modules. -/
noncomputable def cellClass (z : ℂˣ) (D : ShadedDiagram b x) : CellModule b.size z x.size :=
  CellModule.value z D.1

/-- The classes of combinations of shaded diagrams in the cell modules. -/
noncomputable def shadedValue (z : ℂˣ) (b x : ShadedObj) :
    (ShadedDiagram b x →₀ ℂ) →ₗ[ℂ] CellModule b.size z x.size :=
  Finsupp.linearCombination ℂ (cellClass z)

/-- The value of one diagram. -/
theorem shadedValue_single (D : ShadedDiagram b x) :
    shadedValue z b x (Finsupp.single D 1) = cellClass z D :=
  (Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _)

/-- A relation between two diagrams. -/
theorem shadedValue_sub {D D' : ShadedDiagram b x} {c : ℂ}
    (h : cellClass z D' = c • cellClass z D) :
    shadedValue z b x (Finsupp.single D' 1 - c • Finsupp.single D 1) = 0 := by
  rw [map_sub, map_smul, shadedValue_single, shadedValue_single, h, sub_self]

/-- The relations of the lowest weight module of `(k, z ^ 2)` hold in the cell modules. -/
theorem relations_rotation_le_ker (k : ℕ+) (hz : ((z : ℂ) ^ 2) ^ (k : ℕ) = 1) (x : ShadedObj) :
    (Invariant.rotation k ((z : ℂ) ^ 2)).relations x ≤ (shadedValue z (.marked k) x).ker := by
  have ht : 0 < (ShadedObj.marked k).size := Nat.mul_pos two_pos k.pos
  refine Submodule.span_le.2 ?_
  rintro _ (⟨D, D', ⟨c, hc⟩, rfl⟩ | ⟨D, hD, rfl⟩ | ⟨D, D', hD, rfl⟩)
  · have h1 : ((z ^ (c * ((2 * (k : ℕ) : ℕ) : ℤ)) : ℂˣ) : ℂ) = 1 := by
      rw [Units.val_zpow_eq_zpow_val, mul_comm, zpow_mul, zpow_natCast, pow_mul, hz, one_zpow]
    have h := shadedValue_sub (z := z) (b := .marked k) (D := D) (D' := D') (c := 1)
      ((congrArg (CellModule.value z) hc.symm).trans
        ((CellForm.value_shiftInner_zpow ht D.1 _).trans (congrArg (· • cellClass z D) h1)))
    rw [one_smul] at h
    exact h
  · exact (shadedValue_single D).trans (dif_neg hD.ne)
  · exact shadedValue_sub ((congrArg (CellModule.value z)
      (hD.trans (Diagram.comp_rotation D.1 2).1)).trans
        ((CellForm.value_shiftInner_zpow ht D.1 2).trans
          (congrArg (· • cellClass z D) (Units.val_pow_eq_pow_val z 2))))

/-- Closed curves around the hole in a diagram whose inner circle has no points. -/
theorem value_of_arc_eq {n : ℕ} {D D' : Diagram 0 n} {e : ℕ} (ha : D'.arc = D.arc)
    (hl : D'.loops = e + D.loops) :
    CellModule.value z D' = ((z : ℂ) + (z⁻¹ : ℂˣ)) ^ e • CellModule.value z D := by
  have ht : ∀ D : Diagram 0 n, D.throughCount = 0 := fun D =>
    (Diagram.throughCount_eq_iff _).2 fun x => x.2.elim0
  have h : D'.deleteLoops = D.deleteLoops := Diagram.ext ha rfl
  rw [CellModule.value, dif_pos (ht _), CellModule.value, dif_pos (ht _), smul_smul, ← pow_add, hl]
  exact congrArg (_ • CellModule.classOf z ·) (CellDiagram.ext h)

/-- Whole turns of an inner circle without points do nothing. -/
theorem twist_of_empty {n : ℕ} (c : ℤ) (D : Diagram 0 n) : D.twist c = D := by
  rw [Diagram.twist, Nat.cast_zero, mul_zero, Diagram.shiftInner_zero]

/-- The relations of the lowest weight module with double loop `t` hold in the cell modules
`W_{0,z}` with `(z + z⁻¹) ^ 2 = t`. -/
theorem relations_loop_le_ker {t : ℝ} (hz : ((z : ℂ) + (z⁻¹ : ℂˣ)) ^ 2 = t) (x : ShadedObj) :
    (Invariant.loop t).relations x ≤ (shadedValue z (.empty false) x).ker := by
  refine Submodule.span_le.2 ?_
  rintro _ (⟨D, D', ⟨c, hc⟩, rfl⟩ | ⟨D, D', hD, rfl⟩)
  · have h := shadedValue_sub (z := z) (b := .empty false) (D := D) (D' := D') (c := 1) (by
      rw [one_smul]
      exact congrArg (CellModule.value z) (hc.symm.trans (twist_of_empty c D.1)))
    rw [one_smul] at h
    exact h
  · have h := Diagram.comp_concentric D.1 2
    rw [← hz]
    exact shadedValue_sub (value_of_arc_eq (e := 2) ((congrArg Diagram.arc hD).trans h.1)
      ((congrArg Diagram.loops hD).trans h.2.1))

/-- The relations of the two lowest weight modules with double loop zero hold in the cell modules
`W_{0,z}` with `z + z⁻¹ = 0`. -/
theorem relations_shading_le_ker (s : Bool) (hz : (z : ℂ) + (z⁻¹ : ℂˣ) = 0) (x : ShadedObj) :
    (Invariant.shading s).relations x ≤ (shadedValue z (.empty s) x).ker := by
  refine Submodule.span_le.2 ?_
  rintro _ (⟨D, D', ⟨c, hc⟩, rfl⟩ | ⟨D, hD, rfl⟩)
  · have h := shadedValue_sub (z := z) (b := .empty s) (D := D) (D' := D') (c := 1) (by
      rw [one_smul]
      exact congrArg (CellModule.value z) (hc.symm.trans (twist_of_empty c D.1)))
    rw [one_smul] at h
    exact h
  · have h : CellModule.value z D.1 = ((z : ℂ) + (z⁻¹ : ℂˣ)) ^ D.1.loops •
        CellModule.value z D.1.deleteLoops := value_of_arc_eq (n := x.size) rfl (add_zero _).symm
    rw [hz, zero_pow hD, zero_smul] at h
    exact (shadedValue_single D).trans h

/-- The map from a lowest weight module to the cell modules. -/
noncomputable def toCell (inv : Invariant)
    (h : ∀ x, inv.relations x ≤ (shadedValue z inv.base x).ker) (x : ShadedObj) :
    inv.LowestWeightModule x →ₗ[ℂ] CellModule inv.base.size z x.size :=
  (inv.relations x).liftQ (shadedValue z inv.base x) (h x)

/-- If the relations of a lowest weight module hold in the cell modules, a positive form on the
cell modules gives one on it. -/
theorem carriesPositiveForm_of_cellForm (inv : Invariant)
    (hz : ∀ x, inv.relations x ≤ (shadedValue z inv.base x).ker)
    (h : CarriesPositiveCellForm inv.base.size z δ) : inv.CarriesPositiveForm δ := by
  obtain ⟨B, hB, hpos, h1⟩ := h
  have hval : ∀ {x : ShadedObj} (D D' : ShadedDiagram inv.base x),
      ((B x.size).comp (toCell inv hz x)).compl₂ (toCell inv hz x) (inv.classOf D)
        (inv.classOf D') = B x.size (cellClass z D) (cellClass z D') := fun {x} D D' =>
    congrArg₂ (fun v w => B x.size v w) (shadedValue_single D) (shadedValue_single D')
  refine ⟨fun x => ((B x.size).comp (toCell inv hz x)).compl₂ (toCell inv hz x), ?_,
    fun x v => hpos _ _, (hval _ _).trans h1⟩
  intro x y T D D' TD T'D' hTD hT'D'
  have h := hB x.size y.size T.1 (cellClass z D) (cellClass z D')
  have h2 : CellModule.act δ z T.1 (cellClass z D) =
      (δ : ℂ) ^ T.1.circles D.1 • cellClass z TD :=
    (CellModule.act_value δ z T.1 D.1).trans (congrArg (_ • CellModule.value z ·) hTD.symm)
  have h3 : CellModule.act δ z T.1.adjoint (cellClass z D') =
      (δ : ℂ) ^ T.1.adjoint.circles D'.1 • cellClass z T'D' :=
    (CellModule.act_value δ z _ D'.1).trans (congrArg (_ • CellModule.value z ·) hT'D'.symm)
  rw [h2, h3, map_smulₛₗ, LinearMap.smul_apply, map_smul, map_pow, Complex.conj_ofReal] at h
  exact (congrArg _ (hval _ _)).trans (h.trans (congrArg _ (hval _ _)).symm)

end FurtherNotions
