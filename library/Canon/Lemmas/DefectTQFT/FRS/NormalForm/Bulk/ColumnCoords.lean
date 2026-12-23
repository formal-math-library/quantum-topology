/-
Vertical ribbons in level coordinates over a frame.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LevelChart
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LevelRegion

/-!
# Columns in coordinates

In level coordinates over a frame a vertical ribbon is a pair of functions, the place on the
segment and the level; that it does not wind is a condition on the coordinates of its framings.

## Main definitions and results

* `DefectTQFT.FRS.IsColumnCoords`: the coordinates of a column.
* `DefectTQFT.FRS.IsPlainColumn.exists_coords`, `DefectTQFT.FRS.IsColumnCoords.isPlainColumn`:
  a column has them, and they make a column.
-/

open CategoryTheory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The point of the segment of a column with second coordinate `g`. -/
def columnPoint (above : Bool) (g : ℝ) : ℝ × ℝ :=
  (columnSlot above * g, g)

/-- The slots lie in `[0, 3]`. -/
theorem columnSlot_mem (above : Bool) : columnSlot above ∈ Icc (0 : ℝ) 3 := by
  cases above <;> norm_num [columnSlot]

/-- The segment lies inside the rectangle of a frame. -/
theorem columnPoint_mem (above : Bool) {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) :
    columnPoint above g ∈ frameRect := by
  obtain ⟨h1, h2⟩ := columnSlot_mem above
  exact ⟨⟨by dsimp [columnPoint]; nlinarith [hg.1, hg.2],
    by dsimp [columnPoint]; nlinarith [hg.1, hg.2]⟩, by dsimp [columnPoint]; linarith [hg.1],
    by dsimp [columnPoint]; linarith [hg.2]⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  {D : Double X} {K : Set X.carrier} {m : ℝ}
  {Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}
  {F : BulkFrame X b} {above : Bool} {f : ℝ → X.carrier × ℝ}
  {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}

omit [RightRigidCategory C] in
/-- The velocity of a curve given in the chart. -/
theorem curveVelocity_levelChart {ζ : ℝ → (ℝ × ℝ) × ℝ} {ζ' : (ℝ × ℝ) × ℝ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hζ : HasDerivWithinAt ζ ζ' (Icc 0 1) s) (hd : (ζ s).1 ∈ F.dom)
    (e : f =ᶠ[𝓝[Icc (0 : ℝ) 1] s] fun t => levelChart F Φ (ζ t)) :
    curveVelocity f s = levelDiff F Φ (ζ s) ζ' := by
  have h1 := (((contMDiffAt_levelChart (Φ := Φ) F hd).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt s
      hζ.hasFDerivWithinAt.hasMFDerivWithinAt).congr_of_eventuallyEq (f₁ := f) e
        (e.self_of_nhdsWithin hs)
  refine (congrArg (fun T => T (1 : ℝ)) (h1.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs)))).trans ?_
  exact congrArg (levelDiff F Φ (ζ s)) (_root_.one_smul ℝ ζ')

/-- The functions `g` and `τ` are the place and the level of a column which does not wind. -/
structure IsColumnCoords (F : BulkFrame X b)
    (Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ))
    (above : Bool) (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (g τ : ℝ → ℝ) : Prop where
  place_smooth : ContDiffOn ℝ ∞ g (Icc 0 1)
  level_smooth : ContDiffOn ℝ ∞ τ (Icc 0 1)
  mono : MonotoneOn g (Icc 0 1)
  zero : g 0 = 0
  one : g 1 = 1
  level_zero : τ 0 = columnSide above
  eq : ∀ s ∈ Icc (0 : ℝ) 1, f s = levelChart F Φ (columnPoint above (g s), τ s)
  side : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < columnSide above * τ s ∧ |τ s| < 1
  frame : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ α β p : ℝ,
    ν s = levelDiff F Φ (columnPoint above (g s), τ s) ((α, β), p) →
      (g s = 0 → 0 < columnSide above * α) ∧
      (g s ≠ 0 → 0 ≤ columnSide above * (α - columnSlot above * β) ∧
        (α = columnSlot above * β →
          0 < derivWithin g (Icc 0 1) s * p - β * derivWithin τ (Icc 0 1) s))

variable {g τ : ℝ → ℝ}

omit [RightRigidCategory C] in
/-- The places are in `[0, 1]`. -/
theorem IsColumnCoords.mem_Icc (hc : IsColumnCoords F Φ above f ν g τ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : g s ∈ Icc (0 : ℝ) 1 :=
  ⟨hc.zero ▸ hc.mono (left_mem_Icc.2 zero_le_one) hs hs.1,
    hc.one ▸ hc.mono hs (right_mem_Icc.2 zero_le_one) hs.2⟩

omit [RightRigidCategory C] in
/-- The points are in the domain. -/
theorem IsColumnCoords.mem_dom (hc : IsColumnCoords F Φ above f ν g τ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : columnPoint above (g s) ∈ F.dom :=
  F.rect_subset (columnPoint_mem above (hc.mem_Icc hs))

omit [RightRigidCategory C] in
/-- The velocities in coordinates. -/
theorem IsColumnCoords.velocity (hc : IsColumnCoords F Φ above f ν g τ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity f s = levelDiff F Φ (columnPoint above (g s), τ s)
      (columnPoint above (derivWithin g (Icc 0 1) s), derivWithin τ (Icc 0 1) s) := by
  have hg := ((hc.place_smooth.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have ht := ((hc.level_smooth.differentiableOn (by simp)) s hs).hasDerivWithinAt
  exact curveVelocity_levelChart hs (((hg.const_mul (columnSlot above)).prodMk hg).prodMk ht)
    (hc.mem_dom hs) (eventually_of_mem self_mem_nhdsWithin hc.eq)

omit [RightRigidCategory C] in
/-- The determinant of framing and velocity along the segment, in coordinates. -/
theorem levelDiff_det {h : X.carrier → ℝ} (hΦ : IsLevelCoord h K m Φ) {z : (ℝ × ℝ) × ℝ}
    (hz : z.1 ∈ F.dom) :
    ∃ P > (0 : ℝ), ∀ β γ p q : ℝ,
      γ * (levelDiff F Φ z (columnPoint above β, p)).2 -
        β * (levelDiff F Φ z (columnPoint above γ, q)).2 = P * (γ * p - β * q) := by
  obtain ⟨P, hP, hv⟩ := hΦ.levelDiff_vertical hz
  refine ⟨P, hP, fun β γ p q => ?_⟩
  have h1 := congrArg (fun T => T.2) (hv (γ * p - β * q))
  have e : ((0, γ * p - β * q) : (ℝ × ℝ) × ℝ) =
      γ • (columnPoint above β, p) - β • (columnPoint above γ, q) := by
    simp only [columnPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | ring | trivial
  rw [e, map_sub, map_smul, map_smul, mul_comm _ P] at h1
  exact h1

omit [RightRigidCategory C] in
/-- **A column has coordinates.** -/
theorem IsPlainColumn.exists_coords (h : IsPlainColumn D.height F above f ν)
    (hΦ : IsLevelCoord D.height K m Φ) (hK : F '' frameRect ⊆ K)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1)) :
    ∃ g τ : ℝ → ℝ, IsColumnCoords F Φ above f ν g τ := by
  obtain ⟨g, hmono, h0, h1, hp, hframe⟩ := h.profile
  set τ : ℝ → ℝ := fun s => (Φ.symm (f s)).2
  have hgI : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨h0 ▸ hmono (left_mem_Icc.2 zero_le_one) hs hs.1,
      h1 ▸ hmono hs (right_mem_Icc.2 zero_le_one) hs.2⟩
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, columnPoint above (g s) ∈ F.dom := fun s hs =>
    F.rect_subset (columnPoint_mem above (hgI s hs))
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, f s = levelChart F Φ (columnPoint above (g s), τ s) := by
    intro s hs
    show f s = Φ (F (columnSlot above * g s, g s), (Φ.symm (f s)).2)
    rw [← hp s hs]
    have hf1 : (Φ.symm (f s)).1 = (f s).1 := by
      conv_rhs => rw [← Φ.apply_symm_apply (f s), hΦ.fst]
    rw [← hf1]
    exact (Φ.apply_symm_apply (f s)).symm
  obtain ⟨ζ, -, hζ, hζl, -⟩ := hΦ.exists_chartInverse F
  have hζf : ContDiffOn ℝ ∞ (fun s => ζ (f s)) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (hζ.comp hf fun s hs => ⟨_, ⟨hy s hs, trivial⟩, (heq s hs).symm⟩)
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, ζ (f s) = (columnPoint above (g s), τ s) := fun s hs => by
    rw [heq s hs, hζl _ (hy s hs)]
  have hgs : ContDiffOn ℝ ∞ g (Icc 0 1) :=
    (hζf.fst.snd).congr fun s hs => (congrArg (fun z => z.1.2) (hval s hs)).symm
  have hτs : ContDiffOn ℝ ∞ τ (Icc 0 1) :=
    hζf.snd.congr fun s hs => (congrArg Prod.snd (hval s hs)).symm
  have hKs : ∀ s ∈ Icc (0 : ℝ) 1, (Φ.symm (f s)).1 ∈ K := fun s hs => by
    have : (Φ.symm (f s)).1 = F (columnPoint above (g s)) := by
      rw [heq s hs]; exact congrArg Prod.fst (Φ.symm_apply_apply _)
    rw [this]
    exact hK ⟨_, columnPoint_mem above (hgI s hs), rfl⟩
  have hpair : ∀ s, Φ ((Φ.symm (f s)).1, τ s) = f s := fun s => Φ.apply_symm_apply (f s)
  refine ⟨g, τ, hgs, hτs, hmono, h0, h1, ?_, heq, fun s hs => ?_, fun s hs α β p hν => ?_⟩
  · have hm := hΦ.mono ((Φ.symm (f 0)).1)
    have hsig := abs_columnSide above
    refine hm.injective ?_
    show (Φ ((Φ.symm (f 0)).1, τ 0)).2 = _
    have hx : (Φ.symm (f 0)).1 = X.bulkPt b := by
      conv_lhs => rw [heq 0 (left_mem_Icc.2 zero_le_one)]
      rw [show levelChart F Φ (columnPoint above (g 0), τ 0) = Φ (F (columnPoint above (g 0)), τ 0)
        from rfl, Φ.symm_apply_apply, h0]
      simp [columnPoint, F.map_zero]
    rw [hpair, hx, h.start]
    show columnSide above * Real.sqrt (D.height (X.bulkPt b)) =
      (Φ (X.bulkPt b, columnSide above)).2
    have hxK := hKs 0 (left_mem_Icc.2 zero_le_one)
    rw [hx] at hxK
    cases above
    · simp [columnSide, hΦ.neg_one _ hxK]
    · simp [columnSide, hΦ.one _ hxK]
  · obtain ⟨hside, hreg⟩ := h.side s hs
    have hsI := Ioo_subset_Icc_self hs
    refine ⟨?_, ?_⟩
    · have hm := hΦ.mono ((Φ.symm (f s)).1)
      have hz : (Φ ((Φ.symm (f s)).1, (0 : ℝ))).2 = 0 := by
        rw [hΦ.slice _ (by simp)]; simp
      rw [← congrArg Prod.snd (hpair s)] at hside
      have hpos : 0 < (Φ ((Φ.symm (f s)).1, τ s)).2 ↔ 0 < τ s := by
        conv_lhs => rw [← hz]
        exact hm.lt_iff_lt
      have hneg : (Φ ((Φ.symm (f s)).1, τ s)).2 < 0 ↔ τ s < 0 := by
        conv_lhs => rw [← hz]
        exact hm.lt_iff_lt
      cases above
      · simp only [columnSide, Bool.false_eq_true, if_false, neg_one_mul, neg_pos] at hside ⊢
        exact hneg.1 hside
      · simp only [columnSide, if_true, _root_.one_mul] at hside ⊢
        exact hpos.1 hside
    · have hr := hΦ.region (hKs s hsI) (τ s)
      rw [hpair] at hr
      exact lt_of_le_of_ne (hr.1.1 hreg.le) fun e => hreg.ne (hr.2.2 e)
  · have hsI := Ioo_subset_Icc_self hs
    obtain ⟨α', β', γ, hν1, hv1, hzero, hne⟩ := hframe s hs
    have hd := F.bijective_diff (hy s hsI)
    have e1 : ((α, β) : ℝ × ℝ) = (α', β') := hd.1 (by
      rw [← hΦ.levelDiff_fst (z := (columnPoint above (g s), τ s)) (hy s hsI) ((α, β), p), ← hν]
      exact hν1)
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e1
    refine ⟨hzero, fun hg => ⟨(hne hg).1, fun hαβ => ?_⟩⟩
    have hdet := (hne hg).2 hαβ
    have hgd := ((hgs.differentiableOn (by simp)) s hsI).hasDerivWithinAt
    have htd := ((hτs.differentiableOn (by simp)) s hsI).hasDerivWithinAt
    have hvel := curveVelocity_levelChart (F := F) (Φ := Φ) (f := f) hsI
      (((hgd.const_mul (columnSlot above)).prodMk hgd).prodMk htd) (hy s hsI)
      (eventually_of_mem self_mem_nhdsWithin heq)
    have e2 : γ = derivWithin g (Icc 0 1) s := by
      have := hd.1 ((((hΦ.levelDiff_fst (hy s hsI) _).symm.trans
        (congrArg Prod.fst hvel.symm)).trans
        hv1).trans (map_smul (F.diff _) γ (columnSlot above, 1)).symm)
      simpa using (congrArg Prod.snd this).symm
    rw [hν, hvel, hαβ, e2] at hdet
    obtain ⟨P, hP, hPd⟩ := levelDiff_det (above := above) hΦ (z := (columnPoint above (g s), τ s))
      (hy s hsI)
    rw [show ((columnSlot above * β, β) : ℝ × ℝ) = columnPoint above β from rfl] at hdet
    exact pos_of_mul_pos_right (hdet.trans_eq (hPd _ _ _ _)) hP.le

omit [RightRigidCategory C] in
/-- **Coordinates make a column.** -/
theorem IsColumnCoords.isPlainColumn (hc : IsColumnCoords F Φ above f ν g τ)
    (hΦ : IsLevelCoord D.height K m Φ) (hK : F '' frameRect ⊆ K) :
    IsPlainColumn D.height F above f ν := by
  have hKs : ∀ s ∈ Icc (0 : ℝ) 1, F (columnPoint above (g s)) ∈ K := fun s hs =>
    hK ⟨_, columnPoint_mem above (hc.mem_Icc hs), rfl⟩
  have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
  refine ⟨?_, fun s hs => ?_, g, hc.mono, hc.zero, hc.one, fun s hs => ?_, fun s hs => ?_⟩
  · have hp : F (columnPoint above (g 0)) = X.bulkPt b := by
      rw [hc.zero]
      simp [columnPoint, F.map_zero]
    rw [hc.eq 0 h0]
    refine Prod.ext ((hΦ.fst _).trans hp) ?_
    show (Φ (F (columnPoint above (g 0)), τ 0)).2 = _
    rw [hc.level_zero]
    have hxK := hKs 0 h0
    rw [hp] at hxK ⊢
    cases above
    · simp [columnSide, hΦ.neg_one _ hxK]
    · simp [columnSide, hΦ.one _ hxK]
  · have hsI := Ioo_subset_Icc_self hs
    obtain ⟨hside, habs⟩ := hc.side s hs
    rw [hc.eq s hsI]
    show 0 < columnSide above * (Φ (F (columnPoint above (g s)), τ s)).2 ∧
      (Φ (F (columnPoint above (g s)), τ s)).2 ^ 2 <
        D.height (Φ (F (columnPoint above (g s)), τ s)).1
    refine ⟨?_, ?_⟩
    · have hm := hΦ.mono (F (columnPoint above (g s)))
      have hz : (Φ (F (columnPoint above (g s)), (0 : ℝ))).2 = 0 := by
        rw [hΦ.slice _ (by simp)]; simp
      cases above
      · simp only [columnSide, Bool.false_eq_true, if_false, neg_one_mul, neg_pos] at hside ⊢
        exact (hm hside).trans_eq hz
      · simp only [columnSide, if_true, _root_.one_mul] at hside ⊢
        exact hz.symm.trans_lt (hm hside)
    · have hr := hΦ.region (hKs s hsI) (τ s)
      exact lt_of_le_of_ne (hr.1.2 habs.le) fun e => habs.ne (hr.2.1 e)
  · rw [hc.eq s hs]
    exact hΦ.fst _
  · have hsI := Ioo_subset_Icc_self hs
    set z : (ℝ × ℝ) × ℝ := (columnPoint above (g s), τ s)
    obtain ⟨⟨⟨α, β⟩, p⟩, hν⟩ :=
      ((levelDiff F Φ z).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod])).1 (hΦ.injective_levelDiff (hc.mem_dom hsI)) (ν s)
    have hν' : ν s = levelDiff F Φ z ((α, β), p) := hν.symm
    refine ⟨α, β, derivWithin g (Icc 0 1) s, ?_, ?_, (hc.frame s hs α β p hν').1,
      fun hg => ⟨((hc.frame s hs α β p hν').2 hg).1, fun hαβ => ?_⟩⟩
    · rw [hν', hΦ.levelDiff_fst (hc.mem_dom hsI)]; rfl
    · rw [hc.velocity hsI, hΦ.levelDiff_fst (hc.mem_dom hsI), ← map_smul]
      exact congrArg _ (Prod.ext (by simp [columnPoint, mul_comm]) (by simp [columnPoint]))
    · have hdet := ((hc.frame s hs α β p hν').2 hg).2 hαβ
      obtain ⟨P, hP, hPd⟩ := levelDiff_det (above := above) hΦ (z := z) (hc.mem_dom hsI)
      rw [hν', hc.velocity hsI, hαβ,
        show ((columnSlot above * β, β) : ℝ × ℝ) = columnPoint above β from rfl, hPd]
      exact mul_pos hP hdet

end DefectTQFT.FRS

end
