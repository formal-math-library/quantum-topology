/-
Prepared networks with standard columns.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.CubeFigure
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Recolumn
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.TargetColumn

/-!
# Standard columns

A carried prepared network whose vertical ribbons begin as the standard ones has the vectors of
one whose vertical ribbons are the standard ones: in the cube over the two columns of an insertion
both are the drawing of the field with columns which are deformed to the same target columns.

## Main results

* `DefectTQFT.FRS.Network.IsPrepared.exists_readInCube`: the reading in the cube.
* `DefectTQFT.FRS.exists_standardColumns`.
-/

open CategoryTheory Set
open RibbonGraphB (level)
open DGGPR.Spanning (columnSlab unsquash)
open DGGPR (DecoratedCobordism DecoratedSurface)
open scoped Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

namespace Network

section Reading

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  {D : Double X} {N : Network X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F : ∀ b, BulkFrame X b} {Λ κ m a s₀ s₁ : ℝ}

/-- An assembled network has both vertical ribbons at every insertion. -/
theorem IsPrepared.exists_isVertical (hN : N.IsPrepared D depth proj F) (b : X.Bulk)
    (above : Bool) : ∃ r, N.IsVertical b above r := by
  obtain ⟨c, hk, -⟩ := hN.assembled.2.1 b
  obtain ⟨ru, m, rv, t, hl, -⟩ := exists_fieldRibbons hk (hN.assembled.1 c)
  exact ⟨if above then ru else rv, c, hk, by cases above <;> simp [hl]⟩

/-- After the time `s₀` a column read in the cube lies in its slab. -/
theorem IsReadInCube.mem_slab {Q : ColumnCurves κ s₁} (hQ : N.IsReadInCube D Λ (F b) Q s₀)
    (h₁ : 0 ≤ s₁) {above : Bool} {r : Fin N.graph.ribbons} (hr : N.IsVertical b above r) {s : ℝ}
    (hs : s ∈ Ioc s₀ 1) : N.strand r s ∈ (F b).cubeChart D.height Λ κ '' columnSlab := by
  have h10 : 0 < 1 - s₀ := by linarith [hQ.time.2]
  set u := (s - s₀) / (1 - s₀)
  have hu : u ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hs.1]) h10, (div_le_one h10).2 (by linarith [hs.2])⟩
  have hsu : s₀ + (1 - s₀) * u = s := by rw [mul_div_cancel₀ _ h10.ne']; ring
  have hc := Q.curve_mem_openCube above h₁ hu
  refine ⟨Q.curve above u, ⟨⟨Ioo_subset_Icc_self hc.1.1, Ioo_subset_Icc_self hc.1.2⟩,
    by linarith [hc.2.1], by linarith [hc.2.2]⟩, ?_⟩
  show (F b).liftMap D.height Λ (cubeMap κ (Q.curve above u)) = _
  rw [Q.cubeMap_curve, ← (hQ.tail above r hr u (Ioc_subset_Icc_self hu)).1, hsu]

/-- **The vertical ribbons at `b` are read in the cube** when they begin as the standard ones and
are low afterwards. -/
theorem IsPrepared.exists_readInCube (hN : N.IsPrepared D depth proj F)
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D N M) (hm : 0 < m)
    (hmR : m ≤ Real.sqrt (D.height (X.bulkPt b))) (hΛ : 0 < Λ) (hs₁ : s₁ ∈ Ioc (0 : ℝ) (1 / 4))
    (hstart : ∀ above r, N.IsVertical b above r → ∀ s ∈ Icc 0 s₁,
      N.strand r s = (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s ∧
        N.framing r s = (F b).columnFraming a above s)
    (hlow : ∀ above r, N.IsVertical b above r → ∀ s ∈ Icc s₁ 1,
      |unsquash ((N.strand r s).2 / Real.sqrt (D.height (N.strand r s).1)) / Λ| ≤ 1 / 16)
    (hs₀ : s₀ ∈ Ioo 0 s₁)
    (hη₀ : startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s₀ = 1 / 4) :
    ∃ Q : ColumnCurves (frameAngle a) ((s₁ - s₀) / (1 - s₀)),
      N.IsReadInCube D Λ (F b) Q s₀ ∧ ∀ above, ∀ u ∈ Icc 0 ((s₁ - s₀) / (1 - s₀)),
        Q.height above u = columnSide above *
          startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ (s₀ + (1 - s₀) * u) := by
  obtain ⟨-, e, he, hf, -⟩ := hM
  have hfit := hN.isFitted he hf
  choose r hr using hN.exists_isVertical b
  have hread : ∀ above, ∃ (η g : ℝ → ℝ) (n : ℝ → ℝ × ℝ × ℝ),
      IsModelColumn (frameAngle a) above ((s₁ - s₀) / (1 - s₀)) η g n ∧
      (∀ u ∈ Icc 0 ((s₁ - s₀) / (1 - s₀)), η u = columnSide above *
        startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ (s₀ + (1 - s₀) * u)) ∧
      (∀ s ∈ Ioc 0 s₀, (F b).Shows D.height Λ (N.strand (r above)) (N.framing (r above)) s
        (columnSide above * startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s, 0, 0)
        (-columnSide above, 0, 0) (viewerVec (frameAngle a)
          (columnSide above * startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (F b).Shows D.height Λ (N.strand (r above)) (N.framing (r above))
        (s₀ + (1 - s₀) * u) (columnPath above η g u) (deriv (columnPath above η g) u) (n u) := by
    intro above
    obtain ⟨νs, hνs, hcls⟩ := hfit.exists_smoothFraming (r above)
    obtain ⟨h1, hν, hv⟩ := hN.column_end (hr above)
    exact BulkFrame.exists_modelColumn hΛ (N.strand_contMDiffOn _)
      (fun s hs t ht e => (N.strand_injective _ _ s hs t ht e).2)
      (fun s hs => N.framing_independent _ s hs) hνs hcls ((hN.clear b).column _ _ (hr above))
      ⟨by rw [h1], hν, hv⟩ hm hmR hs₁ (hstart _ _ (hr above)) (hlow _ _ (hr above)) hs₀ hη₀
  choose η g n hmodel hη hhead htail using hread
  refine ⟨⟨η, g, n, hmodel⟩,
    ⟨⟨hs₀.1, by linarith [hs₀.2, hs₁.2]⟩, fun above r' hr' s hs => ?_,
      fun above r' hr' z hz => ?_, fun above r' hr' => ?_⟩, hη⟩
  all_goals obtain rfl := hN.assembled.eq_of_isVertical (hr above) hr'
  · refine ⟨_, ?_, hhead above s hs⟩
    rw [← mul_assoc, columnSide_mul_self, one_mul, ← hη₀]
    exact startCoord_le hm hmR hΛ hs.1 hs.2 (by linarith [hs₀.2, hs₁.2])
  · obtain ⟨s, hs, hse⟩ := exists_startCoord_eq hm hmR hΛ (t := s₀)
      (x := columnSide above * z) ⟨hs₀.1, by linarith [hs₀.2, hs₁.2]⟩ (hη₀.trans_le hz)
    refine ⟨s, hs, ?_⟩
    have h := hhead above s hs
    rwa [hse, ← mul_assoc, columnSide_mul_self, one_mul] at h
  · exact htail above

end Reading

end Network

section Vector

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {depth : X.carrier → ℝ}
  {proj : X.carrier → X.carrier} {F : ∀ b, BulkFrame X b}

include hθ hd in
/-- **One insertion**: with standard beginnings the standard columns do not change the vector. -/
theorem Network.IsPrepared.haveEqualVectors_recolumn {N : Network X} {b : X.Bulk}
    (hN : N.IsPrepared D depth proj F) {M : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hM : IsCarried D N M) {m a s₁ : ℝ} (hm : 0 < m)
    (hbelow : ∀ q ∈ frameRect, m ^ 2 < D.height (F b q)) (hs₁ : s₁ ∈ Ioc (0 : ℝ) (1 / 4))
    (hstart : ∀ above r, N.IsVertical b above r → ∀ s ∈ Icc 0 s₁,
      N.strand r s = (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s ∧
        N.framing r s = (F b).columnFraming a above s) :
    HaveEqualVectors Z.map Z.unit D N (Network.recolumn b hN a hm hbelow) := by
  set N' := Network.recolumn b hN a hm hbelow with hN'def
  have hN' : N'.IsPrepared D depth proj F := Network.isPrepared_recolumn b hN a hm hbelow
  obtain ⟨M', hM'⟩ := Network.exists_isCarried_recolumn b hN a hm hbelow hM hs₁.1 hstart
  refine ⟨iff_of_true ⟨M, hM⟩ ⟨M', hM'⟩, fun M₀ M₀' hM₀ hM₀' => ?_⟩
  set R := Real.sqrt (D.height (X.bulkPt b)) with hR
  have hmR : m ≤ R := BulkFrame.bound_le_sqrt D (F b) hbelow
  -- heights of coordinates in which both networks are low after their beginnings
  have hbound : ∀ K : Network X, K.IsPrepared D depth proj F → ∀ above, ∃ B : ℝ, ∀ Λ : ℝ, B ≤ Λ →
      0 < Λ → ∀ r, K.IsVertical b above r → ∀ s ∈ Icc s₁ 1,
        |unsquash ((K.strand r s).2 / Real.sqrt (D.height (K.strand r s).1)) / Λ| ≤ 1 / 16 := by
    intro K hK above
    obtain ⟨r, hr⟩ := hK.exists_isVertical b above
    obtain ⟨B, hB⟩ := exists_lowBound D (isCompact_Icc (a := s₁) (b := 1))
      ((K.strand_contMDiffOn r).continuousOn.mono (Icc_subset_Icc hs₁.1.le le_rfl))
      fun s hs => hK.region.lt ⟨hs₁.1.le.trans hs.1, hs.2⟩ fun e' hfree h => by
        obtain rfl := ((hK.assembled.2.2.2.2.2 r e').1 hfree).1
        simp only [level, Bool.false_eq_true, if_false] at h
        linarith [hs.1, hs₁.1]
    exact ⟨B, fun Λ h1 h2 r' hr' => hK.assembled.eq_of_isVertical hr hr' ▸ hB Λ h1 h2⟩
  choose B hB using hbound N hN
  choose B' hB' using hbound N' hN'
  set Λ := max 1 (max (max (B true) (B false))
    (max (max (B' true) (B' false)) (16 * unsquash (columnHeight R m s₁ / R)))) with hΛdef
  have hΛ : 0 < Λ := one_pos.trans_le (le_max_left _ _)
  have hBle : ∀ above, B above ≤ Λ ∧ B' above ≤ Λ := fun above => by
    cases above <;> simp [hΛdef]
  have hlow₁ : startCoord R m Λ s₁ ≤ 1 / 16 := by
    rw [startCoord, div_le_iff₀ hΛ]
    have : 16 * unsquash (columnHeight R m s₁ / R) ≤ Λ := by simp [hΛdef]
    linarith
  obtain ⟨s₀, hs₀, hη₀⟩ := exists_startTime hm hmR hΛ ⟨hs₁.1, by linarith [hs₁.2]⟩
    (show startCoord R m Λ s₁ < 1 / 4 by linarith)
  have hs1 : s₁ < 1 := by linarith [hs₁.2]
  have hu₁ : 0 < (s₁ - s₀) / (1 - s₀) := div_pos (by linarith [hs₀.2]) (by linarith [hs₀.2])
  have hu₁' : (s₁ - s₀) / (1 - s₀) < 1 := (div_lt_one (by linarith [hs₀.2])).2 (by linarith)
  -- the two readings and the target
  obtain ⟨Q, hQ, hQh⟩ := hN.exists_readInCube hM hm hmR hΛ hs₁ hstart
    (fun above r hr => hB above Λ (hBle above).1 hΛ r hr) hs₀ hη₀
  have hstart' : ∀ above r, N'.IsVertical b above r → ∀ s ∈ Icc 0 s₁,
      N'.strand r s = (F b).columnStrand R m above s ∧
        N'.framing r s = (F b).columnFraming a above s := fun above r hr s _ =>
    ⟨by rw [(Network.recolumn_standard b hN a hm hbelow hr).1],
      by rw [(Network.recolumn_standard b hN a hm hbelow hr).2]⟩
  obtain ⟨Q', hQ', hQh'⟩ := hN'.exists_readInCube hM' hm hmR hΛ hs₁ hstart'
    (fun above r hr => hB' above Λ (hBle above).2 hΛ r hr) hs₀ hη₀
  choose ηT gT nT hT hTh using fun above =>
    exists_targetColumn a above hm hmR hΛ hs₀ hs1 hη₀ hlow₁
  let QT : ColumnCurves (frameAngle a) ((s₁ - s₀) / (1 - s₀)) :=
    ⟨ηT, gT, nT, fun above => (hT above).toIsModelColumn⟩
  refine fillingVector_eq_of_columns Z hθ hd hN hN' hΛ hu₁ hQ hQ' ?_ ?_ rfl hM₀ hM₀'
  · exact (presentedVal_fieldDrawing_eq hθ.1.2 _ Q QT hT hu₁ hu₁'
      fun above u hu => (hQh above u hu).trans (hTh above u hu).symm).trans
        (presentedVal_fieldDrawing_eq hθ.1.2 _ Q' QT hT hu₁ hu₁'
          fun above u hu => (hQh' above u hu).trans (hTh above u hu).symm).symm
  · -- outside the slab both networks have the same figure
    set slab := (F b).cubeChart D.height Λ (frameAngle a) '' columnSlab
    have hsame : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, N.strand r s ∉ slab ∨ N'.strand r s ∉ slab →
        N'.strand r s = N.strand r s ∧
          curveVelocity (N'.strand r) s = curveVelocity (N.strand r) s ∧
          N'.framing r s = N.framing r s := by
      intro r s hs hout
      rcases Network.column_or_not N b r with ⟨above, h⟩ | h
      · have hle : s ≤ s₀ := by
          by_contra hgt
          rcases hout with h' | h'
          · exact h' (hQ.mem_slab hu₁.le h ⟨not_le.1 hgt, hs.2⟩)
          · exact h' (hQ'.mem_slab hu₁.le (above := above) h ⟨not_le.1 hgt, hs.2⟩)
        have hlt : s < s₁ := hle.trans_lt hs₀.2
        obtain ⟨h1, h2⟩ := hstart above r h s ⟨hs.1, hlt.le⟩
        obtain ⟨h1', h2'⟩ := hstart' above r h s ⟨hs.1, hlt.le⟩
        have heq : N'.strand r =ᶠ[𝓝[Icc 0 1] s] N.strand r := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin]
            with t ht htI
          exact (hstart' above r h t ⟨htI.1, le_of_lt ht⟩).1.trans
            ((hstart above r h t ⟨htI.1, le_of_lt ht⟩).1).symm
        refine ⟨h1'.trans h1.symm, ?_, h2'.trans h2.symm⟩
        rw [curveVelocity, curveVelocity, heq.mfderivWithin_eq (h1'.trans h1.symm)]
        rfl
      · obtain ⟨h1, h2⟩ := Network.recolumn_kept b hN a hm hbelow h
        exact ⟨congrFun h1 s, congrArg (fun f => curveVelocity f s) h1, congrFun h2 s⟩
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨r, s, hs, hlt, α, hα, β, hβ, γ, rfl⟩, hout⟩
      obtain ⟨h1, h2, h3⟩ := hsame r s hs (Or.inl hout)
      refine ⟨⟨r, s, hs, h1.symm ▸ hlt, α, hα, β, hβ, γ, ?_⟩, hout⟩
      exact Network.figurePoint_ext h1.symm (by rw [h2]) (by rw [h2, h3])
    · rintro ⟨⟨r, s, hs, hlt, α, hα, β, hβ, γ, rfl⟩, hout⟩
      obtain ⟨h1, h2, h3⟩ := hsame r s hs (Or.inr hout)
      refine ⟨⟨r, s, hs, h1 ▸ hlt, α, hα, β, hβ, γ, ?_⟩, hout⟩
      exact Network.figurePoint_ext h1 (by rw [h2]) (by rw [h2, h3])

include hθ hd in
/-- **Vertical ribbons become standard.**  A carried prepared network with standard beginnings has
the vectors of one with standard columns. -/
theorem exists_standardColumns {N : Network X}
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} {m a : X.Bulk → ℝ}
    (hN : N.IsPrepared D depth proj F) (hM : IsCarried D N M) (h₀ : IsColumnData D F m a)
    (hstart : N.HasStandardStarts D F m a) :
    ∃ N' : Network X, N'.IsPrepared D depth proj F ∧ N'.HasStandardColumns D F m a ∧
      HaveEqualVectors Z.map Z.unit D N N' := by
  classical
  suffices h : ∀ S : Finset X.Bulk, ∃ (N' : Network X)
      (M' : DecoratedCobordism DecoratedSurface.empty D.surface),
      IsCarried D N' M' ∧ N'.IsPrepared D depth proj F ∧ N'.HasStandardStarts D F m a ∧
      (∀ b ∈ S, ∀ above r, N'.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1,
        N'.strand r s = (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s ∧
          N'.framing r s = (F b).columnFraming (a b) above s) ∧
      HaveEqualVectors Z.map Z.unit D N N' by
    obtain ⟨N', -, -, hp, -, hstd, e⟩ := h Finset.univ
    exact ⟨N', hp, fun b => hstd b (Finset.mem_univ b), e⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨N, M, hM, hN, hstart, fun b hb => absurd hb (Finset.notMem_empty b),
      Iff.rfl, fun _ _ h h' => h.fillingVector_eq Z h'⟩
  | @insert b S hb ih =>
    obtain ⟨N₁, M₁, hM₁, h₁, hst, hstd, e⟩ := ih
    choose r hr using h₁.exists_isVertical b
    choose σ hσ hσs using fun above => hst b above (r above) (hr above)
    set s₁ := min (min (σ true) (σ false)) (1 / 4) with hs₁def
    have hs₁ : s₁ ∈ Ioc (0 : ℝ) (1 / 4) :=
      ⟨lt_min (lt_min (hσ true).1 (hσ false).1) (by norm_num), min_le_right _ _⟩
    have hbeg : ∀ above r', N₁.IsVertical b above r' → ∀ s ∈ Icc 0 s₁,
        N₁.strand r' s = (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s ∧
          N₁.framing r' s = (F b).columnFraming (a b) above s := fun above r' hr' s hs => by
      obtain rfl := h₁.assembled.eq_of_isVertical (hr above) hr'
      refine hσs above s ⟨hs.1, hs.2.trans ((min_le_left _ _).trans ?_)⟩
      cases above
      · exact min_le_right _ _
      · exact min_le_left _ _
    have e₁ := h₁.haveEqualVectors_recolumn Z hθ hd hM₁ (h₀.pos b) (h₀.below b) hs₁ hbeg
    set N₂ := Network.recolumn b h₁ (a b) (h₀.pos b) (h₀.below b) with hN₂
    obtain ⟨M₂, hM₂⟩ := e₁.carried_iff.1 ⟨M₁, hM₁⟩
    have hnew : ∀ above r', N₁.IsVertical b above r' → ∀ s,
        N₂.strand r' s = (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s ∧
          N₂.framing r' s = (F b).columnFraming (a b) above s := fun above r' h s =>
      ⟨congrFun (Network.recolumn_standard b h₁ (a b) (h₀.pos b) (h₀.below b) h).1 s,
        congrFun (Network.recolumn_standard b h₁ (a b) (h₀.pos b) (h₀.below b) h).2 s⟩
    have hold : ∀ b', b' ≠ b → ∀ above r', N₁.IsVertical b' above r' →
        N₂.strand r' = N₁.strand r' ∧ N₂.framing r' = N₁.framing r' := fun b' hne above r' h =>
      Network.recolumn_kept b h₁ (a b) (h₀.pos b) (h₀.below b)
        fun above' h' => hne (h.unique h').1
    refine ⟨N₂, M₂, hM₂, Network.isPrepared_recolumn b h₁ (a b) (h₀.pos b) (h₀.below b), ?_, ?_,
      e.trans e₁⟩
    · intro b' above r' h
      by_cases hbb : b' = b
      · subst hbb
        exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, fun s _ => hnew above r' h s⟩
      · obtain ⟨t, ht, hts⟩ := hst b' above r' h
        exact ⟨t, ht, by rw [(hold b' hbb above r' h).1, (hold b' hbb above r' h).2]; exact hts⟩
    · intro b' hb' above r' h
      by_cases hbb : b' = b
      · subst hbb
        exact fun s _ => hnew above r' h s
      · rw [(hold b' hbb above r' h).1, (hold b' hbb above r' h).2]
        exact hstd b' ((Finset.mem_insert.1 hb').resolve_left hbb) above r' h

end Vector

end DefectTQFT.FRS

end
