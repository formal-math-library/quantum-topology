/-
The start graph as graphs of the two halves.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Arc
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Glue

/-!
# The start graph in the halves

The carried verticals and the new core, cut at the middle level, are graphs of the two halves
which meet at the marked points of the middle surface.

## Main results

* `DGGPR.Spanning.BandSurgery.LevelCut.exists_halves`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function BordismB CategoryTheory MonoidalCategory
open RibbonGraphB (outward)

noncomputable section

universe v u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- A half of the ribbon of the core is the part where the sine has one sign. -/
theorem halfRibbon_eq (top : Bool) (G : C) :
    B.halfRibbon top G = {z ∈ B.coreRibbon G | ∃ θ : ℝ,
      outward top * Real.sin θ < 0 ∧ z.1 = B.coreMap (θ, 0, 0)} := by
  ext z
  constructor
  · rintro ⟨θ, hθ, a, ha, b, hb, c, rfl⟩
    exact ⟨⟨θ, a, ha, b, hb, c, rfl⟩, θ, LevelCut.halfAngle_sin hθ, rfl⟩
  · rintro ⟨⟨θ, a, ha, b, hb, c, rfl⟩, θ', hθ', e⟩
    set φ := (θ : Real.Angle).toReal
    have hφ : (θ : Real.Angle) = φ := ((θ : Real.Angle).coe_toReal).symm
    have hsin : Real.sin φ = Real.sin θ' := by
      obtain ⟨⟨m, hm⟩, -⟩ := B.coreMap_eq_iff.1 e
      have h' : (θ : Real.Angle) = θ' := by
        refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨(B.sign : ℤ) * m, ?_⟩
        rw [Int.cast_mul, show ((B.sign : ℤ) : ℝ) = B.sense from rfl]
        linear_combination B.sense * hm - (θ - θ') * B.sense_mul_self
      rw [← Real.Angle.sin_coe, ← hφ, h', Real.Angle.sin_coe]
    rw [← hsin] at hθ'
    have hmem : φ ∈ Ioo (halfAngle top 0) (halfAngle top 0 + π) := by
      have h1 := (θ : Real.Angle).neg_pi_lt_toReal
      have h2 := (θ : Real.Angle).toReal_le_pi
      cases top
      · simp only [outward, Bool.false_eq_true, if_false, neg_one_mul, neg_lt_zero] at hθ'
        simp only [halfAngle, mul_zero, zero_add, Bool.false_eq_true, if_false, mem_Ioo]
        refine ⟨lt_of_not_ge fun h => ?_, h2.lt_of_ne fun h => ?_⟩
        · linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le h h1.le]
        · rw [show φ = π from h, Real.sin_pi] at hθ'
          exact lt_irrefl _ hθ'
      · simp only [outward, if_true, one_mul] at hθ'
        simp only [halfAngle, mul_zero, zero_add, if_true, neg_add_cancel, mem_Ioo]
        exact ⟨h1, lt_of_not_ge fun h =>
          hθ'.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi h h2)⟩
    obtain ⟨hT, hN⟩ := B.coreTangent_congr hφ
    exact ⟨φ, hmem, a, ha, b, hb, c,
      figurePoint_ext (B.coreMap_congr_angle hφ (0, 0)) (by rw [hT])
        (by rw [hT, hN]) _⟩

namespace LevelCut

variable {B} [Category.{v} C] {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier}
  {c : γ.CutAndCap} (K : LevelCut B c)

/-- Below the level the start figure is the verticals there and half of the core. -/
theorem below_startFigure (G : C) :
    K.below (B.verticals ⊔ Spanning.coreFigure B.upTube G) =
      ((K.below B.verticals).1 ∪ B.halfRibbon true G, ∅) := by
  refine Prod.ext ?_ (eq_empty_of_forall_notMem fun w hw => (startFigure_snd G).le hw.1)
  rw [B.halfRibbon_eq]
  show {z ∈ (B.verticals ⊔ Spanning.coreFigure B.upTube G).1 | z.1 ∉ range K.upperMap} = _
  rw [B.coreFigure_upTube]
  ext z
  constructor
  · rintro ⟨hz | hz, hn⟩
    · exact Or.inl ⟨hz, hn⟩
    · obtain ⟨θ, a, ha, b, hb, c', rfl⟩ := hz
      refine Or.inr ⟨⟨θ, a, ha, b, hb, c', rfl⟩, θ, ?_, rfl⟩
      simpa [outward, K.coreMap_mem_range_upperMap_iff] using hn
  · rintro (⟨hz, hn⟩ | ⟨hz, θ, hθ, e⟩)
    · exact ⟨Or.inl hz, hn⟩
    · refine ⟨Or.inr hz, ?_⟩
      rw [e, K.coreMap_mem_range_upperMap_iff, not_le]
      simpa [outward] using hθ

/-- Above the level the start figure is the verticals there and half of the core. -/
theorem above_startFigure (G : C) :
    K.above (B.verticals ⊔ Spanning.coreFigure B.upTube G) =
      ((K.above B.verticals).1 ∪ B.halfRibbon false G, ∅) := by
  refine Prod.ext ?_ (eq_empty_of_forall_notMem fun w hw => (startFigure_snd G).le hw.1)
  rw [B.halfRibbon_eq]
  show {z ∈ (B.verticals ⊔ Spanning.coreFigure B.upTube G).1 | z.1 ∉ range K.lowerMap} = _
  rw [B.coreFigure_upTube]
  ext z
  constructor
  · rintro ⟨hz | hz, hn⟩
    · exact Or.inl ⟨hz, hn⟩
    · obtain ⟨θ, a, ha, b, hb, c', rfl⟩ := hz
      refine Or.inr ⟨⟨θ, a, ha, b, hb, c', rfl⟩, θ, ?_, rfl⟩
      simpa [outward, K.coreMap_mem_range_lowerMap_iff] using hn
  · rintro (⟨hz, hn⟩ | ⟨hz, θ, hθ, e⟩)
    · exact ⟨Or.inl hz, hn⟩
    · refine ⟨Or.inr hz, ?_⟩
      rw [e, K.coreMap_mem_range_lowerMap_iff, not_le]
      simpa [outward] using hθ

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The start graph in the halves.** -/
theorem exists_halves (hc : c.band = B.band) (G : C) :
    ∃ (T₁ : CobordismGraph (S := S) (S' := K.middle hc G) K.lower)
      (T₂ : CobordismGraph (S := K.middle hc G) (S' := S) K.upper),
      T₁.figure.map K.lowerMap = K.below (B.verticals ⊔ Spanning.coreFigure B.upTube G) ∧
        T₂.figure.map K.upperMap = K.above (B.verticals ⊔ Spanning.coreFigure B.upTube G) := by
  obtain ⟨V₁, hV₁, hv₁⟩ := K.exists_lowerVerticals hc G
  obtain ⟨A₁, hA₁, ha₁⟩ := K.exists_lowerArc hc G
  obtain ⟨V₂, hV₂, hv₂⟩ := K.exists_upperVerticals hc G
  obtain ⟨A₂, hA₂, ha₂⟩ := K.exists_upperArc hc G
  obtain ⟨T₁, e₁, f₁⟩ := CobordismGraph.exists_union_of_marks (S := S) (S' := K.middle hc G)
    (W := K.lower) (hA₁ := subset_rfl) (hA₂ := empty_subset _) subset_union_left subset_rfl V₁ A₁
    fun h h' a ha b hb e => hv₁ h a ha (e ▸ ha₁ h' b hb)
  obtain ⟨T₂, e₂, f₂⟩ := CobordismGraph.exists_union_of_marks (S := K.middle hc G) (S' := S)
    (W := K.upper) (hB₁ := subset_rfl) (hB₂ := empty_subset _) subset_rfl subset_union_left V₂ A₂
    fun h h' a ha b hb e => hv₂ h a ha (e ▸ ha₂ h' b hb)
  refine ⟨T₁, T₂, ?_, ?_⟩
  · rw [K.below_startFigure]
    refine Prod.ext ((congrArg (image _) e₁).trans ((image_union ..).trans ?_))
      ((congrArg (image _) f₁).trans ((image_union ..).trans ?_))
    · exact congrArg₂ (· ∪ ·) (congrArg Prod.fst hV₁) (congrArg Prod.fst hA₁)
    · exact eq_empty_of_forall_notMem fun w hw => hw.elim
        (fun h => ((congrArg Prod.snd hV₁).le h).1.elim) (fun h => (congrArg Prod.snd hA₁).le h)
  · rw [K.above_startFigure]
    refine Prod.ext ((congrArg (image _) e₂).trans ((image_union ..).trans ?_))
      ((congrArg (image _) f₂).trans ((image_union ..).trans ?_))
    · exact congrArg₂ (· ∪ ·) (congrArg Prod.fst hV₂) (congrArg Prod.fst hA₂)
    · exact eq_empty_of_forall_notMem fun w hw => hw.elim
        (fun h => ((congrArg Prod.snd hV₂).le h).1.elim) (fun h => (congrArg Prod.snd hA₂).le h)

end LevelCut

end DGGPR.Spanning.BandSurgery

end
