/-
The weight of the boundary of the hole of a move.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Bands
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Loops

/-!
# The weight of a hole

The boundary of the hole of a move slides to the band of its torus, so it is a commutator of a
meridian and of the circle of the copy of the dual cap; the meridian slides to the band of the
lower torus, so it lies in the normal closure of the circle of the copy of the dual child.  Hence
the weight of the hole is the sum of the weights of these two circles.

## Main results

* `DiscEmbedding.CopyRoutes.loopWeight_holeLoop`.
-/

open Set Complex

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

theorem continuous_torusPoint_across (h : Bool) (x : ℝ) :
    Continuous fun y => torusPoint h x y := by
  cases h
  · exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  · exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem mem_nearCurves_torusPoint_across (h : Bool) {x δ : ℝ} (hx : |x| < δ) (y : ℝ) :
    ∃ l ∈ gaussLattice, torusPoint h x y - l ∈ nearCurves δ :=
  ⟨0, zero_mem _, by cases h <;> simp [torusPoint, nearCurves, hx]⟩

theorem torusPoint_add_one_sub_mem (h : Bool) (x y : ℝ) :
    torusPoint h x (y + 1) - torusPoint h x y ∈ gaussLattice := by
  refine mem_gaussLattice.2 ?_
  cases h
  · exact ⟨⟨0, by simp [torusPoint]⟩, 1, by simp [torusPoint]⟩
  · exact ⟨⟨1, by simp [torusPoint]⟩, 0, by simp [torusPoint]⟩

theorem not_abs_quarter_sub_lt {x δ : ℝ} (hx : x < δ) (hδ : δ < 1 / 8) (n : ℤ) :
    ¬|1 / 4 - (n : ℝ)| < x :=
  not_lt.2 (le_abs_sub_intCast (r := x) (by linarith) (by linarith) n)

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {P : PlumbingList A}

namespace CopyRoutes

variable (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]
  [T2Space E] [ContinuousConstSMul G E]

/-- **The meridian of the torus of a move** has the weight of the circle of the copy of the dual
child. -/
theorem loopWeight_moveMeridian (m : (R.layout k).Move) {S : Set C(Circle, (R.layout k).support)}
    {a : ℕ} (hstage : ∀ γ, R.IsStageRim k (.inr m) γ → LoopWeight S a γ)
    {u : C(Circle, (R.layout k).support)}
    (hu : ∀ z, (u z : E) = (R.layout k).movePos m • A.φ₁ _
      (A.τ ((R.layout k).target m).1 ((R.layout k).target m).2.1
        (torusPoint ((R.layout k).target m).2.2 ((R.layout k).p m) (1 / 4)),
        squareCircle ((R.layout k).p m) z)) : LoopWeight S a u := by
  obtain ⟨hr, hrp, hpq, hq, -⟩ := (R.isValid_layout k).move_mem m
  obtain ⟨γ₀, γ₁, h₀, h₁, hhom⟩ := R.exists_meridian_homotopy k m
  obtain rfl : γ₀ = u := ContinuousMap.ext fun z => Subtype.ext ((h₀ z).trans (hu z).symm)
  refine LoopWeight.of_homotopic ?_ hhom.symm
  obtain ⟨v, hv⟩ := R.exists_isStageRim k (.inr m)
  set c := ((R.layout k).target m).1
  set Φ : ℝ × ℂ → E := fun x => (R.layout k).movePos m •
    A.φ₀ (A.σ c.1 (torusPoint c.2 ((R.layout k).q m) x.1), x.2) with hΦdef
  have hqabs : |(R.layout k).q m| < A.δ := by rw [abs_of_pos (by linarith)]; exact hq
  have hΦ : ContinuousOn Φ {x | squareNorm x.2 = (R.layout k).q m} :=
    (A.continuous_φ₀.comp (((A.continuous_σ c.1).comp
      ((continuous_torusPoint_across c.2 _).comp continuous_fst).continuousOn
      fun x _ => mem_nearCurves_torusPoint_across c.2 hqabs x.1).prodMk continuousOn_snd)
      fun x hx => (show squareNorm x.2 = _ from hx).trans_lt hq).const_smul _
  have hper : ∀ y w, Φ (y + 1, w) = Φ (y, w) := fun y w => by
    show _ • A.φ₀ (A.σ c.1 (torusPoint c.2 _ (y + 1)), w) = _
    have h := A.σ_periodic c.1 (torusPoint c.2 ((R.layout k).q m) y) _
      (torusPoint_add_one_sub_mem c.2 ((R.layout k).q m) y)
    rw [add_sub_cancel] at h
    rw [h]
  have hmem : ∀ z, (R.layout k).movePos m • A.φ₀ (A.σ c.1
      (torusPoint c.2 ((R.layout k).q m) (1 / 4)), squareCircle ((R.layout k).q m) z) ∈
        (R.layout k).support := fun z =>
    R.rimBandPoint_mem k m _ (squareNorm_squareCircle (by linarith) z)
      fun ⟨_, _, n, hn⟩ => not_abs_quarter_sub_lt (hpq.trans hq) A.δ_pos.2 n hn
  let u' : C(Circle, (R.layout k).support) := ⟨fun z => ⟨_, hmem z⟩, Continuous.subtype_mk
    ((A.continuous_φ₀.comp_continuous (continuous_const.prodMk (squareCircle _).continuous)
      fun z => (squareNorm_squareCircle (by linarith) z).trans_lt hq).const_smul _) _⟩
  rw [← zero_add a]
  exact LoopWeight.of_band (hr.trans hrp) (by linarith [A.δ_pos.2]) hpq.le hΦ hper
    (fun y w hw hb => R.rimBandPoint_mem k m y hw hb) h₁ (u := u') (fun z => rfl)
    (fun y hy => (hv y hy).trans (R.lowerLine_eq_stageRim k m hy).symm)
    (LoopWeight.zero S u') (hstage v hv)

/-- **The boundary of the hole of a move** has the sum of the weights of the circle of the copy of
the dual child and of the circle of the copy of the dual cap. -/
theorem loopWeight_holeLoop (m : (R.layout k).Move) {S : Set C(Circle, (R.layout k).support)}
    {a b : ℕ} (hstage : ∀ γ, R.IsStageRim k (.inr m) γ → LoopWeight S a γ)
    (hdual : ∀ i : (R.layout k).CapCopy, i.1 = CapLabel.dual m.1.1 m.1.2 →
      ∀ γ, R.IsCapRim k i γ → LoopWeight S b γ)
    {γ : C(Circle, (R.layout k).support)}
    (hγ : ∀ z, (γ z : E) = (R.layout k).capPos ((R.layout k).src m) •
      A.φ₂ ((R.layout k).cap ((R.layout k).src m)) ((P.site m.1.2).2.1 +
        squareCircle ((R.layout k).r m) z, diagPoint ((R.layout k).capVal ((R.layout k).src m)))) :
    LoopWeight S (a + b) γ := by
  obtain ⟨hr, hrp, hpq, hq, -⟩ := (R.isValid_layout k).move_mem m
  obtain ⟨γ₀, γ₁, h₀, h₁, hhom⟩ := R.exists_hole_homotopy k m
  obtain rfl : γ₀ = γ := ContinuousMap.ext fun z => Subtype.ext ((h₀ z).trans (hγ z).symm)
  refine LoopWeight.of_homotopic ?_ hhom.symm
  set s := (P.site m.1.2).2.2.2.2.2
  let μ : C(Circle, (R.layout k).support) :=
    ⟨fun z => γ₁ (if s then z else z⁻¹), by cases s <;> simp <;> fun_prop⟩
  have hμγ : ∀ z, γ₁ z = μ (if s then z else z⁻¹) := fun z => by
    rcases Bool.eq_false_or_eq_true s with hs | hs <;> simp [μ, hs]
  refine LoopWeight.of_sheetFlip (γ := μ) ?_ s hμγ
  set t := (R.layout k).target m
  set Φ : ℝ × ℂ → E := fun x => (R.layout k).movePos m •
    A.φ₁ t.1 (A.τ t.1 t.2.1 (torusPoint t.2.2 ((R.layout k).p m) x.1), x.2) with hΦdef
  have hpabs : |(R.layout k).p m| < A.δ := by rw [abs_of_pos (by linarith)]; linarith
  have hΦ : ContinuousOn Φ {x | squareNorm x.2 = (R.layout k).p m} :=
    ((A.continuous_φ₁ t.1).comp (((A.continuous_τ t.1 t.2.1).comp
      ((continuous_torusPoint_across t.2.2 _).comp continuous_fst).continuousOn
      fun x _ => mem_nearCurves_torusPoint_across t.2.2 hpabs x.1).prodMk continuousOn_snd)
      fun x hx => (show squareNorm x.2 = _ from hx).trans_lt (hpq.trans hq)).const_smul _
  have hper : ∀ y w, Φ (y + 1, w) = Φ (y, w) := fun y w => by
    show _ • A.φ₁ t.1 (A.τ t.1 t.2.1 (torusPoint t.2.2 _ (y + 1)), w) = _
    have h := A.τ_periodic t.1 t.2.1 (torusPoint t.2.2 ((R.layout k).p m) y) _
      (torusPoint_add_one_sub_mem t.2.2 ((R.layout k).p m) y)
    rw [add_sub_cancel] at h
    rw [h]
  have hmem : ∀ z, (R.layout k).movePos m • A.φ₁ t.1 (A.τ t.1 t.2.1
      (torusPoint t.2.2 ((R.layout k).p m) (1 / 4)), squareCircle ((R.layout k).p m) z) ∈
        (R.layout k).support := fun z =>
    R.bandPoint_mem k m _ (squareNorm_squareCircle (by linarith) z)
      fun ⟨_, _, n, hn⟩ => not_abs_quarter_sub_lt ((hrp.trans hpq).trans hq) A.δ_pos.2 n hn
  let u : C(Circle, (R.layout k).support) := ⟨fun z => ⟨_, hmem z⟩, Continuous.subtype_mk
    (((A.continuous_φ₁ t.1).comp_continuous
      (continuous_const.prodMk (squareCircle _).continuous)
      fun z => (squareNorm_squareCircle (by linarith) z).trans_lt (hpq.trans hq)).const_smul _) _⟩
  obtain ⟨i, hi, -⟩ := R.torusLine_eq_dualRim k m (y := 0) ⟨by norm_num, by norm_num⟩
  obtain ⟨v, hv⟩ := R.exists_isCapRim k i
  refine LoopWeight.of_band hr (by linarith [A.δ_pos.2]) hrp.le hΦ hper
    (fun y w hw hb => R.bandPoint_mem k m y hw hb) (fun z => ?_) (u := u) (fun z => rfl)
    (fun y hy => ?_) (R.loopWeight_moveMeridian k m hstage fun z => rfl) (hdual i hi v hv)
  · show (γ₁ _ : E) = _
    rw [h₁, sheetFlip_squareCircle]
    have hz : (if s then (if s then z else z⁻¹) else (if s then z else z⁻¹)⁻¹) = z := by
      cases s <;> simp
    rw [hz]
  · obtain ⟨i', hi', he⟩ := R.torusLine_eq_dualRim k m hy
    obtain rfl : i' = i := Subtype.ext (hi'.trans hi.symm)
    exact (hv y).trans he.symm

end CopyRoutes

end DiscEmbedding
