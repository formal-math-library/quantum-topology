import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.ExchangePath
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MemberSlides

/-!
# The letters of the exchange

The parts of the two members over the lowest strip of the last time and the lowest or the highest
row, between the left end or the second cut and the first cut or the right end, are letters from
the upper object to the lower one.  Their points lie in one component: the highest row slides to
the lowest where the critical values avoid the strip of the last time, cuts slide to the ends and
the parameter moves from one end to the other.

## Main results

* `CobordismGeneral.Exchange.π₀_mk_point_ends`: parts of the two members joined along the parameter.
* `CobordismGeneral.Exchange.π₀_mk_point_lowerLetter`: the letters at `1`.
* `CobordismGeneral.Exchange.π₀_mk_point_upperLetter`: the letters at `-1`.
* `CobordismGeneral.Exchange.π₀_mk_point_upperRow`: the highest rows of the two members.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation CobordismGeneral.Sites
open CobordismGeneral.Sites.ExchangePlane
open CobordismGeneral.Values (lastThree)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)}
  (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0) {Z : Local.Diagram (j + 3)}
  (y : (criticalSub (CriticalData.IsInFiltration (c + 2))).toDiagram ⟶ Z)

/-- **Parts of the two members joined along the parameter** have points in one component. -/
theorem π₀_mk_point_ends {a b e : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌}
    {hε : |(-1 : ℝ)| ≤ 1} {hε' : |(1 : ℝ)| ≤ 1} (hm : (pathSheet hc B₀).IsPiece f g k)
    (h : (memberSheet hc B₀ (-1) hε).IsPiece f g k)
    (h' : (memberSheet hc B₀ 1 hε').IsPiece f g k)
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object y (exchangeAbove (f.toOrderHom i)) = mk i) :
    SSet.π₀.mk (Sheet.point y h PUnit.unit hmk) = SSet.π₀.mk (Sheet.point y h' PUnit.unit hmk) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  rw [← point_pathSheet y hm 1 hε (by norm_num [exchangeParameter]) h hmk,
    ← point_pathSheet y hm 0 hε' (by simp [exchangeParameter]) h' hmk]
  exact (Sheet.π₀_mk_point_eq y hm hmk (ContinuousMap.id I)).symm

include hB

/-- Parts over the highest row, or over the lowest row and the ends, move along the parameter. -/
theorem isPiece_pathSheet {a b e : ℕ} (f : ⦋a⦌ ⟶ ⦋3⦌) (g : ⦋b⦌ ⟶ ⦋3⦌) (k : ⦋e⦌ ⟶ ⦋1⦌)
    (hg : (∀ w, (g.toOrderHom w : ℕ) = 3) ∨
      (∀ w, (g.toOrderHom w : ℕ) = 0) ∧ ∀ v, (f.toOrderHom v : ℕ) ∉ Icc 1 2) :
    (pathSheet hc B₀).IsPiece f g k := by
  refine isPiece_exchangeSheet hB f g k (fun w hw ↦ absurd hw ?_) fun v hv p ↦ ?_
  · rcases hg with hg | ⟨hg, -⟩ <;> simp [hg w]
  · rcases hg with hg | ⟨-, hf⟩
    · exact isCutAt_levelFace (Or.inl fun w ↦ (hg w).ge)
    · exact absurd hv (hf v)

variable {mk : Fin 2 → Objects (diagramTriple (lastThree j ⋙ Z))}
  {hε : |(1 : ℝ)| ≤ 1} {hε' : |(-1 : ℝ)| ≤ 1}

/-- **The letters at `1`**: over the lowest or the highest row, between the left end and the first
cut, they are in the component of the lowest row between the ends. -/
theorem π₀_mk_point_lowerLetter {v : Fin 4} (hv : v = 0 ∨ v = 3)
    (h : (memberSheet hc B₀ 1 hε).IsPiece (between (m := 3) 0 1)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (h₀ : (memberSheet hc B₀ 1 hε).IsPiece (between (m := 3) 0 3)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (hmk : ∀ i, (exchangeObjects hc B₀).object y ((memberSheet hc B₀ 1 hε).word
      ((between (m := 3) 0 1).toOrderHom i)) = mk i)
    (hmk₀ : ∀ i, (exchangeObjects hc B₀).object y ((memberSheet hc B₀ 1 hε).word
      ((between (m := 3) 0 3).toOrderHom i)) = mk i) :
    SSet.π₀.mk (Sheet.point y h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point y h₀ PUnit.unit hmk₀) := by
  have hpiece : ∀ {w : Fin 4} (_ : w = 0 ∨ w = 3) (u : Fin 2),
      (memberSheet hc B₀ 1 hε).IsPiece (between (m := 3) 0 1) (SimplexCategory.const ⦋0⦌ ⦋3⦌ w)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ u) := fun {w} hw u ↦
    isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ Or.inl rfl) fun i hi _ ↦ isCutAt_levelFace (by
      rw [Set.mem_Icc] at hi
      fin_cases i
      · exact absurd hi (by decide)
      rcases hw with rfl | rfl
      exacts [Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by decide)⟩), Or.inl (by decide)])
  -- an outer row from the lower strip of the last time to the upper
  have hlast : ∀ {w : Fin 4} (hw : w = 0 ∨ w = 3),
      SSet.π₀.mk (Sheet.point y (hpiece hw 0) PUnit.unit hmk) =
        SSet.π₀.mk (Sheet.point y (hpiece hw 1) PUnit.unit hmk) := fun {w} hw ↦ by
    refine π₀_mk_point_slide_full y hB (Or.inl rfl) _ _ (fun i hi ↦ ?_) (Or.inl rfl) ?_ hmk
    · fin_cases i
      · exact absurd hi (by decide)
      refine Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
      rcases hw with rfl | rfl
      exacts [Or.inl (by decide), Or.inr (by decide)]
    · rcases hw with rfl | rfl
      exacts [Or.inr (Or.inr (Or.inl (by decide))), Or.inr (Or.inl (by decide))]
  -- over the upper strip of the last time, from the highest row to the lowest
  have hrows : SSet.π₀.mk (Sheet.point y (hpiece (Or.inr rfl) 1) PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point y (hpiece (Or.inl rfl) 1) PUnit.unit hmk) := by
    refine π₀_mk_point_slide y hB exchangeRows_mem _ _ ![-(9 / 2), -(1 / 1024)]
      ![-(7 / 2), 1 / 1024]
      (fun _ ↦ -2) (fun _ ↦ 2) (1 / 20000) (1 / 10000) (fun i v hi ↦ ?_)
      (fun _ v _ ↦ (isExchange_exchangeSheet exchangeRows_mem _ fun _ ↦ hε).row v PUnit.unit)
      (fun i v hi ↦ ?_) (fun i x b hx hx' hb hb' ↦ ?_) (fun i x b _ hx' hb _ hd hl ↦ ?_)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ ↦ rfl) hmk hmk
    · obtain ⟨⟨e₁, e₂⟩, -⟩ := memberSheet_one (hc := hc) (B₀ := B₀) hε v 0 0
      rw [e₁, e₂]
      fin_cases i <;> fin_cases v <;> first | (exact absurd hi (by decide)) | norm_num
    · obtain ⟨-, -, e₁, e₂⟩ := memberSheet_one (hc := hc) (B₀ := B₀) hε 0 0 v
      rw [e₁, e₂]
      fin_cases i; fin_cases v <;> first | (exact absurd hi (by decide)) | norm_num
    · have hb₂ : |b| ≤ 2 := abs_le.2 ⟨hb, hb'⟩
      fin_cases i <;> simp at hx hx' ⊢
      · have := one_le_sheared_of_le (s := 1) (a := x) (b := b) (by simp) hb₂ (by linarith)
        change if true = true then _ else _
        simp only [if_true]
        constructor <;> linarith
      · have := sheared_centre_le_all (a := x) (abs_le.2 ⟨by linarith, by linarith⟩) hb₂
        change if false = true then _ else _
        simp only [Bool.false_eq_true, if_false]
        linarith
    · simp at hx'
      have h₁ : sheared 1 x b ≤ 0 := time_critical_nonpos (by linarith) hd
      linarith [hl.1]
  -- over the lowest row the cut slides to the right end
  have hcut : SSet.π₀.mk (Sheet.point y (hpiece (Or.inl rfl) 0) PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point y h₀ PUnit.unit hmk₀) :=
    π₀_mk_start_left y hB hε (f := between (m := 3) 0 1) (f₁ := between (m := 3) 0 3)
      (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩)
      (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩) _ h₀ hmk hmk₀
  rcases hv with rfl | rfl
  · exact hcut
  · exact (hlast (Or.inr rfl)).trans (hrows.trans ((hlast (Or.inl rfl)).symm.trans hcut))

/-- **The letters at `-1`**: over any row where it is admissible, between the second cut and the
right end, they are in the component of the lowest row between the ends at `1`. -/
theorem π₀_mk_point_upperLetter {v : Fin 4}
    (h : (memberSheet hc B₀ (-1) hε').IsPiece (between (m := 3) 2 3)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (h₀ : (memberSheet hc B₀ 1 hε).IsPiece (between (m := 3) 0 3)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (hmk : ∀ i, (exchangeObjects hc B₀).object y ((memberSheet hc B₀ (-1) hε').word
      ((between (m := 3) 2 3).toOrderHom i)) = mk i)
    (hmk₀ : ∀ i, (exchangeObjects hc B₀).object y ((memberSheet hc B₀ 1 hε).word
      ((between (m := 3) 0 3).toOrderHom i)) = mk i) :
    SSet.π₀.mk (Sheet.point y h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point y h₀ PUnit.unit hmk₀) := by
  have hpiece : (memberSheet hc B₀ (-1) hε').IsPiece (between (m := 3) 2 3)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun i hi _ ↦ isCutAt_levelFace (by
      rw [Set.mem_Icc] at hi
      fin_cases i
      · exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl (by decide)⟩)
      · exact absurd hi (by decide))
  have hwhole : (memberSheet hc B₀ (-1) hε').IsPiece (between (m := 3) 0 3)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun i hi ↦ absurd hi (by
      rw [Set.mem_Icc]; fin_cases i <;> decide)
  refine (π₀_mk_point_slide y hB exchangeRows_mem h hpiece ![-(1 / 1024), 7 / 2] ![1 / 1024, 9 / 2]
    (fun _ ↦ -2) (fun _ ↦ 2) (-(1 / 10000)) (-(1 / 20000)) (fun i w hi ↦ ?_)
    (fun _ w _ ↦ (isExchange_exchangeSheet exchangeRows_mem _ fun _ ↦ hε').row w PUnit.unit)
    (fun i w hi ↦ ?_) (fun i x b hx hx' hb hb' ↦ ?_) (fun i x b hx _ hb _ hd hl ↦ ?_)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ ↦ rfl) hmk hmk).trans
    ((π₀_mk_start_right y hB hε' (f := between (m := 3) 2 3)
      (f₁ := between (m := 3) 0 3) (Fin.forall_fin_two.2 ⟨Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩)
      (Fin.forall_fin_two.2 ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩) hpiece hwhole hmk hmk₀).trans
    (π₀_mk_point_ends y (isPiece_pathSheet hB _ _ _ (Or.inr ⟨fun _ ↦ rfl, fun i ↦ by
      rw [Set.mem_Icc]; fin_cases i <;> decide⟩)) hwhole h₀ hmk₀))
  · obtain ⟨⟨e₁, e₂⟩, -⟩ := memberSheet_neg_one (hc := hc) (B₀ := B₀) hε' w 0 0
    rw [e₁, e₂]
    fin_cases i <;> fin_cases w <;> first | (exact absurd hi (by decide)) | norm_num
  · obtain ⟨-, -, e₁, e₂⟩ := memberSheet_neg_one (hc := hc) (B₀ := B₀) hε' 0 0 w
    rw [e₁, e₂]
    fin_cases i; fin_cases w <;> first | (exact absurd hi (by decide)) | norm_num
  · have hb₂ : |b| ≤ 2 := abs_le.2 ⟨hb, hb'⟩
    fin_cases i <;> simp at hx hx' ⊢
    · have := sheared_centre_le_all (a := -x) (abs_le.2 ⟨by linarith, by linarith⟩) hb₂
      change if true = true then _ else _
      simp only [if_true]
      linarith [sheared_mirror x b]
    · have := sheared_le_neg_one_of_le (s := -1) (a := x) (b := b) (by simp) hb₂ (by linarith)
      change if false = true then _ else _
      simp only [Bool.false_eq_true, if_false]
      constructor <;> linarith
  · simp at hx
    obtain ⟨h₁, h₂⟩ := critical_mirror hd
    have := time_critical_nonpos (by linarith) h₁
    simp only [sheared] at hl
    linarith [hl.2]

/-- **Over the highest row the two members agree** up to components. -/
theorem π₀_mk_point_upperRow {a b e : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌}
    (hg : ∀ w, (g.toOrderHom w : ℕ) = 3) (h : (memberSheet hc B₀ (-1) hε').IsPiece f g k)
    (h' : (memberSheet hc B₀ 1 hε).IsPiece f g k)
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object y (exchangeAbove (f.toOrderHom i)) = mk i) :
    SSet.π₀.mk (Sheet.point y h PUnit.unit hmk) = SSet.π₀.mk (Sheet.point y h' PUnit.unit hmk) :=
  π₀_mk_point_ends y (isPiece_pathSheet hB f g k (Or.inl hg)) h h' hmk

end CobordismGeneral.Exchange
