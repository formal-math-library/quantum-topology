/-
Gaussian averages of series with a quadratic exponent.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Exponent
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Parameters

/-!
# Averages of series with a quadratic exponent

If the exponent of a series couples the lines to nothing else, the Gaussian average over the lines
has the exponent that is left on the parameters.

## Main results

* `FieldTheoryResults.BVBFV.HasShortLists.exists_isSeriesExpectation`: averages exist.
* `FieldTheoryResults.BVBFV.HasExponent.average`: their exponent.
-/

open BVBFV QuantisationTheory.BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {G : GradedSpace.{0}} {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
  {p : G.Point → Prop} {A F g R : List (G.prod (lineSpace de)).Point → StateRing}
  {Ψ : List G.Point → StateRing}

/-- **A functional with short lists of lines has an average.** -/
theorem HasShortLists.exists_isSeriesExpectation (hg : HasShortLists IsLine g) :
    ∃ Ψ, IsSeriesExpectation de q G g Ψ :=
  ⟨fun l => PowerSeries.mk fun K => ∑ᶠ j : ℕ,
      hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j * PowerSeries.coeff K
        ((seriesContraction de q G)^[j] g (l.map (parameter de G))),
    fun l K => ⟨by
      have h := eventually_coeff_iterate_seriesContraction (q := q) hg (l.map (parameter de G)) K
      rw [← Nat.cofinite_eq_atTop] at h
      exact Filter.eventually_cofinite.1 h, PowerSeries.coeff_mk _ _⟩⟩

/-- The restriction of a formal function to the parameters. -/
theorem comp_parameter_mem (hg : g ∈ formalFunctions (G.prod (lineSpace de)) StateRing) :
    (fun l => g (l.map (parameter de G))) ∈ formalFunctions G StateRing :=
  ⟨fun pre post i v v' => by
    simp only [List.map_append, List.map_cons]
    exact hg.1 (pre.map (parameter de G)) (post.map (parameter de G)) (Sum.inl i) v v',
  fun pre post i c v => by
    simp only [List.map_append, List.map_cons]
    exact hg.2.1 (pre.map (parameter de G)) (post.map (parameter de G)) (Sum.inl i) c v,
  fun pre post x y => by
    simp only [List.map_append, List.map_cons]
    exact hg.2.2 (pre.map (parameter de G)) (post.map (parameter de G)) (parameter de G x)
      (parameter de G y)⟩

/-- An average vanishes where the functional does behind every list of lines. -/
theorem coeff_eq_zero_of_isSeriesExpectation (h : IsSeriesExpectation de q G R Ψ) {K : ℕ}
    {l : List G.Point} (hl : ∀ rs : List (Fin m), PowerSeries.coeff K
      (R (rs.map (unitLine de G) ++ l.map (parameter de G))) = 0) :
    PowerSeries.coeff K (Ψ l) = 0 := by
  rw [(h l K).2]
  exact finsum_eq_zero_of_forall_eq_zero fun j => mul_eq_zero_of_right _
    (coeff_iterate_seriesContraction_eq_zero de q G R K j fun rs _ => hl rs)

/-- A function that vanishes on pairs with a line, and on other lists than pairs, is one of the
parameters. -/
theorem eq_comap_forgetLines (hR : R ∈ formalFunctions (G.prod (lineSpace de)) StateRing)
    (h2 : ∀ l, l.length ≠ 2 → R l = 0) (hl : ∀ x y, IsLine x → R [x, y] = 0) :
    R = comap (forgetLines de G) fun l => R (l.map (parameter de G)) := by
  funext l
  by_cases h : ∃ x ∈ l, Sum.isRight x.1 = true
  · rw [comap_forgetLines_eq_zero de G _ l h]
    by_cases hlen : l.length = 2
    · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hlen
      obtain ⟨z, hz, hz'⟩ := h
      rcases List.mem_pair.1 hz with rfl | rfl
      · exact hl _ _ hz'
      · exact (hR.2.2 [] [] x z).trans ((congrArg _ (hl z x hz')).trans (mul_zero _))
    · exact h2 l hlen
  · obtain ⟨k, rfl⟩ : ∃ k : List G.Point, k.map (parameter de G) = l := by
      refine ⟨l.filterMap fun x => match x with
        | ⟨Sum.inl i, v⟩ => some ⟨i, v⟩
        | ⟨Sum.inr _, _⟩ => none, ?_⟩
      induction l with
      | nil => rfl
      | cons x l ih =>
        obtain ⟨i | r, v⟩ := x
        · exact congrArg _ (ih fun ⟨y, hy, hy'⟩ => h ⟨y, List.mem_cons_of_mem _ hy, hy'⟩)
        · exact absurd ⟨_, List.mem_cons_self, rfl⟩ h
    rw [comap_forgetLines_map_parameter]

/-- **The average of a series whose exponent couples the lines to nothing else** has the exponent
that is left on the parameters. -/
theorem HasExponent.average (h : HasExponent (IsMarked p) A F)
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (hA : ∀ x y, IsLine x → (A - seriesQuadratic de q G) [x, y] = 0)
    (hF : F = mul (exp (seriesQuadratic de q G)) g) (hΨ : IsSeriesExpectation de q G g Ψ) :
    HasExponent p (fun l => A (l.map (parameter de G))) Ψ := by
  have hdeg : HasDegree 0 fun l : List G.Point => A (l.map (parameter de G)) := fun l hl =>
    h.hasDegree _ (by rwa [GradedSpace.listDegree, List.map_map])
  refine ⟨comp_parameter_mem h.mem, fun l hl => h.eq_zero _ (by rwa [List.length_map]), hdeg,
    fun x y => h.real _ _, fun x y hx => h.unmarked _ _ hx, ?_⟩
  obtain ⟨R, hR, hs, hR0, rfl⟩ := h.exists_factor hq hF
  obtain ⟨Φ, hΦ⟩ := (hs.mono fun _ => isMarked_of_isLine).exists_isSeriesExpectation (q := q)
  have hmark : ∀ (rs : List (Fin m)) (l : List G.Point), (∀ x ∈ l, p x) →
      ∀ x ∈ rs.map (unitLine de G) ++ l.map (parameter de G), IsMarked p x := fun rs l hl x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      trivial
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hl y hy
  refine ⟨Φ, mem_of_isSeriesExpectation hR hΦ, fun K l => ?_, fun l hl hl' => ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hs K (l.map (parameter de G))
    refine ⟨B, fun res hres hlen => coeff_eq_zero_of_isSeriesExpectation hΦ fun rs => ?_⟩
    rw [List.map_append, ← List.append_assoc]
    exact hB _ (hmark rs res hres) (by
      rw [List.length_append, List.length_map, List.length_map]; omega)
  · exact coeff_eq_zero_of_isSeriesExpectation hΦ fun rs => hR0 _ (by simp [hl]) (hmark rs l hl')
  · have h1 := eq_comap_forgetLines (sub_mem h.mem (seriesQuadratic_mem fun r s => (hq r s).1))
      (fun l hl => by rw [Pi.sub_apply, h.eq_zero l hl, seriesQuadratic_eq_zero de G q l hl,
        sub_zero]) hA
    have h2 : (fun l : List G.Point => (A - seriesQuadratic de q G) (l.map (parameter de G))) =
        fun l => A (l.map (parameter de G)) := funext fun l => by
      rw [Pi.sub_apply, sub_eq_self]
      rcases l with _ | ⟨x, l⟩ <;> rfl
    rw [h2] at h1
    have h3 := twist_eq_self_of_hasDegree hdeg
    rw [h1, ← comap_exp _ h3] at hΨ
    have h4 := isSeriesExpectation_mul (twist_exp h3) hΦ
    exact funext fun l => PowerSeries.ext fun K => (hΨ l K).2.trans (h4 l K).2.symm

/-- At order zero the average has the constant of the series. -/
theorem HasExponent.coeff_zero_average (h : HasExponent (IsMarked p) A F)
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (hA : ∀ x y, IsLine x → (A - seriesQuadratic de q G) [x, y] = 0)
    (hF : F = mul (exp (seriesQuadratic de q G)) g) (hΨ : IsSeriesExpectation de q G g Ψ) :
    PowerSeries.coeff 0 (Ψ []) = PowerSeries.coeff 0 (F []) := by
  have h1 := congrFun hF []
  rw [mul_nil, exp_nil, one_mul] at h1
  rw [h1, (hΨ [] 0).2, finsum_eq_single _ 0 fun j hj => mul_eq_zero_of_right _
    (coeff_iterate_seriesContraction_eq_zero de q G g 0 j fun rs hrs => ?_)]
  · simp [hbarMonomial]
  · obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil (l := rs) (by rintro rfl; simp at hrs; omega)
    refine h.coeff_zero_eq_zero hq hF hA (fun x hx => ?_) ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ((List.mem_append.1 hx).resolve_right (by simp))
    trivial

end FieldTheoryResults.BVBFV
