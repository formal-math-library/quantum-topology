import Canon.CobordismSingularities.Proofs.Excision.Product.NormalProduct

/-!
# The components of normal defects

Near a point of the family the foot of a normal defect is the only normal foot.  So when, near a
point, the component in one piece of the fibre space of a point of the family can be exchanged
with that of another point and back, the components in this piece of the values of the defect at
two points with the same component agree.

## Main definitions

* `CobordismSingularities.Product.exchange i π a y e`: the point `y` with the component of `e`.

## Main results

* `CobordismSingularities.Product.IsNormalDefect.eventually_unique_foot`
* `CobordismSingularities.Product.IsNormalDefect.eventually_proj_eq`
-/

open Set Filter HigherBord Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Product

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {β : E →L[ℝ] E →L[ℝ] ℝ} {S W : Set (E × V)} {g : E × V → E}

/-- Near a point of the family the foot of a normal defect is the only normal foot. -/
theorem IsNormalDefect.eventually_unique_foot (hβ : ∀ v, v ≠ 0 → 0 < β v v)
    (hS : IsFibrewiseSubmanifold n S) (h : IsNormalDefect β S g W) {p : E × V} (hp : p ∈ S) :
    ∀ᶠ x : (E × V) × E in 𝓝 (p, p.1), (x.2, x.1.2) ∈ S →
      IsNormalAt β S (x.2, x.1.2) (x.1.1 - x.2) → g x.1 = x.1.1 - x.2 := by
  obtain ⟨g₀, W₀, hW₀, hpW₀, -, -, huniq, -⟩ := exists_localNormalDefect hβ hS hp
  have hev : ∀ᶠ q in 𝓝 p, q ∈ W ∧ q ∈ W₀ ∧ (q.1 - g q, q.2) ∈ W₀ :=
    (h.isOpen.eventually_mem (h.subset hp)).and ((hW₀.eventually_mem hpW₀).and
      ((h.tendsto_foot hp).eventually (hW₀.eventually_mem hpW₀)))
  filter_upwards [(continuous_fst.tendsto (p, p.1)).eventually hev,
    (continuous_snd.prodMk continuous_fst.snd).continuousAt.eventually_mem
      (hW₀.mem_nhds hpW₀)] with x hx hy hyS hn
  have h1 := huniq x.1 hx.2.1 _ hx.2.2 (h.foot_mem _ hx.1)
    (by rw [sub_sub_cancel]; exact h.isNormalAt _ hx.1)
  rw [sub_sub_cancel] at h1
  exact h1.symm.trans (huniq x.1 hx.2.1 _ hy hyS hn)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- An affine map which carries, near a point, one member into another carries its tangent
vectors into tangent vectors. -/
theorem map_mem_span_tangentConeAt_of_eventually (L : E →L[ℝ] E) (c : E) {M M' : Set E}
    {x v : E} (h : ∀ᶠ e in 𝓝 x, e ∈ M → L e + c ∈ M')
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ M x)) :
    L v ∈ Submodule.span ℝ (tangentConeAt ℝ M' (L x + c)) := by
  obtain ⟨N, hN, hMN⟩ := h.exists_mem
  have hle : Submodule.span ℝ (tangentConeAt ℝ M x) ≤
      (Submodule.span ℝ (tangentConeAt ℝ M' (L x + c))).comap L.toLinearMap := by
    refine Submodule.span_le.2 fun w hw ↦ Submodule.subset_span ?_
    rw [← tangentConeAt_inter_nhds hN] at hw
    exact tangentConeAt_mono (by rintro _ ⟨e, he, rfl⟩; exact hMN e he.2 he.1)
      ((L.hasFDerivAt.add_const c).hasFDerivWithinAt.mapsTo_tangent_cone hw)
  exact hle hv

variable {ι : Type} [Fintype ι] {F : ι → Type} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] {i : ∀ a, F a →L[ℝ] E} {π : ∀ a, E →L[ℝ] F a}

variable (i π) in
/-- The point `y` with the component in the piece `a` of `e`. -/
def exchange (a : ι) (y e : E) : E :=
  y + i a (π a (e - y))

omit [FiniteDimensional ℝ E] in
/-- The component of an exchanged point. -/
theorem proj_exchange (hs : IsSplitting i π) (a : ι) (y e : E) :
    π a (exchange i π a y e) = π a e := by
  rw [exchange, map_add, hs.proj_incl, map_sub, add_sub_cancel]

omit [FiniteDimensional ℝ E] in
/-- The other components of an exchanged point. -/
theorem proj_exchange_of_ne (hs : IsSplitting i π) {a b : ι} (hab : b ≠ a) (y e : E) :
    π b (exchange i π a y e) = π b y := by
  rw [exchange, map_add, hs.proj_incl_of_ne b a hab, add_zero]

/-- **Exchanged feet.**  When the components in a piece of two points agree and, near the point
that exchanges their feet, exchanging with either foot stays in the family, the components in
the piece of the values of the defect agree. -/
theorem IsNormalDefect.eventually_proj_eq (hβ : ∀ v, v ≠ 0 → 0 < β v v)
    (hS : IsFibrewiseSubmanifold n S) (h : IsNormalDefect β S g W) (hs : IsSplitting i π)
    {βa : ∀ a, F a →L[ℝ] F a →L[ℝ] ℝ} (hβa : ∀ x y, β x y = ∑ a, βa a (π a x) (π a y))
    (a : ι) {p : E × V} (hp : p ∈ S) :
    ∀ᶠ x : (E × V) × E in 𝓝 (p, p.1), ∀ q' ∈ W,
      x.2 = exchange i π a (x.1.1 - g x.1) (q'.1 - g q') → π a x.1.1 = π a q'.1 →
      (x.2, x.1.2) ∈ S →
      (∀ᶠ e in 𝓝 x.2, (e, x.1.2) ∈ S → (exchange i π a (q'.1 - g q') e, q'.2) ∈ S) →
      (∀ᶠ e in 𝓝 x.2, (e, x.1.2) ∈ S → (exchange i π a e (x.1.1 - g x.1), x.1.2) ∈ S) →
      π a (g x.1) = π a (g q') := by
  filter_upwards [h.eventually_unique_foot hβ hS hp,
    (continuous_fst.tendsto (p, p.1)).eventually (h.isOpen.eventually_mem (h.subset hp))] with
    ⟨q, y⟩ huniq hqW q' hq' hy heq hyS hA hB
  dsimp only at huniq hqW hy heq hyS hA hB ⊢
  set y₁ := q.1 - g q
  set y₂ := q'.1 - g q'
  -- the candidate has the component of the other foot and the others of its own
  have hga : π a (q.1 - y) = π a (g q') := by
    rw [hy, map_sub, proj_exchange hs, map_sub, heq, sub_sub_cancel]
  have hgb : ∀ b, b ≠ a → π b (q.1 - y) = π b (g q) := fun b hb ↦ by
    rw [hy, map_sub, proj_exchange_of_ne hs hb, map_sub, sub_sub_cancel]
  have hn : IsNormalAt β S (y, q.2) (q.1 - y) := fun v hv ↦ by
    have h₁ : i a (π a v) ∈
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q'.2) ∈ S} y₂) := by
      have hy₂ : (i a).comp (π a) y + (y₂ - i a (π a y₂)) = y₂ := by
        rw [ContinuousLinearMap.comp_apply, hy, proj_exchange hs, add_sub_cancel]
      have := map_mem_span_tangentConeAt_of_eventually ((i a).comp (π a)) (y₂ - i a (π a y₂))
        (M := {e | (e, q.2) ∈ S}) (M' := {e | (e, q'.2) ∈ S}) (hA.mono fun e he heS ↦ ?_) hv
      · rwa [hy₂] at this
      · show ((i a).comp (π a) e + (y₂ - i a (π a y₂)), q'.2) ∈ S
        convert he heS using 2
        simp only [exchange, ContinuousLinearMap.comp_apply, map_sub]
        abel
    have h₂ : v - i a (π a v) ∈
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} y₁) := by
      have hy₁ : (1 - (i a).comp (π a)) y + i a (π a y₁) = y₁ := by
        show y - i a (π a y) + i a (π a y₁) = y₁
        simp only [hy, exchange, map_add, map_sub, hs.proj_incl]
        abel
      have := map_mem_span_tangentConeAt_of_eventually (1 - (i a).comp (π a)) (i a (π a y₁))
        (M := {e | (e, q.2) ∈ S}) (M' := {e | (e, q.2) ∈ S}) (hB.mono fun e he heS ↦ ?_) hv
      · rwa [hy₁] at this
      · show ((1 - (i a).comp (π a)) e + i a (π a y₁), q.2) ∈ S
        convert he heS using 2
        show e - i a (π a e) + i a (π a y₁) = _
        simp only [exchange, map_sub]
        abel
    have e₁ := h.isNormalAt q' hq' _ h₁
    have e₂ := h.isNormalAt q hqW _ h₂
    classical
    rw [hβa, Finset.sum_eq_single a] at e₁
    · rw [hβa, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      rw [hβa, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        show π a (v - i a (π a v)) = 0 by rw [map_sub, hs.proj_incl, sub_self], map_zero,
        _root_.zero_apply, zero_add] at e₂
      rw [hga]
      rw [hs.proj_incl] at e₁
      refine (congrArg₂ (· + ·) e₁ ?_).trans (add_zero 0)
      rw [← e₂]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hgb b (Finset.ne_of_mem_erase hb), map_sub,
        hs.proj_incl_of_ne b a (Finset.ne_of_mem_erase hb), sub_zero]
    · exact fun b _ hb ↦ by simp [hs.proj_incl_of_ne b a hb]
    · simp
  rw [huniq hyS hn]
  exact hga

end CobordismSingularities.Product
