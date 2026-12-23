/-
Links without crossings are embedded curves of the punctured surface.
-/
import Canon.Skein.RogerYang.Simple

/-!
# Multicurves without crossings

A multicurve of Moon and Wong is a map `α` from circles and closed intervals to the closed surface
`Sbar` that sends exactly the ends of the intervals to the punctures.  It has no crossing when
nothing is covered twice in the punctured surface `Sbar \ V`.  The links of
`Skein.RogerYang.Link.IsCrossingless` are the vertically framed ones over such multicurves: the
restriction of `α` to what lies over `Sbar \ V` is a closed embedding.

## Main results

* `Checks.RogerYang.existsUnique_multicurve`: the multicurve below a link.
* `Checks.RogerYang.isCrossingless_iff_isClosedEmbedding`: the agreement.
-/

open scoped Manifold ContDiff
open Set Topology Skein Skein.RogerYang

noncomputable section

namespace Checks.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- The map `α` from circles and intervals to the closed surface is the multicurve of the cores of
the bands `c` and `a`. -/
def IsMulticurveOf (α : C((Fin n × Circle) ⊕ (Fin m × Icc (0 : ℝ) 1), Sbar))
    (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ) : Prop :=
  (∀ i s, α (.inl (i, Circle.exp (2 * Real.pi * s))) = (c i (s, 0)).1) ∧
    ∀ j t, α (.inr (j, t)) = (a j (t, 0)).1

/-- Every generalized framed link lies over one multicurve. -/
theorem existsUnique_multicurve (hp : IsLinkParam V c a) : ∃! α, IsMulticurveOf α c a := by
  have hq : IsQuotientMap fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).comp
      (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isQuotientMap
  let q : C(ℝ, Circle) := ⟨_, hq.continuous⟩
  have hper : ∀ i s (k : ℤ), c i (s + k, 0) = c i (s, 0) := fun i s k => by
    have : Function.Periodic (fun s => c i (s, 0)) 1 := fun s => hp.1.2.1 i s 0
    simpa using this.int_mul k s
  let γ : Fin n → C(ℝ, Sbar) := fun i => ⟨fun s => (c i (s, 0)).1, continuous_fst.comp
    ((hp.1.1 i).continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hγ : ∀ i, Function.FactorsThrough (γ i) q := fun i s s' e => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
    have : s = s' + k := mul_left_cancel₀ Real.two_pi_pos.ne' (hk.trans (by ring))
    show (c i (s, 0)).1 = (c i (s', 0)).1
    rw [this, hper]
  let β : Fin n → C(Circle, Sbar) := fun i => IsQuotientMap.lift (f := q) hq (γ i) (hγ i)
  have hβ : ∀ i s, β i (Circle.exp (2 * Real.pi * s)) = (c i (s, 0)).1 := fun i s =>
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := q) hq (γ i) (hγ i)) s
  refine ⟨⟨Sum.elim (fun p => β p.1 p.2) fun p => (a p.1 (p.2, 0)).1, ?_⟩, ⟨hβ, fun _ _ => rfl⟩,
    fun α hα => ?_⟩
  · refine Continuous.sumElim (continuous_prod_of_discrete_left.2 fun i => (β i).continuous)
      (continuous_prod_of_discrete_left.2 fun j => continuous_fst.comp
        ((hp.2.2.1 j).continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
          fun t => ⟨t.2, by norm_num, by norm_num⟩))
  · refine ContinuousMap.ext fun x => ?_
    rcases x with ⟨i, z⟩ | ⟨j, t⟩
    · obtain ⟨s, rfl⟩ := hq.surjective z
      exact (hα.1 i s).trans (hβ i s).symm
    · exact hα.2 j t

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {L : Link V}

/-- **No crossing in the punctured surface.**  A vertically framed link is crossingless exactly
when its multicurve, restricted to what lies over the punctured surface, is a closed embedding of
circles and open intervals. -/
theorem isCrossingless_iff_isClosedEmbedding (hp : IsLinkParam V c a)
    (hL : L.1 = bandSystemSet c a) (hc : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = (c i (s, 0)).1)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 = (a j (p.1, 0)).1)
    {α : C((Fin n × Circle) ⊕ (Fin m × Icc (0 : ℝ) 1), Sbar)} (hα : IsMulticurveOf α c a) :
    L.IsCrossingless c a ↔ IsClosedEmbedding (Vᶜ.restrictPreimage α) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hr : ∀ t : Icc (0 : ℝ) 1, ((t : ℝ), (0 : ℝ)) ∈ bandRect :=
    fun t => ⟨t.2, by norm_num, by norm_num⟩
  have hexp : ∀ z : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z := fun z =>
    ⟨Complex.arg z / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  -- the points of the domain lift to points of the cores, and different ones to different ones
  have hcore : ∃ l : (Fin n × Circle) ⊕ (Fin m × Icc (0 : ℝ) 1) → Sbar × ℝ,
      Function.Injective l ∧ (∀ x, (l x).1 = α x) ∧
        range l = (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 := by
    choose g hg using hexp
    have hgs : ∀ i s, c i (g (Circle.exp (2 * Real.pi * s)), 0) = c i (s, 0) := fun i s => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hg (Circle.exp (2 * Real.pi * s)))
      have h1 : g (Circle.exp (2 * Real.pi * s)) = s + k :=
        mul_left_cancel₀ Real.two_pi_pos.ne' (hk.trans (by ring))
      have h2 : Function.Periodic (fun s => c i (s, 0)) 1 := fun s => hp.1.2.1 i s 0
      rw [h1]
      simpa using h2.int_mul k s
    refine ⟨Sum.elim (fun p => c p.1 (g p.2, 0)) fun p => a p.1 (p.2, 0), ?_, ?_, ?_⟩
    · rintro (⟨i, z⟩ | ⟨j, t⟩) (⟨i', z'⟩ | ⟨j', t'⟩) e
      · obtain ⟨rfl, -, k, hk⟩ := hp.1.2.2.2.1 i i' _ _ _ _ h0 h0 e
        rw [← hg z, ← hg z', hk, mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (k : ℝ),
          Circle.exp_int_mul_two_pi, mul_one]
      · exact absurd (mem_iUnion.2 ⟨j', mem_image_of_mem _ (hr t')⟩)
          (disjoint_left.1 hp.2.2.2.2.2.2.2.2 (show _ ∈ bandSet c from ⟨i, g z, 0, h0, e⟩))
      · exact absurd (mem_iUnion.2 ⟨j, mem_image_of_mem _ (hr t)⟩)
          (disjoint_left.1 hp.2.2.2.2.2.2.2.2 (show _ ∈ bandSet c from ⟨i', g z', 0, h0, e.symm⟩))
      · obtain ⟨rfl, ht⟩ := hp.2.2.2.2.1 j j' _ (hr t) _ (hr t') e
        rw [Subtype.ext (congrArg Prod.fst ht)]
    · rintro (⟨i, z⟩ | ⟨j, t⟩)
      · exact (hα.1 i (g z)).symm.trans (by rw [hg])
      · exact (hα.2 j t).symm
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨i, z⟩ | ⟨j, t⟩, rfl⟩
        exacts [.inl (mem_iUnion.2 ⟨i, _, rfl⟩), .inr (mem_iUnion.2 ⟨j, t, t.2, rfl⟩)]
      · rintro x (hx | hx)
        · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
          exact ⟨.inl (i, Circle.exp (2 * Real.pi * s)), hgs i s⟩
        · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
          exact ⟨.inr (j, ⟨t, ht⟩), rfl⟩
  obtain ⟨l, hl, hlα, hrange⟩ := hcore
  have key : (∀ x ∈ range l, ∀ y ∈ range l, x.1 = y.1 → x.1 ∉ V → x = y) ↔
      Function.Injective (Vᶜ.restrictPreimage α) := by
    constructor
    · rintro h ⟨x, hx⟩ ⟨y, hy⟩ e
      have e' : α x = α y := congrArg Subtype.val e
      exact Subtype.ext
        (hl (h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ (by rw [hlα, hlα, e']) (by rw [hlα]; exact hx)))
    · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e hV
      rw [hlα, hlα] at e
      rw [hlα] at hV
      exact congrArg l (congrArg Subtype.val
        (@h ⟨x, hV⟩ ⟨y, fun h => hV (e.symm ▸ h)⟩ (Subtype.ext e)))
  have hcl : IsClosedEmbedding (Vᶜ.restrictPreimage α) ↔
      Function.Injective (Vᶜ.restrictPreimage α) :=
    ⟨fun h => h.injective, fun h => .of_continuous_injective_isClosedMap
      (α.continuous.restrictPreimage) h (α.continuous.isClosedMap.restrictPreimage _)⟩
  rw [hcl, ← key, hrange]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨hp, hL, hc, ha, h⟩⟩

end Checks.RogerYang
