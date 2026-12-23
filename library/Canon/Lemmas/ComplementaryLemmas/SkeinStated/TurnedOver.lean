/-
A stated tangle in a thickened surface, turned over.
-/
import Canon.Lemmas.Links2.Manifold.InteriorHomeomorph
import Canon.Skein.Stated.Basic

/-!
# A stated tangle turned over

Let `g` be a continuous injection of a surface into itself that carries distinct marked edges into
distinct marked edges. The turn `(x, z) ↦ (g x, -z)` of the thickened surface carries the interior
into the interior and the heights over an edge to their opposites. So it carries a tangle to a
tangle, whose framing at an end goes up when its parameter is run backwards.

## Main results

* `ComplementaryLemmas.TurnedOver.exists_statedTangle`: for every stated tangle there is one whose ribbon
  is the turned ribbon and whose states are the opposite ones.
-/

noncomputable section

open Function Set unitInterval
open scoped Manifold

namespace ComplementaryLemmas.TurnedOver

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The turn `(x, z) ↦ (g x, -z)` of a thickened surface. -/
def turn (g : C(F, F)) : C(F × Icc (-1 : ℝ) 1, F × Icc (-1 : ℝ) 1) where
  toFun x := (g x.1, ⟨-x.2, neg_le_neg x.2.2.2, neg_le.1 x.2.2.1⟩)
  continuous_toFun := by fun_prop

theorem turn_eq_iff {g : C(F, F)} {x y : F × Icc (-1 : ℝ) 1} :
    turn g x = y ↔ y.1 = g x.1 ∧ (y.2 : ℝ) = -x.2 := by
  rw [eq_comm, Prod.ext_iff, Subtype.ext_iff]
  rfl

theorem injective_turn {g : C(F, F)} (hg : Injective g) : Injective (turn g) := fun x y h => by
  obtain ⟨h1, h2⟩ := turn_eq_iff.1 h
  exact Prod.ext (hg h1.symm) (Subtype.ext (neg_injective h2.symm))

theorem band_symm (s : I) : FramedLink.band (σ s) = σ (FramedLink.band s) := by
  refine Subtype.ext ?_
  simp only [FramedLink.band, coe_symm_eq]
  ring

theorem symm_half : σ (⟨1 / 2, by norm_num, by norm_num⟩ : I) = ⟨1 / 2, by norm_num, by norm_num⟩ :=
  Subtype.ext (by norm_num)

variable {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]

/-- The image of a tangle under the turn, with the framing of its arcs run backwards. -/
def tangle {g : C(F, F)} (hg : Injective g) {τ : S.Edge → S.Edge} (hτ : Injective τ)
    (h : ∀ b t, g (S.edge b t) ∈ range (S.edge (τ b))) (L : S.Tangle) : S.Tangle where
  link := ⟨L.link.ι, fun k => (turn g).comp (L.link.toFun k),
    (injective_turn hg).comp L.link.injective⟩
  κ := L.κ
  arc a := (turn g).comp ((L.arc a).comp ⟨fun y => (σ y.1, y.2), by fun_prop⟩)
  injective p q e := by
    have e' : (p.1, σ p.2.1, p.2.2) = (q.1, σ q.2.1, q.2.2) := L.injective (injective_turn hg e)
    simpa [Prod.ext_iff] using e'
  disjoint k x a y e := L.disjoint k x a _ (injective_turn hg e)
  link_mem k x := Manifold.isInteriorPoint_of_injective rfl (turn g).continuous (injective_turn hg)
    (L.link_mem k x)
  arc_mem a y h0 h1 := Manifold.isInteriorPoint_of_injective rfl (turn g).continuous
    (injective_turn hg) (L.arc_mem a (σ y.1, y.2) h0 h1)
  end_mem a e s := by
    obtain ⟨⟨b, t, ht⟩, hz⟩ := L.end_mem a e (σ s)
    exact ⟨⟨τ b, (congrArg g ht ▸ h b t :)⟩, (abs_neg _).trans_lt hz⟩
  end_vertical a e s := congrArg g ((L.end_vertical a e _).trans (L.end_vertical a e _).symm)
  end_up a e s s' hs := neg_lt_neg (L.end_up a e (symm_lt_symm.2 hs))
  heights_ne a e a' e' b hne hb hb' s s' heq := by
    have key : ∀ a e, g (L.arc a (σ ⟨1 / 2, by norm_num, by norm_num⟩, cond e 1 0,
        ⟨1 / 2, by norm_num, by norm_num⟩)).1 ∈ range (S.edge b) → ∃ c, τ c = b ∧
        (L.arc a (⟨1 / 2, by norm_num, by norm_num⟩, cond e 1 0,
          ⟨1 / 2, by norm_num, by norm_num⟩)).1 ∈ range (S.edge c) := by
      intro a e ha
      rw [symm_half] at ha
      obtain ⟨⟨c, t, ht⟩, -⟩ := L.end_mem a e ⟨1 / 2, by norm_num, by norm_num⟩
      obtain ⟨u, hu⟩ := h c t
      obtain ⟨v, hv⟩ := ha
      refine ⟨c, ?_, t, ht⟩
      exact congrArg Prod.fst (S.injective (a₁ := (τ c, u)) (a₂ := (b, v))
        (hu.trans ((congrArg g ht).trans hv.symm)))
    obtain ⟨c, hc, hac⟩ := key a e hb
    obtain ⟨c', hc', hac'⟩ := key a' e' hb'
    obtain rfl : c = c' := hτ (hc.trans hc'.symm)
    refine L.heights_ne a e a' e' c hne hac hac' (σ s) (σ s') ?_
    rw [band_symm, band_symm]
    exact Subtype.ext (neg_injective (congrArg Subtype.val heq))

theorem tangle_arc {g : C(F, F)} (hg : Injective g) {τ : S.Edge → S.Edge} (hτ : Injective τ)
    (h : ∀ b t, g (S.edge b t) ∈ range (S.edge (τ b))) (L : S.Tangle) (a : L.κ) (s : I)
    (y : I × I) : (tangle hg hτ h L).arc a (FramedLink.band (σ s), y) =
      turn g (L.arc a (FramedLink.band s, y)) := by
  rw [band_symm]
  exact congrArg (fun r => turn g (L.arc a (r, y))) (symm_symm _)

/-- **A stated tangle can be turned over.** Its ribbon is carried along by `(x, z) ↦ (g x, -z)` and
its states are switched. -/
theorem exists_statedTangle (g : F ≃ₜ F) {τ : S.Edge → S.Edge} (hτ : Injective τ)
    (h : ∀ b t, g (S.edge b t) ∈ range (S.edge (τ b))) (L : S.StatedTangle) :
    ∃ L' : S.StatedTangle,
      L'.ribbon = {y | ∃ x ∈ L.ribbon, y.1 = g x.1 ∧ (y.2 : ℝ) = -x.2} ∧
      ∀ y v, L'.HasState y v ↔ ∃ x, L.HasState x (-v) ∧ y.1 = g x.1 ∧ (y.2 : ℝ) = -x.2 := by
  have arc := tangle_arc (g := ⟨g, g.continuous⟩) g.injective hτ h L.toTangle
  refine ⟨⟨tangle (g := ⟨g, g.continuous⟩) g.injective hτ h L.toTangle, fun a e => -L.state a e⟩,
    Set.ext fun y => ⟨?_, ?_⟩, fun y v => ⟨?_, ?_⟩⟩
  · rintro (⟨k, θ, s, rfl⟩ | ⟨a, s, t, rfl⟩)
    · exact ⟨_, Or.inl ⟨k, θ, s, rfl⟩, rfl, rfl⟩
    · obtain ⟨s, rfl⟩ := symm_involutive.surjective s
      exact ⟨_, Or.inr ⟨a, s, t, rfl⟩, turn_eq_iff.1 (arc a s _).symm⟩
  · rintro ⟨x, ⟨k, θ, s, rfl⟩ | ⟨a, s, t, rfl⟩, hy⟩
    · exact Or.inl ⟨k, θ, s, turn_eq_iff.2 hy⟩
    · exact Or.inr ⟨a, σ s, t, (arc a s _).trans (turn_eq_iff.2 hy)⟩
  · rintro ⟨a, e, s, rfl, rfl⟩
    obtain ⟨s, rfl⟩ := symm_involutive.surjective s
    exact ⟨_, ⟨a, e, s, rfl, (neg_neg _).symm⟩, turn_eq_iff.1 (arc a s _).symm⟩
  · rintro ⟨x, ⟨a, e, s, rfl, hv⟩, hy⟩
    exact ⟨a, e, σ s, (arc a s _).trans (turn_eq_iff.2 hy), neg_eq_iff_eq_neg.2 hv⟩

end ComplementaryLemmas.TurnedOver
