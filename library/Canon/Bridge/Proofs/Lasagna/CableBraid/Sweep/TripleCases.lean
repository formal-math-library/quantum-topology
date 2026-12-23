/-
The stretches of all triple points at which two moving links reverse one pair of neighbours.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.Symm
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.TripleStretch

/-!
# Passages at triple points

If two moving links with one shadow reverse one pair of neighbours in height at a triple point,
this is the pair of the apex for one of the two: the parity of the triple point changes when two
neighbours change their places.  The passage of one gives that of the other.

## Main results

* `CurveFamily.IsWindowed.twin`: windows of a twin;
* `LinkCobordism.HasPassage.of_symm`;
* `LinkCobordism.exists_hasPassage`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

/-- A link with the shadow of a link in general position is in general position. -/
theorem Link.IsGeneric.of_shadow_eq {L L' : Link} (hL : L.IsGeneric)
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (he : ∀ i, L'.shadow (e i) = L.shadow i) :
    L'.IsGeneric := by
  have hp : ∀ p : Fin L'.numComponents × ℝ,
      L'.shadow p.1 = L.shadow (e.symm p.1) := fun p => by rw [← he, e.apply_symm_apply]
  have hinj : ∀ {p q : Fin L'.numComponents × ℝ},
      ((e.symm p.1, p.2) = (e.symm q.1, q.2)) → p = q := fun {p q} hpq =>
    Prod.ext (e.symm.injective (Prod.ext_iff.1 hpq).1) (Prod.ext_iff.1 hpq).2
  refine ⟨fun i t => hp (i, t) ▸ hL.immersed _ t, fun p q r hp₂ hq₂ hr₂ h h' => ?_,
    fun p q hp₂ hq₂ hne h => ?_⟩
  · rw [hp p, hp q] at h
    rw [hp p, hp r] at h'
    exact (hL.double (_, _) (_, _) (_, _) hp₂ hq₂ hr₂ h h').imp hinj (Or.imp hinj hinj)
  · rw [hp p, hp q] at h ⊢
    exact hL.transverse (_, _) (_, _) hp₂ hq₂ (mt hinj hne) h

namespace CurveFamily

variable {F F' : CurveFamily} {e : Fin F.numComponents ≃ Fin F'.numComponents} {τ₀ : ℝ}
  {a b c : Fin F.numComponents × ℝ}

/-- The signs of a twin are those of the moving link. -/
theorem IsShadowTwin.cross_eq (he : F.IsShadowTwin F' e) (τ : ℝ)
    (p q : Fin F.numComponents × ℝ) :
    F'.cross τ (e p.1, p.2) (e q.1, q.2) = F.cross τ p q := by
  have hpl : ∀ i, F'.plane (e i) = F.plane i := fun i => funext (he i)
  simp only [cross, hpl]

/-- Windows of a moving link are windows of a twin, in any numbering. -/
theorem IsWindowed.twin {ι ι' : Type*} {b : ι → Fin F.numComponents × ℝ} {x₀ : ℝ × ℝ} {ρ r : ℝ}
    (h : F.IsWindowed τ₀ b x₀ ρ r) (he : F.IsShadowTwin F' e) (σ : ι' ≃ ι) :
    F'.IsWindowed τ₀ (fun i => (e (b (σ i)).1, (b (σ i)).2)) x₀ ρ r := by
  have hsp : ∀ {p q : Fin F.numComponents × ℝ},
      SameParam (e p.1, p.2) (e q.1, q.2) ↔ SameParam p q := fun {p q} =>
    and_congr_left' e.injective.eq_iff
  have hpl : ∀ i, F'.plane (e i) = F.plane i := fun i => funext (he i)
  have hsurj : ∀ p : Fin F'.numComponents × ℝ, ∃ q : Fin F.numComponents × ℝ,
      (e q.1, q.2) = p := fun p => ⟨(e.symm p.1, p.2), by simp⟩
  refine
    { pos := h.pos
      le_quarter := h.le_quarter
      radius_pos := h.radius_pos
      point := fun i => (he _ _).trans (h.point _)
      sep := fun i j hij u v hu hv hs =>
        h.sep _ _ (σ.injective.ne hij) u v hu hv ((hsp (p := (_, u)) (q := (_, v))).1 hs)
      ends := fun i => by simpa only [hpl] using h.ends (σ i)
      far := fun p q hpq hx => ?_
      out := fun i => ?_
      branch := fun p hp => ?_ }
  · obtain ⟨p, rfl⟩ := hsurj p
    obtain ⟨q, rfl⟩ := hsurj q
    rw [hpl] at hx ⊢
    refine h.far p q ⟨?_, mt hsp.2 hpq.2⟩ hx
    simpa only [hpl] using hpq.1
  · obtain ⟨i, rfl⟩ := e.surjective i
    simpa only [hpl] using h.out i
  · obtain ⟨p, rfl⟩ := hsurj p
    obtain ⟨i, hi⟩ := h.branch p (by simpa only [hpl] using hp)
    exact ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hsp.2 hi⟩

/-- Reversing the two upper branches changes the parity of a triple point. -/
theorem IsTripleAt.tripleParity_twin_swap_top (h : F.IsTripleAt τ₀ a b c)
    (he : F.IsShadowTwin F' e) :
    F'.tripleParity τ₀ (e b.1, b.2) (e a.1, a.2) (e c.1, c.2) = !F.tripleParity τ₀ a b c := by
  have hne := h.cross_ne _ _ h.isMeeting_top_middle
  simp only [tripleParity, he.cross_eq, cross_swap (F := F) τ₀ a b]
  rcases hne.lt_or_gt with hs | hs <;>
    cases decide (0 < F.cross τ₀ a c) <;> cases decide (0 < F.cross τ₀ b c) <;>
      simp [hs, hs.not_gt]

/-- Reversing the two lower branches changes the parity of a triple point. -/
theorem IsTripleAt.tripleParity_twin_swap_bottom (h : F.IsTripleAt τ₀ a b c)
    (he : F.IsShadowTwin F' e) :
    F'.tripleParity τ₀ (e a.1, a.2) (e c.1, c.2) (e b.1, b.2) = !F.tripleParity τ₀ a b c := by
  have hne := h.cross_ne _ _ h.isMeeting_middle_bottom
  simp only [tripleParity, he.cross_eq, cross_swap (F := F) τ₀ b c]
  rcases hne.lt_or_gt with hs | hs <;>
    cases decide (0 < F.cross τ₀ a c) <;> cases decide (0 < F.cross τ₀ a b) <;>
      simp [hs, hs.not_gt]

end CurveFamily

namespace LinkCobordism

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'}
  {F F' : CurveFamily} {e : Fin F.numComponents ≃ Fin F'.numComponents}

/-- A passage of two moving links is one of the two in the other order. -/
theorem HasPassage.of_symm {t t' : ℝ} (he : F.IsShadowTwin F' e)
    (h : HasPassage T' T he.symm t t') : HasPassage T T' he t t' := by
  obtain ⟨ht, ht', D, E, V, W, h⟩ := h
  refine ⟨ht, ht', _, _,
    (V.reversedSwitching (he.symm.shadow_eq ht) (U := V.reversedCrossings (F.link ht) e.symm)
      rfl).drawing,
    (W.reversedSwitching (he.symm.shadow_eq ht') (U := W.reversedCrossings (F.link ht') e.symm)
      rfl).drawing, fun x y hxy hV odd => ?_⟩
  set S := V.reversedSwitching (he.symm.shadow_eq ht)
    (U := V.reversedCrossings (F.link ht) e.symm) rfl
  set S' := W.reversedSwitching (he.symm.shadow_eq ht')
    (U := W.reversedCrossings (F.link ht') e.symm) rfl
  have hS : S.drawing.reversedCrossings (F'.link ht) e = V.reversedCrossings (F.link ht) e.symm :=
    S.back.reversedCrossings_eq
  have hS' : S'.drawing.reversedCrossings (F'.link ht') e =
      W.reversedCrossings (F.link ht') e.symm :=
    S'.back.reversedCrossings_eq
  obtain ⟨x', y', hxy', hW, odd', hodd, hs⟩ := h x y hxy (hS.symm.trans hV) odd
  have key : ∀ U U' (h₀ : V.reversedCrossings (F.link ht) e.symm = U)
      (h₀' : W.reversedCrossings (F.link ht') e.symm = U')
      (h₁ : S.drawing.reversedCrossings (F'.link ht) e = U)
      (h₁' : S'.drawing.reversedCrossings (F'.link ht') e = U'),
      HasPairStretch T' T t t' (V.reversedSwitching (he.symm.shadow_eq ht) h₀)
        (W.reversedSwitching (he.symm.shadow_eq ht') h₀') odd odd' →
      HasPairStretch T T' t t' (S.drawing.reversedSwitching (he.shadow_eq ht) h₁)
        (S'.drawing.reversedSwitching (he.shadow_eq ht') h₁') odd odd' := by
    intro U U' h₀ h₀' h₁ h₁' hs
    subst h₀ h₀'
    exact hs.back
  exact ⟨x', y', hxy', hS'.trans hW, odd', hodd, key _ _ _ hW hV (hS'.trans hW) hs⟩

/-- **A triple point with one pair of neighbours reversed is a passage.** -/
theorem exists_hasPassage
    (hT : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (F.link hτ))
    (hT' : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T'.IsSliceAt τ (F'.link hτ))
    (he : F.IsShadowTwin F' e) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    {a b c : Fin F.numComponents × ℝ} (h : F.IsTripleAt τ₀ a b c) {ρ r : ℝ}
    (hw : F.IsWindowed τ₀ ![a, b, c] (F.plane a.1 (τ₀, a.2)) ρ r)
    (hrest : F.RestsOff τ₀ (openRoundDisc (F.plane a.1 (τ₀, a.2)) r))
    (hrest' : F'.RestsOff τ₀ (openRoundDisc (F.plane a.1 (τ₀, a.2)) r))
    (hgen : ∀ᶠ τ in 𝓝[≠] τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric)
    (hca : F'.height (e c.1) (τ₀, c.2) < F'.height (e a.1) (τ₀, a.2))
    (hrev : F'.height (e b.1) (τ₀, b.2) < F'.height (e c.1) (τ₀, c.2) ∨
      F'.height (e a.1) (τ₀, a.2) < F'.height (e b.1) (τ₀, b.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t t', τ₀ - δ < t ∧ t < τ₀ ∧ τ₀ < t' ∧ t' < τ₀ + δ ∧ HasPassage T T' he t t' := by
  have hgen' : ∀ᶠ τ in 𝓝[≠] τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F'.link hτ).IsGeneric :=
    hgen.mono fun τ hτ h₁ => (hτ h₁).of_shadow_eq e (he.shadow_eq h₁)
  have hback : (∃ t t', τ₀ - δ < t ∧ t < τ₀ ∧ τ₀ < t' ∧ t' < τ₀ + δ ∧
      HasPassage T' T he.symm t t') →
      ∃ t t', τ₀ - δ < t ∧ t < τ₀ ∧ τ₀ < t' ∧ t' < τ₀ + δ ∧ HasPassage T T' he t t' :=
    fun ⟨t, t', h₁, h₂, h₃, h₄, hp⟩ => ⟨t, t', h₁, h₂, h₃, h₄, hp.of_symm he⟩
  rcases hrev with hbc | hab <;> cases hpar : F.tripleParity τ₀ a b c
  · exact exists_hasPassage_of_apex hT hT' he hτ₀ h hw hrest hrest' hgen hca
      (.inl ⟨hpar, hbc⟩) hδ
  · have hw' : F'.IsWindowed τ₀ ![(e a.1, a.2), (e c.1, c.2), (e b.1, b.2)]
        (F.plane a.1 (τ₀, a.2)) ρ r := by
      convert hw.twin he (Equiv.swap (1 : Fin 3) 2) using 1
      funext i
      fin_cases i <;> rfl
    rw [← he a.1 (τ₀, a.2)] at hw' hrest hrest'
    refine hback (exists_hasPassage_of_apex hT' hT he.symm hτ₀ (h.twin_swap_bottom he hca hbc)
      hw' hrest' hrest hgen' ?_ (.inl ⟨?_, ?_⟩) hδ)
    · simpa using h.middle_lt_top
    · rw [h.tripleParity_twin_swap_bottom he, hpar]
      rfl
    · simpa using h.bottom_lt_middle
  · have hw' : F'.IsWindowed τ₀ ![(e b.1, b.2), (e a.1, a.2), (e c.1, c.2)]
        (F.plane a.1 (τ₀, a.2)) ρ r := by
      convert hw.twin he (Equiv.swap (0 : Fin 3) 1) using 1
      funext i
      fin_cases i <;> rfl
    rw [h.isMeeting_top_middle.1, ← he b.1 (τ₀, b.2)] at hw' hrest hrest'
    refine hback (exists_hasPassage_of_apex hT' hT he.symm hτ₀ (h.twin_swap_top he hab hca)
      hw' hrest' hrest hgen' ?_ (.inr ⟨?_, ?_⟩) hδ)
    · simpa using h.bottom_lt_middle
    · rw [h.tripleParity_twin_swap_top he, hpar]
      rfl
    · simpa using h.middle_lt_top
  · exact exists_hasPassage_of_apex hT hT' he hτ₀ h hw hrest hrest' hgen hca
      (.inr ⟨hpar, hab⟩) hδ

end LinkCobordism

end Canon

end
