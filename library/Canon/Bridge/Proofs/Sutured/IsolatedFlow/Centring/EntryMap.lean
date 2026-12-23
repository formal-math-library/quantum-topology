/-
A map to the circle on the diagram that reads integers on the middle upper circles.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetFoot
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.KnotFloer.GenusDetection.CutOffMap
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# The map read next to the entries of the sheet

On a section that is the open part of a compact piece of the side let the middle lower circles
end where the sign is positive and the middle upper ones where it is negative, and let integers on
the saddles be the exponents of a product of dual maps of the lower circles that has a logarithm
on the section.  Then the diagram less the feet of the finitely many sutures of the piece has a
map to the circle which has degree zero along the section, along the lower circles and along the
upper circles off the middle, and the given integers along the middle upper circles.  It is the
exponential of the jumping integer times a function that is one next to the entries.

## Main results

* `Canon.Sutured.FilledFlow.Reading.exists_entryMap`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.FilledFlow

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s}

namespace Reading

variable {G : FilledFlow K F} {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface}
  (R : G.Reading D z)

/-- **The map read next to the entries.** -/
theorem exists_entryMap {T : Knot.Tube K} {r : ℝ} (he : IsExteriorSide T r h s)
    {S K' : Set M.carrier} (hS : F.IsSection S) (hK' : IsCompact K')
    (hSK : ∀ x, x ∈ S ↔ x ∈ K' ∧ 0 < h x) (hK'h : ∀ x ∈ K', 0 ≤ h x)
    {κ : Type*} [Fintype κ] (q : κ → D.Surface) {rA rB : κ → Fin D.d}
    (hq : ∀ k, (∃ p ∈ S, R.back p = q k) ∧ q k ∈ range (D.lower (rA k)) ∧
      q k ∈ range (D.upper (rB k)))
    (hlowS : ∀ p ∈ S, ∀ a, R.back p ∈ range (D.lower a) → a ∈ range rA)
    (hupS : ∀ p ∈ S, ∀ b, R.back p ∈ range (D.upper b) → b ∈ range rB)
    (hcross : ∀ p ∈ S, ∀ j k, R.back p ∈ range (D.lower (rA j)) →
      R.back p ∈ range (D.upper (rB k)) → j = k ∧ R.back p = q k)
    (hout : ∀ k, ∀ x ∈ closure {p | p ∈ S ∧ R.back p ∈ range (D.lower (rA k))},
      h x = 0 → 0 < s x)
    (hin : ∀ k, ∀ x ∈ closure {p | p ∈ S ∧ R.back p ∈ range (D.upper (rB k))},
      h x = 0 → s x < 0)
    {u : Fin D.d → C(D.Surface, Circle)} (hu : ∀ a x, u a x = -1 ↔ x ∈ range (D.lower a))
    {ν : D.Surface → ℤˣ}
    (hsign : ∀ a b t θ, D.lower a t = D.upper b (Circle.exp θ) → ∀ᶠ w in 𝓝[≠] θ,
      ((ν (D.lower a t) : ℤ) : ℝ) * (w - θ) * (u a (D.upper b (Circle.exp w)) : ℂ).im < 0)
    (l : κ → ℤ) (ℓ : C(S, ℝ))
    (hℓ : ∀ p : S, Circle.exp (ℓ p) = ∏ k, u (rA k) (R.back p) ^ (l k * ν (q k))) :
    ∃ Z : C(↥(R.back '' {x ∈ K' | h x = 0 ∧ s x = 0})ᶜ, Circle),
      (∀ γ : C(Circle, ↥(R.back '' {x ∈ K' | h x = 0 ∧ s x = 0})ᶜ),
        (∀ t, (γ t : D.Surface) ∈ R.back '' S) → Circle.degree (Z.comp γ) = 0) ∧
      (∀ a (γ : C(Circle, ↥(R.back '' {x ∈ K' | h x = 0 ∧ s x = 0})ᶜ)),
        (∀ t, (γ t : D.Surface) = D.lower a t) → Circle.degree (Z.comp γ) = 0) ∧
      (∀ b, b ∉ range rB → ∀ γ : C(Circle, ↥(R.back '' {x ∈ K' | h x = 0 ∧ s x = 0})ᶜ),
        (∀ t, (γ t : D.Surface) = D.upper b t) → Circle.degree (Z.comp γ) = 0) ∧
      ∀ k (γ : C(Circle, ↥(R.back '' {x ∈ K' | h x = 0 ∧ s x = 0})ᶜ)),
        (∀ t, (γ t : D.Surface) = D.upper (rB k) t) → Circle.degree (Z.comp γ) = l k := by
  classical
  have hhc := he.contMDiff_height.continuous
  have hsc := he.contMDiff_sign.continuous
  set Q : Set M.carrier := {x ∈ K' | h x = 0 ∧ s x = 0}
  have hι := R.isOpenEmbedding_sheetFoot hhc hS
  set ι : S → D.Surface := ⇑(R.sheetFoot hhc hS) with hι_def
  have hιr : range ι = R.back '' S := by
    ext y
    exact ⟨fun ⟨p, hp⟩ => ⟨p, p.2, hp⟩, fun ⟨p, hp, hy⟩ => ⟨⟨p, hp⟩, hy⟩⟩
  have hback : ∀ x ∈ S ∪ Q, ContinuousAt R.back x := by
    rintro x (hx | ⟨-, hx, hxs⟩)
    · exact R.continuousAt_back (G.mem_range_of_section hhc hS hx)
    · exact R.continuousAt_back (R.back_mem_offCurves_of_outside he hx.le hxs).1
  have hclK : ∀ {A : Set M.carrier}, A ⊆ S → closure A ⊆ K' := fun hA =>
    closure_minimal (hA.trans fun x hx => ((hSK x).1 hx).1) hK'.isClosed
  -- the middle lower arcs on the sheet
  set Cset : Set M.carrier := {p | p ∈ S ∧ ∃ k, R.back p ∈ range (D.lower (rA k))}
  have hCset : Cset = ⋃ k, {p | p ∈ S ∧ R.back p ∈ range (D.lower (rA k))} := by
    ext p; simp [Cset]
  have hCcl : ∀ x ∈ closure Cset, x ∈ Cset ∨ h x = 0 ∧ 0 < s x := fun x hx => by
    rw [hCset, closure_iUnion_of_finite, mem_iUnion] at hx
    obtain ⟨k, hk⟩ := hx
    have hxK : x ∈ K' := hclK (fun p hp => hp.1) hk
    rcases (hK'h x hxK).lt_or_eq with h0 | h0
    · have hxS : x ∈ S := (hSK x).2 ⟨hxK, h0⟩
      refine Or.inl ⟨hxS, k, ?_⟩
      have := (hback x (Or.inl hxS)).continuousWithinAt.mem_closure_image hk
      refine (isCompact_range (D.isCurveFamily_lower.continuous _)).isClosed.closure_subset_iff.2
        ?_ this
      rintro _ ⟨p, hp, rfl⟩
      exact hp.2
    · exact Or.inr ⟨h0.symm, hout k x hk h0.symm⟩
  -- the cut-off function: one next to the entries, zero next to the exits and the lower arcs
  let X : Set M.carrier := {x | x ∈ K' ∧ ¬ (h x = 0 ∧ s x = 0)}
  have hSX : S ⊆ X := fun x hx => ⟨((hSK x).1 hx).1, fun h0 => ((hSK x).1 hx).2.ne' h0.1⟩
  set A₀ : Set X := {x | h x.1 = 0 ∧ s x.1 ≤ 0}
  set B₀ : Set X := {x | x.1 ∈ closure Cset ∨ h x.1 = 0 ∧ 0 ≤ s x.1}
  have hA₀ : IsClosed A₀ :=
    (isClosed_eq (hhc.comp continuous_subtype_val) continuous_const).inter
      (isClosed_le (hsc.comp continuous_subtype_val) continuous_const)
  have hB₀ : IsClosed B₀ := (isClosed_closure.preimage continuous_subtype_val).union
    ((isClosed_eq (hhc.comp continuous_subtype_val) continuous_const).inter
      (isClosed_le continuous_const (hsc.comp continuous_subtype_val)))
  have hAB : Disjoint B₀ A₀ := disjoint_left.2 fun x hxB hxA => by
    rcases hxB with hxB | hxB
    · rcases hCcl _ hxB with hc | hc
      · exact ((hSK _).1 hc.1).2.ne' hxA.1
      · exact hc.2.not_ge hxA.2
    · exact x.2.2 ⟨hxA.1, le_antisymm hxA.2 hxB.2⟩
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  let _ : MetricSpace M.carrier := TopologicalSpace.metrizableSpaceMetric M.carrier
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hB₀ hA₀ hAB
  let χ' : X → ℝ := fun x => max 0 (min 1 (3 * f x - 1))
  have hχ'c : Continuous χ' := by fun_prop
  let χ : C(S, ℝ) := ⟨fun p => χ' ⟨p, hSX p.2⟩,
    hχ'c.comp (continuous_subtype_val.subtype_mk _)⟩
  have hzero : ∀ x ∈ B₀, ∀ᶠ y in 𝓝 x, χ' y = 0 := fun x hx => by
    have hlt : f x < 1 / 3 := by rw [hf0 hx]; norm_num
    filter_upwards [f.continuous.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hone : ∀ x ∈ A₀, ∀ᶠ y in 𝓝 x, χ' y = 1 := fun x hx => by
    have hlt : 2 / 3 < f x := by rw [hf1 hx]; norm_num
    filter_upwards [f.continuous.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    show max 0 (min 1 (3 * f y - 1)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  -- off a compact part of the sheet and the sutures the function is zero or one
  have hbad : ∀ (P : S → Prop), (∀ p, P p → χ p ≠ 1) →
      ∀ x ∈ closure (Subtype.val '' {p : S | P p}), h x = 0 → s x ≤ 0 → s x = 0 := by
    intro P hP x hx h0 hs0
    by_contra hs
    have hxX : x ∈ X := ⟨hclK (by rintro _ ⟨p, -, rfl⟩; exact p.2) hx, fun hc => hs hc.2⟩
    have hev := hone ⟨x, hxX⟩ ⟨h0, hs0⟩
    rw [nhds_subtype, eventually_comap] at hev
    obtain ⟨y, hy, p, hp, rfl⟩ := mem_closure_iff_nhds.1 hx _ hev
    exact hP p hp (hy ⟨p, hSX p.2⟩ rfl)
  set Bad : Set M.carrier := closure (Subtype.val '' {p : S | χ p ≠ 0 ∧ χ p ≠ 1})
  have hBad : Bad ⊆ S ∪ Q := fun x hx => by
    have hxK : x ∈ K' := hclK (by rintro _ ⟨p, -, rfl⟩; exact p.2) hx
    rcases (hK'h x hxK).lt_or_eq with h0 | h0
    · exact Or.inl ((hSK x).2 ⟨hxK, h0⟩)
    · refine Or.inr ⟨hxK, h0.symm, ?_⟩
      by_contra hs
      rcases le_total (s x) 0 with hle | hle
      · exact hs (hbad _ (fun p hp => hp.2) x hx h0.symm hle)
      · have hxX : x ∈ X := ⟨hxK, fun hc => hs hc.2⟩
        have hev := hzero ⟨x, hxX⟩ (Or.inr ⟨h0.symm, hle⟩)
        rw [nhds_subtype, eventually_comap] at hev
        obtain ⟨y, hy, p, hp, rfl⟩ := mem_closure_iff_nhds.1 hx _ hev
        exact hp.1 (hy ⟨p, hSX p.2⟩ rfl)
  have hT : IsClosed (R.back '' Bad) :=
    (((hK'.of_isClosed_subset isClosed_closure (hclK (by rintro _ ⟨p, -, rfl⟩; exact p.2))
      ).image_of_continuousOn fun x hx => (hback x (hBad hx)).continuousWithinAt)).isClosed
  have hTQ : R.back '' Bad ⊆ range ι ∪ R.back '' Q := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hBad hx).imp (fun h' => ⟨⟨x, h'⟩, rfl⟩) (fun h' => ⟨x, h', rfl⟩)
  have hχ : ∀ k (p : S), u (rA k) (ι p) = -1 → ∀ᶠ y in 𝓝 p, χ y = 0 := fun k p hp => by
    have hx : (⟨p, hSX p.2⟩ : X) ∈ B₀ :=
      Or.inl (subset_closure ⟨p.2, k, (hu _ _).1 hp⟩)
    exact ((continuous_subtype_val.subtype_mk
      (fun p : S => hSX p.2)).tendsto p).eventually (hzero _ hx)
  obtain ⟨Z, hZS, hZ0, hZ1⟩ := FloerAnalysis.GenusDetection.exists_cutOffMap hι (fun k => u (rA k))
    (fun k => l k * ν (q k)) ℓ hℓ χ hχ hT
    (fun p h0 h1 => ⟨p, subset_closure ⟨p, ⟨h0, h1⟩, rfl⟩, rfl⟩) hTQ
  refine ⟨Z, fun γ hγ => hZS γ fun t => hιr ▸ hγ t, fun a γ hγ => hZ0 γ fun t p hp => ?_,
    fun b hb γ hγ => hZ0 γ fun t p hp => ?_, fun k γ hγ => ?_⟩
  · obtain ⟨k, rfl⟩ := hlowS p p.2 a ⟨t, (hγ t).symm.trans hp.symm⟩
    exact (hχ k p ((hu _ _).2 ⟨t, (hγ t).symm.trans hp.symm⟩)).self_of_nhds
  · exact absurd (hupS p p.2 b ⟨t, (hγ t).symm.trans hp.symm⟩) hb
  obtain ⟨⟨p₀, hp₀, hp₀q⟩, ⟨t₀, ht₀⟩, τ₀, hτ₀⟩ := hq k
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective τ₀
  set T₁ : Set D.Surface := R.back '' closure
    (Subtype.val '' {p : S | ι p ∈ range (D.upper (rB k)) ∧ χ p ≠ 1})
  have hsub : closure (Subtype.val '' {p : S | ι p ∈ range (D.upper (rB k)) ∧ χ p ≠ 1}) ⊆ S :=
    fun x hx => by
      have hxK : x ∈ K' := hclK (by rintro _ ⟨p, -, rfl⟩; exact p.2) hx
      refine (hSK x).2 ⟨hxK, (hK'h x hxK).lt_of_ne fun h0 => ?_⟩
      have hs : s x < 0 := hin k x (closure_mono
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp.1⟩) hx) h0.symm
      exact hs.ne (hbad _ (fun p hp => hp.2) x hx h0.symm hs.le)
  have hT₁ : IsClosed T₁ :=
    ((hK'.of_isClosed_subset isClosed_closure fun x hx => ((hSK x).1 (hsub hx)).1
      ).image_of_continuousOn fun x hx => (hback x (Or.inl (hsub hx))).continuousWithinAt
      ).isClosed
  have hat : (γ (Circle.exp θ) : D.Surface) = q k := by rw [hγ, hθ, hτ₀]
  have hmem : ∀ t (p : S), ι p = γ t → ι p ∈ range (D.upper (rB k)) := fun t p hp =>
    ⟨t, (hγ t).symm.trans hp.symm⟩
  have huniq : ∀ t (p : S) j, ι p = γ t → u (rA j) (ι p) = -1 → j = k ∧ t = Circle.exp θ := by
    intro t p j hp hj
    obtain ⟨rfl, hpq⟩ := hcross p p.2 j k ((hu _ _).1 hj) (hmem t p hp)
    refine ⟨rfl, D.isCurveFamily_upper.injective (rB j) ?_⟩
    rw [← hγ, ← hγ, hat, ← hp]
    exact hpq
  have hs' : ∀ᶠ w in 𝓝[≠] θ,
      ((ν (q k) : ℤ) : ℝ) * (w - θ) * (u (rA k) (γ (Circle.exp w)) : ℂ).im < 0 := by
    have h' := hsign (rA k) (rB k) t₀ θ (ht₀.trans (hat.symm.trans (hγ _)))
    rw [ht₀] at h'
    simpa only [hγ] using h'
  rw [hZ1 γ k θ (ν (q k)) T₁ hT₁ (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hsub hx⟩, rfl⟩)
    (fun t p hp h1 => ⟨p, subset_closure ⟨p, ⟨hmem t p hp, h1⟩, rfl⟩, rfl⟩)
    ⟨⟨p₀, hp₀⟩, hp₀q.trans hat.symm⟩
    (by rw [hat]; exact (hu _ _).2 ⟨t₀, ht₀⟩) huniq hs']
  rw [mul_left_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]

end Reading

end Canon.Sutured.FilledFlow

end
