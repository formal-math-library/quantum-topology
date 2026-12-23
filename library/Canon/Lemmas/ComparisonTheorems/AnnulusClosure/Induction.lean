import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.SwitchOff
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Induction

/-!
# Spanning by knots with a condition over a closed set

`Goldman.mk_mem_of_knots` says that a subalgebra of the skein algebra of an oriented surface which
contains some knot over every diagram of one curve contains every link.  Here only the diagrams are
used which have no double point in a given closed set and the curves of which satisfy a local
condition there: smoothing a double point outside the set keeps both.

## Main results

* `ComparisonTheorems.AnnulusClosure.liftsMem_of_exists`: one order suffices, up to smaller diagrams.
* `ComparisonTheorems.AnnulusClosure.mk_mem_of_knots_of_local`: knots with the condition suffice.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Goldman Skein Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]
  {o : Manifold.Orientation J F} {R : Type*} [CommRing R] {a z δ : R}
  {n : ℕ} {γ : Fin n → ℝ → F} {S : Submodule R (FramedSkein (thickenedOrientation o) a z δ)}

/-- If the links over those smaller diagrams lie in `S` which run along `γ` outside a neighbourhood
of the double points, it is enough that one link over `γ` does. -/
theorem liftsMem_of_exists (h : IsDiagram J γ) (ha : IsUnit a) (hE : finrank ℝ E = 2) {V : Set F}
    (hV : ∀ x ∈ doublePoints γ, V ∈ 𝓝 x)
    (hsmall : ∀ (m : ℕ) (γ' : Fin m → ℝ → F) (h' : IsDiagram J γ'),
      doublePoints γ' ⊂ doublePoints γ → (∀ i s, γ' i s ∉ V → RunsOn γ (γ' i) s) → LiftsMem S h')
    {g₀ : Fin n → ℝ → ℝ} (hg₀ : IsHeights γ g₀) {r₀ : ℝ} (hr₀ : IsGap γ g₀ r₀)
    (hmem : FramedSkein.mk (thickenedOrientation o) a z δ _
      (isBandFamily_liftBands h hg₀.contDiff hg₀.periodic hr₀) ∈ S) : LiftsMem S h := by
  let D : (Fin n → ℝ → ℝ) → Set F := fun g => {x | ∃ i t j t', γ i t = x ∧ γ j t' = x ∧
    ¬ SameParam i t j t' ∧ g i t < g j t' ∧ g₀ j t' < g₀ i t}
  suffices key : ∀ (N : ℕ) (g : Fin n → ℝ → ℝ) (hg : IsHeights γ g), (D g).ncard ≤ N →
      ∀ (r : ℝ) (hr : IsGap γ g r), FramedSkein.mk (thickenedOrientation o) a z δ _
        (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S from
    fun g hg r hr => key _ g hg le_rfl r hr
  have hDfin : ∀ g, (D g).Finite := fun g => h.finite_doublePoints.subset
    fun x ⟨i, t, j, t', h1, h2, h3, _⟩ => ⟨i, t, j, t', h1, h2, h3⟩
  intro N
  induction N using Nat.strong_induction_on with | _ N ih =>
  intro g hg hN r hr
  rcases (D g).eq_empty_or_nonempty with hempty | ⟨x, i, t, j, t', rfl, hx, hne, hgx, hg₀x⟩
  · have hord : SameOrder γ g g₀ := fun i t j t' heq hne hlt => by
      rcases lt_or_gt_of_ne (hg₀.ne i t j t' heq hne) with hc | hc
      · exact hc
      · exact absurd (show γ i t ∈ D g from ⟨i, t, j, t', rfl, heq.symm, hne, hlt, hc⟩)
          (hempty ▸ notMem_empty _)
    rwa [mk_liftBands_eq_of_sameOrder h hg hg₀ hord hr hr₀]
  obtain ⟨A, hA0, hA⟩ := h.exists_crossingChart o hE hx.symm hne
  obtain ⟨Γ, hΓ⟩ := hA A hA0 le_rfl
  set σ := crossSign o (γ i t) (pathVelocity J (γ i) t) (pathVelocity J (γ j) t')
  set f := crossHeights (crossWindows i t j t' σ A) g 1 with hfdef
  have hf : IsHeights γ f := hΓ.isHeights_cross h hg one_ne_zero
  have hkeep : ∀ k u l u', γ k u = γ l u' → ¬ SameParam k u l u' → γ k u ≠ γ i t →
      f k u = g k u ∧ f l u' = g l u' := by
    intro k u l u' he hn hx'
    rcases hΓ.crossHeights_meeting h g 1 he hn with ⟨e1, e2, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
    · exact ⟨e1, e2⟩
    · exact absurd (h.apply_eq_of_sameParam hs) hx'
    · exact absurd ((h.apply_eq_of_sameParam hs).trans hx) hx'
  have hfx : f j t' < f i t := by
    rcases hΓ.crossHeights_meeting h g 1 hx.symm hne with ⟨-, -, hn, -⟩ | ⟨-, -, e1, e2⟩ | ⟨hs, -⟩
    · exact absurd (SameParam.refl i t) hn
    · rw [hfdef, e1, e2]; norm_num
    · exact absurd hs.symm hne
  have hDf : D f ⊂ D g := by
    refine Set.ssubset_iff_exists.2 ⟨?_, γ i t, ⟨i, t, j, t', rfl, hx, hne, hgx, hg₀x⟩, ?_⟩
    · rintro y ⟨k, u, l, u', rfl, hy, hn, hlt, hlt₀⟩
      by_cases hxy : γ k u = γ i t
      · exact ⟨i, t, j, t', hxy.symm, hx.trans hxy.symm, hne, hgx, hg₀x⟩
      · obtain ⟨e1, e2⟩ := hkeep k u l u' hy.symm hn hxy
        exact ⟨k, u, l, u', rfl, hy, hn, e1 ▸ e2 ▸ hlt, hlt₀⟩
    · rintro ⟨k, u, l, u', hk, hl, hn, hlt, hlt₀⟩
      rcases hΓ.crossHeights_meeting h g 1 (hk.trans hl.symm) hn with ⟨-, -, hn₁, hn₂⟩ |
        ⟨-, -, e1, e2⟩ | ⟨hs, hs', -⟩
      · exact (h.eq_or_eq i t j t' k u hx.symm hk.symm hne).elim hn₁ hn₂
      · rw [hfdef, e1, e2] at hlt
        norm_num at hlt
      · obtain ⟨rfl, p, rfl⟩ := hs
        obtain ⟨rfl, q, rfl⟩ := hs'
        have hper : ∀ (k : Fin n) (u : ℝ) (l : ℤ), g₀ k (u + l) = g₀ k u := fun k u l => by
          simpa using (hg₀.periodic k).int_mul l u
        rw [hper, hper] at hlt₀
        exact lt_irrefl _ (hlt₀.trans hg₀x)
  obtain ⟨ρ, hρ⟩ := hf.exists_isGap h
  have hfS := ih _ (lt_of_lt_of_le (ncard_lt_ncard hDf (hDfin g)) hN) f hf le_rfl ρ hρ
  obtain ⟨m, bz, hz, c, hd, hsub, hruns, hdiff⟩ := exists_switch_off (a' := a) (z := z) (δ := δ) o h
    hE hx.symm hne hf hg hfx hgx (fun k u l u' he hn hx' hlt => by
      obtain ⟨e1, e2⟩ := hkeep k u l u' he hn hx'
      rwa [e1, e2] at hlt) hρ hr (hV _ ⟨i, t, j, t', rfl, hx, hne⟩)
  have hH := isHeights_coreShadow hz
  obtain ⟨r', hr'⟩ := hH.exists_isGap hd
  have hzS := (FramedSkein.mk_mem_iff_of_core_eq (S := S) ha (finrank_prod_real hE)
    (isBandFamily_liftBands hd hH.contDiff hH.periodic hr') hz fun k s => by
      simp [liftBands_apply, coreShadow]).1 (hsmall m _ hd hsub hruns _ hH r' hr')
  have h' := S.sub_mem hfS (S.smul_mem c hzS)
  rwa [← hdiff, sub_sub_cancel] at h'

variable {A : Subalgebra R (FramedSkeinAlgebra o a z δ)}

/-- **Knots with a local condition over a closed set suffice.**  Let a subalgebra of the skein
algebra contain some knot over every diagram of one curve which satisfies a local condition in the
closed set `C`.  Then it contains every link the shadow of which is a diagram with that condition
and without double points in `C`. -/
theorem mk_mem_of_knots_of_local (ha : IsUnit a) (hE : finrank ℝ E = 2) {C : Set F}
    (hC : IsClosed C) {P : (ℝ → F) → ℝ → Prop}
    (hP : ∀ (c c' : ℝ → F) (s q w : ℝ), 0 < w → (∀ᶠ u in 𝓝 s, c u = c' (q + w * u)) →
      P c' (q + w * s) → P c s)
    (hknot : ∀ (γ : Fin 1 → ℝ → F) (h : IsDiagram J γ), (∀ s, γ 0 s ∈ C → P (γ 0) s) →
      ∃ (g : Fin 1 → ℝ → ℝ) (hg : IsHeights γ g) (r : ℝ) (hr : IsGap γ g r),
        FramedSkein.mk (thickenedOrientation o) a z δ _
          (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ Subalgebra.toSubmodule A)
    {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b)
    (hd : IsDiagram J (coreShadow b)) (hdouble : Disjoint (doublePoints (coreShadow b)) C)
    (hpos : ∀ i s, coreShadow b i s ∈ C → P (coreShadow b i) s) :
    FramedSkein.mk (thickenedOrientation o) a z δ b hb ∈ A := by
  suffices key : ∀ (N m : ℕ) (γ : Fin m → ℝ → F) (h : IsDiagram J γ),
      (doublePoints γ).ncard ≤ N → Disjoint (doublePoints γ) C →
      (∀ i s, γ i s ∈ C → P (γ i) s) → LiftsMem (Subalgebra.toSubmodule A) h by
    have hH := isHeights_coreShadow hb
    obtain ⟨r, hr⟩ := hH.exists_isGap hd
    exact (FramedSkein.mk_mem_iff_of_core_eq (S := Subalgebra.toSubmodule A) ha
      (finrank_prod_real hE) (isBandFamily_liftBands hd hH.contDiff hH.periodic hr) hb
      fun k s => by simp [liftBands_apply, coreShadow]).1
      (key _ n _ hd le_rfl hdouble hpos _ hH r hr)
  intro N
  induction N using Nat.strong_induction_on with | _ N ih =>
  intro m γ h hN hdouble hpos
  have hfin := h.finite_doublePoints
  -- smoothing outside `C` keeps the condition
  have hkeep : ∀ {l : ℕ} {γ₁ : Fin l → ℝ → F}, (∀ i s, γ₁ i s ∈ C → P (γ₁ i) s) →
      doublePoints γ₁ ⊆ doublePoints γ → ∀ (k : ℕ) (γ' : Fin k → ℝ → F) (h' : IsDiagram J γ'),
      doublePoints γ' ⊂ doublePoints γ₁ → (∀ i s, γ' i s ∉ Cᶜ → RunsOn γ₁ (γ' i) s) →
      LiftsMem (Subalgebra.toSubmodule A) h' := by
    intro l γ₁ hpos₁ hsub₁ k γ' h' hsub hruns
    have hsub' := hsub.trans_subset hsub₁
    refine ih _ (lt_of_lt_of_le (ncard_lt_ncard hsub' hfin) hN) k γ' h' le_rfl
      (hdouble.mono_left hsub'.subset) fun i s hs => ?_
    obtain ⟨j, q, w, hw, hev⟩ := hruns i s (not_not.2 hs)
    exact hP _ _ s q w hw hev (hpos₁ _ _ (hev.self_of_nhds ▸ hs))
  have hV : ∀ x ∈ doublePoints γ, Cᶜ ∈ 𝓝 x := fun x hx =>
    hC.isOpen_compl.mem_nhds (disjoint_left.1 hdouble hx)
  obtain ⟨g, hg, r, hr, hmem⟩ := exists_mem_of_components (A := A) h fun i hi => by
    have hsub : doublePoints (fun _ : Fin 1 => γ i) ⊆ doublePoints γ := by
      rintro x ⟨k, t, l, t', hk, hl, hne⟩
      exact ⟨i, t, i, t', hk, hl, fun hs => hne ⟨Subsingleton.elim _ _, hs.2⟩⟩
    obtain ⟨g, hg, r, hr, hmem⟩ := hknot _ hi (hpos i)
    exact ⟨g, hg, r, hr, liftsMem_of_exists hi ha hE (fun x hx => hV x (hsub hx))
      (hkeep (fun _ => hpos i) hsub) hg hr hmem g hg r hr⟩
  exact liftsMem_of_exists h ha hE hV (hkeep hpos subset_rfl) hg hr hmem

end ComparisonTheorems.AnnulusClosure
