/-
The values on the two sides of a crossing of two critical values.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Crossing
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueBand
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueUnique

/-!
# Values at a crossing

When two critical points of a Morse function lie on one level, raising the one or the other a
little gives Morse functions with the same value.

## Main results

* `BordismPresentation.Surgery.Rules.eventually_hasValue_eq`: two critical points in all.
* `BordismPresentation.Surgery.Rules.eventually_hasValue_eq_part`: two critical points in a part.
* `BordismPresentation.Surgery.Rules.hasValue_swap`: two equal values among the critical values.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery.Rules

universe v u

variable {D : Type u} [Category.{v} D] {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {f φ ψ : W.carrier → ℝ} {a b : ℝ} {p q : W.carrier}

/-- A Morse function with two critical points on the sides of a cut has the composite value of
the pieces of the two parts. -/
theorem exists_pieces_hasValue (R : Rules D) {g : W.carrier → ℝ} {c : ℝ}
    (h : IsMorseFunctionOn W g a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x} = {p, q}) (hp : g p < c) (hq : c < g q) :
    ∃ (K : ClosedOrientedManifold 2) (W₁ : BordismB L K) (W₂ : BordismB K M)
      (j₁ : W₁.carrier → W.carrier) (j₂ : W₂.carrier → W.carrier) (p₁ : W₁.carrier)
      (q₂ : W₂.carrier) (P : Piece (Hom.mk W₁ : L ⟶ K)) (Q : Piece (Hom.mk W₂ : K ⟶ M)),
      IsCut W g a c b W₁ W₂ j₁ j₂ ∧ j₁ p₁ = p ∧ j₂ q₂ = q ∧ IsSlabPiece W₁ (g ∘ j₁) p₁ P ∧
        IsSlabPiece W₂ (g ∘ j₂) q₂ Q ∧ R.HasValue W g a b (R.el P ≫ R.el Q) := by
  have hpc : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g p := hC.ge (mem_insert p _)
  have hqc : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g q := hC.ge (mem_insert_of_mem p rfl)
  obtain ⟨hap, -⟩ := h.apply_mem_Ioo_of_isCriticalPoint hpc
  obtain ⟨-, hqb⟩ := h.apply_mem_Ioo_of_isCriticalPoint hqc
  obtain ⟨K, W₁, W₂, j₁, j₂, hcut⟩ := h.exists_isCut (hap.trans hp) (hq.trans hqb)
    fun x hx hxc => by
    rcases hC.le hxc with rfl | rfl <;> linarith
  obtain ⟨p₁, hp₁⟩ : p ∈ range j₁ := hcut.isPart_left.range_eq.ge ⟨hap.le, hp.le⟩
  obtain ⟨q₂, hq₂⟩ : q ∈ range j₂ := hcut.isPart_right.range_eq.ge ⟨hq.le, hqb.le⟩
  have hC₁ := criticalPoints_part hcut.isPart_left h hC hp₁ fun hx => hx.2.not_gt hq
  have hC₂ := criticalPoints_part hcut.isPart_right h (hC.trans (pair_comm p q)) hq₂
    fun hx => hx.1.not_gt hp
  have hm₁ := (hcut.isPart_left.isMorseFunctionOn h).1
  have hm₂ := (hcut.isPart_right.isMorseFunctionOn h).1
  obtain ⟨P, hP⟩ := exists_isSlabPiece hm₁ hC₁
  obtain ⟨Q, hQ⟩ := exists_isSlabPiece hm₂ hC₂
  exact ⟨K, W₁, W₂, j₁, j₂, p₁, q₂, P, Q, hcut, hp₁, hq₂, hP, hQ,
    .cut h hcut (hC₁ ▸ singleton_nonempty _) (hC₂ ▸ singleton_nonempty _) (.single hm₁ hC₁ hP)
      (.single hm₂ hC₂ hQ)⟩

/-- **Two critical points on one level.**  Raising the one or the other a little by bumps gives
Morse functions with the same value. -/
theorem eventually_hasValue_eq (R : Rules D) (h : IsMorseFunctionOn W f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p, q}) (hv : f p = f q)
    (hφ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ ψ)
    (hφp : φ =ᶠ[𝓝 p] 1) (hψq : ψ =ᶠ[𝓝 q] 1) (hdis : Disjoint (tsupport φ) (tsupport ψ))
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ W.collarNhd ε, φ x = 0 ∧ ψ x = 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ w w', R.HasValue W (fun x => f x + e * φ x) a b w →
      R.HasValue W (fun x => f x + e * ψ x) a b w' → w = w' := by
  obtain ⟨ε₀, hε₀, hex⟩ := exists_el_comp_el_eq R h hC hv hφ hψ hφp hψq hdis hcol
  filter_upwards [Ioo_mem_nhdsGT hε₀] with e he w w' hw hw'
  obtain ⟨⟨hq, hCq⟩, ⟨hp, hCp⟩, key⟩ := hex e he
  have hqψ : q ∈ tsupport ψ := subset_tsupport ψ (by simp [hψq.eq_of_nhds])
  have hpφ : p ∈ tsupport φ := subset_tsupport φ (by simp [hφp.eq_of_nhds])
  have hψp : ψ p = 0 := image_eq_zero_of_notMem_tsupport fun hx => hdis.ne_of_mem hpφ hx rfl
  have hφq : φ q = 0 := image_eq_zero_of_notMem_tsupport fun hx => hdis.ne_of_mem hx hqψ rfl
  obtain ⟨K, W₁, W₂, j₁, j₂, p₁, q₂, P, Q, hc, hp₁, hq₂, hP, hQ, hval⟩ :=
    R.exists_pieces_hasValue (c := f p + e / 2) hq hCq
      (by simp only [hψp, mul_zero, add_zero]; linarith [he.1])
      (by simp only [hψq.eq_of_nhds, Pi.one_apply, mul_one]; linarith [he.1])
  obtain ⟨K', W₁', W₂', j₁', j₂', q₁, p₂, Q', P', hc', hq₁, hp₂, hQ', hP', hval'⟩ :=
    R.exists_pieces_hasValue (c := f p + e / 2) hp (hCp.trans (pair_comm p q))
      (by simp only [hφq, mul_zero, add_zero]; linarith [he.1])
      (by simp only [hφp.eq_of_nhds, Pi.one_apply, mul_one]; linarith [he.1])
  rw [hw.unique hval', hw'.unique hval]
  exact (key hc hc' hp₁ hq₂ hq₁ hp₂ hP hQ hQ' hP').symm

variable {A B : ClosedOrientedManifold 2} {V : BordismB A B} {j : V.carrier → W.carrier} {α β : ℝ}

/-- **Two critical points in a part.**  If they are the only ones between the levels and lie on
one level there, raising the one or the other a little by bumps inside gives the same value on
every part between the levels. -/
theorem eventually_hasValue_eq_part (R : Rules D) (h : IsMorseFunctionOn W f a b)
    (hV : IsPart W f α β V j)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x ∧ f x ∈ Icc α β} = {p, q})
    (hv : f p = f q)
    (hφ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ ψ)
    (hφp : φ =ᶠ[𝓝 p] 1) (hψq : ψ =ᶠ[𝓝 q] 1) (hdis : Disjoint (tsupport φ) (tsupport ψ))
    (hsub : tsupport φ ∪ tsupport ψ ⊆ f ⁻¹' Ioo α β) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ {A' B' : ClosedOrientedManifold 2} {V' : BordismB A' B'}
      {j' : V'.carrier → W.carrier}, IsPart W f α β V' j' → ∀ w w',
      R.HasValue V' ((fun x => f x + e * φ x) ∘ j') α β w →
      R.HasValue V' ((fun x => f x + e * ψ x) ∘ j') α β w' → w = w' := by
  obtain ⟨hm, hCV⟩ := hV.isMorseFunctionOn h
  obtain ⟨p', rfl⟩ : p ∈ range j :=
    hV.range_eq.ge (hC.ge (mem_insert p _)).2
  obtain ⟨q', rfl⟩ : q ∈ range j :=
    hV.range_eq.ge (hC.ge (mem_insert_of_mem _ rfl)).2
  have hCV' : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j) x} = {p', q'} := by
    refine hV.injective.image_injective ?_
    rw [hV.image_criticalPoints h, hC, image_pair]
  have hcomp : ∀ χ : W.carrier → ℝ, tsupport (χ ∘ j) ⊆ j ⁻¹' tsupport χ := fun χ =>
    closure_minimal (fun x hx => subset_tsupport χ hx)
      ((isClosed_tsupport χ).preimage hV.contMDiff.continuous)
  -- the bumps vanish near the two levels
  obtain ⟨εi, hεi, hi⟩ := hV.inCollar
  obtain ⟨εo, hεo, ho⟩ := hV.outCollar
  obtain ⟨δ, hδ, hfar⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ tsupport φ ∪ tsupport ψ, α + δ ≤ f x ∧ f x ≤ β - δ := by
    have hK : IsCompact (tsupport φ ∪ tsupport ψ) :=
      ((isClosed_tsupport φ).union (isClosed_tsupport ψ)).isCompact
    obtain ⟨lo, hlo, hlo'⟩ :=
      hK.exists_forall_le' h.contMDiff.continuous.continuousOn (a := α) fun x hx => (hsub hx).1
    obtain ⟨hi', hhi, hhi'⟩ := hK.exists_forall_le' (f := fun x => -f x)
      h.contMDiff.continuous.neg.continuousOn (a := -β) fun x hx => neg_lt_neg (hsub hx).2
    exact ⟨min (lo - α) (hi' + β), lt_min (by linarith) (by linarith), fun x hx =>
      ⟨by linarith [hlo' x hx, min_le_left (lo - α) (hi' + β)],
        by linarith [hhi' x hx, min_le_right (lo - α) (hi' + β)]⟩⟩
  have hnear : ∀ x ∈ V.collarNhd (min δ (min εi εo)), (φ ∘ j) x = 0 ∧ (ψ ∘ j) x = 0 := by
    intro x hx
    have hout : j x ∉ tsupport φ ∪ tsupport ψ := fun hmem => by
      obtain ⟨h1, h2⟩ := hfar _ hmem
      rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;> simp only [mem_ofPred_eq, lt_min_iff] at hr
      · rw [hi r hr.2.1] at h1
        linarith [hr.1]
      · rw [ho r hr.2.2] at h2
        linarith [hr.1]
    exact ⟨image_eq_zero_of_notMem_tsupport fun hx => hout (Or.inl (hcomp φ hx)),
      image_eq_zero_of_notMem_tsupport fun hx => hout (Or.inr (hcomp ψ hx))⟩
  have hφp' : φ ∘ j =ᶠ[𝓝 p'] 1 := hV.contMDiff.continuous.continuousAt.eventually hφp
  have hψq' : ψ ∘ j =ᶠ[𝓝 q'] 1 := hV.contMDiff.continuous.continuousAt.eventually hψq
  have hdis' : Disjoint (tsupport (φ ∘ j)) (tsupport (ψ ∘ j)) :=
    (hdis.preimage j).mono (hcomp φ) (hcomp ψ)
  have hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ V.collarNhd ε, (φ ∘ j) x = 0 ∧ (ψ ∘ j) x = 0 :=
    ⟨_, lt_min hδ (lt_min hεi hεo), hnear⟩
  have hφq : φ ∘ j =ᶠ[𝓝 q'] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun hx =>
    hdis'.ne_of_mem hx (subset_tsupport _ (by simp [hψq.eq_of_nhds])) rfl
  have hψp : ψ ∘ j =ᶠ[𝓝 p'] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun hx =>
    hdis'.ne_of_mem (subset_tsupport _ (by simp [hφp.eq_of_nhds])) hx rfl
  have key := R.eventually_hasValue_eq hm hCV' hv (hφ.comp hV.contMDiff) (hψ.comp hV.contMDiff)
    hφp' hψq' hdis' hcol
  filter_upwards [key, (hm.eventually_add_mul (hφ.comp hV.contMDiff) (fun x hx => by
      rcases hCV'.le hx with rfl | rfl
      exacts [⟨1, hφp'⟩, ⟨0, hφq⟩])
      (hcol.imp fun _ hε => ⟨hε.1, fun x hx => (hε.2 x hx).1⟩)).filter_mono nhdsWithin_le_nhds,
    (hm.eventually_add_mul (hψ.comp hV.contMDiff) (fun x hx => by
      rcases hCV'.le hx with rfl | rfl
      exacts [⟨0, hψp⟩, ⟨1, hψq'⟩])
      (hcol.imp fun _ hε => ⟨hε.1, fun x hx => (hε.2 x hx).2⟩)).filter_mono nhdsWithin_le_nhds]
    with e he hMφ hMψ A' B' V' j' hV' w w' hw hw'
  obtain ⟨Θ, gA, hA, gB, hB, hΘ, hj, hin, hout, -⟩ := hV'.exists_eq hV
  obtain ⟨z, hz, ez⟩ := hw.exists_transport hMφ.1 Θ hΘ
    (fun x => congrArg (fun y => f y + e * φ y) (hj x)) gA hA gB hB hin hout
  obtain ⟨z', hz', ez'⟩ := hw'.exists_transport hMψ.1 Θ hΘ
    (fun x => congrArg (fun y => f y + e * ψ y) (hj x)) gA hA gB hB hin hout
  rw [← Category.comp_id w, ← Category.comp_id w', ← R.map_comp_map_symm gB hB,
    ← Category.assoc, ← Category.assoc, ez, ez', he z z' hz hz']

/-- **Crossing of two critical values.**  Let just the values at `c i` and `c j` coincide, in a
band which contains no other critical value and the supports of their bumps.  Raising the one or
the other a little gives functions with the same values. -/
theorem hasValue_swap (R : Rules D) (h : IsMorseFunctionOn W f a b) {n : ℕ}
    {c : Fin n → W.carrier} {χ : Fin n → W.carrier → ℝ} (hB : IsBumpSystem W f c χ) {i k : Fin n}
    (hik : i ≠ k) (hv : f (c i) = f (c k)) (haα : a < α) (hα : α < f (c i)) (hβ : f (c i) < β)
    (hβb : β < b) (hother : ∀ l, l ≠ i → l ≠ k → f (c l) ∉ Icc α β)
    (hpat : ∀ l l', f (c l) = f (c l') → l = l' ∨ l = i ∧ l' = k ∨ l = k ∧ l' = i)
    (hdis : Disjoint (tsupport (χ i)) (tsupport (χ k)))
    (hsub : tsupport (χ i) ∪ tsupport (χ k) ⊆ f ⁻¹' Ioo α β) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ v, R.HasValue W (fun x => f x + e * χ i x) a b v →
      R.HasValue W (fun x => f x + e * χ k x) a b v := by
  have hcrit : ∀ {x}, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x → ∃ l, c l = x := fun hx =>
    hB.range_eq.ge hx
  have hloc : ∀ l x, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x →
      ∃ r : ℝ, χ l =ᶠ[𝓝 x] fun _ => r := fun l x hx => by
    obtain ⟨l', rfl⟩ := hcrit hx
    rcases eq_or_ne l l' with rfl | hne
    · exact ⟨1, hB.eventuallyEq_one l⟩
    · exact ⟨0, hB.eventuallyEq_zero l l' hne⟩
  obtain ⟨εc, hεc, hεχ⟩ := hB.collar
  have hcol : ∀ l, ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ W.collarNhd ε, χ l x = 0 := fun l => ⟨εc, hεc, by
    rintro x (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    exacts [(hεχ l).1 r hr, (hεχ l).2 r hr]⟩
  have hαβ : α < β := hα.trans hβ
  have hreg : ∀ t, t = α ∨ t = β → ∀ x, f x = t →
      ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x := fun t ht x hx hxc => by
    obtain ⟨l, rfl⟩ := hcrit hxc
    by_cases hl : l = i ∨ l = k
    · rcases hl with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith
    · push Not at hl
      rcases ht with rfl | rfl
      exacts [hother l hl.1 hl.2 ⟨hx.ge, hx.le.trans hαβ.le⟩,
        hother l hl.1 hl.2 ⟨hαβ.le.trans hx.ge, hx.le⟩]
  obtain ⟨A₀, B₀, V₀, j₀, hV₀⟩ := h.exists_isPart haα.le hαβ hβb.le (hreg α (Or.inl rfl))
    (hreg β (Or.inr rfl))
  have hCpart : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x ∧ f x ∈ Icc α β} =
      {c i, c k} := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      obtain ⟨l, rfl⟩ := hcrit hx
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact hother l (fun e => hne.1 (by rw [e])) (fun e => hne.2 (by rw [e])) hxI
    · rintro (rfl | rfl)
      exacts [⟨hB.range_eq.le (mem_range_self i), hα.le, hβ.le⟩,
        ⟨hB.range_eq.le (mem_range_self k), hv ▸ hα.le, hv ▸ hβ.le⟩]
  have hone : ∀ l, χ l =ᶠ[𝓝 (c l)] 1 := fun l => hB.eventuallyEq_one l
  -- small multiples of the bumps stay in the band
  obtain ⟨δ, hδ, hstay⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ e, 0 < e → e < δ → ∀ l, l = i ∨ l = k →
      ∀ x ∈ tsupport (χ i) ∪ tsupport (χ k), f x + e * χ l x ∈ Ioo α β := by
    have hK : IsCompact (tsupport (χ i) ∪ tsupport (χ k)) :=
      ((isClosed_tsupport _).union (isClosed_tsupport _)).isCompact
    have hev : ∀ l, ∀ᶠ e in 𝓝 (0 : ℝ),
        ∀ x ∈ tsupport (χ i) ∪ tsupport (χ k), f x + e * χ l x ∈ Ioo α β := fun l =>
      hK.eventually_forall_of_forall_eventually fun x hx =>
        (show ContinuousAt (fun q : ℝ × W.carrier => f q.2 + q.1 * χ l q.2) (0, x) from
          ((h.contMDiff.continuous.comp continuous_snd).add (continuous_fst.mul
            ((hB.contMDiff l).continuous.comp continuous_snd))).continuousAt).eventually
          (isOpen_Ioo.mem_nhds (by simpa using hsub hx))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 ((hev i).and (hev k))
    refine ⟨δ, hδ, fun e he heδ l hl => ?_⟩
    have := hδ' (y := e) (by rwa [Real.dist_eq, sub_zero, abs_of_pos he])
    rcases hl with rfl | rfl
    exacts [this.1, this.2]
  filter_upwards [R.eventually_hasValue_eq_part h hV₀ hCpart hv (hB.contMDiff i) (hB.contMDiff k)
      (hone i) (hone k) hdis hsub,
    (h.eventually_add_mul (hB.contMDiff i) (hloc i) (hcol i)).filter_mono nhdsWithin_le_nhds,
    (h.eventually_add_mul (hB.contMDiff k) (hloc k) (hcol k)).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT (sub_pos.2 hβ)] with e hval hMi hMk heδ heβ v hw
  have hoff : ∀ l, l = i ∨ l = k → ∀ x, x ∉ tsupport (χ i) ∪ tsupport (χ k) →
      (fun y => f y + e * χ l y) =ᶠ[𝓝 x] f := fun l hl x hx => by
    have hx' : x ∉ tsupport (χ l) := fun hm => hx (by rcases hl with rfl | rfl <;> simp [hm])
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
    rw [hy]
    simp
  have hout : ∀ l, l = i ∨ l = k → ∀ x,
      f x + e * χ l x ∉ Ioo α β → x ∉ tsupport (χ i) ∪ tsupport (χ k) :=
    fun l hl x hx hm => hx (hstay e heδ.1 heδ.2 l hl x hm)
  have hvalue : ∀ l l', f (c l') + e * χ l (c l') = f (c l') + if l = l' then e else 0 := by
    intro l l'
    rcases eq_or_ne l l' with rfl | hne
    · simp [(hB.eventuallyEq_one l).eq_of_nhds]
    · simp [(hB.eventuallyEq_zero l l' hne).eq_of_nhds, hne]
  have hin : f (c i) + e ∈ Icc α β := ⟨by linarith [heβ.1], by linarith [heβ.2]⟩
  have hregi : ∀ t, t = α ∨ t = β → ∀ x, f x + e * χ i x = t →
      ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun y => f y + e * χ i y) x :=
      fun t ht x hx hxc => by
    have hxf : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x := hMi.2.le hxc
    obtain ⟨l, rfl⟩ := hcrit hxf
    rw [hvalue] at hx
    split_ifs at hx with hl
    · subst hl
      rcases ht with rfl | rfl <;> linarith [heβ.1, heβ.2]
    · rw [add_zero] at hx
      exact hreg t ht _ hx hxf
  refine HasValue.band (α := α) (β := β) hMi.1 hMk.1 haα hαβ hβb (fun x hx => ?_)
    (hregi α (Or.inl rfl)) (hregi β (Or.inr rfl)) (fun A' B' V' j' hV' _ w w' hw' hw'' => ?_) hw ?_
  · have hx' : x ∉ tsupport (χ i) ∪ tsupport (χ k) :=
      hx.elim (hout i (Or.inl rfl) x) (hout k (Or.inr rfl) x)
    exact (hoff k (Or.inr rfl) x hx').trans (hoff i (Or.inl rfl) x hx').symm
  · refine hval (hV'.congr_of_band (fun h1 => lt_irrefl _ h1.1) (fun h1 => lt_irrefl _ h1.2)
      fun x hx => ?_) w w' hw' hw''
    refine (hoff i (Or.inl rfl) x ?_).symm
    exact hx.elim (hout i (Or.inl rfl) x) fun hx hm => hx (hsub hm)
  · rw [hMk.2, ← hB.range_eq]
    rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩ he
    refine congrArg c ?_
    simp only [hvalue] at he
    split_ifs at he with hl hl' hl'
    · exact hl.symm.trans hl'
    · subst hl
      rcases eq_or_ne l' i with rfl | hi
      · linarith [heβ.1]
      · refine absurd (show f (c l') ∈ Icc α β from ?_) (hother l' hi (Ne.symm hl'))
        rw [show f (c l') = f (c i) + e by linarith]
        exact hin
    · subst hl'
      rcases eq_or_ne l i with rfl | hi
      · linarith [heβ.1]
      · refine absurd (show f (c l) ∈ Icc α β from ?_) (hother l hi (Ne.symm hl))
        rw [show f (c l) = f (c i) + e by linarith]
        exact hin
    · rcases hpat l l' (by linarith) with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
      exacts [h1, absurd h1.symm hl', absurd h1.symm hl]

end BordismPresentation.Surgery.Rules
