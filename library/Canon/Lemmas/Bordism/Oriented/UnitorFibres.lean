/-
Squeezes of a glued product into a collar, along the lines of the collar.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Canon.Lemmas.Bordism.Unoriented.CollarFibreSlide

/-!
# Squeezes along the lines of a collar

Let `Z` be covered by a copy of `W` and a copy of a further piece `K`, and let two isomorphisms
from `Z` onto `W` fix `W` beyond a bounded width of a collar and carry the collar of `W` and a
dense part of `K` into the lines of the collar, point by point into the same line.  Then the two
isomorphisms differ by a map which moves each line within itself, so the classes of their mapping
cylinders are equal.  No uniformity in the levels is assumed.

## Main results

* `BordismB.exists_fibres_of_squeezes`
* `BordismB.TwoBordism.Class.ofDiffeo_eq_of_inFibres`,
  `BordismB.TwoBordism.Class.ofDiffeo_eq_of_outFibres`
* `BordismB.dense_range_collars_of_chart`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

/-- Two squeezes which carry the same points into the same lines differ by a map which moves every
line within itself and fixes the points beyond a bounded width. -/
theorem exists_fibres_of_squeezes {W Z K Y : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    [TopologicalSpace K] [TopologicalSpace Y] [T2Space Y] {f : EuclideanHalfSpace 1 × Y → W}
    (hf : Topology.IsOpenEmbedding f) {i : W → Z} {j : K → Z} (hj : Continuous j)
    (hcover : range i ∪ range j = univ) {D : Set K} (hD : Dense D) (p p' : Z ≃ W)
    (hp : Continuous p) (hp' : Continuous p') {T T' : ℝ}
    (hK : ∀ k ∈ D, ∃ y, (∃ t, p (j k) = f (t, y)) ∧ ∃ t, p' (j k) = f (t, y))
    (h₂ : ∀ t y, ∃ t', p (i (f (t, y))) = f (t', y))
    (h₃ : ∀ w, w ∉ f '' {q | q.1.1 0 < T} → p (i w) = w)
    (h₂' : ∀ t y, ∃ t', p' (i (f (t, y))) = f (t', y))
    (h₃' : ∀ w, w ∉ f '' {q | q.1.1 0 < T'} → p' (i w) = w) :
    (∀ s y, ∃ s', p' (p.symm (f (s, y))) = f (s', y)) ∧
      ∀ w, w ∉ f '' {q | q.1.1 0 < max T T'} → p' (p.symm w) = w := by
  have hfix : ∀ w, w ∉ f '' {q | q.1.1 0 < max T T'} → p' (p.symm w) = w := by
    intro w hw
    have h : p (i w) = w :=
      h₃ w fun ⟨q, hq, hqw⟩ => hw ⟨q, lt_max_of_lt_left (show q.1.1 0 < T from hq), hqw⟩
    rw [(Equiv.symm_apply_eq p).2 h.symm]
    exact h₃' w fun ⟨q, hq, hqw⟩ => hw ⟨q, lt_max_of_lt_right (show q.1.1 0 < T' from hq), hqw⟩
  -- a point goes into the collar under `p'` when it does so under `p`
  have hrange : ∀ z, p z ∈ range f → p' z ∈ range f := by
    intro z hz
    by_contra hcon
    have h := hfix _ fun ⟨q, _, hq⟩ => hcon ⟨q, hq⟩
    have h' : p.symm (p' z) = z := p'.injective h
    have h'' : p' z = p z := (Equiv.symm_apply_eq p).1 h'
    exact hcon (h'' ▸ hz)
  refine ⟨fun s y => ?_, hfix⟩
  have hw : p.symm (f (s, y)) ∈ range i ∪ range j := by rw [hcover]; exact mem_univ _
  rcases hw with ⟨v, hv⟩ | ⟨k, hk⟩
  · have hv' : p (i v) = f (s, y) := by rw [hv, Equiv.apply_symm_apply]
    by_cases hr : v ∈ range f
    · obtain ⟨⟨t, x⟩, rfl⟩ := hr
      obtain ⟨t', ht'⟩ := h₂ t x
      obtain ⟨t'', ht''⟩ := h₂' t x
      obtain ⟨-, rfl⟩ := Prod.mk.inj (hf.injective (ht'.symm.trans hv'))
      exact ⟨t'', by rw [← hv, ht'']⟩
    · exact absurd ⟨(s, y), hv'.symm.trans (h₃ v fun ⟨q, _, hq⟩ => hr ⟨q, hq⟩)⟩ hr
  · rw [← hk]
    have hk' : p (j k) = f (s, y) := by rw [hk, Equiv.apply_symm_apply]
    -- the lines of the two images agree on a dense part, hence everywhere
    let e := hf.isEmbedding.toHomeomorph
    let S : Set K := (fun k => p (j k)) ⁻¹' range f
    have hS : IsOpen S := hf.isOpen_range.preimage (hp.comp hj)
    let g : S → Y := fun k => (e.symm ⟨p (j k.1), k.2⟩).2
    let g' : S → Y := fun k => (e.symm ⟨p' (j k.1), hrange _ k.2⟩).2
    have hg : Continuous g := continuous_snd.comp (e.symm.continuous.comp
      (((hp.comp hj).comp continuous_subtype_val).subtype_mk _))
    have hg' : Continuous g' := continuous_snd.comp (e.symm.continuous.comp
      (((hp'.comp hj).comp continuous_subtype_val).subtype_mk _))
    have hval : ∀ (q : EuclideanHalfSpace 1 × Y) (h : f q ∈ range f), e.symm ⟨f q, h⟩ = q :=
      fun q h => (Homeomorph.symm_apply_eq e).2 (Subtype.ext rfl)
    have heq : g = g' := by
      refine Continuous.ext_on (hD.preimage hS.isOpenMap_subtype_val) hg hg' ?_
      rintro ⟨k, hkS⟩ hkD
      obtain ⟨x, ⟨t, ht⟩, t', ht'⟩ := hK k hkD
      simp only [g, g', ht, ht', hval]
    have hkS : k ∈ S := ⟨(s, y), hk'.symm⟩
    obtain ⟨⟨s', y'⟩, hs'⟩ := hrange (j k) hkS
    have h := congrFun heq ⟨k, hkS⟩
    simp only [g, g', hk', ← hs', hval] at h
    exact ⟨s', by rw [← hs', h]⟩

variable {m : ℕ} {M N : ClosedOrientedManifold m}

namespace TwoBordism.Class

/-- Two isomorphisms of oriented bordisms which differ by a map moving each line of the incoming
collar within itself and fixing the points beyond a bounded width have the same class. -/
theorem ofDiffeo_eq_of_inFibres {W Z : BordismB M N} (p p' : CollarDiffeo Z W) {T : ℝ}
    (hline : ∀ t x, ∃ t', p' (p.symm (W.inCollar (t, x))) = W.inCollar (t', x))
    (hfix : ∀ w, w ∉ W.inCollar '' {q | q.1.1 0 < T} → p' (p.symm w) = w) :
    ofDiffeo p' = ofDiffeo p :=
  ofDiffeo_eq_of_forget (Unoriented.BordismB.TwoBordism.Class.ofDiffeo_eq_of_inFibres
    (W := W.forget) (Z := Z.forget) p.forget p'.forget hline hfix)

/-- Two isomorphisms of oriented bordisms which differ by a map moving each line of the outgoing
collar within itself and fixing the points beyond a bounded width have the same class. -/
theorem ofDiffeo_eq_of_outFibres {W Z : BordismB M N} (p p' : CollarDiffeo Z W) {T : ℝ}
    (hline : ∀ t y, ∃ t', p' (p.symm (W.outCollar (t, y))) = W.outCollar (t', y))
    (hfix : ∀ w, w ∉ W.outCollar '' {q | q.1.1 0 < T} → p' (p.symm w) = w) :
    ofDiffeo p' = ofDiffeo p :=
  ofDiffeo_eq_of_forget (Unoriented.BordismB.TwoBordism.Class.ofDiffeo_eq_of_outFibres
    (W := W.forget) (Z := Z.forget) p.forget p'.forget hline hfix)

end TwoBordism.Class

/-- When a chart onto `[0, 1] × M` puts the two collars over the coordinates `t / (1 + 2 t)` and
`1 - t / (1 + 2 t)`, their images are dense. -/
theorem dense_range_collars_of_chart {M : ClosedOrientedManifold m} {S : BordismB M M}
    (c : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier)
    (hin : ∀ (t : EuclideanHalfSpace 1) (x : M.carrier) (u : Icc (0 : ℝ) 1),
      (u : ℝ) = t.1 0 / (1 + 2 * t.1 0) → S.inCollar (t, x) = c (u, x))
    (hout : ∀ (t : EuclideanHalfSpace 1) (x : M.carrier) (u : Icc (0 : ℝ) 1),
      (u : ℝ) = 1 - t.1 0 / (1 + 2 * t.1 0) → S.outCollar (t, x) = c (u, x)) :
    Dense (range S.inCollar ∪ range S.outCollar) := by
  have hmem : ∀ (u : Icc (0 : ℝ) 1) (x : M.carrier), (u : ℝ) ≠ 1 / 2 →
      c (u, x) ∈ range S.inCollar ∪ range S.outCollar := by
    intro u x hu
    have h0 := u.2.1
    have h1 := u.2.2
    have hco : ∀ r : ℝ, 0 ≤ r → (halfLineMk r).1 0 = r := fun r hr =>
      halfLineCoord_mk_of_nonneg hr
    rcases lt_or_gt_of_ne hu with h | h
    · have hd : 0 < 1 - 2 * (u : ℝ) := by linarith
      refine Or.inl ⟨(halfLineMk ((u : ℝ) / (1 - 2 * u)), x), hin _ _ _ ?_⟩
      have e : 1 + 2 * ((u : ℝ) / (1 - 2 * u)) = 1 / (1 - 2 * u) := by
        rw [← mul_div_assoc, eq_div_iff hd.ne', add_mul, div_mul_cancel₀ _ hd.ne']
        ring
      rw [hco _ (div_nonneg h0 hd.le), e, div_div_div_cancel_right₀ hd.ne', div_one]
    · have hd : 0 < 2 * (u : ℝ) - 1 := by linarith
      refine Or.inr ⟨(halfLineMk ((1 - u) / (2 * u - 1)), x), hout _ _ _ ?_⟩
      have e : 1 + 2 * ((1 - (u : ℝ)) / (2 * u - 1)) = 1 / (2 * u - 1) := by
        rw [← mul_div_assoc, eq_div_iff hd.ne', add_mul, div_mul_cancel₀ _ hd.ne']
        ring
      rw [hco _ (div_nonneg (by linarith) hd.le), e, div_div_div_cancel_right₀ hd.ne', div_one,
        sub_sub_cancel]
  intro w
  obtain ⟨⟨u, x⟩, rfl⟩ := c.surjective w
  by_cases hu : (u : ℝ) = 1 / 2
  swap
  · exact subset_closure (hmem u x hu)
  -- a point of the middle level is a limit of points above it
  have hv : ∀ n : ℕ, (1 / 2 + 1 / ((n : ℝ) + 1) / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := fun n => by
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ⟨by linarith, by linarith⟩
  have h3 : Filter.Tendsto (fun n : ℕ => (1 / 2 + 1 / ((n : ℝ) + 1) / 2 : ℝ)) Filter.atTop
      (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2)
  have h5 : Filter.Tendsto (fun n : ℕ => ((⟨_, hv n⟩ : Icc (0 : ℝ) 1), x)) Filter.atTop
      (𝓝 (u, x)) := by
    refine Filter.Tendsto.prodMk_nhds (tendsto_subtype_rng.2 ?_) tendsto_const_nhds
    rw [hu]
    exact h3
  refine mem_closure_of_tendsto ((c.continuous.tendsto (u, x)).comp h5)
    (Filter.Eventually.of_forall fun n => hmem _ x ?_)
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  show (1 / 2 + 1 / ((n : ℝ) + 1) / 2 : ℝ) ≠ 1 / 2
  linarith

end BordismB
