/-
A split height gives a balanced diagram with two separated families of circles.
-/
import Canon.Bridge.Proofs.Sutured.GradientLikeExistence
import Canon.Bridge.Proofs.Sutured.NotTaut.SideCount
import Canon.Bridge.Proofs.Sutured.NotTaut.SideExtremum
import Canon.Lemmas.Sutured.DiagramOfField.Admissible

/-!
# A diagram with separated families from a split height

Let a height of a balanced sutured manifold have a regular zero level of larger Euler
characteristic than `R₊`, each component of either side of it reaching its end.  Its extrema are
removed with the level in place, so above the level there are more saddles of index one than of
index two.  After levelling, the height before levelling still does not fall along the field, so
no trajectory runs from a saddle above the old level to one below it: the lower circles of the
former miss the upper circles of the latter, and these two families are together more than the
circles of one kind.

## Main results

* `Sutured.disjoint_ascendingTrace_of_lt`: traces that a second height keeps apart.
* `Sutured.SuturedManifold.IsBalanced.exists_separatedDiagram_of_splitHeight`: the diagram.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- If a second height does not fall along the field and is higher at `p` than at `p'`, no
trajectory runs from `p` to `p'`, so their traces on the level are disjoint. -/
theorem disjoint_ascendingTrace_of_lt {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f g : M → ℝ}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g)
    (hmono : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t) (w (c t))))
    {p p' : M} (hp : g p' < g p) :
    Disjoint (ascendingTrace w f p) (ascendingTrace (fun q => -w q) (fun q => -f q) p') := by
  refine disjoint_left.2 fun q hq hq' => ?_
  obtain ⟨-, -, c, hc, hc0, hct⟩ := hq
  obtain ⟨-, -, e, he, he0, het⟩ := mem_ascendingTrace_neg.1 hq'
  have hmon : ∀ {c : ℝ → M} {D : Set ℝ}, Convex ℝ D → IsMIntegralCurveOn c w D →
      MonotoneOn (fun t => g (c t)) D := by
    intro c D hD hc
    refine monotoneOn_of_hasDerivWithinAt_nonneg hD
      (hg.continuous.comp_continuousOn hc.continuousOn) (f' := fun t =>
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t) (w (c t)))) ?_ ?_ <;>
      intro t ht <;>
      have hat := hc.isMIntegralCurveAt (mem_interior_iff_mem_nhds.1 ht)
    · exact (Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hg (c t)).mdifferentiableAt (by simp))
        hat.hasMFDerivAt).hasDerivWithinAt
    · exact hmono c t hat
  have h1 : g p ≤ g q := le_of_tendsto ((hg.continuous.tendsto p).comp hct)
    ((eventually_le_atBot (0 : ℝ)).mono fun t ht =>
      (hmon (convex_Iic 0) hc ht self_mem_Iic ht).trans_eq (by simp only [hc0]))
  have h2 : g q ≤ g p' := ge_of_tendsto ((hg.continuous.tendsto p').comp het)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
      (by simp only [he0] : g q = g (e 0)).trans_le (hmon (convex_Ici 0) he self_mem_Ici ht ht))
  exact (h1.trans h2).not_gt hp

namespace SuturedManifold

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

open EndFlow in
/-- **A split height with a level of larger Euler characteristic gives a diagram with separated
families**: some lower and some upper circles, together more than the circles of one kind, that
are disjoint.  So the diagram has no generator. -/
theorem IsBalanced.exists_separatedDiagram_of_splitHeight (hγ : γ.IsBalanced) {g : M → ℝ}
    {w₀ : ∀ q : M, TangentSpace (𝓡∂ 3) q} {U : Set M}
    (hUo : IsOpen U) (hUb : (𝓡∂ 3).boundary M ⊆ U) (hgs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g)
    (hw₀s : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w₀ q⟩ : TangentBundle (𝓡∂ 3) M))
    (hgval : (∀ q ∈ γ.rMinus, g q = -1) ∧ (∀ q ∈ γ.rPlus, g q = 1) ∧
      ∀ i z, g (γ.suture i z) = 0)
    (hgI : ∀ q, g q ∈ Icc (-1 : ℝ) 1) (hgint : ∀ q ∈ (𝓡∂ 3).interior M, g q ∈ Ioo (-1 : ℝ) 1)
    (hbv₀ : ∀ q, γ.IsBoundaryVector q (w₀ q))
    (hU : ∀ q ∈ U, w₀ q ≠ 0 ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q ≠ 0)
    (hUpos : ∀ q ∈ U, q ∉ γ.edges →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (w₀ q)))
    (hcrit : ∀ q, g q = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q ≠ 0)
    (hlow : ∀ z, g z < 0 → ∃ b ∈ connectedComponentIn {x | g x < 0} z, g b = -1)
    (hhigh : ∀ z, 0 < g z → ∃ b ∈ connectedComponentIn {x | 0 < g x} z, g b = 1)
    (hχ : AlgebraicTopology.eulerCharacteristic γ.rPlus <
      AlgebraicTopology.eulerCharacteristic {q | g q = 0}) :
    ∃ (D : BalancedDiagram γ) (Pl Pu : Finset (Fin D.size)), D.size < Pl.card + Pu.card ∧
      ∀ i ∈ Pl, ∀ j ∈ Pu, Disjoint (range (D.lower i)) (range (D.upper j)) := by
  classical
  have hT := hγ.tori_eq_empty
  -- the Morse height with the same sides
  obtain ⟨f, w, hf, hw, ⟨hm, hp, hs⟩, hI, hint, hbv, hfin, hz, hinc, hfb, hZw, hsides⟩ :=
    γ.exists_morseHeight_of_height hUo hUb hgs hw₀s hgval hgI hgint hbv₀ hU hUpos
      (isClosed_singleton.preimage hgs.continuous) fun q (hq : g q = 0) => by
        by_cases hqb : q ∈ (𝓡∂ 3).boundary M
        · filter_upwards [hUo.mem_nhds (hUb hqb)] with r hr hc using (hU r hr).2 hc.2
        · have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ (uncurry fun _ : ℝ => g) :=
            hgs.comp contMDiff_snd
          have hqi : (𝓡∂ 3).IsInteriorPoint q := by
            have : q ∈ ((𝓡∂ 3).boundary M)ᶜ := hqb
            rwa [(𝓡∂ 3).compl_boundary] at this
          exact ((continuous_const.prodMk continuous_id).tendsto q).eventually
            (Canon.eventually_not_isCriticalPoint hF hqi (p := (0 : ℝ)) fun hc => hcrit q hq hc.2)
  have hside := hsides subset_rfl
  have hneg : {x | f x < 0} = {x | g x < 0} := Set.ext fun x => (hside x).1
  have hpos : {x | 0 < f x} = {x | 0 < g x} := Set.ext fun x => (hside x).2
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  obtain ⟨ρ, hρs, -, hρpos, hρ1, hpair, hmiff, hpiff⟩ :=
    γ.exists_isEndPair_slowed hT hι hf hw hm hp hI hint hbv hfin
      (fun q hq => (hz q hq).imp fun _ hk => ⟨hk.1, hk.2.hasStandardZero⟩) hinc
  -- it is split
  have hbd : ∀ b, |g b| = 1 → f b = g b := fun b hb => hfb b <| by
    by_contra hb'
    have hbi : b ∈ (𝓡∂ 3).interior M := by
      rw [← (𝓡∂ 3).compl_boundary]
      exact hb'
    exact (abs_lt.2 (hgint b hbi)).ne hb
  have hsplit : IsSplit ι (fun q => ρ (f q) • (show EuclideanSpace ℝ (Fin 3) from w q)) f := by
    refine ⟨fun y hy h0 => ?_, fun z hz' => ?_, fun z hz' => ?_⟩
    · have hwy : w (ι y) = 0 := (smul_eq_zero.1 ((hι.pullField_eq_zero_iff _ y).1 hy)).resolve_left
        ((hρpos _).2 (hpair.abs_lt y)).ne'
      refine hZw (ι y) ?_ hwy
      rcases lt_trichotomy (g (ι y)) 0 with h | h | h
      · exact absurd ((hside _).1.2 h) h0.not_lt
      · exact h
      · exact absurd ((hside _).2.2 h) h0.not_gt
    · obtain ⟨b, hb, hgb⟩ := hlow z ((hside z).1.1 hz')
      exact ⟨b, hneg ▸ hb, by rw [hbd b (by rw [hgb]; norm_num), hgb]⟩
    · obtain ⟨b, hb, hgb⟩ := hhigh z ((hside z).2.1 hz')
      exact ⟨b, hpos ▸ hb, by rw [hbd b (by rw [hgb]; norm_num), hgb]⟩
  obtain ⟨v₁, f₁, h₁, hc₁, hsame, hlo, hhi, hsad⟩ := hpair.exists_no_extremum_split hsplit
    (fun z => (hγ.exists_mem_connectedComponent z).1.imp fun b hb => ⟨hb.1, hm b hb.2⟩)
    (fun z => (hγ.exists_mem_connectedComponent z).2.imp fun b hb => ⟨hb.1, hp b hb.2⟩)
  have hne₁ := (hsplit.of_sameSides hpair hc₁ hsame).height_ne_zero
  obtain ⟨K₁, -, hK₁⟩ := hc₁.exists_compact
  have hends : ∀ r : ℝ, |r| = 1 → ∀ q, f₁ q = r ↔ f q = r := fun r hr q => by
    by_cases hq : q ∈ ι '' K₁
    · obtain ⟨y, -, rfl⟩ := hq
      exact iff_of_false (fun e => (h₁.abs_lt y).ne (e ▸ hr))
        fun e => (hpair.abs_lt y).ne (e ▸ hr)
    · rw [(hK₁ q hq).2]
  have hzero₁ : {q | f₁ q = 0} = {q | g q = 0} := Set.ext fun q => by
    show f₁ q = 0 ↔ g q = 0
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> refine le_antisymm ?_ ?_ <;> refine not_lt.1 fun h' => ?_
    · exact ((hsame q).2.2 ((hside q).2.2 h')).ne' h
    · exact ((hsame q).1.2 ((hside q).1.2 h')).ne h
    · exact ((hside q).2.1 ((hsame q).2.1 h')).ne' h
    · exact ((hside q).1.1 ((hsame q).1.1 h')).ne h
  have hcount := h₁.card_two_lt_card_one (fun q => (hends (-1) (by norm_num) q).trans (hmiff q))
    (fun q => (hends 1 abs_one q).trans (hpiff q)) hsad hne₁ (by rwa [hzero₁])
  -- the gradient-like field
  obtain ⟨f₂, α, β, h₂, hc₂, hα, hβ, hfa, hfb₂⟩ := h₁.exists_levelled_height hsad hlo hhi
  obtain ⟨d, w₂, a, b, hgl, ha, hb, ⟨hw₂, -⟩, -, -⟩ := hγ.exists_isGradientLike_of_levelled hρs
    hρpos hw hbv (fun q hq => (hz q hq).imp fun k h => ⟨h.1, h.2.hasStandardZero⟩) hinc hρ1 hpair
    hmiff hpiff hs h₂ (hc₁.trans hc₂) hsad hα hβ hfa hfb₂
  -- the height before levelling does not fall along it
  have hmono : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w₂ t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₁ (c t) (w₂ (c t))) := by
    intro c t hct
    by_cases hq : c t ∈ range ι
    · obtain ⟨y, hy⟩ := hq
      rw [← hy, hw₂ y]
      refine le_of_le_of_eq (mul_nonneg (inv_pos.2 ((hρpos _).2 (hpair.abs_lt y))).le ?_)
        (map_smul (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₁ (ι y)) _ _).symm
      by_cases hv : v₁ (ι y) = 0
      · rw [hv]
        exact le_of_eq (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₁ (ι y)).map_zero.symm
      · exact (h₁.increases (ι y) hv).le
    · obtain ⟨K₂, hK₂c, hK₂⟩ := hc₂.exists_compact
      have hev : f₁ =ᶠ[𝓝 (c t)] f₂ := by
        have hcl := (hK₂c.image hι.contMDiff.continuous).isClosed
        exact eventually_of_mem (hcl.isOpen_compl.mem_nhds fun h => hq (image_subset_range ι _ h))
          fun r hr => (hK₂ r hr).2.symm
      rw [hev.mfderiv_eq]
      exact hgl.mfderiv_nonneg_of_curve hct
  -- the diagram
  obtain ⟨D, -, -, hla, hub, hdis⟩ := hgl.exists_balancedDiagram_of_heights hT hγ.2.2 hα hβ
    (fun i => hfa _ (ha.subset (mem_range_self i))) (fun j => hfb₂ _ (hb.subset (mem_range_self j)))
    {q | 0 < f₁ q} fun i j hi hj => disjoint_ascendingTrace_of_lt h₁.contMDiff_height hmono <| by
      have hbj : f₁ (ι (b j)) < 0 :=
        (not_lt.1 hj).lt_of_ne (hne₁ _ (pullField_eq_zero_of_isLinearZero
          (hb.subset (mem_range_self j))))
      exact hbj.trans hi
  refine ⟨D, Finset.univ.filter fun i => 0 < f₁ (D.lowerZero i),
    (Finset.univ.filter fun j => 0 < f₁ (D.upperZero j))ᶜ, ?_, fun i hi j hj =>
      hdis i j (Finset.mem_filter.1 hi).2 fun h =>
        Finset.mem_compl.1 hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)⟩
  rw [Finset.card_compl, Fintype.card_fin]
  suffices h : (Finset.univ.filter fun j => 0 < f₁ (D.upperZero j)).card <
      (Finset.univ.filter fun i => 0 < f₁ (D.lowerZero i)).card by
    have := Finset.card_le_univ (Finset.univ.filter fun j => 0 < f₁ (D.upperZero j))
    rw [Fintype.card_fin] at this
    omega
  have hset : ∀ (z : Fin D.size → M) {e : Fin d → P} {A : Set P}, Injective z →
      range z = range (fun i => ι (e i)) → range e = A →
      (Finset.univ.filter fun i => 0 < f₁ (z i)).card = {y | y ∈ A ∧ 0 < f₁ (ι y)}.ncard := by
    intro z e A hzi hr hA
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hzi,
      ← Set.ncard_image_of_injective _ hι.isOpenEmbedding.injective]
    congr 1
    ext q
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨k, hk⟩ := hr.subset (mem_range_self i)
      have hi' := (Finset.mem_filter.1 hi).2
      rw [← hk] at hi' ⊢
      exact ⟨e k, ⟨hA.subset (mem_range_self k), hi'⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      obtain ⟨k, rfl⟩ := hA.superset hy
      obtain ⟨i, hi⟩ := hr.superset (mem_range_self k)
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi ▸ hy0⟩, hi⟩
  rw [hset D.upperZero D.isGradientLike.2.2.1.2.1 hub hb,
    hset D.lowerZero D.isGradientLike.2.2.1.1 hla ha]
  exact hcount

end SuturedManifold

end Sutured

end
