/-
The segments of a net cut off in small discs at their ends.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentSet
import Canon.Lemmas.DefectTQFT.FRS.Net.Tail
import Canon.RibbonGraph.Boundary

/-!
# Cut segments

Let finitely many points of a net be the centres of disjoint stars, with a radius given on every
ray.  Cut at these radii, the segments between the points are smooth regular curves with disjoint
images, each end on one ray and each ray with one end.

## Main definitions

* `DefectTQFT.Net.IsCuts G P D θ a γ end_`: the cut segments.

## Main results

* `DefectTQFT.Net.exists_isCuts`, `DefectTQFT.Net.IsCuts.flip`.
-/

open Set Metric Topology Filter RibbonGraphB
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The cut segments `γ`: the end `e` of `σ` lies on the ray given by `slot (σ, e)`, at the radius
`a` of that ray, and leaves it outwards. -/
structure IsCuts {ι : Type*} {n : ι → ℕ} (G : Set X) (P : Set X) (D : ι → Disc X)
    (θ : ∀ i, Fin (n i) → ℝ → ℝ) (a : ∀ i, Fin (n i) → ℝ) {S : Type*} (γ : S → ℝ → X)
    (slot : S × Bool → Σ i, Fin (n i)) : Prop where
  bijective : Function.Bijective slot
  smooth : ∀ σ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ σ) (Icc 0 1)
  regular : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ σ) (Icc 0 1) s 1 ≠ 0
  injective : ∀ σ σ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    γ σ s = γ σ' s' → σ = σ' ∧ s = s'
  point : ∀ σ e, γ σ (level e) =
    (D (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2 (a _ (slot (σ, e)).2)
  velocity : ∀ σ e, ∃ c > (0 : ℝ), -outward e •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ σ) (Icc 0 1) (level e) 1 : EuclideanSpace ℝ (Fin 2)) =
    c • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((D (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2)
      (Icc 0 (D (slot (σ, e)).1).radius) (a _ (slot (σ, e)).2) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))
  subset : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, γ σ s ∈ connectedComponentIn (G \ P) (γ σ 0)
  cover : ∀ x ∈ G, (∃ i, x = (D i).centrePt) ∨
    (∃ i j, ∃ ρ ∈ Ioo 0 (a i j), x = (D i).rayCurve (θ i) j ρ) ∨
    ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, γ σ s = x
  tail : ∀ i σ, ∀ s ∈ Icc (0 : ℝ) 1, γ σ s ∈ (D i).carrier → ∃ e j, slot (σ, e) = ⟨i, j⟩ ∧
    ∃ ρ ∈ Icc (a i j) (D i).radius, γ σ s = (D i).rayCurve (θ i) j ρ ∧
      ∀ s' ∈ uIcc (level e) s, ∃ ρ' ∈ Icc (a i j) ρ, γ σ s' = (D i).rayCurve (θ i) j ρ'

/-- Two tails at one start are one. -/
theorem IsTail.unique {n : ℕ} {G : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ} {γ : ℝ → X}
    {i j : Fin n} {T T' : ℝ → ℝ} (h : IsStar G D θ) (hT : IsTail D θ γ i T)
    (hT' : IsTail D θ γ j T') : i = j := by
  have hR := D.radius_pos
  have hm := hT.mapsTo (right_mem_Ioc.2 hR)
  have hm' := hT'.mapsTo (right_mem_Ioc.2 hR)
  obtain ⟨u, hu0, hu⟩ := exists_between (lt_min hm.1 hm'.1)
  obtain ⟨ρ, hρ, hρe⟩ := intermediate_value_Icc hR.le hT.continuous
    (show u ∈ Icc (T 0) (T D.radius) from
      ⟨by rw [hT.start]; exact hu0.le, (hu.trans_le (min_le_left _ _)).le⟩)
  obtain ⟨σ, hσ, hσe⟩ := intermediate_value_Icc hR.le hT'.continuous
    (show u ∈ Icc (T' 0) (T' D.radius) from
      ⟨by rw [hT'.start]; exact hu0.le, (hu.trans_le (min_le_right _ _)).le⟩)
  refine (h.rayCurve_injective ⟨hρ.1.lt_of_ne fun e => ?_, hρ.2⟩ hσ ?_).1
  · rw [← e, hT.start] at hρe
    exact hu0.ne hρe
  · rw [← hT.apply_eq ρ hρ, hρe, ← hσe, hT'.apply_eq σ hσ]

variable {ι : Type*} {n : ι → ℕ} {G : Set X} {P : Set X} {D : ι → Disc X}
  {θ : ∀ i, Fin (n i) → ℝ → ℝ} {a : ∀ i, Fin (n i) → ℝ}

/-- Cut segments with some of them turned round. -/
theorem IsCuts.flip {S : Type*} {γ : S → ℝ → X} {slot : S × Bool → Σ i, Fin (n i)}
    (h : IsCuts G P D θ a γ slot) (f : S → Bool) :
    IsCuts G P D θ a (fun σ s => γ σ (if f σ then 1 - s else s))
      fun x => slot (x.1, xor x.2 (f x.1)) := by
  have hlev : ∀ σ e, (if f σ then 1 - level e else level e) = level (xor e (f σ)) := fun σ e => by
    cases f σ <;> cases e <;> simp [level]
  have hI : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, (if f σ then 1 - s else s) ∈ Icc (0 : ℝ) 1 := fun σ s hs => by
    split_ifs
    exacts [⟨by linarith [hs.2], by linarith [hs.1]⟩, hs]
  have hd : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => γ σ (if f σ then 1 - s else s)) (Icc 0 1) s 1 :
        EuclideanSpace ℝ (Fin 2)) = (if f σ then (-1 : ℝ) else 1) •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ σ) (Icc 0 1) (if f σ then 1 - s else s) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := fun σ s hs => by
    refine mfderivWithin_comp_apply_one (μ := γ σ) (ψ := fun s => if f σ then 1 - s else s)
      ((h.smooth σ _ (hI σ s hs)).mdifferentiableWithinAt (by simp)) ?_
      (mem_of_superset self_mem_nhdsWithin (hI σ)) (uniqueDiffOn_Icc zero_lt_one s hs)
    cases f σ
    · simp only [Bool.false_eq_true, if_false]
      exact hasDerivWithinAt_id s (Icc (0 : ℝ) 1)
    · simpa using (hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).const_sub 1
  refine ⟨?_, fun σ => (h.smooth σ).comp ?_ (hI σ), fun σ s hs => ?_,
    fun σ σ' s hs s' hs' e => ?_, fun σ e => ?_, fun σ e => ?_, fun σ s hs => ?_, fun x hx => ?_,
    fun i σ s hs hx => ?_⟩
  · refine h.bijective.comp (f := fun x : S × Bool => (x.1, xor x.2 (f x.1))) ⟨?_, fun x => ?_⟩
    · rintro ⟨σ, e⟩ ⟨σ', e'⟩ he
      obtain ⟨rfl, he⟩ := Prod.mk.inj he
      simpa using he
    · exact ⟨(x.1, xor x.2 (f x.1)), by simp⟩
  · cases f σ
    · simp only [Bool.false_eq_true, if_false]
      exact contMDiffOn_id
    · simpa using (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
  · exact fun hz => smul_ne_zero (by split_ifs <;> norm_num) (h.regular σ _ (hI σ s hs))
      ((hd σ s hs).symm.trans hz)
  · obtain ⟨rfl, h2⟩ := h.injective σ σ' _ (hI σ s hs) _ (hI σ' s' hs') e
    exact ⟨rfl, by split_ifs at h2 <;> linarith⟩
  · show γ σ (if f σ then 1 - level e else level e) = _
    rw [hlev]
    exact h.point σ _
  · obtain ⟨c, hc, hv⟩ := h.velocity σ (xor e (f σ))
    refine ⟨c, hc, ?_⟩
    rw [hd σ _ (by cases e <;> simp [level]), hlev, smul_smul]
    refine Eq.trans ?_ hv
    congr 1
    cases f σ <;> cases e <;> simp [outward]
  · refine connectedComponentIn_eq (h.subset σ _ (hI σ 0 (left_mem_Icc.2 zero_le_one))) ▸ ?_
    exact h.subset σ _ (hI σ s hs)
  · rcases h.cover x hx with hx | hx | ⟨σ, s, hs, hx⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · refine Or.inr (Or.inr ⟨σ, if f σ then 1 - s else s, hI σ s hs, ?_⟩)
      rw [← hx]
      congr 1
      split_ifs <;> ring
  · obtain ⟨e, j, he, ρ, hρ, hxe, hall⟩ := h.tail i σ _ (hI σ s hs) hx
    refine ⟨xor e (f σ), j, by simpa using he, ρ, hρ, hxe, fun s' hs' => hall _ ?_⟩
    revert hs'
    cases f σ <;> cases e <;> simp [mem_uIcc, level] <;> intro h' <;>
      rcases h' with h' | h' <;> grind

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ X]

/-- **Segments can be cut.** -/
theorem exists_isCuts [Finite ι] (hG : IsNet G) (hP : range (fun i => (D i).centrePt) = P)
    (hinj : Function.Injective fun i => (D i).centrePt)
    (hline : ∀ x ∈ G \ P, ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧
      IsStar G W ![fun _ => t, fun _ => t + Real.pi])
    (hmeet : ∀ x ∈ G, (connectedComponentIn G x ∩ P).Nonempty)
    (hstar : ∀ i, IsStar G (D i) (θ i))
    (hapart : ∀ i i', i ≠ i' → Disjoint (D i).carrier (D i').carrier)
    (ha : ∀ i j, a i j ∈ Ioo 0 (D i).radius) :
    ∃ (N : ℕ) (γ : Fin N → ℝ → X) (slot : Fin N × Bool → Σ i, Fin (n i)),
      IsCuts G P D θ a γ slot := by
  classical
  subst hP
  set P := range fun i => (D i).centrePt with hPdef
  have hPf : P.Finite := finite_range _
  have hPG : P ⊆ G := by
    rintro _ ⟨i, rfl⟩
    exact (hstar i).centrePt_mem
  have hsep : ∀ i, ∀ p ∈ P, p ∈ (D i).carrier → p = (D i).centrePt := by
    rintro i _ ⟨i', rfl⟩ hp
    by_contra hne
    exact (hapart i' i fun e => hne (by rw [e])).notMem_of_mem_left
      ((D i').openPart_subset_carrier (D i').centrePt_mem_openPart) hp
  -- the segments
  let C := ↥(connectedComponentIn (G \ P) '' (G \ P))
  have : Finite C := (finite_segments hG hPf hPG hline hmeet).to_subtype
  let ν := Finite.equivFin C
  let S := Fin (Nat.card C)
  choose x₀ hx₀ using fun σ : S => (ν.symm σ).2
  choose γ₀ hγ₀ hγ0 hγ1 hrange using fun σ : S => hG.exists_segment hPf hline (hx₀ σ).1
    (closure_segment_inter_nonempty hG.isClosed hPf hline hmeet (hx₀ σ).1)
  let g : S → Bool → ℝ → X := fun σ e s => γ₀ σ (if e then 1 - s else s)
  have hg : ∀ σ e, IsRegularArc (g σ e) ∧
      g σ e '' Ioo 0 1 = connectedComponentIn (G \ P) (x₀ σ) ∧ g σ e 0 ∈ P ∧ g σ e 1 ∈ P := by
    rintro σ (_ | _)
    · simpa [g] using ⟨hγ₀ σ, hrange σ, hγ0 σ, hγ1 σ⟩
    · refine ⟨by simpa [g] using (hγ₀ σ).reverse, ?_, by simpa [g] using hγ1 σ,
        by simpa [g] using hγ0 σ⟩
      simp only [g, if_true, ← hrange σ]
      rw [← image_image (γ₀ σ) fun t => 1 - t, image_const_sub_Ioo]
      norm_num
  have hend : ∀ σ e, ∃ i, ∃ j T, g σ e 0 = (D i).centrePt ∧ IsTail (D i) (θ i) (g σ e) j T := by
    intro σ e
    obtain ⟨hga, hgr, ⟨i, hi⟩, hg1⟩ := hg σ e
    obtain ⟨j, T, hT⟩ := (hstar i).exists_tail (hsep i) hga hgr ⟨i, hi⟩ hg1 hi.symm
    exact ⟨i, j, T, hi.symm, hT⟩
  choose I J T hc hT using hend
  set slot : S × Bool → Σ i, Fin (n i) := fun x => ⟨I x.1 x.2, J x.1 x.2⟩ with hslot
  have hray : ∀ i j, (D i).rayCurve (θ i) j (D i).radius ∈ G \ P := fun i j =>
    (hstar i).rayCurve_image_subset (hsep i) j
      (mem_image_of_mem _ (right_mem_Ioc.2 (D i).radius_pos))
  have hcomp : ∀ σ e, ∀ ρ ∈ Ioc 0 (D (I σ e)).radius,
      (D (I σ e)).rayCurve (θ _) (J σ e) ρ ∈ connectedComponentIn (G \ P) (x₀ σ) := by
    intro σ e ρ hρ
    rw [← (hg σ e).2.1, ← (hT σ e).apply_eq ρ (Ioc_subset_Icc_self hρ)]
    exact mem_image_of_mem _ ((hT σ e).mapsTo hρ)
  have hsame : ∀ σ σ' y, y ∈ connectedComponentIn (G \ P) (x₀ σ) →
      y ∈ connectedComponentIn (G \ P) (x₀ σ') → σ = σ' := fun σ σ' y hy hy' =>
    ν.symm.injective <| Subtype.ext <| by
    rw [← (hx₀ σ).2, ← (hx₀ σ').2, connectedComponentIn_eq hy, connectedComponentIn_eq hy']
  -- a ray in a segment is one of its two tails
  have hfind : ∀ σ i j, (D i).rayCurve (θ i) j (D i).radius ∈ connectedComponentIn (G \ P) (x₀ σ) →
      ∃ e, slot (σ, e) = ⟨i, j⟩ := by
    intro σ i j hj
    rcases (hstar i).exists_tail_of_ray (hsep i) (hγ₀ σ) (hrange σ) (hγ0 σ) (hγ1 σ)
      ⟨i, rfl⟩ hj with ⟨he, T', hT'⟩ | ⟨he, T', hT'⟩
    · refine ⟨false, ?_⟩
      obtain rfl : I σ false = i := hinj ((hc σ false).symm.trans (by simpa [g] using he))
      obtain rfl : J σ false = j := (hT σ false).unique (hstar _) (by simpa [g] using hT')
      rfl
    · refine ⟨true, ?_⟩
      obtain rfl : I σ true = i := hinj ((hc σ true).symm.trans (by simpa [g] using he))
      obtain rfl : J σ true = j := (hT σ true).unique (hstar _) (by simpa [g] using hT')
      rfl
  have hbij : Function.Bijective slot := by
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, e⟩ ⟨σ', e'⟩ he
      have hb : ∀ y : Σ i, Fin (n i), y = slot (σ, e) →
          (D y.1).rayCurve (θ y.1) y.2 (D y.1).radius ∈ connectedComponentIn (G \ P) (x₀ σ) := by
        rintro y rfl
        exact hcomp σ e _ (right_mem_Ioc.2 (D _).radius_pos)
      obtain rfl : σ = σ' := hsame σ σ' _ (hb _ he.symm)
        (hcomp σ' e' _ (right_mem_Ioc.2 (D _).radius_pos))
      by_contra hne
      have hne' : e ≠ e' := fun h => hne (by rw [h])
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 he
      have key : ∀ i, I σ false = i → ∀ j : Fin (n i), HEq (J σ false) j → I σ true = i →
          HEq (J σ true) j → False := by
        rintro _ rfl j hj hi hj'
        obtain rfl := eq_of_heq hj
        have hT' := hT σ true
        revert hT' hj'
        generalize J σ true = j'
        generalize T σ true = T'
        revert j' T'
        rw [hi]
        intro j' T' hj' hT'
        obtain rfl := eq_of_heq hj'
        exact (hT σ false).ne_of_reverse (hg σ false).1 (by simpa [g] using hT') rfl
      cases e <;> cases e' <;> simp at hne'
      · exact key _ rfl _ HEq.rfl h1.symm h2.symm
      · exact key _ h1.symm _ h2.symm rfl HEq.rfl
    · rintro ⟨i, j⟩
      have hm := hray i j
      obtain ⟨e, he⟩ := hfind (ν ⟨_, mem_image_of_mem _ hm⟩) i j (by
        rw [(hx₀ (ν ⟨_, mem_image_of_mem _ hm⟩)).2, Equiv.symm_apply_apply]
        exact mem_connectedComponentIn hm)
      exact ⟨(_, e), he⟩
  -- cut times
  set t : S → Bool → ℝ := fun σ e => T σ e (a (I σ e) (J σ e)) with ht
  have htR : ∀ σ e, t σ e ∈ Ioo 0 (T σ e (D (I σ e)).radius) := fun σ e =>
    ⟨((hT σ e).mapsTo (Ioo_subset_Ioc_self (ha _ _))).1,
      (hT σ e).strictMono (Ioo_subset_Icc_self (ha _ _)) (right_mem_Icc.2 (D _).radius_pos.le)
        (ha _ _).2⟩
  have hgap : ∀ σ, T σ false (D (I σ false)).radius + T σ true (D (I σ true)).radius < 1 := by
    intro σ
    by_contra! hle
    set R₁ := (D (I σ true)).radius
    have hu : 1 - T σ true R₁ ∈ Ioc 0 (T σ false (D (I σ false)).radius) :=
      ⟨by linarith [((hT σ true).mapsTo (right_mem_Ioc.2 (D (I σ true)).radius_pos)).2],
        by linarith⟩
    obtain ⟨ρ, hρ, hρe⟩ := intermediate_value_Icc (D (I σ false)).radius_pos.le
      (hT σ false).continuous (show 1 - T σ true R₁ ∈ Icc (T σ false 0) _ from
        ⟨by rw [(hT σ false).start]; exact hu.1.le, hu.2⟩)
    have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun e => by
      rw [← e, (hT σ false).start] at hρe
      linarith [hu.1]
    have hR₁ : R₁ ∈ Ioc 0 R₁ := right_mem_Ioc.2 (D (I σ true)).radius_pos
    have e₁ := (hT σ false).apply_eq ρ hρ
    have e₂ := (hT σ true).apply_eq R₁ (Ioc_subset_Icc_self hR₁)
    simp only [g, Bool.false_eq_true, if_false, if_true, hρe] at e₁ e₂
    have heq := e₁.symm.trans e₂
    by_cases hi : I σ false = I σ true
    · have key : ∀ i, I σ true = i → ∀ j : Fin (n i), (D (I σ true)).rayCurve (θ _) (J σ true) R₁ =
          (D i).rayCurve (θ i) j ρ → ρ ∈ Icc 0 (D i).radius → HEq (J σ true) j := by
        rintro _ rfl j hj hρ'
        exact heq_of_eq ((hstar _).rayCurve_injective hR₁ hρ' hj).1
      have := hbij.1 (a₁ := (σ, true)) (a₂ := (σ, false))
        (Sigma.ext hi.symm (key _ hi.symm _ heq.symm hρ))
      simp at this
    · exact (hapart _ _ hi).notMem_of_mem_left ((hstar _).rayCurve_mem hρ).2
        (heq ▸ ((hstar _).rayCurve_mem (Ioc_subset_Icc_self hR₁)).2)
  have ht' : ∀ σ, t σ false < 1 - t σ true := fun σ => by
    linarith [hgap σ, (htR σ false).2, (htR σ true).2]
  set L : S → ℝ := fun σ => 1 - t σ true - t σ false with hL
  have hL0 : ∀ σ, 0 < L σ := fun σ => by linarith [ht' σ]
  set ψ : S → ℝ → ℝ := fun σ s => t σ false + L σ * s with hψ
  have hψI : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, ψ σ s ∈ Icc (t σ false) (1 - t σ true) := fun σ s hs =>
    ⟨le_add_of_nonneg_right (mul_nonneg (hL0 σ).le hs.1), by
      have := mul_le_of_le_one_right (hL0 σ).le hs.2
      simp only [hψ, hL] at *
      linarith⟩
  have hψO : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, ψ σ s ∈ Ioo (0 : ℝ) 1 := fun σ s hs =>
    ⟨(htR σ false).1.trans_le (hψI σ s hs).1,
      (hψI σ s hs).2.trans_lt (by linarith [(htR σ true).1])⟩
  set γ : S → ℝ → X := fun σ s => γ₀ σ (ψ σ s) with hγ
  have hmem : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, γ σ s ∈ connectedComponentIn (G \ P) (x₀ σ) :=
    fun σ s hs => hrange σ ▸ mem_image_of_mem _ (hψO σ s hs)
  have hψd : ∀ σ s, HasDerivWithinAt (ψ σ) (L σ) (Icc 0 1) s := fun σ s => by
    have := ((hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).const_mul (L σ)).const_add (t σ false)
    rwa [mul_one] at this
  have hd : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ σ) (Icc 0 1) s 1 : EuclideanSpace ℝ (Fin 2)) = L σ •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ₀ σ) (Icc 0 1) (ψ σ s) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := fun σ s hs =>
    mfderivWithin_comp_apply_one (μ := γ₀ σ) (ψ := ψ σ)
      (((hγ₀ σ).smooth _ (Ioo_subset_Icc_self (hψO σ s hs))).mdifferentiableWithinAt (by simp))
      (hψd σ s)
      (mem_of_superset self_mem_nhdsWithin fun u hu => Ioo_subset_Icc_self (hψO σ u hu))
      (uniqueDiffOn_Icc zero_lt_one s hs)
  have hψlev : ∀ σ e, ψ σ (level e) = if e then 1 - t σ e else t σ e := fun σ e => by
    cases e <;> simp [hψ, hL, level]
  have hglev : ∀ σ e, γ σ (level e) = g σ e (t σ e) := fun σ e => by
    simp only [hγ, g, hψlev]
  refine ⟨_, γ, slot, hbij, fun σ => ?_, fun σ s hs => ?_, fun σ σ' s hs s' hs' he => ?_,
    fun σ e => ?_, fun σ e => ?_, fun σ s hs => ?_, fun x hx => ?_, fun i σ s hs hx => ?_⟩
  · exact (hγ₀ σ).smooth.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn
      fun s hs => Ioo_subset_Icc_self (hψO σ s hs)
  · exact fun hz => smul_ne_zero (hL0 σ).ne'
      ((hγ₀ σ).regular _ (Ioo_subset_Icc_self (hψO σ s hs))) ((hd σ s hs).symm.trans hz)
  · obtain rfl := hsame σ σ' _ (hmem σ s hs) (he ▸ hmem σ' s' hs')
    refine ⟨rfl, ?_⟩
    have := (hγ₀ σ).injOn_Ico (Ioo_subset_Ico_self (hψO σ s hs))
      (Ioo_subset_Ico_self (hψO σ s' hs')) he
    exact mul_left_cancel₀ (hL0 σ).ne' (add_left_cancel this)
  · rw [hglev]
    exact (hT σ e).apply_eq _ (Ioo_subset_Icc_self (ha _ _))
  · obtain ⟨c, hc0, hcv⟩ := (hT σ e).exists_velocity (hstar _) (hg σ e).1
      (fun s hs => by
        rcases hs.2.eq_or_lt with rfl | hlt
        · exact hPG (hg σ e).2.2.2
        · exact (connectedComponentIn_subset _ _
            ((hg σ e).2.1.le (mem_image_of_mem _ (show s ∈ Ioo (0 : ℝ) 1 from ⟨hs.1, hlt⟩)))).1)
      (ha _ _)
    refine ⟨L σ * c, mul_pos (hL0 σ) hc0, ?_⟩
    have hs : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    rw [hd σ _ hs, mul_smul]
    simp only [slot]
    cases e
    · have hg₀ : g σ false = γ₀ σ := by funext v; simp [g]
      rw [hg₀] at hcv
      rw [show ψ σ (level false) = t σ false by simp [hψ, level]]
      simp only [t]
      rw [← hcv]
      simp [outward]
      exact one_smul ℝ _
    · have hrev : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (g σ true) (Icc 0 1) (t σ true) 1 :
          EuclideanSpace ℝ (Fin 2)) = (-1 : ℝ) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ₀ σ) (Icc 0 1)
            (1 - t σ true) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
        have htI : t σ true ∈ Icc (0 : ℝ) 1 :=
          Ioo_subset_Icc_self ((hT σ true).mapsTo (Ioo_subset_Ioc_self (ha _ _)))
        rw [show g σ true = γ₀ σ ∘ fun s : ℝ => 1 - s by funext v; simp [g]]
        exact mfderivWithin_comp_apply_one (μ := γ₀ σ) (ψ := fun s : ℝ => 1 - s)
          (((hγ₀ σ).smooth _ ⟨by linarith [htI.2], by linarith [htI.1]⟩).mdifferentiableWithinAt
            (by simp)) ((hasDerivWithinAt_id _ (Icc (0 : ℝ) 1)).const_sub 1)
          (mem_of_superset self_mem_nhdsWithin fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
          (uniqueDiffOn_Icc zero_lt_one _ htI)
      rw [show ψ σ (level true) = 1 - t σ true by simp [hψ, hL, level]]
      simp only [t] at hrev ⊢
      rw [← hcv, hrev]
      simp [outward]
      exact (smul_comm (-1 : ℝ) (L σ) (_ : EuclideanSpace ℝ (Fin 2))).trans
        (congrArg _ (neg_one_smul ℝ _))
  · exact connectedComponentIn_eq (hmem σ 0 (left_mem_Icc.2 zero_le_one)) ▸ hmem σ s hs
  · by_cases hxP : x ∈ P
    · obtain ⟨i, rfl⟩ := hxP
      exact Or.inl ⟨i, rfl⟩
    set σ : S := ν ⟨_, mem_image_of_mem (connectedComponentIn (G \ P)) ⟨hx, hxP⟩⟩ with hσ
    obtain ⟨u, hu, hue⟩ : x ∈ γ₀ σ '' Ioo 0 1 := by
      rw [hrange σ, (hx₀ σ).2, hσ, Equiv.symm_apply_apply]
      exact mem_connectedComponentIn ⟨hx, hxP⟩
    have hlow : ∀ e v, v ∈ Ioo 0 (t σ e) → g σ e v = x →
        ∃ i j, ∃ ρ ∈ Ioo 0 (a i j), x = (D i).rayCurve (θ i) j ρ := by
      intro e v hv hve
      obtain ⟨ρ, hρ, hρe⟩ := intermediate_value_Icc (Ioo_subset_Icc_self (ha _ _)).1
        ((hT σ e).continuous.mono (Icc_subset_Icc_right (ha _ _).2.le))
        (show v ∈ Icc (T σ e 0) (T σ e (a _ (J σ e))) from
          ⟨by rw [(hT σ e).start]; exact hv.1.le, hv.2.le⟩)
      refine ⟨_, J σ e, ρ, ⟨hρ.1.lt_of_ne fun h0 => ?_, hρ.2.lt_of_ne fun h0 => ?_⟩, ?_⟩
      · rw [← h0, (hT σ e).start] at hρe
        exact hv.1.ne hρe
      · rw [h0] at hρe
        exact hv.2.ne hρe.symm
      · rw [← (hT σ e).apply_eq ρ ⟨hρ.1, hρ.2.trans (ha _ _).2.le⟩, hρe, hve]
    by_cases h₁ : u < t σ false
    · exact Or.inr (Or.inl (hlow false u ⟨hu.1, h₁⟩ (by simpa [g] using hue)))
    by_cases h₂ : 1 - t σ true < u
    · exact Or.inr (Or.inl (hlow true (1 - u) ⟨by linarith [hu.2], by linarith⟩
        (by simpa [g] using hue)))
    refine Or.inr (Or.inr ⟨σ, (u - t σ false) / L σ, ⟨div_nonneg (by linarith) (hL0 σ).le,
      (div_le_one (hL0 σ)).2 (by simp only [hL]; linarith)⟩, ?_⟩)
    rw [← hue]
    simp only [hγ, hψ]
    congr 1
    rw [mul_div_cancel₀ _ (hL0 σ).ne']
    ring
  · have hGP := connectedComponentIn_subset _ _ (hmem σ s hs)
    obtain ⟨j, ρ, hρ, hxe⟩ := (hstar i).exists_rayCurve_eq ⟨hGP.1, hx⟩
      fun e => hGP.2 (e ▸ ⟨i, rfl⟩)
    obtain ⟨e, he⟩ := hfind σ i j (by
      rw [connectedComponentIn_eq (hxe ▸ hmem σ s hs)]
      exact (hstar i).rayCurve_mem_component (hsep i) hρ (right_mem_Ioc.2 (D i).radius_pos))
    refine ⟨e, j, he, ?_⟩
    obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 he
    obtain rfl := eq_of_heq hj
    have hk := hψI σ s hs
    have hTt := (hT σ e).apply_eq ρ (Ioc_subset_Icc_self hρ)
    -- the time on the tail
    set v := if e then 1 - ψ σ s else ψ σ s with hv
    have hve : T σ e ρ = v := by
      refine (hg σ e).1.injOn_Ico (Ioo_subset_Ico_self ((hT σ e).mapsTo hρ))
        (Ioo_subset_Ico_self (by
          rw [hv]; cases e
          · simpa using hψO σ s hs
          · simpa [and_comm] using hψO σ s hs)) (hTt.trans ?_)
      rw [hxe]
      cases e <;> simp [g, hv, hγ]
    have haρ : a _ (J σ e) ≤ ρ := by
      refine ((hT σ e).strictMono.le_iff_le (Ioo_subset_Icc_self (ha _ _))
        (Ioc_subset_Icc_self hρ)).1 ?_
      rw [hve, hv]
      cases e
      · simpa [t] using hk.1
      · simp only [if_true, t] at *
        linarith [hk.2]
    refine ⟨ρ, ⟨haρ, hρ.2⟩, hxe.symm, fun s' hs' => ?_⟩
    have hs'I : s' ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc (by cases e <;> simp [level]) hs hs'
    set v' := if e then 1 - ψ σ s' else ψ σ s' with hv'
    have hv'I : v' ∈ Icc (t σ e) v := by
      have h₁ := hψI σ s' hs'I
      rw [hv', hv]
      have hb : ∀ p q : ℝ, p ≤ q → ψ σ p ≤ ψ σ q := fun p q hpq => by
        have := mul_le_mul_of_nonneg_left hpq (hL0 σ).le
        simp only [hψ]
        linarith
      cases e
      · simp only [level, Bool.false_eq_true, if_false, uIcc_of_le hs.1] at hs' ⊢
        exact ⟨h₁.1, hb _ _ hs'.2⟩
      · simp only [level, if_true, uIcc_of_ge hs.2] at hs' ⊢
        exact ⟨by linarith [h₁.2], by linarith [hb _ _ hs'.1]⟩
    obtain ⟨ρ', hρ', hρe'⟩ := intermediate_value_Icc haρ
      ((hT σ e).continuous.mono (Icc_subset_Icc (ha _ _).1.le hρ.2))
      (show v' ∈ Icc (T σ e (a _ (J σ e))) (T σ e ρ) by rw [hve]; exact hv'I)
    refine ⟨ρ', hρ', ?_⟩
    rw [← (hT σ e).apply_eq ρ' ⟨(ha _ _).1.le.trans hρ'.1, hρ'.2.trans hρ.2⟩, hρe', hv']
    cases e <;> simp [g, hγ]

end

end DefectTQFT.Net
