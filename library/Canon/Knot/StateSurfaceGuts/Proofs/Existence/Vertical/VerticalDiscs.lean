/-
Two-sided discs spanning a cylinder from bottom to top made vertical.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Walls
import Canon.Knot.StateSurfaceGuts.Proofs.Position.BandIsotopy
import Canon.Lemmas.SkeinStructure.Guts.DiscChords

/-!
# Vertical discs in a cylinder

Disjoint two-sided squares in the cylinder over the disc, with their horizontal sides in the two
ends and their vertical sides on lines of the wall, are carried onto the products of chords with
the interval by a homeomorphism that fixes the wall and keeps the two ends: the traces in the ends
are straightened, and the squares follow as good cuts of the ball.

## Main results

* `SkeinStructure.Guts.exists_homeomorph_vertical_discs`.
-/

open Set Metric Topology BallCut Canon Canon.DiscInBall
open scoped unitInterval ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts

/-- Two homeomorphisms of the disc that fix the rim act on the two ends of the cylinder. -/
private theorem exists_endsMap (Φ₀ Φ₁ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (h₀ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ₀ z = z)
    (h₁ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ₁ z = z) :
    ∃ g : closedBall (0 : ℂ) 1 × I → closedBall (0 : ℂ) 1 × I,
      ContinuousOn g {p | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1} ∧
      BijOn g {p | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1}
        {p | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1} ∧
      (∀ p, (g p).2 = p.2) ∧ (∀ p, ‖(p.1 : ℂ)‖ = 1 → g p = p) ∧
      ∀ z, g (z, 0) = (Φ₀ z, 0) ∧ g (z, 1) = (Φ₁ z, 1) := by
  classical
  let Φ : I → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 := fun t =>
    if t = 0 then Φ₀ else if t = 1 then Φ₁ else Homeomorph.refl _
  have hΦ : ∀ t (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → Φ t z = z := fun t z hz => by
    simp only [Φ]
    split_ifs
    exacts [h₀ z hz, h₁ z hz, rfl]
  have hΦ' : ∀ t (z : closedBall (0 : ℂ) 1), ‖(Φ t z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := fun t z =>
    ⟨fun h => by rwa [(Φ t).injective (hΦ t _ h)] at h, fun h => by rw [hΦ t z h]; exact h⟩
  let S : Set (closedBall (0 : ℂ) 1 × I) := {p | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1}
  refine ⟨fun p => (Φ p.2 p.1, p.2), ?_, ⟨fun p hp => ?_, ?_, ?_⟩, fun p => rfl,
    fun p hp => Prod.ext (hΦ _ _ hp) rfl, fun z => ⟨by simp [Φ], by simp [Φ]⟩⟩
  · have hcl : ∀ e : I, IsClosed {p : closedBall (0 : ℂ) 1 × I | p.2 = e} := fun e =>
      isClosed_eq continuous_snd continuous_const
    have hend : ∀ e : I, ContinuousOn (fun p : closedBall (0 : ℂ) 1 × I => (Φ p.2 p.1, p.2))
        {p | p.2 = e} := fun e =>
      (((Φ e).continuous.comp continuous_fst).prodMk continuous_snd).continuousOn.congr
        fun p (hp : p.2 = e) => by
          show (Φ p.2 p.1, p.2) = (Φ e p.1, p.2)
          rw [hp]
    have hw : ContinuousOn (fun p : closedBall (0 : ℂ) 1 × I => (Φ p.2 p.1, p.2))
        {p | ‖(p.1 : ℂ)‖ = 1} :=
      continuousOn_id.congr fun p hp => Prod.ext (hΦ _ _ hp) rfl
    exact hw.union_of_isClosed ((hend 0).union_of_isClosed (hend 1) (hcl 0) (hcl 1))
      (isClosed_eq (by fun_prop) continuous_const) ((hcl 0).union (hcl 1))
  · exact hp.imp_left fun h => (hΦ' _ _).2 h
  · intro p _ q _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext ((Φ q.2).injective (by rwa [h2] at h1)) h2
  · intro p hp
    refine ⟨((Φ p.2).symm p.1, p.2), hp.imp_left fun h => ?_, Prod.ext ?_ rfl⟩
    · rw [← hΦ' p.2, (Φ p.2).apply_symm_apply]
      exact h
    · exact (Φ p.2).apply_symm_apply _

/-- **Two-sided squares from end to end of a cylinder are made vertical.**  Their vertical sides
are lines of the wall; a homeomorphism that fixes the wall and keeps the ends carries each onto
the product of a chord with the interval. -/
theorem exists_homeomorph_vertical_discs {n : ℕ}
    (d : Fin n → C(I × I, closedBall (0 : ℂ) 1 × I)) (hd : ∀ i, IsEmbedding (d i))
    (hdis : Pairwise fun i j => Disjoint (range (d i)) (range (d j)))
    (hP : ∀ i p, ((d i p).2 = 0 ↔ p.2 = 0) ∧ ((d i p).2 = 1 ↔ p.2 = 1))
    (hrim : ∀ i p, ‖((d i p).1 : ℂ)‖ = 1 ↔ p.1 = 0 ∨ p.1 = 1)
    (hline : ∀ i e, e = 0 ∨ e = 1 → ∀ u, (d i (e, u)).1 = (d i (e, 0)).1)
    (hcollar : ∀ i, ∃ c : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : ℂ) 1 × I,
      IsOpenEmbedding c ∧ (range fun z => c (z, 0)) = range (d i)) :
    ∃ h : closedBall (0 : ℂ) 1 × I ≃ₜ closedBall (0 : ℂ) 1 × I,
      (∀ p, ‖(p.1 : ℂ)‖ = 1 → h p = p) ∧
      (∀ p, ((h p).2 = 0 ↔ p.2 = 0) ∧ ((h p).2 = 1 ↔ p.2 = 1)) ∧
      ∀ i, h '' range (d i) =
        {z : closedBall (0 : ℂ) 1 | chordMap (d i (0, 0)).1 (d i (1, 0)).1 z = 0} ×ˢ univ := by
  -- the cylinder as a ball
  let S : Set (closedBall (0 : ℂ) 1 × I) := {p | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1}
  obtain ⟨a, ha, haS⟩ := exists_cylinder_homeomorph
  obtain ⟨φ, hφ⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := ℂ × ℝ) (F := Space) (by simp [Complex.finrank_real_complex])
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ × ℝ) one_ne_zero])
    (convex_closedBall (0 : Space) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : Space) one_ne_zero])
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hφ
  let ψ := a.trans φ
  have hψ : ∀ p, p ∈ S ↔ ‖(ψ p : Space)‖ = 1 := fun p => (haS p).symm.trans (hφ (a p))
  have hX : IsBallPair Space (univ : Set (closedBall (0 : ℂ) 1 × I)) S :=
    ⟨(Homeomorph.Set.univ _).trans ψ, fun x => hψ x.1⟩
  have hX' : IsBallPair (ℂ × ℝ) (univ : Set (closedBall (0 : ℂ) 1 × I)) S :=
    ⟨(Homeomorph.Set.univ _).trans a, fun x => (haS x.1).symm⟩
  obtain ⟨eP, heP⟩ := exists_homeomorph_complexDisc
  have hgood : ∀ i, IsGoodCut Space Plane S (range (d i)) := fun i => by
    obtain ⟨c, hc, hcr⟩ := hcollar i
    have hcn : ∀ p, c p ∈ S ↔ ‖(p.1 : ℂ)‖ = 1 :=
      mem_sphere_iff_of_isOpenEmbedding hX' (c := fun p => ⟨c p, mem_univ _⟩)
        ((Homeomorph.Set.univ _).symm.isOpenEmbedding.comp hc)
    have key := (isGoodCut_of_disc (c := fun p => ψ (c (eP p.1, p.2)))
      (ψ.isOpenEmbedding.comp (hc.comp (eP.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding))
      fun p => by rw [← hψ, hcn, heP]).image ψ.symm (S' := S) (by
        rw [ψ.image_symm]
        ext p
        exact (hψ p).symm)
    have e : (ψ.symm '' range fun z => ψ (c (eP z, 0))) = range fun z => c (z, 0) := by
      rw [← range_comp]
      simp only [Function.comp_def, ψ.symm_apply_apply]
      exact eP.surjective.range_comp fun z => c (z, 0)
    rwa [e, hcr] at key
  -- the traces in the two ends
  let α : Fin n → I → C(I, closedBall (0 : ℂ) 1) := fun i t =>
    ⟨fun u => (d i (u, t)).1, by fun_prop⟩
  have hd2 : ∀ i e, e = 0 ∨ e = 1 → ∀ u, d i (u, e) = (α i e u, e) := fun i e he u => by
    refine Prod.ext rfl ?_
    rcases he with rfl | rfl
    exacts [(hP i _).1.2 rfl, (hP i _).2.2 rfl]
  have hαe : ∀ i e, e = 0 ∨ e = 1 → IsEmbedding (α i e) := fun i e he =>
    ((α i e).continuous.isClosedEmbedding fun u v h => (Prod.mk.inj ((hd i).injective
      (show d i (u, e) = d i (v, e) by rw [hd2 i e he, hd2 i e he, h]))).1).isEmbedding
  have hαr : ∀ i e u, ‖(α i e u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1 := fun i e u => hrim i (u, e)
  have hαd : ∀ e, e = 0 ∨ e = 1 →
      Pairwise fun i j => Disjoint (range (α i e)) (range (α j e)) := fun e he i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (hdis hij) ⟨(u, e), rfl⟩ ⟨(v, e), by rw [hd2 i e he, hd2 j e he, hv]⟩
  obtain ⟨Φ₀, hΦ₀, hΦ₀α⟩ := exists_homeomorph_chords (fun i => α i 0)
    (fun i => hαe i 0 (Or.inl rfl)) (fun i => hαr i 0) (hαd 0 (Or.inl rfl))
  obtain ⟨Φ₁, hΦ₁, hΦ₁α⟩ := exists_homeomorph_chords (fun i => α i 1)
    (fun i => hαe i 1 (Or.inr rfl)) (fun i => hαr i 1) (hαd 1 (Or.inr rfl))
  let K : Fin n → Set (closedBall (0 : ℂ) 1) := fun i =>
    {z | chordMap (α i 0 0) (α i 0 1) z = 0}
  replace hΦ₁α : ∀ i, Φ₁ '' range (α i 1) = K i := fun i => by
    rw [hΦ₁α i, show α i 1 0 = α i 0 0 from hline i 0 (Or.inl rfl) 1,
      show α i 1 1 = α i 0 1 from hline i 1 (Or.inr rfl) 1]
  obtain ⟨g, hgc, hgb, hg2, hgw, hge⟩ := exists_endsMap Φ₀ Φ₁ hΦ₀ hΦ₁
  have hends : ∀ i, ‖(α i 0 0 : ℂ)‖ = 1 ∧ ‖(α i 0 1 : ℂ)‖ = 1 ∧ (α i 0 0 : ℂ) ≠ α i 0 1 :=
    fun i => ⟨(hαr i 0 0).2 (Or.inl rfl), (hαr i 0 1).2 (Or.inr rfl), fun h =>
      zero_ne_one (α := I) ((hαe i 0 (Or.inl rfl)).injective (Subtype.ext h))⟩
  -- the squares to be reached
  have hgood' : ∀ i, IsGoodCut Space Plane S (K i ×ˢ univ) := fun i => by
    obtain ⟨hp, hq, hpq⟩ := hends i
    let f : ℂ × ℝ →ᵃ[ℝ] ℝ :=
      (chordMap (α i 0 0) (α i 0 1)).comp (LinearMap.fst ℝ ℂ ℝ).toAffineMap
    have hsign : (∃ x ∈ closedBall (0 : ℂ × ℝ) 1, f x < 0) ∧
        ∃ x ∈ closedBall (0 : ℂ × ℝ) 1, 0 < f x := by
      set b : ℂ := (α i 0 0 : ℂ)
      set w : ℂ := (α i 0 1 : ℂ) - b with hw
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
      -- the rim points square to the chord lie on its two sides
      have him : |(b * conj w).im| < ‖w‖ := by
        refine abs_lt_of_sq_lt_sq ?_ hw0.le
        rw [← Complex.normSq_eq_norm_sq]
        have hb : b.re * b.re + b.im * b.im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hp, one_pow]
        have hq' : (b.re + w.re) * (b.re + w.re) + (b.im + w.im) * (b.im + w.im) = 1 := by
          rw [← Complex.add_re, ← Complex.add_im, hw, add_sub_cancel, ← Complex.normSq_apply,
            Complex.normSq_eq_norm_sq, hq, one_pow]
        have hpos : 0 < w.re * w.re + w.im * w.im := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
          positivity
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        nlinarith
      have hv : ∀ s : ℝ, |s| = 1 → (((s / ‖w‖ : ℝ) * (Complex.I * w), (0 : ℝ)) : ℂ × ℝ) ∈
          closedBall (0 : ℂ × ℝ) 1 ∧ f (((s / ‖w‖ : ℝ) * (Complex.I * w), (0 : ℝ))) =
            s * ‖w‖ - (b * conj w).im := fun s hs => by
        refine ⟨mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨?_, by simp⟩), ?_⟩
        · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_div, hs, abs_norm, one_div_mul_cancel hw0.ne']
        · show chordMap b (α i 0 1) ((s / ‖w‖ : ℝ) * (Complex.I * w)) = _
          rw [chordMap_apply, ← hw, sub_mul, Complex.sub_im, mul_assoc, mul_assoc,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp
          field_simp
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
      obtain ⟨h1, h2⟩ := abs_lt.1 him
      exact ⟨⟨_, (hv (-1) (by simp)).1, by rw [(hv (-1) (by simp)).2]; linarith⟩,
        ⟨_, (hv 1 (by simp)).1, by rw [(hv 1 (by simp)).2]; linarith⟩⟩
    have key := (isGoodCut_hyperplane (E := Space) (F := Plane) (f := f)
      (by simp [Complex.finrank_real_complex]) (by simp [Complex.finrank_real_complex])
      (convex_closedBall (0 : ℂ × ℝ) 1) (isCompact_closedBall _ _)
      (by simp [interior_closedBall (0 : ℂ × ℝ) one_ne_zero]) hsign.1 hsign.2).image a.symm
      (S' := S) (by
        rw [a.image_symm]
        ext p
        simp only [mem_preimage, frontier_closedBall (0 : ℂ × ℝ) one_ne_zero,
          mem_sphere_zero_iff_norm, haS]
        rfl)
    convert key using 1
    rw [a.image_symm]
    ext p
    simp [K, f, ha]
  have hgD : ∀ i, g '' (range (d i) ∩ S) = (K i ×ˢ univ) ∩ S := fun i => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨⟨u, t⟩, rfl⟩, hp⟩, rfl⟩
      refine ⟨⟨?_, mem_univ _⟩, hgb.mapsTo hp⟩
      rcases hp with hw | ht | ht
      · rw [hgw _ hw]
        rcases (hrim i _).1 hw with rfl | rfl
        · rw [hline i 0 (Or.inl rfl) t]
          simp [K, α, chordMap_apply]
        · rw [hline i 1 (Or.inr rfl) t]
          simp [K, α, chordMap_apply]
          ring
      · obtain rfl := (hP i (u, t)).1.1 ht
        rw [hd2 i 0 (Or.inl rfl), (hge _).1]
        exact (hΦ₀α i).subset (mem_image_of_mem _ (mem_range_self u))
      · obtain rfl := (hP i (u, t)).2.1 ht
        rw [hd2 i 1 (Or.inr rfl), (hge _).2]
        exact (hΦ₁α i).subset (mem_image_of_mem _ (mem_range_self u))
    · rintro ⟨z, t⟩ ⟨⟨hz, -⟩, hp⟩
      rcases hp with hw | rfl | rfl
      · have hends' : z = α i 0 0 ∨ z = α i 0 1 := by
          by_contra! hne
          exact chordMap_ne_zero (hends i).1 (hends i).2.1 (hends i).2.2 hw
            (fun e => hne.1 (Subtype.ext e)) (fun e => hne.2 (Subtype.ext e)) hz
        obtain ⟨e, he, rfl⟩ : ∃ e : I, (e = 0 ∨ e = 1) ∧ z = α i 0 e := by
          rcases hends' with h | h
          exacts [⟨0, Or.inl rfl, h⟩, ⟨1, Or.inr rfl, h⟩]
        obtain ⟨u, hu⟩ : ∃ u : I, (d i (e, u)).2 = t :=
          intermediate_value_univ (0 : I) 1 (by fun_prop : Continuous fun u => (d i (e, u)).2)
            (by rw [(hP i (e, 0)).1.2 rfl, (hP i (e, 1)).2.2 rfl]; exact ⟨t.2.1, t.2.2⟩)
        exact ⟨(α i 0 e, t), ⟨⟨(e, u), Prod.ext (hline i e he u) hu⟩, Or.inl hw⟩, hgw _ hw⟩
      · obtain ⟨_, ⟨u, rfl⟩, e⟩ := (hΦ₀α i).symm.subset hz
        exact ⟨(α i 0 u, 0), ⟨⟨(u, 0), hd2 i 0 (Or.inl rfl) u⟩, Or.inr (Or.inl rfl)⟩,
          by rw [(hge _).1, e]⟩
      · obtain ⟨_, ⟨u, rfl⟩, e⟩ := (hΦ₁α i).symm.subset hz
        exact ⟨(α i 1 u, 1), ⟨⟨(u, 1), hd2 i 1 (Or.inr rfl) u⟩, Or.inr (Or.inr rfl)⟩,
          by rw [(hge _).2, e]⟩
  obtain ⟨h, hhS, hhD⟩ := exists_homeomorph_image_eq hX (D := fun i => range (d i))
    (D' := fun i => K i ×ˢ univ) hdis
    (fun i j hij => disjoint_left.2 fun p hp hq => disjoint_left.1
      (disjoint_chordMap (hαe i 0 (Or.inl rfl)) (hαr i 0) (hαr j 0) (hαe j 0 (Or.inl rfl))
        (hαd 0 (Or.inl rfl) hij)) hp.1 hq.1)
    (fun i => let ⟨A, B, hc, _⟩ := hgood i; ⟨A, B, hc⟩)
    (fun i => let ⟨A, B, hc, _⟩ := hgood' i; ⟨A, B, hc⟩)
    (fun i _ _ => Or.inl ⟨hgood i, hgood' i⟩) hgc hgb hgD
  refine ⟨h, fun p hp => (hhS (Or.inl hp)).trans (hgw p hp), fun p => ?_, hhD⟩
  by_cases hp : p ∈ S
  · rw [hhS hp, hg2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hhp : h p ∉ S := fun hq => by
    obtain ⟨q, hq', e⟩ := hgb.surjOn hq
    exact hp (h.injective ((hhS hq').trans e) ▸ hq')
  exact ⟨iff_of_false (fun e => hhp (Or.inr (Or.inl e))) fun e => hp (Or.inr (Or.inl e)),
    iff_of_false (fun e => hhp (Or.inr (Or.inr e))) fun e => hp (Or.inr (Or.inr e))⟩

end SkeinStructure.Guts

end
