/-
A Humphries system of symmetric circles on the standard surface of genus two.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Bridge.Proofs.Surface.SymmetricBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StandardNecklace
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.OpenBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HalfTurn

/-!
# Humphries' curves invariant under the half turn

On the standard surface of genus two the three circles over the gaps and the boundary circles of
the two holes form a chain of five circles, each mapped to itself by the half turn about the axis,
which exchanges the sides of each.  In Humphries' labelling they are `1, 2, 3, 4, 0`.

## Main result

* `Canon.StandardSurface.exists_symmetricChain`: the system, with a positive band about each circle
  whose twist is homotopic to a homeomorphism that commutes with the half turn.
-/

noncomputable section

open Set Function Filter
open scoped Manifold Topology ContDiff Real

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- A band is positive for one of the two orientations. -/
private theorem isOrientationPreserving_or_neg (o : ManifoldOrientation (𝓡 2) (Surface g))
    {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e) :
    IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o e ∨
      IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation (-o) e := by
  have h : ∀ o' : ManifoldOrientation (𝓡 2) (Surface g),
      PreservesOrientationAt Canon.Skein.Torus.planeManifoldOrientation o' e 0 →
      IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o' e := fun o' h0 q =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (he.contMDiff.of_le (by simp)) y) (fun y _ => he.bijective_mfderiv y)
      (mem_univ 0) h0 (mem_univ q)
  exact (preservesOrientationAt_or_neg (o := Canon.Skein.Torus.planeManifoldOrientation) (o' := o)
    (f := e) (x := ((0, 0) : ℝ × ℝ)) (he.bijective_mfderiv _)).imp (h o) (h (-o))

/-- A band invariant under the half turn, whose height changes sign under it and whose core
passes at `0`, but not at `1 / 4`, through its axis, has a positive band with a symmetric twist. -/
private theorem exists_symmetric (o : ManifoldOrientation (𝓡 2) (Surface g))
    {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e) (j j' : Fin 3)
    (hj : (j = 1 ∧ j' = 2) ∨ (j = 2 ∧ j' = 1))
    (hrange : ∀ x ∈ range e, halfTurn g x ∈ range e)
    (hsign : ∀ s t, SignType.sign (incl (e (s, t)) j) = SignType.sign t)
    (hsin : ∀ s t, SignType.sign (incl (e (s, t)) j') = SignType.sign (Real.sin (2 * π * s))) :
    ∃ (e' : ℝ × ℝ → Surface g) (_ : IsAnnularBand (𝓡 2) e'),
      IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o e' ∧
      (∀ s, e' (s, 0) = e (s, 0)) ∧
      ∃ h : Surface g ≃ₜ Surface g, (∀ x, h (halfTurn g x) = halfTurn g (h x)) ∧
        ∃ hc : Continuous (Band.twist e' 1),
          ContinuousMap.Homotopic (h : C(Surface g, Surface g)) ⟨Band.twist e' 1, hc⟩ := by
  have hflip : ∀ (i : Fin 3), i = 1 ∨ i = 2 → ∀ x, incl (halfTurn g x) i = -incl x i := by
    intro i hi x
    rcases hi with rfl | rfl <;> simp [incl_halfTurn, axisTurn_apply]
  have hj1 : j = 1 ∨ j = 2 := hj.imp (·.1) (·.1)
  have hj2 : j' = 1 ∨ j' = 2 := (hj.imp (·.2) (·.2)).symm
  have main : ∀ e' : ℝ × ℝ → Surface g, IsAnnularBand (𝓡 2) e' → range e' = range e →
      (∀ s, e' (s, 0) = e (s, 0)) →
      (∃ σ : SignType, σ ≠ 0 ∧ ∀ s t, SignType.sign (incl (e' (s, t)) j) = σ * SignType.sign t) →
      ∃ h : Surface g ≃ₜ Surface g, (∀ x, h (halfTurn g x) = halfTurn g (h x)) ∧
        ∃ hc : Continuous (Band.twist e' 1),
          ContinuousMap.Homotopic (h : C(Surface g, Surface g)) ⟨Band.twist e' 1, hc⟩ := by
    rintro e' he' hr hcore ⟨σ, hσ, hs⟩
    refine he'.exists_commute_homotopic_twist (halfTurn g) (halfTurn g).left_inv
      (by rw [hr]; exact hrange) (fun q q' h => ?_) ?_ ?_
    · have h1 := congrArg (fun x => SignType.sign (incl x j)) h
      simp only [hflip j hj1, Left.sign_neg] at h1
      rw [show q = (q.1, q.2) from rfl, hs, show q' = (q'.1, q'.2) from rfl, hs,
        ← mul_neg] at h1
      exact (mul_left_cancel₀ hσ h1).symm
    · have h1 : incl (e' (0, 0)) j = 0 :=
        sign_eq_zero_iff.1 (by rw [hs, sign_zero, mul_zero])
      have h2 : incl (e' (0, 0)) j' = 0 :=
        sign_eq_zero_iff.1 (by rw [hcore, hsin]; simp)
      refine isEmbedding_incl.injective ?_
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · ext i
        fin_cases i <;> simp [incl_halfTurn, axisTurn_apply, h1, h2]
    · intro h
      have h1 := congrArg (fun x => incl x j') h
      simp only [hflip j' hj2] at h1
      have h2 : incl (e' (1 / 4, 0)) j' = 0 := by linarith
      have h3 := hsin (1 / 4) 0
      rw [← hcore, h2, sign_zero, show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two,
        sign_one] at h3
      exact zero_ne_one h3
  rcases isOrientationPreserving_or_neg o he with hp | hp
  · exact ⟨e, he, hp, fun _ => rfl, main e he rfl (fun _ => rfl)
      ⟨1, one_ne_zero, fun s t => by rw [hsign, one_mul]⟩⟩
  · refine ⟨fun q => e (q.1, -q.2), Band.isAnnularBand_exchange_sides he,
      he.isOrientationPreserving_exchange_sides hp, fun s => by simp, ?_⟩
    refine main _ (Band.isAnnularBand_exchange_sides he) ?_ (fun s => by simp)
      ⟨-1, by decide, fun s t => ?_⟩
    · ext x
      exact ⟨fun ⟨q, hq⟩ => ⟨_, hq⟩, fun ⟨q, hq⟩ => ⟨(q.1, -q.2), by simpa using hq⟩⟩
    · rw [hsign, Left.sign_neg, neg_one_mul]

/-- A continuous path in the horizontal plane stays in one collar. -/
private theorem mem_collar_of_continuous {q : ℝ → Surface g} (hq : Continuous q)
    (hz : ∀ t, incl (q t) 2 = 0) {l : Option (Fin g)} (h0 : q 0 ∈ collar g l) (t : ℝ) :
    q t ∈ collar g l := by
  have hopen : ∀ l' : Option (Fin g), IsOpen (q ⁻¹' collar g l') := fun l' =>
    ((isOpen_lt ((contDiff_factor g l').continuous.comp isEmbedding_incl.continuous)
      continuous_const).inter (isOpen_lt
        (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp isEmbedding_incl.continuous).abs)
        continuous_const)).preimage hq
  have hcompl : (q ⁻¹' collar g l)ᶜ = ⋃ l' ∈ ({l}ᶜ : Set (Option (Fin g))), q ⁻¹' collar g l' := by
    ext s
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_singleton_iff, exists_prop]
    refine ⟨fun h => ?_, fun ⟨l', hne, hl'⟩ h => hne (collar_unique hl' h)⟩
    obtain ⟨l', hl'⟩ := exists_mem_collar (hz s)
    exact ⟨l', fun e => h (e ▸ hl'), hl'⟩
  have hclopen : IsClopen (q ⁻¹' collar g l) :=
    ⟨⟨hcompl ▸ isOpen_biUnion fun l' _ => hopen l'⟩, hopen l⟩
  exact eq_univ_iff_forall.1 (hclopen.eq_univ ⟨0, h0⟩) t

/-- The arctangent in turns. -/
private theorem isOpenEmbedding_arctan_turns (s₀ : ℝ) :
    Topology.IsOpenEmbedding fun x : ℝ => s₀ + Real.arctan x / (2 * π) := by
  have h1 : Topology.IsOpenEmbedding Real.arctan :=
    Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl
  convert ((Homeomorph.mulRight₀ (2 * π)⁻¹ (by positivity)).trans
    (Homeomorph.addLeft s₀)).isOpenEmbedding.comp h1 using 1
  ext x
  simp [div_eq_mul_inv]

/-- The circle over a gap crosses the boundary circle of a neighbouring hole once. -/
private theorem crossOnce_gap_collar {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e)
    {k : ℕ} (hk : k ≤ g) (hr : range e = gap g k)
    (hs : ∀ s t, SignType.sign (incl (e (s, t)) 1) = SignType.sign t ∧
      SignType.sign (incl (e (s, t)) 2) = SignType.sign (Real.sin (2 * π * s)) ∧
      SignType.sign (gapCentre k - incl (e (s, t)) 0) = SignType.sign (Real.cos (2 * π * s)))
    {i : Fin g} (hik : (i : ℕ) = k ∨ (i : ℕ) + 1 = k) :
    _root_.Surface.CrossOnce (gap g k ∩ {p | incl p 1 = 0})
      (collar g (some i) ∩ {p | incl p 2 = 0}) := by
  obtain ⟨s₀, hsin, hcos⟩ : ∃ s₀ : ℝ, Real.sin (2 * π * s₀) = 0 ∧
      (((i : ℕ) = k ∧ Real.cos (2 * π * s₀) = -1) ∨
        ((i : ℕ) + 1 = k ∧ Real.cos (2 * π * s₀) = 1)) := by
    rcases hik with h | h
    · exact ⟨1 / 2, by rw [show 2 * π * (1 / 2) = π by ring, Real.sin_pi],
        .inl ⟨h, by rw [show 2 * π * (1 / 2) = π by ring, Real.cos_pi]⟩⟩
    · exact ⟨0, by simp, .inr ⟨h, by simp⟩⟩
  have hz : ∀ s t, Real.sin (2 * π * s) = 0 → incl (e (s, t)) 2 = 0 := fun s t h =>
    sign_eq_zero_iff.1 (by rw [(hs s t).2.1, h, sign_zero])
  have hy : ∀ s, incl (e (s, 0)) 1 = 0 := fun s =>
    sign_eq_zero_iff.1 (by rw [(hs s 0).1, sign_zero])
  have hgap : ∀ q, e q ∈ gap g k := fun q => hr ▸ mem_range_self q
  -- the crossing point
  have hp : e (s₀, 0) ∈ collar g (some i) := by
    obtain ⟨l, hl⟩ := exists_mem_collar (hz s₀ 0 hsin)
    have hx := (hs s₀ 0).2.2
    rcases axisPoint_cases hk (hgap (s₀, 0)) (hy s₀)
        (factor_eq_zero_of_mem_collar hl (hz s₀ 0 hsin)) with
      ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ | ⟨j, rfl, e1, e2⟩ | ⟨j, rfl, e1, e2⟩ <;>
    rcases hcos with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> rw [e4] at hx
    · rw [sign_neg (by norm_num : (-1 : ℝ) < 0), sign_eq_neg_one_iff, gapCentre, e2, e1] at hx
      push_cast at hx
      linarith [(g.cast_nonneg (α := ℝ))]
    · omega
    · exact absurd i.2 (by omega)
    · rw [sign_one, sign_eq_one_iff, gapCentre, e2] at hx
      linarith
    · rwa [show i = j from Fin.ext (by omega)]
    · rw [sign_one, sign_eq_one_iff, gapCentre, e2] at hx
      linarith
    · rw [sign_neg (by norm_num : (-1 : ℝ) < 0), sign_eq_neg_one_iff, gapCentre, e2] at hx
      linarith
    · rwa [show i = j from Fin.ext (by omega)]
  have hcol := mem_collar_of_continuous (he.contMDiff.continuous.comp (Continuous.prodMk_right s₀))
    (fun t => hz s₀ t hsin) hp
  -- it is the only common point
  have honly : (gap g k ∩ {p | incl p 1 = 0}) ∩ (collar g (some i) ∩ {p | incl p 2 = 0}) =
      {e (s₀, 0)} := by
    refine Subset.antisymm (fun p hp' => ?_) (singleton_subset_iff.2
      ⟨⟨hgap _, hy s₀⟩, hp, hz s₀ 0 hsin⟩)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp'
    refine eq_of_axis h2 h4 (hy s₀) (hz s₀ 0 hsin) ?_
    rcases axisPoint_cases hk h1 h2 (factor_eq_zero_of_mem_collar h3 h4) with
      ⟨e, -⟩ | ⟨e, -⟩ | ⟨j, e, e1, e2⟩ | ⟨j, e, e1, e2⟩ <;> simp at e <;> subst e <;>
    rcases axisPoint_cases hk (hgap (s₀, 0)) (hy s₀)
        (factor_eq_zero_of_mem_collar hp (hz s₀ 0 hsin)) with
      ⟨e, -⟩ | ⟨e, -⟩ | ⟨j', e, e3, e4⟩ | ⟨j', e, e3, e4⟩ <;> simp at e <;> subst e <;>
    first | omega | linarith
  refine ⟨fun w => e (s₀ + Real.arctan w.1 / (2 * π), w.2), ?_, ?_, ?_, ?_⟩
  · have hι : Topology.IsOpenEmbedding
        fun w : ℝ × ℝ => ((s₀ + Real.arctan w.1 / (2 * π), w.2) : ℝ × ℝ) :=
      (isOpenEmbedding_arctan_turns s₀).prodMap Topology.IsOpenEmbedding.id
    refine .of_continuous_injective_isOpenMap (he.contMDiff.continuous.comp hι.continuous)
      (fun w w' h => hι.injective ?_) (he.isLocalDiffeomorph.isOpenMap.comp hι.isOpenMap)
    obtain ⟨h2, m, hm⟩ := he.injective_mod _ _ h
    have hb : ∀ x : ℝ, |Real.arctan x / (2 * π)| < 1 / 4 := fun x => by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_lt_iff₀ (by positivity)]
      have := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
      linarith
    obtain ⟨a1, a2⟩ := abs_lt.1 (hb w.1)
    obtain ⟨b1, b2⟩ := abs_lt.1 (hb w'.1)
    simp only at hm h2
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 (abs_lt.2 ⟨by
      exact_mod_cast (show (-1 : ℝ) < m by linarith), by
      exact_mod_cast (show (m : ℝ) < 1 by linarith)⟩)
    refine Prod.ext ?_ h2
    rw [hm0, Int.cast_zero, add_zero] at hm
    exact hm.symm
  · simpa using honly
  · ext w
    refine ⟨fun h => sign_eq_zero_iff.1 ?_, fun h => ⟨hgap _, ?_⟩⟩
    · rw [← (hs _ _).1, show incl (e (_, w.2)) 1 = 0 from h.2, sign_zero]
    · show incl (e (_, w.2)) 1 = 0
      rw [show w.2 = 0 from h]
      exact hy _
  · ext w
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : Real.sin (2 * π * (s₀ + Real.arctan w.1 / (2 * π))) = 0 :=
        sign_eq_zero_iff.1 (by rw [← (hs _ w.2).2.1, show incl (e (_, w.2)) 2 = 0 from h.2,
          sign_zero])
      rw [mul_add, mul_div_cancel₀ _ (by positivity), Real.sin_add, hsin, zero_mul, zero_add,
        mul_eq_zero, or_iff_right (by rcases hcos with ⟨-, c⟩ | ⟨-, c⟩ <;> norm_num [c])] at h1
      rw [Real.sin_eq_zero_iff_of_lt_of_lt
        (by linarith [Real.neg_pi_div_two_lt_arctan w.1, Real.pi_pos])
        (by linarith [Real.arctan_lt_pi_div_two w.1, Real.pi_pos])] at h1
      exact Real.arctan_eq_zero_iff.1 h1
    · have hw : s₀ + Real.arctan w.1 / (2 * π) = s₀ := by
        rw [show w.1 = 0 from h, Real.arctan_zero, zero_div, add_zero]
      rw [mem_preimage, hw]
      exact ⟨hcol w.2, hz s₀ w.2 hsin⟩

/-- **The symmetric system.** The standard surface of genus two has a Humphries system of circles
with positive bands whose twists are homotopic to homeomorphisms commuting with the half turn. -/
theorem exists_symmetricChain (o : ManifoldOrientation (𝓡 2) (Surface 2)) :
    ∃ c : ℕ → Set (Surface 2), _root_.Surface.IsHumphriesSystem 2 c ∧
      ∀ i, ∃ (e : ℝ × ℝ → Surface 2) (_ : IsAnnularBand (𝓡 2) e),
        IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o e ∧
        range (fun s : ℝ => e (s, 0)) = c i ∧
        ∃ h : Surface 2 ≃ₜ Surface 2, (∀ x, h (halfTurn 2 x) = halfTurn 2 (h x)) ∧
          ∃ hc : Continuous (Band.twist e 1),
            ContinuousMap.Homotopic (h : C(Surface 2, Surface 2)) ⟨Band.twist e 1, hc⟩ := by
  choose Bm hBm hBmr hBms using fun k : Fin 3 =>
    exists_meridianBand (g := 2) (k := (k : ℕ)) (Nat.lt_succ_iff.1 k.2)
  choose Be hBe hBer hBes using fun l : Fin 2 => exists_equatorBand (g := 2) (some l)
  -- the circles
  have hM : ∀ k, (range fun s : ℝ => Bm k (s, 0)) = gap 2 k ∩ {p | incl p 1 = 0} := fun k => by
    rw [← hBmr k]
    refine Subset.antisymm (range_subset_iff.2 fun s => ⟨⟨_, rfl⟩,
      sign_eq_zero_iff.1 (by rw [(hBms k s 0).1, sign_zero])⟩) ?_
    rintro _ ⟨⟨⟨s, t⟩, rfl⟩, h⟩
    have ht : t = 0 := sign_eq_zero_iff.1 (by rw [← (hBms k s t).1, show incl _ 1 = 0 from h,
      sign_zero])
    exact ⟨s, by rw [ht]⟩
  have hE : ∀ l, (range fun s : ℝ => Be l (s, 0)) = collar 2 (some l) ∩ {p | incl p 2 = 0} :=
    fun l => by
    rw [← hBer l]
    refine Subset.antisymm (range_subset_iff.2 fun s => ⟨⟨_, rfl⟩,
      sign_eq_zero_iff.1 (by rw [(hBes l s 0).1, sign_zero])⟩) ?_
    rintro _ ⟨⟨⟨s, t⟩, rfl⟩, h⟩
    have ht : t = 0 := sign_eq_zero_iff.1 (by rw [← (hBes l s t).1, show incl _ 2 = 0 from h,
      sign_zero])
    exact ⟨s, by rw [ht]⟩
  let B : ℕ → ℝ × ℝ → Surface 2 := fun i =>
    if hi : i = 2 ∨ i = 4 then Be ⟨i / 2 - 1, by omega⟩
    else Bm ⟨if i = 1 then 0 else if i = 3 then 1 else 2, by split_ifs <;> omega⟩
  have hcases : ∀ i, IsAnnularBand (𝓡 2) (B i) ∧
      ((∃ l : Fin 2, i = 2 * (l : ℕ) + 2 ∧ B i = Be l) ∨
        ∃ k : Fin 3, B i = Bm k ∧ (i ∈ _root_.Surface.humphriesIndices 2 →
          i = 2 * (k : ℕ) + 1 ∨ (i = 0 ∧ (k : ℕ) = 2))) := fun i => by
    by_cases hi : i = 2 ∨ i = 4
    · simp only [B, dif_pos hi]
      exact ⟨hBe _, .inl ⟨_, by rcases hi with rfl | rfl <;> rfl, rfl⟩⟩
    · simp only [B, dif_neg hi]
      refine ⟨hBm _, .inr ⟨_, rfl, fun h => ?_⟩⟩
      simp only [_root_.Surface.humphriesIndices, if_pos le_rfl, Finset.mem_range] at h
      dsimp only
      split_ifs <;> omega
  -- symmetric bands
  have hturn : ∀ x : Surface 2, incl (halfTurn 2 x) 0 = incl x 0 ∧
      |incl (halfTurn 2 x) 1| = |incl x 1| ∧ |incl (halfTurn 2 x) 2| = |incl x 2| ∧
      ∀ l, factor 2 l (incl (halfTurn 2 x)) = factor 2 l (incl x) := fun x => by
    refine ⟨?_, ?_, ?_, fun l => ?_⟩
    · simp [incl_halfTurn, axisTurn_apply]
    · simp [incl_halfTurn, axisTurn_apply]
    · simp [incl_halfTurn, axisTurn_apply]
    · cases l <;> simp [factor, incl_halfTurn, axisTurn_apply]
  have hsym : ∀ i, ∃ (e : ℝ × ℝ → Surface 2) (_ : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o e ∧
        (∀ s, e (s, 0) = B i (s, 0)) ∧
        ∃ h : Surface 2 ≃ₜ Surface 2, (∀ x, h (halfTurn 2 x) = halfTurn 2 (h x)) ∧
          ∃ hc : Continuous (Band.twist e 1),
            ContinuousMap.Homotopic (h : C(Surface 2, Surface 2)) ⟨Band.twist e 1, hc⟩ :=
      fun i => by
    rcases (hcases i).2 with ⟨l, -, hB⟩ | ⟨k, hB, -⟩ <;> rw [hB]
    · refine exists_symmetric o (hBe l) 2 1 (.inr ⟨rfl, rfl⟩) (fun x hx => ?_)
        (fun s t => (hBes l s t).1) (fun s t => (hBes l s t).2.1)
      rw [hBer] at hx ⊢
      obtain ⟨-, -, h2, hf⟩ := hturn x
      exact ⟨(hf _).trans_lt hx.1, h2.trans_lt hx.2⟩
    · refine exists_symmetric o (hBm k) 1 2 (.inl ⟨rfl, rfl⟩) (fun x hx => ?_)
        (fun s t => (hBms k s t).1) (fun s t => (hBms k s t).2.1)
      rw [hBmr] at hx ⊢
      obtain ⟨h0, h1, -, -⟩ := hturn x
      exact ⟨h1.trans_lt hx.1, fun h => h0 ▸ hx.2.1 h, fun h => h0 ▸ hx.2.2 h⟩
  -- the pattern
  let c : ℕ → Set (Surface 2) := fun i => range fun s : ℝ => B i (s, 0)
  have hcross : ∀ i ∈ _root_.Surface.humphriesIndices 2, ∀ j ∈ _root_.Surface.humphriesIndices 2,
      (_root_.Surface.humphriesMeets i j → _root_.Surface.CrossOnce (c i) (c j)) ∧
        (i ≠ j → ¬_root_.Surface.humphriesMeets i j → Disjoint (c i) (c j)) := by
    intro i hi j hj
    have hdis : ∀ (k : Fin 3) (l : Fin 2), ¬((l : ℕ) = k ∨ (l : ℕ) + 1 = k) →
        Disjoint (gap 2 k ∩ {p | incl p 1 = 0}) (collar 2 (some l) ∩ {p | incl p 2 = 0}) := by
      refine fun k l hne => disjoint_left.2 fun p h1 h2 => hne ?_
      rcases axisPoint_cases (Nat.lt_succ_iff.1 k.2) h1.1 h1.2
          (factor_eq_zero_of_mem_collar h2.1 h2.2) with
        ⟨e, -⟩ | ⟨e, -⟩ | ⟨m, e, e1, -⟩ | ⟨m, e, e1, -⟩ <;> simp at e <;> subst e
      exacts [.inl e1, .inr e1]
    simp only [_root_.Surface.humphriesMeets, c]
    rcases (hcases i).2 with ⟨l, hil, hBi⟩ | ⟨k, hBi, hik⟩ <;>
      rcases (hcases j).2 with ⟨l', hjl, hBj⟩ | ⟨k', hBj, hjk⟩ <;>
      simp only [hBi, hBj, hM, hE]
    · refine ⟨fun h => absurd h (by omega), fun hne _ => disjoint_left.2 fun p h h' => hne ?_⟩
      have : l = l' := Option.some.inj (collar_unique h.1 h'.1)
      rw [hil, hjl, this]
    · have := hjk hj
      refine ⟨fun h => (crossOnce_gap_collar (hBm k') (Nat.lt_succ_iff.1 k'.2) (hBmr k') (hBms k')
        (i := l) (by omega)).symm, fun _ h => (hdis k' l (by omega)).symm⟩
    · have := hik hi
      refine ⟨fun h => crossOnce_gap_collar (hBm k) (Nat.lt_succ_iff.1 k.2) (hBmr k) (hBms k)
        (by omega), fun _ h => hdis k l' (by omega)⟩
    · have := hik hi
      have := hjk hj
      refine ⟨fun h => absurd h (by omega), fun hne _ => disjoint_left.2 fun p h h' => hne ?_⟩
      have := gap_unique (Nat.lt_succ_iff.1 k.2) (Nat.lt_succ_iff.1 k'.2) h.1 h'.1
      simp only [_root_.Surface.humphriesIndices, if_pos le_rfl, Finset.mem_range] at hi hj
      omega
  refine ⟨c, ⟨fun i hi => ?_, fun i hi j hj h => (hcross i hi j hj).1 h,
    fun i hi j hj hne h => (hcross i hi j hj).2 hne h⟩, fun i => ?_⟩
  · refine ⟨?_, ?_⟩
    · obtain ⟨f, hf, hinj, hr⟩ := ((hcases i).1.parallel 0).exists_circleMap
      rw [show c i = range f from hr.symm]
      exact _root_.Surface.isSimpleClosedCurve_range_of_injective ⟨f, hf⟩ hinj
    · obtain ⟨j, hj, hij⟩ : ∃ j ∈ _root_.Surface.humphriesIndices 2,
          _root_.Surface.humphriesMeets j i := by
        refine ⟨if i = 0 then 4 else if i = 1 then 2 else if i = 2 then 3 else if i = 3 then 4
          else 0, ?_, ?_⟩ <;>
        · simp only [_root_.Surface.humphriesIndices, _root_.Surface.humphriesMeets, if_pos le_rfl,
            Finset.mem_range] at hi ⊢
          split_ifs <;> omega
      obtain ⟨-, a', -, -, -, ht, hinter⟩ := _root_.Surface.Transversality.exists_isTransverse_pair
        o (a := (hcases j).1.parallel 0) (b := (hcases i).1.parallel 0) ((hcross j hj i hi).1 hij)
        isClosed_empty (disjoint_empty _)
      have : ConnectedSpace (Surface 2) := (isSurfaceOfType 2).connectedSpace
      refine ClosedOrientedManifold.isConnected_compl_of_isTransverse
        { carrier := Surface 2, orientation := o } ht.symm ?_
      obtain ⟨φ, -, h1, -⟩ := (hcross j hj i hi).1 hij
      rw [inter_comm, hinter]
      exact h1.symm ▸ ncard_singleton _
  · obtain ⟨e, he, hpos, hcore, hh⟩ := hsym i
    exact ⟨e, he, hpos, congrArg range (funext hcore), hh⟩

end Canon.StandardSurface
