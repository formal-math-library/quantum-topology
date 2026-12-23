import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.CurveSense
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint

/-!
# Two curves crossing once are carried to one another with their senses

The twist of each of two curves crossing once along a band of the other gives, up to isotopy, the
rounded crossing, and the two ways of running along it that come from the senses of the curves
agree. So composites of these twists and of isotopies carry the first curve to the second with its
sense, whichever senses were given to the two curves.

## Main results

* `CobordismLow.exists_sameSense_of_crossing`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace CobordismLow

open Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The twist along a band of a curve of the crossing curve is carried by an isotopy to the loop
that rounds the crossing, with a parameter of the same sense. -/
theorem exists_twist_sameSense_cornerLoop (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {f : ℝ × ℝ → F} {c d : SimpleClosedCurve (𝓡 2) F} {v r ε : ℝ}
    (hf : IsFibredBand f c v) (hr : 0 < r) (hrv : r < v) (hε : 0 < ε) (hεr : 2 * ε ≤ r)
    (hfU : f '' strip v ⊆ U) (hcU : c.range ⊆ U) (hd : ∀ x, f (x, 0) = d x) :
    ∃ (β : ℝ × ℝ → F) (k : F → F) (L : SimpleClosedCurve (𝓡 2) F), IsAnnularBand (𝓡 2) β ∧
      range β ⊆ U ∧ (∀ x, β (x, 0) = d x) ∧ IsIsotopicToIdIn (𝓡 2) U k ∧
      SameSense (k ∘ Band.twist β 1 ∘ c.toFun) L.toFun ∧
      L.range = cornerRange f c v (cornerPath ε) ∧
      ∀ t ∈ Icc (-(1 / 4) : ℝ) (3 / 4), ∀ᶠ s in 𝓝 t, L s = cornerCurve f c v (cornerPath ε) s := by
  have hr4 : r < 1 / 4 := by linarith [hf.width_lt]
  obtain ⟨Φ, hΦ, -, hTim⟩ := hf.exists_twist_cornerRange hr hrv
  obtain ⟨hβ, hrange⟩ := (hf.band.mono hr hrv.le).isBand_squeezeLine
  set β := fun q : ℝ × ℝ => f (q.1, squeezeLine r q.2) with hβdef
  have hβv : range β ⊆ f '' strip v := fun x hx => image_mono
    (fun q hq => lt_trans (show |q.2| < r from hq) hrv) (hrange ▸ hx)
  obtain ⟨H, hH, hHper, hfam⟩ := hf.exists_cornerLoopFamily hΦ (isCornerPath_cornerPath hε hεr hr4)
      hrv
  obtain ⟨k, hk, hmove⟩ := exists_isIsotopicToIdIn_of_family o hH
    (fun u _ => (hfam u).imp fun _ h => h.1) hHper hU fun u _ t => by
      obtain ⟨γ, hγu, hγr, -⟩ := hfam u
      exact IsFibredBand.cornerRange_subset hfU hcU
        (hΦ.combination (isCornerPath_cornerPath hε hεr hr4) (Real.smoothTransition.nonneg u)
          (Real.smoothTransition.le_one u)) hrv (hγr ▸ ⟨t, hγu t⟩)
  obtain ⟨γ, hγ0, hγr, hγev⟩ := hfam 0
  obtain ⟨L, hL1, hLr, hLev⟩ := hfam 1
  simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero] at hγr hγev
  simp only [Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add] at hLr hLev
  obtain ⟨T, hT, -⟩ := c.exists_map (IsTwistGenerated.twist 1 hβ)
  have hγT : γ.range = T.range := by
    rw [hγr, SimpleClosedCurve.range, hT, range_comp]
    exact hTim.symm
  -- away from the band both run along the curve
  have hsense : SameSense γ.toFun T.toFun := by
    refine sameSense_of_eventually hγT (t₀ := 3 / 4) (k := 2) (c := -1) two_pos ?_
    filter_upwards [hγev (3 / 4) ⟨by norm_num, le_rfl⟩, Ioo_mem_nhds
      (show (3 / 4 : ℝ) - 1 / 8 < 3 / 4 by norm_num) (show (3 / 4 : ℝ) < 3 / 4 + 1 / 8 by norm_num)]
      with t ht ht'
    obtain ⟨ht₁, ht₂⟩ := ht'
    have hw := hf.width_lt
    have hw0 := hf.band.pos
    have hnot : c (2 * t - 1) ∉ range β := fun h =>
      hf.avoid (2 * t - 1) ⟨by linarith, by linarith⟩ (hβv h)
    rw [ht, hf.cornerCurve_of_ge (hΦ.eq_one _ (by linarith)) (by linarith), hT, comp_apply,
      ← sub_eq_add_neg, Band.twist_of_notMem hnot]
  refine ⟨β, k, L, hβ, fun x hx => hfU (hβv hx),
    fun x => by simp [hβdef, squeezeLine, hd], hk, ?_, hLr, hLev⟩
  rw [← hT]
  refine (hsense.symm.map k).trans ?_
  exact ⟨id, continuous_id, fun _ => rfl, fun t => by simp [hγ0, hL1, hmove]⟩

/-- Two curves which cross transversely in one point are carried to one another, the first with
its sense to the second, by a composite of twists along bands with either curve as core and of
isotopies inside an open set holding them. -/
theorem exists_sameSense_of_crossing (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (ht : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1) (G : (F → F) → Prop)
    (hiso : ∀ h, IsIsotopicToIdIn (𝓡 2) U h → G h)
    (htwist : ∀ (n : ℤ) (e : ℝ × ℝ → F), IsAnnularBand (𝓡 2) e → range e ⊆ U →
      (range (fun x => e (x, 0)) = a.range ∨ range (fun x => e (x, 0)) = b.range) →
      G (Band.twist e n))
    (hcomp : ∀ g h, G g → G h → G (g ∘ h)) :
    ∃ T : F → F, G T ∧ SameSense (T ∘ a.toFun) b.toFun := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 h1
  obtain ⟨⟨s₀, hs₀⟩, t₀, ht₀⟩ : p ∈ a.range ∩ b.range := by rw [hp]; exact mem_singleton p
  obtain ⟨a', ha', hra, hva⟩ := a.exists_shift s₀
  obtain ⟨b', hb', hrb, hvb⟩ := b.exists_shift t₀
  have haa : SameSense a.toFun a'.toFun :=
    ⟨fun t => t - s₀, by fun_prop, fun t => by ring, fun t => by rw [ha', sub_add_cancel]⟩
  have hbb : SameSense b'.toFun b.toFun :=
    ⟨fun t => t + t₀, by fun_prop, fun t => by ring, hb'⟩
  have h0 : a' 0 = b' 0 := by rw [ha', hb', zero_add, zero_add, hs₀, ht₀]
  have ht' : a'.IsTransverse b' := ht.of_range_eq hra hrb
  have hone : ∀ s t, a' s = b' t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m := fun s t h => by
    have hmem : a' s ∈ a.range ∩ b.range := ⟨hra ▸ ⟨s, rfl⟩, hrb ▸ ⟨t, h.symm⟩⟩
    rw [hp, mem_singleton_iff] at hmem
    obtain ⟨m, hm⟩ := a.injective_mod s₀ (s + s₀) (by rw [hs₀, ← ha', hmem])
    obtain ⟨n, hn⟩ := b.injective_mod t₀ (t + t₀) (by rw [ht₀, ← hb', ← h, hmem])
    exact ⟨⟨m, by linarith⟩, n, by linarith⟩
  obtain ⟨e, w, hes, hfb, hcore, heU⟩ := exists_isFibredBand o h0 ht'
    (fun s t h => (hone s t h).1) hU (hrb ▸ hb)
  obtain ⟨e', w', δ, hδ, hfb', hcore', heU', hswap⟩ := exists_isFibredBand_swap o hes hfb hcore
    (fun s t h => (hone t s h.symm).2) hU (hra ▸ ha)
  have hw := hfb.band.pos
  have hw' := hfb'.band.pos
  obtain ⟨r, hr, hrw, hrw'⟩ : ∃ r, 0 < r ∧ r < w ∧ r < w' :=
    ⟨min w w' / 2, by positivity, by linarith [min_le_left w w'], by linarith [min_le_right w w']⟩
  obtain ⟨ε, hε, hεr, hεδ⟩ : ∃ ε, 0 < ε ∧ 2 * ε ≤ r ∧ 2 * ε < δ :=
    ⟨min r δ / 4, by positivity, by linarith [min_le_left r δ], by linarith [min_le_right r δ]⟩
  have hw8 := hfb.width_lt
  have hw8' := hfb'.width_lt
  obtain ⟨β, k, L, hβ, hβU, hβ0, hk, hka, hLr, hLev⟩ :=
    exists_twist_sameSense_cornerLoop o hU hfb hr hrw hε hεr heU (hra ▸ ha) hcore
  obtain ⟨β', k', L', hβ', hβU', hβ0', hk', hkb, hLr', hLev'⟩ :=
    exists_twist_sameSense_cornerLoop o hU hfb' hr hrw' hε hεr heU' (hrb ▸ hb) hcore'
  -- the two rounded crossings run the same way along the second curve
  have hLL : SameSense L.toFun L'.toFun := by
    refine sameSense_of_eventually (t₀ := 1 / 4) (k := 1) (c := 1 / 2) ?_ one_pos ?_
    · rw [hLr, hLr']
      exact (cornerRange_comm hfb hfb' hcore hcore' hswap hε (by linarith) (by linarith) hεδ).symm
    · have hto : Tendsto (fun t : ℝ => 1 * t + 1 / 2) (𝓝 (1 / 4)) (𝓝 (3 / 4)) :=
        (by fun_prop : Continuous fun t : ℝ => 1 * t + 1 / 2).tendsto' _ _ (by norm_num)
      filter_upwards [hLev (1 / 4) ⟨by norm_num, by norm_num⟩,
        hto.eventually (hLev' (3 / 4) ⟨by norm_num, le_rfl⟩), Ioo_mem_nhds
          (show (1 / 4 : ℝ) - 1 / 16 < 1 / 4 by norm_num)
          (show (1 / 4 : ℝ) < 1 / 4 + 1 / 16 by norm_num)] with t ht₁ ht₂ ht₃
      obtain ⟨hl, hh⟩ := ht₃
      have hmid : cornerPath ε (2 * t) = 2 * t := by
        rw [cornerPath_of_le hε (by linarith), cornerRise_of_ge hε (by linarith)]
      have hend : cornerPath ε (2 * (1 * t + 1 / 2)) = 1 :=
        (isCornerPath_cornerPath hε hεr (by linarith)).eq_one _ (by linarith)
      rw [ht₁, ht₂, hfb'.cornerCurve_of_ge hend (by linarith), cornerCurve,
        if_pos ⟨by linarith, by linarith⟩, hmid, sub_self, hcore]
      ring_nf
  obtain ⟨l, hl, hlk, -⟩ := hk'.exists_inverse
  refine ⟨Band.twist β' (-1) ∘ l ∘ k ∘ Band.twist β 1,
    hcomp _ _ (htwist _ β' hβ' hβU' (.inl ((congrArg range (funext hβ0')).trans hra)))
      (hcomp _ _ (hiso l hl) (hcomp _ _ (hiso k hk)
        (htwist _ β hβ hβU (.inr ((congrArg range (funext hβ0)).trans hrb))))), ?_⟩
  have hS : ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.toFun = k' ∘ Band.twist β' 1 ∘ b'.toFun := by
    obtain ⟨γ, hγ, -⟩ := b'.exists_map
      ((IsTwistGenerated.of_isotopy hk'.isCompactlyIsotopicToId).comp
        (IsTwistGenerated.twist 1 hβ'))
    exact ⟨γ, hγ⟩
  obtain ⟨γ, hγ⟩ := hS
  rw [← hγ] at hkb
  have hchain := ((haa.map (k ∘ Band.twist β 1)).trans (hka.trans hLL)).trans hkb.symm
  rw [hγ] at hchain
  have hback := hchain.map (Band.twist β' (-1) ∘ l)
  refine hback.trans ?_
  have hcancel : (Band.twist β' (-1) ∘ l) ∘ k' ∘ Band.twist β' 1 ∘ b'.toFun = b'.toFun :=
    funext fun t => by
      simp only [comp_apply]
      rw [hlk, ← Band.twist_add hβ', neg_add_cancel, Band.twist_zero hβ']
  rw [hcancel]
  exact hbb

end CobordismLow
