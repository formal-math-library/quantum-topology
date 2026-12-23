import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.Setup

/-!
# Slices whose strands are graphs over the heights

Where no strand of a slice turns, one change of height takes the strands of the graph to those of
the target. The straight segments between corresponding points keep the points apart when any two
corresponding pairs differ in one coordinate in the same sense.

## Main results

* `RibbonSkein.OtherBridge.SliceTarget.exists_isMovedIn_graphs`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation SlicedTangle differential)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding columnBox IsFramedLeft
  coord openColumn)
open SliceIndex

universe u v w

/-- Two moving points that differ in a coordinate in the same sense at the start and at the end
stay apart on the straight segments. -/
theorem ne_of_apart {p p' v v' : (EuclideanSpace ℝ (Fin 3))} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {j :
    Fin 3}
    (h : 0 < (p j - p' j) * ((p + v) j - (p' + v') j)) : p + s • v ≠ p' + s • v' := by
  intro e
  have e' := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z j) e
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e' h
  have key : (1 - s) * (p j - p' j) + s * (p j + v j - (p' j + v' j)) = 0 := by linarith
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp only [sub_zero, one_mul, zero_mul, add_zero] at key
    rw [key, zero_mul] at h
    exact lt_irrefl 0 h
  · have : s * ((p j - p' j) * (p j + v j - (p' j + v' j))) =
        -((1 - s) * ((p j - p' j) * (p j - p' j))) := by
      linear_combination (p j - p' j) * key
    nlinarith [mul_pos hs0 h, mul_nonneg (sub_nonneg.2 hs.2) (mul_self_nonneg (p j - p' j))]

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : (EuclideanSpace ℝ (Fin 3)) → M} {T : ClosedEmbeddedRibbonGraph
      κ Coupon I M}
  {x : SlicedTangle.Slice κ Coupon} {a b η : ℝ} {Q : SpacePicture κ Coupon}

/-- **Slices of graphs over the heights.** A change of height that takes the ends of the strands of
the graph to those of the target, with a displacement of the coupons that keeps them apart from the
strands, moves the graph onto the target. -/
theorem SliceTarget.exists_isMovedIn_graphs [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (S : SliceTarget φ T x a b η Q) {k : ℕ} {lo hi lo' hi' : Fin k → ℝ} {e : Fin k → TangleEnd κ}
    {γ δ : SliceIndex x k → ℝ → (EuclideanSpace ℝ (Fin 3))}
    (hγ : IsSliceCurves (slabPicture φ T a b) x a b lo hi e γ)
    (hδ : IsSliceCurves Q x a b lo' hi' e δ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    (hgl : EqOn g id (Iic (a + η))) (hgr : EqOn g id (Ici (b - η)))
    (hlt : ∀ u, lo u < hi u) (hlo : ∀ u, g (lo u) = lo' u) (hhi : ∀ u, g (hi u) = hi' u)
    (hinner : ∀ u, (lo u = a ∨ a + η < lo u) ∧ a + η < hi u ∧ (hi u = b ∨ hi u < b - η) ∧
      lo u < b - η)
    (hend : ∀ u, ∀ y, y = lo u ∨ y = hi u → y ∈ Ioo a b →
      (∀ d ∈ (slabPicture φ T a b).ribbons, d.framed.proj = γ (.inr (.inl u)) y →
        coord 1 d.direction ≠ 0) ∧
      (∀ d ∈ Q.ribbons, d.framed.proj = δ (.inr (.inl u)) (g y) → coord 1 d.direction ≠ 0) ∧
      ∃ c ∈ Q.coupons, δ (.inr (.inl u)) (g y) ∈ range c.1)
    (hmid : ∀ u v, u ≠ v → ∀ h ∈ Icc (lo u) (hi u), h ∈ Icc (lo v) (hi v) →
      ∃ j : Fin 3, 0 < (γ (.inr (.inl u)) h j - γ (.inr (.inl v)) h j) *
        (δ (.inr (.inl u)) (g h) j - δ (.inr (.inl v)) (g h) j))
    (hband : ∀ u v, u ≠ v → ∀ h ∈ Icc a (a + η) ∪ Icc (b - η) b, h ∈ Icc (lo u) (hi u) →
      h ∈ Icc (lo v) (hi v) → 0 < (γ (.inr (.inl u)) h 0 - γ (.inr (.inl v)) h 0) *
        (δ (.inr (.inl u)) h 0 - δ (.inr (.inl v)) h 0))
    {body : Set (EuclideanSpace ℝ (Fin 3))} {bodyDisp : (EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3))} {widen heighten : ℝ} (hbody : IsCompact body)
    (hbodyU : body ⊆ openColumn 1 a b) (hbodys : ContDiff ℝ ∞ bodyDisp)
    (hcov : couponSet φ T ∩ columnBox a b ⊆ body)
    (hfd : ∀ q ∈ body, fderiv ℝ bodyDisp q =
      (widen • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) +
        (heighten • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
        ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))))
    (hwiden : -1 < widen) (hheighten : -1 < heighten)
    (htarget : ∀ q ∈ body, q + bodyDisp q ∈ openColumn 1 a b)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun q => q + s • bodyDisp q) body)
    (hapart : ∀ i, ∀ h ∈ Icc (bound a lo i) (bound b hi i), ∀ q ∈ body, γ i h ≠ q →
      ∃ j : Fin 3, 0 < (γ i h j - q j) * (δ i (g h) j - (q + bodyDisp q) j))
    (hport : ∀ c (p : (T.1.label c).Port) q, φ q = T.1.coupon c ((T.1.label c).portPoint p) →
      q ∈ columnBox a b → (∀ i, ∀ h ∈ Icc (bound a lo i) (bound b hi i), γ i h = q →
        h ∈ Ioo (a + η) (b - η) ∧ δ i (g h) = q + bodyDisp q ∧ deriv g h = 1 + heighten ∧
        (∀ d ∈ (slabPicture φ T a b).ribbons, d.framed.proj = q →
          coord 0 d.direction = 0 ∧ coord 2 d.direction = 0) ∧
        ∀ d ∈ Q.ribbons, d.framed.proj = δ i (g h) →
          coord 0 d.direction = 0 ∧ coord 2 d.direction = 0) ∧
      ∀ w : (EuclideanSpace ℝ (Fin 3)),
        ((mfderiv (𝓡 3) I φ q w : E) = differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c)
            ((T.1.label c).portPoint p) (0, 1) → w 0 = 0 ∧ w 2 = 0) ∧
        ((mfderiv (𝓡 3) I φ q w : E) = differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c)
            ((T.1.label c).portPoint p) (1, 0) → w 1 = 0 ∧ w 2 = 0))
    (hcoupons : (fun c => ((fun q => q + bodyDisp q) ∘ c.1, c.2)) ''
      (slabPicture φ T a b).coupons = Q.coupons) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ (slabPicture φ T' a b).ribbonSet = Q.ribbonSet ∧
      (slabPicture φ T' a b).coupons = Q.coupons ∧ IsStraightSlice φ T' x a b := by
  have hηab : a + η < b - η := by linarith [S.eta_lt]
  have hab : a < b := by linarith [S.eta_pos]
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hga : g a = a := hgl (show a ≤ a + η by linarith [S.eta_pos])
  have hgb : g b = b := hgr (show b - η ≤ b by linarith [S.eta_pos])
  have hidI : ∀ y ∈ Icc a (a + η) ∪ Icc (b - η) b, g y = y := fun y hy =>
    hy.elim (fun h => hgl h.2) fun h => hgr h.1
  have hgLo : ∀ i : SliceIndex x k, g (bound a lo i) = bound a lo' i := by
    rintro (i | i | i)
    exacts [hga, hlo i, hga]
  have hgHi : ∀ i : SliceIndex x k, g (bound b hi i) = bound b hi' i := by
    rintro (i | i | i)
    exacts [hgb, hhi i, hgb]
  have hltI : ∀ i : SliceIndex x k, bound a lo i < bound b hi i := by
    rintro (i | i | i)
    exacts [hab, hlt i, hab]
  have hinnerI : ∀ i : SliceIndex x k, (bound a lo i = a ∨ a + η < bound a lo i) ∧
      a + η < bound b hi i ∧ (bound b hi i = b ∨ bound b hi i < b - η) ∧
      bound a lo i < b - η := by
    rintro (i | i | i)
    exacts [⟨Or.inl rfl, by show a + η < b; linarith [S.eta_pos], Or.inl rfl,
      by show a < b - η; linarith [S.eta_pos]⟩, hinner i,
      ⟨Or.inl rfl, by show a + η < b; linarith [S.eta_pos], Or.inl rfl,
      by show a < b - η; linarith [S.eta_pos]⟩]
  have hboundI : ∀ i : SliceIndex x k, a ≤ bound a lo i ∧ bound b hi i ≤ b := fun i =>
    ⟨(hinnerI i).1.elim (fun h => h.ge) fun h => by linarith [S.eta_pos],
      (hinnerI i).2.2.1.elim (fun h => h.le) fun h => by linarith [S.eta_pos]⟩
  have hmap : ∀ i, ∀ h ∈ Icc (bound a lo i) (bound b hi i),
      g h ∈ Icc (bound a lo' i) (bound b hi' i) := fun i h hh =>
    ⟨hgLo i ▸ hmono.monotone hh.1, hgHi i ▸ hmono.monotone hh.2⟩
  -- the graphs of the strands
  have hgraph : ∀ i : SliceIndex x k, ∃ P R,
      IsGraphPair φ T a b Q (γ i) (δ i) g (bound a lo i) (bound b hi i) P R := by
    intro i
    refine S.exists_graphPair hγ hδ i (hltI i) le_rfl le_rfl (hmono (hltI i)) (hgLo i).ge
      (hgHi i).le (fun y hy hy' d hd he => ?_) fun y hy hy' d hd he => ?_
    · by_cases hyi : y ∈ Ioo a b
      · rcases i with i | u | i
        · rcases hy' with rfl | rfl
          exacts [absurd hyi.1 (lt_irrefl _), absurd hyi.2 (lt_irrefl _)]
        · exact (hend u y hy' hyi).1 d hd he
        · rcases hy' with rfl | rfl
          exacts [absurd hyi.1 (lt_irrefl _), absurd hyi.2 (lt_irrefl _)]
      · have hbox : d.framed.proj 1 = y := by rw [he]; exact hγ.height i y hy
        have hz := S.shown.inside _ (Or.inl ⟨d, hd, rfl⟩)
        have hyab : y = a ∨ y = b := by
          rcases (hbox ▸ hz.2.2.1).eq_or_lt with h | h
          · exact Or.inl h.symm
          rcases (hbox ▸ hz.2.2.2).eq_or_lt with h' | h'
          · exact Or.inr h'
          exact absurd ⟨h, h'⟩ hyi
        rcases hyab with rfl | rfl
        · exact coord_one_ne_zero_of_row ((isNestRow_iff_slab le_rfl (by linarith)).1 S.low') hd
            ⟨hz.1.le, hz.2.1.le, hbox.ge, by linarith [S.eta_pos]⟩
        · exact coord_one_ne_zero_of_row ((isNestRow_iff_slab (by linarith) le_rfl).1 S.high') hd
            ⟨hz.1.le, hz.2.1.le, by linarith [S.eta_pos], hbox.le⟩
    · rw [hgLo, hgHi] at hy
      have hbox : d.framed.proj 1 = y := by rw [he]; exact hδ.height i y hy
      have hz := S.inside _ (Or.inl ⟨d, hd, rfl⟩)
      by_cases hyi : y ∈ Ioo a b
      · rcases i with i | u | i
        · rcases hy' with rfl | rfl
          exacts [absurd hyi.1 (lt_irrefl _), absurd hyi.2 (lt_irrefl _)]
        · have key : ∀ y₀, y₀ = lo u ∨ y₀ = hi u → g y₀ = y → coord 1 d.direction ≠ 0 := by
            intro y₀ h₀ hy₀
            have hI : y₀ ∈ Ioo a b :=
              ⟨hmono.lt_iff_lt.1 (by rw [hga, hy₀]; exact hyi.1),
                hmono.lt_iff_lt.1 (by rw [hgb, hy₀]; exact hyi.2)⟩
            exact (hend u y₀ h₀ hI).2.1 d hd (hy₀.symm ▸ he)
          rcases hy' with rfl | rfl
          exacts [key _ (Or.inl rfl) (hlo u), key _ (Or.inr rfl) (hhi u)]
        · rcases hy' with rfl | rfl
          exacts [absurd hyi.1 (lt_irrefl _), absurd hyi.2 (lt_irrefl _)]
      · have hyab : y = a ∨ y = b := by
          rcases (hbox ▸ hz.2.2.1).eq_or_lt with h | h
          · exact Or.inl h.symm
          rcases (hbox ▸ hz.2.2.2).eq_or_lt with h' | h'
          · exact Or.inr h'
          exact absurd ⟨h, h'⟩ hyi
        rcases hyab with rfl | rfl
        · exact coord_one_ne_zero_of_row S.low hd
            ⟨hz.1.le, hz.2.1.le, hbox.ge, by linarith [S.eta_pos]⟩
        · exact coord_one_ne_zero_of_row S.high hd
            ⟨hz.1.le, hz.2.1.le, by linarith [S.eta_pos], hbox.le⟩
  choose P R hPR using hgraph
  obtain ⟨ψ, hψ, hψ1, hψa, hψb⟩ := exists_slab_cutoff a b S.eta_pos
  have hbandS : ∀ y ∈ Icc a (a + η) ∪ Icc (b - η) b, ∀ i : SliceIndex x k,
      y ∈ Icc (bound a lo i) (bound b hi i) ↔ y ∈ Icc (bound a lo' i) (bound b hi' i) := by
    intro y hy i
    rw [← hgLo, ← hgHi]
    conv_rhs => rw [← hidI y hy]
    simp only [mem_Icc, hmono.le_iff_le]
  have heq : ∀ y ∈ Icc a (a + η) ∪ Icc (b - η) b, ∀ i,
      y ∈ Icc (bound a lo i) (bound b hi i) → γ i y = δ i y := fun y hy i hi₀ =>
    S.eq_of_band hγ hδ hy (hbandS y hy) (fun u v huv => hband u v huv y hy) hi₀
  set disp : SliceIndex x k → ℝ → (EuclideanSpace ℝ (Fin 3)) := fun i => strandDisp ψ g (P i) (R i)
  have hPv : ∀ i, ∀ h ∈ Icc (bound a lo i) (bound b hi i), P i h = γ i h := fun i h hh =>
    (hPR i).eq_source hh
  have hRv : ∀ i, ∀ h ∈ Icc (bound a lo i) (bound b hi i), R i (g h) = δ i (g h) := fun i h hh =>
    (hPR i).eq_target ⟨hmono.monotone hh.1, hmono.monotone hh.2⟩
  have hRP : ∀ i, ∀ h ∈ Icc (bound a lo i) (bound b hi i),
      h ∈ Icc a (a + η) ∪ Icc (b - η) b → R i h = P i h := fun i h hh hb' => by
    have := hRv i h hh
    rw [hidI h hb'] at this
    rw [this, hPv i h hh, heq h hb' i hh]
  have hsum : ∀ i, ∀ h ∈ Icc (bound a lo i) (bound b hi i),
      γ i h + disp i h = δ i (g h) := fun i h hh => by
    rw [← hPv i h hh, ← hRv i h hh]
    refine add_strandDisp ?_
    by_cases hm : h ∈ Icc (a + η) (b - η)
    · exact Or.inl (hψ1 h hm)
    · have hb' : h ∈ Icc a (a + η) ∪ Icc (b - η) b := by
        rcases le_or_gt h (a + η) with h1 | h1
        · exact Or.inl ⟨(hboundI i).1.trans hh.1, h1⟩
        · exact Or.inr ⟨by by_contra h2; exact hm ⟨h1.le, (not_le.1 h2).le⟩,
            hh.2.trans (hboundI i).2⟩
      refine Or.inr ?_
      rw [hidI h hb', hRP i h hh hb']
      simp
  have hflat : ∀ i, ∀ h ∈ Icc (bound a lo i) (bound b hi i),
      h ∈ Icc a (a + η) ∪ Icc (b - η) b → disp i h = 0 ∧ deriv (disp i) h = 0 := by
    intro i h hh hb'
    have hzero : ∀ t ∈ Icc (bound a lo i) (bound b hi i),
        t ∈ Icc a (a + η) ∪ Icc (b - η) b → disp i t = 0 := fun t ht htb =>
      strandDisp_eq_zero (hidI t htb) (hRP i t ht htb)
    have hs := contDiff_strandDisp hψ hg (hPR i).smooth_source (hPR i).smooth_target
    refine ⟨hzero h hh hb', ?_⟩
    rcases hb' with hb' | hb'
    · have hlo' : bound a lo i = a := (hinnerI i).1.resolve_right fun h' => by
        linarith [hh.1, hb'.2]
      exact deriv_eq_zero_of_eqOn hs (by linarith [S.eta_pos] : a < a + η) hb' fun t ht =>
        hzero t ⟨hlo'.le.trans ht.1, by linarith [ht.2, (hinnerI i).2.1]⟩ (Or.inl ht)
    · have hhi' : bound b hi i = b := (hinnerI i).2.2.1.resolve_right fun h' => by
        linarith [hh.2, hb'.1]
      exact deriv_eq_zero_of_eqOn hs (by linarith [S.eta_pos] : b - η < b) hb' fun t ht =>
        hzero t ⟨by linarith [ht.1, (hinnerI i).2.2.2], ht.2.trans hhi'.ge⟩ (Or.inr ht)
  have hapartI : ∀ i j, ∀ h ∈ Icc (bound a lo i) (bound b hi i),
      ∀ h' ∈ Icc (bound a lo j) (bound b hi j), i ≠ j ∨ h ≠ h' →
      ∃ l : Fin 3, 0 < (γ i h l - γ j h' l) * (δ i (g h) l - δ j (g h') l) := by
    intro i j h hh h' hh' hne
    by_cases hhe : h = h'
    · subst hhe
      have hij : i ≠ j := hne.resolve_right (not_not.2 rfl)
      rcases before_trichotomy hij with hB | hB | ⟨u, v, huv, rfl, rfl⟩
      · exact ⟨0, hγ.apart hδ (Or.inl hB) hh hh' (hmap i h hh) (hmap j h hh')⟩
      · exact ⟨0, hγ.apart hδ (Or.inr hB) hh hh' (hmap i h hh) (hmap j h hh')⟩
      · exact hmid u v huv h hh hh'
    · refine ⟨1, ?_⟩
      rw [hγ.height i h hh, hγ.height j h' hh', hδ.height i _ (hmap i h hh),
        hδ.height j _ (hmap j h' hh')]
      rcases lt_or_gt_of_ne hhe with h1 | h1
      · exact mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 (hmono h1))
      · exact mul_pos (sub_pos.2 h1) (sub_pos.2 (hmono h1))
  have huniq : ∀ i j, ∀ h ∈ Icc (bound a lo i) (bound b hi i),
      ∀ h' ∈ Icc (bound a lo j) (bound b hi j), γ i h = γ j h' → i = j ∧ h = h' := by
    intro i j h hh h' hh' he
    by_contra hne
    obtain ⟨l, hl⟩ := hapartI i j h hh h' hh' (not_and_or.1 hne)
    rw [he, sub_self, zero_mul] at hl
    exact lt_irrefl 0 hl
  have hinsideI : ∀ i, ∀ h ∈ Icc (bound a lo i) (bound b hi i),
      |γ i h 0| < 1 ∧ |γ i h 2| < 1 := fun i h hh =>
    (fun hz => ⟨hz.1, hz.2.1⟩) (S.shown.inside (γ i h)
      (Or.inl (hγ.covered ▸ mem_iUnion.2 ⟨i, h, hh, rfl⟩)))
  have hopen : ∀ i, ∀ h ∈ Icc (bound a lo i) (bound b hi i),
      γ i h ∈ openColumn 1 a b ↔ h ∈ Ioo a b := fun i h hh => by
    constructor
    · intro hm; simpa [hγ.height i h hh] using hm.2.2
    · exact fun hm => ⟨(hinsideI i h hh).1, (hinsideI i h hh).2, by rw [hγ.height i h hh]; exact hm⟩
  set ε := (Fintype.equivFin (SliceIndex x k)).symm
  let mv : PieceMove φ T a b :=
    { count := Fintype.card (SliceIndex x k)
      lo := fun n => bound a lo (ε n)
      hi := fun n => bound b hi (ε n)
      param := fun _ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
      path := fun n => P (ε n)
      disp := fun n => disp (ε n)
      body := body
      bodyDisp := bodyDisp
      widen := widen
      heighten := heighten
      lo_lt_hi := fun n => hltI (ε n)
      param_vertical := fun _ => by simp
      smooth_path := fun n => (hPR (ε n)).smooth_source
      smooth_disp := fun n =>
        contDiff_strandDisp hψ hg (hPR (ε n)).smooth_source (hPR (ε n)).smooth_target
      param_path := fun n h _ => (hPR (ε n)).height_source h
      stretch := fun n h => by
        show -1 < deriv (strandDisp ψ g _ _) h 1
        rw [deriv_strandDisp_height hψ hg (hPR (ε n)).smooth_source (hPR (ε n)).smooth_target
          (hPR (ε n)).height_source (hPR (ε n)).height_target]
        linarith [hg' h]
      covers := by
        rw [hγ.covered, ← ε.surjective.iUnion_comp]
        exact iUnion_congr fun n => (image_congr fun h hh => hPv (ε n) h hh).symm
      tangent := fun d hd n h hh he => by
        obtain ⟨r, -, hr⟩ := (hPR (ε n)).tangent_source d hd h hh (he.trans (hPv _ h hh))
        exact ⟨r, hr⟩
      framed_left := hγ.framed_left
      agree_disp := fun n n' h hh hm => by
        obtain ⟨h', hh', he⟩ := hm
        rw [hPv _ h' hh', hPv _ h hh] at he
        obtain ⟨hi, -⟩ := huniq _ _ h' hh' h hh he
        filter_upwards [self_mem_nhdsWithin] with t ht
        show disp (ε n) (EuclideanSpace.proj (1 : Fin 3) (P (ε n') t)) = disp (ε n') t
        rw [hi, show EuclideanSpace.proj (1 : Fin 3) (P (ε n') t) = t from
          (hPR (ε n')).height_source t]
      disp_fixed := fun n h hh hU => by
        rw [hPv _ h hh] at hU
        have hyI : h = a ∨ h = b := by
          rcases ((hboundI _).1.trans hh.1).eq_or_lt with h1 | h1
          · exact Or.inl h1.symm
          rcases (hh.2.trans (hboundI _).2).eq_or_lt with h2 | h2
          · exact Or.inr h2
          exact absurd ((hopen _ h hh).2 ⟨h1, h2⟩) hU
        rcases hyI with rfl | rfl
        · filter_upwards [Iio_mem_nhds (show h < h + η / 2 by linarith [S.eta_pos])] with t ht
          have ht' : t < h + η / 2 := ht
          exact strandDisp_eq_zero_of_cutoff (hgl (show t ≤ h + η by linarith [S.eta_pos]))
            (hψa t ht'.le)
        · filter_upwards [Ioi_mem_nhds (show h - η / 2 < h by linarith [S.eta_pos])] with t ht
          have ht' : h - η / 2 < t := ht
          exact strandDisp_eq_zero_of_cutoff (hgr (show h - η ≤ t by linarith [S.eta_pos]))
            (hψb t ht'.le)
      target_mem := fun n h hh hm => by
        rw [hPv _ h hh] at hm ⊢
        show γ (ε n) h + disp (ε n) h ∈ _
        rw [hsum _ h hh]
        have hz := S.inside (δ (ε n) (g h))
          (Or.inl (hδ.covered ▸ mem_iUnion.2 ⟨ε n, g h, hmap _ h hh, rfl⟩))
        have hI := (hopen _ h hh).1 hm
        refine ⟨hz.1, hz.2.1, ?_⟩
        rw [hδ.height _ _ (hmap _ h hh)]
        exact ⟨hga ▸ hmono hI.1, hgb ▸ hmono hI.2⟩
      injective := fun s hs n n' h hh h' hh' he => by
        rw [hPv _ h hh, hPv _ h' hh'] at he ⊢
        by_contra hne
        obtain ⟨l, hl⟩ := hapartI (ε n) (ε n') h hh h' hh'
          (not_and_or.1 fun hc => hne (by rw [hc.1, hc.2]))
        rw [← hsum _ h hh, ← hsum _ h' hh'] at hl
        exact ne_of_apart hs hl he
      isCompact_body := hbody
      body_subset := hbodyU
      smooth_bodyDisp := hbodys
      covers_coupons := hcov
      bodyDisp_fderiv := hfd
      neg_one_lt_widen := hwiden
      neg_one_lt_heighten := hheighten
      body_target := htarget
      injOn_body := hinj
      apart := fun s hs n h hh q hq he => by
        rw [hPv _ h hh] at he ⊢
        by_contra hne
        obtain ⟨l, hl⟩ := hapart (ε n) h hh q hq hne
        rw [← hsum _ h hh] at hl
        exact ne_of_apart hs hl he
      port_param := fun _ _ => rfl
      port_disp := fun c p q hq hb => by
        obtain ⟨h1, h2⟩ := hport c p q hq hb
        refine ⟨fun n h hh he => ?_, h2⟩
        rw [hPv _ h hh] at he
        obtain ⟨hI, hδq, hgd, hvT, hvQ⟩ := h1 (ε n) h hh he
        refine ⟨?_, ?_⟩
        · have := hsum _ h hh
          rw [he, hδq] at this
          exact add_left_cancel this
        have hψ' : deriv ψ h = 0 := by
          have : ψ =ᶠ[𝓝 h] fun _ => 1 := by
            filter_upwards [Icc_mem_nhds hI.1 hI.2] with t ht using hψ1 t ht
          rw [this.deriv_eq, deriv_const]
        have hvert : ∀ (G : ℝ → (EuclideanSpace ℝ (Fin 3))) (t : ℝ) (v : (EuclideanSpace ℝ (Fin
            3))) (r : ℝ), ContDiff ℝ ∞ G →
            (∀ y, G y 1 = y) → r ≠ 0 → v = r • deriv G t → v 0 = 0 → v 2 = 0 →
              deriv G t = ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin
                  3)))) := by
          intro G t v r hG hG1 hr hv h0 h2'
          have e1 : deriv G t 1 = 1 :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
              (hG.differentiable (by simp) t).hasDerivAt).unique
              ((hasDerivAt_id t).congr_of_eventuallyEq (Eventually.of_forall hG1))
          have k0 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 0) hv
          have k2 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 2) hv
          simp only [PiLp.smul_apply, smul_eq_mul, h0, h2'] at k0 k2
          ext j
          fin_cases j
          · simpa using (mul_eq_zero.1 k0.symm).resolve_left hr
          · simpa using e1
          · simpa using (mul_eq_zero.1 k2.symm).resolve_left hr
        have hmem : q ∈ (slabPicture φ T a b).ribbonSet :=
          hγ.covered ▸ mem_iUnion.2 ⟨ε n, h, hh, he⟩
        obtain ⟨d, hd, hdq⟩ := hmem
        obtain ⟨r, hr, hdr⟩ := (hPR (ε n)).tangent_source d hd h hh (hdq.trans he.symm)
        have hP' : deriv (P (ε n)) h = ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :
            (EuclideanSpace ℝ (Fin 3)))) := hvert _ h _ r (hPR (ε n)).smooth_source
          (hPR (ε n)).height_source hr hdr (hvT d hd hdq).1 (hvT d hd hdq).2
        have hmem' : δ (ε n) (g h) ∈ Q.ribbonSet :=
          hδ.covered ▸ mem_iUnion.2 ⟨ε n, g h, hmap _ h hh, rfl⟩
        obtain ⟨d', hd', hdq'⟩ := hmem'
        obtain ⟨r', hr', hdr'⟩ := (hPR (ε n)).tangent_target d' hd' (g h)
          ⟨hmono.monotone hh.1, hmono.monotone hh.2⟩ hdq'
        have hR' : deriv (R (ε n)) (g h) = ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :
            (EuclideanSpace ℝ (Fin 3)))) := hvert _ _ _ r' (hPR (ε n)).smooth_target
          (hPR (ε n)).height_target hr' hdr' (hvQ d' hd' hdq').1 (hvQ d' hd' hdq').2
        have hgd' := (hg.differentiable (by simp) h).hasDerivAt
        have hRd := ((hPR (ε n)).smooth_target.differentiable (by simp) (g h)).hasDerivAt
        have hPd := ((hPR (ε n)).smooth_source.differentiable (by simp) h).hasDerivAt
        rw [hR'] at hRd
        rw [hP'] at hPd
        have hK := (hgd'.sub (hasDerivAt_id h)).smul_const
            ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3))))
        have hψd := (hψ.differentiable (by simp) h).hasDerivAt
        rw [hψ'] at hψd
        have hall := hK.add (hψd.smul (((hRd.scomp h hgd').sub hPd).sub hK))
        refine (hall.deriv : deriv (disp (ε n)) h = _).trans ?_
        rw [hψ1 h (Ioo_subset_Icc_self hI), hgd]
        simp only [zero_smul, one_smul]
        module }
  refine mv.exists_isStraightSlice hφ S.slice S.inside S.eta_pos S.eta_lt S.low S.high S.low'
    S.high' ?_ hcoupons (fun n h hh d' hd' hp hne hno d hd hdp => ?_) fun n h hh hb' => ?_
  · rw [hδ.covered]
    refine Eq.trans (iUnion_congr fun n => ?_) (ε.surjective.iUnion_comp fun i =>
      δ i '' Icc (bound a lo' i) (bound b hi' i))
    show (fun u => P (ε n) u + disp (ε n) u) '' _ = δ (ε n) '' _
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨g u, hmap _ u hu, ?_⟩
      show _ = P (ε n) u + _
      rw [hPv _ u hu, hsum _ u hu]
    · rintro ⟨y, hy, rfl⟩
      rw [← hgLo, ← hgHi] at hy
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (hltI (ε n)).le hg.continuous.continuousOn hy
      refine ⟨u, hu, ?_⟩
      show P (ε n) u + _ = _
      rw [hPv _ u hu, hsum _ u hu]
  · change d'.framed.proj = P (ε n) h + disp (ε n) h at hp
    change d.framed.proj = P (ε n) h at hdp
    rw [hPv _ h hh] at hdp hp
    rw [hsum _ h hh] at hp
    set i := ε n
    show d.colour = d'.colour ∧ 0 < ((show (EuclideanSpace ℝ (Fin 3)) from d.direction.2) +
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) d.direction.2 • deriv (disp i) h) 1 *
        coord 1 d'.direction
    rw [(hPR i).vertical_direction hψ hg h d]
    have hI : h ∈ Icc a b := ⟨(hboundI i).1.trans hh.1, hh.2.trans (hboundI i).2⟩
    have key : ∀ (e₀ : TangleEnd κ), Canon.Skein.RibbonTangle.IsEnd d e₀ →
        Canon.Skein.RibbonTangle.IsEnd d' e₀ →
        d.colour = d'.colour ∧ 0 < deriv g h * coord 1 d.direction * coord 1 d'.direction := by
      rintro e₀ ⟨hc, hs⟩ ⟨hc', hs'⟩
      refine ⟨hc.trans hc'.symm, ?_⟩
      rw [mul_assoc]
      refine mul_pos (hg' h) ?_
      cases hb : e₀.2 <;> simp only [hb, cond_true, cond_false] at hs hs'
      exacts [mul_pos_of_neg_of_neg hs hs', mul_pos hs hs']
    by_cases hIo : h ∈ Ioo (bound a lo i) (bound b hi i)
    · exact key _ (hγ.ends d hd i h hIo hdp)
        (hδ.ends d' hd' i (g h) ⟨hgLo i ▸ hmono hIo.1, hgHi i ▸ hmono hIo.2⟩ hp)
    · have hbnd : h = bound a lo i ∨ h = bound b hi i := by
        rcases hh.1.eq_or_lt with h1 | h1
        · exact Or.inl h1.symm
        rcases hh.2.eq_or_lt with h2 | h2
        · exact Or.inr h2
        exact absurd ⟨h1, h2⟩ hIo
      by_cases hab' : h ∈ Ioo a b
      · rcases i with i | u | i
        · rcases hbnd with rfl | rfl
          exacts [absurd hab'.1 (lt_irrefl _), absurd hab'.2 (lt_irrefl _)]
        · obtain ⟨c, hc, hmem⟩ := (hend u h hbnd hab').2.2
          exact absurd (hp ▸ hmem) (hno c hc)
        · rcases hbnd with rfl | rfl
          exacts [absurd hab'.1 (lt_irrefl _), absurd hab'.2 (lt_irrefl _)]
      have hyab : h = a ∨ h = b := by
        rcases hI.1.eq_or_lt with h1 | h1
        · exact Or.inl h1.symm
        rcases hI.2.eq_or_lt with h2 | h2
        · exact Or.inr h2
        exact absurd ⟨h1, h2⟩ hab'
      have hb' : h ∈ Icc a (a + η) ∪ Icc (b - η) b := by
        rcases hyab with rfl | rfl
        exacts [Or.inl ⟨le_rfl, by linarith [S.eta_pos]⟩, Or.inr ⟨by linarith [S.eta_pos], le_rfl⟩]
      rw [hidI h hb', ← heq h hb' i hh] at hp
      have hbox : ∀ d₀ : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3)), d₀.framed.proj = γ i h → ∀
          a' b' : ℝ,
          h ∈ Icc a' b' → d₀.framed.proj ∈ columnBox a' b' := fun d₀ h₀ a' b' hm => by
        rw [h₀]
        exact ⟨(hinsideI i h hh).1.le, (hinsideI i h hh).2.le, by rw [hγ.height i h hh]; exact hm⟩
      have finish : ∀ (s : List (TangleEnd κ)) (a' b' : ℝ), a ≤ a' → b' ≤ b → h ∈ Icc a' b' →
          IsNestRow φ T s a' b' → Canon.Skein.IsStraightRow Q s (fun j => nestPlace j) a' b' →
          d.colour = d'.colour ∧ 0 < deriv g h * coord 1 d.direction * coord 1 d'.direction := by
        intro s a' b' ha hb hm hT' hQ'
        have hT'' := (isNestRow_iff_slab ha hb).1 hT'
        obtain ⟨j, hj, -, -, hend₁, -⟩ := hT''.straight d hd (hbox d hdp a' b' hm)
        obtain ⟨j', hj', -, -, hend₂, -⟩ := hQ'.straight d' hd' (hbox d' hp a' b' hm)
        obtain rfl : j = j' := hQ'.strictMono.injective (by rw [← hj, ← hj', hdp, hp])
        exact key _ hend₁ hend₂
      rcases hyab with rfl | rfl
      · exact finish _ h (h + η) le_rfl (by linarith) ⟨le_rfl, by linarith [S.eta_pos]⟩ S.low' S.low
      · exact finish _ (h - η) h (by linarith) le_rfl ⟨by linarith [S.eta_pos], le_rfl⟩ S.high'
          S.high
  · change (P (ε n) h + disp (ε n) h) 1 ∈ _ at hb'
    rw [hPv _ h hh, hsum _ h hh, hδ.height _ _ (hmap _ h hh)] at hb'
    refine hflat _ h hh ?_
    have hI : h ∈ Icc a b := ⟨(hboundI (ε n)).1.trans hh.1, hh.2.trans (hboundI (ε n)).2⟩
    rcases hb' with hb' | hb'
    · refine Or.inl ⟨hI.1, hmono.le_iff_le.1 ?_⟩
      rw [show g (a + η) = a + η from hgl self_mem_Iic]
      exact hb'.2
    · refine Or.inr ⟨hmono.le_iff_le.1 ?_, hI.2⟩
      rw [show g (b - η) = b - η from hgr self_mem_Ici]
      exact hb'.1

end RibbonSkein.OtherBridge
