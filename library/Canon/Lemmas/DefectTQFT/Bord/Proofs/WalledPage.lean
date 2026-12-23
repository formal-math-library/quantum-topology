/-
Homeomorphisms of labelled complexes become piecewise linear on a triangle near an edge.
-/
import Canon.Lemmas.DefectTQFT.Bord.Lines
import Canon.Lemmas.DefectTQFT.Bord.PageSlide
import Canon.Lemmas.PL.Proofs.PlaneApproximation.Strip

/-!
# One page over one segment

A homeomorphism of labelled complexes takes a segment of an edge into an edge, and is piecewise
linear there.  Then it becomes piecewise linear on a triangle at this edge, near the segment, after
a motion of the source that keeps the open simplices and the other triangles at the edge.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.planePoint`: the points of a triangle in two coordinates.
* `DefectTQFT.StratifiedComplex.exists_isotopy_isPLOnAt_page`: the motion.
-/

open Set DecompositionSpace Filter Topology Canon
open scoped unitInterval

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {a b v : ℕ}

/-- The point of the plane through the unit vectors of `a`, `b` and `v` with the coordinates `z.re`
at `b` and `z.im` at `v`. -/
def planePoint (a b v : ℕ) : ℂ →ᵃ[ℝ] ℕ → ℝ :=
  (Complex.reLm.smulRight (Pi.single b 1 - Pi.single a 1 : ℕ → ℝ) +
    Complex.imLm.smulRight (Pi.single v 1 - Pi.single a 1 : ℕ → ℝ)).toAffineMap +
      AffineMap.const ℝ ℂ (Pi.single a 1 : ℕ → ℝ)

theorem planePoint_apply (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b) (z : ℂ) :
    planePoint a b v z a = 1 - z.re - z.im ∧ planePoint a b v z b = z.re ∧
      planePoint a b v z v = z.im ∧ ∀ k, k ≠ a → k ≠ b → k ≠ v → planePoint a b v z k = 0 := by
  refine ⟨?_, ?_, ?_, fun k h1 h2 h3 => ?_⟩ <;>
    simp_all [planePoint, hab.symm, hva.symm, hvb.symm]
  ring

theorem continuous_planePoint : Continuous (planePoint a b v) :=
  show Continuous fun z : ℂ => z.re • (Pi.single b 1 - Pi.single a 1 : ℕ → ℝ) +
    z.im • (Pi.single v 1 - Pi.single a 1 : ℕ → ℝ) + Pi.single a 1 by fun_prop

/-- The points of a triangle have two coordinates. -/
theorem planePoint_eq (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b) {x : P.Space}
    (hx : P.support x.1 ⊆ {a, b, v}) : planePoint a b v ⟨x.1 b, x.1 v⟩ = x.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := planePoint_apply hab hva hvb ⟨x.1 b, x.1 v⟩
  have hs := (Finset.sum_subset hx fun k _ hk => eq_zero_of_support_subset x subset_rfl hk
    ).symm.trans (sum_eq_one P x (s := P.support x.1) (Finset.filter_subset _ _) subset_rfl)
  rw [Finset.sum_insert (by simp [hab, hva.symm]), Finset.sum_pair hvb.symm] at hs
  funext k
  by_cases hka : k = a
  · rw [hka, h1]
    linarith
  by_cases hkb : k = b
  · rw [hkb, h2]
  by_cases hkv : k = v
  · rw [hkv, h3]
  · rw [h4 k hka hkb hkv, eq_zero_of_support_subset x hx (by simp [hka, hkb, hkv])]

/-- The plane is mapped to a triangle of a labelled complex, by the two coordinates where these are
those of a point of the triangle. -/
theorem exists_planeMap (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b) (h : {a, b, v} ∈ P.faces) :
    ∃ p : ℂ → P.Space, Continuous p ∧ (∀ z, P.support (p z).1 ⊆ {a, b, v}) ∧
      ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → z.re + z.im ≤ 1 → (p z).1 = planePoint a b v z := by
  let f (z : ℂ) : ℝ := max 0 (min 1 z.re)
  let k (z : ℂ) : ℂ := ⟨f z, max 0 (min z.im (1 - f z))⟩
  have hf (z) : 0 ≤ f z ∧ f z ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hk0 (z) : 0 ≤ (k z).im := le_max_left _ _
  have hk1 (z) : (k z).re + (k z).im ≤ 1 := by
    have : (k z).im ≤ 1 - f z := max_le (by linarith [(hf z).2]) (min_le_right _ _)
    exact le_sub_iff_add_le'.1 this
  have hm (z) : (∀ i, 0 ≤ planePoint a b v (k z) i) ∧
      ∀ i ∉ ({a, b, v} : Finset ℕ), planePoint a b v (k z) i = 0 := by
    obtain ⟨h1, h2, h3, h4⟩ := planePoint_apply hab hva hvb (k z)
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · by_cases hia : i = a
      · rw [hia, h1]
        linarith [hk1 z]
      by_cases hib : i = b
      · rw [hib, h2]
        exact (hf z).1
      by_cases hiv : i = v
      · rw [hiv, h3]
        exact hk0 z
      · exact (h4 i hia hib hiv).ge
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact h4 i hi.1 hi.2.1 hi.2.2
  have hfc : Continuous f := by fun_prop
  have hkc : Continuous k := Complex.equivRealProdCLM.symm.continuous.comp
    (hfc.prodMk (continuous_const.max (Complex.continuous_im.min (continuous_const.sub hfc))))
  refine ⟨fun z => ⟨planePoint a b v (k z), mem_points_of_mem_faces h (hm z).1 (hm z).2 ?_⟩,
    (continuous_planePoint.comp hkc).subtype_mk _, fun z i hi => ?_,
    fun z h1 h2 h3 => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := planePoint_apply hab hva hvb (k z)
    rw [Finset.sum_insert (by simp [hab, hva.symm]), Finset.sum_pair hvb.symm, h1, h2, h3]
    ring
  · by_contra hi'
    exact (mem_support.1 hi).2 ((hm z).2 i hi')
  · have h4 : f z = z.re := by
      simp only [f]
      rw [min_eq_right (by linarith), max_eq_right h1]
    have h5 : k z = z := Complex.ext h4 (by
      simp only [k, h4]
      rw [min_eq_left (by linarith), max_eq_right h2])
    simp only [h5]

/-- The two coordinates of the points of a triangle. -/
def planeCoord (b v : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℂ :=
  (LinearMap.proj b).smulRight 1 + (LinearMap.proj v).smulRight Complex.I

theorem planeCoord_apply (b v : ℕ) (x : ℕ → ℝ) : planeCoord b v x = ⟨x b, x v⟩ :=
  Complex.ext (by simp [planeCoord]) (by simp [planeCoord])

theorem continuous_planeCoord (b v : ℕ) : Continuous (planeCoord b v) :=
  show Continuous fun x : ℕ → ℝ => x b • (1 : ℂ) + x v • Complex.I by fun_prop

/-- **One page over one segment.** A homeomorphism takes a segment of the edge from `a` to `b` into
an edge, is piecewise linear there, and is so on the triangle of `a`, `b` and `v` near the two ends.
Then it becomes piecewise linear on the triangle near the segment after a motion that keeps the open
simplices and the other triangles at the edge. -/
theorem exists_isotopy_isPLOnAt_page (g : P.Space ≃ₜ Q.Space) {a b v a' b' : ℕ} (hab : a ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) (hab' : a' ≠ b') (h : {a, b, v} ∈ P.faces) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (ht : t < 1)
    (hline : ∀ x, P.support x.1 = {a, b} → x.1 b ∈ Icc s t → Q.support (g x).1 = {a', b'})
    (hpage : ∀ x, P.support x.1 = {a, b, v} →
      Q.support (g x).1 ≠ {a', b'} ∧ (Q.support (g x).1).card ≤ 3)
    (hl : ∀ x, P.support x.1 = {a, b} → x.1 b ∈ Icc s t →
      IsPLOnAt g {y | P.support y.1 ⊆ {a, b}} x)
    (he : ∀ x, P.support x.1 = {a, b} → x.1 b ∈ ({s, t} : Set ℝ) →
      IsPLOnAt g {y | P.support y.1 ⊆ {a, b, v}} x)
    {U : Set P.Space} (hU : IsOpen U)
    (hUs : ∀ x, P.support x.1 = {a, b} → x.1 b ∈ Icc s t → x ∈ U) :
    ∃ T : SupportedIsotopy P.Space U, (∀ r x, P.support (T.slice r x).1 = P.support x.1) ∧
      (∀ r x, x.1 v = 0 → T.slice r x = x) ∧
      ∀ x, P.support x.1 = {a, b} →
        (x.1 b ∈ Icc s t ∨ IsPLOnAt g {y | P.support y.1 ⊆ {a, b, v}} x) →
        IsPLOnAt (fun y => g (T.slice 1 y)) {y | P.support y.1 ⊆ {a, b, v}} x := by
  obtain ⟨p, hp, hpf, hpe⟩ := exists_planeMap hab hva hvb h
  set H : Set ℂ := {z | 0 ≤ z.im}
  let q (x : P.Space) : ℂ := planeCoord b v x.1
  have hq : Continuous q := (continuous_planeCoord b v).comp continuous_subtype_val
  have hqH (x : P.Space) : q x ∈ H := by
    simp only [q, planeCoord_apply]
    exact x.2.1 v
  have hpq {x : P.Space} (hx : P.support x.1 ⊆ {a, b, v}) : p (q x) = x := by
    have h1 := sum_le_one x {b, v}
    rw [Finset.sum_pair hvb.symm] at h1
    simp only [q, planeCoord_apply]
    exact Subtype.ext ((hpe _ (x.2.1 b) (x.2.1 v) h1).trans (planePoint_eq hab hva hvb hx))
  have hqp {z : ℂ} (h1 : 0 ≤ z.re) (h2 : 0 ≤ z.im) (h3 : z.re + z.im ≤ 1) : q (p z) = z := by
    simp only [q, planeCoord_apply, hpe z h1 h2 h3]
    exact Complex.ext (planePoint_apply hab hva hvb z).2.1 (planePoint_apply hab hva hvb z).2.2.1
  -- the supports of the points near the segment
  have hsup {z : ℂ} (h1 : 0 < z.re) (h2 : 0 ≤ z.im) (h3 : z.re + z.im < 1) (k) :
      k ∈ P.support (p z).1 ↔ k = a ∨ k = b ∨ k = v ∧ z.im ≠ 0 := by
    obtain ⟨ha, hb, hv, h0⟩ := planePoint_apply hab hva hvb z
    rw [← ne_zero_iff_mem_support, hpe z h1.le h2 h3.le]
    by_cases hka : k = a
    · simp only [hka, ha, true_or, iff_true]
      linarith
    by_cases hkb : k = b
    · simp [hkb, hb, h1.ne']
    by_cases hkv : k = v
    · simp [hkv, hv, hva, hvb]
    · simp [h0 k hka hkb hkv, hka, hkb, hkv]
  set S : Set ℂ := Icc s t ×ℂ {0}
  have hS {z : ℂ} (hz : z ∈ S) : P.support (p z).1 = {a, b} ∧ (p z).1 b = z.re := by
    have h1 : 0 < z.re := hs.trans_le hz.1.1
    have h2 : z.im = 0 := hz.2
    have h3 : z.re < 1 := hz.1.2.trans_lt ht
    refine ⟨?_, ?_⟩
    · ext k
      simp [hsup h1 h2.ge (by linarith), h2]
    · rw [hpe z h1.le h2.ge (by linarith), (planePoint_apply hab hva hvb z).2.1]
  obtain ⟨η, hη, hηW⟩ : ∃ η > 0, Metric.thickening η S ⊆ p ⁻¹' (U ∩ {x | (g x).1 a' ≠ 0} ∩
      {x | (g x).1 b' ≠ 0}) ∩ {z | 0 < z.re ∧ z.re + z.im < 1} := by
    have hc (k) : Continuous fun x : P.Space => (g x).1 k :=
      ((continuous_apply k).comp continuous_subtype_val).comp g.continuous
    refine (isCompact_Icc.reProdIm isCompact_singleton).exists_thickening_subset_open
      ((((hU.inter (isOpen_ne_fun (hc a') continuous_const)).inter
      (isOpen_ne_fun (hc b') continuous_const)).preimage hp).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt
      (Complex.continuous_re.add Complex.continuous_im) continuous_const))) fun z hz => ?_
    obtain ⟨h1, h2⟩ := hS hz
    have h3 := hline _ h1 (h2 ▸ hz.1)
    refine ⟨⟨⟨hUs _ h1 (h2 ▸ hz.1), ?_⟩, ?_⟩, hs.trans_le hz.1.1, ?_⟩
    · exact (ne_zero_iff_mem_support _ _).2 (h3 ▸ Finset.mem_insert_self _ _)
    · exact (ne_zero_iff_mem_support _ _).2 (h3 ▸ by simp)
    · rw [show z.im = 0 from hz.2, add_zero]
      exact hz.1.2.trans_lt ht
  set V := Metric.thickening η S
  have hV : IsOpen V := Metric.isOpen_thickening
  have hSV : S ⊆ V := Metric.self_subset_thickening hη _
  have hgc (k) : Continuous fun z => (g (p z)).1 k :=
    ((continuous_apply k).comp continuous_subtype_val).comp (g.continuous.comp hp)
  -- the triangle of the target
  obtain ⟨v', hva', hvb', hv'⟩ : ∃ v', v' ≠ a' ∧ v' ≠ b' ∧
      ∀ z ∈ V ∩ H, Q.support (g (p z)).1 ⊆ {a', b', v'} := by
    have hVp : IsPreconnected (V ∩ {z | 0 < z.im}) := by
      have h1 : Convex ℝ S := by
        have := ((convex_Icc s t).prod (convex_singleton (0 : ℝ))).linear_preimage
          Complex.equivRealProdLm.toLinearMap
        exact this
      exact ((h1.thickening η).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have h3 {z : ℂ} (hz : z ∈ V ∩ {z | 0 < z.im}) : ∃ w, w ≠ a' ∧ w ≠ b' ∧
        Q.support (g (p z)).1 = {a', b', w} := by
      obtain ⟨⟨⟨-, h1⟩, h2⟩, h4, h5⟩ := hηW hz.1
      obtain ⟨h6, h7⟩ := hpage (p z) (by
        ext k
        simp [hsup h4 (le_of_lt hz.2) h5, (show 0 < z.im from hz.2).ne'])
      have h8 : ({a', b'} : Finset ℕ) ⊆ Q.support (g (p z)).1 := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨(ne_zero_iff_mem_support _ _).1 h1, (ne_zero_iff_mem_support _ _).1 h2⟩
      obtain ⟨w, hw, hw'⟩ := Finset.exists_of_ssubset (h8.ssubset_of_ne h6.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
      refine ⟨w, hw'.1, hw'.2, (Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_).symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        exacts [h8 (by simp), h8 (by simp), hw]
      · rwa [Finset.card_eq_three.2 ⟨a', b', w, hab', Ne.symm hw'.1, Ne.symm hw'.2, rfl⟩]
    have hz₀ : (⟨s, η / 2⟩ : ℂ) ∈ V ∩ {z | 0 < z.im} := by
      refine ⟨Metric.mem_thickening_iff.2 ⟨⟨s, 0⟩, ⟨left_mem_Icc.2 hst.le, rfl⟩, ?_⟩, half_pos hη⟩
      rw [Complex.dist_of_re_eq (by rfl), Real.dist_0_eq_abs, abs_of_pos (half_pos hη)]
      exact half_lt_self hη
    obtain ⟨v', h1, h2, hv'⟩ := h3 hz₀
    let : TopologicalSpace (Finset ℕ) := ⊥
    have : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
    have hall {z : ℂ} (hz : z ∈ V ∩ {z | 0 < z.im}) : Q.support (g (p z)).1 = {a', b', v'} := by
      rw [← hv']
      refine hVp.constant (f := fun z => Q.support (g (p z)).1) (fun z hz => ?_) hz hz₀
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      have h4 : ∀ᶠ w in 𝓝[V ∩ {z | 0 < z.im}] z, ∀ k ∈ Q.support (g (p z)).1,
          (g (p w)).1 k ≠ 0 := (Finset.eventually_all _).2 fun k hk =>
        nhdsWithin_le_nhds ((isOpen_ne_fun (hgc k) continuous_const).mem_nhds
          ((ne_zero_iff_mem_support _ _).2 hk))
      filter_upwards [h4, self_mem_nhdsWithin] with w hw hwV
      have h5 {z : ℂ} (hz : z ∈ V ∩ {z | 0 < z.im}) : (Q.support (g (p z)).1).card = 3 := by
        obtain ⟨k, h1, h2, h3⟩ := h3 hz
        exact Finset.card_eq_three.2 ⟨a', b', k, hab', h1.symm, h2.symm, h3⟩
      exact (Finset.eq_of_subset_of_card_le (fun k hk => (ne_zero_iff_mem_support _ _).1 (hw k hk))
        (by rw [h5 hz, h5 hwV])).symm
    have hcl : IsClosed {z | ∀ k ∉ ({a', b', v'} : Finset ℕ), (g (p z)).1 k = 0} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (hgc k) continuous_const
    refine ⟨v', h1, h2, fun z hz k hk => ?_⟩
    by_contra hk'
    have hz' : z ∈ closure (V ∩ {z : ℂ | 0 < z.im}) := hV.inter_closure ⟨hz.1, by
      rw [Complex.closure_setOfPred_lt_im]
      exact hz.2⟩
    exact (ne_zero_iff_mem_support _ _).2 hk (hcl.closure_subset_iff.2 (fun w hw k hk =>
      eq_zero_of_support_subset _ (hall hw).subset hk) hz' k hk')
  -- the homeomorphism in coordinates
  let f (z : ℂ) : ℂ := planeCoord b' v' (g (p z)).1
  have hf : Continuous f :=
    (continuous_planeCoord b' v').comp (continuous_subtype_val.comp (g.continuous.comp hp))
  have hfe {z : ℂ} (hz : z ∈ V ∩ H) : planePoint a' b' v' (f z) = (g (p z)).1 := by
    simp only [f, planeCoord_apply]
    exact planePoint_eq hab' hva' hvb' (hv' z hz)
  have hfi : InjOn f (V ∩ H) := fun z hz w hw hzw => by
    have h1 : p z = p w := g.injective (Subtype.ext (by rw [← hfe hz, ← hfe hw, hzw]))
    have h2 {z : ℂ} (hz : z ∈ V ∩ H) : q (p z) = z :=
      hqp (hηW hz.1).2.1.le hz.2 (hηW hz.1).2.2.le
    rw [← h2 hz, ← h2 hw, h1]
  -- piecewise linearity in coordinates
  have hPL {A : Set P.Space} {z : ℂ} (hz : z ∈ V ∩ H) (hzA : p z ∈ A) (h : IsPLOnAt g A (p z)) :
      ∃ N ∈ 𝓝 z, IsPiecewiseAffineOn f (N ∩ H ∩ p ⁻¹' A) := by
    obtain ⟨G, hG⟩ := (isPLOnAt_iff hzA).1 h
    refine ⟨V ∩ {w | p w ∈ A → ∃ k ∈ G, (g (p w)).1 = k (p w).1}, inter_mem (hV.mem_nhds hz.1)
      (hp.continuousAt.eventually hG), hf.continuousOn, fun w _ => ⟨_, self_mem_nhdsWithin,
      (fun k : (ℕ → ℝ) →ᵃ[ℝ] ℕ → ℝ => (⟨(planeCoord b' v').toAffineMap.comp
        (k.comp (planePoint a b v)), AffineMap.continuous_of_finiteDimensional _⟩ :
        ℂ →ᴬ[ℝ] ℂ)) '' G, G.finite_toSet.image _, ?_⟩⟩
    rintro y ⟨⟨⟨hyV, hy⟩, hyH⟩, hyA⟩
    obtain ⟨k, hk, hky⟩ := hy hyA
    refine ⟨_, mem_image_of_mem _ hk, ?_⟩
    have h1 := hηW hyV
    rw [hpe y h1.2.1.le hyH h1.2.2.le] at hky
    exact congrArg (planeCoord b' v') hky
  have hSH {z : ℂ} (hz : z ∈ S) : z ∈ V ∩ H := ⟨hSV hz, (show z.im = 0 from hz.2).ge⟩
  have hreal {x : ℝ} (hx : x ∈ Icc s t) : (x : ℂ) ∈ S := ⟨hx, Complex.ofReal_im x⟩
  obtain ⟨τ, hτ, hτ0, hτx, hτp⟩ := PL.exists_motion_strip hV (hf.continuousOn (s := V ∩ H)) hfi hst
    hSV (isPiecewiseAffineOn_of_locally fun z hz => by
      obtain ⟨h1, h2⟩ := hS hz
      obtain ⟨N, hN, h3⟩ := hPL (hSH hz) h1.subset (hl (p z) h1 (h2 ▸ hz.1))
      exact ⟨interior N, isOpen_interior, mem_interior_iff_mem_nhds.2 hN, h3.mono fun w hw =>
        ⟨⟨interior_subset hw.2, (hSH hw.1).2⟩, (hS hw.1).1.subset⟩⟩) fun x hx => by
      have hx' : x ∈ Icc s t := by
        rcases hx with rfl | rfl
        exacts [left_mem_Icc.2 hst.le, right_mem_Icc.2 hst.le]
      obtain ⟨h1, h2⟩ := hS (hreal hx')
      obtain ⟨N, hN, h3⟩ := hPL (hSH (hreal hx')) (hpf x) (he (p x) h1 (by rwa [h2]))
      exact ⟨N, hN, h3.mono fun w hw => ⟨hw, hpf w⟩⟩
  obtain ⟨T, hTs, hTq, hTv⟩ := exists_isotopy_page (P := P) hab hva hvb (V := V)
    (fun z hz => (hηW hz).2) hτ hτ0 hU fun x hx hxV => by
      rw [← planeCoord_apply] at hxV
      exact hpq hx ▸ (hηW hxV).1.1.1
  have hT {x : P.Space} (hx : P.support x.1 ⊆ {a, b, v}) (r : I) :
      T.slice r x = p (τ r (q x)) := by
    rw [← hpq ((hTs r x).trans_subset hx)]
    simp only [q]
    rw [planeCoord_apply, hTq r x hx, planeCoord_apply]
  refine ⟨T, hTs, hTv, fun x hx hor => ?_⟩
  have hxA : P.support x.1 ⊆ {a, b, v} := hx.trans_subset (by grind)
  have hqx : q x = (x.1 b : ℂ) := by
    simp only [q, planeCoord_apply]
    exact Complex.ext rfl (eq_zero_of_support_subset x hx.subset (by simp [hva, hvb]))
  by_cases hxI : x.1 b ∈ Icc s t
  · classical
    obtain ⟨N, hN, -, h1⟩ := hτp _ hxI
    rw [← hqx] at hN
    obtain ⟨O, hO, G, hG, hGO⟩ := h1 (q x) ⟨mem_of_mem_nhds hN, hqH x⟩
    obtain ⟨O', hO', hOO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hO
    have hxV : V ∈ 𝓝 (q x) := hV.mem_nhds (hqx ▸ hSV (hreal hxI))
    refine (isPLOnAt_iff hxA).2 ⟨hG.toFinset.image fun k => (planePoint a' b' v').comp
      (k.toAffineMap.comp (planeCoord b v).toAffineMap), ?_⟩
    filter_upwards [hq.continuousAt.eventually (inter_mem (inter_mem hO' hN) hxV)] with y hy hyA
    obtain ⟨k, hk, hky⟩ := hGO (q y) (hOO ⟨hy.1.1, hy.1.2, hqH y⟩)
    refine ⟨_, Finset.mem_image_of_mem _ (hG.mem_toFinset.2 hk), ?_⟩
    have h2 : q (T.slice 1 y) = τ 1 (q y) := by
      simp only [q]
      rw [planeCoord_apply, hTq 1 y hyA, planeCoord_apply]
    rw [hT hyA, ← hfe ⟨hτ.mapsTo 1 hy.2, h2 ▸ hqH _⟩]
    exact congrArg (planePoint a' b' v') hky
  · refine (hor.resolve_left hxI).congr ?_
    have h1 := hτx _ hxI
    rw [← hqx] at h1
    filter_upwards [hq.continuousAt.eventually h1] with y hy hyA
    rw [hT hyA, hy 1, hpq hyA]

end DefectTQFT.StratifiedComplex
