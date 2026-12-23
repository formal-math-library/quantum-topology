import Canon.Lemmas.DiscEmbedding.Grope.DualTori
import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Dual tori from framed circles

Framed circles in a surface `X`, each crossed once by the boundary of one disc leaving `X` along
the positive normal ray, carry dual tori for these discs: their tori of normal circles, whose radius
tends to `0` with the level.

## Main results

* `DiscEmbedding.IsNullIn.of_homotopy`: null-homotopic loops are carried along free homotopies.
* `DiscEmbedding.eventually_notMem_of_mapsTo`: a family closing down on `X` avoids compact sets
  off `X`.
* `DiscEmbedding.exists_dualTori_of_circles`: the dual tori of a family of framed circles.
* `DiscEmbedding.DualToriOf.nonempty_of_low`: dual tori serve pieces which agree at low levels.
-/

open Set Metric Function Complex Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

section

variable {M : Type*} [TopologicalSpace M] {Y : Set M}

/-- A loop of a torus null-homotopic in `Y` is null-homotopic in every larger set. -/
theorem IsNullIn.mono {Y' : Set M} {R : ℂ × ℂ → M} {c d w : ℂ} (h : IsNullIn Y R c d w)
    (hY : Y ⊆ Y') : IsNullIn Y' R c d w := by
  obtain ⟨γ, hγ, hnull⟩ := h
  exact ⟨(ContinuousMap.inclusion hY).comp γ, hγ, hnull.comp_right _⟩

/-- A free homotopy in `Y` from a loop given as a map of the circle ends in one. -/
theorem exists_loop_of_homotopy {R R' : ℂ × ℂ → M} {c d w c' d' w' : ℂ} {γ : C(Circle, ↥Y)}
    (hγ : ∀ s : ℝ, (γ (Circle.exp (2 * Real.pi * s)) : M) = R (c + s * d, w))
    (F : ℝ × ℝ → M) (hF : ContinuousOn F (Icc 0 1 ×ˢ univ))
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F (t, s) ∈ Y)
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F (t, s + 1) = F (t, s))
    (h0 : ∀ s : ℝ, F (0, s) = R (c + s * d, w)) (h1 : ∀ s : ℝ, F (1, s) = R' (c' + s * d', w')) :
    ∃ γ' : C(Circle, ↥Y),
      (∀ s : ℝ, (γ' (Circle.exp (2 * Real.pi * s)) : M) = R' (c' + s * d', w')) ∧
        γ.Homotopic γ' := by
  let G : C(unitInterval × unitInterval, Y) :=
    { toFun := fun p => ⟨F (p.1, p.2), hY p.1 p.1.2 p.2⟩
      continuous_toFun := Continuous.subtype_mk
        (hF.comp_continuous (by fun_prop) fun p => mk_mem_prod p.1.2 trivial) _ }
  have hG : ∀ s, G (s, 0) = G (s, 1) := fun s => Subtype.ext (by
    have := hper s s.2 0
    simpa [G] using this.symm)
  obtain ⟨K, hK⟩ := FundamentalGroup.exists_cylinder_of_square G hG
  let γ' : C(Circle, Y) := K.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  refine ⟨γ', fun s => ?_, FundamentalGroup.homotopic_of_square G hG
    (fun t => Subtype.ext ((hγ t).trans (h0 t).symm)) fun t => hK 1 t⟩
  have hp : Function.Periodic (fun s => F (1, s)) 1 := hper 1 ⟨zero_le_one, le_rfl⟩
  have hs : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * Int.fract s) := by
    rw [Circle.exp_eq_exp]
    exact ⟨⌊s⌋, by rw [Int.fract]; ring⟩
  have hfr := hK 1 ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rw [← h1, hs]
  show ((K (1, Circle.exp (2 * Real.pi * Int.fract s)) : Y) : M) = _
  rw [hfr]
  show F (1, Int.fract s) = F (1, s)
  conv_rhs => rw [← Int.fract_add_floor s, add_comm]
  rw [add_comm]
  simpa [zsmul_eq_mul] using ((hp.zsmul ⌊s⌋) (Int.fract s)).symm

/-- A loop of a torus freely homotopic in `Y` to a loop of a torus which is null-homotopic in `Y`
is null-homotopic in `Y`. -/
theorem IsNullIn.of_homotopy {R R' : ℂ × ℂ → M} {c d w c' d' w' : ℂ} (h : IsNullIn Y R c d w)
    (F : ℝ × ℝ → M) (hF : ContinuousOn F (Icc 0 1 ×ˢ univ))
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F (t, s) ∈ Y)
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F (t, s + 1) = F (t, s))
    (h0 : ∀ s : ℝ, F (0, s) = R (c + s * d, w)) (h1 : ∀ s : ℝ, F (1, s) = R' (c' + s * d', w')) :
    IsNullIn Y R' c' d' w' := by
  obtain ⟨γ, hγ, y, hy⟩ := h
  obtain ⟨γ', hγ', hhom⟩ := exists_loop_of_homotopy hγ F hF hY hper h0 h1
  exact ⟨γ', hγ', y, hhom.symm.trans hy⟩

/-- Low levels of a family which closes down on `X` avoid every compact set off `X`. -/
theorem eventually_notMem_of_mapsTo [T2Space M] {X K : Set M} {P : Type*} [TopologicalSpace P]
    [T2Space P] {Q : Set P} (hQ : IsCompact Q) {G : ℝ × P → M} (hG : ContinuousOn G (Icc 0 1 ×ˢ Q))
    (hK : IsCompact K) (hKX : ∀ y ∈ K, y ∉ X) (h0 : ∀ q ∈ Q, G (0, q) ∈ X) :
    ∀ᶠ x : ℝ in atBot, ∀ q ∈ Q, G (Real.sigmoid x, q) ∉ K := by
  have hS : IsCompact (Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Q) ∩ G ⁻¹' K)) := by
    have h : IsCompact (Icc (0 : ℝ) 1 ×ˢ Q) := isCompact_Icc.prod hQ
    exact (h.of_isClosed_subset (hG.preimage_isClosed_of_isClosed
      (isClosed_Icc.prod hQ.isClosed) hK.isClosed) inter_subset_left).image continuous_fst
  have h0' : (0 : ℝ) ∉ Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Q) ∩ G ⁻¹' K) := by
    rintro ⟨⟨t, q⟩, ⟨⟨-, hq⟩, hmem⟩, rfl⟩
    exact hKX _ hmem (h0 q hq)
  filter_upwards [Real.tendsto_sigmoid_atBot.eventually (hS.isClosed.isOpen_compl.mem_nhds h0')]
    with x hx q hq hmem
  exact hx ⟨(_, q), ⟨⟨⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩, hq⟩, hmem⟩, rfl⟩

end

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- **The dual tori of framed circles in `X`.** Each circle is crossed once, over its point `0`, by
the boundary of its piece (a disc, or a stage made from one), which leaves `X` along the positive
normal ray, and its two kinds of pushed loops are null-homotopic off `X`. -/
theorem exists_dualTori_of_circles [T2Space M] {ι : Type*} [Finite ι] {X : Set M}
    {S : ι → Set M} (C : ι → ℂ × ℂ → M) (hC : ∀ i, IsTube J circlePeriods (C i)) {δ : ℝ}
    (hδ : 0 < δ)
    (hne : ∀ i k, i ≠ k → ∀ z w z' w' : ℂ, |z.im| < δ → ‖w‖ < δ → |z'.im| < δ → ‖w'‖ < δ →
      C i (z, w) ≠ C k (z', w'))
    (hX : ∀ i, ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → (C i (z, w) ∈ X ↔ w = 0))
    (hD : ∀ i j, ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C i (z, w) ∈ S j →
      i = j ∧ (∃ n : ℤ, z.re = n) ∧ w.im = 0 ∧ 0 ≤ w.re)
    (hmem : ∀ i, ∀ t ρ : ℝ, |t| < δ → 0 < ρ → ρ < δ → C i ((t : ℂ) * I, (ρ : ℂ)) ∈ S i)
    (hfst : ∀ i, ∃ ε ∈ Ioo 0 δ,
      IsNullIn (J.interior M \ X) (circleTorus (C i) ε) (I / 2) 1 0)
    (hsnd : ∀ i, ∃ ε ∈ Ioo 0 δ,
      IsNullIn (J.interior M \ X) (circleTorus (C i) ε) (1 / 2) I 0) :
    ∃ T : DualToriOf J X S, ∀ i p, ∃ z w : ℂ,
      T.torus i p = C i (z, w) ∧ |z.im| < δ ∧ ‖w‖ < δ := by
  set ε := δ / 2 with hε_def
  have hε : 0 < ε := half_pos hδ
  have heq : ∀ i p, ∃ z w : ℂ, circleTorus (C i) ε p = C i (z, w) ∧ |z.im| < δ ∧ ‖w‖ < δ ∧
      0 < ‖w‖ := fun i p => by
    obtain ⟨z, w, he, hz, hw⟩ := IsTube.exists_circleTorus_eq (C := C i) hε p
    have h1 := Real.sigmoid_pos p.2.re
    have h2 := Real.sigmoid_lt_one p.2.re
    exact ⟨z, w, he, by linarith, by rw [hw]; nlinarith, by rw [hw]; positivity⟩
  have hdisj : ∀ i k p q, circleTorus (C i) ε p = circleTorus (C k) ε q → i = k :=
    fun i k p q h => by
    by_contra hik
    obtain ⟨z, w, he, hz, hw, -⟩ := heq i p
    obtain ⟨z', w', he', hz', hw', -⟩ := heq k q
    exact hne i k hik z w z' w' hz hw hz' hw' (he.symm.trans (h.trans he'))
  -- the loop at any radius in the tube
  have htransfer : ∀ (i : ι) (c d : ℂ), (d = 1 ∨ d = I) → ∀ ρ ∈ Ioo 0 δ,
      IsNullIn (J.interior M \ X) (circleTorus (C i) ρ) c d 0 →
        IsNullIn (J.interior M \ X) (circleTorus (C i) ε) c d 0 := by
    intro i c d hd ρ hρ h
    have hrad : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - t) * ρ + t * ε ∧ (1 - t) * ρ + t * ε < δ :=
      fun t ht => ⟨by rcases ht.1.eq_or_lt with rfl | h0 <;> nlinarith [hρ.1, ht.2],
        by rcases ht.1.eq_or_lt with rfl | h0 <;> nlinarith [hρ.2, ht.2]⟩
    refine h.of_homotopy (fun q => C i (((c + q.2 * d).re : ℂ),
        (((1 - q.1) * ρ + q.1 * ε : ℝ) : ℂ) * circlePoint (c + q.2 * d).im)) ?_ ?_ ?_ ?_ ?_
    · refine ((hC i).contMDiff.continuous.comp ?_).continuousOn
      unfold circlePoint
      fun_prop
    · intro t ht s
      refine ⟨(hC i).mem_interior _, ?_⟩
      rw [hX i _ _ (by simpa using hδ) (by
        rw [norm_mul, norm_circlePoint, mul_one, norm_real, Real.norm_eq_abs,
          abs_of_pos (hrad t ht).1]
        exact (hrad t ht).2)]
      exact mul_ne_zero (ofReal_ne_zero.2 (hrad t ht).1.ne') (circlePoint_ne_zero _)
    · intro t _ s
      obtain rfl | rfl := hd
      · have := (hC i).apply_add (mem_circlePeriods.2 ⟨1, rfl⟩) (((c + s * 1).re : ℝ) : ℂ)
          ((((1 - t) * ρ + t * ε : ℝ) : ℂ) * circlePoint (c + s * 1).im)
        simpa [add_assoc] using this
      · simp [← add_assoc, circlePoint_add, (circlePoint_eq_one_iff (θ := 1)).2 ⟨1, by simp⟩]
    · intro s
      simp [IsTube.circleTorus_apply_zero]
    · intro s
      simp [IsTube.circleTorus_apply_zero]
  refine ⟨{
    torus := fun i => circleTorus (C i) ε
    isTube := fun i => (hC i).circleTorus hε
    notMem := fun i p => ?_
    thin := fun K hK hKc => ?_
    mem_support := fun i z w _ hm => ?_
    mem_disc := fun i w _ => ?_
    disc_eq := fun i j w _ hm => ?_
    level := fun i k z z' w w' _ h => ?_
    disjoint := fun i k hik p q _ h => hik (hdisj i k _ _ h)
    null_fst := fun i => ?_
    null_snd := fun i => ?_ }, fun i p => ?_⟩
  · obtain ⟨z, w, he, hz, hw, hw0⟩ := heq i p
    rw [he, hX i z w hz hw]
    exact norm_pos_iff.1 hw0
  · have hev : ∀ᶠ x : ℝ in atBot, ∀ i, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-ε) ε ×ˢ Icc (0 : ℝ) 1),
        C i ((q.1 : ℂ) + q.2.1 * I, 
          ((2 * ε * Real.sigmoid x : ℝ) : ℂ) * circlePoint q.2.2) ∉ K := by
      refine eventually_all.2 fun i => eventually_notMem_of_mapsTo
        (X := X) (G := fun p : ℝ × ℝ × ℝ × ℝ =>
          C i ((p.2.1 : ℂ) + p.2.2.1 * I, ((2 * ε * p.1 : ℝ) : ℂ) * circlePoint p.2.2.2))
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) ?_ hKc (fun y hy => (hK hy).2)
        fun q hq => ?_
      · refine ((hC i).contMDiff.continuous.comp ?_).continuousOn
        unfold circlePoint
        fun_prop
      · refine (hX i _ _ ?_ (by simpa using hδ)).2 (by simp)
        simpa using (abs_le.2 hq.2.1).trans_lt (by linarith)
    obtain ⟨N, hN⟩ := eventually_atBot.1 hev
    refine ⟨N, fun i z w hw hm => hN w.re hw.le i
      (Int.fract z.re, ((circleRadii ε w).im, Int.fract z.im))
      (mk_mem_prod ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        (mk_mem_prod (abs_le.1 (circleRadii_mem hε w).2.2.le)
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)) ?_⟩
    convert hm using 1
    have h1 := (hC i).apply_add (mem_circlePeriods.2 ⟨⌊z.re⌋, rfl⟩)
      (((Int.fract z.re : ℝ) : ℂ) + (circleRadii ε w).im * I)
      (((2 * ε * Real.sigmoid w.re : ℝ) : ℂ) * circlePoint z.im)
    have h2 : circlePoint (Int.fract z.im) = circlePoint z.im :=
      circlePoint_eq_circlePoint_iff.2 ⟨⌊z.im⌋, by rw [Int.fract]; ring⟩
    dsimp only
    rw [h2, ← h1]
    show _ = C i _
    congr 1
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [circleTurn, circleRadii, polarPoint]
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact IsTube.mem_gaussLattice_of_circleTorus_mem (S := S j) hε (by linarith)
      (fun z' w' hz' hw' hS => (hD i j z' w' hz' hw' hS).2) hj
  · obtain ⟨h0, h2, him⟩ := circleRadii_mem hε w
    have := hmem i (circleRadii ε w).im (circleRadii ε w).re
      (him.trans (by linarith)) h0 (by linarith)
    simpa [circleTorus, circleTurn, polarPoint, (circlePoint_eq_one_iff (θ := 0)).2 ⟨0, by simp⟩]
      using this
  · obtain ⟨z, v, he, hz, hv, -⟩ := heq i (0, w)
    exact (hD i j z v hz hv (he ▸ hm)).1
  · obtain rfl := hdisj i k _ _ h
    exact congrArg Complex.re ((((hC i).circleTorus hε).eq_iff _ _).1 h).1
  · obtain ⟨ρ, hρ, h⟩ := hfst i
    exact htransfer i _ _ (Or.inl rfl) ρ hρ h
  · obtain ⟨ρ, hρ, h⟩ := hsnd i
    exact htransfer i _ _ (Or.inr rfl) ρ hρ h
  · obtain ⟨z, w, he, hz, hw, -⟩ := heq i p
    exact ⟨z, w, he, hz, hw⟩

/-- **Dual tori serve other pieces** which below some level contain the points `0` of their tori
and meet the tori only where the old pieces do: the tori of lower levels do it. -/
theorem DualToriOf.nonempty_of_low {ι : Type*} {X : Set M} {S S' : ι → Set M}
    (DT : DualToriOf J X S) {N : ℝ}
    (hsub : ∀ i j z w, w.re < N → DT.torus i (z, w) ∈ S' j → DT.torus i (z, w) ∈ S j)
    (hmem : ∀ i w, w.re < N → DT.torus i (0, w) ∈ S i → DT.torus i (0, w) ∈ S' i) :
    Nonempty (DualToriOf J X S') := by
  set c : ℝ := min N 0 - 1
  have hone : (1 : ℂ) ∈ gaussLattice := AddSubgroup.subset_closure (by simp)
  have hI : Complex.I ∈ gaussLattice := AddSubgroup.subset_closure (by simp)
  have hlow : ∀ w : ℂ, w.re ≤ 0 → (w + c).re ≤ 0 ∧ (w + c).re < N := fun w hw => by
    have hre : (w + c).re = w.re + c := by simp
    rw [hre]
    constructor <;> simp only [c] <;> linarith [min_le_left N 0, min_le_right N 0]
  have hnull : ∀ i (a d : ℂ), d ∈ gaussLattice →
      IsNullIn (J.interior M \ X) (DT.torus i) a d 0 →
        IsNullIn (J.interior M \ X) (fun p => DT.torus i (p.1, p.2 + c)) a d 0 := by
    intro i a d hd hn
    refine hn.of_homotopy (fun q => DT.torus i (a + q.2 * d, (q.1 : ℂ) * c)) ?_
      (fun t _ s => ⟨(DT.isTube i).mem_interior _, DT.notMem i _⟩) (fun t _ s => ?_)
      (fun s => by simp) fun s => by simp
    · exact ((DT.isTube i).contMDiff.continuous.comp (by fun_prop)).continuousOn
    · have := (DT.isTube i).apply_add hd (a + s * d) ((t : ℂ) * c)
      simp only [Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]
      rw [← this]
      congr 2
      ring
  refine ⟨{
    torus := fun i p => DT.torus i (p.1, p.2 + c)
    isTube := fun i => ?_
    notMem := fun i p => DT.notMem i _
    thin := fun L hL hLc => ?_
    mem_support := fun i z w hw hm => ?_
    mem_disc := fun i w hw => hmem i _ (hlow w hw).2 (DT.mem_disc i _ (hlow w hw).1)
    disc_eq := fun i j w hw hm => DT.disc_eq i j _ (hlow w hw).1 (hsub i j 0 _ (hlow w hw).2 hm)
    level := fun i k z z' w w' hw he => by
      simpa using DT.level i k z z' _ _ (hlow w hw).1 he
    disjoint := fun i k hik p q hp =>
      DT.disjoint i k hik (p.1, p.2 + c) (q.1, q.2 + c) (hlow p.2 hp).1
    null_fst := fun i => hnull i _ _ hone (DT.null_fst i)
    null_snd := fun i => hnull i _ _ hI (DT.null_snd i) }⟩
  · refine isTube_comp (φ := fun p : ℂ × ℂ => (p.1, p.2 + c)) isOpen_univ
      (DT.isTube i).contMDiff.contMDiffOn (fun p _ => (DT.isTube i).bijective_mfderiv p)
      (fun p _ => (DT.isTube i).mem_interior p)
      (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
      (fun p => ⟨ContinuousLinearMap.id ℝ (ℂ × ℂ), ?_, Function.injective_id⟩)
      (fun _ => mem_univ _) fun p q => ?_
    · refine ((hasFDerivAt_id (𝕜 := ℝ) p).add_const ((0 : ℂ), (c : ℂ))).congr_of_eventuallyEq
        (.of_forall fun q => by simp [Prod.ext_iff])
    · rw [(DT.isTube i).eq_iff]
      simp
  · obtain ⟨N', hN'⟩ := DT.thin L hL hLc
    exact ⟨N' - c, fun i z w hw => hN' i z _ (by simp; linarith)⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact DT.mem_support i z _ (hlow w hw).1 (mem_iUnion.2 ⟨j, hsub i j z _ (hlow w hw).2 hj⟩)

end DiscEmbedding
