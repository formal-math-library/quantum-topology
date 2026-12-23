/-
A braid whose pairs of strands have no winding does not change the linking integral of two closed
curves into which it is inserted.
-/
import Canon.Lemmas.Analysis.GaussLinking.PathPairing
import Canon.Lemmas.Braid.LiftHomotopy
import Canon.Lemmas.Clasper.BoxCrossing
import Canon.Lemmas.Knot.GaussLinking

/-!
# Insertion of a braid without windings and the linking integral

Two disjoint closed curves cross an embedded box of braids along vertical segments, and two
further curves agree with them outside and run inside along the strands of a braid. If the
difference of every two strands has a logarithm with equal end values, the two pairs of curves
have the same Gauss linking integral. In the proof the segments of the first curve are raised
and those of the second lowered, so that each change is made on paths that are homotopic with
fixed ends in the complement of the other curve.

## Main result

* `Clasper.linkingIntegral_eq_of_isDrawn`.
-/

open Set Function GaussLinking

open scoped ContDiff

noncomputable section

namespace Clasper

variable {n : ℕ} {i : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
  {A B X X' Y : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The piece of a curve over the interval of the crossing that belongs to a slot, in
coordinates and parametrised by the unit interval. -/
def BoxCrossing.piece (D : BoxCrossing i n T A) (X : ℝ → EuclideanSpace ℝ (Fin 3))
    (p : {k : Fin n // i (boxPoint k.val 0) ∈ range A}) (v : ℝ) : ℝ × ℝ × ℝ :=
  Knot.coords3 (X (D.a p + (D.b p - D.a p) * v))

/-- A parameter of a piece lies in the interval of the crossing. -/
theorem BoxCrossing.param_mem (D : BoxCrossing i n T A)
    (p : {k : Fin n // i (boxPoint k.val 0) ∈ range A}) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    D.a p + (D.b p - D.a p) * v ∈ Icc (D.a p) (D.b p) := by
  have h := sub_nonneg.2 (D.le p)
  exact ⟨le_add_of_nonneg_right (mul_nonneg h hv.1), by nlinarith [hv.2]⟩

/-- A piece of a continuously differentiable curve is continuously differentiable. -/
theorem BoxCrossing.contDiff_piece (D : BoxCrossing i n T A) (hX : ContDiff ℝ 1 X)
    (p : {k : Fin n // i (boxPoint k.val 0) ∈ range A}) : ContDiff ℝ 1 (D.piece X p) :=
  Knot.coords3.contDiff.comp (hX.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

/-- Curves drawn in the box on curves that keep apart at every depth do not meet. -/
theorem BoxCrossing.IsDrawn.ne {D : BoxCrossing i n T A} {E : BoxCrossing i n T B}
    {Z W : Fin n → ℝ → ℂ} (hX : D.IsDrawn Z X) (hY : E.IsDrawn W Y)
    (hAB : ∀ t u, A t ≠ B u) (hinj : InjOn i (Braid.braidBox n))
    (hZ : ∀ k, ∀ s ∈ Icc (0:ℝ) 1, boxPoint (Z k s) s ∈ Braid.braidBox n)
    (hW : ∀ k, ∀ s ∈ Icc (0:ℝ) 1, boxPoint (W k s) s ∈ Braid.braidBox n)
    (h : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, Z p s ≠ W q s) (t u : ℝ) : X t ≠ Y u := by
  intro e
  by_cases hK : X t ∈ i '' Braid.braidBox n
  · obtain ⟨p, s, hs, e1⟩ := hX.of_mem t hK
    obtain ⟨q, s', hs', e2⟩ := hY.of_mem u (e ▸ hK)
    obtain ⟨h1, rfl⟩ := boxPoint_inj.1
      (hinj (hZ p.1 s hs) (hW q.1 s' hs') (e1.symm.trans (e.trans e2)))
    refine h p.1 q.1 ?_ s hs h1
    intro hpq
    obtain ⟨t', ht'⟩ := p.2
    obtain ⟨u', hu'⟩ := q.2
    exact hAB t' u' (by rw [ht', hu', hpq])
  · exact hAB t u (((hX.of_notMem t hK).1.symm.trans e).trans
      (hY.of_notMem u (e ▸ hK)).1)

/-- **Homotopic pieces.** Two pieces of curves drawn in the box on curves joined by a deformation
that avoids, at every depth, the points at which a closed curve meets the box have the same
pairing with that curve. -/
theorem pathPairing_piece_eq (hi : Continuous i) (hinj : InjOn i (Braid.braidBox n))
    (D : BoxCrossing i n T A) {Z Z' : Fin n → ℝ → ℂ} (hX : D.IsDrawn Z X) (hX' : D.IsDrawn Z' X')
    (hXc : ContDiff ℝ 1 X) (hXc' : ContDiff ℝ 1 X') {T' : ℝ} (hT' : 0 ≤ T')
    {K : ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ 1 K) (hKp : Periodic K T') {W : ℝ → Set ℂ}
    (hKW : ∀ t, ∀ x ∈ Braid.braidBox n, K t = Knot.coords3 (i x) →
      ∃ s ∈ Icc (0:ℝ) 1, ∃ z ∈ W s, x = boxPoint z s)
    (p : {k : Fin n // i (boxPoint k.val 0) ∈ range A}) {F : ℝ → ℝ → ℂ}
    (hF : Continuous (uncurry F)) (hF0 : ∀ s ∈ Icc (0:ℝ) 1, F 0 s = Z' p.1 s)
    (hF1 : ∀ s ∈ Icc (0:ℝ) 1, F 1 s = Z p.1 s)
    (hFe : ∀ u ∈ Icc (0:ℝ) 1, F u 0 = F 0 0 ∧ F u 1 = F 0 1)
    (hFb : ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, boxPoint (F u s) s ∈ Braid.braidBox n)
    (hFW : ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, F u s ∉ W s) :
    pathPairing T' (D.piece X' p) K = pathPairing T' (D.piece X p) K := by
  -- the depths along the two pieces
  let ht : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => 1 - invFunOn i (Braid.braidBox n) y 2
  have hht : ∀ {z : ℂ} {s : ℝ}, boxPoint z s ∈ Braid.braidBox n → ht (i (boxPoint z s)) = s :=
    fun {z s} h => by simp [ht, hinj.leftInvOn_invFunOn h]
  have hhc : ContinuousOn ht (i '' Braid.braidBox n) :=
    continuousOn_const.sub
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
        |>.comp_continuousOn (continuousOn_invFunOn_image hi (Braid.isCompact_braidBox n) hinj))
  let par : ℝ → ℝ := fun v => D.a p + (D.b p - D.a p) * v
  have key : ∀ (e : ℝ) (Y : ℝ → EuclideanSpace ℝ (Fin 3)) (Zy : Fin n → ℝ → ℂ),
      e ∈ Icc (0:ℝ) 1 → D.IsDrawn Zy Y → Continuous Y →
      (∀ s ∈ Icc (0:ℝ) 1, F e s = Zy p.1 s) →
      (ContinuousOn (fun v => ht (Y (par v))) (Icc (0:ℝ) 1)) ∧ ∀ v ∈ Icc (0:ℝ) 1,
        ht (Y (par v)) ∈ Icc (0:ℝ) 1 ∧
          Y (par v) = i (boxPoint (F e (ht (Y (par v)))) (ht (Y (par v)))) := by
    intro e Y Zy he hY hYc hFe'
    have h : ∀ v ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, Y (par v) = i (boxPoint (F e s) s) :=
      fun v hv => let ⟨s, hs, h⟩ := hY.on_strand p _ (D.param_mem p hv)
        ⟨s, hs, by rw [hFe' s hs]; exact h⟩
    refine ⟨hhc.comp (hYc.comp (by fun_prop : Continuous par)).continuousOn fun v hv => ?_,
      fun v hv => ?_⟩
    · obtain ⟨s, hs, h'⟩ := h v hv
      exact ⟨_, hFb e he s hs, h'.symm⟩
    · obtain ⟨s, hs, h'⟩ := h v hv
      rw [h', hht (hFb e he s hs)]
      exact ⟨hs, rfl⟩
  obtain ⟨hc0, h0⟩ := key 0 X' Z' ⟨le_rfl, zero_le_one⟩ hX' hXc'.continuous hF0
  obtain ⟨hc1, h1⟩ := key 1 X Z ⟨zero_le_one, le_rfl⟩ hX hXc.continuous hF1
  have hpe : par 0 = D.a p ∧ par 1 = D.b p := by simp [par]
  have hsame : ∀ v, v = 0 ∨ v = 1 → X (par v) = X' (par v) ∧
      (ht (X' (par v)) = 0 ∨ ht (X' (par v)) = 1) := by
    have hm : ∀ s ∈ Icc (0:ℝ) 1, boxPoint (p.1.val : ℂ) s ∈ Braid.braidBox n := fun s hs =>
      boxPoint_mem_braidBox (slot_mem p.1) hs
    rintro v (rfl | rfl)
    · rw [hpe.1, hX.left, hX'.left]
      refine ⟨rfl, ?_⟩
      rcases D.ends p with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e, hht (hm _ (by simp))] <;> simp
    · rw [hpe.2, hX.right, hX'.right]
      refine ⟨rfl, ?_⟩
      rcases D.ends p with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e, hht (hm _ (by simp))] <;> simp
  let σ : ℝ → ℝ → ℝ := fun u v => (1 - u) * ht (X' (par v)) + u * ht (X (par v))
  have hσ : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, σ u v ∈ Icc (0:ℝ) 1 := fun u hu v hv =>
    convex_Icc (0:ℝ) 1 (h0 v hv).1 (h1 v hv).1 (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)
  refine pathPairing_eq_of_homotopy hT' hK hKp (D.contDiff_piece hXc' p) (D.contDiff_piece hXc p)
    (fun u v => Knot.coords3 (i (boxPoint (F u (σ u v)) (σ u v)))) ?_ (fun v hv => ?_)
    (fun v hv => ?_) (fun u hu => ?_) fun u hu v hv t e => ?_
  · have hσc : ContinuousOn (uncurry σ) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
      have e0 := hc0.comp continuousOn_snd
        (fun x (hx : x ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hx.2)
      have e1 := hc1.comp continuousOn_snd
        (fun x (hx : x ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hx.2)
      exact ((continuousOn_const.sub continuousOn_fst).mul e0).add (continuousOn_fst.mul e1)
    exact (Knot.coords3.continuous.comp (hi.comp continuous_boxPoint)).comp_continuousOn
      ((hF.comp_continuousOn (continuousOn_fst.prodMk hσc)).prodMk hσc)
  · simp only [σ, sub_zero, one_mul, zero_mul, add_zero]
    exact congrArg Knot.coords3 (h0 v hv).2.symm
  · simp only [σ, sub_self, zero_mul, one_mul, zero_add]
    exact congrArg Knot.coords3 (h1 v hv).2.symm
  · have hσe : ∀ v, v = 0 ∨ v = 1 →
        Knot.coords3 (i (boxPoint (F u (σ u v)) (σ u v))) = D.piece X' p v := by
      intro v hv
      obtain ⟨e, he⟩ := hsame v hv
      have hσv : σ u v = ht (X' (par v)) := by simp only [σ, e]; ring
      have hvI : v ∈ Icc (0:ℝ) 1 := by rcases hv with rfl | rfl <;> simp
      have hFv : F u (σ u v) = F 0 (σ u v) := by
        rcases he with he | he <;> rw [hσv, he]
        exacts [(hFe u hu).1, (hFe u hu).2]
      rw [hFv, hσv]
      exact congrArg Knot.coords3 (h0 v hvI).2.symm
    exact ⟨hσe 0 (.inl rfl), hσe 1 (.inr rfl)⟩
  · obtain ⟨s, hs, z, hz, hx⟩ := hKW t _ (hFb u hu _ (hσ u hu v hv)) e.symm
    obtain ⟨hz', hs'⟩ := boxPoint_inj.1 hx
    subst hz'
    subst hs'
    exact hFW u hu _ hs hz

/-- Two curves drawn in the box with the same pairings of their pieces with a third curve have
the same linking integral with it. -/
theorem linkingIntegral_eq_of_pieces (D : BoxCrossing i n (2 * Real.pi) A) {Z Z' : Fin n → ℝ → ℂ}
    (hX : D.IsDrawn Z X) (hX' : D.IsDrawn Z' X') (hXc : ContDiff ℝ 1 X) (hXc' : ContDiff ℝ 1 X')
    (hXp : Periodic X (2 * Real.pi)) (hXp' : Periodic X' (2 * Real.pi)) (hY : ContDiff ℝ 1 Y)
    (hne : ∀ t u, X t ≠ Y u) (hne' : ∀ t u, X' t ≠ Y u)
    (h : ∀ p, pathPairing (2 * Real.pi) (D.piece X' p) (fun t => Knot.coords3 (Y t)) =
      pathPairing (2 * Real.pi) (D.piece X p) (fun t => Knot.coords3 (Y t))) :
    Knot.linkingIntegral X' Y = Knot.linkingIntegral X Y := by
  classical
  rw [← sub_eq_zero, Knot.linkingIntegral, Knot.linkingIntegral,
    gaussLinking_sub_eq_sum_pathPairing (t₀ := D.start) (a := D.a) (b := D.b)
      (c := fun s => Knot.coords3 (X s)) (c' := fun s => Knot.coords3 (X' s))
      (K := fun s => Knot.coords3 (Y s))
      (by positivity) (Knot.coords3.contDiff.comp hXc) (Knot.coords3.contDiff.comp hXc')
      (Knot.coords3.contDiff.comp hY) (fun s => congrArg Knot.coords3 (hXp s))
      (fun s => congrArg Knot.coords3 (hXp' s))
      (fun s u e => hne s u (Knot.coords3_injective e))
      (fun s u e => hne' s u (Knot.coords3_injective e)) D.le D.window D.disjoint
      (fun t ht hp => ((hX'.eventuallyEq t ht hp).trans (hX.eventuallyEq t ht hp).symm).fun_comp
        Knot.coords3)]
  exact Finset.sum_eq_zero fun p _ => sub_eq_zero.2 (h p)

/-- **A braid without windings keeps the linking integral.** Two disjoint closed curves cross the
embedded box along vertical segments; two disjoint curves agree with them outside the box and run
inside along the strands `z` of a braid such that the difference of every two strands has a
logarithm with equal end values. Then the two pairs have the same linking integral. -/
theorem linkingIntegral_eq_of_isDrawn (hi : ContDiff ℝ ∞ i) (hinj : InjOn i (Braid.braidBox n))
    (hbij : ∀ x, Bijective (fderiv ℝ i x)) {z : Fin n → ℝ → ℂ} (hz : ∀ k, Continuous (z k))
    (hze : ∀ k, z k 0 = (k.val : ℂ) ∧ z k 1 = (k.val : ℂ))
    (hzb : ∀ k, ∀ s ∈ Icc (0:ℝ) 1,
      -1 / 2 < (z k s).re ∧ (z k s).re < n - 1 / 2 ∧ |(z k s).im| < 1)
    (hlog : ∀ p q, p ≠ q → ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ ℓ 1 = ℓ 0 ∧
      Complex.exp (ℓ 0) = (p.val : ℂ) - q.val ∧
        ∀ s ∈ Icc (0:ℝ) 1, Complex.exp (ℓ s) = z p s - z q s)
    {A' B' : ℝ → EuclideanSpace ℝ (Fin 3)} (hAc : ContDiff ℝ 1 A) (hBc : ContDiff ℝ 1 B)
    (hAc' : ContDiff ℝ 1 A') (hBc' : ContDiff ℝ 1 B') (hAp : Periodic A (2 * Real.pi))
    (hBp : Periodic B (2 * Real.pi)) (hAp' : Periodic A' (2 * Real.pi))
    (hBp' : Periodic B' (2 * Real.pi)) (hAB : ∀ t u, A t ≠ B u) (hAB' : ∀ t u, A' t ≠ B' u)
    (D : BoxCrossing i n (2 * Real.pi) A) (E : BoxCrossing i n (2 * Real.pi) B)
    (hA : ∀ t, A t ∈ i '' Braid.braidBox n →
      ∃ k : Fin n, ∃ s ∈ Icc (0:ℝ) 1, A t = i (boxPoint k.val s))
    (hB : ∀ t, B t ∈ i '' Braid.braidBox n →
      ∃ k : Fin n, ∃ s ∈ Icc (0:ℝ) 1, B t = i (boxPoint k.val s))
    (hA' : D.IsDrawn z A') (hB' : E.IsDrawn z B') :
    Knot.linkingIntegral A' B' = Knot.linkingIntegral A B := by
  classical
  obtain ⟨h, b, hh0, hh1, hb, hbI, hb0, hlin, hdef⟩ := Braid.exists_raised_data z hz
    (fun k => (hze k).1) (fun k => (hze k).2) hzb hlog
  have hT : (0:ℝ) < 2 * Real.pi := by positivity
  have hic := hi.continuous
  let ρ : Fin n → ℝ → ℂ := fun k s => (k.val : ℂ) + (h * b s : ℝ) * Complex.I
  let τ : Fin n → ℝ → ℂ := fun k s => (k.val : ℂ) + (-(h * b s) : ℝ) * Complex.I
  let slot : Fin n → ℝ → ℂ := fun k _ => (k.val : ℂ)
  obtain ⟨G, hG, hGout, hGin⟩ := exists_box_push hi hinj hbij h hb hb0
  obtain ⟨G', hG', hG'out, hG'in⟩ := exists_box_push hi hinj hbij (-h) hb hb0
  let Ap := G ∘ A
  let Bm := G' ∘ B
  have hzbox : ∀ k, ∀ s ∈ Icc (0:ℝ) 1, boxPoint (z k s) s ∈ Braid.braidBox n := fun k s hs =>
    let ⟨h1, h2, h3⟩ := hzb k s hs
    boxPoint_mem_braidBox ⟨h1.le, h2.le, h3.le⟩ hs
  have hlift : ∀ (k : Fin n) (r : ℝ), |r| ≤ 1 → ∀ s ∈ Icc (0:ℝ) 1,
      boxPoint ((k.val : ℂ) + (r : ℝ) * Complex.I) s ∈ Braid.braidBox n := fun k r hr s hs =>
    boxPoint_mem_braidBox (by
      obtain ⟨h1, h2, -⟩ := slot_mem k
      simp only [Complex.natCast_re] at h1 h2
      refine ⟨?_, ?_, ?_⟩ <;> simp [hr] <;> linarith) hs
  have hhb : ∀ s, |h * b s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (mul_nonneg hh0.le (hbI s).1)]
    nlinarith [(hbI s).1, (hbI s).2]
  have hρbox : ∀ k, ∀ s ∈ Icc (0:ℝ) 1, boxPoint (ρ k s) s ∈ Braid.braidBox n := fun k s hs =>
    hlift k _ (hhb s) s hs
  have hτbox : ∀ k, ∀ s ∈ Icc (0:ℝ) 1, boxPoint (τ k s) s ∈ Braid.braidBox n := fun k s hs =>
    hlift k _ (by rw [abs_neg]; exact hhb s) s hs
  have hslot : ∀ k, ∀ s ∈ Icc (0:ℝ) 1, boxPoint (slot k s) s ∈ Braid.braidBox n := fun k s hs =>
    boxPoint_mem_braidBox (slot_mem k) hs
  have hbe : b 0 = 0 ∧ b 1 = 0 := ⟨hb0 0 (by simp), hb0 1 (by simp)⟩
  have hsi : ∀ (Z : Fin n → ℝ → ℂ), (∀ k s, (Z k s).re = k.val) →
      ∀ s ∈ Icc (0:ℝ) 1, Injective fun k => Z k s := fun Z hre s _ k l e => by
    have e' := congrArg Complex.re e
    simp only [hre] at e'
    exact Fin.ext (by exact_mod_cast e')
  -- the six curves are drawn in the box
  have draw : ∀ (A : ℝ → EuclideanSpace ℝ (Fin 3)) (D : BoxCrossing i n (2 * Real.pi) A),
      ContDiff ℝ 1 A → Periodic A (2 * Real.pi) → (∀ t, A t ∈ i '' Braid.braidBox n →
        ∃ k : Fin n, ∃ s ∈ Icc (0:ℝ) 1, A t = i (boxPoint k.val s)) →
      D.IsDrawn slot A ∧ D.IsDrawn ρ (G ∘ A) ∧ D.IsDrawn τ (G' ∘ A) := by
    intro A D hAc hAp hA
    have aux : ∀ (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (Z : Fin n → ℝ → ℂ),
        Continuous G → (∀ k, Continuous (Z k)) → (∀ k s, (Z k s).re = k.val) →
        (∀ k, Z k 0 = (k.val : ℂ) ∧ Z k 1 = (k.val : ℂ)) →
        (∀ k, ∀ s ∈ Icc (0:ℝ) 1, boxPoint (Z k s) s ∈ Braid.braidBox n) →
        (∀ y, y ∉ i '' Braid.braidBox n → G y = y) →
        (∀ k : Fin n, ∀ s ∈ Icc (0:ℝ) 1, G (i (boxPoint k.val s)) = i (boxPoint (Z k s) s)) →
        D.IsDrawn Z (G ∘ A) := by
      intro G Z hGc hZc hre hZe hZb hout hin
      refine D.isDrawn hic hinj hT hAc.continuous (hGc.comp hAc.continuous) hAp
        (fun t => congrArg G (hAp t)) hZc hZe hZb (hsi Z hre) (fun t ht => ?_) fun t ht => ?_
      · by_cases h' : A t ∈ i '' Braid.braidBox n
        · obtain ⟨k, s, hs, e⟩ := hA t h'
          exact ⟨k, s, hs, by rw [comp_apply, e, hin k s hs]⟩
        · rw [comp_apply, hout _ h'] at ht
          exact (h' ht).elim
      · refine hout _ ?_
        rcases ht with ht | ht
        · exact ht
        · intro h'
          obtain ⟨k, s, hs, e⟩ := hA t h'
          exact ht ⟨_, hZb k s hs, by rw [comp_apply, e, hin k s hs]⟩
    refine ⟨?_, aux G ρ hG.continuous (fun k => by fun_prop) (fun k s => by simp [ρ])
      (fun k => by simp [ρ, hbe]) hρbox hGout hGin,
      aux G' τ hG'.continuous (fun k => by fun_prop) (fun k s => by simp [τ])
        (fun k => by simp [τ, hbe]) hτbox hG'out fun k s hs => by
          simp only [hG'in k s hs, τ, neg_mul]⟩
    exact aux id slot continuous_id (fun k => continuous_const) (fun k s => by simp [slot])
      (fun k => ⟨rfl, rfl⟩) hslot (fun y _ => rfl) fun k s _ => rfl
  obtain ⟨dA, dAp, -⟩ := draw A D hAc hAp hA
  obtain ⟨dB, -, dBm⟩ := draw B E hBc hBp hB
  have hApc : ContDiff ℝ 1 Ap := (hG.of_le ENat.LEInfty.out).comp hAc
  have hBmc : ContDiff ℝ 1 Bm := (hG'.of_le ENat.LEInfty.out).comp hBc
  have hApp : Periodic Ap (2 * Real.pi) := fun t => congrArg G (hAp t)
  have hBmp : Periodic Bm (2 * Real.pi) := fun t => congrArg G' (hBp t)
  have u0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have nApB' : ∀ t u, Ap t ≠ B' u := dAp.ne hB' hAB hinj hρbox hzbox fun p q hpq s hs e =>
    (hlin q p hpq.symm 0 u0 s hs).2 (by simpa [ρ] using e.symm)
  have nApB : ∀ t u, Ap t ≠ B u := dAp.ne dB hAB hinj hρbox hslot fun p q hpq s _ e =>
    hpq (Fin.ext (by simpa [ρ, slot] using congrArg Complex.re e))
  have nA'Bm : ∀ t u, A' t ≠ Bm u := hA'.ne dBm hAB hinj hzbox hτbox fun p q hpq s hs e =>
    (hlin p q hpq 0 u0 s hs).1 (by simpa [τ] using e)
  have nApBm : ∀ t u, Ap t ≠ Bm u := dAp.ne dBm hAB hinj hρbox hτbox fun p q hpq s _ e =>
    hpq (Fin.ext (by simpa [ρ, τ] using congrArg Complex.re e))
  -- where a drawn curve meets the box
  have drawn : ∀ {A : ℝ → EuclideanSpace ℝ (Fin 3)} {D : BoxCrossing i n (2 * Real.pi) A}
      {Z : Fin n → ℝ → ℂ} {X : ℝ → EuclideanSpace ℝ (Fin 3)}, D.IsDrawn Z X →
      (∀ k, ∀ s ∈ Icc (0:ℝ) 1, boxPoint (Z k s) s ∈ Braid.braidBox n) →
      ∀ t, ∀ x ∈ Braid.braidBox n, Knot.coords3 (X t) = Knot.coords3 (i x) →
        ∃ s ∈ Icc (0:ℝ) 1, ∃ w ∈ {w | ∃ q : {k : Fin n // i (boxPoint k.val 0) ∈ range A},
          w = Z q.1 s}, x = boxPoint w s := by
    intro A D Z X hX hZ t x hx e
    have e' := Knot.coords3_injective e
    obtain ⟨q, s, hs, e''⟩ := hX.of_mem t ⟨x, hx, e'.symm⟩
    exact ⟨s, hs, Z q.1 s, ⟨q, rfl⟩, hinj hx (hZ q.1 s hs) (e'.symm.trans e'')⟩
  have apart : ∀ (p : {k : Fin n // i (boxPoint k.val 0) ∈ range A})
      (q : {k : Fin n // i (boxPoint k.val 0) ∈ range B}), p.1 ≠ q.1 := by
    rintro ⟨p, t, ht⟩ ⟨q, u, hu⟩ (rfl : p = q)
    exact hAB t u (ht.trans hu.symm)
  have convex_box : ∀ (z₀ z₁ : ℂ) (u s : ℝ), u ∈ Icc (0:ℝ) 1 →
      boxPoint z₀ s ∈ Braid.braidBox n → boxPoint z₁ s ∈ Braid.braidBox n →
      boxPoint ((1 - u : ℝ) * z₀ + (u : ℝ) * z₁) s ∈ Braid.braidBox n := by
    rintro z₀ z₁ u s ⟨hu0, hu1⟩ h₀ h₁
    simp only [Braid.braidBox, mem_ofPred_eq, boxPoint_zero, boxPoint_one, boxPoint_two,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im, zero_mul, sub_zero, add_zero] at h₀ h₁ ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₀
    obtain ⟨c1, c2, c3, c4, -, -⟩ := h₁
    have w := sub_nonneg.2 hu1
    refine ⟨?_, ?_, ?_, ?_, a5, a6⟩ <;>
      nlinarith [mul_le_mul_of_nonneg_left a1 w, mul_le_mul_of_nonneg_left a2 w,
        mul_le_mul_of_nonneg_left a3 w, mul_le_mul_of_nonneg_left a4 w,
        mul_le_mul_of_nonneg_left c1 hu0, mul_le_mul_of_nonneg_left c2 hu0,
        mul_le_mul_of_nonneg_left c3 hu0, mul_le_mul_of_nonneg_left c4 hu0]
  -- the first curve: from its strands to the raised segments, avoiding the strands of the second
  have step1 : Knot.linkingIntegral A' B' = Knot.linkingIntegral Ap B' := by
    refine linkingIntegral_eq_of_pieces D dAp hA' hApc hAc' hApp hAp' hBc' nApB' hAB' fun p => ?_
    have hsub : ∀ (X : ℝ → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 X →
        (∀ t u, X t ≠ B' u) → (∀ t u, X t ≠ Bm u) →
        pathPairing (2 * Real.pi) (D.piece X p) (fun t => Knot.coords3 (B' t)) -
          pathPairing (2 * Real.pi) (D.piece X p) (fun t => Knot.coords3 (Bm t)) =
        ∑ q, (arcPairing (D.piece X p) (E.piece B' q) -
          arcPairing (D.piece X p) (E.piece Bm q)) := fun X hX h1 h2 =>
      pathPairing_sub_eq_sum_arcPairing (t₀ := E.start) (a := E.a) (b := E.b) hT.le
        (D.contDiff_piece hX p) (Knot.coords3.contDiff.comp hBmc) (Knot.coords3.contDiff.comp hBc')
        (fun s => congrArg Knot.coords3 (hBmp s)) (fun s => congrArg Knot.coords3 (hBp' s))
        (fun v _ u e => h2 _ u (Knot.coords3_injective e))
        (fun v _ u e => h1 _ u (Knot.coords3_injective e)) E.le E.window E.disjoint
        fun t ht hq => ((hB'.eventuallyEq t ht hq).trans
          (dBm.eventuallyEq t ht hq).symm).fun_comp Knot.coords3
    have hcommon : pathPairing (2 * Real.pi) (D.piece A' p) (fun t => Knot.coords3 (Bm t)) =
        pathPairing (2 * Real.pi) (D.piece Ap p) (fun t => Knot.coords3 (Bm t)) := by
      refine pathPairing_piece_eq hic hinj D dAp hA' hApc hAc' hT.le
        (Knot.coords3.contDiff.comp hBmc) (fun s => congrArg Knot.coords3 (hBmp s))
        (drawn dBm hτbox) p (F := fun u s => (1 - u : ℝ) * z p.1 s + (u : ℝ) * ρ p.1 s)
        (by have := hz p.1; fun_prop) (fun s _ => by simp) (fun s _ => by simp)
        (fun u _ => ⟨?_, ?_⟩) (fun u hu s hs => convex_box _ _ u s hu (hzbox _ s hs) (hρbox _ s hs))
        fun u hu s hs => ?_
      · simp only [(hze p.1).1, ρ, hbe.1]
        push_cast
        ring
      · simp only [(hze p.1).2, ρ, hbe.2]
        push_cast
        ring
      · rintro ⟨q, e⟩
        exact (hlin p.1 q.1 (apart p q) u hu s hs).1 e
    have hpair : ∀ q, arcPairing (D.piece A' p) (E.piece B' q) -
        arcPairing (D.piece A' p) (E.piece Bm q) =
        arcPairing (D.piece Ap p) (E.piece B' q) - arcPairing (D.piece Ap p) (E.piece Bm q) := by
      intro q
      -- the closed curve made of the strand and, backwards, of the lowered segment
      let δ : ZMod 2 → ℝ → ℝ × ℝ × ℝ := fun r =>
        if r = 0 then E.piece B' q else fun v => E.piece Bm q (1 - v)
      have hδ : ∀ r, ContDiff ℝ 1 (δ r) := fun r => by
        by_cases hr : r = 0
        · simp only [δ, if_pos hr]
          exact E.contDiff_piece hBc' q
        · simp only [δ, if_neg hr]
          exact (E.contDiff_piece hBmc q).comp (contDiff_const.sub contDiff_id)
      have hj : ∀ r, δ r 1 = δ (r + 1) 0 := by
        intro r
        obtain rfl | rfl : r = 0 ∨ r = 1 := by revert r; decide
        · have e : Bm (E.b q) = B (E.b q) := dBm.right q
          simp [δ, BoxCrossing.piece, hB'.right q, e]
        · rw [show (1 : ZMod 2) + 1 = 0 by decide]
          have e : Bm (E.a q) = B (E.a q) := dBm.left q
          simp [δ, BoxCrossing.piece, hB'.left q, e]
      have hsum : ∀ (X : ℝ → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 X →
          (∀ t u, X t ≠ B' u) → (∀ t u, X t ≠ Bm u) →
          pathPairing 1 (D.piece X p) (chain δ) =
            arcPairing (D.piece X p) (E.piece B' q) - arcPairing (D.piece X p) (E.piece Bm q) := by
        intro X hX h1 h2
        rw [pathPairing_chain (D.contDiff_piece hX p) hδ hj fun r v _ w _ e => ?_]
        · rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
            Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [δ, if_true, if_neg (show (1 : ZMod 2) ≠ 0 by decide),
            arcPairing_comp_one_sub_right, ← sub_eq_add_neg]
        · by_cases hr : r = 0
          · simp only [δ, if_pos hr] at e
            exact h1 _ _ (Knot.coords3_injective e)
          · simp only [δ, if_neg hr] at e
            exact h2 _ _ (Knot.coords3_injective e)
      obtain ⟨F, hF, hF01, hFe, hFok⟩ := hdef p.1 q.1 (apart p q)
      rw [← hsum A' hAc' hAB' nA'Bm, ← hsum Ap hApc nApB' nApBm]
      refine pathPairing_piece_eq hic hinj D dAp hA' hApc hAc' zero_le_one
        (contDiff_chain (n := 1) hδ hj) (chain_periodic δ)
        (W := fun s => {z q.1 s, τ q.1 s}) (fun t x hx e => ?_) p hF (fun s hs => (hF01 s hs).1)
        (fun s hs => (hF01 s hs).2)
        (fun u hu => ⟨(hFe u hu).1.trans (hFe 0 u0).1.symm, (hFe u hu).2.trans (hFe 0 u0).2.symm⟩)
        (fun u hu s hs => boxPoint_mem_braidBox (hFok u hu s hs).1 hs) fun u hu s hs => ?_
      · obtain ⟨r, w, hw, ew⟩ := exists_chain_eq δ t
        by_cases hr : r = 0
        · obtain ⟨s, hs, e'⟩ := hB'.on_strand q _ (E.param_mem q hw)
          refine ⟨s, hs, z q.1 s, .inl rfl, hinj hx (hzbox _ s hs) (Knot.coords3_injective ?_)⟩
          rw [← e, ew, ← e']
          simp only [δ, if_pos hr, BoxCrossing.piece]
        · obtain ⟨s, hs, e'⟩ := dBm.on_strand q _
            (E.param_mem q (v := 1 - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩)
          refine ⟨s, hs, τ q.1 s, .inr rfl, hinj hx (hτbox _ s hs) (Knot.coords3_injective ?_)⟩
          rw [← e, ew, ← e']
          simp only [δ, if_neg hr, BoxCrossing.piece, Bm]
      · rintro (e | e)
        · exact (hFok u hu s hs).2.1 e
        · exact (hFok u hu s hs).2.2 e
    have e1 := hsub A' hAc' hAB' nA'Bm
    have e2 := hsub Ap hApc nApB' nApBm
    rw [Finset.sum_congr rfl fun q _ => hpair q] at e1
    linarith
  -- the second curve: from its strands to its segments, avoiding the raised segments
  have step2 : Knot.linkingIntegral Ap B' = Knot.linkingIntegral Ap B := by
    rw [Knot.linkingIntegral_symm hApc hBc' nApB', Knot.linkingIntegral_symm hApc hBc nApB]
    refine linkingIntegral_eq_of_pieces E dB hB' hBc hBc' hBp hBp' hApc
      (fun t u => (nApB u t).symm) (fun t u => (nApB' u t).symm) fun q => ?_
    refine pathPairing_piece_eq hic hinj E dB hB' hBc hBc' hT.le
      (Knot.coords3.contDiff.comp hApc) (fun s => congrArg Knot.coords3 (hApp s))
      (drawn dAp hρbox) q (F := fun u s => (1 - u : ℝ) * z q.1 s + (u : ℝ) * slot q.1 s)
      (by have := hz q.1; fun_prop) (fun s _ => by simp) (fun s _ => by simp)
      (fun u _ => ⟨?_, ?_⟩) (fun u hu s hs => convex_box _ _ u s hu (hzbox _ s hs) (hslot _ s hs))
      fun u hu s hs => ?_
    · simp only [(hze q.1).1, slot]
      push_cast
      ring
    · simp only [(hze q.1).2, slot]
      push_cast
      ring
    · rintro ⟨p, e⟩
      exact (hlin q.1 p.1 (apart p q).symm u hu s hs).2 e
  -- the first curve: from the raised segments back down
  have step3 : Knot.linkingIntegral Ap B = Knot.linkingIntegral A B := by
    refine linkingIntegral_eq_of_pieces D dA dAp hAc hApc hAp hApp hBc hAB nApB fun p => ?_
    refine pathPairing_piece_eq hic hinj D dA dAp hAc hApc hT.le
      (Knot.coords3.contDiff.comp hBc) (fun s => congrArg Knot.coords3 (hBp s))
      (drawn dB hslot) p (F := fun u s => (1 - u : ℝ) * ρ p.1 s + (u : ℝ) * slot p.1 s)
      (by fun_prop) (fun s _ => by simp) (fun s _ => by simp) (fun u _ => ⟨?_, ?_⟩)
      (fun u hu s hs => convex_box _ _ u s hu (hρbox _ s hs) (hslot _ s hs)) fun u hu s hs => ?_
    · simp only [ρ, slot, hbe.1]
      push_cast
      ring
    · simp only [ρ, slot, hbe.2]
      push_cast
      ring
    · rintro ⟨q, e⟩
      refine apart p q (Fin.ext ?_)
      have e' := congrArg Complex.re e
      simp [ρ, slot] at e'
      exact_mod_cast (by linarith : (p.1.val : ℝ) = q.1.val)
  rw [step1, step2, step3]

end Clasper
