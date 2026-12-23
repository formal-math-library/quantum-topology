/-
The sweep at a node of a graph clasper: the inner parallel of a component of the framed link at
a node is freely homotopic, in the complement of the components at the leaves, to a meridian of
the other component of its edge.
-/
import Canon.Lemmas.Clasper.ClaspSweep
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Knot.LinkFilling

/-!
# Sweeping the parallel of a node component onto a meridian of its partner

Let `x = (v, k)` be a place at a node of a graph clasper with an atlas of star charts, and let
the solid tori of a tube around a link be those of the framed link of the clasper.  In the chart
of the node, the inner parallel of the solid torus at `x` bounds a disc which the core of the
other solid torus of the edge at `x` crosses once, and which meets no core at a leaf besides.
The sweep `Clasper.claspSweep` of the standard model therefore gives a free homotopy from this
parallel to a meridian of the other solid torus, run in one of its two directions, in the
complement of any set of components at leaves.
-/

open scoped Manifold ContDiff

namespace Clasper

/-! ### The sweep of the clasp in the standard model -/

/-- The heights of the sweep of the clasp are at most `3/10` in absolute value. -/
theorem abs_claspSweep_fst_le {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = 1) :
    |(claspSweep (τ, z)).1| ≤ 3 / 10 := by
  obtain ⟨h0, h1⟩ := hτ
  have hun : ‖Complex.exp ((Real.pi * τ : ℝ) * Complex.I) * z‖ = 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hz, one_mul]
  show |(claspLoop (max 0 (1 - 2 * τ)) (τ / 20) (21 / 5 - 6 * τ / 5) (39 / 20 - 19 * τ / 10)
    (39 / 20 * (1 - τ)) (Complex.exp ((Real.pi * τ : ℝ) * Complex.I) * z)).1| ≤ 3 / 10
  rw [(claspLoop_coords _ _ _ _ _ _).1]
  generalize Complex.exp ((Real.pi * τ : ℝ) * Complex.I) * z = u at hun
  have h3 : |(u ^ 3).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (by rw [norm_pow, hun, one_pow])
  have h4 : |u.im| ≤ 1 := (Complex.abs_im_le_norm _).trans hun.le
  have ha0 : 0 ≤ max 0 (1 - 2 * τ) := le_max_left _ _
  have ha1 : max 0 (1 - 2 * τ) ≤ 1 := max_le zero_le_one (by linarith)
  have k1 : |max 0 (1 - 2 * τ) * (u ^ 3).im| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_one₀ ha1 (abs_nonneg _) h3
  have k2 : |τ / 20 * u.im| ≤ 1 / 20 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg u.im]
  rw [abs_le] at k1 k2 ⊢
  constructor <;> linarith

/-- A symmetry of the band carries the distance from the point `21/5` to the distance from the
point `1`. -/
theorem norm_stdFlip_snd_sub_one (b : Bool) (p : ℝ × ℂ) :
    ‖(stdFlip b p).2 - 1‖ = ‖p.2 - 21 / 5‖ := by
  cases b
  · have h : (stdFlip false p).2 - 1 = -(p.2 - 21 / 5) := by
      rw [stdFlip_false]
      ring
    rw [h, norm_neg]
  · have h : (stdFlip true p).2 - 1 = -(starRingEnd ℂ) (p.2 - 21 / 5) := by
      have h5 : (starRingEnd ℂ) (21 / 5 : ℂ) = 21 / 5 := by
        rw [map_div₀, Complex.conj_ofNat, Complex.conj_ofNat]
      simp only [stdFlip, if_true, map_sub, h5]
      ring
    rw [h, norm_neg, RCLike.norm_conj]

/-- A point of height less than `1` in the closed cylinder of radius `39/20` about the vertical
line over `21/5` is carried by a symmetry of the band and the rotation to a slot into the chart
domain of a node. -/
theorem slotRot_stdFlip_mem_nodeDomain {p : ℝ × ℂ} (hp : ‖p.2 - 21 / 5‖ ≤ 39 / 20)
    (hh : |p.1| < 1) (k : Fin 3) (b : Bool) : slotRot k (stdFlip b p) ∈ nodeDomain := by
  left
  have h1 : |(stdFlip b p).1| < 1 := by cases b <;> simpa [stdFlip] using hh
  have h2 := norm_stdFlip_snd_sub_one b p
  refine ⟨h1, ?_⟩
  show ‖slotDir k * (stdFlip b p).2‖ < 3
  rw [norm_mul, norm_slotDir, one_mul]
  calc ‖(stdFlip b p).2‖ = ‖(stdFlip b p).2 - 1 + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖(stdFlip b p).2 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ < 3 := by
      rw [norm_one, h2]
      linarith

/-- The sweep of the clasp, run backwards and turned over by the half turn of the band about
its horizontal axis, starts with the inner parallel `t ↦ stdTube (t, -1)` of the standard solid
torus. -/
theorem stdFlip_true_claspSweep_zero_conj {z : ℂ} (hz : ‖z‖ = 1) :
    stdFlip true (claspSweep (0, (starRingEnd ℂ) z)) = stdTube (z.arg, -1) := by
  have h1 : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  have h3 : ((starRingEnd ℂ) z ^ 3).im = -(z ^ 3).im := by rw [← map_pow, Complex.conj_im]
  unfold claspSweep claspLoop stdTube stdFlip
  simp only [mul_zero, sub_zero, max_eq_right zero_le_one]
  rw [h1, sin_three_mul_arg hz]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [h3]
    ring
  · simp [Complex.conj_ofNat]
    ring
  · simp [Complex.conj_ofNat]
    exact Or.inl (by norm_num)

/-- The image under a symmetry of the band of a meridian disc of the standard solid torus lies
in the box on which the charts at the two ends of an edge overlap. -/
theorem stdFlip_stdTube_zero_mem_stdOverlap (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    stdFlip b (stdTube (0, w)) ∈ stdOverlap := by
  obtain ⟨a1, a2, a3⟩ := stdTube_coords 0 w
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_div, neg_zero, zero_sub, mul_one]
    at a1 a2 a3
  have f1 : |(stdFlip b (stdTube (0, w))).1| = |(stdTube (0, w)).1| := by
    cases b <;> simp [stdFlip]
  have f2 : (stdFlip b (stdTube (0, w))).2.re = 26 / 5 - (stdTube (0, w)).2.re := by
    cases b <;> simp [stdFlip]
  have f3 : |(stdFlip b (stdTube (0, w))).2.im| = |(stdTube (0, w)).2.im| := by
    cases b <;> simp [stdFlip]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f1, a1, abs_lt]
    constructor <;> linarith
  · rw [f2, a2]
    linarith
  · rw [f2, a2]
    linarith
  · rw [f3, a3]
    norm_num

/-- The symmetries of the band are continuous. -/
theorem continuous_stdFlip (b : Bool) : Continuous (stdFlip b) := by
  cases b
  · exact (continuous_fst.prodMk (continuous_const.sub continuous_snd)).congr fun p =>
      (stdFlip_false p).symm
  · exact continuous_fst.neg.prodMk
      (continuous_const.sub (Complex.continuous_conj.comp continuous_snd))

/-- A family of closed curves in an open subset, continuous on a set that contains `[0, 1]`
times the unit circle, gives two closed curves there, its two ends, and a free homotopy between
them. -/
theorem exists_homotopic_of_continuousOn {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} {F : ℝ × ℂ → X} {D : Set (ℝ × ℂ)} (hF : ContinuousOn F D)
    (hD : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : Circle, (τ, (z : ℂ)) ∈ D)
    (hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : Circle, F (τ, z) ∈ U) :
    ∃ lam mu : C(Circle, U), (∀ z : Circle, (lam z : X) = F (0, z)) ∧
      (∀ z : Circle, (mu z : X) = F (1, z)) ∧ lam.Homotopic mu := by
  have hc : Continuous fun p : unitInterval × Circle =>
      (⟨F ((p.1 : ℝ), (p.2 : ℂ)), hmem _ p.1.2 p.2⟩ : U) :=
    Continuous.subtype_mk
      (hF.comp_continuous (by fun_prop) fun p : unitInterval × Circle => hD _ p.1.2 p.2) _
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨fun z => ⟨F (0, z), hmem 0 h0 z⟩,
      Continuous.subtype_mk (hF.comp_continuous (by fun_prop) fun z => hD 0 h0 z) _⟩,
    ⟨fun z => ⟨F (1, z), hmem 1 h1 z⟩,
      Continuous.subtype_mk (hF.comp_continuous (by fun_prop) fun z => hD 1 h1 z) _⟩,
    fun _ => rfl, fun _ => rfl, ?_⟩
  exact ⟨{ toContinuousMap := ⟨_, hc⟩
           map_zero_left := fun z => Subtype.ext (by simp)
           map_one_left := fun z => Subtype.ext (by simp) }⟩

/-! ### The sweep in the chart of a node -/

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

omit [T2Space M] in
/-- In the chart of a node, the image under the symmetry of the band at a slot of a point of
the chamber of the clasp is not on the core of a solid torus at a leaf. -/
theorem IsAtlas.chart_slotRot_stdFlip_ne_chart_stdTube
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn) (k : Fin 3)
    {p : ℝ × ℂ} (hp : p ∈ claspChamber) (hh : |p.1| < 1) (l : Fin nl) (t : ℝ) :
    χ (Sum.inr (Sum.inr v))
        (slotRot k (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) p)) ≠
      χ (Sum.inl l) (stdTube (t, 0)) := by
  intro heq
  have hmem : slotRot k (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) p) ∈
      chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn) :=
    slotRot_stdFlip_mem_nodeDomain hp.1 hh k _
  have hmem' : stdTube (t, 0) ∈ chartDomain (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn) :=
    (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hmem hmem').1 heq with
    ⟨hc, -⟩ | ⟨x, y, -, -, hx, hy, q, hq, e1, e2⟩
  · exact absurd hc (by simp)
  · rcases y with l' | d' | ⟨v', k'⟩
    · rcases x with l'' | d'' | ⟨v'', k''⟩
      · exact absurd hx (by simp [endConstituent])
      · exact absurd hx (by simp [endConstituent])
      · obtain rfl : v'' = v := by simpa [endConstituent] using hx
        have hk : k'' = k := by
          by_contra hne
          have h2 : slotDir k'' * q.2 = slotDir k * (((1 : ℝ) : ℂ) +
              ((stdFlip (twist (ends (Sum.inr (Sum.inr (v'', k)))).1) p).2 - 1)) := by
            rw [Complex.ofReal_one, add_sub_cancel]
            exact (congrArg Prod.snd e1).symm
          have h3 := re_le_of_slotDir_mul_eq hne h2
          rw [norm_stdFlip_snd_sub_one] at h3
          linarith [hq.2.1, hp.1]
        subst hk
        have hqp : q = stdFlip (twist (ends (Sum.inr (Sum.inr (v'', k'')))).1) p :=
          (slotRot_injective k'' e1).symm
        rw [hqp, stdFlip_stdFlip] at e2
        exact hp.2 t (by simpa [endSlot, slotRot_zero_apply] using e2.symm)
    · exact absurd hy (by simp [endConstituent])
    · exact absurd hy (by simp [endConstituent])

omit [T2Space M] in
/-- In the chart of a node, the meridian disc of the solid torus at the other end of the edge at
a place of the node is the image under the symmetry of the band of the meridian disc of the
standard solid torus. -/
theorem IsAtlas.tube_apply_symm_not_eq_chart
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c : ℕ}
    {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
    (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
      ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (v : Fin nn) (k : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    T (e.symm ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2)) (0, w) =
      χ (Sum.inr (Sum.inr v))
        (slotRot k (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) (stdTube (0, w)))) := by
  set x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 := Sum.inr (Sum.inr (v, k)) with hx
  set y := ends.symm ((ends x).1, !(ends x).2) with hy
  have hy' : ends y = ((ends x).1, !(ends x).2) := ends.apply_symm_apply _
  have hxy : x ≠ y := by
    intro hxy
    have h2 := congrArg Prod.snd (congrArg ends hxy)
    rw [hy'] at h2
    simp at h2
  have hq := stdFlip_stdTube_zero_mem_stdOverlap (twist (ends x).1) hw
  have hs : stdFlip (twist (ends x).1) (stdTube (0, w)) ∈ stdStrip :=
    ⟨hq.1, by linarith [hq.2.1], hq.2.2.1, hq.2.2.2⟩
  have hmem : slotRot k (stdFlip (twist (ends x).1) (stdTube (0, w))) ∈
      chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn) :=
    Or.inr (Set.mem_iUnion.2 ⟨k, Set.mem_image_of_mem _ hs⟩)
  have hmem' : slotRot (endSlot y) (stdTube (0, w)) ∈ chartDomain (endConstituent y) :=
    slotRot_stdTube_mem_chartDomain_of_norm_le_two y 0 (hw.trans one_le_two)
  rw [hT _ y 0 w (by rw [Equiv.apply_symm_apply, hy']) hw]
  refine ((h.2.2.2.2.2.2.1 _ _ _ _ hmem hmem').2
    (Or.inr ⟨x, y, hxy, ?_, rfl, rfl, _, hq, rfl, ?_⟩)).symm
  · rw [hy']
  · rw [stdFlip_stdFlip]

/-- The image in the chart of a node of the sweep of the clasp at a slot, seen through the
symmetry of the band and with the closed curves reparametrised by `ι`, is a free homotopy between
its two ends in the complement of any set of components at leaves. -/
theorem IsAtlas.exists_homotopic_claspSweep
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c : ℕ}
    {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
    (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
      ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (v : Fin nn) (k : Fin 3) (S : Finset (Fin c))
    (hS : ∀ j ∈ S, ∃ l : Fin nl, e j = ends (Sum.inl l)) {ι : ℂ → ℂ} (hι : Continuous ι)
    (hι1 : ∀ z : Circle, ‖ι z‖ = 1) :
    ∃ lam mu : C(Circle, L.complementOf S),
      (∀ z : Circle, (lam z : M) = χ (Sum.inr (Sum.inr v)) (slotRot k
        (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) (claspSweep (0, ι z))))) ∧
      (∀ z : Circle, (mu z : M) = χ (Sum.inr (Sum.inr v)) (slotRot k
        (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) (claspSweep (1, ι z))))) ∧
      lam.Homotopic mu := by
  have hinner : Continuous fun q : ℝ × ℂ => slotRot k
      (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) (claspSweep (q.1, ι q.2))) :=
    (contDiff_slotRot k).continuous.comp ((continuous_stdFlip _).comp
      (continuous_claspSweep.comp (continuous_fst.prodMk (hι.comp continuous_snd))))
  have hF : ContinuousOn (fun q : ℝ × ℂ => χ (Sum.inr (Sum.inr v)) (slotRot k
      (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) (claspSweep (q.1, ι q.2)))))
      ((fun q : ℝ × ℂ => slotRot k (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1)
        (claspSweep (q.1, ι q.2)))) ⁻¹' nodeDomain) :=
    (h.1 (Sum.inr (Sum.inr v))).continuousOn.comp hinner.continuousOn fun q hq => hq
  have hlt : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : Circle, |(claspSweep (τ, ι z)).1| < 1 :=
    fun τ hτ z => lt_of_le_of_lt (abs_claspSweep_fst_le hτ (hι1 z)) (by norm_num)
  refine exists_homotopic_of_continuousOn hF (fun τ hτ z => ?_) (fun τ hτ z => ?_)
  · exact slotRot_stdFlip_mem_nodeDomain (claspSweep_mem_claspChamber hτ (hι1 z)).1
      (hlt τ hτ z) k _
  · rw [Knot.Link.mem_complementOf]
    intro j hj t heq
    obtain ⟨l, hl⟩ := hS j hj
    rw [← T.core j t, hT j (Sum.inl l) t 0 hl (by simp)] at heq
    refine h.chart_slotRot_stdFlip_ne_chart_stdTube v k
      (claspSweep_mem_claspChamber hτ (hι1 z)) (hlt τ hτ z) l t ?_
    rw [← slotRot_zero_apply (stdTube (t, 0))]
    exact heq.symm

/-- **The sweep at a node.**  Let the solid tori `T j` of a tube around a link be those of the
framed link of a graph clasper with an atlas of star charts, the solid torus `T j` lying at the
place `x` with `e j = ends x`, and let `S` be a set of components at leaves.  Then in the
complement of the components in `S` the inner parallel `z ↦ T j (arg z, -1)` of the component
at a place `(v, k)` of a node is freely homotopic to the meridian `z ↦ T j' (0, z)` of the
component at the other end of the same edge, or to this meridian run backwards. -/
theorem IsAtlas.exists_homotopic_parallel_meridian
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c : ℕ}
    {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
    (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
      ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (v : Fin nn) (k : Fin 3) (S : Finset (Fin c))
    (hS : ∀ j ∈ S, ∃ l : Fin nl, e j = ends (Sum.inl l)) :
    ∃ lam mu : C(Circle, L.complementOf S),
      (∀ z : Circle, (lam z : M) =
        T (e.symm (ends (Sum.inr (Sum.inr (v, k))))) ((z : ℂ).arg, -1)) ∧
      ((∀ z : Circle, (mu z : M) =
          T (e.symm ((ends (Sum.inr (Sum.inr (v, k)))).1,
            !(ends (Sum.inr (Sum.inr (v, k)))).2)) (0, z)) ∨
        ∀ z : Circle, (mu z : M) =
          T (e.symm ((ends (Sum.inr (Sum.inr (v, k)))).1,
            !(ends (Sum.inr (Sum.inr (v, k)))).2)) (0, (z⁻¹ : Circle))) ∧
      lam.Homotopic mu := by
  have hTx : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → T (e.symm (ends (Sum.inr (Sum.inr (v, k))))) (t, w) =
      χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, w))) := fun t w hw =>
    hT _ (Sum.inr (Sum.inr (v, k))) t w (e.apply_symm_apply _) hw
  cases hb : twist (ends (Sum.inr (Sum.inr (v, k)))).1
  · obtain ⟨lam, mu, hlam, hmu, hhom⟩ := h.exists_homotopic_claspSweep T e hT v k S hS
      continuous_id fun z => Circle.norm_coe z
    rw [hb] at hlam hmu
    refine ⟨lam, mu, fun z => ?_, Or.inr fun z => ?_, hhom⟩
    · rw [hlam, id, claspSweep_zero (Circle.norm_coe z), stdFlip_false_involutive,
        hTx _ _ (by simp)]
    · rw [hmu, id, claspSweep_one (Circle.norm_coe z),
        h.tube_apply_symm_not_eq_chart T e hT v k (Circle.norm_coe z⁻¹).le, hb, Circle.coe_inv]
  · have hn : ∀ z : Circle, ‖(starRingEnd ℂ) (z : ℂ)‖ = 1 := fun z =>
      (RCLike.norm_conj _).trans (Circle.norm_coe z)
    obtain ⟨lam, mu, hlam, hmu, hhom⟩ := h.exists_homotopic_claspSweep T e hT v k S hS
      Complex.continuous_conj hn
    rw [hb] at hlam hmu
    refine ⟨lam, mu, fun z => ?_, Or.inl fun z => ?_, hhom⟩
    · rw [hlam, stdFlip_true_claspSweep_zero_conj (Circle.norm_coe z), hTx _ _ (by simp)]
    · rw [hmu, claspSweep_one (hn z), ← Complex.inv_eq_conj (Circle.norm_coe z), inv_inv,
        h.tube_apply_symm_not_eq_chart T e hT v k (Circle.norm_coe z).le, hb]

end Clasper
