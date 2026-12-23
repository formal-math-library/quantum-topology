/-
Links of vertices and edges in triangulated manifolds are connected.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.TwoCofaces
import Canon.Lemmas.TopManifold.PuncturedLogarithm

/-!
# Connected links in triangulated manifolds

Where the realisation of a complex is a manifold with boundary of dimension at least three, the
links of vertices and edges are connected.  A point does not separate its small neighbourhoods, and
if the simplices at an edge fell into two classes, a curve round a point `x` of the edge that runs
through one class and back through the other would have winding number one for a function without
zeros near `x`, except at `x`.

## Main result

* `DefectTQFT.StratifiedComplex.mem_iff_of_chart`
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c m : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {x : P.Space}
  {S : Set (Finset ℕ)} {t t' : Finset ℕ}

/-- Near the other points of its star a point does not change the class of a simplex. -/
theorem eventually_mem_iff (hS : ∀ t ∈ P.faces, ∀ t' ∈ P.faces, P.support x.1 ⊂ t → t ⊆ t' →
    (t ∈ S ↔ t' ∈ S)) {y : P.Space} (hy : P.support x.1 ⊂ P.support y.1) :
    ∀ᶠ z in 𝓝 y, P.support x.1 ⊂ P.support z.1 ∧ (P.support z.1 ∈ S ↔ P.support y.1 ∈ S) := by
  filter_upwards [eventually_support_subset y] with z hz
  exact ⟨hy.trans_subset hz, (hS _ y.2.2.2.1 _ z.2.2.2.1 hy hz).symm⟩

/-- A point does not separate its small neighbourhoods, so links of vertices are connected. -/
theorem mem_iff_of_isPreconnected {W : Set P.Space} (hW : W ∈ 𝓝 x) (hc : IsPreconnected (W \ {x}))
    (hx : (P.support x.1).card = 0 + 1) (hWx : ∀ y ∈ W, P.support x.1 ⊆ P.support y.1)
    (hS : ∀ t ∈ P.faces, ∀ t' ∈ P.faces, P.support x.1 ⊂ t → t ⊆ t' → (t ∈ S ↔ t' ∈ S))
    (ht : t ∈ P.faces) (ht' : t' ∈ P.faces) (hxt : P.support x.1 ⊂ t)
    (hxt' : P.support x.1 ⊂ t') : t ∈ S ↔ t' ∈ S := by
  have hss : ∀ y ∈ W \ {x}, P.support x.1 ⊂ P.support y.1 := fun y hy =>
    (hWx y hy.1).ssubset_of_ne fun h => hy.2
      (eq_of_simplexCoords_eq hx h.ge subset_rfl x.2.2.2.1 (Subsingleton.elim _ _))
  have hex : ∀ {t}, t ∈ P.faces → P.support x.1 ⊂ t → ∃ y ∈ W \ {x}, P.support y.1 = t :=
    fun {t} ht hxt => by
      obtain ⟨y, hy, hyW⟩ := ((frequently_support_eq ht hxt.subset).and_eventually hW).exists
      exact ⟨y, ⟨hyW, fun h => hxt.ne (by rw [← hy, mem_singleton_iff.1 h])⟩, hy⟩
  obtain ⟨y, hy, rfl⟩ := hex ht hxt
  obtain ⟨z, hz, rfl⟩ := hex ht' hxt'
  exact hc.induction₂ (fun y z => P.support y.1 ∈ S ↔ P.support z.1 ∈ S)
    (fun y hy => nhdsWithin_le_nhds ((eventually_mem_iff hS (hss y hy)).mono fun _ h => h.2.symm))
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hy hz

/-- A curve round a point of an edge that runs through one class of simplices and back through
another: it is the circle for the function `f`. -/
theorem mem_of_mem_of_hasLogOn {W : Set P.Space} (hW : W ∈ 𝓝 x)
    (hlog : ∀ f : P.Space → ℂ, ContinuousOn f (W \ {x}) → (∀ y ∈ W \ {x}, f y ≠ 0) →
      ContinuousLog.HasLogOn f (W \ {x})) {a b : ℕ} (hab : a ≠ b) (hx : P.support x.1 = {a, b})
    (hWx : ∀ y ∈ W, P.support x.1 ⊆ P.support y.1)
    (hS : ∀ t ∈ P.faces, ∀ t' ∈ P.faces, P.support x.1 ⊂ t → t ⊆ t' → (t ∈ S ↔ t' ∈ S))
    (ht : t ∈ P.faces) (ht' : t' ∈ P.faces) (hxt : P.support x.1 ⊂ t)
    (hxt' : P.support x.1 ⊂ t') (htS : t ∈ S) : t' ∈ S := by
  classical
  by_contra htS'
  have hcoord : ∀ v, Continuous fun y : P.Space => y.1 v := fun v =>
    (continuous_apply v).comp continuous_subtype_val
  have hxP := subset_vertexFinset x.2.2.2.1
  have hxab : x.1 a + x.1 b = 1 := by
    have := sum_eq_one P x hxP subset_rfl
    rwa [hx, Finset.sum_pair hab] at this
  -- the distance from the edge, with the sign of the class
  let g : P.Space → ℝ := fun y => (if P.support y.1 ∈ S then 1 else -1) * (1 - y.1 a - y.1 b)
  have hgabs : ∀ y, |g y| = |1 - y.1 a - y.1 b| := fun y => by
    rw [abs_mul, show |(if P.support y.1 ∈ S then 1 else -1 : ℝ)| = 1 by split_ifs <;> simp,
      one_mul]
  have hgc : ContinuousOn g W := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    have hm : Continuous fun y : P.Space => 1 - y.1 a - y.1 b :=
      (continuous_const.sub (hcoord a)).sub (hcoord b)
    by_cases h : P.support x.1 = P.support y.1
    · have hy0 : 1 - y.1 a - y.1 b = 0 := by
        have := sum_eq_one P y (h ▸ hxP) subset_rfl
        rw [← h, hx, Finset.sum_pair hab] at this
        linarith
      have h0 : g y = 0 := abs_eq_zero.1 (by rw [hgabs, hy0, abs_zero])
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (fun z => (hgabs z).le) ?_
      simpa [hy0] using (hm.continuousAt (x := y)).abs.tendsto
    · refine ContinuousAt.congr (f := fun z => (if P.support y.1 ∈ S then 1 else -1) *
        (1 - z.1 a - z.1 b)) (continuousAt_const.mul hm.continuousAt) ?_
      filter_upwards [eventually_mem_iff hS ((hWx y hy).ssubset_of_ne h)] with z hz
      simp only [g, hz.2]
  let f : P.Space → ℂ := fun y => (y.1 a * x.1 b - y.1 b * x.1 a : ℝ) + (g y : ℝ) * Complex.I
  have hfc : ContinuousOn f (W \ {x}) := by
    refine ContinuousOn.mono (s := W) ?_ sdiff_subset
    refine ContinuousOn.add (Complex.continuous_ofReal.comp (((hcoord a).mul continuous_const).sub
      ((hcoord b).mul continuous_const))).continuousOn ?_
    exact (Complex.continuous_ofReal.comp_continuousOn hgc).mul continuousOn_const
  have hf0 : ∀ y ∈ W \ {x}, f y ≠ 0 := fun y hy h => hy.2 (by
    have h1 : y.1 a * x.1 b - y.1 b * x.1 a = 0 := by simpa [f] using congrArg Complex.re h
    have h2 : g y = 0 := by simpa [f] using congrArg Complex.im h
    have h3 : 1 - y.1 a - y.1 b = 0 := abs_eq_zero.1 (by rw [← hgabs, h2, abs_zero])
    have h4 := Finset.sum_sdiff (f := y.1) (hx ▸ hWx y hy.1)
    rw [sum_eq_one P y (subset_vertexFinset y.2.2.2.1) subset_rfl, Finset.sum_pair hab] at h4
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => y.2.1 v).1
      (show ∑ v ∈ P.support y.1 \ {a, b}, y.1 v = 0 by linarith)
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ ({a, b} : Finset ℕ)
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · linear_combination (-y.1 v) * hxab + h1 - x.1 v * h3
      · rw [Finset.mem_singleton.1 hv]
        linear_combination (-y.1 b) * hxab - h1 - x.1 b * h3
    · rw [eq_zero_of_support_subset x hx.subset hv]
      by_contra h6
      exact h6 (h5 v (Finset.mem_sdiff.2 ⟨(ne_zero_iff_mem_support y v).1 h6, hv⟩)))
  obtain ⟨φ, hφ, hφf⟩ := hlog f hfc hf0
  obtain ⟨w, hw, hwx⟩ := Finset.exists_of_ssubset hxt
  obtain ⟨w', hw', hwx'⟩ := Finset.exists_of_ssubset hxt'
  have hface : ∀ {t w}, t ∈ P.faces → P.support x.1 ⊂ t → w ∈ t → w ∉ P.support x.1 →
      insert w (P.support x.1) ∈ P.faces ∧ (insert w (P.support x.1) ∈ S ↔ t ∈ S) :=
    fun {t w} ht hxt hw hwx => by
      have hsub := Finset.insert_subset hw hxt.subset
      have hF : insert w (P.support x.1) ∈ P.faces :=
        P.isSome_of_subset ht hsub (Finset.insert_nonempty _ _)
      exact ⟨hF, hS _ hF t ht (Finset.ssubset_insert hwx) hsub⟩
  obtain ⟨hF, hFS⟩ := hface ht hxt hw hwx
  obtain ⟨hF', hFS'⟩ := hface ht' hxt' hw' hwx'
  -- the curve
  let q : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ := fun r s c u => (1 - r * s) • x.1 +
    (r * c) • (Pi.single a 1 - Pi.single b 1) + (r * s) • Pi.single u 1
  let γ : ℝ × ℝ → ℕ → ℝ := fun p => (1 - p.1 * |Real.sin p.2|) • x.1 +
    (p.1 * Real.cos p.2) • (Pi.single a 1 - Pi.single b 1) +
      (p.1 * max (Real.sin p.2) 0) • Pi.single w 1 + (p.1 * max (-Real.sin p.2) 0) • Pi.single w' 1
  have ha : a ∈ P.support x.1 := hx ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ P.support x.1 := hx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hqa : ∀ r s c u, u ∉ P.support x.1 → q r s c u a = (1 - r * s) * x.1 a + r * c :=
    fun r s c u hu => by simp [q, hab, show a ≠ u from fun h => hu (h ▸ ha)]
  have hqb : ∀ r s c u, u ∉ P.support x.1 → q r s c u b = (1 - r * s) * x.1 b - r * c :=
    fun r s c u hu => by
      simp [q, hab.symm, show b ≠ u from fun h => hu (h ▸ hb)]
      ring
  have hqu : ∀ r s c u, u ∉ P.support x.1 → q r s c u u = r * s := fun r s c u hu => by
    simp [q, show u ≠ a from fun h => hu (h ▸ ha), show u ≠ b from fun h => hu (h ▸ hb),
      eq_zero_of_support_subset x subset_rfl hu]
  have hqv : ∀ r s c u, ∀ v ∉ insert u (P.support x.1), q r s c u v = 0 := fun r s c u v hv => by
    rw [Finset.mem_insert, not_or] at hv
    simp [q, show v ≠ a from fun h => hv.2 (h ▸ ha), show v ≠ b from fun h => hv.2 (h ▸ hb), hv.1,
      eq_zero_of_support_subset x subset_rfl hv.2]
  have hqP : ∀ {r s c u}, 0 ≤ s → s ≤ 1 → |c| ≤ 1 → 0 ≤ r → 2 * r ≤ x.1 a → 2 * r ≤ x.1 b →
      u ∉ P.support x.1 → insert u (P.support x.1) ∈ P.faces → q r s c u ∈ P.points := by
    intro r s c u hs hs1 hc hr hra hrb hu hF
    have hrs : r * s ≤ r := by nlinarith
    have hc' := abs_le.1 hc
    have hrc : r * c ≤ r ∧ -r ≤ r * c := ⟨by nlinarith, by nlinarith⟩
    have h0 := x.2.1
    refine mem_points_of_mem_faces hF (fun v => ?_) (hqv r s c u) ?_
    · by_cases hv : v ∈ insert u (P.support x.1)
      · rw [hx, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · rw [hqu _ _ _ _ hu]
          positivity
        · rw [hqa _ _ _ _ hu]
          nlinarith [h0 v, h0 b]
        · rw [hqb _ _ _ _ hu]
          nlinarith [h0 v, h0 a]
      · exact (hqv r s c u v hv).ge
    · rw [Finset.sum_insert hu, hx, Finset.sum_pair hab, hqu _ _ _ _ hu, hqa _ _ _ _ hu,
        hqb _ _ _ _ hu]
      linear_combination (1 - r * s) * hxab
  have hval : ∀ {y : P.Space} {r s c u}, y ∈ W → y.1 = q r s c u → u ∉ P.support x.1 →
      f y = (r * c : ℝ) +
        ((if insert u (P.support x.1) ∈ S then 1 else -1) * (r * s) : ℝ) * Complex.I := by
    intro y r s c u hyW hy hu
    have h1 : y.1 a * x.1 b - y.1 b * x.1 a = r * c := by
      rw [hy, hqa _ _ _ _ hu, hqb _ _ _ _ hu]
      linear_combination (r * c) * hxab
    have h2 : 1 - y.1 a - y.1 b = r * s := by
      rw [hy, hqa _ _ _ _ hu, hqb _ _ _ _ hu]
      linear_combination -(1 - r * s) * hxab
    simp only [f, g, h1, h2]
    by_cases hrs : r * s = 0
    · simp [hrs]
    rw [show P.support y.1 = insert u (P.support x.1) from subset_antisymm (fun v hv => by
      by_contra h3
      exact (ne_zero_iff_mem_support y v).2 hv (hy ▸ hqv r s c u v h3))
      (Finset.insert_subset ((ne_zero_iff_mem_support y u).1 (by rwa [hy, hqu _ _ _ _ hu]))
        (hWx y hyW))]
  have hγ : Continuous γ := by fun_prop
  have hγ0 : ∀ θ, γ (0, θ) = x.1 := fun θ => by simp [γ]
  have hγq : ∀ r θ, (0 ≤ Real.sin θ → γ (r, θ) = q r (Real.sin θ) (Real.cos θ) w) ∧
      (Real.sin θ ≤ 0 → γ (r, θ) = q r (-Real.sin θ) (Real.cos θ) w') := fun r θ =>
    ⟨fun h => by simp [γ, q, abs_of_nonneg h, h], fun h => by simp [γ, q, abs_of_nonpos h, h]⟩
  obtain ⟨O, hO, hOW⟩ := mem_nhds_subtype _ _ _ |>.1 hW
  have hxa : 0 < x.1 a := (x.2.1 a).lt_of_ne' ((ne_zero_iff_mem_support x a).2 ha)
  have hxb : 0 < x.1 b := (x.2.1 b).lt_of_ne' ((ne_zero_iff_mem_support x b).2 hb)
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (K := Icc 0 (2 * Real.pi)) (P := fun r θ => γ (r, θ) ∈ O) fun θ _ =>
      hγ.continuousAt.eventually (by rwa [hγ0])
  obtain ⟨r, ⟨hrO, hra, hrb⟩, hr⟩ := (((hev.and ((gt_mem_nhds (half_pos hxa)).and
    (gt_mem_nhds (half_pos hxb)))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hmem : ∀ θ, γ (r, θ) ∈ P.points := fun θ => by
    rcases le_total 0 (Real.sin θ) with h | h
    · rw [(hγq r θ).1 h]
      exact hqP h (Real.sin_le_one θ) (Real.abs_cos_le_one θ) (le_of_lt hr) (by linarith)
        (by linarith) hwx hF
    · rw [(hγq r θ).2 h]
      exact hqP (by linarith) (by linarith [Real.neg_one_le_sin θ]) (Real.abs_cos_le_one θ)
        (le_of_lt hr) (by linarith) (by linarith) hwx' hF'
  let y : ℝ → P.Space := fun θ => ⟨γ (r, θ), hmem θ⟩
  have hyW : ∀ θ ∈ Icc 0 (2 * Real.pi), y θ ∈ W := fun θ hθ => hOW (hrO θ hθ)
  have hfy : ∀ θ ∈ Icc 0 (2 * Real.pi), f (y θ) = Complex.exp (Real.log r + θ * Complex.I) := by
    intro θ hθ
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases le_total 0 (Real.sin θ) with h | h
    · rw [hval (hyW θ hθ) ((hγq r θ).1 h) hwx, if_pos (hFS.2 htS)]
      push_cast
      ring
    · rw [hval (hyW θ hθ) ((hγq r θ).2 h) hwx', if_neg (fun h' => htS' (hFS'.1 h'))]
      push_cast
      ring
  have hyx : ∀ θ ∈ Icc 0 (2 * Real.pi), y θ ∈ W \ {x} := fun θ hθ => ⟨hyW θ hθ, fun h => by
    have h1 := hfy θ hθ
    have h2 : g x = 0 := abs_eq_zero.1 (by rw [hgabs, abs_eq_zero]; linarith)
    rw [mem_singleton_iff.1 h, show f x = 0 by simp [f, h2, mul_comm]] at h1
    exact Complex.exp_ne_zero _ h1.symm⟩
  obtain ⟨k, hk⟩ := ContinuousLog.exists_int_of_exp_eq isPreconnected_Icc
    (φ := fun θ => φ (y θ)) (ψ := fun θ => Real.log r + θ * Complex.I)
    (hφ.comp ((hγ.comp (continuous_const.prodMk continuous_id)).subtype_mk _).continuousOn hyx)
    (by fun_prop) (fun θ hθ => by rw [← hφf _ (hyx θ hθ), hfy θ hθ])
    (left_mem_Icc.2 Real.two_pi_pos.le)
  have h0 := hk 0 (left_mem_Icc.2 Real.two_pi_pos.le)
  have h1 := hk _ (right_mem_Icc.2 Real.two_pi_pos.le)
  rw [show y (2 * Real.pi) = y 0 from Subtype.ext (by simp [y, γ]), h0] at h1
  have h2 := congrArg Complex.im h1
  simp at h2

/-- **Connected links.**  Where the realisation of a complex is a manifold with boundary of
dimension at least three, the simplices that properly contain a given vertex or edge do not fall
into two classes closed under faces and cofaces. -/
theorem mem_iff_of_chart [NeZero m] (hm : 3 ≤ m)
    (Φ : OpenPartialHomeomorph P.Space (EuclideanHalfSpace m)) (hx : x ∈ Φ.source)
    (hc : (P.support x.1).card ≤ 2)
    (hS : ∀ t ∈ P.faces, ∀ t' ∈ P.faces, P.support x.1 ⊂ t → t ⊆ t' → (t ∈ S ↔ t' ∈ S))
    (ht : t ∈ P.faces) (ht' : t' ∈ P.faces) (hxt : P.support x.1 ⊂ t)
    (hxt' : P.support x.1 ⊂ t') : t ∈ S ↔ t' ∈ S := by
  obtain ⟨W, hWx, hW, hWc, hlog⟩ :=
    TopManifold.exists_nhds_hasLogOn_diff_singleton hm Φ hx (eventually_support_subset x)
  have h0 := (nonempty_of_mem_faces x.2.2.2.1).card_pos
  obtain h1 | h1 : (P.support x.1).card = 0 + 1 ∨ (P.support x.1).card = 2 := by omega
  · exact mem_iff_of_isPreconnected hW hWc h1 hWx hS ht ht' hxt hxt'
  · obtain ⟨a, b, hab, hx⟩ := Finset.card_eq_two.1 h1
    exact ⟨mem_of_mem_of_hasLogOn hW hlog hab hx hWx hS ht ht' hxt hxt',
      mem_of_mem_of_hasLogOn hW hlog hab hx hWx hS ht' ht hxt' hxt⟩

end DefectTQFT.StratifiedComplex
