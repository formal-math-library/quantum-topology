/-
Gaps across the parabolic annuli make no monogon.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression

/-!
# No monogon when the gaps cross the annuli

The gaps beside a disc of a disc system lie in the parabolic locus.  In a pared manifold a gap
whose ends are on the two circles of one annulus is not homotopic, keeping its ends, into `P`, as
the homotopy would be a disc that meets the annulus in one arc across it.  So a system whose
discs have two edges or more and whose gaps cross the annuli has no monogon.

## Main results

* `SkeinStructure.Guts.exists_disc_of_homotopic`
* `SkeinStructure.Guts.DiscSystem.slab_gapArc_mem_parabolic`
* `SkeinStructure.Guts.notMem_connectedComponentIn_of_annuli`
* `SkeinStructure.Guts.DiscSystem.hasNoMonogon_of_gaps`
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X]

/-- A homotopy of paths keeping their ends is a disc with the paths on the two halves of its
rim. -/
theorem exists_disc_of_homotopic {x y : X} {γ δ : Path x y} (h : γ.Homotopic δ) :
    ∃ d : C(closedBall (0 : ℂ) 1, X),
      d '' {q | ‖(q : ℂ)‖ = 1 ∧ 0 ≤ (q : ℂ).im} ⊆ range δ ∧
      d '' {q | ‖(q : ℂ)‖ = 1 ∧ (q : ℂ).im ≤ 0} ⊆ range γ ∧
      d ⟨1, by simp⟩ = x ∧ d ⟨-1, by simp⟩ = y := by
  obtain ⟨F⟩ := h
  let s : I → ℝ := fun u => √(1 - (1 - 2 * (u : ℝ)) ^ 2)
  have hs : ∀ u : I, s u ^ 2 = 1 - (1 - 2 * (u : ℝ)) ^ 2 := fun u =>
    Real.sq_sqrt (by nlinarith [u.2.1, u.2.2])
  let g : I × I → closedBall (0 : ℂ) 1 := fun p =>
    ⟨((1 - 2 * (p.2 : ℝ) : ℝ) : ℂ) + (((2 * (p.1 : ℝ) - 1) * s p.2 : ℝ) : ℂ) * Complex.I, by
      rw [mem_closedBall_zero_iff, Complex.norm_add_mul_I]
      refine Real.sqrt_le_one.2 ?_
      rw [mul_pow, hs]
      nlinarith [mul_nonneg (mul_nonneg p.1.2.1 (sub_nonneg.2 p.1.2.2))
        (mul_nonneg p.2.2.1 (sub_nonneg.2 p.2.2.2))]⟩
  have hgc : Continuous g := by fun_prop
  have hre : ∀ p, ((g p : ℂ)).re = 1 - 2 * (p.2 : ℝ) := fun p => by simp [g]
  have him : ∀ p, ((g p : ℂ)).im = (2 * (p.1 : ℝ) - 1) * s p.2 := fun p => by simp [g]
  have hsurj : Function.Surjective g := fun q => by
    have hq : (q : ℂ).re ^ 2 + (q : ℂ).im ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.1 q.2
      rw [← Real.sqrt_le_one, ← Complex.norm_add_mul_I, Complex.re_add_im]
      exact this
    let u : I := ⟨(1 - (q : ℂ).re) / 2, by
      constructor <;> nlinarith [sq_nonneg (q : ℂ).im]⟩
    have hu : 1 - 2 * (u : ℝ) = (q : ℂ).re := by simp [u]; ring
    have hb : |(q : ℂ).im| ≤ s u := Real.abs_le_sqrt (by rw [hu]; linarith)
    have hs0 : 0 ≤ s u := Real.sqrt_nonneg _
    rcases hs0.eq_or_lt with h0 | h0
    · refine ⟨(0, u), Subtype.ext (Complex.ext (by rw [hre, hu]) ?_)⟩
      rw [← h0] at hb
      rw [him, ← h0, abs_nonpos_iff.1 hb, mul_zero]
    · obtain ⟨hl, hr⟩ := abs_le.1 hb
      let v : I := ⟨((q : ℂ).im / s u + 1) / 2, by
        have h1 : -1 ≤ (q : ℂ).im / s u := (le_div_iff₀ h0).2 (by linarith)
        have h2 : (q : ℂ).im / s u ≤ 1 := (div_le_one h0).2 hr
        constructor <;> linarith⟩
      refine ⟨(v, u), Subtype.ext (Complex.ext (by rw [hre, hu]) ?_)⟩
      rw [him]
      simp only [v]
      field_simp
      ring
  have hzero : ∀ u : I, s u = 0 → u = 0 ∨ u = 1 := fun u h0 => by
    have := hs u
    rw [h0] at this
    have h4 : (u : ℝ) * (1 - u) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h | h
    exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext (sub_eq_zero.1 h).symm)]
  have hfib : ∀ p p', g p = g p' → F p = F p' := by
    rintro ⟨v, u⟩ ⟨v', u'⟩ he
    have hr := congrArg (fun q : closedBall (0 : ℂ) 1 => (q : ℂ).re) he
    have hi := congrArg (fun q : closedBall (0 : ℂ) 1 => (q : ℂ).im) he
    simp only [hre, him] at hr hi
    obtain rfl : u = u' := Subtype.ext (by linarith)
    rcases eq_or_ne (s u) 0 with h0 | h0
    · rcases hzero u h0 with rfl | rfl
      · rw [F.source, F.source]
      · rw [F.target, F.target]
    · obtain rfl : v = v' := Subtype.ext (by
        have := mul_right_cancel₀ h0 hi
        linarith)
      rfl
  let G : C(I × I, closedBall (0 : ℂ) 1) := ⟨g, hgc⟩
  have hq : IsQuotientMap G := hgc.isClosedMap.isQuotientMap hgc hsurj
  have hfac : Function.FactorsThrough (⟨F, F.continuous⟩ : C(I × I, X)) G :=
    fun p p' he => hfib p p' he
  let d : C(closedBall (0 : ℂ) 1, X) := hq.lift ⟨F, F.continuous⟩ hfac
  have hd : ∀ p, d (g p) = F p := fun p => DFunLike.congr_fun (hq.lift_comp _ hfac) p
  have hrim : ∀ p, ‖(g p : ℂ)‖ = 1 → s p.2 = 0 ∨ p.1 = 0 ∨ p.1 = 1 := fun p hp => by
    rw [or_iff_not_imp_left]
    intro h0
    have h1 : (g p : ℂ).re ^ 2 + (g p : ℂ).im ^ 2 = 1 := by
      rw [← Real.sqrt_eq_one, ← Complex.norm_add_mul_I, Complex.re_add_im]
      exact hp
    rw [hre, him, mul_pow, hs] at h1
    have h3 : ((2 * (p.1 : ℝ) - 1) ^ 2 - 1) * s p.2 ^ 2 = 0 := by rw [hs]; linarith
    have h4 : (p.1 : ℝ) * ((p.1 : ℝ) - 1) = 0 := by
      linarith [(mul_eq_zero.1 h3).resolve_right (pow_ne_zero 2 h0)]
    rcases mul_eq_zero.1 h4 with h | h
    exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext (sub_eq_zero.1 h))]
  have hends : ∀ (v : I) (p : Path x y) (u : I), (u = 0 ∨ u = 1) → F (v, u) ∈ range p := by
    rintro v p u (rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, ⟨hn, hi⟩, rfl⟩
    obtain ⟨⟨v, u⟩, rfl⟩ := hsurj q
    rw [hd]
    rcases eq_or_ne (s u) 0 with h0 | h0
    · exact hends v δ u (hzero u h0)
    rcases (hrim _ hn).resolve_left h0 with rfl | rfl
    · rw [him] at hi
      have := (Real.sqrt_nonneg _ : 0 ≤ s u).lt_of_ne' h0
      simp at hi
      linarith
    · exact ⟨u, (F.apply_one u).symm⟩
  · rintro _ ⟨q, ⟨hn, hi⟩, rfl⟩
    obtain ⟨⟨v, u⟩, rfl⟩ := hsurj q
    rw [hd]
    rcases eq_or_ne (s u) 0 with h0 | h0
    · exact hends v γ u (hzero u h0)
    rcases (hrim _ hn).resolve_left h0 with rfl | rfl
    · exact ⟨u, (F.apply_zero u).symm⟩
    · rw [him] at hi
      have := (Real.sqrt_nonneg _ : 0 ≤ s u).lt_of_ne' h0
      norm_num at hi
      linarith
  · rw [show (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) = g (0, 0) from
      Subtype.ext (by simp [g, s]), hd, F.source]
  · rw [show (⟨-1, by simp⟩ : closedBall (0 : ℂ) 1) = g (0, 1) from
      Subtype.ext (by norm_num [g, s]), hd, F.target]

variable [T2Space X] {P : Set X}

/-- The two circles of an annulus of the parabolic locus are in different components of the part
of the locus in `P`. -/
theorem notMem_connectedComponentIn_of_annuli {k : ℕ} {A : Fin k → C(Circle × I, X)}
    (hA : ∀ i, IsEmbedding (A i))
    (hd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)))
    (hpar : parabolic P = ⋃ i, range (A i)) (hP : ∀ i p, A i p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (a : Fin k) (z w : Circle) :
    A a (w, 1) ∉ connectedComponentIn (P ∩ parabolic P) (A a (z, 0)) := by
  intro h
  let C₀ : Set X := A a '' (univ ×ˢ {0})
  let C₁ : Set X := A a '' (univ ×ˢ {1}) ∪ ⋃ i ∈ {i | i ≠ a}, range (A i)
  have h₀ : IsClosed C₀ :=
    ((isCompact_univ.prod isCompact_singleton).image (A a).continuous).isClosed
  have h₁ : IsClosed C₁ :=
    (((isCompact_univ.prod isCompact_singleton).image (A a).continuous).isClosed).union
      ((toFinite _).isClosed_biUnion fun i _ => (isCompact_range (A i).continuous).isClosed)
  have hdis : Disjoint C₀ C₁ := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ (⟨q, hq, he⟩ | hC)
    · rw [(hA a).injective he] at hq
      exact zero_ne_one ((hp.2 : p.2 = 0).symm.trans (hq.2 : p.2 = 1))
    · obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.1 hC
      exact disjoint_left.1 (hd hi) hmem (mem_range_self p)
  have hcov : P ∩ parabolic P ⊆ C₀ ∪ C₁ := by
    rintro y ⟨hyP, hy⟩
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 (hpar.subset hy)
    rcases eq_or_ne i a with rfl | hne
    · rcases (hP i p).1 hyP with h | h
      exacts [Or.inl ⟨p, ⟨mem_univ _, h⟩, rfl⟩, Or.inr (Or.inl ⟨p, ⟨mem_univ _, h⟩, rfl⟩)]
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, hne, p, rfl⟩))
  have hx : A a (z, 0) ∈ P ∩ parabolic P :=
    ⟨(hP a _).2 (Or.inl rfl), hpar.symm.subset (mem_iUnion.2 ⟨a, mem_range_self _⟩)⟩
  obtain ⟨y, -, hy⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn C₀ C₁ h₀ h₁
    ((connectedComponentIn_subset _ _).trans hcov)
    ⟨_, mem_connectedComponentIn hx, (z, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    ⟨_, h, Or.inl ⟨(w, 1), ⟨mem_univ _, rfl⟩, rfl⟩⟩
  exact disjoint_left.1 hdis hy.1 hy.2

namespace DiscSystem

variable {m : ℕ} (D : DiscSystem P m)

omit [T2Space X] in
/-- The gaps lie in the parabolic locus. -/
theorem slab_gapArc_mem_parabolic (i : Fin m) (j : Fin (D.sides i)) (t : I) (u : ℝ) :
    D.slab i (D.gapArc i j t, u) ∈ parabolic P := by
  have hd : t ∈ closure {t : I | t ≠ 0 ∧ t ≠ 1} := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Subtype.val '' {v : I | v ≠ 0 ∧ v ≠ 1} := fun r hr =>
      ⟨⟨r, Ioo_subset_Icc_self hr⟩,
        ⟨fun e => hr.1.ne' (congrArg Subtype.val e), fun e => hr.2.ne (congrArg Subtype.val e)⟩,
        rfl⟩
    refine closure_mono hsub ?_
    rw [closure_Ioo zero_ne_one]
    exact t.2
  have hc : Continuous fun t => D.slab i (D.gapArc i j t, u) := by
    have := (D.isOpenEmbedding_slab i).continuous
    unfold gapArc
    fun_prop
  refine map_mem_closure (f := fun t => D.slab i (D.gapArc i j t, u)) hc hd ?_
  rintro v ⟨h0, h1⟩
  refine ⟨(D.slab_mem_boundary_iff i _).2 (Circle.norm_coe _), fun hP => ?_⟩
  have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt j.pos)
  have him := ((D.slab_mem_iff i _).1 hP).2
  simp only [gapArc] at him
  rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hk, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im,
    show Real.pi * (2 * ((j : ℕ) : ℝ) + 1 + (v : ℝ)) =
      Real.pi * (1 + (v : ℝ)) + (j : ℕ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi,
    show Real.pi * (1 + (v : ℝ)) = Real.pi * v + Real.pi by ring, Real.sin_add_pi] at him
  have hv0 : 0 < (v : ℝ) := v.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm)
  have hv1 : (v : ℝ) < 1 := v.2.2.lt_of_ne fun e => h1 (Subtype.ext e)
  linarith [Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hv0)
    (mul_lt_of_lt_one_right Real.pi_pos hv1)]

/-- **A system whose gaps cross the annuli has no monogon.**  It is enough that the ends of each
gap of the middle discs be in different components of the part of the parabolic locus in `P`. -/
theorem hasNoMonogon_of_gaps (hX : IsPared P) (h2 : ∀ i, 2 ≤ D.sides i)
    (hgap : ∀ (i : Fin m) (j : Fin (D.sides i)), D.slab i (D.gapArc i j 1, 0) ∉
      connectedComponentIn (P ∩ parabolic P) (D.slab i (D.gapArc i j 0, 0))) :
    D.HasNoMonogon := by
  refine ⟨h2, fun i b j x y γ δ hγ hδ hom => ?_⟩
  obtain ⟨k, A, hA, hd, hpar, hP, -, hno⟩ := hX.exists_annuli
  set Q := P ∩ parabolic P
  -- an end of a gap may be moved along the slab
  have hmove : ∀ t : I, D.slab i (D.gapArc i j t, height b) ∈ P →
      D.slab i (D.gapArc i j t, height b) ∈
        connectedComponentIn Q (D.slab i (D.gapArc i j t, 0)) := fun t ht =>
    ((isPreconnected_univ (α := ℝ)).image (fun u => D.slab i (D.gapArc i j t, u))
      ((D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)).continuousOn
      ).subset_connectedComponentIn ⟨0, mem_univ _, rfl⟩
      (by
        rintro _ ⟨u, -, rfl⟩
        exact ⟨(D.slab_mem_iff i _).2 ((D.slab_mem_iff i _).1 ht :),
          D.slab_gapArc_mem_parabolic i j t u⟩) ⟨height b, mem_univ _, rfl⟩
  have hne : y ∉ connectedComponentIn Q x := by
    intro h
    have hx := hmove 0 (by rw [← side, ← hγ 0]; simpa using hδ 0)
    have hy := hmove 1 (by rw [← side, ← hγ 1]; simpa using hδ 1)
    rw [← side, ← hγ 0, γ.source] at hx
    rw [← side, ← hγ 1, γ.target] at hy
    rw [← connectedComponentIn_eq hx] at h
    refine hgap i j ?_
    rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩)
  have hγpar : range γ ⊆ ⋃ a, range (A a) := by
    rintro _ ⟨t, rfl⟩
    rw [← hpar, hγ t]
    exact D.slab_gapArc_mem_parabolic i j t _
  obtain ⟨a, hxa⟩ := mem_iUnion.1 (hγpar ⟨0, γ.source⟩)
  have hγa : range γ ⊆ range (A a) := by
    rintro v hv
    by_contra hva
    obtain ⟨u, -, hu⟩ := isPreconnected_closed_iff.1 (isPreconnected_range γ.continuous)
      (range (A a)) (⋃ c ∈ {c | c ≠ a}, range (A c))
      (isCompact_range (A a).continuous).isClosed
      ((toFinite _).isClosed_biUnion fun c _ => (isCompact_range (A c).continuous).isClosed)
      (fun u hu => by
        obtain ⟨c, hc⟩ := mem_iUnion.1 (hγpar hu)
        rcases eq_or_ne c a with rfl | hca
        exacts [Or.inl hc, Or.inr (mem_iUnion₂.2 ⟨c, hca, hc⟩)])
      ⟨x, ⟨0, γ.source⟩, hxa⟩
      ⟨v, hv, by
        obtain ⟨c, hc⟩ := mem_iUnion.1 (hγpar hv)
        exact mem_iUnion₂.2 ⟨c, fun e : c = a => hva (e ▸ hc), hc⟩⟩
    obtain ⟨c, hca, hc⟩ := mem_iUnion₂.1 hu.2
    exact disjoint_left.1 (hd hca) hc hu.1
  obtain ⟨⟨z, e⟩, rfl⟩ := hxa
  obtain ⟨⟨w, e'⟩, rfl⟩ := hγa ⟨1, γ.target⟩
  have hcircle : ∀ c : I, c = 0 ∨ c = 1 → A a (w, c) ∈ connectedComponentIn Q (A a (z, c)) :=
    fun c hc => ((isPreconnected_univ (α := Circle)).image (fun u => A a (u, c))
      (by fun_prop : Continuous fun u => A a (u, c)).continuousOn).subset_connectedComponentIn
        ⟨z, mem_univ _, rfl⟩ (by
          rintro _ ⟨u, -, rfl⟩
          exact ⟨(hP a _).2 hc, hpar.symm.subset (mem_iUnion.2 ⟨a, mem_range_self _⟩)⟩)
        ⟨w, mem_univ _, rfl⟩
  have he := (hP a (z, e)).1 (by simpa using hδ 0)
  have he' := (hP a (w, e')).1 (by simpa using hδ 1)
  have hee : e ≠ e' := by
    rintro rfl
    exact hne (hcircle e he)
  refine hno a ?_
  simp only at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact absurd rfl hee
  · obtain ⟨d, hu, hl, h1, hm⟩ := exists_disc_of_homotopic hom
    exact ⟨d, z, w, hu.trans (range_subset_iff.2 hδ), hl.trans hγa, ⟨_, rfl, h1⟩, ⟨_, rfl, hm⟩⟩
  · obtain ⟨d, hu, hl, h1, hm⟩ := exists_disc_of_homotopic hom.symm₂
    refine ⟨d, w, z, hu.trans ?_, hl.trans ?_, ⟨_, rfl, h1⟩, ⟨_, rfl, hm⟩⟩
    · rw [Path.symm_range]; exact range_subset_iff.2 hδ
    · rw [Path.symm_range]; exact hγa
  · exact absurd rfl hee

end DiscSystem

end SkeinStructure.Guts

end
