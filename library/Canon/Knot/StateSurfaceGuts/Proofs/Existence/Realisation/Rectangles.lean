/-
The rectangles between the gaps, paired by an involution of the gaps.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.GapPartner
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Members

/-!
# Rectangles between gaps

Every gap is the end of one rectangle of the parabolic part of the balls, by invariance of
domain, and the other end of that rectangle is a gap of another side with the same two faces.  So
the rectangles give an involution of the gaps.  A cell that holds a gap has across it a cell with
the same faces that holds the gap there.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_gapInvolution`: the involution and its rectangles.
* `SkeinStructure.Guts.DiscSystem.holdsGap_across`: held gaps go on.
-/

open Set Topology Metric Filter TopManifold
open scoped unitInterval ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The parameter, or the one opposite. -/
private def flipI (c : Bool) (u : I) : I :=
  if c then unitInterval.symm u else u

private theorem flipI_flipI (c : Bool) (u : I) : flipI c (flipI c u) = u := by
  cases c <;> simp [flipI]

private theorem continuous_flipI (c : Bool) : Continuous (flipI c) := by
  cases c
  exacts [continuous_id, unitInterval.continuous_symm]

private theorem flipI_eq_end (c : Bool) {u : I} :
    flipI c u = 0 ∨ flipI c u = 1 ↔ u = 0 ∨ u = 1 := by
  cases c <;> simp [flipI, unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]

/-- Two rectangles in the boundary and the balls do not begin at one gap: together they would
reach into the open slab, by invariance of domain. -/
theorem false_of_two_rectangles_at_gap (i : Fin m) (b : Bool) (j : Fin (D.sides i))
    {f f' : C(I × I, X)} (hf : Function.Injective f) (hf' : Function.Injective f')
    (hs : range f ⊆ boundary 3 X ∩ D.cut) (hs' : range f' ⊆ boundary 3 X ∩ D.cut)
    (h0 : ∀ u, f (0, u) = D.side i b (D.gapArc i j u))
    (h0' : ∀ u, f' (0, u) = D.side i b (D.gapArc i j u))
    (hmeet : ∀ p p', f p = f' p' → (p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1)) : False := by
  let pI : ℝ → I := projIcc 0 1 zero_le_one
  let U : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo 0 1
  let φ : ℝ × ℝ → X := fun p =>
    if 0 ≤ p.1 then f (pI p.1, pI p.2) else f' (pI (-p.1), pI p.2)
  have hval : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (pI x : ℝ) = x := fun hx => by
    simp [pI, projIcc_of_mem zero_le_one hx]
  have hφ : Continuous φ := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_fst
      fun p hp => ?_
    rw [← hp, neg_zero, show pI 0 = 0 from Subtype.ext (hval ⟨le_rfl, zero_le_one⟩), h0, h0']
  have hsub : ∀ p, φ p ∈ boundary 3 X ∩ D.cut := fun p => by
    simp only [φ]
    split_ifs
    exacts [hs (mem_range_self _), hs' (mem_range_self _)]
  have hpos : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x < 1 → (pI x = 0 ∨ pI x = 1) → x = 0 :=
    fun hx hx1 h => by
      rcases h with h | h <;> have := congrArg Subtype.val h <;> rw [hval hx] at this
      exacts [this, absurd this hx1.ne]
  have hinj : InjOn φ U := by
    rintro ⟨s, u⟩ ⟨hs1, hu⟩ ⟨s', u'⟩ ⟨hs1', hu'⟩ h
    have huu : ∀ {w : ℝ}, w ∈ Ioo (0 : ℝ) 1 → (pI w : ℝ) = w := fun hw =>
      hval (Ioo_subset_Icc_self hw)
    by_cases h1 : 0 ≤ s <;> by_cases h2 : 0 ≤ s'
    · simp only [φ, h1, h2, if_true] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hf h)
      have e1' := congrArg Subtype.val e1
      have e2' := congrArg Subtype.val e2
      rw [hval ⟨h1, hs1.2.le⟩, hval ⟨h2, hs1'.2.le⟩] at e1'
      rw [huu hu, huu hu'] at e2'
      exact Prod.ext e1' e2'
    · simp only [φ, h1, h2, if_true, if_false] at h
      exact absurd (hpos ⟨(neg_pos.2 (not_le.1 h2)).le, by linarith [hs1'.1]⟩
        (by linarith [hs1'.1]) (hmeet _ _ h).2) (by linarith [not_le.1 h2])
    · simp only [φ, h1, h2, if_true, if_false] at h
      exact absurd (hpos ⟨(neg_pos.2 (not_le.1 h1)).le, by linarith [hs1.1]⟩
        (by linarith [hs1.1]) (hmeet _ _ h.symm).2) (by linarith [not_le.1 h1])
    · simp only [φ, h1, h2, if_false] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hf' h)
      have e1' := congrArg Subtype.val e1
      have e2' := congrArg Subtype.val e2
      rw [hval ⟨(neg_pos.2 (not_le.1 h1)).le, by linarith [hs1.1]⟩,
        hval ⟨(neg_pos.2 (not_le.1 h2)).le, by linarith [hs1'.1]⟩, neg_inj] at e1'
      rw [huu hu, huu hu'] at e2'
      exact Prod.ext e1' e2'
  -- coordinates of the boundary in the slab near the middle of the gap
  set z₀ := D.gapArc i j ⟨1 / 2, by norm_num, by norm_num⟩
  have hz₀ : ‖(z₀ : ℂ)‖ = 1 := Circle.norm_coe _
  have : Nonempty (closedBall (0 : ℂ) 1 × ℝ) := ⟨(z₀, 0)⟩
  let Ψ := (D.isOpenEmbedding_slab i).toOpenPartialHomeomorph (D.slab i)
  have hsymm : ∀ p, Ψ.symm (D.slab i p) = p := fun p =>
    (D.isOpenEmbedding_slab i).toOpenPartialHomeomorph_left_inv
  let c : closedBall (0 : ℂ) 1 × ℝ → ℂ := fun q => conj (z₀ : ℂ) * q.1
  have hc : Continuous c := by fun_prop
  set V : Set X := D.slab i '' {q | 0 < (c q).re} with hV
  have hVo : IsOpen V := (D.isOpenEmbedding_slab i).isOpenMap _
    (isOpen_Ioi.preimage (Complex.continuous_re.comp hc))
  let h : ℝ × ℝ → ℝ × ℝ := fun p => ((c (Ψ.symm (φ p))).im, (Ψ.symm (φ p)).2)
  have hU : IsOpen (U ∩ φ ⁻¹' V) := (isOpen_Ioo.prod isOpen_Ioo).inter (hVo.preimage hφ)
  have hsc : ContinuousOn (fun p => Ψ.symm (φ p)) (U ∩ φ ⁻¹' V) :=
    Ψ.symm.continuousOn.comp hφ.continuousOn fun p hp => by
      rw [Ψ.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact image_subset_range _ _ hp.2
  have hopen : IsOpen (h '' (U ∩ φ ⁻¹' V)) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU
      ((Complex.continuous_im.comp hc).comp_continuousOn hsc |>.prodMk hsc.snd) ?_
    rintro p ⟨hp, q, hq, e⟩ p' ⟨hp', q', hq', e'⟩ hpp
    refine hinj hp hp' ?_
    simp only [h, ← e, ← e', hsymm] at hpp
    obtain ⟨hpim, ht⟩ := Prod.mk.inj hpp
    rw [← e, ← e']
    refine congrArg (D.slab i) (Prod.ext (Subtype.ext ?_) ht)
    have hn : ∀ {q : closedBall (0 : ℂ) 1 × ℝ} {p}, D.slab i q = φ p → ‖c q‖ = 1 := fun e => by
      rw [norm_mul, RCLike.norm_conj, hz₀, one_mul]
      exact (D.slab_mem_boundary_iff i _).1 (e ▸ (hsub _).1)
    have hq2 : (c q).re * (c q).re + (c q).im * (c q).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn e, one_pow]
    have hq2' : (c q').re * (c q').re + (c q').im * (c q').im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn e', one_pow]
    rw [← hpim] at hq2'
    have hre : (c q).re = (c q').re :=
      (mul_self_inj (le_of_lt (show (0 : ℝ) < (c q).re from hq))
        (le_of_lt (show (0 : ℝ) < (c q').re from hq'))).1 (by linarith)
    refine mul_left_cancel₀ (a := conj (z₀ : ℂ)) ?_ (Complex.ext hre hpim)
    rw [ne_eq, ← norm_eq_zero, RCLike.norm_conj, hz₀]
    exact one_ne_zero
  have hbase : ((0 : ℝ), height b) ∈ h '' (U ∩ φ ⁻¹' V) := by
    have hz1 : conj (z₀ : ℂ) * z₀ = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz₀]
      simp
    have e : φ (0, 1 / 2) = D.slab i (z₀, height b) := by
      simp only [φ, le_refl, if_true]
      rw [show pI 0 = 0 from Subtype.ext (hval ⟨le_rfl, zero_le_one⟩), h0]
      exact congrArg (D.side i b) (congrArg (D.gapArc i j)
        (Subtype.ext (hval ⟨by norm_num, by norm_num⟩)))
    refine ⟨(0, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, (z₀, height b), ?_, e.symm⟩, ?_⟩
    · show (0 : ℝ) < (conj (z₀ : ℂ) * z₀).re
      rw [hz1]
      exact one_pos
    · show ((c (Ψ.symm (φ (0, 1 / 2)))).im, (Ψ.symm (φ (0, 1 / 2))).2) = _
      rw [e, hsymm]
      show ((conj (z₀ : ℂ) * z₀).im, height b) = _
      rw [hz1, Complex.one_im]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hbase
  set δ := min (ε / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hmem : ((0 : ℝ), height b * (1 - δ)) ∈ ball ((0 : ℝ), height b) ε := by
    have := min_le_left (ε / 2) 1
    cases b <;>
      simp [Prod.dist_eq, height, abs_of_pos hδ0, hε] <;> linarith
  obtain ⟨p, ⟨hp, q, -, e⟩, hpe⟩ := hball hmem
  have hq := (slab_mem_cut_iff i q).1 (e ▸ (hsub p).2)
  have e2 : q.2 = height b * (1 - δ) := by
    have := congrArg Prod.snd hpe
    simpa [h, ← e, hsymm] using this
  refine hq ?_
  have := min_le_right (ε / 2) 1
  rw [e2]
  cases b <;> simp [height] <;> constructor <;> linarith

/-- **The involution of the gaps by the rectangles between them.**  The rectangle of a gap
begins there and ends at the gap across, on another side with the same two faces. -/
theorem exists_gapInvolution (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) :
    ∃ (across : (Σ i, Fin (D.sides i)) × Bool → (Σ i, Fin (D.sides i)) × Bool)
      (rev : (Σ i, Fin (D.sides i)) × Bool → Bool)
      (R : (Σ i, Fin (D.sides i)) × Bool → C(I × I, X)),
      (∀ g, across (across g) = g ∧ ((across g).1.1, (across g).2) ≠ (g.1.1, g.2) ∧
        rev (across g) = rev g ∧
        ({D.edgeFace g.1.1 g.2 g.1.2, D.edgeFace g.1.1 g.2 (D.nextSlot g.1).2} : Set (Set X)) =
          {D.edgeFace (across g).1.1 (across g).2 (across g).1.2,
            D.edgeFace (across g).1.1 (across g).2 (D.nextSlot (across g).1).2}) ∧
      (∀ g, IsEmbedding (R g) ∧ range (R g) ⊆ parabolic P ∩ D.cut ∧
        (∀ p, R g p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
        (∀ p, (∃ i b z, R g p = D.side i b z) → p.1 = 0 ∨ p.1 = 1) ∧
        (∀ u, R g (0, u) = D.side g.1.1 g.2 (D.gapArc g.1.1 g.1.2 u)) ∧
        (∀ a u, R (across g) (a, u) =
          R g (unitInterval.symm a, if rev g then unitInterval.symm u else u))) ∧
      (∀ g g', g' ≠ g → g' ≠ across g → Disjoint (range (R g)) (range (R g'))) ∧
      (⋃ g, range (R g)) = parabolic P ∩ D.cut := by
  obtain ⟨n, R, hR, hU, hmeet⟩ := exists_gapRectangles hX hD
  let pt : (Σ i, Fin (D.sides i)) × Bool → I → X := fun g u =>
    D.side g.1.1 g.2 (D.gapArc g.1.1 g.1.2 u)
  have hpt : ∀ {g g' u u'}, pt g u = pt g' u' → g = g' ∧ u = u' := by
    rintro ⟨⟨i, j⟩, b⟩ ⟨⟨i', j'⟩, b'⟩ u u' h
    obtain ⟨e, hz⟩ := side_inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := eq_of_gapArc_eq hz
    exact ⟨rfl, rfl⟩
  -- the gap at each end of each rectangle
  have hends : ∀ x : Fin n × Bool, ∃ (g : (Σ i, Fin (D.sides i)) × Bool) (c : Bool),
      (∀ u, R x.1 (flipI x.2 0, u) = pt g (flipI c u)) ∧
      D.gapFaces g.1.1 g.2 g.1.2 = {D.face (R x.1 (0, 0)), D.face (R x.1 (0, 1))} := by
    rintro ⟨r, e⟩
    obtain ⟨i, b, j, -, hf, h | h⟩ :=
      (hR r).2.2.2.2 (flipI e 0) ((flipI_eq_end e).2 (Or.inl rfl))
    exacts [⟨(⟨i, j⟩, b), false, h, hf⟩, ⟨(⟨i, j⟩, b), true, h, hf⟩]
  choose G F hG hGf using hends
  let ρ : Fin n × Bool → C(I × I, X) := fun x => (R x.1).comp
    ⟨fun p => (flipI x.2 p.1, flipI (F x) p.2),
      ((continuous_flipI _).comp continuous_fst).prodMk
        ((continuous_flipI _).comp continuous_snd)⟩
  have hρ0 : ∀ x u, ρ x (0, u) = pt (G x) u := fun x u => by
    show R x.1 (flipI x.2 0, flipI (F x) u) = _
    rw [hG, flipI_flipI]
  have hρi : ∀ x, Function.Injective (ρ x) := fun x p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((hR x.1).1.injective h)
    exact Prod.ext (by simpa [flipI_flipI] using congrArg (flipI x.2) h1)
      (by simpa [flipI_flipI] using congrArg (flipI (F x)) h2)
  have hρs : ∀ x, range (ρ x) = range (R x.1) := fun x =>
    Subset.antisymm (range_subset_iff.2 fun p => mem_range_self _)
      (range_subset_iff.2 fun p => ⟨(flipI x.2 p.1, flipI (F x) p.2), by
        show R x.1 (flipI x.2 (flipI x.2 p.1), flipI (F x) (flipI (F x) p.2)) = R x.1 p
        rw [flipI_flipI, flipI_flipI]⟩)
  have hbd : ∀ r, range (R r) ⊆ boundary 3 X ∩ D.cut := fun r =>
    (hR r).2.1.trans (inter_subset_inter_left _
      (closure_minimal sdiff_subset (isClosed_boundary_of_forall_exists_chart
        hX.isManifold.exists_halfSpace_chart)))
  -- one rectangle at each gap
  have hinj : Function.Injective G := by
    intro x x' h
    by_cases hr : x.1 = x'.1
    · refine Prod.ext hr ?_
      have h1 := hG x (flipI (F x) 0)
      have h2 := hG x' (flipI (F x') 0)
      rw [flipI_flipI] at h1 h2
      rw [h, hr, ← h2] at h1
      have := congrArg Prod.fst ((hR x'.1).1.injective h1)
      revert this
      cases x.2 <;> cases x'.2 <;> simp [flipI]
    · refine (false_of_two_rectangles_at_gap (G x).1.1 (G x).2 (G x).1.2 (hρi x) (hρi x')
        (hρs x ▸ hbd _) (hρs x' ▸ hbd _) (hρ0 x) (fun u => h ▸ hρ0 x' u) fun p p' hp => ?_).elim
      obtain ⟨h1, -⟩ | h1 := hmeet _ _ _ _ (hp : R x.1 _ = R x'.1 _)
      exacts [absurd h1 hr, ⟨(flipI_eq_end _).1 h1.1, (flipI_eq_end _).1 h1.2⟩]
  have hend : ∀ {r p i b z}, R r p = D.side i b z → ∃ e u,
      D.side i b z = pt (G (r, e)) u := by
    intro r p i b z h
    obtain ⟨a, v⟩ := p
    rcases (hR r).2.2.2.1 (a, v) ⟨i, b, z, h⟩ with rfl | rfl
    · exact ⟨false, _, h.symm.trans (by simpa [flipI] using hG (r, false) v)⟩
    · exact ⟨true, _, h.symm.trans (by simpa [flipI] using hG (r, true) v)⟩
  have hsurj : Function.Surjective G := by
    rintro ⟨⟨i, j⟩, b⟩
    obtain ⟨r, p, hp⟩ := mem_iUnion.1 (hU.symm.subset
      ⟨(slab_gapArc_mem i j 0 (height b)).1, side_mem_cut i b _⟩ :
        D.side i b (D.gapArc i j 0) ∈ ⋃ r, range (R r))
    obtain ⟨e, u, h⟩ := hend hp
    exact ⟨(r, e), (hpt (g := (⟨i, j⟩, b)) h).1.symm⟩
  let E := Equiv.ofBijective G ⟨hinj, hsurj⟩
  have hE : ∀ g, G (E.symm g) = g := E.apply_symm_apply
  have hE' : ∀ x, E.symm (G x) = x := E.symm_apply_apply
  let opp : Fin n × Bool → Fin n × Bool := fun x => (x.1, !x.2)
  have hopp : ∀ x, opp (opp x) = x := fun x => by simp [opp]
  refine ⟨fun g => G (opp (E.symm g)), fun g => F (E.symm g) != F (opp (E.symm g)),
    fun g => ρ (E.symm g), fun g => ?_, fun g => ?_, fun g g' hne hne' => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj g
    beta_reduce
    generalize hy : E.symm (G x) = y
    obtain rfl : y = x := hy.symm.trans (hE' x)
    generalize hz : E.symm (G (opp y)) = z
    obtain rfl : z = opp y := hz.symm.trans (hE' _)
    refine ⟨congrArg G (hopp y), ?_, ?_, (hGf y).trans (hGf (opp y)).symm⟩
    swap
    · rw [hopp, bne_comm]
    intro hside
    rename' y => x
    generalize hgx : G x = g at hside
    obtain ⟨⟨i, j⟩, b⟩ := g
    generalize hgy : G (opp x) = g' at hside
    obtain ⟨⟨i', j'⟩, b'⟩ := g'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hside
    clear hy hz
    have hne : j' ≠ j := by
      rintro rfl
      have h' := congrArg Prod.snd (hinj (hgx.trans hgy.symm))
      simp [opp] at h'
    obtain ⟨hk2, hall⟩ := gapFaces_eq_of_ne hD hne
      (by have h1 := hGf x; have h2 := hGf (opp x)
          rw [hgx] at h1; rw [hgy] at h2
          exact h2.trans h1.symm)
    refine false_of_rectangles_return hX hP i'.pos hD h2 hk2 hall
      (fun r => ⟨(hR r).2.2.1, (hR r).2.1, fun a ha => ?_⟩) hU hmeet ?_
    · obtain ⟨i₁, b₁, j₁, h, h', -⟩ := (hR r).2.2.2.2 a ha
      exact ⟨i₁, b₁, j₁, h, h'⟩
    rintro r ⟨p, v, hp⟩
    obtain ⟨e, u, he⟩ := hend hp
    obtain ⟨l, hl⟩ : ∃ l : Fin (D.sides i'), G (r, e) = (⟨i', l⟩, b') := by
      generalize G (r, e) = g₁ at he ⊢
      obtain ⟨⟨i₁, l⟩, b₁⟩ := g₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (side_inj he).1
      exact ⟨l, rfl⟩
    have hr : r = x.1 := by
      have hk : D.sides i' = 2 := hk2
      rcases (show l = j ∨ l = j' by
        have := j.isLt.trans_eq hk
        have := j'.isLt.trans_eq hk
        have := l.isLt.trans_eq hk
        have : (j' : ℕ) ≠ j := fun e => hne (Fin.ext e)
        simp only [Fin.ext_iff]
        omega) with rfl | rfl
      exacts [congrArg Prod.fst (hinj (hl.trans hgx.symm)),
        congrArg Prod.fst (hinj (hl.trans hgy.symm))]
    subst hr
    have h1 := hGf x
    rw [hgx] at h1
    refine ⟨h1.symm, fun q i₁ b₁ v₁ hq => ?_⟩
    obtain ⟨e₁, u₁, he₁⟩ := hend hq
    have key : G (x.1, e₁) = (⟨i', j⟩, b') ∨ G (x.1, e₁) = (⟨i', j'⟩, b') := by
      rcases (show e₁ = x.2 ∨ e₁ = !x.2 by cases e₁ <;> cases x.2 <;> simp) with rfl | rfl
      exacts [Or.inl hgx, Or.inr hgy]
    rcases key with h | h <;> rw [h] at he₁ <;> exact (side_inj he₁).1
  · obtain ⟨x, rfl⟩ := hsurj g
    obtain ⟨hemb, -, hP', hside, -⟩ := hR x.1
    simp only [hE']
    refine ⟨?_, hρs x ▸ (hR x.1).2.1, fun p => (hP' _).trans (flipI_eq_end _), fun p hp =>
      (flipI_eq_end _).1 (hside _ hp), hρ0 x, fun a u => ?_⟩
    · exact (@Continuous.isClosedEmbedding _ _ _ _ _ hX.t2Space _ (ρ x).continuous (hρi x)).isEmbedding
    · show R x.1 (flipI (!x.2) a, flipI (F (opp x)) u) =
        R x.1 (flipI x.2 (unitInterval.symm a), flipI (F x) (flipI (F x != F (opp x)) u))
      cases x.2 <;> cases F x <;> cases F (opp x) <;> simp [flipI]
  · obtain ⟨x, rfl⟩ := hsurj g
    obtain ⟨y, rfl⟩ := hsurj g'
    simp only [hE'] at hne' ⊢
    have hxy : y.1 ≠ x.1 := fun h => by
      rcases (show y.2 = x.2 ∨ y.2 = !x.2 by cases y.2 <;> cases x.2 <;> simp) with h' | h'
      exacts [hne (congrArg G (Prod.ext h h')), hne' (congrArg G (Prod.ext h h'))]
    rw [hρs, hρs, disjoint_left]
    rintro z ⟨⟨a, v⟩, rfl⟩ ⟨q, hq⟩
    obtain ⟨ha, hqa⟩ := (hmeet _ _ _ _ hq).resolve_left fun h => hxy h.1
    obtain ⟨i, b, j, -, -, hp⟩ := (hR x.1).2.2.2.2 a hqa
    obtain ⟨w, hw⟩ : ∃ w, R x.1 (a, v) = D.side i b w := by
      rcases hp with h | h <;> exact ⟨_, h v⟩
    obtain ⟨e, u, he⟩ := hend hw
    obtain ⟨e', u', he'⟩ := hend (hq.trans hw)
    have h := hinj (hpt (he'.symm.trans he)).1
    exact hxy (Prod.mk.inj h).1
  · refine (Subset.antisymm (iUnion_subset fun g => ?_) (iUnion_subset fun r => ?_)).trans hU
    · rw [hρs]
      exact subset_iUnion (fun r => range (R r)) _
    · refine subset_trans (hρs (r, false)).superset (subset_iUnion_of_subset (G (r, false)) ?_)
      show _ ⊆ range (ρ (E.symm (G (r, false))))
      rw [hE']

/-- **A held gap is held across.**  A cell that holds a gap has, on another side with the same
two faces at the gap there, a cell with its faces that holds that gap. -/
theorem holdsGap_across (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {g g' : (Σ i, Fin (D.sides i)) × Bool}
    (hne : (g'.1.1, g'.2) ≠ (g.1.1, g.2))
    (he : ({D.edgeFace g.1.1 g.2 g.1.2, D.edgeFace g.1.1 g.2 (D.nextSlot g.1).2} : Set (Set X)) =
      {D.edgeFace g'.1.1 g'.2 g'.1.2, D.edgeFace g'.1.1 g'.2 (D.nextSlot g'.1).2})
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn g.1.1) (hg : D.HoldsGap V g.1) :
    ∃ V' ∈ D.cellsOn g'.1.1, D.cellFaces g'.2 V' = D.cellFaces g.2 V ∧ D.HoldsGap V' g'.1 := by
  obtain ⟨⟨i, j⟩, b⟩ := g
  obtain ⟨⟨i', j'⟩, b'⟩ := g'
  obtain ⟨hVc, hVi⟩ := hV
  have hjne : ∀ {k : Fin m} (l : Fin (D.sides k)), l ≠ (D.nextSlot ⟨k, l⟩).2 := fun {k} l h => by
    obtain ⟨e, he⟩ := exists_chord_ends hD (⟨k, l⟩ : Σ i, Fin (D.sides i))
    have hc := e.ncard_ends
    rw [he, ← show (⟨k, l⟩ : Σ i, Fin (D.sides i)) = D.nextSlot ⟨k, l⟩ from
      congrArg (Sigma.mk k) h] at hc
    simp at hc
  let c : D.Chord := ⟨i, j, _, hjne j⟩
  have hcV : c.ends ⊆ V := pair_subset hg.1 hg.2.1
  have hc : c ∈ D.chords := mem_chords_of_ends_subset hD hVc hcV
  obtain ⟨d, hd, hde, hp⟩ : ∃ d : D.Chord, d ∈ D.chords ∧
      d.ends = {(⟨i', j'⟩ : Σ i, Fin (D.sides i)), D.nextSlot ⟨i', j'⟩} ∧ Partner c b d b' := by
    let d : D.Chord := ⟨i', j', _, hjne j'⟩
    have hd : d ∈ D.chords := mem_chords_of_isFacial hX hP i.pos hD h2 (Or.inl rfl)
    rcases pair_eq_pair_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨d, hd, rfl, hne.symm, h₁, h₂⟩
    · exact ⟨d.swap, swap_mem_chords hd, d.ends_swap, hne.symm, h₁, h₂⟩
  have hdd : d.disc = i' := by
    have h : (⟨d.disc, d.fst⟩ : Σ i, Fin (D.sides i)) ∈ d.ends := Or.inl rfl
    rw [hde] at h
    rcases h with h | h <;> exact congrArg Sigma.fst h
  have hgap : ∀ {V' : Set (Σ i, Fin (D.sides i))}, d.ends ⊆ V' → (V'.ncard = 2 ∨ D.Pure d) →
      D.HoldsGap V' ⟨i', j'⟩ := by
    intro V' hsub h
    rw [hde] at hsub
    refine ⟨hsub (Or.inl rfl), hsub (Or.inr rfl), h.imp_right fun hp e he => ?_⟩
    rcases Chord.eq_or_eq_swap_of_ends (he.trans hde.symm) with rfl | rfl
    exacts [hp, fun x hx => hp x (.trans _ _ _ (Joined.swap hd) hx)]
  have hon : ∀ {V' : Set (Σ i, Fin (D.sides i))}, V' ∈ D.cells → d.ends ⊆ V' →
      V' ∈ D.cellsOn i' := fun hV' hsub =>
    ⟨hV', fun t ht => (fst_eq_of_mem_cells hV' ht (hsub (Or.inl rfl))).trans hdd⟩
  by_cases ha : D.Absorbed c
  · -- the next polygon holds the partner
    obtain ⟨W, hW, v, hWne, hWf⟩ := exists_cell_next hD hVc b
    have hface : ∀ s ∈ c.ends, ∃ t ∈ W, D.edgeFace t.1 v t.2 = D.edgeFace s.1 b s.2 :=
      fun s hs => hWf.superset ⟨s, hcV hs, rfl⟩
    obtain ⟨⟨k, f₁⟩, ht₁, hf₁⟩ := hface ⟨i, j⟩ (Or.inl rfl)
    obtain ⟨⟨k', f₂⟩, ht₂, hf₂⟩ := hface (D.nextSlot ⟨i, j⟩) (Or.inr rfl)
    obtain rfl : k' = k := fst_eq_of_mem_cells hW ht₂ ht₁
    let d' : D.Chord := ⟨k', f₁, f₂, fun h =>
      hjne j (hD.edgeFace_injective i b (hf₁.symm.trans (h ▸ hf₂)))⟩
    have hd' : d' ∈ D.chords := mem_chords_of_ends_subset hD hW (pair_subset ht₁ ht₂)
    obtain ⟨rfl, rfl⟩ := hp.eq_of_subsingleton hD (ha.1 c (.refl c) b) hd hd'
      ⟨hWne _ hg.1 _ ht₁, hf₁.symm, hf₂.symm⟩
    exact ⟨W, hon hW (pair_subset ht₁ ht₂), hWf,
      hgap (pair_subset ht₁ ht₂) (Or.inr (ha.1.of_partner hc hd hp))⟩
  · -- a pair goes on to a pair
    have hVe : c.ends = V := by
      rcases hVc with ⟨e, -, -, rfl⟩ | ⟨γ, n, hγ, rfl⟩
      · exact eq_of_subset_of_ncard_le hcV (by rw [c.ncard_ends, e.ncard_ends]) (toFinite _)
      · refine (ha ⟨(hg.2.2.resolve_left ?_) c rfl, γ, n, hγ, hcV⟩).elim
        rw [ncard_slots hD]
        have := hγ.2
        intro h
        have h0 := ncard_slots hD γ 0
        omega
    subst hVe
    refine ⟨d.ends, hon (Or.inl ⟨d, hd, fun h => ha (h.of_partner hD hd hc hp.symm), rfl⟩)
      Subset.rfl, ?_, hgap Subset.rfl (Or.inl d.ncard_ends)⟩
    simp only [cellFaces, Chord.ends, image_pair, hp.2.1, hp.2.2]

end SkeinStructure.Guts.DiscSystem

end
