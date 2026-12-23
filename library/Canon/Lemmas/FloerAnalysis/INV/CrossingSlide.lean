/-
Free stabilisations on the two sides of a lower circle are joined by moves.
-/
import Canon.Lemmas.FloerAnalysis.BP.BandTranslate
import Canon.Lemmas.FloerAnalysis.BP.FingerMoves
import Canon.Lemmas.FloerAnalysis.INV.BandPants
import Canon.Lemmas.FloerAnalysis.INV.FreeJoined
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness

/-!
# Crossing a lower circle

Near a point of a lower circle off the upper circles the free stabilisations of an admissible
diagram on the two sides are joined: the circle is slid over the small lower circle of the free
disc, which leaves it translated beyond the disc, the disc is pushed past the old place of the
circle, and the circle is moved back.  The translate is small, so that the diagram in between is
admissible.

## Main results

* `FloerAnalysis.INV.freeJoined_of_slide`: the handleslide.
* `FloerAnalysis.INV.freeJoined_of_isotopy`: the isotopy.
* `FloerAnalysis.INV.exists_nhds_freeJoined`: the points near a point of a lower circle.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

open Isotopy (IsBand)
open BP (IsFreeDisc IsLowerFamily withLower bandTranslate)

variable {X : PointedDiagram} {j : Fin X.d} {G : ℝ × ℝ → X.Surface} {σ δ : ℝ}

/-- Band coordinates with the angles moved. -/
theorem isBand_shift {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {G : ℝ × ℝ → S} (hG : IsBand G) (s : ℝ) : IsBand fun p => G (p.1 + s, p.2) := by
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + s, p.2)
  have hA : ContDiff ℝ ∞ A := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hd : ∀ p, Bijective (fderiv ℝ A p) := fun p => by
    have h : HasFDerivAt A (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
      have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const s).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
      simpa using this
    rw [h.fderiv]
    exact bijective_id
  refine ⟨hG.contMDiff.comp hA.contMDiff, fun u t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · show G (u + 2 * Real.pi + s, t) = G (u + s, t)
    rw [add_right_comm, hG.periodic]
  · exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hA.contMDiff y)
        (by rw [mfderiv_eq_fderiv]; exact hd p)) (hG.isLocalDiffeomorphAt (A p) hp)
  · obtain ⟨h1, k, hk⟩ := hG.injective (p.1 + s, p.2) (q.1 + s, q.2) hp hq h
    exact ⟨h1, k, by simpa using hk⟩

/-- The points of a band at a height other than those of the marks on it avoid the marks. -/
theorem notMem_marks_translate (hG : IsBand G)
    (hoff : ∀ p : ℝ × ℝ, |p.2| < 1 →
      G p ∉ range X.w ∧ ∀ i, i ≠ j → G p ∉ range (X.lower i))
    {γ : Circle → X.Surface} {c : ℝ} (hc : |c| < 1) (hγ : range γ = range fun θ => G (θ, c))
    {p : ℝ × ℝ} (hp : |p.2| < 1) (hpc : p.2 ≠ c) (hu : G p ∉ ⋃ l, range (X.upper l)) :
    G p ∉ (⋃ i, range (update X.lower j γ i)) ∪ (⋃ l, range (X.upper l)) ∪ range X.w := by
  rintro ((h | h) | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases eq_or_ne i j with rfl | hij
    · rw [update_self, hγ] at hi
      obtain ⟨θ, he⟩ := hi
      exact hpc (hG.injective p (θ, c) hp hc he.symm).1
    · rw [update_of_ne hij] at hi
      exact (hoff p hp).2 i hij hi
  · exact hu h
  · exact (hoff p hp).1 h

/-- **The slide.**  Where the upper circles miss a short piece of a band, the free stabilisation
in the piece between a lower circle and its translate is joined to the one after the translation. -/
theorem freeJoined_of_slide (hX : X.IsAdmissible) (hG : IsBand G)
    (hcore : (range fun s => G (s, 0)) = range (X.lower j))
    (hoff : ∀ p : ℝ × ℝ, |p.2| < 1 →
      G p ∉ range X.w ∧ ∀ i, i ≠ j → G p ∉ range (X.lower i))
    (hσ : 0 < σ) (hσ1 : σ < 1 / 4) (hδ : 0 < δ)
    (hu : ∀ p ∈ Icc (-δ) δ ×ˢ Ioo 0 σ, G p ∉ ⋃ l, range (X.upper l))
    (hγ : IsLowerFamily X (update X.lower j (bandTranslate hG σ)))
    (hY : (withLower X _ hγ).IsAdmissible) :
    FreeJoined X (G (0, σ * (15 / 22))) (withLower X _ hγ) (G (0, σ * (15 / 22))) := by
  obtain ⟨U, P, ψ, O, hUo, hsub, hinj, hPsm, hPd, h3, h4, h1, hband, h0, hψ, hball, hdisc, hψ0⟩ :=
    exists_bandPants hG hσ hσ1 hδ
  have hav : ∀ (γ : Circle → X.Surface) (c : ℝ), c ∉ Ioo 0 σ → |c| < 1 →
      (range γ = range fun θ => G (θ, c)) →
      Disjoint (ψ '' closedBall (0 : ℂ) 2)
        ((⋃ i, range (update X.lower j γ i)) ∪ (⋃ l, range (X.upper l)) ∪ range X.w) := by
    intro γ c hc hc1 hγc
    refine disjoint_left.2 fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := hdisc hx
    exact notMem_marks_translate hG hoff hc1 hγc
      (by rw [abs_of_pos hp.2.1]; linarith [hp.2.2]) (fun e => hc (e ▸ hp.2)) (hu p hp)
  have hf : IsFreeDisc X ∅ (G (0, σ * (15 / 22))) ψ O := by
    refine ⟨finite_empty, hψ, hball, hψ0, ?_⟩
    have := hav (X.lower j) 0 (fun h => lt_irrefl _ h.1) (by simp) hcore.symm
    simpa [BP.obstacles] using this
  have hf' : IsFreeDisc (withLower X _ hγ) ∅ (G (0, σ * (15 / 22))) ψ O := by
    refine ⟨finite_empty, hψ, hball, hψ0, ?_⟩
    have := hav (bandTranslate hG σ) σ (fun h => lt_irrefl _ h.2)
      (by rw [abs_of_pos hσ]; linarith) (BP.range_bandTranslate hG σ)
    simpa [BP.obstacles] using this
  have hband' : ∀ x ∈ P '' Manifold3.discWithHoles 2,
      x ∉ range X.w ∧ ∀ i, i ≠ j → x ∉ range (X.lower i) := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hband hx
    exact hoff p (by rw [abs_of_nonneg hp.2.1]; linarith [hp.2.2])
  have hw : range hf'.stabilised.w = range hf.stabilised.w := by rw [hf.range_w, hf'.range_w]
  refine FreeJoined.of_isMove hX hY hf hf' (z := ∅) (z' := ∅) (Or.inr (Or.inr (Or.inl
    ⟨Diffeomorph.refl 𝓘(ℂ) _ _, by simp [hw], image_empty _, Or.inr ⟨?_, ?_⟩⟩)))
  · show range (range ∘ hf.stabilised.upper) = range (range ∘ hf'.stabilised.upper)
    rw [hf.range_upper, hf'.range_upper]
  show IsSmoothHandleslide _ (Fin.cons (BP.discCircle ψ (-(1 / 2))) X.lower)
    (Fin.cons (BP.discCircle ψ (-(1 / 2))) (update X.lower j (bandTranslate hG σ)))
  refine ⟨Equiv.refl _, 0, j.succ, (Fin.succ_ne_zero j).symm, fun l hl => ?_, U, P, hUo, hsub,
    hinj, hPsm, hPd, ?_, fun l hl0 hlj => ?_, ?_⟩
  · induction l using Fin.cases with
    | zero => rfl
    | succ i => simp [update_of_ne (fun e : i = j => hl (e ▸ rfl))]
  · refine disjoint_left.2 fun x hx hx' => ?_
    rw [union_empty, hf'.range_w] at hx'
    rcases hx' with rfl | hx'
    · exact h0 hx
    · exact (hband' x hx).1 hx'
  · induction l using Fin.cases with
    | zero => exact absurd rfl hl0
    | succ i =>
      exact disjoint_left.2 fun x hx hx' =>
        (hband' x hx).2 i (fun e => hlj (e ▸ rfl)) (by simpa using hx')
  · simp only [Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ, update_self]
    rw [h3, h4, h1, hcore, BP.range_bandTranslate]
    ext A
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto

/-- **The isotopy.**  The free stabilisation on the other side is not disturbed by the
translation. -/
theorem freeJoined_of_isotopy (hX : X.IsAdmissible) (hG : IsBand G)
    (hcore : (range fun s => G (s, 0)) = range (X.lower j))
    (hoff : ∀ p : ℝ × ℝ, |p.2| < 1 →
      G p ∉ range X.w ∧ ∀ i, i ≠ j → G p ∉ range (X.lower i))
    (hσ : 0 < σ) (hσ1 : σ < 1)
    (hγ : IsLowerFamily X (update X.lower j (bandTranslate hG σ)))
    (hY : (withLower X _ hγ).IsAdmissible) {q : X.Surface} {N : Set X.Surface} (hN : N ∈ 𝓝 q)
    (hq : q ∉ marks X) (hNband : Disjoint N (G '' (univ ×ˢ Icc 0 σ))) :
    FreeJoined X q (withLower X _ hγ) q := by
  obtain ⟨ψ, O, h, hsub⟩ := exists_freeDisc hq hN
  have hγsub : (⋃ i, range (update X.lower j (bandTranslate hG σ) i)) ⊆
      (⋃ i, range (X.lower i)) ∪ G '' (univ ×ˢ Icc 0 σ) := iUnion_subset fun i => by
    rcases eq_or_ne i j with rfl | hij
    · rw [update_self, BP.range_bandTranslate]
      rintro _ ⟨θ, rfl⟩
      exact Or.inr ⟨(θ, σ), ⟨mem_univ _, hσ.le, le_rfl⟩, rfl⟩
    · rw [update_of_ne hij]
      exact subset_union_of_subset_left (subset_iUnion (fun i => range (X.lower i)) i) _
  have h' : IsFreeDisc (withLower X _ hγ) ∅ q ψ O := by
    refine ⟨finite_empty, h.isDisc, h.subset, h.centre, disjoint_left.2 fun x hx hobs => ?_⟩
    rcases hobs with ((hl | hu) | hw) | hz
    · rcases hγsub hl with hl | hl
      · exact disjoint_left.1 h.avoids hx (Or.inl (Or.inl (Or.inl hl)))
      · exact disjoint_left.1 hNband (hsub hx) hl
    · exact disjoint_left.1 h.avoids hx (Or.inl (Or.inl (Or.inr hu)))
    · exact disjoint_left.1 h.avoids hx (Or.inl (Or.inr hw))
    · exact hz.1.elim
  have hempty : (∅ : Set X.Surface) \ {q} = ∅ := empty_sdiff _
  have hf := h.isFingerDisc
  have hf' : BP.IsFingerDisc (withLower X _ hγ) (∅ \ {q}) ψ O := h'.isFingerDisc
  have hmk : range hf.stabilised.w ∪ hf.points ∪ range (BP.discCircle ψ (-(1 / 2))) ⊆
      range X.w ∪ ψ '' closedBall (0 : ℂ) 2 := by
    refine union_subset (union_subset ?_ ?_) ?_
    · rw [hf.range_w]
      exact insert_subset (Or.inr (mem_image_of_mem ψ (mem_closedBall_self zero_le_two)))
        subset_union_left
    · rintro x ((rfl | rfl) | hx)
      · exact Or.inr (mem_image_of_mem ψ (by simp))
      · exact Or.inr (mem_image_of_mem ψ (by simp))
      · exact hx.1.elim
    · rw [BP.range_discCircle]
      exact (image_mono (BP.ball_half_subset (c := -(1 / 2)) (by simp)).2.1).trans
        subset_union_right
  refine FreeJoined.of_isMove hX hY h h' (z := hf.points) (z' := hf'.points)
    (hf.moveStep_lower hf' (by simp [hempty]) ?_)
  refine BP.isSmoothCircleIsotopy_translate hG hcore (fun p hp => (hoff p hp).2) hσ hσ1
    (fun θ a ha hmem => ?_) fun i hi => disjoint_left.2 fun x hx hmem => ?_
  · rcases hmk hmem with hw | hd
    · exact (hoff (θ, a) (by rw [abs_of_nonneg ha.1]; linarith [ha.2])).1 hw
    · exact disjoint_left.1 hNband (hsub hd) ⟨(θ, a), ⟨mem_univ _, ha⟩, rfl⟩
  · rcases hmk hmem with ⟨m, rfl⟩ | hd
    · exact X.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, hx⟩))
    · exact disjoint_left.1 h.avoids hd (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx⟩))))

/-- A translate to a small height leaves the diagram admissible. -/
theorem isAdmissible_translate (hG : IsBand G)
    (hcore : (range fun s => G (s, 0)) = range (X.lower j))
    (hoff : ∀ p : ℝ × ℝ, |p.2| < 1 →
      G p ∉ range X.w ∧ ∀ i, i ≠ j → G p ∉ range (X.lower i))
    {Q : Set X.Surface} (hQ : Q.Finite)
    (hwit : Isotopy.IsCircleWitness (range X.w) Q X.lower X.upper)
    (hGQ : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ Q) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hγ : IsLowerFamily X (update X.lower j (bandTranslate hG σ))) :
    (withLower X _ hγ).IsAdmissible := by
  have hiso := BP.isSmoothCircleIsotopy_translate hG hcore (avoid := range X.w ∪ Q)
    (fun p hp => (hoff p hp).2) hσ hσ1 (fun θ a ha hmem => by
      have h1 : |((θ, a) : ℝ × ℝ).2| < 1 := by rw [abs_of_nonneg ha.1]; linarith [ha.2]
      exact hmem.elim (hoff (θ, a) h1).1 (hGQ (θ, a) h1))
    fun i _ => disjoint_right.2 fun x hx hxi =>
      disjoint_left.1 hwit.1 hx (Or.inl (mem_iUnion.2 ⟨i, hxi⟩))
  exact Isotopy.IsCircleWitness.isAdmissible (D := withLower X _ hγ)
    ((hwit.symm.move ((finite_range X.w).union hQ).isClosed Subset.rfl hiso).symm)

/-- **Crossing.**  Near a point of a lower circle off the upper circles all points off the marks
are free joined. -/
theorem exists_nhds_freeJoined (hX : X.IsAdmissible) {x : X.Surface}
    (hx : x ∈ range (X.lower j)) (hxu : x ∉ ⋃ l, range (X.upper l)) :
    ∃ N ∈ 𝓝 x, ∀ p ∈ N, ∀ q ∈ N, p ∉ marks X → q ∉ marks X → FreeJoined X p X q := by
  obtain ⟨Q, hQ, hwit⟩ := Isotopy.exists_isCircleWitness hX
  obtain ⟨G₀, hG₀, hcore₀, hoff₀⟩ := BP.exists_band_of_lower X j hQ.isClosed
    (disjoint_right.2 fun y hy hyj => disjoint_left.1 hwit.1 (Or.inr hy)
      (Or.inl (mem_iUnion.2 ⟨j, hyj⟩)))
  obtain ⟨s, hs⟩ : x ∈ range fun s => G₀ (s, 0) := hcore₀.symm ▸ hx
  set G : ℝ × ℝ → X.Surface := fun p => G₀ (p.1 + s, p.2) with hGdef
  have hG : IsBand G := isBand_shift hG₀ s
  have hcore : (range fun u => G (u, 0)) = range (X.lower j) := by
    rw [← hcore₀]
    exact (Equiv.addRight s).surjective.range_comp fun u => G₀ (u, 0)
  have hoff : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ range X.w ∧ ∀ i, i ≠ j → G p ∉ range (X.lower i) :=
    fun p hp => (hoff₀ (p.1 + s, p.2) hp).2
  have hGQ : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ Q := fun p hp => (hoff₀ (p.1 + s, p.2) hp).1
  have hx0 : G (0, 0) = x := by simpa [hGdef] using hs
  have hopen : IsOpen (⋃ l, range (X.upper l))ᶜ :=
    (isClosed_iUnion_of_finite fun l => (X.isClosed_circles l).2).isOpen_compl
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1
    (hG.contMDiff.continuous.continuousAt.preimage_mem_nhds (x := (0, 0))
      (hopen.mem_nhds (hx0.symm ▸ hxu)))
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  have hu : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → G p ∉ ⋃ l, range (X.upper l) := fun p h1 h2 => by
    refine hεu (show dist p (0, 0) < ε from ?_)
    have := min_le_left (ε / 2) (1 / 4)
    rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs]
    exact ⟨by linarith, by linarith⟩
  set box : Set ℝ → Set X.Surface := fun J => G '' (Ioo (-δ) δ ×ˢ J)
  have hbox : ∀ {J : Set ℝ}, IsOpen J → J ⊆ Ioo (-δ) δ → IsOpen (box J) := fun hJ hsub =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt (isOpen_Ioo.prod hJ) fun p hp =>
      hG.isLocalDiffeomorphAt p ((abs_lt.2 (hsub hp.2)).trans_le (by linarith))
  have hconn : ∀ {J : Set ℝ}, Convex ℝ J → IsPreconnected (box J) := fun hJ =>
    ((convex_Ioo _ _).prod hJ).isPreconnected.image G hG.contMDiff.continuous.continuousOn
  have hσex := BP.exists_small_height hG
    (b := X.upper) (fun l => (X.upper_isSmoothEmbedding l).contMDiff) (σ₀ := δ) hδ (by linarith)
  obtain ⟨σ, ⟨hσ, hσδ⟩, htr⟩ := hσex
  have hσ1 : |σ| < 1 / 4 := by rw [abs_of_pos hσ]; linarith
  have hγ := BP.isLowerFamily_translate hG hcore hoff hσ1 htr
  have hY := isAdmissible_translate hG hcore hoff hQ hwit hGQ hσ (by linarith) hγ
  have hoffmarks : ∀ p : ℝ × ℝ, p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ → p.2 ≠ 0 → G p ∉ marks X :=
    fun p hp h0 => by
      have := notMem_marks_translate hG hoff (γ := X.lower j) (c := 0) (by simp) hcore.symm
        ((abs_lt.2 hp.2).trans_le (by linarith)) h0
        (hu p (abs_lt.2 hp.1).le (abs_lt.2 hp.2).le)
      simpa [marks] using this
  have hmid : ∀ p : ℝ × ℝ, p ∈ Ioo (-δ) δ ×ˢ Ioo (-σ) σ → G p ∉ marks (withLower X _ hγ) :=
    fun p hp => notMem_marks_translate hG hoff (c := σ) (hσ1.trans (by norm_num))
      (BP.range_bandTranslate hG σ) (by
        rw [abs_lt]; constructor <;> linarith [hp.2.1, hp.2.2])
      hp.2.2.ne (hu p (abs_lt.2 hp.1).le (abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩))
  set p₀ : X.Surface := G (0, σ * (15 / 22))
  set q₀ : X.Surface := G (0, -(σ / 2))
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hp₀ : p₀ ∈ box (Ioo 0 δ) := ⟨_, ⟨h0, by positivity, by linarith⟩, rfl⟩
  have hq₀ : q₀ ∈ box (Ioo (-δ) 0) := ⟨_, ⟨h0, by linarith, by linarith⟩, rfl⟩
  have hside : ∀ J : Set ℝ, IsOpen J → Convex ℝ J → J ⊆ Ioo (-δ) δ → (0 : ℝ) ∉ J →
      ∀ a ∈ box J, ∀ b ∈ box J, FreeJoined X a X b := fun J hJ hJc hJs hJ0 a ha b hb =>
    FreeJoined.of_isPreconnected hX (hbox hJ hJs) (hconn hJc) (disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact hoffmarks p ⟨hp.1, hJs hp.2⟩ fun e => hJ0 (e ▸ hp.2))) ha hb
  have hcross : FreeJoined X p₀ X q₀ := by
    have h1 : FreeJoined X p₀ (withLower X _ hγ) p₀ :=
      freeJoined_of_slide hX hG hcore hoff hσ (by linarith) hδ (fun p hp => hu p
        (abs_le.2 hp.1) (by rw [abs_of_pos hp.2.1]; linarith [hp.2.2])) hγ hY
    have hm1 : p₀ ∈ G '' (Ioo (-δ) δ ×ˢ Ioo (-σ) σ) :=
      ⟨_, ⟨h0, by linarith, by linarith⟩, rfl⟩
    have hm2 : q₀ ∈ G '' (Ioo (-δ) δ ×ˢ Ioo (-σ) σ) :=
      ⟨_, ⟨h0, by linarith, by linarith⟩, rfl⟩
    have h2 : FreeJoined (withLower X _ hγ) p₀ (withLower X _ hγ) q₀ :=
      FreeJoined.of_isPreconnected hY (hbox isOpen_Ioo (Ioo_subset_Ioo (by linarith) hσδ.le))
        (hconn (convex_Ioo _ _)) (disjoint_left.2 (by rintro _ ⟨p, hp, rfl⟩; exact hmid p hp))
        hm1 hm2
    have h3 : FreeJoined X q₀ (withLower X _ hγ) q₀ := by
      refine freeJoined_of_isotopy hX hG hcore hoff hσ (by linarith) hγ hY
        ((hbox isOpen_Ioo (Ioo_subset_Ioo le_rfl hδ.le)).mem_nhds hq₀)
        (hoffmarks _ ⟨h0, by linarith, by linarith⟩ (by linarith : -(σ / 2) ≠ 0)) ?_
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
      have := (hG.injective q p (by rw [abs_of_nonneg hq.2.1]; linarith [hq.2.2])
        (by rw [abs_lt]; constructor <;> linarith [hp.2.1, hp.2.2]) he).1
      linarith [hq.2.1, hp.2.2]
    exact (h1.trans (hmid _ ⟨h0, by linarith, by linarith⟩) h2).trans
      (hmid _ ⟨h0, by linarith, by linarith⟩) h3.symm
  refine ⟨box (Ioo (-δ) δ), (hbox isOpen_Ioo Subset.rfl).mem_nhds ⟨(0, 0), ⟨h0, h0⟩, hx0⟩,
    fun a ha b hb hma hmb => ?_⟩
  have hhalf : ∀ a ∈ box (Ioo (-δ) δ), a ∉ marks X →
      FreeJoined X a X p₀ := fun a ⟨p, hp, he⟩ hma => by
    subst he
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact (hside _ isOpen_Ioo (convex_Ioo _ _) (Ioo_subset_Ioo le_rfl hδ.le)
        (fun h' => lt_irrefl _ h'.2) _ ⟨p, ⟨hp.1, hp.2.1, h⟩, rfl⟩ _ hq₀).trans
          (hoffmarks _ ⟨h0, by linarith, by linarith⟩ (by linarith : -(σ / 2) ≠ 0)) hcross.symm
    · refine absurd (Or.inl (Or.inl (mem_iUnion.2 ⟨j, ?_⟩))) hma
      rw [← hcore]
      exact ⟨p.1, by rw [← h]⟩
    · exact hside _ isOpen_Ioo (convex_Ioo _ _) (Ioo_subset_Ioo (by linarith) le_rfl)
        (fun h' => lt_irrefl _ h'.1) _ ⟨p, ⟨hp.1, h, hp.2.2⟩, rfl⟩ _ hp₀
  exact (hhalf a ha hma).trans (hoffmarks _ ⟨h0, by linarith, by linarith⟩ (by positivity))
    (hhalf b hb hmb).symm

end FloerAnalysis.INV

end
