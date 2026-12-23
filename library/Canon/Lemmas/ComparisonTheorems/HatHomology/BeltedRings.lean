/-
Diagrams with belted tubes as diagrams with round pairs.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.BeltedTube
import Canon.Lemmas.ComparisonTheorems.HatHomology.RoundPair
import Canon.Lemmas.ComparisonTheorems.HatHomology.TubeSum
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry

/-!
# The rings of belted tubes

A chain of belted tubes puts its belts into disjoint rings, one in each tube.  Without the belts and
one of the two basepoints of each ring, the diagram has the circles of the diagram that the chain
starts from.  Hence it comes by round pairs from the diagram with the tubes alone.

## Main definitions

* `ComparisonTheorems.HatHomology.HasBelts`: a diagram with belts in rings.

## Main results

* `ComparisonTheorems.HatHomology.IsBeltedChain.exists_isTubeSum`: belted tubes are round pairs in the
  tubes.
-/

open Set Metric Function Topology Manifold3
open scoped Manifold ContDiff

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP FloerAnalysis.Link FurtherNotions.KnotFloer

section Ring

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {φ : ℂ → S}

/-- A disc of radius two is a ring without its centre. -/
theorem isRing_of_isDisc {O : Set ℂ} (hφ : IsDisc φ O) (hO : closedBall 0 2 ⊆ O) : IsRing φ :=
  ⟨O, hO, hφ.mono (hφ.isOpen.sdiff isClosed_singleton) sdiff_subset⟩

/-- A partial diffeomorphism that preserves orientation carries rings. -/
theorem IsRing.comp (hφ : IsRing φ) {f : OpenPartialHomeomorph S S'}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source) (ho : IsOrientationPreservingOn f f.source)
    (hsub : φ '' (closedBall 0 2 \ {0}) ⊆ f.source) : IsRing (f ∘ φ) := by
  obtain ⟨O, hO, hφ⟩ := hφ
  have he : ({0} ∪ ((O \ {0}) ∩ φ ⁻¹' f.source)) \ {0} = (O \ {0}) ∩ φ ⁻¹' f.source := by
    ext z
    simp only [mem_sdiff, mem_union, mem_singleton_iff, mem_inter_iff]
    tauto
  refine ⟨{0} ∪ ((O \ {0}) ∩ φ ⁻¹' f.source), fun z hz => ?_, ?_⟩
  · by_cases h0 : z = 0
    · exact Or.inl h0
    · exact Or.inr ⟨⟨hO hz, h0⟩, hsub (mem_image_of_mem φ ⟨hz, h0⟩)⟩
  · rw [he]
    refine ⟨hφ.contMDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen f.open_source,
      hf.comp (hφ.contMDiffOn.mono inter_subset_left) fun z hz => hz.2,
      fun z hz z' hz' h => hφ.injOn hz.1 hz'.1 (f.injOn hz.2 hz'.2 h), fun z hz => ?_⟩
    exact det_mfderiv_comp_pos (hφ.mdifferentiableAt hz.1)
      ((hf.contMDiffAt (f.open_source.mem_nhds hz.2)).mdifferentiableAt (by simp))
      (hφ.det_pos z hz.1) (ho _ hz.2)

end Ring

variable {k : ℕ}

/-- The diagram `Q` is `T` with belted tubes at the basepoints of the pairs in `s`, and the rings
`φ` are halves of these tubes, which hold the belts. -/
structure HasBelts (T Q : LinkPointed k) (s : Finset (Fin k))
    (F : OpenPartialHomeomorph T.D.Surface Q.D.Surface) {m : ℕ} (φ : Fin m → ℂ → Q.D.Surface) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F F.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F.symm F.target
  isOrientationPreservingOn : IsOrientationPreservingOn F F.source
  source_eq : F.source = (T.w '' s)ᶜ
  w_eq : ∀ i ∉ s, Q.w i = F (T.w i)
  z_eq : Q.z = F ∘ T.z
  isRing : ∀ t, IsRing (φ t)
  pairwise_disjoint : Pairwise fun t t' =>
    Disjoint (φ t '' (closedBall 0 2 \ {0})) (φ t' '' (closedBall 0 2 \ {0}))
  range_lower : range (range ∘ Q.D.lower) = (range fun i => range (F ∘ T.D.lower i)) ∪
    range fun t => range (discCircle (φ t) (-(1 / 2)))
  range_upper : range (range ∘ Q.D.upper) = (range fun i => range (F ∘ T.D.upper i)) ∪
    range fun t => range (discCircle (φ t) (1 / 2))
  image_w : Q.w '' s = (range fun t => φ t 1) ∪ range fun t => φ t (-1)
  disjoint : ∀ t, Disjoint (φ t '' (closedBall 0 2 \ {0}))
    (F '' (circleSet T.D.lower ∪ circleSet T.D.upper) ∪ Q.w '' (s : Set (Fin k))ᶜ ∪ range Q.z)
  disjoint_symm : ∀ y ∉ F '' (circleSet T.D.lower ∪ circleSet T.D.upper),
    Disjoint (connectedComponentIn (F '' (circleSet T.D.lower ∪ circleSet T.D.upper))ᶜ y)
      (Q.w '' (s : Set (Fin k))ᶜ ∪ range fun t => φ t (-1)) →
    y ∈ F.target ∧ Disjoint
      (connectedComponentIn (circleSet T.D.lower ∪ circleSet T.D.upper)ᶜ (F.symm y)) (range T.w)
  disjoint_image : ∀ x ∉ circleSet T.D.lower ∪ circleSet T.D.upper,
    Disjoint (connectedComponentIn (circleSet T.D.lower ∪ circleSet T.D.upper)ᶜ x) (range T.w) →
    Disjoint (connectedComponentIn (F '' (circleSet T.D.lower ∪ circleSet T.D.upper))ᶜ (F x))
      (Q.w '' (s : Set (Fin k))ᶜ ∪ range fun t => φ t (-1))

/-- A diagram has no belts at first. -/
theorem hasBelts_refl (T : LinkPointed k) :
    HasBelts T T ∅ (OpenPartialHomeomorph.refl T.D.Surface) (Fin.elim0 : Fin 0 → _) where
  contMDiffOn := contMDiffOn_id
  contMDiffOn_symm := contMDiffOn_id
  isOrientationPreservingOn x _ := by
    rw [show ⇑(OpenPartialHomeomorph.refl T.D.Surface) = id from rfl, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  source_eq := by simp
  w_eq i _ := rfl
  z_eq := rfl
  isRing t := t.elim0
  pairwise_disjoint t := t.elim0
  range_lower := by simp; rfl
  range_upper := by simp; rfl
  image_w := by simp
  disjoint t := t.elim0
  disjoint_symm y hy h := ⟨mem_univ y, by simpa using h⟩
  disjoint_image x hx h := by simpa using h

/-- A connected set off the circles with a basepoint outside the belts misses the rings. -/
theorem HasBelts.disjoint_ring {T Q : LinkPointed k} {s : Finset (Fin k)}
    {F : OpenPartialHomeomorph T.D.Surface Q.D.Surface} {m : ℕ} {φ : Fin m → ℂ → Q.D.Surface}
    (h : HasBelts T Q s F φ) {V : Set Q.D.Surface} (hV : IsPreconnected V)
    (hVc : Disjoint V (⋃ i, range (Q.D.lower i))) {i : Fin k} (hi : i ∉ s) (hiV : Q.w i ∈ V)
    (t : Fin m) : Disjoint V (φ t '' (closedBall 0 2 \ {0})) := by
  refine disjoint_right.2 ?_
  rintro _ ⟨z, hz, rfl⟩ hzV
  have hc : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
  -- the part of the ring off its lower circle is off the lower circles
  have hoff : ∀ v ∈ closedBall (0 : ℂ) 2 \ {0}, v ∉ sphere (-(1 / 2) : ℂ) 1 →
      φ t v ∉ ⋃ i, range (Q.D.lower i) := by
    intro v hv hvs hn
    rw [← sUnion_range, show (range fun i => range (Q.D.lower i)) = _ from h.range_lower] at hn
    obtain ⟨_, ⟨i, rfl⟩ | ⟨t', rfl⟩, hn⟩ := hn
    · obtain ⟨u, hu⟩ := hn
      exact disjoint_left.1 (h.disjoint t) (mem_image_of_mem _ hv)
        (Or.inl (Or.inl ⟨_, Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩), hu⟩))
    · by_cases ht : t = t'
      · subst ht
        obtain ⟨u, hu, he⟩ := (range_discCircle (φ t) _).le hn
        have hu' := sphere_subset_ring hc hu
        exact hvs ((h.isRing t).injOn ⟨ball_subset_closedBall hu'.1, hu'.2⟩ hv he ▸ hu)
      · exact disjoint_left.1 (h.pairwise_disjoint ht) (mem_image_of_mem _ hv)
          (range_discCircle_subset _ hc hn)
  have hcont : ContinuousOn (φ t) (closedBall 0 2 \ {0}) := by
    obtain ⟨O, hO, hφ⟩ := h.isRing t
    exact hφ.contMDiffOn.continuousOn.mono (sdiff_subset_sdiff_left hO)
  have hside : ∀ T ⊆ closedBall (0 : ℂ) 2 \ {0}, IsPreconnected T →
      Disjoint T (sphere (-(1 / 2)) 1) → z ∈ T → ∀ v ∈ T,
        φ t v ∈ connectedComponentIn (⋃ i, range (Q.D.lower i))ᶜ (φ t z) := by
    intro T hT hTc hTs hzT v hv
    refine (hTc.image (φ t) (hcont.mono hT)).subset_connectedComponentIn (mem_image_of_mem _ hzT)
      ?_ (mem_image_of_mem _ hv)
    rintro _ ⟨u, hu, rfl⟩
    exact hoff u (hT hu) (disjoint_left.1 hTs hu)
  obtain ⟨ε, hε, hεz⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      φ t ε ∈ connectedComponentIn (⋃ i, range (Q.D.lower i))ᶜ (φ t z) := by
    have hzs : z ∉ sphere (-(1 / 2) : ℂ) 1 := fun hn => by
      have h1 : φ t z ∈ range (discCircle (φ t) (-(1 / 2))) :=
        (range_discCircle (φ t) _).ge (mem_image_of_mem _ hn)
      obtain ⟨j, hj⟩ := h.range_lower.ge (Or.inr ⟨t, rfl⟩)
      exact disjoint_left.1 hVc hzV (mem_iUnion.2 ⟨j, hj.ge h1⟩)
    by_cases hzb : z ∈ ball (-(1 / 2) : ℂ) 1
    · refine ⟨-1, Or.inr rfl, hside _ (fun v hv => ⟨?_, hv.2⟩)
        (isPreconnected_ball_diff_singleton hc)
        (sphere_disjoint_ball.symm.mono_left sdiff_subset) ⟨hzb, hz.2⟩ _
        (by norm_num [Complex.dist_eq])⟩
      exact ball_subset_closedBall (ball_subset_ball' (by rw [dist_zero_right, hc]; norm_num) hv.1)
    · refine ⟨1, Or.inl rfl, hside _ (fun v hv => ⟨hv.1, ?_⟩) (isPreconnected_diff_closedBall hc
        (convex_closedBall (0 : ℂ) 2).isPreconnected ball_subset_closedBall)
        (disjoint_left.2 fun v hv hv' => hv.2 (sphere_subset_closedBall hv'))
        ⟨hz.1, fun hn => hzs (le_antisymm hn (not_lt.1 hzb))⟩ _ (by norm_num [Complex.dist_eq])⟩
      rintro rfl
      exact hv.2 (by norm_num)
  -- two basepoints in one component
  obtain ⟨l, hl, hle⟩ := h.image_w.ge (show φ t ε ∈ _ from by
    rcases hε with rfl | rfl
    exacts [Or.inl ⟨t, rfl⟩, Or.inr ⟨t, rfl⟩])
  obtain ⟨m₁, hm₁⟩ := Q.range_w.le (mem_range_self i)
  obtain ⟨m₂, hm₂⟩ := Q.range_w.le (mem_range_self l)
  refine hi (Q.w_injective (hm₁.symm.trans ((congrArg Q.D.w ((Q.D.lower_component (φ t z)
    (disjoint_left.1 hVc hzV)).unique ?_ ?_)).trans hm₂)) ▸ hl)
  · rw [hm₁]
    exact hV.subset_connectedComponentIn hzV (fun x hx => disjoint_left.1 hVc hx) hiV
  · rw [hm₂, hle]
    exact hεz

/-- **One more belted tube.** -/
theorem HasBelts.step {T Q Q' : LinkPointed k} {s : Finset (Fin k)}
    {F : OpenPartialHomeomorph T.D.Surface Q.D.Surface} {m : ℕ} {φ : Fin m → ℂ → Q.D.Surface}
    (h : HasBelts T Q s F φ) {i j : Fin k} (hi : i ∉ s) (hj : j ∉ s)
    {f : OpenPartialHomeomorph Q.D.Surface Q'.D.Surface} {ψ : ℂ → Q.D.Surface}
    (hb : IsBelted Q Q' i j f ψ) :
    HasBelts T Q' (insert i (insert j s)) (F.trans f)
      (Fin.cons (f ∘ ψ) fun t => f ∘ φ t : Fin (m + 1) → ℂ → Q'.D.Surface) := by
  obtain ⟨b, ν, hT, hbi, hbj, hbψ, hbd⟩ := hb.exists_isTube
  obtain ⟨O, hψ, hO⟩ := hb.exists_isDisc
  set A := circleSet T.D.lower ∪ circleSet T.D.upper with hA
  have hfs : f.source = {Q.w i, Q.w j}ᶜ := by
    rw [hT.source_eq]
    congr 1
    ext x
    simp [hbi, hbj, or_comm]
  have hij : Q.w i ≠ Q.w j := fun e => hb.ne (Q.w_injective e)
  -- the disc, its centre apart, and the old rings are in the source
  have hψs : ψ '' (closedBall 0 2 \ {0}) ⊆ f.source := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hfs]
    rintro (hn | hn)
    · exact disjoint_left.1 hb.disjoint_disc ⟨z, hz.1, hn⟩ (Or.inl (Or.inr ⟨⟨i, rfl⟩, hij⟩))
    · exact hz.2 (hψ.injOn (hO hz.1) (hO (mem_closedBall_self zero_le_two))
        ((mem_singleton_iff.1 hn).trans hb.centre.symm))
  have hφs : ∀ t, φ t '' (closedBall 0 2 \ {0}) ⊆ f.source := fun t x hx => by
    rw [hfs]
    rintro (hn | hn)
    · exact disjoint_left.1 (h.disjoint t) hx (Or.inl (Or.inr ⟨i, hi, hn.symm⟩))
    · exact disjoint_left.1 (h.disjoint t) hx (Or.inl (Or.inr ⟨j, hj, hn.symm⟩))
  have hψφ : ∀ t, Disjoint (ψ '' closedBall 0 2) (φ t '' (closedBall 0 2 \ {0})) :=
    h.disjoint_ring ((convex_closedBall (0 : ℂ) 2).isPreconnected.image ψ
      (hψ.contMDiffOn.continuousOn.mono hO))
      (hb.disjoint_disc.mono_right fun x hx => Or.inl (Or.inl (Or.inl hx))) hj
      ⟨0, mem_closedBall_self zero_le_two, hb.centre⟩
  have hdis : ∀ {U V : Set Q.D.Surface}, U ⊆ f.source → V ⊆ f.source → Disjoint U V →
      Disjoint (f '' U) (f '' V) := fun {U V} hU hV hUV => disjoint_left.2 <| by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact disjoint_left.1 hUV hx (f.injOn (hV hy) (hU hx) he ▸ hy)
  have hr : ∀ (c : ℂ) {n n' : ℕ} (γ : Fin n → Circle → Q.D.Surface)
      (δ : Fin n' → Circle → T.D.Surface), range (range ∘ γ) = (range fun l => range (F ∘ δ l)) ∪
        (range fun t => range (discCircle (φ t) c)) →
      insert (range (f ∘ discCircle ψ c)) (range fun l => range (f ∘ γ l)) =
        (range fun l => range (F.trans f ∘ δ l)) ∪ range fun t => range (discCircle
          ((Fin.cons (f ∘ ψ) fun t => f ∘ φ t : Fin (m + 1) → ℂ → Q'.D.Surface) t) c) := by
    intro c n n' γ δ he
    have h1 : (range fun l => range (f ∘ γ l)) = (range fun l => range (F.trans f ∘ δ l)) ∪
        range fun t => range (f ∘ discCircle (φ t) c) := by
      rw [show (fun l => range (f ∘ γ l)) = image f ∘ (range ∘ γ) from
        funext fun l => range_comp f (γ l), range_comp, he, image_union, ← range_comp, ← range_comp]
      simp only [comp_def, ← range_comp]
      rfl
    rw [h1]
    ext V
    simp only [mem_insert_iff, mem_union, mem_range, Fin.exists_fin_succ, Fin.cons_zero,
      Fin.cons_succ]
    rw [eq_comm]
    exact or_left_comm
  -- the circles, the other basepoints and the further points
  have hFA : F '' A ⊆ (⋃ l, range (Q.D.lower l)) ∪ ⋃ l, range (Q.D.upper l) := by
    rintro _ ⟨x, hx | hx, rfl⟩ <;> obtain ⟨l, u, rfl⟩ := mem_iUnion.1 hx
    · obtain ⟨l', hl'⟩ := h.range_lower.ge (Or.inl ⟨l, rfl⟩)
      exact Or.inl (mem_iUnion.2 ⟨l', hl'.ge ⟨u, rfl⟩⟩)
    · obtain ⟨l', hl'⟩ := h.range_upper.ge (Or.inl ⟨l, rfl⟩)
      exact Or.inr (mem_iUnion.2 ⟨l', hl'.ge ⟨u, rfl⟩⟩)
  set B := F '' A ∪ Q.w '' (↑(insert i (insert j s)) : Set (Fin k))ᶜ ∪ range Q.z with hB
  have hwc : ∀ l, Q.w l ∉ (⋃ l, range (Q.D.lower l)) ∪ ⋃ l, range (Q.D.upper l) := fun l hn => by
    obtain ⟨l', hl'⟩ := Q.range_w.le (mem_range_self l)
    exact Q.D.w_notMem l' (hl' ▸ hn)
  have hzi : ∀ l, Q.z l ≠ Q.w i := fun l e => disjoint_left.1 hbd
    ⟨0, mem_ball_self one_pos, hbi⟩ (Or.inr ⟨l, e⟩)
  have hzj : ∀ l, Q.z l ≠ Q.w j := fun l e => disjoint_left.1 hb.disjoint_disc
    ⟨0, mem_closedBall_self zero_le_two, hb.centre⟩ (Or.inr ⟨l, e⟩)
  have hBs : B ⊆ f.source := by
    rw [hfs]
    rintro x ((hx | ⟨l, hl, rfl⟩) | ⟨l, rfl⟩) (hn | hn)
    · exact hwc i (hn ▸ hFA hx)
    · exact hwc j (hn ▸ hFA hx)
    · exact hl (by simp [Q.w_injective hn])
    · exact hl (by simp [Q.w_injective hn])
    · exact hzi l hn
    · exact hzj l hn
  have hAs : A ⊆ F.source := fun x hx => h.source_eq.ge fun ⟨l, _, e⟩ => by
    obtain ⟨l', hl'⟩ := T.range_w.le (mem_range_self l)
    exact T.D.w_notMem l' (hl' ▸ e ▸ hx)
  have hA₁ : IsClosed (F '' A) := (((PairData.isClosed_circleSet T.D).1.union
    (PairData.isClosed_circleSet T.D).2).isCompact.image_of_continuousOn
      (F.continuousOn.mono hAs)).isClosed
  have hFf : F.trans f '' A = f '' (F '' A) := (image_image f F A).symm
  have hνA : Disjoint (ν '' (Ioo (-1) 1 ×ˢ univ)) (f '' (F '' A)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨r, u⟩, ⟨hr, -⟩, rfl⟩ ⟨x, hx, he⟩
    have hxs : x ∈ f.source := hBs (Or.inl (Or.inl hx))
    have key : ∀ c, ∀ t ∈ Ioo (0 : ℝ) 1, f (b c (t * u)) ≠ f x := fun c t ht hn => by
      have hz : (t * u : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg ht.1.le]
        exact ht.2
      have hxb := f.injOn (hT.disc_mem_source c hz (by simpa using ht.1.ne')) hxs hn
      have hxc := hxb ▸ hFA hx
      cases c
      · obtain ⟨z, hz, hze⟩ := hbψ (mem_image_of_mem (b false) hz)
        exact disjoint_left.1 hb.disjoint_disc ⟨z, ball_subset_closedBall (ball_subset_ball
          (by norm_num) hz), hze⟩ (Or.inl (Or.inl hxc))
      · exact disjoint_left.1 hbd (mem_image_of_mem _ hz) (Or.inl (Or.inl hxc))
    rcases lt_trichotomy r 0 with h0 | rfl | h0
    · refine key false (-r) ⟨by linarith, by linarith [hr.1]⟩ ?_
      rw [(hT.apply_disc (-r) ⟨by linarith, by linarith [hr.1]⟩ u).2, neg_neg, he]
    · exact hT.notMem_target u (he ▸ f.map_source hxs)
    · refine key true r ⟨h0, hr.2⟩ ?_
      rw [(hT.apply_disc r ⟨h0, hr.2⟩ u).1, he]
  have hFw : ∀ l ∉ s, T.w l ∈ F.source := fun l hl => h.source_eq.ge fun ⟨l', hl', e⟩ =>
    hl (T.w_injective e ▸ hl')
  have hw : ∀ l, l ≠ i → l ≠ j → Q'.w l = f (Q.w l) := fun l hl hl' => by
    rw [hb.w_eq, comp_apply, Function.update_of_ne hl', Function.update_of_ne hl]
  have hcompl : Q'.w '' (↑(insert i (insert j s)) : Set (Fin k))ᶜ =
      f '' (Q.w '' (↑(insert i (insert j s)) : Set (Fin k))ᶜ) := by
    rw [image_image]
    exact image_congr fun l hl => hw l (fun e => hl (by simp [e])) fun e => hl (by simp [e])
  have hwi : Q'.w i = f (ψ (-1)) := by
    rw [hb.w_eq, comp_apply, Function.update_of_ne hb.ne, Function.update_self]
  have hwj : Q'.w j = f (ψ 1) := by rw [hb.w_eq, comp_apply, Function.update_self]
  refine
    { contMDiffOn := hT.contMDiffOn.comp (h.contMDiffOn.mono inter_subset_left) fun x hx => hx.2
      contMDiffOn_symm := h.contMDiffOn_symm.comp (hT.contMDiffOn_symm.mono inter_subset_left)
        fun x hx => hx.2
      isOrientationPreservingOn := fun x hx => det_mfderiv_comp_pos (f := F) (g := f)
        ((h.contMDiffOn.contMDiffAt (F.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))
        ((hT.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
        (h.isOrientationPreservingOn x hx.1) (hT.isOrientationPreservingOn _ hx.2)
      source_eq := ?_
      w_eq := fun l hl => ?_
      z_eq := by rw [hb.z_eq, h.z_eq]; rfl
      isRing := Fin.cases
        ((isRing_of_isDisc hψ hO).comp hT.contMDiffOn hT.isOrientationPreservingOn hψs)
        fun t => (h.isRing t).comp hT.contMDiffOn hT.isOrientationPreservingOn (hφs t)
      pairwise_disjoint := ?_
      range_lower := ?_
      range_upper := ?_
      image_w := ?_
      disjoint := ?_
      disjoint_symm := ?_
      disjoint_image := ?_ }
  · ext x
    rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, hfs]
    constructor
    · rintro ⟨hx, hfx⟩ ⟨l, hl, rfl⟩
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact hfx (Or.inl (h.w_eq l hi).symm)
      · rcases Finset.mem_insert.1 hl with rfl | hl
        · exact hfx (Or.inr (h.w_eq l hj).symm)
        · exact h.source_eq.le hx ⟨l, hl, rfl⟩
    · intro hx
      have hxF : x ∈ F.source := h.source_eq.ge fun ⟨l, hl, e⟩ =>
        hx ⟨l, by simp [Finset.mem_coe.1 hl], e⟩
      refine ⟨hxF, ?_⟩
      rintro (hn | hn)
      · exact hx ⟨i, by simp, F.injOn (hFw i hi) hxF ((h.w_eq i hi).symm.trans hn.symm)⟩
      · exact hx ⟨j, by simp, F.injOn (hFw j hj) hxF ((h.w_eq j hj).symm.trans hn.symm)⟩
  · simp only [Finset.mem_insert, not_or] at hl
    rw [hw l hl.1 hl.2.1, h.w_eq l hl.2.2]
    rfl
  · intro t t' ht
    induction t using Fin.cases with
    | zero => induction t' using Fin.cases with
      | zero => exact absurd rfl ht
      | succ t' =>
        simp only [Fin.cons_zero, Fin.cons_succ, image_comp]
        exact hdis hψs (hφs t') ((hψφ t').mono_left (image_mono sdiff_subset))
    | succ t => induction t' using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ, image_comp]
        exact (hdis hψs (hφs t) ((hψφ t).mono_left (image_mono sdiff_subset))).symm
      | succ t' =>
        simp only [Fin.cons_succ, image_comp]
        exact hdis (hφs t) (hφs t') (h.pairwise_disjoint fun e => ht (congrArg Fin.succ e))
  · rw [hb.range_lower, hr _ _ _ h.range_lower]
  · rw [hb.range_upper, hr _ _ _ h.range_upper]
  · have h1 : Q'.w '' s = f '' (Q.w '' s) := by
      rw [image_image]
      exact image_congr fun l hl => hw l (fun e => hi (e ▸ hl)) fun e => hj (e ▸ hl)
    rw [Finset.coe_insert, Finset.coe_insert, image_insert_eq, image_insert_eq, h1, h.image_w,
      image_union, ← range_comp, ← range_comp, hwi, hwj]
    ext x
    simp only [mem_insert_iff, mem_union, mem_range, Fin.exists_fin_succ, Fin.cons_zero,
      Fin.cons_succ, comp_apply]
    rw [eq_comm (a := x), eq_comm (a := x)]
    tauto
  · have hB' : F.trans f '' A ∪ Q'.w '' (↑(insert i (insert j s)) : Set (Fin k))ᶜ ∪ range Q'.z =
        f '' B := by
      rw [hB, image_union f, image_union f, hb.z_eq, range_comp f, hcompl, image_image f F]
      rfl
    rw [hB']
    refine Fin.cases ?_ fun t => ?_
    · rw [Fin.cons_zero, image_comp]
      refine hdis hψs hBs (hb.disjoint_disc.mono (image_mono sdiff_subset) ?_)
      rintro x ((hx | ⟨l, hl, rfl⟩) | hx)
      · exact Or.inl (Or.inl (hFA hx))
      · exact Or.inl (Or.inr ⟨⟨l, rfl⟩, fun e => hl (by simp [Q.w_injective e])⟩)
      · exact Or.inr hx
    · rw [Fin.cons_succ, image_comp]
      exact hdis (hφs t) hBs ((h.disjoint t).mono_right (union_subset_union_left _
        (union_subset_union_right _ (image_mono (compl_subset_compl.2 fun l hl => by
          simp [Finset.mem_coe.1 hl])))))
  · rw [hFf]
    intro y hy hd
    -- the component misses the tube, which is joined to the basepoint in the ring
    have hyν : Disjoint (connectedComponentIn (f '' (F '' A))ᶜ y) (ν '' (Ioo (-1) 1 ×ˢ univ)) := by
      refine disjoint_left.2 fun v hv hvν => ?_
      have hN : ν '' (Ioo (-1) 1 ×ˢ univ) ⊆ connectedComponentIn (f '' (F '' A))ᶜ y := by
        rw [connectedComponentIn_eq hv]
        exact ((isPreconnected_Ioo.prod isPreconnected_univ).image ν
          hT.contMDiffOn_tube.continuousOn).subset_connectedComponentIn hvν
            fun x hx => disjoint_left.1 hνA hx
      have h2 : ((1 / 2 : ℝ) * (1 : Circle) : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
      have h20 : ((1 / 2 : ℝ) * (1 : Circle) : ℂ) ≠ 0 := by norm_num
      obtain ⟨z, hz, hze⟩ := hbψ (mem_image_of_mem (b false) h2)
      have hz2 : z ∈ closedBall (0 : ℂ) 2 \ {0} := by
        refine ⟨ball_subset_closedBall (ball_subset_ball (by norm_num) hz), fun hz0 => ?_⟩
        rw [mem_singleton_iff.1 hz0, hb.centre, ← hbj] at hze
        exact h20 (hT.injOn_disc false (mem_ball_self one_pos) h2 hze).symm
      have hmem : f (ψ z) ∈ connectedComponentIn (f '' (F '' A))ᶜ y := hN <| by
        rw [hze, (hT.apply_disc (1 / 2) (by norm_num) 1).2]
        exact mem_image_of_mem ν (by norm_num)
      refine disjoint_left.1 hd (?_ : f (ψ (-1)) ∈ _) (Or.inr ⟨0, rfl⟩)
      rw [connectedComponentIn_eq hmem]
      have := (isPreconnected_closedBall_diff_singleton.image ψ (hψ.contMDiffOn.continuousOn.mono
        (sdiff_subset.trans hO))).image f (f.continuousOn.mono hψs)
      refine this.subset_connectedComponentIn (mem_image_of_mem f (mem_image_of_mem ψ hz2)) ?_
        (mem_image_of_mem f (mem_image_of_mem ψ (by norm_num)))
      exact fun x hx => disjoint_left.1 (hdis hψs (fun x hx => hBs (Or.inl (Or.inl hx)))
        (hb.disjoint_disc.mono (image_mono sdiff_subset) fun x hx => Or.inl (Or.inl (hFA hx)))) hx
    have hfeet : ∀ c, b c 0 ∉ F '' A := fun c hn => by
      cases c
      exacts [hwc j (hbj ▸ hFA hn), hwc i (hbi ▸ hFA hn)]
    obtain ⟨hyt, hys, hye⟩ := exists_component_eq_of_isTube hT hA₁ hfeet hy hyν
    have hy₁ : f.symm y ∉ F '' A := fun hn => hy ⟨_, hn, f.right_inv hyt⟩
    have hd₁ : Disjoint (connectedComponentIn (F '' A)ᶜ (f.symm y))
        (Q.w '' (s : Set (Fin k))ᶜ ∪ range fun t => φ t (-1)) := by
      refine disjoint_left.2 fun v hv hvW => disjoint_left.1 hd (hye.ge (mem_image_of_mem f hv)) ?_
      rcases hvW with ⟨l, hl, rfl⟩ | ⟨t, rfl⟩
      · have hlf := hfs.le (hys hv)
        refine Or.inl (hcompl.ge ⟨_, ⟨l, fun hn => ?_, rfl⟩, rfl⟩)
        rcases Finset.mem_insert.1 hn with rfl | hn
        · exact hlf (Or.inl rfl)
        · rcases Finset.mem_insert.1 hn with rfl | hn
          · exact hlf (Or.inr rfl)
          · exact hl hn
      · exact Or.inr ⟨t.succ, rfl⟩
    obtain ⟨h1, h2⟩ := h.disjoint_symm (f.symm y) hy₁ hd₁
    exact ⟨⟨hyt, h1⟩, h2⟩
  · rw [hFf]
    intro x hx hd
    have : LocallyConnectedSpace T.D.Surface := ChartedSpace.locallyConnectedSpace ℂ T.D.Surface
    have : LocallyConnectedSpace Q.D.Surface := ChartedSpace.locallyConnectedSpace ℂ Q.D.Surface
    have hxF : connectedComponentIn Aᶜ x ⊆ F.source := fun v hv => h.source_eq.ge
      fun ⟨l, _, e⟩ => disjoint_left.1 hd hv ⟨l, e⟩
    have hR := component_image_eq F ((PairData.isClosed_circleSet T.D).1.union
      (PairData.isClosed_circleSet T.D).2) hAs hx hxF
    have hd₁ := h.disjoint_image x hx hd
    have hFx : F x ∉ F '' A := fun ⟨v, hv, e⟩ =>
      hx (F.injOn (hAs hv) (hxF (mem_connectedComponentIn hx)) e ▸ hv)
    have hFs : connectedComponentIn (F '' A)ᶜ (F x) ⊆ f.source := fun v hv => by
      rw [hfs]
      rintro (rfl | hn)
      · exact disjoint_left.1 hd₁ hv (Or.inl ⟨i, hi, rfl⟩)
      · exact disjoint_left.1 hd₁ hv (Or.inl ⟨j, hj, hn.symm⟩)
    have hR' := component_image_eq f hA₁ (fun v hv => hBs (Or.inl (Or.inl hv))) hFx hFs
    rw [show F.trans f x = f (F x) from rfl, hR']
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ (hvW | ⟨t, ht⟩)
    · obtain ⟨_, ⟨l, hl, rfl⟩, he⟩ := hcompl.le hvW
      obtain rfl := f.injOn (hBs (Or.inl (Or.inr ⟨l, hl, rfl⟩))) (hFs hv) he
      exact disjoint_left.1 hd₁ hv (Or.inl ⟨l, fun hn => hl (by simp [Finset.mem_coe.1 hn]), rfl⟩)
    · induction t using Fin.cases with
      | zero =>
        obtain rfl := f.injOn (hψs (mem_image_of_mem ψ (by norm_num))) (hFs hv) ht
        have hsub : ψ '' closedBall 0 2 ⊆ connectedComponentIn (F '' A)ᶜ (F x) := by
          rw [connectedComponentIn_eq hv]
          exact ((convex_closedBall (0 : ℂ) 2).isPreconnected.image ψ
            (hψ.contMDiffOn.continuousOn.mono hO)).subset_connectedComponentIn
              (mem_image_of_mem ψ (by norm_num)) fun u hu hn =>
                disjoint_left.1 hb.disjoint_disc hu (Or.inl (Or.inl (hFA hn)))
        exact disjoint_left.1 hd₁ (hsub ⟨0, mem_closedBall_self zero_le_two, hb.centre⟩)
          (Or.inl ⟨j, hj, rfl⟩)
      | succ t =>
        obtain rfl := f.injOn (hφs t (mem_image_of_mem _ (by norm_num))) (hFs hv) ht
        exact disjoint_left.1 hd₁ hv (Or.inr ⟨t, rfl⟩)

/-- A chain of belted tubes gives rings with the belts. -/
theorem IsBeltedChain.exists_hasBelts {T Q : LinkPointed k} (h : IsBeltedChain T Q) :
    ∃ (s : Finset (Fin k)) (F : OpenPartialHomeomorph T.D.Surface Q.D.Surface) (m : ℕ)
      (φ : Fin m → ℂ → Q.D.Surface), HasBelts T Q s F φ := by
  obtain ⟨s, h⟩ := h
  suffices ∀ R : LinkPointed k × Finset (Fin k), Relation.ReflTransGen IsBeltedStep (T, ∅) R →
      ∃ (F : OpenPartialHomeomorph T.D.Surface R.1.D.Surface) (m : ℕ)
        (φ : Fin m → ℂ → R.1.D.Surface), HasBelts T R.1 R.2 F φ from ⟨s, this _ h⟩
  intro R h
  induction h with
  | refl => exact ⟨_, _, _, hasBelts_refl T⟩
  | @tail R R' _ h ih =>
    obtain ⟨F, m, φ, hF⟩ := ih
    obtain ⟨i, hi, j, hj, f, ψ, hb, hs⟩ := h
    exact ⟨_, _, _, hs ▸ hF.step hi hj hb⟩

/-- **Belted tubes as round pairs.**  A diagram with belted tubes comes by round pairs from the
diagram with the tubes, the old circles and one basepoint in every tube. -/
theorem IsBeltedChain.exists_isTubeSum {T Q : LinkPointed k} (h : IsBeltedChain T Q)
    (hz : ∀ i, ∃ x ∈ range Q.z, x ∈ connectedComponentIn (⋃ j, range (Q.D.upper j))ᶜ (Q.w i)) :
    ∃ (E : PointedDiagram) (F : OpenPartialHomeomorph T.D.Surface E.Surface)
      (R : (D : PointedDiagram) × Set D.Surface × Set D.Surface), IsTubeSum F ∧
      Relation.ReflTransGen IsRoundStep ⟨E, F '' range T.z, ∅⟩ R ∧
      PointedDiagram.AreDiffeomorphic R.1 R.2.1 Q.D (range Q.z) := by
  obtain ⟨s, F, m, φ, hF⟩ := h.exists_hasBelts
  have hU : ∀ {n : ℕ} (γ : Fin n → Circle → T.D.Surface),
      ⋃₀ (range fun i => range (F ∘ γ i)) = F '' circleSet γ := fun γ => by
    rw [sUnion_range, circleSet, image_iUnion]
    exact iUnion_congr fun i => range_comp F (γ i)
  have hw : range Q.D.w = (Q.w '' (s : Set (Fin k))ᶜ ∪ range fun t => φ t (-1)) ∪
      range fun t => φ t 1 := by
    rw [← Q.range_w, ← image_univ, ← union_compl_self (s : Set (Fin k)), image_union, hF.image_w]
    ext x
    simp only [mem_union]
    tauto
  have hring : ∀ t, φ t (-1) ∈ φ t '' (closedBall 0 2 \ {0}) := fun t =>
    mem_image_of_mem _ (by simp)
  obtain ⟨E, e, R, he, hlow, hupp, hEw, hR, hRQ⟩ := exists_erase_rings (Q := Q.D) (Z := range Q.z)
    (L := range fun i => range (F ∘ T.D.lower i)) (U := range fun i => range (F ∘ T.D.upper i))
    hF.isRing hF.pairwise_disjoint ⟨_, ⟨0, T.D.d_pos⟩, rfl⟩ hF.range_lower hF.range_upper hw
    (fun t => Or.inr ⟨t, rfl⟩) (fun t => by
      rw [hU, hU, ← image_union]
      refine disjoint_left.2 fun x hx => ?_
      rintro ((hn | ⟨hn | ⟨t', rfl⟩, hne⟩) | hn)
      · exact disjoint_left.1 (hF.disjoint t) hx (Or.inl (Or.inl hn))
      · exact disjoint_left.1 (hF.disjoint t) hx (Or.inl (Or.inr hn))
      · by_cases ht : t = t'
        · exact hne (ht ▸ rfl)
        · exact disjoint_left.1 (hF.pairwise_disjoint ht) hx (hring t')
      · exact disjoint_left.1 (hF.disjoint t) hx (Or.inr hn)) (fun i => by
      obtain ⟨l, hl⟩ := Q.range_w.ge (mem_range_self i)
      exact hl ▸ hz l)
  refine ⟨E, F.trans e.toHomeomorph.toOpenPartialHomeomorph, R, ?_, ?_, hRQ⟩
  · have hAs : ∀ x ∈ circleSet T.D.lower ∪ circleSet T.D.upper, x ∈ F.source := fun x hx =>
      hF.source_eq.ge fun ⟨l, _, hl⟩ => by
        obtain ⟨l', hl'⟩ := T.range_w.le (mem_range_self l)
        exact T.D.w_notMem l' (hl' ▸ hl ▸ hx)
    have hfam : ∀ {n n' : ℕ} (γ : Fin n → Circle → T.D.Surface) (δ : Fin n' → Circle → E.Surface),
        circleSet γ ⊆ F.source → range (range ∘ δ) = image e '' (range fun i => range (F ∘ γ i)) →
        IsCarriedFamily (F.trans e.toHomeomorph.toOpenPartialHomeomorph) γ δ := fun γ δ hγ h => by
      refine ⟨fun i u => ⟨hγ (mem_iUnion.2 ⟨i, u, rfl⟩), mem_univ _⟩, h.trans ?_⟩
      rw [← range_comp]
      exact congrArg range (funext fun i => (range_comp e (F ∘ γ i)).symm)
    have hcl := hfam _ _ (subset_union_left.trans hAs) hlow
    have hcu := hfam _ _ (subset_union_right.trans hAs) hupp
    have hA : circleSet E.lower ∪ circleSet E.upper =
        e '' (F '' (circleSet T.D.lower ∪ circleSet T.D.upper)) := by
      rw [hcl.circleSet_eq, hcu.circleSet_eq, ← image_union, image_image]
      rfl
    have hei : Injective e := e.injective
    have hcomp : ∀ y ∉ F '' (circleSet T.D.lower ∪ circleSet T.D.upper),
        (Disjoint (connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ (e y))
          (range E.w) ↔
        Disjoint (connectedComponentIn (F '' (circleSet T.D.lower ∪ circleSet T.D.upper))ᶜ y)
          (Q.w '' (s : Set (Fin k))ᶜ ∪ range fun t => φ t (-1))) := fun y hy => by
      have := e.toHomeomorph.image_connectedComponentIn (mem_compl hy)
      rw [e.toHomeomorph.image_compl] at this
      rw [hA, hEw, ← disjoint_image_iff hei]
      exact ⟨this.symm ▸ id, this ▸ id⟩
    refine
      { contMDiffOn := e.contMDiff.comp_contMDiffOn (hF.contMDiffOn.mono inter_subset_left)
        contMDiffOn_symm := hF.contMDiffOn_symm.comp e.symm.contMDiff.contMDiffOn fun x hx => hx.2
        isOrientationPreservingOn := fun x hx => det_mfderiv_comp_pos (f := F) (g := e)
          ((hF.contMDiffOn.contMDiffAt (F.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))
          (e.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
          (hF.isOrientationPreservingOn x hx.1) (he _ (mem_univ _))
        lower := hcl
        upper := hcu
        compl_source_subset := fun x hx => ?_
        disjoint_symm := ?_
        disjoint := fun x hx hd => ?_ }
    · by_contra hn
      refine hx ⟨hF.source_eq.ge fun ⟨l, _, hl⟩ => hn ?_, mem_univ _⟩
      rw [← T.range_w]
      exact ⟨l, hl⟩
    · intro y hy hd
      obtain ⟨y, rfl⟩ : ∃ x, e x = y := e.surjective y
      have hy' : y ∉ F '' (circleSet T.D.lower ∪ circleSet T.D.upper) := fun hn =>
        hy (hA ▸ mem_image_of_mem e hn)
      obtain ⟨h1, h2⟩ := hF.disjoint_symm y hy' ((hcomp y hy').1 hd)
      have hs : e.toHomeomorph.toOpenPartialHomeomorph.symm (e y) = y := e.symm_apply_apply y
      rw [← T.range_w]
      exact ⟨⟨mem_univ _, by rw [mem_preimage, hs]; exact h1⟩, by
        rw [OpenPartialHomeomorph.coe_trans_symm, comp_apply, hs]; exact h2⟩
    · rw [← T.range_w] at hd
      have hxF : x ∈ F.source := hF.source_eq.ge fun ⟨l, _, hl⟩ =>
        disjoint_left.1 hd (mem_connectedComponentIn hx) ⟨l, hl⟩
      have hFx : F x ∉ F '' (circleSet T.D.lower ∪ circleSet T.D.upper) := fun ⟨v, hv, hve⟩ =>
        hx (F.injOn (hAs v hv) hxF hve ▸ hv)
      exact (hcomp _ hFx).2 (hF.disjoint_image x hx hd)
  · have : F.trans e.toHomeomorph.toOpenPartialHomeomorph '' range T.z = e '' range Q.z := by
      rw [hF.z_eq, range_comp, image_image]
      rfl
    rw [this]
    exact hR

end ComparisonTheorems.HatHomology
