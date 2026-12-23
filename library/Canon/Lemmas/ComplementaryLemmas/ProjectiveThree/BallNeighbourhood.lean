import Canon.Lemmas.Schoenflies.BallSeparates
import Canon.Lemmas.Schoenflies.Bounded
import Canon.Manifold3.Irreducible

/-!
# A ball bounded by a bicollared sphere has a ball as a neighbourhood

If a bicollared sphere of a Hausdorff space bounds a ball, then one of the two sides of the collar
lies in the ball and the other misses it, and the ball together with the second side is an open
copy of the whole vector space.
-/

noncomputable section

open Metric Set Topology

namespace ComplementaryLemmas.ProjectiveThree

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X]

/-- The side of the collar on which the second coordinate lies in `I` is in the open ball or misses
the closed ball. -/
theorem subset_or_disjoint {c : sphere (0 : E) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    {f : closedBall (0 : E) 1 → X} (hf : IsEmbedding f)
    (hopen : IsOpen (f '' {x | ‖(x : E)‖ < 1}))
    (hS : f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0)) (h : 1 < Module.rank ℝ E)
    {I : Set ℝ} (hI : IsPreconnected I) (h0 : 0 ∉ I) :
    c '' (univ ×ˢ I) ⊆ f '' {x | ‖(x : E)‖ < 1} ∨ Disjoint (c '' (univ ×ˢ I)) (range f) := by
  have : PreconnectedSpace (sphere (0 : E) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere h 0 1)
  have hconn : IsPreconnected (c '' (univ ×ˢ I)) :=
    (isPreconnected_univ.prod hI).image _ hc.continuous.continuousOn
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hdisj : Disjoint (f '' {x | ‖(x : E)‖ < 1}) (range f)ᶜ :=
    disjoint_compl_right.mono_left (image_subset_range _ _)
  have hsub : c '' (univ ×ˢ I) ⊆ f '' {x | ‖(x : E)‖ < 1} ∪ (range f)ᶜ := by
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    by_cases hr : c (s, t) ∈ range f
    · obtain ⟨x, hx⟩ := hr
      refine Or.inl ⟨x, (mem_closedBall_zero_iff.1 x.2).lt_of_ne fun h1 => ?_, hx⟩
      obtain ⟨s', hs'⟩ : f x ∈ range fun s => c (s, 0) := hS ▸ mem_image_of_mem f h1
      rw [hx] at hs'
      rw [← (Prod.ext_iff.1 (hc.injective hs')).2] at ht
      exact h0 ht
    · exact Or.inr hr
  refine (hconn.subset_or_subset hopen hclosed.isOpen_compl hdisj hsub).imp_right fun h => ?_
  exact disjoint_left.2 h

/-- The two sides of the collar do not both lie in the ball. -/
theorem not_range_subset {c : sphere (0 : E) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    {f : closedBall (0 : E) 1 → X} (hf : IsEmbedding f)
    (hopen : IsOpen (f '' {x | ‖(x : E)‖ < 1}))
    (hS : f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0)) (h : 1 < Module.rank ℝ E) :
    ¬ range c ⊆ range f := by
  intro hsub
  have hcr (q : sphere (0 : E) 1 × ℝ) : c q ∈ range f := hsub (mem_range_self q)
  let c' : sphere (0 : E) 1 × ℝ → range f := codRestrict c (range f) hcr
  have hc' : IsOpenEmbedding c' := by
    refine ⟨hc.isEmbedding.codRestrict _ hcr, ?_⟩
    convert hc.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ range f))) using 1
    ext x
    simp [c']
  let f' : closedBall (0 : E) 1 → range f := rangeFactorization f
  have hf' : IsEmbedding f' := hf.codRestrict _ _
  have hball : f' '' {x | ‖(x : E)‖ < 1} = Subtype.val ⁻¹' (f '' {x | ‖(x : E)‖ < 1}) := by
    ext ⟨_, x, rfl⟩
    simp [f', rangeFactorization, Subtype.ext_iff]
  have hS' : f' '' {x | ‖(x : E)‖ = 1} = range fun s => c' (s, 0) := by
    apply (image_injective.2 Subtype.val_injective)
    rw [image_image, ← range_comp]
    exact hS
  refine Schoenflies.not_isPreconnected_compl_of_ball h c' hc' f' hf'
    (hball ▸ hopen.preimage continuous_subtype_val) hS' ?_
  have hcompl : ({x | ‖(x : E)‖ = 1}ᶜ : Set (closedBall (0 : E) 1)) = Subtype.val ⁻¹' ball 0 1 := by
    ext x
    have hx := mem_closedBall_zero_iff.1 x.2
    rw [mem_compl_iff, mem_preimage, mem_ball_zero_iff]
    exact ⟨fun h => hx.lt_of_ne h, fun h => h.ne⟩
  rw [← hS', ← image_compl_eq ⟨hf'.injective, rangeFactorization_surjective⟩, hcompl]
  refine IsPreconnected.image ?_ _ hf'.continuous.continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right ball_subset_closedBall]
  exact (convex_ball _ _).isPreconnected

/-- One side of the collar lies in the ball, the other misses it. -/
theorem exists_side {c : sphere (0 : E) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    {f : closedBall (0 : E) 1 → X} (hf : IsEmbedding f)
    (hopen : IsOpen (f '' {x | ‖(x : E)‖ < 1}))
    (hS : f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0)) (h : 1 < Module.rank ℝ E) :
    ∃ c' : sphere (0 : E) 1 × ℝ → X, IsOpenEmbedding c' ∧ (∀ s, c' (s, 0) = c (s, 0)) ∧
      c' '' (univ ×ˢ Iio 0) ⊆ f '' {x | ‖(x : E)‖ < 1} ∧
      Disjoint (c' '' (univ ×ˢ Ioi 0)) (range f) := by
  have hsplit (q : sphere (0 : E) 1 × ℝ) : c q ∈ c '' (univ ×ˢ Iio 0) ∨
      c q ∈ range (fun s => c (s, 0)) ∨ c q ∈ c '' (univ ×ˢ Ioi 0) := by
    obtain ⟨s, t⟩ := q
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact Or.inl (mem_image_of_mem c ⟨mem_univ s, ht⟩)
    · exact Or.inr (Or.inl ⟨s, rfl⟩)
    · exact Or.inr (Or.inr (mem_image_of_mem c ⟨mem_univ s, ht⟩))
  have hSf : range (fun s => c (s, 0)) ⊆ range f := hS ▸ image_subset_range _ _
  have hflip (I : Set ℝ) : (fun q : sphere (0 : E) 1 × ℝ => c (q.1, -q.2)) '' (univ ×ˢ I) =
      c '' (univ ×ˢ (-I)) := by
    ext x
    constructor
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(s, -t), ⟨mem_univ _, by simpa using ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(s, -t), ⟨mem_univ _, ht⟩, by simp⟩
  rcases subset_or_disjoint hc hf hopen hS h isPreconnected_Iio (self_notMem_Iio (a := (0 : ℝ)))
    with hN | hN <;>
  rcases subset_or_disjoint hc hf hopen hS h isPreconnected_Ioi (self_notMem_Ioi (a := (0 : ℝ)))
    with hP | hP
  · refine absurd ?_ (not_range_subset hc hf hopen hS h)
    rintro _ ⟨q, rfl⟩
    rcases hsplit q with hq | hq | hq
    · exact image_subset_range _ _ (hN hq)
    · exact hSf hq
    · exact image_subset_range _ _ (hP hq)
  · exact ⟨c, hc, fun _ => rfl, hN, hP⟩
  · refine ⟨_, Schoenflies.isOpenEmbedding_flip hc, fun s => by simp, ?_, ?_⟩
    · rw [hflip, neg_Iio, neg_zero]
      exact hP
    · rw [hflip, neg_Ioi, neg_zero]
      exact hN
  · exfalso
    have : Nontrivial E := by
      by_contra hE
      rw [not_nontrivial_iff_subsingleton] at hE
      simp at h
    obtain ⟨s₀, hs₀⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
    rw [mem_sphere_zero_iff_norm] at hs₀
    have hnorm (r : ℝ) : ‖(max 0 (min r 1)) • s₀‖ = max 0 (min r 1) := by
      rw [norm_smul, hs₀, mul_one, Real.norm_of_nonneg (le_max_left _ _)]
    let φ (r : ℝ) : closedBall (0 : E) 1 := ⟨(max 0 (min r 1)) • s₀, by
      rw [mem_closedBall_zero_iff, hnorm]
      exact max_le zero_le_one (min_le_right _ _)⟩
    have hφ : Continuous φ := by fun_prop
    have h1 : f (φ 1) ∈ range c := by
      obtain ⟨s, hs⟩ : f (φ 1) ∈ range fun s => c (s, 0) :=
        hS ▸ mem_image_of_mem f (show ‖(φ 1 : E)‖ = 1 by simp [φ, hs₀])
      exact ⟨_, hs⟩
    have hnhds : ∀ᶠ r in 𝓝[<] (1 : ℝ), f (φ r) ∈ range c :=
      ((hf.continuous.comp hφ).continuousAt.eventually (hc.isOpen_range.mem_nhds h1)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨r, ⟨q, hq⟩, hr⟩ := (hnhds.and self_mem_nhdsWithin).exists
    have hfr : f (φ r) ∈ range f := mem_range_self _
    rcases hsplit q with h' | h' | h' <;> rw [hq] at h'
    · exact disjoint_left.1 hN h' hfr
    · rw [← hS] at h'
      obtain ⟨x, hx, hxr⟩ := h'
      rw [hf.injective hxr] at hx
      change ‖(max 0 (min r 1)) • s₀‖ = 1 at hx
      rw [hnorm] at hx
      exact absurd hx (max_lt one_pos ((min_le_left _ _).trans_lt hr)).ne
    · exact disjoint_left.1 hP h' hfr

/-- A ball bounded by a bicollared sphere extends to an open copy of the whole vector space. -/
theorem exists_isOpenEmbedding_eq {c : sphere (0 : E) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    {f : closedBall (0 : E) 1 → X} (hf : IsEmbedding f)
    (hopen : IsOpen (f '' {x | ‖(x : E)‖ < 1}))
    (hS : f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0)) (h : 1 < Module.rank ℝ E) :
    ∃ g : E → X, IsOpenEmbedding g ∧ ∀ x : closedBall (0 : E) 1, g x = f x := by
  obtain ⟨c', hc', hcc, hN, hP⟩ := exists_side hc hf hopen hS h
  simp only [← hcc] at hS
  clear hcc hc c
  -- compare the two parametrisations of the sphere
  let i : sphere (0 : E) 1 → X := fun s => f ⟨s, sphere_subset_closedBall s.2⟩
  have hi : IsEmbedding i := hf.comp (IsEmbedding.inclusion sphere_subset_closedBall)
  have hj : IsEmbedding fun s => c' (s, 0) := hc'.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hij : range i = range fun s => c' (s, 0) := by
    rw [← hS]
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.1 s.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, mem_sphere_zero_iff_norm.2 hy⟩, rfl⟩
  let e : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    hi.toHomeomorph.trans ((Homeomorph.setCongr hij).trans hj.toHomeomorph.symm)
  have he (s : sphere (0 : E) 1) : c' (e s, 0) = i s := by
    have : hj.toHomeomorph (e s) = Homeomorph.setCongr hij (hi.toHomeomorph s) := by simp [e]
    exact congrArg Subtype.val this
  -- the direction of a vector
  obtain ⟨s₀⟩ : Nonempty (sphere (0 : E) 1) := by
    have : Nontrivial E := by
      by_contra hE
      rw [not_nontrivial_iff_subsingleton] at hE
      simp at h
    exact (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hdir {y : E} (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  classical
  let σ (y : E) : sphere (0 : E) 1 := if hy : y = 0 then s₀ else ⟨‖y‖⁻¹ • y, hdir hy⟩
  have hσ {y : E} (hy : 1 ≤ ‖y‖) : (σ y : E) = ‖y‖⁻¹ • y := by
    have : y ≠ 0 := by
      rintro rfl
      simp at hy
      linarith
    simp [σ, this]
  have hσc : ContinuousOn σ {y | 1 ≤ ‖y‖} := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun y => ‖y‖⁻¹ • y) ?_ fun y hy => hσ hy
    exact (continuous_norm.continuousOn.inv₀ fun y hy => (one_pos.trans_le hy).ne').smul
      continuousOn_id
  have hσs {s : sphere (0 : E) 1} {t : ℝ} (ht : 0 ≤ t) :
      1 ≤ ‖(1 + t) • (s : E)‖ ∧ σ ((1 + t) • (s : E)) = s ∧ ‖(1 + t) • (s : E)‖ - 1 = t := by
    have h1 : ‖(1 + t) • (s : E)‖ = 1 + t := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 s.2, mul_one, Real.norm_of_nonneg (by linarith)]
    have h2 : 1 ≤ ‖(1 + t) • (s : E)‖ := by linarith
    refine ⟨h2, Subtype.ext ?_, by linarith⟩
    rw [hσ h2, h1, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  -- the ball, continued by the side of the collar outside it
  let π (y : E) : closedBall (0 : E) 1 := ⟨(max 1 ‖y‖)⁻¹ • y, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) (by positivity)⟩
  have hπ (x : closedBall (0 : E) 1) : π x = x := by
    apply Subtype.ext
    simp [π, max_eq_left (mem_closedBall_zero_iff.1 x.2)]
  have hπc : Continuous π := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop) fun y => ?_)
      continuous_id) _
    positivity
  let g (y : E) : X := if ‖y‖ ≤ 1 then f (π y) else c' (e (σ y), ‖y‖ - 1)
  have hgf (x : closedBall (0 : E) 1) : g x = f x := by
    simp [g, hπ, mem_closedBall_zero_iff.1 x.2]
  have hgc {y : E} (hy : 1 ≤ ‖y‖) : g y = c' (e (σ y), ‖y‖ - 1) := by
    rcases hy.eq_or_lt with hy' | hy'
    · have : (σ y : E) = y := by rw [hσ hy, ← hy', inv_one, one_smul]
      rw [← hy', sub_self, he]
      change g y = f ⟨σ y, sphere_subset_closedBall (σ y).2⟩
      rw [← hgf, this]
    · simp [g, hy'.not_ge]
  have hgcont : Continuous g := by
    refine continuous_if_le continuous_norm continuous_const (hf.continuous.comp hπc).continuousOn
      ?_ fun y hy => ?_
    · exact hc'.continuous.comp_continuousOn ((e.continuous.comp_continuousOn hσc).prodMk
        (by fun_prop))
    · rw [← hgc hy.ge]
      simp [g, hy]
  have hout {y : E} (hy : 1 < ‖y‖) : g y ∉ range f :=
    disjoint_left.1 hP (hgc hy.le ▸ mem_image_of_mem c' ⟨mem_univ _, sub_pos.2 hy⟩)
  have hinj : Function.Injective g := by
    intro y z hyz
    rcases le_or_gt ‖y‖ 1 with hy | hy <;> rcases le_or_gt ‖z‖ 1 with hz | hz
    · exact congrArg Subtype.val (hf.injective (a₁ := ⟨y, mem_closedBall_zero_iff.2 hy⟩)
        (a₂ := ⟨z, mem_closedBall_zero_iff.2 hz⟩) (by rwa [← hgf, ← hgf]))
    · exact absurd ⟨_, (hgf ⟨y, mem_closedBall_zero_iff.2 hy⟩).symm.trans hyz⟩ (hout hz)
    · exact absurd ⟨_, (hgf ⟨z, mem_closedBall_zero_iff.2 hz⟩).symm.trans hyz.symm⟩ (hout hy)
    · rw [hgc hy.le, hgc hz.le] at hyz
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc'.injective hyz)
      have h3 : (σ y : E) = σ z := congrArg Subtype.val (e.injective h1)
      have h4 : ‖y‖ = ‖z‖ := sub_left_injective h2
      rw [hσ hy.le, hσ hz.le, h4] at h3
      exact smul_right_injective E (inv_ne_zero (one_pos.trans hz).ne') h3
  refine ⟨g, .of_continuous_injective_isOpenMap hgcont hinj fun U hU => ?_, hgf⟩
  -- the image of `U` consists of the points of the ball and of the collar that are not outside `U`
  let K : Set (sphere (0 : E) 1 × ℝ) := {q | 0 ≤ q.2 ∧ (1 + q.2) • (e.symm q.1 : E) ∉ U}
  have hK : IsClosed K := by
    refine (isClosed_le continuous_const continuous_snd).inter
      (IsClosed.preimage ?_ hU.isClosed_compl)
    fun_prop
  have himage : g '' U = (f '' {x | (x : E) ∉ U})ᶜ ∩ (f '' {x | ‖(x : E)‖ < 1} ∪ c' '' Kᶜ) := by
    have hball {z : X} (hz : z ∈ (f '' {x | (x : E) ∉ U})ᶜ) (hz' : z ∈ range f) : z ∈ g '' U := by
      obtain ⟨x, rfl⟩ := hz'
      exact ⟨x, by_contra fun hx => hz (mem_image_of_mem f hx), hgf x⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, hxu⟩
        rw [← hgf] at hxu
        exact hx (hinj hxu ▸ hu)
      · rcases lt_or_ge ‖u‖ 1 with h1 | h1
        · exact Or.inl ⟨⟨u, mem_closedBall_zero_iff.2 h1.le⟩, h1, (hgf _).symm⟩
        · refine Or.inr ⟨_, fun hq => hq.2 ?_, (hgc h1).symm⟩
          rwa [Homeomorph.symm_apply_apply, hσ h1, smul_smul, add_sub_cancel,
            mul_inv_cancel₀ (one_pos.trans_le h1).ne', one_smul]
    · rintro z ⟨hz, ⟨x, -, rfl⟩ | ⟨⟨s, t⟩, hst, rfl⟩⟩
      · exact hball hz (mem_range_self x)
      · rcases lt_or_ge t 0 with ht | ht
        · exact hball hz (image_subset_range _ _ (hN (mem_image_of_mem c' ⟨mem_univ _, ht⟩)))
        · obtain ⟨h1, h2, h3⟩ := hσs (s := e.symm s) ht
          refine ⟨(1 + t) • (e.symm s : E), by_contra fun hq => hst ⟨ht, hq⟩, ?_⟩
          rw [hgc h1, h2, h3, Homeomorph.apply_symm_apply]
  rw [himage]
  refine IsOpen.inter ?_ (hopen.union (hc'.isOpenMap _ hK.isOpen_compl))
  exact ((hU.isClosed_compl.preimage continuous_subtype_val).isCompact.image
    hf.continuous).isClosed.isOpen_compl

/-- A bicollared sphere that bounds a ball of dimension three is the unit sphere of an open copy of
`ℝ³`. -/
theorem exists_isOpenEmbedding_of_boundsBall
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    (h : Manifold3.BoundsBall (range fun s => c (s, 0))) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → X,
      IsOpenEmbedding g ∧ g '' sphere 0 1 = range fun s => c (s, 0) := by
  obtain ⟨f, hf, hopen, hS⟩ := h
  obtain ⟨g, hg, hgf⟩ := exists_isOpenEmbedding_eq hc hf hopen hS (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num)
  refine ⟨g, hg, hS ▸ ?_⟩
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, sphere_subset_closedBall hy⟩, mem_sphere_zero_iff_norm.1 hy, (hgf _).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_sphere_zero_iff_norm.2 hx, hgf x⟩

/-- The same with an open ball in place of `ℝ³`. -/
theorem exists_isOpenEmbedding_ball_of_boundsBall
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    (h : Manifold3.BoundsBall (range fun s => c (s, 0))) {r : ℝ} (hr : 1 < r) :
    ∃ g : ball (0 : EuclideanSpace ℝ (Fin 3)) r → X, IsOpenEmbedding g ∧
      g '' {y | ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0) := by
  obtain ⟨g, hg, hS⟩ := exists_isOpenEmbedding_of_boundsBall hc h
  refine ⟨g ∘ Subtype.val, hg.comp isOpen_ball.isOpenEmbedding_subtypeVal, hS ▸ ?_⟩
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hy
    exact ⟨⟨y, mem_ball_zero_iff.2 (hy ▸ hr)⟩, hy, rfl⟩

end ComplementaryLemmas.ProjectiveThree
