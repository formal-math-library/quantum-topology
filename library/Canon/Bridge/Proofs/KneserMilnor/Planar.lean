/-
Two planar sets glued along a bicollared sphere.
-/
import Canon.Bridge.Proofs.KneserMilnor.Basic
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Canon.Other.Proofs.Lemmas.Topology.Schoenflies
import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Planar sets glued along a sphere

If two planar closed sets lie on the two sides of a bicollared sphere, meet only in it and do not
together form an open set, then their union is planar.  By Brown's theorem each of them embeds in
the unit ball with the sphere on the rim; the second is turned inside out after matching the rims
by a radial extension.

* `KneserMilnor.middle c`: the middle sphere of a collar.
* `KneserMilnor.isPlanar_union_of_collar`.
-/

open Set Metric Filter Topology EuclideanGeometry

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set E3 := sphere 0 1

/-- The middle sphere of a collar. -/
def middle {X : Type*} (c : S2 × Ioo (-1 : ℝ) 1 → X) : Set X :=
  range fun v ↦ c (v, ⟨0, by simp⟩)

variable {X : Type*} [TopologicalSpace X]

theorem one_lt_rank_space : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- The middle sphere of a continuous collar is compact. -/
theorem isCompact_middle {c : S2 × Ioo (-1 : ℝ) 1 → X} (hc : Continuous c) :
    IsCompact (middle c) :=
  isCompact_range (hc.comp (continuous_id.prodMk continuous_const))

/-- A map is an open embedding on an open set if it is continuous, injective and open there. -/
theorem isOpenEmbedding_domRestrict {Y : Type*} [TopologicalSpace Y] {U : Set X} (hU : IsOpen U)
    {g : X → Y} (hg : ContinuousOn g U) (hinj : InjOn g U)
    (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (g '' V)) : IsOpenEmbedding (U.domRestrict g) := by
  refine .of_continuous_injective_isOpenMap hg.domRestrict (injOn_iff_injective.1 hinj) ?_
  intro V hV
  rw [show U.domRestrict g '' V = g '' (Subtype.val '' V) from (image_image g Subtype.val V).symm]
  exact hopen _ (by simp) (hU.isOpenMap_subtype_val V hV)

/-- An open embedding of an open set carries its open subsets to open sets. -/
theorem isOpen_image_of_domRestrict {Y : Type*} [TopologicalSpace Y] {U : Set X} {g : X → Y}
    (hg : IsOpenEmbedding (U.domRestrict g)) {V : Set X} (hVU : V ⊆ U) (hV : IsOpen V) :
    IsOpen (g '' V) := by
  have h := hg.isOpenMap _ (hV.preimage continuous_subtype_val)
  rwa [show U.domRestrict g '' (Subtype.val ⁻¹' V) = g '' V by
    rw [show U.domRestrict g = g ∘ Subtype.val from rfl, image_comp, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 hVU]] at h

/-- A planar closed set with a sphere in it, the sphere being bicollared and not separating it,
maps to space with the sphere on the frontier of a compact set and the rest on one side. -/
theorem exists_side_of_planar {c : S2 × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c) {A : Set X}
    (hmid : middle c ⊆ A) (hconn : IsPreconnected (A \ middle c)) {U : Set X} (hU : IsOpen U)
    (hAU : A ⊆ U) {f : X → E3} (hf : IsOpenEmbedding (U.domRestrict f)) :
    ∃ K : Set E3, IsCompact K ∧ frontier K = f '' middle c ∧ IsPreconnected Kᶜ ∧
      closure (interior K) = K ∧
      (∃ φ : K ≃ₜ closedBall (0 : E3) 1, ∀ x : K, ‖(φ x : E3)‖ = 1 ↔ (x : E3) ∈ frontier K) ∧
      (f '' (A \ middle c) ⊆ interior K ∨ f '' (A \ middle c) ⊆ Kᶜ) := by
  -- a thinner collar inside the open set
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (s := univ (α := S2))
    isCompact_univ (t := {(⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)}) isCompact_singleton
    (hU.preimage hc.continuous) (by
      rintro ⟨w, s⟩ ⟨-, hs⟩
      obtain rfl : s = ⟨0, by simp⟩ := hs
      exact hAU (hmid ⟨w, rfl⟩))
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv _ (h0v rfl)
  have hmem : ∀ s : Ioo (-1 : ℝ) 1, min ε 1 * (s : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun s ↦ by
    have h1 : min ε 1 ≤ 1 := min_le_right _ _
    have h2 : 0 < min ε 1 := lt_min hε one_pos
    constructor <;> nlinarith [s.2.1, s.2.2]
  let σ : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun s ↦ ⟨min ε 1 * (s : ℝ), hmem s⟩
  have hσ : IsOpenEmbedding σ := isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp _
    ((Homeomorph.mulLeft₀ _ (lt_min hε one_pos).ne').isOpenEmbedding.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal :)
  let d : S2 × Ioo (-1 : ℝ) 1 → X := fun p ↦ c (p.1, σ p.2)
  have hd : IsOpenEmbedding d := hc.comp (IsOpenEmbedding.id.prodMap hσ)
  have hdU : ∀ p, d p ∈ U := fun p ↦ huv ⟨hu (mem_univ _), hεv (by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    calc |min ε 1 * (p.2 : ℝ) - 0| = min ε 1 * |(p.2 : ℝ)| := by
          rw [sub_zero, abs_mul, abs_of_pos (lt_min hε one_pos)]
      _ < min ε 1 * 1 := by
          exact mul_lt_mul_of_pos_left (abs_lt.2 p.2.2) (lt_min hε one_pos)
      _ ≤ ε := by rw [mul_one]; exact min_le_left _ _)⟩
  have hfd : IsOpenEmbedding (f ∘ d) := by
    have h : IsOpenEmbedding fun p ↦ (⟨d p, hdU p⟩ : U) :=
      hU.isOpenEmbedding_subtypeVal.of_comp _ hd
    exact hf.comp h
  obtain ⟨K, hKc, hKfr, hKi, hKo, hKcl, φ, hφ⟩ := Canon.exists_ball_of_collar one_lt_rank_space hfd
  have hfr : frontier K = f '' middle c := by
    rw [hKfr, middle, ← range_comp]
    congr 1
    funext w
    have : σ ⟨0, by simp⟩ = ⟨0, by simp⟩ := Subtype.ext (mul_zero _)
    simp [d, this]
  refine ⟨K, hKc, hfr, hKo, hKcl, ⟨φ, hφ⟩, ?_⟩
  have hS : IsPreconnected (f '' (A \ middle c)) :=
    hconn.image f (((continuousOn_iff_continuous_domRestrict.2 hf.continuous)).mono
      (sdiff_subset.trans hAU))
  have hoff : f '' (A \ middle c) ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxK : f x ∈ K
    · refine Or.inl (by_contra fun hi ↦ ?_)
      obtain ⟨y, hy, hyx⟩ := hfr.subset (show f x ∈ frontier K from
        ⟨subset_closure hxK, hi⟩)
      exact hx.2 (injOn_iff_injective.2 hf.injective (hAU (hmid hy)) (hAU hx.1) hyx ▸ hy)
    · exact Or.inr hxK
  exact hS.subset_or_subset isOpen_interior hKc.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hoff

/-- A planar closed set with a bicollared sphere in it that does not separate it maps into the
ball with the sphere on the rim. -/
theorem exists_ball_chart {c : S2 × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c) {A : Set X}
    (hA : IsPlanar A) (hmid : middle c ⊆ A) (hconn : IsPreconnected (A \ middle c)) :
    ∃ (W : Set X) (G : X → E3), IsOpen W ∧ A \ middle c ⊆ W ∧ Disjoint W (middle c) ∧
      ContinuousOn G (W ∪ middle c) ∧ InjOn G (W ∪ middle c) ∧ MapsTo G W (ball 0 1) ∧
      G '' middle c = S2 ∧ ∀ V ⊆ W, IsOpen V → IsOpen (G '' V) := by
  classical
  obtain ⟨U₀, hU₀, hAU₀, f₀, hf₀⟩ := hA
  -- turn the set inward
  obtain ⟨U, g, hU, hAU, hg, K, hKc, hKfr, hKcl, ⟨φ, hφ⟩, hin⟩ :
      ∃ (U : Set X) (g : X → E3), IsOpen U ∧ A ⊆ U ∧ IsOpenEmbedding (U.domRestrict g) ∧
        ∃ K : Set E3, IsCompact K ∧ frontier K = g '' middle c ∧ closure (interior K) = K ∧
          (∃ φ : K ≃ₜ closedBall (0 : E3) 1,
            ∀ x : K, ‖(φ x : E3)‖ = 1 ↔ (x : E3) ∈ frontier K) ∧
          g '' (A \ middle c) ⊆ interior K := by
    obtain ⟨K, hKc, hKfr, hKo, hKcl, hφ, hin | hout⟩ :=
      exists_side_of_planar hc hmid hconn hU₀ hAU₀ hf₀
    · exact ⟨U₀, f₀, hU₀, hAU₀, hf₀, K, hKc, hKfr, hKcl, hφ, hin⟩
    -- invert about an inner point
    have hinj₀ : InjOn f₀ U₀ := injOn_iff_injective.2 hf₀.injective
    have hne : (interior K).Nonempty := by
      rw [← closure_nonempty_iff, hKcl]
      have : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
      exact ((range_nonempty _).image f₀).mono (hKfr ▸ hKc.isClosed.frontier_subset)
    obtain ⟨p, hp⟩ := hne
    have hpA : ∀ x ∈ A, f₀ x ≠ p := fun x hx hxp ↦ by
      by_cases hxm : x ∈ middle c
      · exact (hxp ▸ hKfr.symm.subset (mem_image_of_mem f₀ hxm) : p ∈ frontier K).2 hp
      · exact hout ⟨x, ⟨hx, hxm⟩, rfl⟩ (hxp ▸ interior_subset hp)
    set j : E3 → E3 := inversion p 1 with hj_def
    have hj : ContinuousOn j {p}ᶜ :=
      continuousOn_const.inversion continuousOn_const continuousOn_id fun a ha ↦ ha
    have hjj : ∀ y, j (j y) = y := inversion_inversion p one_ne_zero
    have hjp : ∀ y, j y = p ↔ y = p := fun y ↦ inversion_eq_center one_ne_zero
    have hjd : ∀ y, dist (j y) p = 1 / dist y p := fun y ↦ by
      rw [hj_def, dist_inversion_center, one_pow]
    let U := U₀ ∩ f₀ ⁻¹' {p}ᶜ
    have hcont₀ : ContinuousOn f₀ U₀ := continuousOn_iff_continuous_domRestrict.2 hf₀.continuous
    have hU : IsOpen U := hcont₀.isOpen_inter_preimage hU₀ isOpen_compl_singleton
    have hAU : A ⊆ U := fun x hx ↦ ⟨hAU₀ hx, hpA x hx⟩
    let g : X → E3 := j ∘ f₀
    have hg : IsOpenEmbedding (U.domRestrict g) := by
      refine isOpenEmbedding_domRestrict hU (hj.comp (hcont₀.mono inter_subset_left) fun x hx ↦ hx.2)
        ((inversion_injective p one_ne_zero).comp_injOn (hinj₀.mono inter_subset_left))
        fun V hVU hV ↦ ?_
      rw [image_comp]
      refine Canon.isOpen_image_of_continuousOn_injOn
        (isOpen_image_of_domRestrict hf₀ (hVU.trans inter_subset_left) hV) (hj.mono ?_)
        (inversion_injective p one_ne_zero).injOn
      rintro _ ⟨x, hx, rfl⟩
      exact (hVU hx).2
    obtain ⟨L, hLc, hLfr, hLo, hLcl, hψ, hin | hout'⟩ :=
      exists_side_of_planar hc hmid hconn hU hAU hg
    · exact ⟨U, g, hU, hAU, hg, L, hLc, hLfr, hLcl, hψ, hin⟩
    refine ⟨U, g, hU, hAU, hg, L, hLc, hLfr, hLcl, hψ, ?_⟩
    rcases (A \ middle c).eq_empty_or_nonempty with he | ⟨a, ha⟩
    · simp [he]
    -- the image of the outside with the centre is bounded and clopen off the new frontier
    exfalso
    obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hp)
    obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall p
    let V₁ := {y | j y ∉ K} ∪ {p}
    let V₂ := {y | j y ∈ interior K} ∩ {p}ᶜ
    have hV₁ : IsOpen V₁ := by
      refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
      rcases eq_or_ne y p with rfl | hne
      · have hM1 : 0 < max M 1 := lt_max_of_lt_right one_pos
        refine mem_of_superset (ball_mem_nhds y (one_div_pos.2 hM1)) fun z hz ↦ ?_
        rcases eq_or_ne z y with h | h
        · exact Or.inr h
        refine Or.inl fun hzK ↦ ?_
        have h1 : dist (j z) y ≤ max M 1 := (mem_closedBall.1 (hM hzK)).trans (le_max_left _ _)
        rw [hjd, div_le_iff₀ (dist_pos.2 h)] at h1
        rw [mem_ball, lt_div_iff₀ hM1] at hz
        linarith
      · refine mem_of_superset ((hj.continuousAt (isOpen_compl_singleton.mem_nhds hne))
          (hKc.isClosed.isOpen_compl.mem_nhds (hy.resolve_right hne))) fun z hz ↦ Or.inl hz
    have hV₂ : IsOpen V₂ := by
      rw [show V₂ = {p}ᶜ ∩ j ⁻¹' interior K from inter_comm _ _]
      exact hj.isOpen_inter_preimage isOpen_compl_singleton isOpen_interior
    have hdisj : Disjoint V₁ V₂ := disjoint_left.2 fun y hy hy₂ ↦
      hy.elim (fun h ↦ h (interior_subset hy₂.1)) hy₂.2
    have hcover : Lᶜ ⊆ V₁ ∪ V₂ := fun y hy ↦ by
      rcases eq_or_ne y p with rfl | hne
      · exact Or.inl (Or.inr rfl)
      by_cases hjy : j y ∈ K
      · refine Or.inr ⟨by_contra fun hi ↦ ?_, hne⟩
        obtain ⟨x, hx, hxy⟩ := hKfr.subset (show j y ∈ frontier K from ⟨subset_closure hjy, hi⟩)
        refine hy (hLc.isClosed.frontier_subset (hLfr.symm.subset ⟨x, hx, ?_⟩))
        rw [show g x = j (f₀ x) from rfl, hxy, hjj]
      · exact Or.inl (Or.inl hjy)
    have hbdd : Bornology.IsBounded V₁ := by
      refine (Metric.isBounded_closedBall (x := p) (r := 1 / r)).subset ?_
      rintro y (hy | rfl)
      · rw [mem_closedBall]
        have h : r ≤ dist (j y) p := not_lt.1 fun h ↦ hy (interior_subset (hrK (mem_ball.2 h)))
        rw [hjd] at h
        rcases eq_or_ne y p with rfl | hne
        · simp [hr.le]
        rw [le_div_iff₀ (dist_pos.2 hne)] at h
        rw [le_div_iff₀ hr]
        linarith
      · simp [hr.le]
    rcases hLo.subset_or_subset hV₁ hV₂ hdisj hcover with h | h
    · refine NormedSpace.unbounded_univ ℝ E3 ?_
      rw [← union_compl_self L]
      exact hLc.isBounded.union (hbdd.subset h)
    · refine interior_subset (h (hout' ⟨a, ha, rfl⟩)).1 |> fun (h' : j (g a) ∈ K) ↦ ?_
      rw [show g a = j (f₀ a) from rfl, hjj] at h'
      exact hout ⟨a, ha, rfl⟩ h'
  have hgc : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.2 hg.continuous
  have hgi : InjOn g U := injOn_iff_injective.2 hg.injective
  let Φ : E3 → E3 := fun y ↦ if h : y ∈ K then (φ ⟨y, h⟩ : E3) else 0
  have hΦ : ∀ (y : E3) (h : y ∈ K), Φ y = φ ⟨y, h⟩ := fun y h ↦ dif_pos h
  have hΦc : ContinuousOn Φ K := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp φ.continuous).congr fun y ↦ (hΦ y y.2).symm)
  have hΦi : InjOn Φ K := fun y hy z hz h ↦ by
    rw [hΦ y hy, hΦ z hz] at h
    exact congrArg Subtype.val (φ.injective (Subtype.ext h))
  have hmemK : ∀ x ∈ middle c, g x ∈ K := fun x hx ↦
    hKc.isClosed.frontier_subset (hKfr.symm.subset (mem_image_of_mem g hx))
  let W := U ∩ g ⁻¹' interior K
  have hmapsK : MapsTo g (W ∪ middle c) K := by
    rintro x (hx | hx)
    exacts [interior_subset hx.2, hmemK x hx]
  have hWU : W ∪ middle c ⊆ U := union_subset inter_subset_left (hmid.trans hAU)
  refine ⟨W, Φ ∘ g, hgc.isOpen_inter_preimage hU isOpen_interior,
    fun x hx ↦ ⟨hAU hx.1, hin (mem_image_of_mem g hx)⟩,
    disjoint_left.2 fun x hx hx' ↦ (hKfr.symm.subset (mem_image_of_mem g hx')).2 hx.2,
    hΦc.comp (hgc.mono hWU) hmapsK, hΦi.comp (hgi.mono hWU) hmapsK, fun x hx ↦ ?_, ?_, ?_⟩
  · have hx' : g x ∈ K := interior_subset hx.2
    rw [mem_ball_zero_iff, Function.comp_apply, hΦ _ hx']
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (φ _).2)
      fun h ↦ ((hφ _).1 h).2 hx.2
  · rw [image_comp, ← hKfr]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hΦ z (hKc.isClosed.frontier_subset hz), mem_sphere_zero_iff_norm]
      exact (hφ _).2 hz
    · intro hy
      obtain ⟨z, hz⟩ := φ.surjective ⟨y, sphere_subset_closedBall hy⟩
      refine ⟨z, (hφ z).1 ?_, ?_⟩
      · rw [hz]
        exact mem_sphere_zero_iff_norm.1 hy
      · rw [hΦ z z.2]
        exact congrArg Subtype.val hz
  · intro V hVW hV
    rw [image_comp]
    refine Canon.isOpen_image_of_continuousOn_injOn
      (isOpen_image_of_domRestrict hg (hVW.trans inter_subset_left) hV) (hΦc.mono ?_)
      (hΦi.mono ?_) <;>
    · rintro _ ⟨x, hx, rfl⟩
      exact interior_subset (hVW hx).2

/-- A continuous injective map of the open collar of the sphere into space is open. -/
theorem isOpenMap_of_collar {H : S2 × Ioo (-1 : ℝ) 1 → E3} (hH : Continuous H)
    (hi : Function.Injective H) : IsOpenMap H := by
  let τ : Ioo (-1 : ℝ) 1 → Ioi (0 : ℝ) := fun s ↦ ⟨(s : ℝ) + 1, by
    rw [mem_Ioi]; linarith [s.2.1]⟩
  have hτ : IsOpenEmbedding τ := isOpen_Ioi.isOpenEmbedding_subtypeVal.of_comp _
    ((Homeomorph.addRight (1 : ℝ)).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal :)
  let J : S2 × Ioo (-1 : ℝ) 1 → E3 := fun p ↦
    ((homeomorphUnitSphereProd E3).symm (p.1, τ p.2) : E3)
  have hJ : IsOpenEmbedding J := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd E3).symm.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hτ))
  have : Nonempty (S2 × Ioo (-1 : ℝ) 1) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, by simp⟩)⟩
  let e := hJ.toOpenPartialHomeomorph J
  intro V hV
  have hsymm : ∀ p, e.symm (J p) = p := fun p ↦ hJ.toOpenPartialHomeomorph_left_inv
  have : H '' V = (H ∘ e.symm) '' (J '' V) := by
    rw [image_image]
    simp [hsymm]
  rw [this]
  refine Canon.isOpen_image_of_continuousOn_injOn (hJ.isOpenMap V hV) ?_ ?_
  · refine hH.comp_continuousOn (e.continuousOn_symm.mono ?_)
    simp only [e, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact image_subset_range J V
  · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ h
    simp only [Function.comp_apply, hsymm] at h
    rw [hi h]

/-- The union of two planar sets on the two sides of a sphere is planar, the second set having a
point off its interior. -/
theorem isPlanar_union_aux [CompletelyNormalSpace X] {c : S2 × Ioo (-1 : ℝ) 1 → X}
    (hc : IsOpenEmbedding c) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∩ B ⊆ middle c) (hneg : ∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) ≤ 0 → c (v, s) ∈ A)
    (hpos : ∀ v (s : Ioo (-1 : ℝ) 1), 0 ≤ (s : ℝ) → c (v, s) ∈ B)
    (hAc : IsPreconnected (A \ middle c)) (hBc : IsPreconnected (B \ middle c))
    (hAp : IsPlanar A) (hBp : IsPlanar B) {x₀ : X} (hx₀ : x₀ ∈ B) (hx₀R : x₀ ∉ middle c)
    (hx₀B : x₀ ∉ interior B) : IsPlanar (A ∪ B) := by
  classical
  have hmA : middle c ⊆ A := by
    rintro _ ⟨v, rfl⟩
    exact hneg v _ le_rfl
  have hmB : middle c ⊆ B := by
    rintro _ ⟨v, rfl⟩
    exact hpos v _ le_rfl
  obtain ⟨W₁, G₁, hW₁, hAW₁, hd₁, hc₁, hi₁, hm₁, hS₁, ho₁⟩ := exists_ball_chart hc hAp hmA hAc
  obtain ⟨W₂, G₂, hW₂, hBW₂, hd₂, hc₂, hi₂, hm₂, hS₂, ho₂⟩ := exists_ball_chart hc hBp hmB hBc
  -- a point of the ball missed by the second set
  obtain ⟨q, hq, hqB⟩ : ∃ q ∈ ball (0 : E3) 1, ∀ y ∈ B \ middle c, G₂ y ≠ q := by
    obtain ⟨y, hyW, hyB⟩ : ∃ y ∈ W₂, y ∉ B := by
      by_contra! h
      exact hx₀B (interior_maximal h hW₂ (hBW₂ ⟨hx₀, hx₀R⟩))
    exact ⟨G₂ y, hm₂ hyW, fun z hz h ↦
      hyB (hi₂ (Or.inl (hBW₂ hz)) (Or.inl hyW) h ▸ hz.1)⟩
  -- move it to the centre
  rw [mem_ball_zero_iff] at hq
  obtain ⟨hMb, hMn⟩ := Canon.DiscInBall.bijOn_moveCentre hq
  set N := Canon.DiscInBall.moveCentre q
  have hN0 : N 0 = q := by simp [N, Canon.DiscInBall.moveCentre]
  have hNfix : ∀ v ∈ S2, N v = v := fun v hv ↦ by
    simp [N, Canon.DiscInBall.moveCentre, mem_sphere_zero_iff_norm.1 hv]
  let h := Function.invFunOn N (closedBall 0 1)
  have hinv : InvOn h N (closedBall 0 1) (closedBall 0 1) := hMb.invOn_invFunOn
  have hhm : MapsTo h (closedBall 0 1) (closedBall 0 1) := hMb.surjOn.mapsTo_invFunOn
  have hhc : ContinuousOn h (closedBall 0 1) :=
    (Canon.continuousOn_invFunOn (isCompact_closedBall _ _)
      (Canon.DiscInBall.continuous_moveCentre q).continuousOn hMb.injOn).mono hMb.surjOn
  have hhS : ∀ y ∈ S2, h y = y := fun y hy ↦ by
    conv_lhs => rw [← hNfix y hy]
    exact hinv.1 (sphere_subset_closedBall hy)
  -- match the spheres
  have hθ : ∀ G : X → E3, ContinuousOn G (middle c) → InjOn G (middle c) → G '' middle c = S2 →
      ∃ θ : S2 ≃ₜ S2, ∀ v, (θ v : E3) = G (c (v, ⟨0, by simp⟩)) := fun G hG hGi hGS ↦ by
    have hmem : ∀ v, G (c (v, ⟨0, by simp⟩)) ∈ S2 := fun v ↦ hGS.subset ⟨_, ⟨v, rfl⟩, rfl⟩
    let θ : S2 → S2 := fun v ↦ ⟨G (c (v, ⟨0, by simp⟩)), hmem v⟩
    have hcont : Continuous θ := Continuous.subtype_mk
      (hG.comp_continuous (hc.continuous.comp (continuous_id.prodMk continuous_const))
        fun v ↦ ⟨v, rfl⟩) _
    have hbij : Function.Bijective θ := ⟨fun v w h ↦ by
        simpa using congrArg Prod.fst (hc.injective (hGi ⟨v, rfl⟩ ⟨w, rfl⟩ (congrArg Subtype.val h))),
      fun y ↦ by
        obtain ⟨_, ⟨v, rfl⟩, hy⟩ := hGS.symm.subset y.2
        exact ⟨v, Subtype.ext hy⟩⟩
    exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ hbij), fun v ↦ rfl⟩
  obtain ⟨θ₁, hθ₁⟩ := hθ G₁ (hc₁.mono subset_union_right) (hi₁.mono subset_union_right) hS₁
  obtain ⟨θ₂, hθ₂⟩ := hθ G₂ (hc₂.mono subset_union_right) (hi₂.mono subset_union_right) hS₂
  set T := Canon.radialHomeomorph (θ₂.symm.trans θ₁)
  -- separate the two open halves
  obtain ⟨O₁, O₂, hO₁, hO₂, hAO, hBO, hOd⟩ : SeparatedNhds (A \ middle c) (B \ middle c) := by
    refine separatedNhds_iff_disjoint.2 (CompletelyNormalSpace.completely_normal ?_ ?_)
    · exact disjoint_left.2 fun x hx hx' ↦
        hx'.2 (hAB ⟨closure_minimal sdiff_subset hA hx, hx'.1⟩)
    · exact disjoint_left.2 fun x hx hx' ↦
        hx.2 (hAB ⟨hx.1, closure_minimal sdiff_subset hB hx'⟩)
  set R := middle c with hR
  let P₁ := W₁ ∩ O₁
  let P₂ := (W₂ ∩ O₂) ∩ G₂ ⁻¹' {q}ᶜ
  have hP₁ : IsOpen P₁ := hW₁.inter hO₁
  have hP₂ : IsOpen P₂ := (hc₂.mono (inter_subset_left.trans subset_union_left)).isOpen_inter_preimage
    (hW₂.inter hO₂) isOpen_compl_singleton
  have hP₁A : A \ R ⊆ P₁ := fun x hx ↦ ⟨hAW₁ hx, hAO hx⟩
  have hP₂B : B \ R ⊆ P₂ := fun x hx ↦ ⟨⟨hBW₂ hx, hBO hx⟩, hqB x hx⟩
  have hP : Disjoint P₁ P₂ := (hOd.mono inter_subset_right
    (inter_subset_left.trans inter_subset_right))
  set out : X → E3 := fun x ↦ inversion 0 1 (T (h (G₂ x))) with hout
  have hG₂m : MapsTo G₂ (P₂ ∪ R) (closedBall 0 1) := by
    rintro x (hx | hx)
    · exact ball_subset_closedBall (hm₂ hx.1.1)
    · exact sphere_subset_closedBall (hS₂.subset ⟨x, hx, rfl⟩)
  have hG₂q : ∀ x ∈ P₂ ∪ R, T (h (G₂ x)) ≠ 0 := fun x hx h0 ↦ by
    have h1 : h (G₂ x) = 0 := by
      rw [← norm_eq_zero, ← Canon.norm_radialHomeomorph (θ₂.symm.trans θ₁), h0, norm_zero]
    have h2 : G₂ x = q := by rw [← hN0, ← h1, hinv.2 (hG₂m hx)]
    rcases hx with hx | hx
    · exact hx.2 h2
    · exact hq.ne (h2 ▸ mem_sphere_zero_iff_norm.1 (hS₂.subset ⟨x, hx, rfl⟩))
  have hsub₂ : P₂ ∪ R ⊆ W₂ ∪ R := union_subset_union_left _ fun x hx ↦ hx.1.1
  have hout_c : ContinuousOn out (P₂ ∪ R) :=
    continuousOn_const.inversion continuousOn_const
      (T.continuous.comp_continuousOn (hhc.comp (hc₂.mono hsub₂) hG₂m)) fun x hx ↦ hG₂q x hx
  have hout_i : InjOn out (P₂ ∪ R) := fun x hx y hy e ↦
    hi₂ (hsub₂ hx) (hsub₂ hy)
      (hinv.2.injOn (hG₂m hx) (hG₂m hy)
        (T.injective (inversion_injective _ one_ne_zero e)))
  have hout_n : ∀ x ∈ P₂, 1 < ‖out x‖ := fun x hx ↦ by
    have hlt : ‖h (G₂ x)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hhm (hG₂m (Or.inl hx)))) fun h1 ↦ ?_
      have := (hMn _ (hhm (hG₂m (Or.inl hx)))).2 h1
      rw [hinv.2 (hG₂m (Or.inl hx))] at this
      exact (mem_ball_zero_iff.1 (hm₂ hx.1.1)).ne this
    have hne : 0 < ‖T (h (G₂ x))‖ := norm_pos_iff.2 (hG₂q x (Or.inl hx))
    rw [← dist_zero_right, hout, dist_inversion_center, one_pow, dist_zero_right, lt_div_iff₀ hne,
      one_mul, Canon.norm_radialHomeomorph]
    exact hlt
  have hout_R : ∀ x ∈ R, out x = G₁ x := by
    rintro _ ⟨v, rfl⟩
    have h1 : h (G₂ (c (v, ⟨0, by simp⟩))) = θ₂ v := by rw [← hθ₂ v, hhS _ (θ₂ v).2]
    simp only [hout, h1, T, Canon.radialHomeomorph_coe, Homeomorph.trans_apply,
      Homeomorph.symm_apply_apply]
    rw [inversion_of_mem_sphere (θ₁ v).2, hθ₁]
  -- the map
  let F : X → E3 := P₂.piecewise out G₁
  have hR₂ : ∀ x ∈ R, x ∉ P₂ := fun x hx hx' ↦ disjoint_left.1 hd₂ hx'.1.1 hx
  have hF₁ : EqOn F G₁ (P₁ ∪ R) := fun x hx ↦
    piecewise_eq_of_notMem _ _ _ (hx.elim (fun h h' ↦ disjoint_left.1 hP h h') (hR₂ x))
  have hF₂ : EqOn F out (P₂ ∪ R) := by
    rintro x (hx | hx)
    · exact piecewise_eq_of_mem _ _ _ hx
    · rw [hout_R x hx]
      exact piecewise_eq_of_notMem _ _ _ (hR₂ x hx)
  have hsub₁ : P₁ ∪ R ⊆ W₁ ∪ R := union_subset_union_left _ fun x hx ↦ hx.1
  have hrange : range c ⊆ P₁ ∪ P₂ ∪ R := by
    rintro _ ⟨⟨v, s⟩, rfl⟩
    by_cases hsR : c (v, s) ∈ R
    · exact Or.inr hsR
    rcases le_total (s : ℝ) 0 with hs | hs
    · exact Or.inl (Or.inl (hP₁A ⟨hneg v s hs, hsR⟩))
    · exact Or.inl (Or.inr (hP₂B ⟨hpos v s hs, hsR⟩))
  have hRr : R ⊆ range c := range_comp_subset_range (fun v ↦ (v, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1))) c
  set D := P₁ ∪ P₂ ∪ R with hD
  have hDo : IsOpen D := by
    rw [show D = P₁ ∪ P₂ ∪ range c from Subset.antisymm (union_subset_union_right _ hRr)
      (union_subset subset_union_left hrange)]
    exact (hP₁.union hP₂).union hc.isOpen_range
  have hF₁c : ContinuousOn F (P₁ ∪ R) := (hc₁.mono hsub₁).congr hF₁
  have hF₂c : ContinuousOn F (P₂ ∪ R) := hout_c.congr hF₂
  have hFc : ContinuousOn F D := by
    have hD' : D = (P₁ ∪ R) ∪ (P₂ ∪ R) := union_union_distrib_right P₁ P₂ R
    intro x hx
    rcases hx with (hx | hx) | hx
    · exact (hF₁c.continuousWithinAt (Or.inl hx)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (mem_of_superset (hP₁.mem_nhds hx) subset_union_left))
    · exact (hF₂c.continuousWithinAt (Or.inl hx)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (mem_of_superset (hP₂.mem_nhds hx) subset_union_left))
    · rw [hD']
      exact (hF₁c.continuousWithinAt (Or.inr hx)).union (hF₂c.continuousWithinAt (Or.inr hx))
  have hn₁ : ∀ x ∈ P₁, ‖F x‖ < 1 := fun x hx ↦ by
    rw [hF₁ (Or.inl hx)]
    exact mem_ball_zero_iff.1 (hm₁ hx.1)
  have hn₂ : ∀ x ∈ P₂, 1 < ‖F x‖ := fun x hx ↦ by
    rw [hF₂ (Or.inl hx)]
    exact hout_n x hx
  have hn₀ : ∀ x ∈ R, ‖F x‖ = 1 := fun x hx ↦ by
    rw [hF₁ (Or.inr hx)]
    exact mem_sphere_zero_iff_norm.1 (hS₁.subset ⟨x, hx, rfl⟩)
  have hFi : InjOn F D := by
    intro x hx y hy e
    have e' := congrArg norm e
    rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
    · exact (hi₁.mono hsub₁) (Or.inl hx) (Or.inl hy) (by rwa [← hF₁ (Or.inl hx), ← hF₁ (Or.inl hy)])
    · linarith [hn₁ x hx, hn₂ y hy]
    · linarith [hn₁ x hx, hn₀ y hy]
    · linarith [hn₂ x hx, hn₁ y hy]
    · exact hout_i (Or.inl hx) (Or.inl hy) (by rwa [← hF₂ (Or.inl hx), ← hF₂ (Or.inl hy)])
    · linarith [hn₂ x hx, hn₀ y hy]
    · linarith [hn₀ x hx, hn₁ y hy]
    · linarith [hn₀ x hx, hn₂ y hy]
    · exact (hi₁.mono hsub₁) (Or.inr hx) (Or.inr hy) (by rwa [← hF₁ (Or.inr hx), ← hF₁ (Or.inr hy)])
  refine ⟨D, hDo, fun x hx ↦ ?_, F, isOpenEmbedding_domRestrict hDo hFc hFi fun V hVD hV ↦ ?_⟩
  · by_cases hxR : x ∈ R
    · exact Or.inr hxR
    exact hx.elim (fun h ↦ Or.inl (Or.inl (hP₁A ⟨h, hxR⟩))) fun h ↦ Or.inl (Or.inr (hP₂B ⟨h, hxR⟩))
  have hV' : F '' V = G₁ '' (V ∩ P₁) ∪ out '' (V ∩ P₂) ∪ (F ∘ c) '' (c ⁻¹' V) := by
    rw [image_comp, image_preimage_eq_inter_range,
      ← (hF₁.mono (inter_subset_right.trans subset_union_left)).image_eq,
      ← (hF₂.mono (inter_subset_right.trans subset_union_left)).image_eq, ← image_union, ← image_union]
    congr 1
    refine Subset.antisymm (fun x hx ↦ ?_)
      (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
    rcases hVD hx with (h | h) | h
    exacts [Or.inl (Or.inl ⟨hx, h⟩), Or.inl (Or.inr ⟨hx, h⟩), Or.inr ⟨hx, hRr h⟩]
  rw [hV']
  refine ((ho₁ _ (inter_subset_right.trans inter_subset_left) (hV.inter hP₁)).union ?_).union ?_
  · have hball : G₂ '' (V ∩ P₂) ⊆ closedBall 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact hG₂m (Or.inl hx.2)
    rw [show out = (fun y ↦ inversion 0 1 (T (h y))) ∘ G₂ from rfl, image_comp]
    refine Canon.isOpen_image_of_continuousOn_injOn
      (ho₂ _ (fun x hx ↦ hx.2.1.1) (hV.inter hP₂))
      (continuousOn_const.inversion continuousOn_const
        (T.continuous.comp_continuousOn (hhc.mono hball)) ?_) fun a ha b hb e ↦
      hinv.2.injOn (hball ha) (hball hb) (T.injective (inversion_injective _ one_ne_zero e))
    rintro _ ⟨x, hx, rfl⟩
    exact hG₂q x (Or.inl hx.2)
  · exact isOpenMap_of_collar (hFc.comp_continuous hc.continuous fun p ↦ hrange ⟨p, rfl⟩)
      (fun p p' e ↦ hc.injective (hFi (hrange ⟨p, rfl⟩) (hrange ⟨p', rfl⟩) e)) _
      (hV.preimage hc.continuous)

/-- Two closed planar sets on the two sides of a bicollared sphere, meeting only in it and not
forming an open set together, have planar union. -/
theorem isPlanar_union_of_collar [CompletelyNormalSpace X] {c : S2 × Ioo (-1 : ℝ) 1 → X}
    (hc : IsOpenEmbedding c) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∩ B ⊆ middle c) (hneg : ∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) ≤ 0 → c (v, s) ∈ A)
    (hpos : ∀ v (s : Ioo (-1 : ℝ) 1), 0 ≤ (s : ℝ) → c (v, s) ∈ B)
    (hAc : IsPreconnected (A \ middle c)) (hBc : IsPreconnected (B \ middle c))
    (hAp : IsPlanar A) (hBp : IsPlanar B) (hnot : ¬IsOpen (A ∪ B)) : IsPlanar (A ∪ B) := by
  obtain ⟨x, hx, hxi⟩ : ∃ x ∈ A ∪ B, x ∉ interior (A ∪ B) := by
    by_contra! h
    exact hnot (isOpen_iff_mem_nhds.2 fun x hx ↦ mem_interior_iff_mem_nhds.1 (h x hx))
  have hxR : x ∉ middle c := by
    rintro ⟨v, rfl⟩
    refine hxi (interior_maximal ?_ hc.isOpen_range (mem_range_self _))
    rintro _ ⟨⟨w, s⟩, rfl⟩
    exact (le_total (s : ℝ) 0).elim (fun h ↦ Or.inl (hneg w s h)) fun h ↦ Or.inr (hpos w s h)
  rcases hx with hxA | hxB
  · -- turn the collar round
    have hneg' : ∀ s : Ioo (-1 : ℝ) 1, -(s : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun s ↦
      ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
    let ν : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun s ↦ ⟨-(s : ℝ), hneg' s⟩
    have hν : IsOpenEmbedding ν := isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp _
      ((Homeomorph.neg ℝ).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal :)
    have hm : middle (fun p ↦ c (p.1, ν p.2)) = middle c := by
      simp [middle, ν]
    rw [union_comm]
    refine isPlanar_union_aux (c := fun p ↦ c (p.1, ν p.2))
      (hc.comp (IsOpenEmbedding.id.prodMap hν)) hB hA (by rwa [hm, inter_comm])
      (fun v s hs ↦ hpos v _ (neg_nonneg.2 hs)) (fun v s hs ↦ hneg v _ (neg_nonpos.2 hs))
      (hm ▸ hBc) (hm ▸ hAc) hBp hAp hxA (hm ▸ hxR) fun h ↦
      hxi (interior_mono subset_union_left h)
  · exact isPlanar_union_aux hc hA hB hAB hneg hpos hAc hBc hAp hBp hxB hxR fun h ↦
      hxi (interior_mono subset_union_right h)

end KneserMilnor

end
