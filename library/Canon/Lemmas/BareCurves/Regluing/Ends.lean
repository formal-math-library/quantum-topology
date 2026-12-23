/-
Lemmas only: Riemann surfaces with one end that are discs.
-/
import Canon.Lemmas.BareCurves.DoubleGenus
import Canon.Lemmas.BareCurves.Node.Euler
import Canon.Lemmas.BareCurves.Regluing.Poles
import Canon.Lemmas.Kleinian.Univalent.Pole
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Match
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Filled

/-!
# Riemann surfaces with one end that are discs

Let a connected surface have one end, an annulus, and Euler characteristic one.  When a disc fills
the end, it becomes a sphere.  So there is one coordinate on the surface that has a simple pole in
the disc, with a given principal part.

## Main definition

* `BareCurves.IsEndCoordinate`: such coordinates.

## Main result

* `BareCurves.exists_isEndCoordinate`: the coordinate.
-/

open AlgebraicTopology Function Manifold Metric Set Topology
open StableMappingClass.Moduli (ring)

noncomputable section

namespace BareCurves

/-- Annuli have the Euler characteristic zero. -/
theorem isHomologyFinite_ring {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsHomologyFinite ↥(ring a b) 3 ∧ eulerCharacteristic ↥(ring a b) = 0 := by
  have h : {z : ℂ | ‖z‖ ∈ Ioo a b} = ring a b := rfl
  exact h ▸ eulerCharacteristic_ring (convex_Ioo a b) (nonempty_Ioo.2 hab) fun t ht =>
    ha.trans_lt ht.1

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The function `F` on the part `C` of a surface, whose end is parametrised by the annulus `Φ`, has
a simple pole in the disc that fills the end. -/
structure IsEndCoordinate (r : ℝ) (C : Set Y) (Φ : ℂ → Y) (F : Y → ℂ) (k : ℂ → ℂ) : Prop where
  mdifferentiableAt : ∀ y ∈ C, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y
  differentiableOn : DifferentiableOn ℂ k (ball 0 1)
  apply_zero : k 0 = 0
  apply_end : ∀ u ∈ ring r 1, F (Φ u) = r / u + k u

variable [RiemannSurface Y]

/-- **A surface with one end and Euler characteristic one is a disc.** -/
theorem exists_isEndCoordinate [ConnectedSpace Y] {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s < 1)
    {Φ : ℂ → Y} (hΦ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (ring r 1)) (hi : InjOn Φ (ring r 1))
    (hcl : IsClosed (Φ '' {u | r < ‖u‖ ∧ ‖u‖ ≤ s})) (hK : IsCompact (Φ '' ring r s)ᶜ) {N : ℕ}
    (hN : IsHomologyFinite Y N) (hχ : 1 ≤ eulerCharacteristic Y) :
    ∃ (F : Y → ℂ) (k : ℂ → ℂ), IsEndCoordinate r univ Φ F k ∧ Injective F ∧
      (∀ u, ‖u‖ ≤ 1 / 2 → ‖k u‖ ≤ 1284 * r) ∧
      (∀ w, w ∈ range F ↔ ∀ u, 0 < ‖u‖ → ‖u‖ ≤ r → w ≠ r / u + k u) ∧
      ∀ F' k', IsEndCoordinate r univ Φ F' k' → F' = F := by
  have hring : IsOpen (ring r 1) := StableMappingClass.Moduli.isOpen_ring r 1
  have hr1 : r < 1 := hrs.trans hs
  obtain ⟨X, _, _, _, _, j, c, hj, hjl, hc, -, hcΦ, hcov, hcn⟩ :=
    StableMappingClass.Moduli.exists_capped (m := 1) (fun _ => r) (fun _ => s) (fun _ => hr.le)
      (fun _ => hrs) (fun _ => hs) (fun _ => Φ)
      (fun _ u hu => StableMappingClass.Moduli.isLocalDiffeomorphAt_of_injOn hring hΦ hi hu)
      (fun _ => hi) (fun p q hpq => absurd (Subsingleton.elim p q) hpq) (fun _ => hcl)
      (by rwa [iUnion_const])
  replace hcov : range j ∪ (c 0).source = univ :=
    (congrArg (range j ∪ ·) (iSup_unique (f := fun p => (c p).source)).symm).trans hcov
  replace hcn := hcn 0
  replace hcΦ := hcΦ 0
  obtain ⟨hc, ht⟩ := hc 0
  set e := c 0
  have he (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1) : e.symm u ∈ e.source ∧ e (e.symm u) = u :=
    ⟨e.map_target (ht ▸ hu), e.right_inv (ht ▸ hu)⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsub : ring r 1 ⊆ ball 0 1 := fun u hu => mem_ball_zero_iff.2 hu.2
  -- the points of the disc that belong to the surface
  have hmem (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1) : e.symm u ∈ range j ↔ r < ‖u‖ :=
    ⟨fun h => not_le.1 fun h1 => hcn u h1 h, fun h =>
      ⟨Φ u, (hcΦ u ⟨h, mem_ball_zero_iff.1 hu⟩).symm⟩⟩
  have hsrc : e.source = e.symm '' ball 0 1 := by
    rw [← ht, e.symm_image_target_eq_source]
  have hinter : range j ∩ e.source = e.symm '' ring r 1 := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      rw [hsrc] at h2
      obtain ⟨u, hu, rfl⟩ := h2
      exact ⟨u, ⟨(hmem u hu).1 h1, mem_ball_zero_iff.1 hu⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(hmem u (hsub hu)).2 hu.1, (he u (hsub hu)).1⟩
  -- the surface is connected
  have : ConnectedSpace X := by
    have h1 : IsPreconnected (range j ∪ e.source) := by
      obtain ⟨-, u, hu⟩ := StableMappingClass.Moduli.isPreconnected_ring_and_nonempty hr.le hr1
      have h2 : e.symm u ∈ range j ∩ e.source := hinter ▸ mem_image_of_mem _ hu
      refine IsPreconnected.union _ h2.1 h2.2 (isPreconnected_range hj.continuous) ?_
      rw [hsrc]
      exact (convex_ball (0 : ℂ) 1).isPreconnected.image _
        (e.continuousOn_symm.mono (ht ▸ subset_rfl))
    exact { toPreconnectedSpace := ⟨hcov ▸ h1⟩, toNonempty := ⟨e.symm 0⟩ }
  -- the genus
  have hgenus : Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) = 0 := by
    have h1 : interior (range j) ∪ interior e.source = univ := by
      rw [hj.isOpen_range.interior_eq, e.open_source.interior_eq, hcov]
    have e1 : Y ≃ₜ range j := hj.isEmbedding.toHomeomorph
    have e2 : ball (0 : ℂ) 1 ≃ₜ e.source :=
      (Homeomorph.setCongr ht.symm).trans e.toHomeomorphSourceTarget.symm
    have e3 : ring r 1 ≃ₜ ↥(range j ∩ e.source) :=
      e.symm.homeomorphOfImageSubsetSource (hsub.trans ht.ge) hinter.symm
    have h2 := isHomologyFinite_of_convex (convex_ball (0 : ℂ) 1)
    have h3 := isHomologyFinite_ring hr.le hr1
    have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, h0⟩
    have h4 : eulerCharacteristic (ball (0 : ℂ) 1) = 1 :=
      BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _
    have h5 := (IsHomologyFinite.of_cover (N := max N 3) (range j) e.source h1
      ((hN.of_homeomorph e1).mono (le_max_left ..))
      ((h2.of_homeomorph e2).mono (by omega)) ((h3.1.of_homeomorph e3).mono (le_max_right ..))).2
    rw [← eulerCharacteristic_eq_of_homeomorph e1, ← eulerCharacteristic_eq_of_homeomorph e2,
      ← eulerCharacteristic_eq_of_homeomorph e3, h3.2, h4, eulerCharacteristic_eq_sub_finrank] at h5
    have h6 : Nat.card (ConnectedComponents X) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
    omega
  obtain ⟨f, hf⟩ := StableMappingClass.Moduli.exists_isAffineCoordinate hgenus (e.symm 0)
  obtain ⟨α, k₀, hα, hk₀, hfk⟩ := exists_principalPart hf hc ht rfl
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set β : ℂ := r / α
  have hβ : β ≠ 0 := div_ne_zero hr0 hα
  let f₁ : X → ℂ := fun x => β * (f x - k₀ 0)
  let k : ℂ → ℂ := fun u => β * (k₀ u - k₀ 0)
  have hf₁ (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1 \ {0}) : f₁ (e.symm u) = r / u + k u := by
    simp only [f₁, k, hfk u hu, β]
    have := hu.2
    field_simp
    ring
  have hjp (y : Y) : j y ≠ e.symm 0 := fun h => hcn 0 (by simpa using hr.le) ⟨y, h⟩
  have hne {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (h : u ≠ 0) : e.symm u ≠ e.symm 0 := fun h1 =>
    h (by rw [← (he u hu).2, h1, (he 0 h0).2])
  have hinj {x x' : X} (hx : x ≠ e.symm 0) (hx' : x' ≠ e.symm 0) (h : f₁ x = f₁ x') : x = x' :=
    (hf.existsUnique (f x')).unique ⟨hx, sub_left_injective (mul_left_cancel₀ hβ h)⟩ ⟨hx', rfl⟩
  have hsurj (w : ℂ) : ∃ x, x ≠ e.symm 0 ∧ f₁ x = w := by
    obtain ⟨x, ⟨hx, h⟩, -⟩ := hf.existsUnique (w / β + k₀ 0)
    exact ⟨x, hx, by simp only [f₁, h, add_sub_cancel_right, mul_div_cancel₀ _ hβ]⟩
  have hk : IsEndCoordinate r univ Φ (f₁ ∘ j) k := by
    refine ⟨fun y _ => ?_, ((hk₀.sub_const _).const_mul _), by simp [k], fun u hu => ?_⟩
    · have h1 : DifferentiableAt ℂ (fun z => β * (z - k₀ 0)) (f (j y)) := by fun_prop
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => f (j y)) y :=
        (hf.mdifferentiableAt _ (hjp y)).comp y ((hjl y).mdifferentiableAt (by simp))
      exact MDifferentiableAt.comp (g := fun z => β * (z - k₀ 0)) y h1.mdifferentiableAt h2
    · rw [comp_apply, ← hcΦ u hu]
      exact hf₁ u ⟨hsub hu, norm_pos_iff.1 (hr.trans hu.1)⟩
  refine ⟨f₁ ∘ j, k, hk, fun y y' h => hj.injective (hinj (hjp y) (hjp y') h), fun u hu => ?_,
    fun w => ?_, fun F' k' h => ?_⟩
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ e.source := by
      by_contra! h1
      have h2 : IsCompact (ball (0 : ℂ) 1) := by
        rw [← ht, ← e.image_source_eq_target, eq_univ_of_forall h1]
        exact isCompact_univ.image_of_continuousOn (e.continuousOn.mono fun x _ => h1 x)
      rcases isClopen_iff.1 ⟨h2.isClosed, isOpen_ball⟩ with h3 | h3
      · exact notMem_empty _ (h3 ▸ h0)
      · have h4 : (1 : ℂ) ∈ ball (0 : ℂ) 1 := h3 ▸ mem_univ _
        simp at h4
    have h1 {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : x₀ ≠ e.symm u := fun h => hx₀ (h ▸ (he u hu).1)
    have h2 := Kleinian.Univalent.norm_sub_le_of_pole (a := f₁ x₀) hr hk.differentiableOn
      (fun u hu v hv h => ?_) (fun u hu h => ?_) hu
    · rwa [hk.apply_zero, sub_zero] at h2
    · change r / u + k u = r / v + k v at h
      rw [← hf₁ u hu, ← hf₁ v hv] at h
      rw [← (he u hu.1).2, hinj (hne hu.1 hu.2) (hne hv.1 hv.2) h, (he v hv.1).2]
    · rw [← hf₁ u hu] at h
      exact h1 hu.1 (hinj (hne hu.1 hu.2) (h1 h0) h).symm
  · constructor
    · rintro ⟨y, rfl⟩ u hu hur h
      have h1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hur.trans_lt hr1)
      have h2 : u ≠ 0 := norm_pos_iff.1 hu
      rw [← hf₁ u ⟨h1, h2⟩] at h
      exact hcn u hur ⟨y, hinj (hjp y) (hne h1 h2) h⟩
    · intro h
      obtain ⟨x, hx, rfl⟩ := hsurj w
      rcases hcov.ge (mem_univ x) with ⟨y, rfl⟩ | h1
      · exact mem_range_self y
      · rw [hsrc] at h1
        obtain ⟨u, hu, rfl⟩ := h1
        have h2 : u ≠ 0 := fun h => hx (by rw [h])
        by_cases h3 : r < ‖u‖
        · exact ⟨Φ u, congrArg f₁ (hcΦ u ⟨h3, mem_ball_zero_iff.1 hu⟩).symm⟩
        · exact absurd (hf₁ u ⟨hu, h2⟩) (h u (norm_pos_iff.2 h2) (not_lt.1 h3))
  · let E : X → ℂ := extend j (fun y => F' y - f₁ (j y)) fun x => k' (e x) - k (e x)
    have hE (y : Y) : E (j y) = F' y - f₁ (j y) := hj.injective.extend_apply _ _ y
    have hE' (x : X) (hx : x ∈ e.source) : E x = k' (e x) - k (e x) := by
      rw [hsrc] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      by_cases h1 : r < ‖u‖
      · have h2 : u ∈ ring r 1 := ⟨h1, mem_ball_zero_iff.1 hu⟩
        rw [(he u hu).2, hcΦ u h2, hE, h.apply_end u h2]
        exact (congrArg _ (hk.apply_end u h2)).trans (by ring)
      · exact extend_apply' _ _ _ fun h2 => h1 ((hmem u hu).1 h2)
    have hEd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E := fun x => by
      rcases hcov.ge (mem_univ x) with ⟨y, rfl⟩ | hx
      · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => F' y - f₁ (j y)) y :=
          (h.mdifferentiableAt y (mem_univ y)).sub (hk.mdifferentiableAt y (mem_univ y))
        have h2 := (hjl y).localInverse_left_inv (hjl y).localInverse_mem_target
        refine (MDifferentiableAt.comp_of_eq (j y) h1
          ((hjl y).localInverse_mdifferentiableAt (by simp)) h2).congr_of_eventuallyEq ?_
        filter_upwards [(hjl y).localInverse_eventuallyEq_right] with z hz
        exact (congrArg E hz.symm).trans (hE _)
      · have h1 : DifferentiableAt ℂ (fun u => k' u - k u) (e x) := by
          have h2 : ball (0 : ℂ) 1 ∈ 𝓝 (e x) := isOpen_ball.mem_nhds (ht ▸ e.map_source hx)
          exact (h.differentiableOn.differentiableAt h2).sub
            (hk.differentiableOn.differentiableAt h2)
        refine (MDifferentiableAt.comp x h1.mdifferentiableAt
          ((contMDiffAt_of_mem_maximalAtlas hc hx).mdifferentiableAt
            (by simp))).congr_of_eventuallyEq ?_
        filter_upwards [e.open_source.mem_nhds hx] with z hz using hE' z hz
    obtain ⟨v, hv⟩ := hEd.exists_eq_const_of_compactSpace
    have h1 : v = 0 := by
      refine (congrFun hv (e.symm 0)).symm.trans ?_
      rw [hE' _ (he 0 h0).1, (he 0 h0).2, h.apply_zero, hk.apply_zero, sub_zero]
    funext y
    exact sub_eq_zero.1 ((hE y).symm.trans ((congrFun hv (j y)).trans h1))

end BareCurves
