/-
Paths between two marks of a punctured sphere, mapped to a space where the punctures are capped.
-/
import Canon.Lemmas.FloerAnalysis.BP.LogHomotopy

/-!
# Paths in a capped punctured sphere

A set with two marks reads, in a coordinate, as the plane without finitely many punctures, the
marks standing at zero and infinity, and it is mapped to a space in which small circles about
every other puncture bound discs off a bad set.  Extending the map over these discs gives a map
of the punctured plane off the bad set.  There two paths from zero to infinity are homotopic
through the convex combinations of their logarithms, so their images are homotopic rel ends off
the bad set, however often they wind about the punctures.

## Main results

* `FloerAnalysis.BP.exists_cappedExtension`: the extended map.
* `FloerAnalysis.BP.isAvoidingHomotopic_of_cappedSphere`: any two paths are homotopic.
-/

noncomputable section

open Set Filter Function Metric Topology Bornology

namespace FloerAnalysis.BP

/-- The coordinate `f` turns `A` without the marks `a` and `b` into the plane without `P` and
zero, `b` standing at zero and `a` at infinity. -/
structure IsMarkedCoordinate {S : Type*} [TopologicalSpace S] (A : Set S) (a b : S) (f : S → ℂ)
    (P : Set ℂ) : Prop where
  finite : P.Finite
  zero_notMem : (0 : ℂ) ∉ P
  isEmbedding : IsEmbedding ((A \ {a, b}).domRestrict f)
  image_eq : f '' (A \ {a, b}) = (insert 0 P)ᶜ
  ball_disjoint : ∀ K : Set S, IsCompact K → K ⊆ A → ∀ p ∈ P, ∃ r > 0,
    Disjoint (ball p r) (f '' (K \ {a, b}))
  closure_iff : ∀ C ⊆ A \ {a, b}, (b ∈ closure C ↔ (0 : ℂ) ∈ closure (f '' C)) ∧
    (a ∈ closure C ↔ ¬IsBounded (f '' C))

/-- Every puncture of the coordinate has arbitrarily small circles whose images bound discs in
`B`. -/
def HasCaps {S X : Type*} [TopologicalSpace X] (A : Set S) (a b : S) (f : S → ℂ) (P : Set ℂ)
    (e : S → X) (B : Set X) : Prop :=
  ∀ p ∈ P, ∀ R > (0 : ℝ), ∃ r ∈ Ioc 0 R, ∃ F : C(closedBall (0 : ℂ) 1, X), range F ⊆ B ∧
    ∀ (ζ : closedBall (0 : ℂ) 1), ∀ y ∈ A \ {a, b}, ‖(ζ : ℂ)‖ = 1 → f y = p + r • (ζ : ℂ) →
      F ζ = e y

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {A : Set S} {a b : S}
  {f : S → ℂ} {P : Set ℂ} {e : S → X} {B : Set X}

/-- The coordinate has a continuous inverse which reaches `b` at zero and `a` at infinity. -/
theorem IsMarkedCoordinate.exists_inverse (h : IsMarkedCoordinate A a b f P) :
    ∃ g : ℂ → S, ContinuousOn g Pᶜ ∧ g 0 = b ∧ Tendsto g (cobounded ℂ) (𝓝 a) ∧
      (∀ ζ ∈ (insert 0 P)ᶜ, g ζ ∈ A \ {a, b} ∧ f (g ζ) = ζ) ∧
      ∀ y ∈ A \ {a, b}, g (f y) = y := by
  classical
  have : Nonempty S := ⟨a⟩
  set Z := A \ {a, b}
  set g := Function.update (invFunOn f Z) 0 b with hgdef
  have hmem : ∀ ζ ∈ (insert 0 P)ᶜ, g ζ ∈ Z ∧ f (g ζ) = ζ := fun ζ hζ => by
    have h0 : ζ ≠ 0 := fun e0 => hζ (Or.inl e0)
    rw [hgdef, update_of_ne h0]
    exact invFunOn_pos (h.image_eq.symm.subset hζ)
  have hleft : ∀ y ∈ Z, g (f y) = y := fun y hy => by
    have hm := h.image_eq.subset (mem_image_of_mem f hy)
    obtain ⟨h1, h2⟩ := hmem _ hm
    exact congrArg Subtype.val (h.isEmbedding.injective (a₁ := ⟨_, h1⟩) (a₂ := ⟨y, hy⟩) h2)
  have hgo : ContinuousOn g (insert 0 P)ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun ζ : ((insert 0 P)ᶜ : Set ℂ) => (⟨_, (hmem ζ ζ.2).1⟩ : Z) := by
      rw [h.isEmbedding.isInducing.continuous_iff]
      convert continuous_subtype_val using 1
      funext ζ
      exact (hmem ζ ζ.2).2
    exact continuous_subtype_val.comp hc
  have hPo : IsOpen Pᶜ := h.finite.isClosed.isOpen_compl
  have himg : ∀ C ⊆ (insert 0 P)ᶜ, f '' (g '' C) = C := fun C hC => by
    rw [image_image]
    exact (image_congr fun ζ hζ => (hmem ζ (hC hζ)).2).trans (image_id _)
  refine ⟨g, fun ζ hζ => ?_, update_self _ _ _, ?_, hmem, hleft⟩
  · rcases eq_or_ne ζ 0 with rfl | h0
    · refine ContinuousAt.continuousWithinAt ?_
      have hg0 : g 0 = b := update_self _ _ _
      rw [ContinuousAt, hg0, _root_.tendsto_nhds]
      intro W hW hbW
      by_contra hev
      set C := {ζ | ζ ∈ (insert 0 P)ᶜ ∧ g ζ ∉ W}
      have hfreq : ∃ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ C := by
        refine ((not_eventually.1 hev).and_eventually (hPo.mem_nhds hζ)).mono fun ζ hζ' => ⟨?_, hζ'.1⟩
        rintro (rfl | hp)
        exacts [hζ'.1 (show g 0 ∈ W from hg0 ▸ hbW), hζ'.2 hp]
      have hCsub : C ⊆ (insert 0 P)ᶜ := fun ζ hζ => hζ.1
      have hb : b ∈ closure (g '' C) :=
        (h.closure_iff _ (image_subset_iff.2 fun ζ hζ => (hmem ζ hζ.1).1)).1.2
          ((himg C hCsub).symm ▸ mem_closure_iff_frequently.2 hfreq)
      obtain ⟨y, hyW, ζ, hζC, rfl⟩ := mem_closure_iff.1 hb W hW hbW
      exact hζC.2 hyW
    · exact (hgo.continuousAt ((h.finite.insert 0).isClosed.isOpen_compl.mem_nhds
        (by simp only [mem_compl_iff, mem_insert_iff, not_or]; exact ⟨h0, hζ⟩))).continuousWithinAt
  · rw [_root_.tendsto_nhds]
    intro W hW haW
    by_contra hev
    set C := {ζ | ζ ∈ (insert 0 P)ᶜ ∧ g ζ ∉ W}
    have hfreq : ∃ᶠ ζ in cobounded ℂ, ζ ∈ C := by
      refine ((not_eventually.1 hev).and_eventually
        (isBounded_def.1 (h.finite.insert 0).isBounded)).mono fun ζ hζ => ⟨hζ.2, hζ.1⟩
    have hCsub : C ⊆ (insert 0 P)ᶜ := fun ζ hζ => hζ.1
    have hunb : ¬IsBounded C := fun hb =>
      (hfreq.and_eventually (isBounded_def.1 hb)).exists.elim fun ζ hζ => hζ.2 hζ.1
    have ha : a ∈ closure (g '' C) :=
      (h.closure_iff _ (image_subset_iff.2 fun ζ hζ => (hmem ζ hζ.1).1)).2.2
        ((himg C hCsub).symm ▸ hunb)
    obtain ⟨y, hyW, ζ, hζC, rfl⟩ := mem_closure_iff.1 ha W hW haW
    exact hζC.2 hyW

/-- **The capped extension.**  Off small discs about the punctures the map is read in the
coordinate; on the whole plane without zero its values are in `B`. -/
theorem exists_cappedExtension (h : IsMarkedCoordinate A a b f P) (he : Continuous e)
    (heB : ∀ y ∈ A \ {a, b}, e y ∈ B) (hcap : HasCaps A a b f P e B) {R : ℂ → ℝ}
    (hR : ∀ p ∈ P, 0 < R p) :
    ∃ Ψ : ℂ → X, Continuous Ψ ∧ Ψ 0 = e b ∧ Tendsto Ψ (cobounded ℂ) (𝓝 (e a)) ∧
      (∀ ζ ≠ 0, Ψ ζ ∈ B) ∧
      ∀ y ∈ A \ {a, b}, (∀ p ∈ P, f y ∉ ball p (R p)) → Ψ (f y) = e y := by
  classical
  obtain ⟨g, hgc, hg0, hginf, hgmem, hgleft⟩ := h.exists_inverse
  -- smaller radii make the discs disjoint and keep zero out
  have hsep : ∀ p ∈ P, ∃ ρ > 0, ρ ≤ R p ∧ ρ < ‖p‖ ∧ ∀ q ∈ P, q ≠ p → 2 * ρ < dist p q := by
    intro p hp
    have hp0 : 0 < ‖p‖ := norm_pos_iff.2 fun e0 => h.zero_notMem (e0 ▸ hp)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1
      (h.finite.sdiff (t := {p})).isClosed.isOpen_compl p fun hm => hm.2 rfl
    refine ⟨min (R p) (min (‖p‖ / 2) (δ / 4)), lt_min (hR p hp) (lt_min (half_pos hp0)
      (by positivity)), min_le_left _ _, ?_, fun q hq hqp => ?_⟩
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hp0)
    · have hd : δ ≤ dist p q := not_lt.1 fun hlt =>
        hδsub (mem_ball'.2 hlt) ⟨hq, hqp⟩
      linarith [(min_le_right (R p) _).trans (min_le_right (‖p‖ / 2) (δ / 4))]
  choose! ρ hρ hρR hρ0 hρd using hsep
  have : Nonempty C(closedBall (0 : ℂ) 1, X) := ⟨.const _ (e a)⟩
  choose! r hr F hF hFe using fun p (hp : p ∈ P) => hcap p hp (ρ p) (hρ p hp)
  have hdisj : ∀ p ∈ P, ∀ q ∈ P, ∀ ζ, dist ζ p ≤ r p → dist ζ q ≤ r q → p = q := by
    intro p hp q hq ζ h1 h2
    by_contra hne
    have := dist_triangle_left p q ζ
    linarith [hρd p hp q hq (Ne.symm hne), hρd q hq p hp hne, dist_comm p q, (hr p hp).2,
      (hr q hq).2]
  let clamp : ℂ → closedBall (0 : ℂ) 1 := fun w => ⟨(max 1 ‖w‖)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _⟩
  have hclamp : Continuous clamp :=
    (((continuous_const.max continuous_norm).inv₀ fun w => by positivity).smul
      continuous_id).subtype_mk _
  let Ψ : ℂ → X := fun ζ =>
    if hm : ∃ p ∈ P, dist ζ p ≤ r p then
      F hm.choose (clamp ((r hm.choose)⁻¹ • (ζ - hm.choose))) else e (g ζ)
  have hΨin : ∀ p ∈ P, ∀ ζ, dist ζ p ≤ r p → Ψ ζ = F p (clamp ((r p)⁻¹ • (ζ - p))) := by
    intro p hp ζ hd
    have hm : ∃ q ∈ P, dist ζ q ≤ r q := ⟨p, hp, hd⟩
    simp only [Ψ, dif_pos hm]
    rw [hdisj _ hm.choose_spec.1 p hp ζ hm.choose_spec.2 hd]
  have hΨout : ∀ ζ, (∀ p ∈ P, r p ≤ dist ζ p) → Ψ ζ = e (g ζ) := by
    intro ζ hζ
    by_cases hm : ∃ p ∈ P, dist ζ p ≤ r p
    · obtain ⟨p, hp, hd⟩ := hm
      have hdist : dist ζ p = r p := le_antisymm hd (hζ p hp)
      have hn : ‖(r p)⁻¹ • (ζ - p)‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hr p hp).1.le, ← dist_eq_norm, hdist,
          inv_mul_cancel₀ (hr p hp).1.ne']
      have hζm : ζ ∈ (insert 0 P)ᶜ := by
        rintro (rfl | hq)
        · rw [dist_zero_left] at hdist
          linarith [hρ0 p hp, (hr p hp).2]
        · obtain rfl := hdisj ζ hq p hp ζ (by simpa using (hr ζ hq).1.le) hd
          rw [dist_self] at hdist
          linarith [(hr ζ hp).1]
      obtain ⟨h1, h2⟩ := hgmem ζ hζm
      rw [hΨin p hp ζ hd]
      have hval : ((clamp ((r p)⁻¹ • (ζ - p)) : closedBall (0 : ℂ) 1) : ℂ) =
          (r p)⁻¹ • (ζ - p) := by
        show (max 1 ‖(r p)⁻¹ • (ζ - p)‖)⁻¹ • _ = _
        rw [hn, max_self, inv_one, one_smul]
      refine hFe p hp _ _ h1 (by rw [hval]; exact hn) ?_
      rw [hval, smul_inv_smul₀ (hr p hp).1.ne', h2, add_sub_cancel]
    · exact dif_neg hm
  set O : Set ℂ := ⋃ p ∈ P, ball p (r p)
  have hO : ∀ ζ, ζ ∈ Oᶜ ↔ ∀ p ∈ P, r p ≤ dist ζ p := fun ζ => by simp [O, not_lt]
  have hOP : Oᶜ ⊆ Pᶜ := fun ζ hζ hp => by
    have := (hO ζ).1 hζ ζ hp
    rw [dist_self] at this
    linarith [(hr ζ hp).1]
  have hcover : (univ : Set ℂ) ⊆ Oᶜ ∪ ⋃ p : P, closedBall (p : ℂ) (r p) := fun ζ _ => by
    by_cases hζ : ζ ∈ O
    · obtain ⟨p, hp, hd⟩ := mem_iUnion₂.1 hζ
      exact Or.inr (mem_iUnion.2 ⟨⟨p, hp⟩, ball_subset_closedBall hd⟩)
    · exact Or.inl hζ
  have : Finite P := h.finite.to_subtype
  have hΨc : Continuous Ψ := by
    rw [← continuousOn_univ]
    refine (ContinuousOn.union_of_isClosed ?_ (LocallyFinite.continuousOn_iUnion
      (locallyFinite_of_finite _) (fun p => isClosed_closedBall) fun p => ?_)
      (isOpen_biUnion fun p _ => isOpen_ball).isClosed_compl
      (isClosed_iUnion_of_finite fun p => isClosed_closedBall)).mono hcover
    · exact (he.comp_continuousOn (hgc.mono hOP)).congr fun ζ hζ => hΨout ζ ((hO ζ).1 hζ)
    · exact (((F p).continuous.comp (hclamp.comp
        (by fun_prop : Continuous fun ζ : ℂ => (r p)⁻¹ • (ζ - (p : ℂ))))).continuousOn).congr
        fun ζ hζ => hΨin p p.2 ζ hζ
  refine ⟨Ψ, hΨc, ?_, ?_, fun ζ hζ => ?_, fun y hy hfar => ?_⟩
  · rw [hΨout 0 fun p hp => by
      rw [dist_zero_left]; linarith [hρ0 p hp, (hr p hp).2], hg0]
  · refine Tendsto.congr' ?_ ((he.tendsto a).comp hginf)
    have hbdd : IsBounded O := (isBounded_biUnion h.finite).2 fun p _ => isBounded_ball
    filter_upwards [isBounded_def.1 hbdd] with ζ hζ using (hΨout ζ ((hO ζ).1 hζ)).symm
  · by_cases hm : ζ ∈ O
    · obtain ⟨p, hp, hd⟩ := mem_iUnion₂.1 hm
      rw [hΨin p hp ζ (mem_ball.1 hd).le]
      exact hF p hp (mem_range_self _)
    · rw [hΨout ζ ((hO ζ).1 hm)]
      exact heB _ (hgmem ζ (fun hζ' => hζ'.elim hζ (hOP hm) : ζ ∈ (insert 0 P)ᶜ)).1
  · rw [hΨout (f y) fun p hp => ?_, hgleft y hy]
    linarith [not_lt.1 fun hlt => hfar p hp (mem_ball.2 hlt), (hr p hp).2, hρR p hp]

/-- A path from `b` to `a` through `A` off the marks tends to zero and to infinity in the
coordinate at its ends. -/
theorem IsMarkedCoordinate.tendsto_path (h : IsMarkedCoordinate A a b f P) {σ : ℝ → S}
    (hσ : ContinuousOn σ (Icc 0 1)) (hA : ∀ s ∈ Ioo (0 : ℝ) 1, σ s ∈ A \ {a, b})
    (h0 : σ 0 = b) (h1 : σ 1 = a) :
    Tendsto (fun s => ‖f (σ s)‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun s => ‖f (σ s)‖) (𝓝[<] 1) atTop := by
  have hclos : ∀ {l : Filter ℝ} {x : ℝ} {C : Set ℝ}, x ∈ Icc (0 : ℝ) 1 → l ≤ 𝓝[Icc 0 1] x →
      (∃ᶠ s in l, s ∈ C) → σ x ∈ closure (σ '' C) := fun {l x C} hx hl hC =>
    mem_closure_iff_frequently.2 (((hσ x hx).mono_left hl).frequently
      (hC.mono fun s hs => mem_image_of_mem σ hs))
  refine ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, Filter.tendsto_atTop.2 fun T => ?_⟩
  · by_contra hev
    have hC : ∃ᶠ s in 𝓝[>] (0 : ℝ), s ∈ {s | s ∈ Ioo (0 : ℝ) 1 ∧ ε ≤ ‖f (σ s)‖} :=
      ((not_eventually.1 hev).and_eventually (Ioo_mem_nhdsGT one_pos)).mono fun s hs =>
        ⟨hs.2, by simpa using hs.1⟩
    have hb := hclos (left_mem_Icc.2 zero_le_one)
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self)) hC
    rw [h0, (h.closure_iff _ (image_subset_iff.2 fun s hs => hA s hs.1)).1] at hb
    obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hb ε hε
      |>.imp fun y hy => hy
    rw [dist_zero_left] at hd
    linarith [hs.2]
  · by_contra hev
    have hC : ∃ᶠ s in 𝓝[<] (1 : ℝ), s ∈ {s | s ∈ Ioo (0 : ℝ) 1 ∧ ‖f (σ s)‖ ≤ T} :=
      ((not_eventually.1 hev).and_eventually (Ioo_mem_nhdsLT zero_lt_one)).mono fun s hs =>
        ⟨hs.2, (not_le.1 hs.1).le⟩
    have ha := hclos (right_mem_Icc.2 zero_le_one)
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)) hC
    rw [h1, (h.closure_iff _ (image_subset_iff.2 fun s hs => hA s hs.1)).2] at ha
    refine ha ((isBounded_closedBall (x := (0 : ℂ)) (r := T)).subset ?_)
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 hs.2

/-- **Paths in a capped sphere.**  Any two paths from `b` to `a` in `A` off the marks have images
homotopic rel ends off the bad set. -/
theorem isAvoidingHomotopic_of_cappedSphere (h : IsMarkedCoordinate A a b f P) (he : Continuous e)
    (heB : ∀ y ∈ A \ {a, b}, e y ∈ B) (hcap : HasCaps A a b f P e B) {A' bad : Set X}
    (hBA : B ⊆ A') (hBbad : Disjoint B bad) (ha : e a ∈ A') (hb : e b ∈ A')
    {σ σ' : ℝ → S} (hσ : ContinuousOn σ (Icc 0 1)) (hσ' : ContinuousOn σ' (Icc 0 1))
    (hσA : ∀ s ∈ Ioo (0 : ℝ) 1, σ s ∈ A \ {a, b})
    (hσA' : ∀ s ∈ Ioo (0 : ℝ) 1, σ' s ∈ A \ {a, b})
    (h0 : σ 0 = b) (h1 : σ 1 = a) (h0' : σ' 0 = b) (h1' : σ' 1 = a) (haA : a ∈ A) (hbA : b ∈ A) :
    IsAvoidingHomotopic A' bad (e ∘ σ) (e ∘ σ') := by
  classical
  -- discs which miss both paths
  have hK : IsCompact (σ '' Icc 0 1 ∪ σ' '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hσ).union (isCompact_Icc.image_of_continuousOn hσ')
  have hmemA : ∀ {τ : ℝ → S}, τ 0 = b → τ 1 = a → (∀ s ∈ Ioo (0 : ℝ) 1, τ s ∈ A \ {a, b}) →
      τ '' Icc 0 1 ⊆ A := fun {τ} t0 t1 ht => by
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
    exacts [t0 ▸ hbA, t1 ▸ haA, (ht s hs).1]
  choose! R hR hRd using h.ball_disjoint _ hK (union_subset (hmemA h0 h1 hσA) (hmemA h0' h1' hσA'))
  obtain ⟨Ψ, hΨ, hΨ0, hΨinf, hΨB, hΨe⟩ := exists_cappedExtension h he heB hcap hR
  have hval : ∀ s ∈ Ioo (0 : ℝ) 1, Ψ (f (σ s)) = e (σ s) ∧ Ψ (f (σ' s)) = e (σ' s) :=
    fun s hs => ⟨hΨe _ (hσA s hs) fun p hp hm => disjoint_left.1 (hRd p hp) hm
      ⟨σ s, ⟨Or.inl (mem_image_of_mem σ (Ioo_subset_Icc_self hs)), (hσA s hs).2⟩, rfl⟩,
      hΨe _ (hσA' s hs) fun p hp hm => disjoint_left.1 (hRd p hp) hm
      ⟨σ' s, ⟨Or.inr (mem_image_of_mem σ' (Ioo_subset_Icc_self hs)), (hσA' s hs).2⟩, rfl⟩⟩
  have hlog : ∀ {τ : ℝ → S}, ContinuousOn τ (Icc 0 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, τ s ∈ A \ {a, b}) → τ 0 = b → τ 1 = a →
      ∃ L : ℝ → ℂ, ContinuousOn L (Ioo 0 1) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, Complex.exp (L s) = f (τ s)) ∧
        Tendsto (fun s => (L s).re) (𝓝[>] 0) atBot ∧
        Tendsto (fun s => (L s).re) (𝓝[<] 1) atTop := fun {τ} hτ hτA t0 t1 => by
    obtain ⟨L, hL, hLe⟩ := exists_log (f := f ∘ τ) (convex_Ioo (0 : ℝ) 1) isOpen_Ioo
      (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
      ((continuousOn_iff_continuous_domRestrict.2 h.isEmbedding.continuous).comp
        (hτ.mono Ioo_subset_Icc_self) hτA)
      fun s hs hz => h.image_eq.subset (mem_image_of_mem f (hτA s hs)) (Or.inl hz)
    obtain ⟨h0', h1'⟩ := h.tendsto_path hτ hτA t0 t1
    exact ⟨L, hL, hLe,
      tendsto_re_atBot_of_exp (tendsto_zero_iff_norm_tendsto_zero.2 h0')
        (eventually_of_mem (Ioo_mem_nhdsGT one_pos) hLe),
      tendsto_re_atTop_of_exp (tendsto_norm_atTop_iff_cobounded.1 h1')
        (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hLe)⟩
  obtain ⟨L, hL, hLe, hL0, hL1⟩ := hlog hσ hσA h0 h1
  obtain ⟨L', hL', hLe', hL0', hL1'⟩ := hlog hσ' hσA' h0' h1'
  refine isAvoidingHomotopic_of_logs hΨ hΨinf (fun w => ?_) ha
    (fun w hw => disjoint_left.1 hBbad (hΨB w hw)) hL hL' hL0 hL0' hL1 hL1'
    (fun s hs => ((hval s hs).1.symm.trans (congrArg Ψ (hLe s hs).symm)))
    (fun s hs => ((hval s hs).2.symm.trans (congrArg Ψ (hLe' s hs).symm)))
    ⟨by simp [h0, hΨ0], by simp [h0', hΨ0], by simp [h1], by simp [h1']⟩
  rcases eq_or_ne w 0 with rfl | hw
  exacts [hΨ0.symm ▸ hb, hBA (hΨB w hw)]

end FloerAnalysis.BP

end
