/-
Isotopies of a space made of two pieces, and chords of discs.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Jordan.PushAcross
import Canon.Lemmas.Topology.BallCuts

/-!
# Isotopies built piece by piece

Isotopies of two closed pieces of a compact space which fix the common points paste to an isotopy
of the space.  Two chords of a disc with the same ends are moved onto one another by an isotopy
of the disc which fixes the rim.

## Main results

* `BordismPresentation.Generation.exists_isotopy_of_pieces`: pasting.
* `BordismPresentation.Generation.isArc_of_isBallPair`: a segment pair is an arc.
* `BordismPresentation.Generation.exists_chord_isotopy`: chords with the same ends.
-/

open Set Function Metric Topology BallCut
open Jordan (IsArc)
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Generation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Pasting isotopies.**  Isotopies of two compact pieces covering a space, both fixing the
common points, paste to an isotopy of the space. -/
theorem exists_isotopy_of_pieces {Z : Type*} [TopologicalSpace Z] [T2Space X] [CompactSpace Y]
    [CompactSpace Z] {f : Y → X} {g : Z → X} (hf : Continuous f) (hg : Continuous g)
    (hfi : Injective f) (hgi : Injective g) (hcover : range f ∪ range g = univ)
    (Φ : I → Y → Y) (Ψ : I → Z → Z) (hΦ : Continuous fun q : I × Y => Φ q.1 q.2)
    (hΨ : Continuous fun q : I × Z => Ψ q.1 q.2) (hΦb : ∀ s, Bijective (Φ s))
    (hΨb : ∀ s, Bijective (Ψ s)) (hΦ0 : ∀ y, Φ 0 y = y) (hΨ0 : ∀ z, Ψ 0 z = z)
    (hfix : ∀ s y z, f y = g z → Φ s y = y ∧ Ψ s z = z) :
    ∃ h : I → X ≃ₜ X, Continuous (fun q : I × X => h q.1 q.2) ∧ h 0 = Homeomorph.refl X ∧
      (∀ s y, h s (f y) = f (Φ s y)) ∧ ∀ s z, h s (g z) = g (Ψ s z) := by
  have : CompactSpace X := ⟨hcover ▸ (isCompact_range hf).union (isCompact_range hg)⟩
  let e : Y ⊕ Z → X := Sum.elim f g
  have he : Surjective e := fun x => by
    rcases hcover.symm.subset (mem_univ x) with ⟨y, rfl⟩ | ⟨z, rfl⟩
    exacts [⟨Sum.inl y, rfl⟩, ⟨Sum.inr z, rfl⟩]
  have hec : Continuous e := hf.sumElim hg
  let m : I → Y ⊕ Z → Y ⊕ Z := fun s => Sum.map (Φ s) (Ψ s)
  -- points with one image are moved to points with one image
  have hwd : ∀ s u v, e u = e v ↔ e (m s u) = e (m s v) := by
    have key : ∀ s y z, f y = g z ↔ f (Φ s y) = g (Ψ s z) := fun s y z => by
      refine ⟨fun h => by rwa [(hfix s y z h).1, (hfix s y z h).2], fun h => ?_⟩
      obtain ⟨e₁, e₂⟩ := hfix s _ _ h
      rwa [(hΦb s).1 e₁, (hΨb s).1 e₂] at h
    rintro s (y | z) (y' | z')
    · exact hfi.eq_iff.trans ((hΦb s).1.eq_iff.symm.trans hfi.eq_iff.symm)
    · exact key s y z'
    · exact eq_comm.trans ((key s y' z).trans eq_comm)
    · exact hgi.eq_iff.trans ((hΨb s).1.eq_iff.symm.trans hgi.eq_iff.symm)
  let F : I → X → X := fun s x => e (m s (he x).choose)
  have hF : ∀ s u, F s (e u) = e (m s u) := fun s u => (hwd s _ _).1 (he (e u)).choose_spec
  have hq : IsQuotientMap (Prod.map id e : I × (Y ⊕ Z) → I × X) :=
    ((continuous_id.prodMap hec).isClosedMap).isQuotientMap (continuous_id.prodMap hec)
      (Surjective.prodMap surjective_id he)
  have hFc : Continuous fun q : I × X => F q.1 q.2 := by
    rw [hq.continuous_iff]
    have hc : Continuous fun q : I × (Y ⊕ Z) => e (m q.1 q.2) := by
      rw [(Homeomorph.prodSumDistrib (X := I) (Y := Y) (Z := Z)).symm.isQuotientMap.continuous_iff]
      refine continuous_sum_dom.2 ⟨?_, ?_⟩
      · exact hf.comp hΦ
      · exact hg.comp hΨ
    exact hc.congr fun q => (hF q.1 q.2).symm
  have hFb : ∀ s, Bijective (F s) := fun s => by
    refine ⟨fun x x' h => ?_, fun x => ?_⟩
    · obtain ⟨u, rfl⟩ := he x
      obtain ⟨v, rfl⟩ := he x'
      rw [hF, hF] at h
      exact (hwd s u v).2 h
    · obtain ⟨u, rfl⟩ := he x
      obtain ⟨v, rfl⟩ : ∃ v, m s v = u := by
        rcases u with y | z
        · exact ⟨Sum.inl ((hΦb s).2 y).choose, congrArg Sum.inl ((hΦb s).2 y).choose_spec⟩
        · exact ⟨Sum.inr ((hΨb s).2 z).choose, congrArg Sum.inr ((hΨb s).2 z).choose_spec⟩
      exact ⟨e v, hF s v⟩
  refine ⟨fun s => (show Continuous (Equiv.ofBijective _ (hFb s)) from
    hFc.comp (Continuous.prodMk_right s)).homeoOfEquivCompactToT2, hFc, ?_,
    fun s y => hF s (Sum.inl y), fun s z => hF s (Sum.inr z)⟩
  ext x
  obtain ⟨y | z, rfl⟩ := he x
  · exact (hF 0 (Sum.inl y)).trans (congrArg f (hΦ0 y))
  · exact (hF 0 (Sum.inr z)).trans (congrArg g (hΨ0 z))

/-- A segment pair with two given ends is an arc between them. -/
theorem isArc_of_isBallPair {A T : Set X} (h : IsBallPair ℝ A T) {p q : X}
    (hpq : A ∩ T = {p, q}) : IsArc A p q := by
  obtain ⟨a, ha⟩ := h
  have hm : ∀ t ∈ Icc (-1 : ℝ) 1, t ∈ closedBall (0 : ℝ) 1 := fun t ht =>
    mem_closedBall_zero_iff.2 (abs_le.2 ht)
  let γ : ℝ → X := fun t => a.symm ⟨projIcc (-1 : ℝ) 1 (by norm_num) t, hm _ (Subtype.prop _)⟩
  have hγ : Continuous γ := continuous_subtype_val.comp
    (a.symm.continuous.comp ((continuous_subtype_val.comp continuous_projIcc).subtype_mk _))
  have hval : ∀ t (ht : t ∈ Icc (-1 : ℝ) 1), γ t = a.symm ⟨t, hm t ht⟩ := fun t ht => by
    simp only [γ, projIcc_of_mem _ ht]
  have hinj : InjOn γ (Icc (-1) 1) := fun s hs t ht e => by
    rw [hval s hs, hval t ht] at e
    exact congrArg Subtype.val (a.symm.injective (Subtype.ext e))
  have himg : γ '' Icc (-1) 1 = A := by
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨t, -, rfl⟩
      exact (a.symm _).2
    · have h' := abs_le.1 (mem_closedBall_zero_iff.1 (a ⟨x, hx⟩).2)
      refine ⟨(a ⟨x, hx⟩ : ℝ), h', ?_⟩
      rw [hval _ h']
      exact congrArg Subtype.val (a.symm_apply_apply ⟨x, hx⟩)
  have hend : ∀ t (ht : t ∈ Icc (-1 : ℝ) 1), |t| = 1 → γ t ∈ ({p, q} : Set X) := fun t ht h1 => by
    rw [← hpq, hval t ht]
    refine ⟨(a.symm _).2, (ha _).2 ?_⟩
    rw [a.apply_symm_apply]
    exact h1
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have harc := IsArc.of_Icc (by norm_num : (-1 : ℝ) < 1) hγ.continuousOn hinj
  rw [himg] at harc
  have hne := harc.ne
  rcases hend _ hl (by norm_num) with h1 | h1 <;> rcases hend _ hr (by norm_num) with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact h1 ▸ h2 ▸ harc
  · exact (h1 ▸ h2 ▸ harc : IsArc A q p).symm
  · exact absurd (h1.trans h2.symm) hne

/-- **Chords with the same ends**: an isotopy of the disc which fixes the rim carries one chord
onto the other. -/
theorem exists_chord_isotopy {A T K K' : Set X} (h : IsBallPair ℂ A T) {p q : X}
    (hK : IsArc K p q) (hK' : IsArc K' p q) (hKA : K ⊆ A) (hK'A : K' ⊆ A) (hp : p ∈ T) (hq : q ∈ T)
    (hKT : K ∩ T ⊆ {p, q}) (hK'T : K' ∩ T ⊆ {p, q}) :
    ∃ Φ : I → A → A, Continuous (fun w : I × A => Φ w.1 w.2) ∧ (∀ s, Bijective (Φ s)) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s (x : A), (x : X) ∈ T → Φ s x = x) ∧
      (fun x : A => (Φ 1 x : X)) '' (Subtype.val ⁻¹' K) = K' := by
  obtain ⟨a, ha⟩ := h
  classical
  let g : X → ℂ := fun x => if hx : x ∈ A then (a ⟨x, hx⟩ : ℂ) else 0
  have hga : ∀ x : A, g x = a x := fun x => dif_pos x.2
  have hgc : ContinuousOn g A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp a.continuous).congr fun x => (hga x).symm
  have hgi : InjOn g A := fun x hx y hy e => by
    have e' : (a ⟨x, hx⟩ : ℂ) = a ⟨y, hy⟩ := (hga ⟨x, hx⟩).symm.trans (e.trans (hga ⟨y, hy⟩))
    exact congrArg Subtype.val (a.injective (Subtype.ext e'))
  have hnorm : ∀ {x}, x ∈ A → ‖g x‖ ≤ 1 ∧ (x ∈ T ↔ ‖g x‖ = 1) := fun {x} hx =>
    ⟨(hga ⟨x, hx⟩).symm ▸ mem_closedBall_zero_iff.1 (a ⟨x, hx⟩).2,
      (hga ⟨x, hx⟩).symm ▸ ha ⟨x, hx⟩⟩
  have hfr : ∀ {x}, x ∈ A → x ∈ T → g x ∈ frontier (closedBall (0 : ℂ) 1) := fun {x} hx hxT => by
    rw [frontier_closedBall _ one_ne_zero]
    exact mem_sphere_zero_iff_norm.2 ((hnorm hx).2.1 hxT)
  have hin : ∀ {L : Set X}, L ⊆ A → L ∩ T ⊆ {p, q} →
      g '' L ⊆ interior (closedBall (0 : ℂ) 1) ∪ {g p, g q} := fun {L} hL hLT => by
    rintro _ ⟨x, hx, rfl⟩
    rw [interior_closedBall _ one_ne_zero]
    by_cases hxT : x ∈ T
    · rcases hLT ⟨hx, hxT⟩ with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · exact Or.inl (mem_ball_zero_iff.2
        ((hnorm (hL hx)).1.lt_of_ne fun e => hxT ((hnorm (hL hx)).2.2 e)))
  obtain ⟨H, hH, hHK⟩ := Jordan.exists_homeomorph_crosscut_of_convex (convex_closedBall _ _)
    (isCompact_closedBall _ _) (hK.image (hgc.mono hKA) (hgi.mono hKA))
    (hK'.image (hgc.mono hK'A) (hgi.mono hK'A)) (hfr (hKA hK.left_mem) hp)
    (hfr (hKA hK.right_mem) hq) (hin hKA hKT) (hin hK'A hK'T)
  obtain ⟨Ψ, hΨc, hΨ0, hΨ1, hΨfix⟩ := Jordan.exists_isotopy_of_forall_one_le_norm H fun z hz =>
    hH z fun hz' => by
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hz'
      linarith
  have hball : ∀ s (z : ℂ), ‖z‖ ≤ 1 → ‖Ψ s z‖ ≤ 1 := fun s z hz => by
    by_contra h
    have h' := (not_le.1 h).le
    exact h (((Ψ s).injective (hΨfix s _ h')).symm ▸ hz)
  let Φ : I → A → A := fun s x =>
    a.symm ⟨Ψ s (a x), mem_closedBall_zero_iff.2 (hball s _ (mem_closedBall_zero_iff.1 (a x).2))⟩
  have hΦc : Continuous fun w : I × A => Φ w.1 w.2 := a.symm.continuous.comp
    ((hΨc.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (a.continuous.comp continuous_snd)))).subtype_mk _)
  refine ⟨Φ, hΦc, fun s => ⟨fun x y e => ?_, fun y => ?_⟩, fun x => ?_, fun s x hx => ?_, ?_⟩
  · exact a.injective (Subtype.ext ((Ψ s).injective (congrArg Subtype.val (a.symm.injective e))))
  · have hy : ‖(Ψ s).symm (a y)‖ ≤ 1 := by
      by_contra h
      have h' := hΨfix s _ (not_le.1 h).le
      rw [(Ψ s).apply_symm_apply] at h'
      exact h (h' ▸ mem_closedBall_zero_iff.1 (a y).2)
    refine ⟨a.symm ⟨_, mem_closedBall_zero_iff.2 hy⟩, a.injective (Subtype.ext ?_)⟩
    simp [Φ]
  · refine a.injective (Subtype.ext ?_)
    simp [Φ, hΨ0]
  · refine a.injective (Subtype.ext ?_)
    simpa [Φ] using hΨfix s _ ((ha x).1 hx).ge
  · have hval : ∀ x : A, g (Φ 1 x) = H (g x) := fun x => by
      rw [hga, hga, ← hΨ1]
      exact congrArg Subtype.val (a.apply_symm_apply _)
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e⟩ := hHK.subset ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
      have heq := hgi (hK'A hy) (Φ 1 x).2 (e.trans (hval x).symm)
      show (Φ 1 x : X) ∈ K'
      exact heq ▸ hy
    · obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hHK.symm.subset ⟨y, hy, rfl⟩
      exact ⟨⟨x, hKA hx⟩, hx, hgi (Φ 1 _).2 (hK'A hy) ((hval ⟨x, hKA hx⟩).trans e)⟩

end BordismPresentation.Generation
