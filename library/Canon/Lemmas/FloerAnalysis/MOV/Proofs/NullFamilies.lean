/-
Pointed families which bound discs on one side are joined by isotopies and handleslides.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedMoves
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ChainOffPoints
import Canon.Lemmas.FloerAnalysis.INV.Proofs.SeparatingSlides
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SystemClearing

/-!
# Pointed families bounding discs on one side

Two pointed families on the frontier of a side whose circles bound discs in the closed side are
joined by isotopies and handleslides off the basepoints.  Both are carried to systems with small
circles about all basepoints but the first.  With one basepoint this is the theorem for systems.
One more basepoint is first joined to the first one by a segment off both systems, and then put
into the neighbourhood of the basepoints which the steps for the fewer basepoints miss.

This is bookkeeping of the proof that diagrams of a link are joined; no knot enters.

## Main results

* `FloerAnalysis.MOV.boundsDiscIn_of_familySteps`: steps keep the discs.
* `FloerAnalysis.MOV.exists_system_of_family`: a family becomes a system with small circles.
* `FloerAnalysis.MOV.familySteps_of_boundsDiscIn`: the families are joined.
-/

open Set Function Metric Topology Relation Canon
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.MOV

open INV (IsPointedFamily IsFamilyStep IsFamilyStepOff IsRounds withRounds)

variable {M : ClosedOrientedManifold 3} {A : Set M.carrier} {S : Type} [TopologicalSpace S]
  [CompactSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g m d k : ℕ} {e : S → M.carrier}

omit [CompactSpace S] in
/-- Isotopies and handleslides on a surface in a set keep discs in that set. -/
theorem boundsDiscIn_of_familySteps (he : IsEmbedding e) (heA : ∀ x, e x ∈ A)
    {w : Fin k → S} {γ γ' : Fin d → Circle → S}
    (h : ReflTransGen (IsFamilyStep w) γ γ') (hd : ∀ i, BoundsDiscIn A (e ∘ γ i)) :
    ∀ i, BoundsDiscIn A (e ∘ γ' i) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  induction h with
  | refl => exact hd
  | @tail b c hb hs ih =>
    intro j
    rcases hs.2.2 with hi | ⟨σ, i, l, hil, hl, W, P, hW, hsub, hinj, hP, hdd, -, hdis, hbd⟩
    · exact exists_disc_of_isSmoothCircleIsotopy he (fun x _ => heA x)
        (fun i => (hs.1.isSmoothEmbedding i).isEmbedding)
        (fun i => (hs.2.1.isSmoothEmbedding i).isEmbedding.continuous) hi ih j
    · have key := (BP.discs_and_shadows_of_handleslide (R := (∅ : Set M.carrier)) isClosed_empty
        he heA (fun i => (hs.1.isSmoothEmbedding i).isEmbedding)
        (fun i => (hs.2.1.isSmoothEmbedding i).isEmbedding.continuous)
        ⟨σ, i, l, hil, hl, W, P, hW, hsub, hinj, hP, hdd, by simp, hdis, hbd⟩
        (fun i => by rw [sdiff_empty]; exact ih i)).1 j
      rw [sdiff_empty] at key
      exact key

omit [CompactSpace S] [RiemannSurface S] in
/-- A system and small circles bound discs when the system does. -/
theorem boundsDiscIn_withRounds (he : Continuous e) (heA : ∀ x, e x ∈ A) {w : Fin (m + 1) → S}
    {Γ : Set S} {T : Fin g → Circle → S} {ψ : Fin m → ℂ → S} (h : IsRounds w Γ ψ)
    (hd : ∀ i, BoundsDiscIn A (e ∘ T i)) : ∀ i, BoundsDiscIn A (e ∘ withRounds T ψ i) := by
  intro i
  induction i using Fin.addCases with
  | left i => simpa [withRounds] using hd i
  | right j =>
    obtain ⟨O, hψ, hO⟩ := h.exists_isDisc j
    refine ⟨⟨fun ζ => e (ψ j ζ), he.comp ((hψ.contMDiffOn.continuousOn.mono hO).comp_continuous
      continuous_subtype_val fun ζ => closedBall_subset_closedBall one_le_two ζ.2)⟩,
      range_subset_iff.2 fun ζ => heA _, fun ζ u hu => ?_⟩
    simp [withRounds, BP.discCircle, hu]

omit [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The images of the circles of a system and small circles. -/
theorem range_range_withRounds (T : Fin g → Circle → S) (ψ : Fin m → ℂ → S) :
    range (range ∘ withRounds T ψ) =
      range (range ∘ T) ∪ range fun j => range (BP.discCircle (ψ j) 0) := by
  rw [← INV.range_append]
  exact congrArg range (funext fun i => by induction i using Fin.addCases <;> simp [withRounds])

variable [ConnectedSpace S]

/-- **A family becomes a system with small circles.**  Isotopies and handleslides carry a pointed
family to some of its circles, which do not separate, and small circles about the basepoints after
the first. -/
theorem exists_system_of_family (hS : Surface.IsOfType S g 0 0) {w : Fin (m + 1) → S}
    (hw : Injective w) {F : Fin (g + m) → Circle → S} (hF : IsPointedFamily w F) :
    ∃ (T : Fin g → Circle → S) (ψ : Fin m → ℂ → S), IsSystem (range w) T ∧
      IsRounds w (⋃ i, range (T i)) ψ ∧ ReflTransGen (IsFamilyStep w) F (withRounds T ψ) ∧
      ∀ i, ∃ l, T i = F l := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨O, hO, hOd⟩ := (finite_range w).t2_separation
  have hFc : IsClosed (⋃ i, range (F i)) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hF.isSmoothEmbedding i).isEmbedding.continuous).isClosed
  have hU : ∀ i, O (w i) ∩ (⋃ i, range (F i))ᶜ ∈ 𝓝 (w i) := fun i =>
    Filter.inter_mem ((hO _).2.mem_nhds (hO _).1) (hFc.isOpen_compl.mem_nhds (hF.notMem i))
  obtain ⟨F', E, hsteps, hkeep, hconn, hround⟩ :=
    INV.exists_slides_to_small_circles hS rfl hw hF hU
  choose ψ Oψ hψ hOψ hψ0 hψU hψr using hround
  have hT : IsSystem (range w) fun i => F (E (.inl i)) :=
    ⟨fun i => hF.isSmoothEmbedding _,
      hF.disjoint.comp_of_injective (E.injective.comp Sum.inl_injective),
      fun i => disjoint_left.2 fun _ hx ⟨n, hn⟩ => hF.notMem n (mem_iUnion.2 ⟨_, hn ▸ hx⟩), hconn⟩
  have hr : IsRounds w (⋃ i, range (F (E (.inl i)))) ψ := by
    refine ⟨fun j => ⟨Oψ j, hψ j, hOψ j⟩, hψ0, fun i j hij => ?_, fun j => ?_⟩
    · exact (hOd (mem_range_self _) (mem_range_self _)
        (hw.ne fun e => hij (Fin.succ_injective _ e))).mono
          ((hψU i).trans inter_subset_left) ((hψU j).trans inter_subset_left)
    · rw [insert_eq, disjoint_union_right]
      exact ⟨((hOd (mem_range_self j.succ) (mem_range_self 0) (hw.ne (Fin.succ_ne_zero j))).mono_left
        ((hψU j).trans inter_subset_left)).mono_right (singleton_subset_iff.2 (hO _).1),
        disjoint_compl_left.mono ((hψU j).trans inter_subset_right)
          (iUnion_subset fun i => subset_iUnion (fun i => range (F i)) _)⟩
  refine ⟨_, ψ, hT, hr, hsteps.tail (INV.isFamilyStep_of_ranges
    (INV.isPointedFamily_of_reflTransGen hF hsteps) (hr.circles hT).1 (hr.circles hT).2 ?_),
    fun i => ⟨_, rfl⟩⟩
  rw [range_range_withRounds, show range (range ∘ F') = range (range ∘ F' ∘ E) from
    (E.surjective.range_comp (range ∘ F')).symm]
  ext X
  simp [hkeep, hψr, BP.range_discCircle]

variable {U : Set M.carrier}

/-- Systems with small circles are joined when the systems bound discs in the closed side. -/
theorem familySteps_systems (hU : IsSide U)
    (hS : Surface.IsOfType S g 0 0) (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) (hinj : Injective e)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) (hrange : range e = frontier U)
    (hg : 0 < g) : ∀ {m : ℕ} {w : Fin (m + 1) → S}, Injective w →
    ∀ {T T' : Fin g → Circle → S}, IsSystem (range w) T → IsSystem (range w) T' →
    (∀ i, BoundsDiscIn (closure U) (e ∘ T i)) → (∀ i, BoundsDiscIn (closure U) (e ∘ T' i)) →
    ∀ {ψ ψ' : Fin m → ℂ → S}, IsRounds w (⋃ i, range (T i)) ψ →
      IsRounds w (⋃ i, range (T' i)) ψ' →
      ReflTransGen (IsFamilyStep w) (withRounds T ψ) (withRounds T' ψ') := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have heA : ∀ x, e x ∈ closure U := fun x => frontier_subset_closure (hrange ▸ mem_range_self x)
  have heE : IsEmbedding e := (he.continuous.isClosedEmbedding hinj).isEmbedding
  intro m
  induction m with
  | zero =>
    intro w hw T T' hT hT' hn hn' ψ ψ' hψ hψ'
    have hw0 : range w = {w 0} := Set.ext fun x => by simp [Fin.exists_fin_one, eq_comm]
    have hj := systemsJoined_of_boundsDiscIn hU hS he hinj hd hrange (w₀ := w 0) (hw0 ▸ hT)
      (hw0 ▸ hT') hn hn'
    have hround : ∀ (T₀ : Fin g → Circle → S) (φ : Fin 0 → ℂ → S), withRounds T₀ φ = T₀ :=
      fun T₀ φ => funext fun i => by
        induction i using Fin.addCases with
        | left i => exact Fin.append_left _ _ i
        | right j => exact j.elim0
    have hfam : ∀ {T₀ : Fin g → Circle → S}, IsSystem ({w 0} : Set S) T₀ → IsPointedFamily w T₀ :=
      fun {T₀} h => hround T₀ ψ ▸ IsRounds.isPointedFamily
        ⟨fun j => j.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩ hw (hw0 ▸ h)
    rw [hround, hround]
    exact ReflTransGen.mono (fun γ γ' hs => ⟨hfam hs.1, hfam hs.2.1, hw0 ▸ hs.2.2⟩) _ _ hj
  | succ m ih =>
    intro w hw T T' hT hT' hn hn' ψ ψ' hψ hψ'
    obtain ⟨φ, F, C, hφ, hF, hsteps, hCcl, hC, hbC, haC, hCT, hCw, hsep⟩ :=
      exists_steps_clearing hS hg hw hT hT'
    have hnF : ∀ l, BoundsDiscIn (closure U) (e ∘ F l) :=
      boundsDiscIn_of_familySteps heE heA hsteps
        (boundsDiscIn_withRounds he.continuous heA hφ hn')
    obtain ⟨T₃, φ₃, hT₃, hφ₃, hs₃, hsub⟩ := exists_system_of_family hS hw hF
    have hn₃ : ∀ i, BoundsDiscIn (closure U) (e ∘ T₃ i) := fun i => by
      obtain ⟨l, hl⟩ := hsub i
      exact hl ▸ hnF l
    have hCT₃ := hsep T₃ (fun i => (hsub i).imp fun _ hl => congrArg range hl)
      hT₃.isPreconnected_compl
    set b := w (Fin.last (m + 1))
    set w₁ : Fin (m + 1) → S := fun i => w i.castSucc
    have hw₁ : Injective w₁ := hw.comp (Fin.castSucc_injective _)
    have hw₁sub : range w₁ ⊆ range w := range_comp_subset_range _ _
    have hbw₁ : b ∉ range w₁ := fun ⟨i, hi⟩ => (Fin.castSucc_lt_last i).ne (hw hi)
    have hclosed : ∀ {T : Fin g → Circle → S}, IsSystem (range w) T →
        IsClosed (⋃ i, range (T i)) := fun {T} hT => isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hT.isSmoothEmbedding i).isEmbedding.continuous).isClosed
    have hnot : ∀ {T : Fin g → Circle → S}, IsSystem (range w) T → ∀ n, w n ∉ ⋃ i, range (T i) :=
      fun {T} hT n h => let ⟨i, hi⟩ := mem_iUnion.1 h
        disjoint_left.1 (hT.disjoint_avoid i) hi (mem_range_self n)
    -- rounds for the fewer basepoints, off the two systems and the connected set
    obtain ⟨φ₁, hφ₁⟩ := INV.exists_isRounds hw₁
      (Γ := (⋃ i, range (T i)) ∪ (⋃ i, range (T₃ i)) ∪ C)
      (((hclosed hT).union (hclosed hT₃)).union hCcl) fun j => by
        rintro ((h | h) | h)
        · exact hnot hT _ h
        · exact hnot hT₃ _ h
        · rcases hCw ⟨h, mem_range_self _⟩ with h | h
          · exact (Fin.castSucc_lt_last _).ne (hw h)
          · exact Fin.succ_ne_zero j (hw₁ h)
    have hT₁ := hT.mono hw₁sub
    have hT₃' := hT₃.mono hw₁sub
    have hr₁ : IsRounds w₁ (⋃ i, range (T i)) φ₁ :=
      hφ₁.mono (subset_union_left.trans subset_union_left)
    have hr₃ : IsRounds w₁ (⋃ i, range (T₃ i)) φ₁ :=
      hφ₁.mono (subset_union_right.trans subset_union_left)
    have hchain : ReflTransGen (IsFamilyStepOff w₁ ∅) (withRounds T φ₁) (withRounds T₃ φ₁) :=
      ReflTransGen.mono (fun γ γ' hs => by
        unfold IsFamilyStepOff
        rwa [union_empty]) _ _ (ih hw₁ hT₁ hT₃' hn hn₃ hr₁ hr₃)
    have hCr : ∀ {T₀ : Fin g → Circle → S}, Disjoint C (⋃ i, range (T₀ i)) →
        Disjoint C (⋃ l, range (withRounds T₀ φ₁ l)) := fun {T₀} h => by
      rw [withRounds, INV.iUnion_range_append]
      exact disjoint_union_right.2 ⟨h, disjoint_iUnion_right.2 fun j =>
        ((hφ₁.disjoint_insert j).mono (INV.range_discCircle_subset j)
          (subset_union_right.trans (subset_insert _ _))).symm⟩
    obtain ⟨N, hN, hbN, hoff⟩ := BP.exists_chain_off_neighbourhood_points
      (z := fun _ : Fin 1 => b)
      (fun l => ((hr₁.isPointedFamily hw₁ hT₁).isSmoothEmbedding l).isEmbedding.continuous)
      (fun l => ((hr₃.isPointedFamily hw₁ hT₃').isSmoothEmbedding l).isEmbedding.continuous)
      hchain (fun _ => hbw₁) fun _ => ⟨0, C, hC, hbC, haC,
        disjoint_union_right.2 ⟨hCr hCT, hCr hCT₃⟩,
        (inter_subset_inter_right C (union_subset hw₁sub
          (range_subset_iff.2 fun _ => mem_range_self _))).trans hCw⟩
    -- a small disc about the last basepoint
    set X : Set S := (⋃ i, range (T i)) ∪ (⋃ i, range (T₃ i)) ∪
      (⋃ j, φ₁ j '' closedBall (0 : ℂ) 2) ∪ range w₁
    have hX : IsClosed X := (((hclosed hT).union (hclosed hT₃)).union
      (isClosed_iUnion_of_finite fun j => by
        obtain ⟨O, hd, hO⟩ := hφ₁.exists_isDisc j
        exact ((isCompact_closedBall 0 2).image_of_continuousOn
          (hd.contMDiffOn.continuousOn.mono hO)).isClosed)).union (finite_range w₁).isClosed
    have hbX : b ∉ X := by
      rintro (((h | h) | h) | h)
      · exact hnot hT _ h
      · exact hnot hT₃ _ h
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hφ₁.disjoint_insert j) hj (Or.inr (Or.inr hbC))
      · exact hbw₁ h
    obtain ⟨χ, O, hχ, hO, hχ0, hχN⟩ := BP.exists_disc_within b
      (Filter.inter_mem (hN.mem_nhds (hbN ⟨0, rfl⟩)) (hX.isOpen_compl.mem_nhds hbX))
    have hχX : Disjoint (χ '' closedBall (0 : ℂ) 2) X :=
      disjoint_compl_left.mono_left (hχN.trans inter_subset_right)
    have hsnoc : ∀ {T₀ : Fin g → Circle → S}, (⋃ i, range (T₀ i)) ⊆
        (⋃ i, range (T i)) ∪ (⋃ i, range (T₃ i)) →
        IsRounds w (⋃ i, range (T₀ i)) (Fin.snoc φ₁ χ : Fin (m + 1) → ℂ → S) := fun {T₀} h =>
      (hφ₁.mono (h.trans subset_union_left)).snoc hχ hO hχ0 (hχX.mono_right
        (union_subset (insert_subset (Or.inr ⟨0, rfl⟩)
          (h.trans (subset_union_left.trans subset_union_left)))
          (subset_union_right.trans subset_union_left)))
    have hrw : range w = insert (χ 0) (range w₁) := by
      ext x
      simp [w₁, hχ0, b, Fin.exists_fin_succ', eq_comm, or_comm]
    have hχoff : ∀ {T₀ : Fin g → Circle → S}, (⋃ i, range (T₀ i)) ⊆
        (⋃ i, range (T i)) ∪ (⋃ i, range (T₃ i)) → Disjoint (χ '' closedBall (0 : ℂ) 2)
          ((⋃ l, range (withRounds T₀ φ₁ l)) ∪ range w₁) := fun {T₀} h => hχX.mono_right (by
      rw [withRounds, INV.iUnion_range_append]
      refine union_subset (union_subset (h.trans (subset_union_left.trans subset_union_left))
        (iUnion_subset fun j => (INV.range_discCircle_subset j).trans ?_)) subset_union_right
      exact (subset_iUnion (fun j => φ₁ j '' closedBall (0 : ℂ) 2) j).trans
        (subset_union_right.trans subset_union_left))
    obtain ⟨hcons, -⟩ := INV.familySteps_cons hoff hχ hO (hχN.trans inter_subset_left)
      (hχoff subset_union_left) hw hrw
    have hranges : ∀ T₀ : Fin g → Circle → S,
        range (range ∘ withRounds T₀ (Fin.snoc φ₁ χ : Fin (m + 1) → ℂ → S)) =
          range (range ∘ (Fin.cons (BP.discCircle χ 0) (withRounds T₀ φ₁) :
            Fin (g + m + 1) → Circle → S)) := fun T₀ => by
      rw [BP.range_range_cons, range_range_withRounds, range_range_withRounds]
      ext X
      simp [Fin.exists_fin_succ', or_comm, or_left_comm, eq_comm]
    have hp : ∀ {T₀ : Fin g → Circle → S}, IsSystem (range w) T₀ →
        (⋃ i, range (T₀ i)) ⊆ (⋃ i, range (T i)) ∪ (⋃ i, range (T₃ i)) →
        IsPointedFamily w (Fin.cons (BP.discCircle χ 0) (withRounds T₀ φ₁) :
          Fin (g + m + 1) → Circle → S) := fun {T₀} hT₀ h =>
      INV.isPointedFamily_cons ((hφ₁.mono (h.trans subset_union_left)).isPointedFamily hw₁
        (hT₀.mono hw₁sub)) hχ hO (hχoff h) hw hrw
    have hlast : ∀ {T₀ : Fin g → Circle → S} {φ₀ : Fin (m + 1) → ℂ → S}, IsSystem (range w) T₀ →
        IsRounds w (⋃ i, range (T₀ i)) φ₀ →
        (⋃ i, range (T₀ i)) ⊆ (⋃ i, range (T i)) ∪ (⋃ i, range (T₃ i)) →
        ReflTransGen (IsFamilyStep w) (withRounds T₀ φ₀)
          (Fin.cons (BP.discCircle χ 0) (withRounds T₀ φ₁) :
            Fin (g + m + 1) → Circle → S) := fun {T₀ φ₀} hT₀ hφ₀ h =>
      (INV.familySteps_withRounds hw hT₀ hφ₀ (hsnoc h)).tail
        (INV.isFamilyStep_of_ranges ((hsnoc h).isPointedFamily hw hT₀)
          (hp hT₀ h).isSmoothEmbedding (hp hT₀ h).disjoint (hranges T₀).symm)
    exact (hlast hT hψ subset_union_left).trans (hcons.trans
      ((INV.familySteps_symm ((hlast hT₃ hφ₃ subset_union_right))).trans
        ((INV.familySteps_symm (hsteps.trans hs₃)).trans
          (INV.familySteps_withRounds hw hT' hφ hψ'))))

/-- **Families bounding discs on one side are joined.**  Two pointed families on the frontier of a
side whose circles bound discs in the closed side are joined by isotopies and handleslides off
the basepoints. -/
theorem familySteps_of_boundsDiscIn (hU : IsSide U)
    (hS : Surface.IsOfType S g 0 0) (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) (hinj : Injective e)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) (hrange : range e = frontier U)
    (hdk : d + 1 = g + k) {w : Fin k → S} (hw : Injective w) {γ γ' : Fin d → Circle → S}
    (hγ : IsPointedFamily w γ) (hγ' : IsPointedFamily w γ')
    (hn : ∀ i, BoundsDiscIn (closure U) (e ∘ γ i))
    (hn' : ∀ i, BoundsDiscIn (closure U) (e ∘ γ' i)) :
    ReflTransGen (IsFamilyStep w) γ γ' := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨p⟩ : Nonempty S := inferInstance
  have hk : 0 < k := by
    by_contra h
    obtain rfl : k = 0 := by omega
    by_cases hp : p ∈ ⋃ i, range (γ i)
    · have hne' := (dense_compl_iUnion_range (Diag.isCurveFamily_of_isSmoothEmbedding
        hγ.isSmoothEmbedding hγ.disjoint)).nonempty
      obtain ⟨q, hq⟩ := hne'
      exact (hγ.component q hq).exists.choose.elim0
    · exact (hγ.component p hp).exists.choose.elim0
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain rfl : d = g + m := by omega
  obtain ⟨T, ψ, hT, hψ, hs, hsub⟩ := exists_system_of_family hS hw hγ
  obtain ⟨T', ψ', hT', hψ', hs', hsub'⟩ := exists_system_of_family hS hw hγ'
  refine hs.trans (ReflTransGen.trans ?_ (INV.familySteps_symm hs'))
  rcases g.eq_zero_or_pos with rfl | hg
  · obtain rfl : T = T' := funext fun i => i.elim0
    exact INV.familySteps_withRounds hw hT hψ hψ'
  exact familySteps_systems hU hS he hinj hd hrange hg hw hT hT'
    (fun i => let ⟨l, hl⟩ := hsub i; hl ▸ hn l) (fun i => let ⟨l, hl⟩ := hsub' i; hl ▸ hn' l) hψ hψ'

end FloerAnalysis.MOV

end
