/-
Labels in all pieces of a sphere with five holes.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.PlaneDiscs
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.AdaptedPieces
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FitPieces

/-!
# Pieces at the outer circle

A function of classes of markings of a sphere with five holes which changes by the labels along half
twists, twists and rotations fits the labels in all pieces of markings, also in those next to the outer
circle.

## Main results

* `AdditionalLemmas.Lego.IsPotential.fits_four`
-/

open scoped Manifold ContDiff Topology
open Metric Set BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
  BordismPresentation.FlagWalks Surface
open Bracketing (join)
open FreeGroup (of)

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {g n : ℕ} {Ψ : ℂ → S} {t t' : Bracketing Unit} {x : ℕ × ℕ × ℕ} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} {f : StandardMarkingClass X → Γ}
  {hΨ : IsParam X 4 Ψ} {hk : 2 ≤ 4}

/-- **Nodes** other than the root. -/
theorem IsPotential.fits_node
    (hF : IsPotential hΨ hk θ fun v _ ht => f (cls (wordStd hΨ hk v ht))) (hm : SimpleMoves)
    (hθ : IsFlat θ) (hS : IsOfType S g n 0) (ht : size t = 4) (hx : x ∈ (pieces 0 t).tail) :
    Fits θ f (Ψ '' nodeRegion 4 x) (treeStd hΨ hk ht) := by
  have hx' := List.mem_of_mem_tail hx
  obtain h | ⟨t₁, t₂, s, h, hh⟩ := eq_pair_or_exists_isFlip ht hx
  · rw [h] at hx' ⊢
    exact hF.fits_pair hm hθ hS ht hx'
  have hag := h.agreeOutside_treeStd hΨ hk
  have hW := h.isMovePiece hΨ hk
  have hV : Marking.IsMovePiece (Ψ '' nodeRegion 4 x) := .inl (isPants_node hΨ hk ht hx').isOfType
  have h1 := hF.fits_block hm hθ hS h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hh
  · exact h1.mono hm hθ hS hV hW (image_mono h.nodeRegion_subset.1) hag.1
  · exact (h1.congr hm hθ hS hW hag).mono hm hθ hS hV hW (image_mono h.subset_fourRegion.1) hag.2.1

/-! ### Models of spheres with four holes -/

variable {W : Set S} {M : StandardMarking X} {π : FusionWitness.Sphere4 → S}
  {hπ : IsInnerModel FusionWitness.eSurface M.1 W π} {Φ : ℂ → FusionWitness.Sphere4}
  {hΦ : IsParam FusionWitness.eSurface 3 Φ} {a b e : ℂ ≃ₜ ℂ} {Ω : Set ℂ} {u u' : Bracketing Unit} {i : ℕ}

/-- The function `f` of classes changes by the labels between two markings of a model of a piece. -/
def FitsModel (hπ : IsInnerModel FusionWitness.eSurface M.1 W π)
    (θ : StandardMarkingClass X → StandardMarkingClass X → Γ) (f : StandardMarkingClass X → Γ)
    (R R' : StandardMarking FusionWitness.eSurface) : Prop :=
  Joins θ W (pushStd hπ M.2 R) (pushStd hπ M.2 R')
    ((f (cls (pushStd hπ M.2 R)))⁻¹ * f (cls (pushStd hπ M.2 R')))

/-- This is an equivalence relation. -/
theorem equivalence_fitsModel (hm : SimpleMoves) (hθ : IsFlat θ) (hS : IsOfType S g n 0)
    (hW : Marking.IsMovePiece W) : Equivalence (FitsModel hπ θ f) := by
  have h := Joins.equivalence hm hθ hS (W := fun _ => W) (M := pushStd hπ M.2)
    (fun R => f (cls (pushStd hπ M.2 R))) (fun _ => hW) fun R => (agreeOutside_self_push hπ R.1).2.1
  exact ⟨fun R => (h.refl R).2, fun h' => (h.symm ⟨rfl, h'⟩).2,
    fun h₁ h₂ => (h.trans ⟨rfl, h₁⟩ ⟨rfl, h₂⟩).2⟩

/-- It contains the equality of classes. -/
theorem FitsModel.of_cls_eq (hθ : IsFlat θ) (hW : Marking.IsMovePiece W)
    {R R' : StandardMarking FusionWitness.eSurface} (h : cls R = cls R') : FitsModel hπ θ f R R' := by
  obtain ⟨e, h⟩ := Joins.of_cls_eq hθ hW hπ M.2 h
  rwa [FitsModel, e, inv_mul_cancel]

/-- A pair of holes of a part of the model is not next to the outer circle. -/
theorem IsModelChart.mem_tail (he : IsModelChart 4 3 Ω e) (hb : IsModelHomeo 3 b)
    (ha : IsModelHomeo 4 a) (hi : i + 2 ≤ 3) (ht : size t = 4) (hx : x ∈ pieces 0 t)
    (h : (e ∘ b) '' nodeRegion 3 (i, 1, 1) = a '' nodeRegion 4 x) : x ∈ (pieces 0 t).tail := by
  obtain ⟨hp, hq, -, hxk⟩ := mem_pieces hx
  refine (mem_tail_iff ht).2 ⟨hx, lt_of_not_ge fun hroot => ?_⟩
  have h' := congrArg (image a.symm) h
  rw [← image_comp, ← image_comp, a.symm_comp_self, image_id] at h'
  have hK := closedBall_node_subset_ball (k := 3) (s := 0) (m := 3) (s' := i) (m' := 1 + 1)
    (by norm_num) (by norm_num) (Nat.zero_le i) (by omega)
  have hA : nodeRegion 3 (i, 1, 1) ⊆ closedBall (nodeCentre 3 i (1 + 1)) (nodeRadius (1 + 1)) :=
    nodeRegion_subset_ball.trans ball_subset_closedBall
  rw [nodeCentre_self] at hK
  refine image_ne_root (e := b.trans (e.trans a.symm)) (by norm_num) (fun z hz => ?_)
    (isCompact_closedBall _ _) hA hK hp hq (by omega) (by omega) h'
  exact mem_ball_zero_iff.2 (mem_modelRegion.1 ((ha.inv.mem_modelRegion_iff _).2
    (he.subset ((he.mem_iff _).2 ((hb.mem_modelRegion_iff z).2 hz))))).1

/-- **Half twists and twists** of two neighbouring holes in a model. -/
theorem IsPotential.fitsModel_letter
    (hF : IsPotential hΨ hk θ fun v _ ht => f (cls (wordStd hΨ hk v ht))) (hm : SimpleMoves)
    (hθ : IsFlat θ) (hS : IsOfType S g n 0) (he : IsModelChart 4 3 Ω e)
    (hΦe : ∀ z ∈ modelDisc 3, π (Φ z) = Ψ (e z)) (h3 : 2 ≤ 3) (w : FreeGroup (Fin (3 - 1) ⊕ Fin 3))
    (hu : size u = 3) (hi : i + 2 ≤ 3) (hiu : (i, 1, 1) ∈ pieces 0 u)
    (v : FreeGroup (Fin (2 - 1) ⊕ Fin 2)) :
    FitsModel hπ θ f (wordStd hΦ h3 w hu) (wordStd hΦ h3 (w * blockWord hi v) hu) := by
  have hw := isModelHomeo_wordHomeo h3 w
  have hag := agreeOutside_push hπ (agreeOutside_wordPair (hΦ.comp_modelHomeo hw) h3 hu hiu hi v)
  have hP := isPants_node (hΦ.comp_modelHomeo hw) h3 hu hiu
  have hP' : IsPants (pushStd hπ M.2 (wordStd hΦ h3 w hu)).1 _ :=
    isPants_of_isOfType hag.1 (isOfType_push hπ hP.isAdapted hP.isOfType)
  rw [← wordStd_mul hΦ] at hag
  obtain ⟨a, ha, t, ht, hN⟩ := exists_eq_treeStd hΨ hk (pushStd hπ M.2 (wordStd hΦ h3 w hu))
  obtain ⟨x, hx, hxe⟩ := exists_eq_node (hΨ.comp_modelHomeo ha) hk ht (hN ▸ hP')
  have hA : nodeRegion 3 (i, 1, 1) ⊆ modelRegion 3 := nodeRegion_subset_modelRegion hu hiu
  have hx' := he.mem_tail hw ha hi ht hx <| by
    refine (hΨ.injOn.image_eq_image_iff ?_ ?_).1 ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact modelRegion_subset_modelDisc
        (he.subset ((he.mem_iff _).2 ((hw.mem_modelRegion_iff z).2 (hA hz))))
    · rintro _ ⟨z, hz, rfl⟩
      exact modelRegion_subset_modelDisc ((ha.mem_modelRegion_iff z).2
        (nodeRegion_subset_modelRegion ht hx hz))
    · rw [← image_comp, ← image_comp, ← hxe, ← image_comp]
      exact image_congr fun z hz => (hΦe _ ((hw.mem_modelDisc_iff z).2
        (modelRegion_subset_modelDisc (hA hz)))).symm
  have h1 := (hF.comp ha).fits_node hm hθ hS ht hx'
  rw [← hxe, ← hN] at h1
  refine (h1 (pushStd hπ M.2 (wordStd hΦ h3 (w * blockWord hi v) hu)) hag).mono ?_
  exact hπ.image_eq ▸ image_mono fun y hy => notMem_boundary_of_isAdapted hP.isAdapted hy

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- **Outer circles.**  Two parametrisations of a model have one outer circle. -/
theorem IsModelChart.outer_eq (hΨ : IsParam X 4 Ψ) (he : IsModelChart 4 3 Ω e)
    (hΦ : IsParam FusionWitness.eSurface 3 Φ) (hΦe : ∀ z ∈ modelDisc 3, π (Φ z) = Ψ (e z))
    {Ω' : Set ℂ} {e' : ℂ ≃ₜ ℂ} (he' : IsModelChart 4 3 Ω' e') (ha : IsModelHomeo 4 a)
    {Φ' : ℂ → FusionWitness.Sphere4} (hΦ' : ∀ z ∈ modelDisc 3, π (Φ' z) = (Ψ ∘ a) (e' z))
    (h : Ψ '' Ω = (Ψ ∘ a) '' Ω') :
    Φ' '' sphere 0 (nodeRadius 3) = Φ '' sphere 0 (nodeRadius 3) := by
  have hinj : Function.Injective π := fun y y' hy => by
    obtain ⟨z, hz, rfl⟩ := hΦ.image_eq.symm.subset (mem_univ y)
    obtain ⟨z', hz', rfl⟩ := hΦ.image_eq.symm.subset (mem_univ y')
    rw [hΦe z hz, hΦe z' hz'] at hy
    exact congrArg Φ (e.injective (hΨ.injOn (he.mapsTo (by norm_num) hz) (he.mapsTo (by norm_num) hz') hy))
  have himg {Ω : Set ℂ} {e : ℂ ≃ₜ ℂ} (he : IsModelChart 4 3 Ω e) : e '' modelRegion 3 = Ω := by
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [e.injective.mem_set_image, he.mem_iff]
  have hs : e '' sphere 0 (nodeRadius 3) = (e'.trans a) '' sphere 0 (nodeRadius 3) := by
    refine image_sphere_eq (by norm_num) ?_
    rw [himg he, show ⇑(e'.trans a) = a ∘ e' from rfl, image_comp, himg he']
    refine (hΨ.injOn.image_eq_image_iff (he.subset.trans modelRegion_subset_modelDisc) ?_).1
      (h.trans (image_comp _ _ _))
    rintro _ ⟨z, hz, rfl⟩
    exact modelRegion_subset_modelDisc ((ha.mem_modelRegion_iff z).2 (he'.subset hz))
  have hsub : sphere 0 (nodeRadius 3) ⊆ modelDisc 3 := circle_subset_modelDisc (by norm_num) (.inl rfl)
  refine hinj.image_injective ?_
  rw [← image_comp, ← image_comp]
  refine (image_congr fun z hz => hΦ' z (hsub hz)).trans
    (Eq.trans ?_ (image_congr fun z hz => hΦe z (hsub hz)).symm)
  have := congrArg (image Ψ) hs
  rw [← image_comp, ← image_comp] at this
  exact this.symm

/-- **Rotations** in a model. -/
theorem IsPotential.fitsModel_rotation
    (hF : IsPotential hΨ hk θ fun v _ ht => f (cls (wordStd hΨ hk v ht))) (hm : SimpleMoves)
    (hθ : IsFlat θ) (hS : IsOfType S g n 0) (hW : (inner M.1 W).ncard = 1)
    (he : IsModelChart 4 3 Ω e) (hΩ : Ψ '' Ω = W) (hΦe : ∀ z ∈ modelDisc 3, π (Φ z) = Ψ (e z))
    (h3 : 2 ≤ 3) (w : FreeGroup (Fin (3 - 1) ⊕ Fin 3)) (hu : size u = 3) (hu' : size u' = 3) :
    FitsModel hπ θ f (wordStd hΦ h3 w hu) (wordStd hΦ h3 w hu') := by
  have hw := isModelHomeo_wordHomeo h3 w
  have hW' := isMovePiece_of_ncard_eq_one hπ.isAdapted hW
  have hE := equivalence_fitsModel (f := f) (hπ := hπ) hm hθ hS hW'
  have hMN := agreeOutside_self_push hπ (wordStd hΦ h3 w hu).1
  obtain ⟨a, ha, t, ht, hN⟩ := exists_eq_treeStd hΨ hk (pushStd hπ M.2 (wordStd hΦ h3 w hu))
  have hMN' : Marking.AgreeOutside W M.1 (treeStd (hΨ.comp_modelHomeo ha) hk ht).1 := hN ▸ hMN
  obtain ⟨t₁, t₂, s, p, q, r, h, htt, rfl⟩ := exists_eq_fourRegion (hΨ.comp_modelHomeo ha) hk ht
    hMN'.2.1 ((isPieceCount X).ncard_eq _ _ _ hMN' ▸ hW)
  have hag := h.agreeOutside_treeStd (hΨ.comp_modelHomeo ha) hk
  have hM₁ : Marking.AgreeOutside ((Ψ ∘ a) '' fourRegion 4 s p q r) M.1
      (treeStd (hΨ.comp_modelHomeo ha) hk h.size_eq).1 := by
    obtain rfl | rfl := htt
    exacts [hMN', agreeOutside_trans hMN' (agreeOutside_symm hag)]
  obtain ⟨e', Φ', he', hΦ', hΦe'⟩ := h.exists_param (hΨ.comp_modelHomeo ha) hk
    (isTreeMarking_treeStd _ hk h.size_eq) (isInnerModel_of_agreeOutside hπ hM₁)
  obtain ⟨R, R', u₁, u₂, hu₁, hu₂, hne, h1, h1', h2, h2'⟩ := h.exists_lifts (hΨ.comp_modelHomeo ha) hk
    he' hΦ' hΦe' hπ hM₁
  have hRR' : FitsModel hπ θ f R R' := by
    have h5 := h.joins hθ (hΨ.comp_modelHomeo ha) hk
    have h6 := (hF.comp ha).rotation 1 h.size_eq h.size_eq' h.rotates
    simp only [wordStd_one] at h6
    rwa [FitsModel, h1, h1', h6]
  have ho : Φ' '' sphere 0 (nodeRadius 3) = (Φ ∘ wordHomeo 3 w) '' sphere 0 (nodeRadius 3) :=
    (he.outer_eq hΨ hΦ hΦe he' ha hΦe' hΩ).trans
      (image_congr fun z hz => congrArg Φ (hw.fixed z (mem_sphere_zero_iff_norm.1 hz).ge).symm)
  obtain ⟨u₀, hu₀, e₀⟩ : ∃ (u₀ : Bracketing Unit) (hu₀ : size u₀ = 3),
      cls (wordStd hΦ h3 w hu) = cls (treeStd hΦ' h3 hu₀) := by
    obtain rfl | rfl := htt
    · exact ⟨u₁, hu₁, h2 ▸ congrArg cls (pushStd_injective hπ M.2 (hN.trans h1.symm))⟩
    · exact ⟨u₂, hu₂, h2' ▸ congrArg cls (pushStd_injective hπ M.2 (hN.trans h1'.symm))⟩
  have hall {v} (hv : size v = 3) : cls (treeStd hΦ' h3 hv) = cls (wordStd hΦ h3 w hv) :=
    Subtype.ext (toClass_eq_of_toClass_eq (hΦ.comp_modelHomeo hw) hΦ' h3 ho hu hu₀
      (isTreeMarking_treeStd _ _ _) (isTreeMarking_treeStd _ _ _) (congrArg Subtype.val e₀) hv
      (isTreeMarking_treeStd _ _ _) (isTreeMarking_treeStd _ _ _)).symm
  have key {v} (hv : size v = 3) : FitsModel hπ θ f R (wordStd hΦ h3 w hv) := by
    obtain rfl | rfl := eq_or_eq_of_ne hu₁ hu₂ hne hv
    · exact .of_cls_eq hθ hW' (h2.trans (hall hv))
    · exact hE.trans hRR' (.of_cls_eq hθ hW' (h2'.trans (hall hv)))
  exact hE.trans (hE.symm (key hu)) (key hu')

/-- **All markings of a model.** -/
theorem IsPotential.fitsModel
    (hF : IsPotential hΨ hk θ fun v _ ht => f (cls (wordStd hΨ hk v ht))) (hm : SimpleMoves)
    (hθ : IsFlat θ) (hS : IsOfType S g n 0) (hW : (inner M.1 W).ncard = 1)
    (hΦ : IsParam FusionWitness.eSurface 3 Φ) (he : IsModelChart 4 3 Ω e) (hΩ : Ψ '' Ω = W)
    (hΦe : ∀ z ∈ modelDisc 3, π (Φ z) = Ψ (e z)) (R R' : StandardMarking FusionWitness.eSurface) :
    FitsModel hπ θ f R R' := by
  have h3 : 2 ≤ 3 := by norm_num
  have hW' := isMovePiece_of_ncard_eq_one hπ.isAdapted hW
  have hE := equivalence_fitsModel (f := f) (hπ := hπ) hm hθ hS hW'
  have rot (w) {u u'} (hu : size u = 3) (hu' : size u' = 3) :
      FitsModel hπ θ f (wordStd hΦ h3 w hu) (wordStd hΦ h3 w hu') :=
    hF.fitsModel_rotation hm hθ hS hW he hΩ hΦe h3 w hu hu'
  have letter (w) {u} (hu : size u = 3) (a) :
      FitsModel hπ θ f (wordStd hΦ h3 w hu) (wordStd hΦ h3 (w * of a) hu) := by
    have e : blockWord (k := 3) (s := 0) (m := 3) (by norm_num) (of a) = of a := by
      rcases a with a | a <;> simp [blockWord, blockLetter]
    rw [← e]
    obtain ⟨b, hb⟩ | ⟨b, hb⟩ := blockWord_of_three (k := 3) (s := 0) (by norm_num) a
    · rw [hb]
      refine hE.trans (rot w hu (u' := join pair dot) rfl)
        (hE.trans ?_ (rot _ (u := join pair dot) rfl hu))
      exact hF.fitsModel_letter hm hθ hS he hΦe h3 w rfl _ (by simp [pieces, size_leaf]) _
    · rw [hb]
      refine hE.trans (rot w hu (u' := join dot pair) rfl)
        (hE.trans ?_ (rot _ (u := join dot pair) rfl hu))
      exact hF.fitsModel_letter hm hθ hS he hΦe h3 w rfl _ (by simp [pieces, size_leaf]) _
  have word (w) {u} (hu : size u = 3) :
      FitsModel hπ θ f (wordStd hΦ h3 1 hu) (wordStd hΦ h3 w hu) := by
    have := rel_mul_word (hE.comap fun v => wordStd hΦ h3 v hu) (MonoidHom.id _)
      (fun v a => letter v hu a) w 1
    rwa [one_mul] at this
  have all (R : StandardMarking FusionWitness.eSurface) :
      FitsModel hπ θ f (wordStd hΦ h3 1 (t := join pair dot) rfl) R := by
    obtain ⟨w, u, hu, h⟩ := exists_wordMarking hΦ h3 R.2
    refine hE.trans (hE.trans (rot 1 rfl hu) (word w hu)) (.of_cls_eq hθ hW' (Subtype.ext (h _ ?_)))
    exact isTreeMarking_treeStd _ _ _
  exact hE.trans (hE.symm (all R)) (all R')

/-! ### Pieces -/

/-- **Spheres with four holes** of rotations. -/
theorem IsPotential.fits_four
    (hF : IsPotential hΨ hk θ fun v _ ht => f (cls (wordStd hΨ hk v ht))) (hm : SimpleMoves)
    (hθ : IsFlat θ) (hS : IsOfType S g n 0) {s p q r : ℕ} (h : IsFlip 4 t t' s p q r) :
    Fits θ f (Ψ '' fourRegion 4 s p q r) (treeStd hΨ hk h.size_eq) := fun N hN => by
  have hM := isTreeMarking_treeStd hΨ hk h.size_eq
  obtain ⟨e, π, Φ, he, hπ, hΦ, hΦe⟩ := h.exists_model hΨ hk hM
  obtain ⟨R, hR, e₁⟩ := hπ.exists_push_eq (agreeOutside_refl hπ.isAdapted) (treeStd hΨ hk h.size_eq).2
  obtain ⟨R', hR', e₂⟩ := hπ.exists_push_eq hN N.2
  have h1 := hF.fitsModel (hπ := hπ) hm hθ hS (ncard_eq_one.2 ⟨_, h.inner_eq hΨ hk hM⟩) hΦ he rfl hΦe
    ⟨R, hR⟩ ⟨R', hR'⟩
  rwa [FitsModel, show pushStd hπ _ ⟨R, hR⟩ = treeStd hΨ hk h.size_eq from Subtype.ext e₁,
    show pushStd hπ _ ⟨R', hR'⟩ = N from Subtype.ext e₂] at h1

/-- **All places of moves.** -/
theorem IsPotential.fits
    (hF : IsPotential hΨ hk θ fun v _ ht => f (cls (wordStd hΨ hk v ht))) (hm : SimpleMoves)
    (hθ : IsFlat θ) (hS : IsOfType S g n 0) {N : StandardMarking X} (hN : N.1.IsAdapted W)
    (hW : Marking.IsMovePiece W) : Fits θ f W N := by
  obtain ⟨a, ha, t, ht, rfl⟩ := exists_eq_treeStd hΨ hk N
  have hΨa := hΨ.comp_modelHomeo ha
  have four {t₁ t₂ s p q r} (h : IsFlip 4 t₁ t₂ s p q r) (htt : t = t₁ ∨ t = t₂) :
      Fits θ f ((Ψ ∘ a) '' fourRegion 4 s p q r) (treeStd hΨa hk ht) ∧
        (treeStd hΨa hk ht).1.IsAdapted ((Ψ ∘ a) '' fourRegion 4 s p q r) := by
    have h1 := (hF.comp ha).fits_four hm hθ hS h
    have hag := h.agreeOutside_treeStd hΨa hk
    obtain rfl | rfl := htt
    exacts [⟨h1, hag.1⟩, ⟨h1.congr hm hθ hS (h.isMovePiece hΨa hk) hag, hag.2.1⟩]
  obtain h0 | h1 : (inner (treeStd hΨa hk ht).1 W).ncard = 0 ∨
      (inner (treeStd hΨa hk ht).1 W).ncard = 1 := by
    have := ((isPieceCount X).movePiece_iff _ W hN).1 hW
    omega
  · obtain ⟨x, hx, rfl⟩ := exists_eq_node hΨa hk ht
      (isPants_of_inner_eq_empty hN ((ncard_eq_zero (finite_inner _ _)).1 h0))
    obtain ⟨t₁, t₂, s, p, q, r, h, htt, hsub⟩ := exists_isFlip_of_mem ht hx
    exact (four h htt).1.mono hm hθ hS hW (h.isMovePiece hΨa hk) (image_mono hsub) (four h htt).2
  · obtain ⟨t₁, t₂, s, p, q, r, h, htt, rfl⟩ := exists_eq_fourRegion hΨa hk ht hN h1
    exact (four h htt).1

end AdditionalLemmas.Lego
