/-
Standard markings which agree outside a planar piece are joined by elementary moves.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Braiding
import Canon.BordismPresentation.GenusZero.Proofs.Fusion
import Canon.BordismPresentation.GenusZero.Proofs.Generation
import Canon.BordismPresentation.GenusZero.Proofs.HoleTwist
import Canon.Lemmas.BordismPresentation.GenusZero.Decomposition
import Canon.Lemmas.BordismPresentation.GenusZero.Normalise
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceExtend
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.CurveTwist
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.FourHoledChart
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.FourHoledModel
import Canon.Surface.LegoGraph.Witnesses.FusionMove

/-!
# Joining markings inside a planar piece

Let a genus zero surface, parametrised by a disc with holes, be a model of a piece of a standard
marking.  Its markings are those of bracketings; rotations are fusion moves and half twists of
neighbouring holes are braiding moves, and both stay so in the piece.  The twist in a collar of a
hole is, in the surface, a twist about the curve under the hole.  As these generate, any two
standard markings carried from the model are joined.  In particular, standard markings which
agree outside a four-holed sphere are joined.

## Main results

* `BordismPresentation.Markings.IsInnerModel.isJoined_push`
* `BordismPresentation.Markings.isLocallyJoined_fourHoled`
-/

open scoped Manifold ContDiff Topology
open Set Metric Surface

noncomputable section

namespace BordismPresentation.Markings.IsInnerModel

open GenusZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y] [T2Space Y]
  {X : ESurface I S} {Z : ESurface I' Y}
  {M : Marking X} {U : Set S} {π : Y → S} (hπ : IsInnerModel Z M U π)
  {k : ℕ} {Φ Φ₁ Φ₂ Φ₃ : ℂ → Y} {t t₁ t₂ t₃ : Bracketing Unit}

omit [FiniteDimensional ℝ E'] in
/-- A parametrisation is a chart of the whole interior of a model. -/
theorem isPieceChart_param (hconn : IsPreconnected (I'.boundary Y)ᶜ) (hΦ : IsParam Z k Φ)
    (hk : 2 ≤ k) :
    IsPieceChart Z ∅ (∅ ∪ Z.markedPoints) (nodeRadius k) (holeCentres k) Φ := by
  have himg : Φ '' modelRegion k = (I'.boundary Y)ᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩ hb
      exact (hΦ.apply_mem_boundary_iff hk (modelRegion_subset_modelDisc hz)).1 hb hz
    · obtain ⟨z, hz, rfl⟩ := hΦ.image_eq.symm.subset (mem_univ y)
      exact mem_image_of_mem Φ (not_not.1 fun h => hy ((hΦ.apply_mem_boundary_iff hk hz).2 h))
  refine ⟨hΦ.continuousOn, hΦ.injOn.mono modelRegion_subset_modelDisc, ?_, hΦ.preserves,
    fun C hC => ⟨hΦ.injOn.mono (circle_subset_modelDisc hk hC),
      Or.inr (hΦ.isBoundaryCircle hk hC)⟩, fun v hv => Or.inr (hΦ.mapsTo_vertices hv)⟩
  show IsCutComponent I' ∅ (Φ '' modelRegion k)
  rw [himg]
  have hne : (I'.boundary Y)ᶜ.Nonempty := by
    refine himg ▸ Set.Nonempty.image Φ ⟨((3 / 4 : ℝ) : ℂ) * Complex.I, ?_⟩
    refine mem_modelRegion.2 ⟨?_, fun i _ => ?_⟩
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      norm_num
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [sub_le_nodeRadius hk]
    · have h1 := Complex.abs_im_le_norm (((3 / 4 : ℝ) : ℂ) * Complex.I - holeCentre k i)
      simp only [Complex.sub_im, GenusZero.holeCentre, Complex.ofReal_im, sub_zero, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero] at h1
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at h1
      simp only [GenusZero.holeCentre]
      linarith
  obtain ⟨y, hy⟩ := hne
  refine ⟨y, by simpa using hy, ?_⟩
  simpa using (Subset.antisymm (hconn.subset_connectedComponentIn hy Subset.rfl)
    (connectedComponentIn_subset _ _))

/-- The markings of two bracketings in two parametrisations of the model give joined markings of
the surface. -/
def PushJoined (Φ : ℂ → Y) (t : Bracketing Unit) (Φ' : ℂ → Y) (t' : Bracketing Unit) : Prop :=
  ∀ R R' : Marking Z, R.IsStandard → R'.IsStandard → IsTreeMarking Z Φ t R →
    IsTreeMarking Z Φ' t' R' → IsJoined (hπ.push R) (hπ.push R')

variable (hM : M.IsStandard)
include hM

omit [T2Space Y] in
/-- Markings of one bracketing in one parametrisation are joined. -/
theorem PushJoined.refl (Φ : ℂ → Y) (t : Bracketing Unit) : hπ.PushJoined Φ t Φ t := by
  intro R R' hR _ h h'
  obtain rfl := h.unique h'
  exact .refl (hπ.isStandard_push hM hR)

omit [T2Space Y] hM in
/-- Being joined is symmetric. -/
theorem PushJoined.symm (h : hπ.PushJoined Φ₁ t₁ Φ₂ t₂) : hπ.PushJoined Φ₂ t₂ Φ₁ t₁ :=
  fun R R' hR hR' e e' => (h R' R hR' hR e' e).symm

omit hM in
/-- It is transitive through a bracketing which has a marking. -/
theorem PushJoined.trans (h : hπ.PushJoined Φ₁ t₁ Φ₂ t₂) (h' : hπ.PushJoined Φ₂ t₂ Φ₃ t₃)
    (hΦ : IsParam Z k Φ₂) (ht : size t₂ = k) (hk : 2 ≤ k) : hπ.PushJoined Φ₁ t₁ Φ₃ t₃ := by
  intro R R'' hR hR'' e e''
  obtain ⟨R', e', hR'⟩ := exists_isTreeMarking hΦ ht hk
  exact (h R R' hR hR' e e').trans (h' R' R'' hR' hR'' e' e'')

/-- All bracketings of one parametrisation are joined: a rotation is a fusion move. -/
theorem pushJoined_bracketings (hΦ : IsParam Z k Φ) (hk : 2 ≤ k) (h₁ : size t₁ = k)
    (h₂ : size t₂ = k) : hπ.PushJoined Φ t₁ Φ t₂ := by
  have h := Bracketing.rotationEquiv_of_word_eq
    (List.ext_getElem (h₁.trans h₂.symm) fun _ _ _ => rfl : t₁.word = t₂.word)
  suffices H : ∀ u v, Bracketing.RotationEquiv u v → (size u = k ↔ size v = k) ∧
      (size u = k → hπ.PushJoined Φ u Φ v) from (H t₁ t₂ h).2 h₁
  intro u v huv
  induction huv with
  | rel u v hr =>
    refine ⟨by simp only [size, hr.word_eq], fun hu R R' hR hR' e e' => ?_⟩
    obtain ⟨N, hN, hcls, hmove⟩ := exists_isFusionMove_of_rotates hΦ hk hu hr e e'
    exact (IsJoined.of_move (hπ.isStandard_push hM hR) (hπ.isStandard_push hM hN)
      (Or.inr (Or.inr (Or.inl (hπ.isFusionMove_push hmove))))).trans
        (.of_toClass_eq (hπ.isStandard_push hM hN) (hπ.toClass_push hcls))
  | refl u => exact ⟨Iff.rfl, fun _ => PushJoined.refl hπ hM Φ u⟩
  | symm u v _ ih => exact ⟨ih.1.symm, fun hv => PushJoined.symm hπ (ih.2 (ih.1.2 hv))⟩
  | trans u v w _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1,
      fun hu => PushJoined.trans hπ (ih.2 hu) (ih'.2 (ih.1.1 hu)) hΦ (ih.1.1 hu) hk⟩

/-- The half twist of two neighbouring holes keeps the component: it is a braiding move. -/
theorem pushJoined_adjacentTwist (hΦ : IsParam Z k Φ) {i : ℕ} (hi : i + 1 < k) :
    ∃ t, size t = k ∧ hπ.PushJoined Φ t (Φ ∘ adjacentTwist k i) t := by
  obtain ⟨t, ht, hx⟩ := exists_pair_mem_pieces hi
  have hk : 2 ≤ k := by omega
  refine ⟨t, ht, fun R R' hR hR' hT hT' => ?_⟩
  have hg := isModelHomeo_nodeTwist (k := k) hi
  obtain ⟨R₁, hT₁, hR₁⟩ := exists_isTreeMarking (hΦ.comp_modelHomeo hg) ht hk
  have hcls : R₁.toClass = R'.toClass := toClass_eq_of_modelIsotopic hΦ
    (isModelHomeo_adjacentTwist hi) (modelIsotopic_nodeTwist hi ht hx) ht hT₁ hT'
  exact (IsJoined.of_move (hπ.isStandard_push hM hR₁) (hπ.isStandard_push hM hR)
    (Or.inr (Or.inl (hπ.isBraidingMove_push (hT.isBraidingMove hT₁ hΦ hk ht hx))))).symm.trans
      (.of_toClass_eq (hπ.isStandard_push hM hR₁) (hπ.toClass_push hcls))

/-- The twist of a hole keeps the component: it is a twist about the curve under the hole. -/
theorem pushJoined_holeTwist (hconn : IsPreconnected (I'.boundary Y)ᶜ) (hΦ : IsParam Z k Φ)
    (hk : 2 ≤ k) {j : ℕ} (hj : j < k) (ht : size t = k) :
    hπ.PushJoined Φ t (Φ ∘ holeTwist k j) t := by
  intro R R' hR _ hT hT'
  obtain ⟨g, hg, -⟩ := exists_reachable_holeTwist hΦ hk hj
  obtain ⟨hC, hp⟩ := treeCircles_points_subset ht
  have himg : ∀ A ⊆ modelDisc k, (g : Y ≃ₜ Y) '' (Φ '' A) = (Φ ∘ holeTwist k j) '' A :=
    fun A hA => by
      rw [image_image]
      exact image_congr fun z hz => hg z (hA hz)
  have hi : Marking.IsImage (g : Y ≃ₜ Y) R R' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hT.curves_eq, hT'.curves_eq, image_image]
      exact image_congr fun C hC' => (himg C (hC C hC')).symm
    · rw [hT.points_eq, hT'.points_eq, himg _ hp]
    · rw [hT.seams_eq, hT'.seams_eq, image_image]
      exact image_congr fun A hA => (himg A (ht ▸ treeSeam_subset hA)).symm
  set c := holeCentre k j with hc
  have hφ := hπ.isPieceChart_comp (R := R) (empty_subset _) (isPieceChart_param hconn hΦ hk)
  have hcirc : sphere c (1 / 2) ∈ modelCircles k := holeCircle_mem_modelCircles hj
  have hO : Twist.annulus c (1 / 2) (3 / 5) \ sphere c (1 / 2) ⊆
      Planar.openHoledDisc (nodeRadius k) (holeCentres k) := fun z hz =>
    mem_modelRegion_of_collar hk hj
      (lt_of_le_of_ne hz.1.1 fun e => hz.2 (mem_sphere_iff_norm.2 e.symm)) hz.1.2
  have hcase : (π ∘ Φ) '' sphere c (1 / 2) ∈ (hπ.push R).curves ∨
      IsBoundaryCircle I ((π ∘ Φ) '' sphere c (1 / 2)) := by
    rw [image_comp]
    exact (hπ.model.image_circle _ (hΦ.isBoundaryCircle hk hcirc)).imp_left Or.inl
  obtain ⟨τ, hτ, -, hτz, hτid⟩ := exists_mem_joinGroup_collarTwist hφ (by norm_num) (by norm_num)
    (Or.inl rfl) hcirc hO (hπ.isStandard_push hM hR) hcase
  have hpush : Marking.IsImage ((τ⁻¹ : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S)
      (hπ.push R) (hπ.push R') := by
    refine hπ.isImage_push (fun y => ?_) (fun x hx => ?_) hi
    · obtain ⟨z, hz, rfl⟩ := hΦ.image_eq.symm.subset (mem_univ y)
      rw [hg z hz]
      exact hτz z hz
    · refine (τ : S ≃ₜ S).symm_apply_eq.2 (hτid x ?_).symm
      rintro ⟨z, hz, rfl⟩
      exact hx (hπ.mapsTo_interior fun hb =>
        (hΦ.apply_mem_boundary_iff hk (modelRegion_subset_modelDisc (hO hz))).1 hb (hO hz))
  rw [eq_imageMarking _ hpush]
  exact (joinGroup (hπ.isStandard_push hM hR)).inv_mem hτ

/-- A word in the elementary homeomorphisms of the model keeps the component. -/
theorem pushJoined_of_mem_closure (hconn : IsPreconnected (I'.boundary Y)ᶜ) (hk : 2 ≤ k)
    {w : ℂ ≃ₜ ℂ} (hw : w ∈ Subgroup.closure (elementaryHomeos k)) (ht : size t = k)
    (hΦ : IsParam Z k Φ) : hπ.PushJoined Φ t (Φ ∘ w) t := by
  induction hw using Subgroup.closure_induction generalizing Φ with
  | mem w hw =>
    have hm := isModelHomeo_of_mem_closure hk (Subgroup.subset_closure hw)
    rcases hw with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain ⟨s, hs, hcon⟩ := hπ.pushJoined_adjacentTwist hM hΦ hi
      exact PushJoined.trans hπ
        (PushJoined.trans hπ (hπ.pushJoined_bracketings hM hΦ hk ht hs) hcon hΦ hs hk)
        (hπ.pushJoined_bracketings hM (hΦ.comp_modelHomeo hm) hk hs ht)
        (hΦ.comp_modelHomeo hm) hs hk
    · exact hπ.pushJoined_holeTwist hM hconn hΦ hk hj ht
  | one => exact PushJoined.refl hπ hM Φ t
  | mul a b ha _ iha ihb =>
    have hΦa := hΦ.comp_modelHomeo (isModelHomeo_of_mem_closure hk ha)
    exact PushJoined.trans hπ (iha hΦ) (ihb hΦa) hΦa ht hk
  | inv a ha iha =>
    have hΦa := hΦ.comp_modelHomeo (isModelHomeo_of_mem_closure hk (inv_mem ha))
    have h := iha hΦa
    have e : (Φ ∘ ⇑a⁻¹) ∘ ⇑a = Φ := funext fun z => congrArg Φ (a.symm_apply_apply z)
    rw [e] at h
    exact PushJoined.symm hπ h

/-- **Standard markings of a planar model give joined markings.** -/
theorem isJoined_push {Φ₀ : ℂ → Y} (hconn : IsPreconnected (I'.boundary Y)ᶜ)
    (hΦ₀ : IsParam Z k Φ₀) (hk : 2 ≤ k) {R R' : Marking Z} (hR : R.IsStandard)
    (hR' : R'.IsStandard) : IsJoined (hπ.push R) (hπ.push R') := by
  obtain ⟨Φ, t, hΦ, ht, hΦo, e⟩ := exists_isTreeMarking_of_isStandard hΦ₀ hk hR
  obtain ⟨Φ', t', hΦ', ht', hΦo', e'⟩ := exists_isTreeMarking_of_isStandard hΦ₀ hk hR'
  obtain ⟨g, hg, hgR⟩ :=
    exists_modelHomeo_treeConnected hΦ hΦ' hk (hΦo'.trans hΦo.symm) ht'
  obtain ⟨w, hw, hgw⟩ := exists_mem_closure_modelIsotopic hk hg
  have hm := isModelHomeo_of_mem_closure hk hw
  obtain ⟨R₁, e₁, hR₁⟩ := exists_isTreeMarking (hΦ.comp_modelHomeo hm) ht' hk
  have hcls : R₁.toClass = R'.toClass :=
    (toClass_eq_of_modelIsotopic hΦ hm hgw ht' ((hgR R').2 e') e₁).symm
  have h := PushJoined.trans hπ (hπ.pushJoined_bracketings hM hΦ hk ht ht')
    (hπ.pushJoined_of_mem_closure hM hconn hk hw ht' hΦ) hΦ ht' hk
  exact (h R R₁ hR hR₁ e e₁).trans
    (.of_toClass_eq (hπ.isStandard_push hM hR₁) (hπ.toClass_push hcls))

end BordismPresentation.Markings.IsInnerModel

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S}

/-- **Standard markings which agree outside a four-holed sphere are joined.** -/
theorem isLocallyJoined_fourHoled : IsLocallyJoined X fun U => IsOfType U 0 0 4 := by
  intro U M N hU hM hN h
  obtain ⟨φ, hφ, hφU⟩ := exists_fourHoledChart hM h.1 hU
  have hπ := isInnerModel_of_pieceChart hφ hφU
  obtain ⟨R, hR, hRM⟩ := hπ.exists_push_eq (agreeOutside_refl h.1) hM
  obtain ⟨R', hR', hRN⟩ := hπ.exists_push_eq h hN
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isParam_fourHoled
  rw [← hRM, ← hRN]
  refine hπ.isJoined_push hM ?_ hΦ₀ (by norm_num) hR hR'
  obtain ⟨-, -, hcut, -⟩ := FusionWitness.isPieceChart_whole
    (V := FusionWitness.eSurface.markedPoints) subset_rfl
  rw [FusionWitness.lift_image
    (FusionWitness.inner_eq ▸ FusionWitness.sphere4.inner_subset_carrier)] at hcut
  rw [compl_boundary_sphere4]
  exact (isConnected_of_isCutComponent hcut).isPreconnected

end BordismPresentation.Markings
