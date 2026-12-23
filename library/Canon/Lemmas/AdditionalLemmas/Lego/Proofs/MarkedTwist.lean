/-
Left-handed Dehn twists about a curve off the marked points of a surface.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.AnnulusChart
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.UniqueTwist

/-!
# One left-handed Dehn twist about a curve off the marked points

Two left-handed Dehn twists about a curve are turns inside one annulus around it, which misses the
boundary and the marked points.  Carried to a surface which is an annulus, they are twists about one
curve there, so that an isotopy relative to the boundary joins them.  It extends by the identity.

## Main results

* `AdditionalLemmas.Lego.isotopicThrough_of_embedding`: isotopies extend by the identity.
* `AdditionalLemmas.Lego.eq_of_isLeftDehnTwist_of_isClosed`: a curve off a closed set of marked points
  has one left-handed Dehn twist.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

open Twist (annulus rotate rotate_mem_annulus isCompact_annulus)

/-! ### Extension along an embedding -/

section Extension

variable {Y S : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace S] [T2Space S]
  {θ : Y → S} {B : Set Y}

/-- A family of maps which fix the points of `B` extends by the identity along an embedding which is
open off `B`. -/
theorem continuous_extend_of_fixed (hθ : Continuous θ) (hi : Injective θ) (hB : IsOpen (θ '' Bᶜ))
    {T : Type*} [TopologicalSpace T] {k : T → Y → Y} (hk : Continuous fun p : T × Y => k p.1 p.2)
    (hfix : ∀ t, ∀ y ∈ B, k t y = y) :
    Continuous fun p : T × S => extend θ (θ ∘ k p.1) id p.2 := by
  have hc := hθ.isClosedEmbedding hi
  rw [← continuousOn_univ]
  refine (ContinuousOn.union_of_isClosed (s := univ ×ˢ range θ) (t := univ ×ˢ (θ '' Bᶜ)ᶜ) ?_ ?_
    (isClosed_univ.prod hc.isClosed_range) (isClosed_univ.prod hB.isClosed_compl)).mono
      fun p _ => ?_
  · rw [← image_univ, ← image_id (univ : Set T), ← prodMap_image_prod,
      (Topology.IsInducing.id.prodMap hc.isInducing).continuousOn_image_iff]
    exact (hθ.comp hk).continuousOn.congr fun p _ => hi.extend_apply _ _ _
  · refine continuousOn_snd.congr fun p hp => ?_
    by_cases h : p.2 ∈ range θ
    · obtain ⟨y, hy⟩ := h
      rw [← hy, hi.extend_apply, comp_apply, hfix p.1 y (by_contra fun h => hp.2 ⟨y, h, hy⟩)]
    · exact extend_apply' _ _ _ h
  · by_cases h : p.2 ∈ range θ
    exacts [Or.inl ⟨mem_univ _, h⟩, Or.inr ⟨mem_univ _, fun h' => h (image_subset_range θ _ h')⟩]

/-- **Isotopies extend by the identity** along such an embedding. -/
theorem isotopicThrough_of_embedding (hθ : Continuous θ) (hi : Injective θ) (hB : IsOpen (θ '' Bᶜ))
    {u v : Y ≃ₜ Y} (h : Homeomorph.IsotopicThrough (Homeomorph.fixing B) u v) {f g : S ≃ₜ S}
    (hf : ∀ y, f (θ y) = θ (u y)) (hf' : ∀ x ∉ range θ, f x = x) (hg : ∀ y, g (θ y) = θ (v y))
    (hg' : ∀ x ∉ range θ, g x = x) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (θ '' Bᶜ)ᶜ) f g := by
  have hinv : ∀ k k' : Y ≃ₜ Y, (∀ y, k' (k y) = y) →
      ∀ x, extend θ (θ ∘ k') id (extend θ (θ ∘ k) id x) = x := by
    intro k k' h x
    by_cases hx : x ∈ range θ
    · obtain ⟨y, rfl⟩ := hx
      rw [hi.extend_apply, comp_apply, hi.extend_apply, comp_apply, h]
    · rw [extend_apply' _ _ _ hx, id, extend_apply' _ _ _ hx, id]
  have hc : ∀ k : Y ≃ₜ Y, k ∈ Homeomorph.fixing B → Continuous (extend θ (θ ∘ k) id) := fun k hk =>
    (continuous_extend_of_fixed hθ hi hB (T := Unit) (k := fun _ => k)
      (k.continuous.comp continuous_snd) fun _ => hk).comp (Continuous.prodMk_right ())
  let ex (k : Y ≃ₜ Y) (hk : k ∈ Homeomorph.fixing B) : S ≃ₜ S :=
    { toFun := extend θ (θ ∘ k) id
      invFun := extend θ (θ ∘ (k⁻¹ : Y ≃ₜ Y)) id
      left_inv := hinv k k⁻¹ k.symm_apply_apply
      right_inv := hinv k⁻¹ k k.apply_symm_apply
      continuous_toFun := hc k hk
      continuous_invFun := hc k⁻¹ (inv_mem hk) }
  have hend : ∀ (e : S ≃ₜ S) (k : Y ≃ₜ Y), (∀ y, e (θ y) = θ (k y)) → (∀ x ∉ range θ, e x = x) →
      ∀ x, extend θ (θ ∘ k) id x = e x := fun e k he he' x => by
    by_cases hx : x ∈ range θ
    · obtain ⟨y, rfl⟩ := hx
      rw [hi.extend_apply, comp_apply, he]
    · rw [extend_apply' _ _ _ hx, he' x hx, id]
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose k hk hkF using hF
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨_, continuous_extend_of_fixed hθ hi hB
    (k := fun t => k t) (F.continuous.congr fun p => (hkF p.1 p.2).symm) hk⟩, ?_, ?_,
    fun t => ⟨ex (k t) (hk t), fun x hx => ?_, fun x => rfl⟩⟩
  · rw [← show k 0 = u from Homeomorph.ext fun y => (hkF 0 y).trans (h0 y)] at hf
    exact hend f _ hf hf'
  · rw [← show k 1 = v from Homeomorph.ext fun y => (hkF 1 y).trans (h1 y)] at hg
    exact hend g _ hg hg'
  · show extend θ (θ ∘ k t) id x = x
    by_cases h : x ∈ range θ
    · obtain ⟨y, rfl⟩ := h
      rw [hi.extend_apply, comp_apply, hk t y (by_contra fun h => hx (mem_image_of_mem θ h))]
    · exact extend_apply' _ _ _ h

end Extension

/-! ### Marked points -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Homeomorphisms have one mapping class if an isotopy which fixes the boundary and the marked
points joins them. -/
theorem mk_eq_mk_of_isotopicThrough_fixing [T2Space S] {o : Manifold.Orientation I S} {P A : Set S}
    (hA : I.boundary S ∪ P ⊆ A) {f g : homeoGroup o P}
    (h : Homeomorph.IsotopicThrough (Homeomorph.fixing A) (f : S ≃ₜ S) g) :
    HomeoMod.mk f = HomeoMod.mk g := by
  have h1 := h.symm.mul (Homeomorph.IsotopicThrough.refl (inv_mem h.mem_left))
  rw [mul_inv_cancel] at h1
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h1.symm
  choose k hk hkF using hF
  have hk0 : k 0 = 1 := Homeomorph.ext fun x => (hkF 0 x).trans (h0 x)
  have hmem (t) : k t ∈ homeoGroup o P :=
    have hm := mem_homeoGroup_of_isotopy (o := o) (by simpa only [hkF] using F.continuous) hk0
      (fun s x hx => hk s x (hA (Or.inl hx))) t
    ⟨hm.1, hm.2.1, (image_congr fun x hx => hk t x (hA (Or.inr hx))).trans (image_id P)⟩
  refine HomeoMod.mk_eq_mk_iff.2 (Homeomorph.isotopicThrough_iff.2
    ⟨F.comp ⟨fun q => (q.1, (f : S ≃ₜ S) q.2), by fun_prop⟩, fun x => h0 _, fun x => ?_, fun t =>
      ⟨k t * f, mul_mem (hmem t) f.2, fun x => hkF t _⟩⟩)
  exact (h1 _).trans (congrArg _ ((f : S ≃ₜ S).symm_apply_apply x))

/-- The curve of a left-handed Dehn twist misses the marked points. -/
theorem disjoint_of_isLeftDehnTwist [T2Space S] {o : Manifold.Orientation I S} {P c : Set S}
    {φ : HomeoMod o P} (h : IsLeftDehnTwist o c φ) : Disjoint c P := by
  obtain ⟨k, -, -, -, -, ⟨e, -, -, -, -, hP, rfl, -⟩, rfl, -⟩ := h
  exact ((disjoint_image_iff (k : S ≃ₜ S).injective).2
    (hP.mono_left (image_subset_range _ _))).mono_right k.2.2.2.symm.subset

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

/-- A left-handed Dehn twist, carried to a model of an annulus around its curve. -/
theorem IsNeck.exists_model_turn [T2Space S] [T2Space M] {X : ESurface I S} {c P : Set S}
    {ψ : ℂ → S} {a b : ℝ} (hψ : IsNeck X ψ a b c) {Y : ESurface J M} {κ : ℂ → M}
    (hκ : ContinuousOn κ (annulus 0 a b)) (hκb : BijOn κ (annulus 0 a b) univ)
    (hκi : ∀ z, a < ‖z - 0‖ → ‖z - 0‖ < b → J.IsInteriorPoint (κ z))
    (hκo : ∀ z, a < ‖z - 0‖ → ‖z - 0‖ < b → PreservesOrientationAt Y.orientation κ z) {θ : M → S}
    (hθ : ∀ z ∈ annulus 0 a b, θ (κ z) = ψ z) {φ : HomeoMod X.orientation P}
    (h : IsLeftDehnTwist X.orientation c φ) :
    ∃ (t : homeoGroup X.orientation P) (T : homeoGroup Y.orientation (∅ : Set M)),
      HomeoMod.mk t = φ ∧ IsLeftDehnTwist Y.orientation (κ '' sphere 0 1) (HomeoMod.mk T) ∧
      (∀ y, (t : S ≃ₜ S) (θ y) = θ ((T : M ≃ₜ M) y)) ∧ ∀ x ∉ range θ, (t : S ≃ₜ S) x = x := by
  obtain ⟨ψ₁, r, m, s, f, t, ht, hm, rfl⟩ := exists_isTurn h hψ.isOpen_image hψ.subset_image
    (disjoint_left.2 (by
      rintro _ ⟨z, hz, rfl⟩
      exact hψ.notMem_boundary z ⟨hz.1.le, hz.2.le⟩))
  obtain ⟨χ, hχc, hχi, hχm, hχψ, hχo, hχs⟩ := hψ.exists_change ht hm
  have hχm' : ∀ w ∈ annulus 0 r s, a < ‖χ w - 0‖ ∧ ‖χ w - 0‖ < b := fun w hw => by
    rw [sub_zero]
    exact hχm w hw
  have hχK : MapsTo χ (annulus 0 r s) (annulus 0 a b) := fun w hw =>
    ⟨(hχm' w hw).1.le, (hχm' w hw).2.le⟩
  obtain ⟨T, hT, happ, hid⟩ := exists_isLeftDehnTwist_carry Y 0 ht.pos ht.lt_mid ht.mid_lt
    (hκ.comp hχc hχK) (hκb.injOn.comp hχi hχK)
    (fun w h₁ h₂ => hκi _ (hχm' w ⟨h₁.le, h₂.le⟩).1 (hχm' w ⟨h₁.le, h₂.le⟩).2)
    (fun w h₁ h₂ => (hκo _ (hχm' w ⟨h₁.le, h₂.le⟩).1 (hχm' w ⟨h₁.le, h₂.le⟩).2).comp_right
      (hχo w h₁ h₂))
    ht.continuous_angle ht.angle_inner ht.angle_outer
  rw [image_comp, hχs] at hT
  have hθχ : ∀ w ∈ annulus 0 r s, θ (κ (χ w)) = ψ₁ w := fun w hw =>
    (hθ _ (hχK hw)).trans (hχψ w hw)
  refine ⟨t, T, rfl, hT, fun y => ?_, fun x hx => ht.apply_of_notMem x ?_⟩
  · by_cases hy : y ∈ (κ ∘ χ) '' annulus 0 r s
    · obtain ⟨w, hw, rfl⟩ := hy
      rw [happ w hw, comp_apply, hθχ w hw, ht.apply_eq w hw, comp_apply,
        hθχ _ (rotate_mem_annulus f hw)]
    · rw [hid y hy]
      refine ht.apply_of_notMem _ ?_
      rintro ⟨w, hw, e⟩
      obtain ⟨z, hz, rfl⟩ := hκb.surjOn (mem_univ y)
      rw [hθ z hz, ← hχψ w hw] at e
      exact hy ⟨w, hw, congrArg κ (hψ.injOn (hχK hw) hz e)⟩
  · rintro ⟨w, hw, rfl⟩
    exact hx ⟨κ (χ w), hθχ w hw⟩

/-- **A curve off the marked points has one left-handed Dehn twist**, up to isotopies that keep the
marked points. -/
theorem eq_of_isLeftDehnTwist_of_isClosed [T2Space S] {X : ESurface I S} {P c : Set S}
    (hP : IsClosed P) {φ φ' : HomeoMod X.orientation P} (h : IsLeftDehnTwist X.orientation c φ)
    (h' : IsLeftDehnTwist X.orientation c φ') : φ = φ' := by
  -- an annulus around the curve, off the boundary and the marked points
  have hbd : IsClosed (I.boundary S) :=
    ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)
  obtain ⟨ψ₀, r, m, s, f, t₀, ht₀, hm₀, -⟩ := exists_isTurn h (hbd.union hP).isOpen_compl
    (disjoint_union_right.2
      ⟨FurtherTheorems.MaximalMarkings.OneHoledTorus.disjoint_boundary_of_isLeftDehnTwist
        X.finrank_eq_two h, disjoint_of_isLeftDehnTwist h⟩).subset_compl_right
    (disjoint_compl_left.mono_right subset_union_left)
  obtain ⟨hψ, hmap⟩ := ht₀.isNeck
  have hψO := hm₀.comp hmap
  set ψ : ℂ → S := ψ₀ ∘ fun z => m * z
  set a := r / m
  set b := s / m
  -- a model of the annulus
  obtain ⟨κ, hκ, hκb, hκi, hκo⟩ := exists_annulusChart hψ.pos (hψ.lt_one.trans hψ.one_lt)
  let θ : AnnulusModel.Annulus → S := ψ ∘ invFunOn κ (annulus 0 a b)
  have hθ : ∀ z ∈ annulus 0 a b, θ (κ z) = ψ z := fun z hz =>
    congrArg ψ (hκb.injOn.leftInvOn_invFunOn hz)
  have hθc : Continuous θ := by
    rw [← continuousOn_univ, ← hκb.image_eq]
    exact continuousOn_image_of_comp (isCompact_annulus 0 a b) hκ (hψ.continuousOn.congr hθ)
  have hθi : Injective θ := fun x y e => by
    obtain ⟨z, hz, rfl⟩ := hκb.surjOn (mem_univ x)
    obtain ⟨w, hw, rfl⟩ := hκb.surjOn (mem_univ y)
    rw [hθ z hz, hθ w hw] at e
    rw [hψ.injOn hz hw e]
  have hθo : θ '' ((𝓡∂ 2).boundary AnnulusModel.Annulus)ᶜ =
      ψ '' {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hκb.surjOn (mem_univ y)
      rw [hθ z hz]
      exact mem_image_of_mem ψ (by_contra fun h => hy ((hκi z hz).2 h))
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ annulus 0 a b := ⟨hz.1.le, hz.2.le⟩
      exact ⟨κ z, fun h => (hκi z hz').1 h hz, hθ z hz'⟩
  have hint : ∀ z, a < ‖z - 0‖ → ‖z - 0‖ < b → (𝓡∂ 2).IsInteriorPoint (κ z) := fun z h₁ h₂ =>
    isInteriorPoint_of_notMem_boundary fun h => (hκi z ⟨h₁.le, h₂.le⟩).1 h ⟨h₁, h₂⟩
  -- the twists are isotopic there
  obtain ⟨t, T, rfl, hT, ht, hto⟩ := hψ.exists_model_turn hκ hκb hint hκo hθ h
  obtain ⟨t', T', rfl, hT', ht', hto'⟩ := hψ.exists_model_turn hκ hκb hint hκo hθ h'
  have : CompactSpace AnnulusModel.Annulus := AnnulusModel.eSurface.compactSpace
  have hTT : Homeomorph.IsotopicThrough (Homeomorph.fixing ((𝓡∂ 2).boundary AnnulusModel.Annulus))
      (T : AnnulusModel.Annulus ≃ₜ AnnulusModel.Annulus) T' := by
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
      (HomeoMod.mk_eq_mk_iff.1 (eq_of_isLeftDehnTwist isOfType_annulus hT hT'))
    exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun _ hk =>
      ⟨hk.1.2.1, hk.2⟩⟩
  refine mk_eq_mk_of_isotopicThrough_fixing (fun x hx => ?_)
    (isotopicThrough_of_embedding hθc hθi (hθo ▸ hψ.isOpen_image) hTT ht hto ht' hto')
  rw [hθo]
  rintro ⟨z, hz, rfl⟩
  exact hψO ⟨hz.1.le, hz.2.le⟩ hx

end AdditionalLemmas.Lego
