/-
Bending the line through a field keeps the faces discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.BentPlane
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameChart
import Mathlib.Topology.LocalAtTarget

/-!
# Faces beside a bent line

A collapse of the plane is read through a frame of a bulk insertion as a continuous map of the
world sheet, which makes the complements of the two sets homeomorphic.  The line with the field
and the bent line collapse onto the same line, so bending keeps the faces discs.

## Main results

* `DefectTQFT.FRS.hasDiscFaces_bentLine`: bending the line keeps the faces discs.
-/

open CategoryTheory Set Function
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

/-- The supports of the collapses are in the frames. -/
theorem collapseSquare_subset_frameRect : collapseSquare ⊆ frameRect :=
  prod_mono (Icc_subset_Icc le_rfl (by norm_num)) (Icc_subset_Icc (by norm_num) le_rfl)

omit [RightRigidCategory C] in
/-- **A collapse through a frame** makes the complements homeomorphic, and outside the frame
nothing moves. -/
theorem BulkFrame.exists_homeomorph_of_collapse (F : BulkFrame X b) {κ : ℝ × ℝ → ℝ × ℝ}
    {L L' : Set (ℝ × ℝ)} (hκ : IsCollapse κ L L') {S T : Set X.carrier}
    (hS : ∀ q ∈ frameRect, F q ∈ S ↔ q ∈ L) (hT : ∀ q ∈ frameRect, F q ∈ T ↔ q ∈ L')
    (hout : ∀ x ∉ F '' frameRect, x ∈ S ↔ x ∈ T) :
    ∃ e : (Sᶜ : Set X.carrier) ≃ₜ (Tᶜ : Set X.carrier),
      ∀ x, (x.1 ∈ F '' frameRect ↔ (e x).1 ∈ F '' frameRect) ∧
        (x.1 ∉ F '' frameRect → (e x).1 = x.1) := by
  have hsub := F.rect_subset
  have hfix : ∀ q ∉ frameRect, κ q = q := fun q hq =>
    hκ.fixed q fun h => hq (collapseSquare_subset_frameRect h)
  have hrect : MapsTo κ frameRect frameRect := fun q hq => by
    by_cases h : q ∈ collapseSquare
    · exact collapseSquare_subset_frameRect (hκ.mapsTo h)
    · rwa [hκ.fixed q h]
  have hdom : MapsTo κ F.dom F.dom := fun q hq => by
    by_cases h : q ∈ frameRect
    · exact hsub (hrect h)
    · rwa [hfix q h]
  set g : X.carrier → X.carrier := Manifold.implantOn F F.dom κ with hg
  have hgF : ∀ q ∈ F.dom, g (F q) = F (κ q) := fun q hq =>
    Manifold.implantOn_apply F.injOn κ hq
  have hgid : ∀ x ∉ F '' frameRect, g x = x := fun x hx =>
    Manifold.implantOn_of_notMem_image F.injOn hfix hx
  have hiff : ∀ x, g x ∈ F '' frameRect ↔ x ∈ F '' frameRect := fun x => by
    refine ⟨fun h => by_contra fun hx => hx (by rwa [hgid x hx] at h), ?_⟩
    rintro ⟨q, hq, rfl⟩
    exact ⟨κ q, hrect hq, (hgF q (hsub hq)).symm⟩
  have hloc : ∀ q ∈ F.dom, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F q := fun q hq =>
    F.isLocalDiffeomorphAt hq
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ F '' F.dom
    · obtain ⟨q, hq, rfl⟩ := hx
      have h1 : ContinuousAt (invFunOn F F.dom) (F q) :=
        (Manifold.isLocalDiffeomorphAt_invFunOn F.isOpen_dom F.injOn hq
          (hloc q hq)).contMDiffAt.continuousAt
      have h2 : ContinuousAt (fun y => F (κ (invFunOn F F.dom y))) (F q) :=
        ContinuousAt.comp (g := fun z => F (κ z)) (by
          rw [F.injOn.leftInvOn_invFunOn hq]
          exact (hloc _ (hdom hq)).contMDiffAt.continuousAt.comp hκ.continuous.continuousAt) h1
      exact h2.congr (Manifold.implantOn_eventuallyEq F.isOpen_dom hloc κ ⟨q, hq, rfl⟩).symm
    · have hcl : IsClosed (F '' frameRect) :=
        Manifold.isClosed_image_of_isLocalDiffeomorphAt hloc (isCompact_Icc.prod isCompact_Icc)
          hsub
      exact continuousAt_id.congr (Filter.eventually_of_mem (hcl.isOpen_compl.mem_nhds
        fun h => hx (image_mono hsub h)) fun y hy => (hgid y hy).symm)
  have hpre : g ⁻¹' Tᶜ = Sᶜ := by
    ext x
    simp only [mem_preimage, mem_compl_iff]
    refine not_congr ?_
    by_cases hx : x ∈ F '' frameRect
    · obtain ⟨q, hq, rfl⟩ := hx
      rw [hgF q (hsub hq), hT _ (hrect hq), hS q hq]
      exact hκ.preimage q
    · rw [hgid x hx]
      exact (hout x hx).symm
  have hinj : InjOn g Sᶜ := fun x hx y hy he => by
    have hxy : x ∈ F '' frameRect ↔ y ∈ F '' frameRect := by rw [← hiff x, he, hiff y]
    by_cases hx' : x ∈ F '' frameRect
    · obtain ⟨p, hp, rfl⟩ := hx'
      obtain ⟨q, hq, rfl⟩ := hxy.1 ⟨p, hp, rfl⟩
      rw [hgF p (hsub hp), hgF q (hsub hq)] at he
      exact congrArg F (hκ.injOn (fun h => hx ((hS p hp).2 h)) (fun h => hy ((hS q hq).2 h))
        (F.injOn (hsub (hrect hp)) (hsub (hrect hq)) he))
    · rwa [hgid x hx', hgid y fun h => hx' (hxy.2 h)] at he
  have hsurj : Surjective g := fun y => by
    by_cases hy : y ∈ F '' frameRect
    · obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := hκ.surjective p
      have hq : q ∈ frameRect := by_contra fun h => h (by rwa [hfix q h] at hp)
      exact ⟨F q, hgF q (hsub hq)⟩
    · exact ⟨y, hgid y hy⟩
  have hbij : Bijective (Tᶜ.restrictPreimage g) :=
    ⟨fun x y e => Subtype.ext (hinj (hpre ▸ x.2) (hpre ▸ y.2) (congrArg Subtype.val e)),
      restrictPreimage_surjective _ hsurj⟩
  set e : (g ⁻¹' Tᶜ : Set X.carrier) ≃ₜ (Tᶜ : Set X.carrier) :=
    (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed hgc.restrictPreimage
      (IsClosedMap.restrictPreimage hgc.isClosedMap _)
  exact ⟨(Homeomorph.setCongr hpre.symm).trans e,
    fun x => ⟨(hiff x.1).symm, hgid x.1⟩⟩

omit [RightRigidCategory C] in
/-- **Faces beside a bent line.** Bending the line keeps the faces discs. -/
theorem hasDiscFaces_bentLine (F : BulkFrame X b) {a : ℝ → ℝ} (ha : Continuous a)
    (hamem : ∀ y, a y ∈ Icc (2 : ℝ) 8) (halow : ∀ y ≤ -8, a y = 2)
    (hahigh : ∀ y ∈ Icc (-6 : ℝ) (49 / 10), 7 ≤ a y) (hatop : a (49 / 10) ≤ 15 / 2)
    {depth : X.carrier → ℝ} (hdeep : ∀ q ∈ frameRect, 1 < depth (F q)) {S S' : Set X.carrier}
    (hS : HasDiscFaces depth S)
    (hin : ∀ q ∈ frameRect, F q ∈ S ↔ q ∈ fieldRect ∨ q.1 = 2)
    (hin' : ∀ q ∈ frameRect, F q ∈ S' ↔ q ∈ bentLine a)
    (hout : ∀ x ∉ F '' frameRect, x ∈ S' ↔ x ∈ S) :
    HasDiscFaces depth S' := by
  obtain ⟨κ₀, h₀⟩ := exists_collapse_fieldRect
  obtain ⟨κ₁, h₁⟩ := exists_collapse_bentLine ha hamem halow hahigh hatop
  set T : Set X.carrier := S \ F '' frameRect ∪ F '' {q | q ∈ frameRect ∧ q.1 = 2}
  have hT : ∀ q ∈ frameRect, F q ∈ T ↔ q ∈ {q : ℝ × ℝ | q.1 = 2} := fun q hq => by
    refine ⟨?_, fun h => .inr ⟨q, ⟨hq, h⟩, rfl⟩⟩
    rintro (⟨-, h⟩ | ⟨p, ⟨hp, hp'⟩, e⟩)
    · exact absurd ⟨q, hq, rfl⟩ h
    · rwa [← F.injOn (F.rect_subset hp) (F.rect_subset hq) e]
  have hT' : ∀ x ∉ F '' frameRect, x ∈ S ↔ x ∈ T := fun x hx => by
    refine ⟨fun h => .inl ⟨h, hx⟩, ?_⟩
    rintro (⟨h, -⟩ | ⟨q, ⟨hq, -⟩, rfl⟩)
    · exact h
    · exact absurd ⟨q, hq, rfl⟩ hx
  obtain ⟨e₀, he₀⟩ := F.exists_homeomorph_of_collapse h₀ hin hT hT'
  obtain ⟨e₁, he₁⟩ := F.exists_homeomorph_of_collapse h₁ hin' hT
    fun x hx => (hout x hx).trans (hT' x hx)
  intro y hy hdy
  set x : (Sᶜ : Set X.carrier) := e₀.symm (e₁ ⟨y, hy⟩) with hx
  have hxy : e₀ x = e₁ ⟨y, hy⟩ := e₀.apply_symm_apply _
  have hdx : 1 < depth x.1 := by
    by_cases h : x.1 ∈ F '' frameRect
    · obtain ⟨q, hq, e⟩ := h
      exact e ▸ hdeep q hq
    · have hy' : y ∉ F '' frameRect := fun h' =>
        h ((he₀ x).1.2 (hxy ▸ (he₁ ⟨y, hy⟩).1.1 h'))
      rwa [← (he₀ x).2 h, hxy, (he₁ ⟨y, hy⟩).2 hy']
  obtain ⟨e⟩ := hS x.1 x.2 hdx
  rw [connectedComponentIn_eq_image x.2] at e
  rw [connectedComponentIn_eq_image (mem_compl hy)]
  have himg : e₀.trans e₁.symm '' connectedComponent x =
      connectedComponent (⟨y, hy⟩ : (S'ᶜ : Set X.carrier)) := by
    have h := (e₀.trans e₁.symm).image_connectedComponentIn (mem_univ x)
    rw [connectedComponentIn_univ, image_univ_of_surjective (e₀.trans e₁.symm).surjective,
      connectedComponentIn_univ] at h
    rw [h, Homeomorph.trans_apply, hxy, e₁.symm_apply_apply]
  exact ⟨((((Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
    (Homeomorph.setCongr himg).symm).trans ((e₀.trans e₁.symm).image _).symm).trans
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _)).trans e⟩

end DefectTQFT.FRS

end
