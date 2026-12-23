import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Holes.Annulus
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Holes.Circles
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Holes.Pants

/-!
# Symmetries of the annulus and of the pair of pants

A homeomorphism of the annulus or of the pair of pants that keeps each boundary circle is joined,
through homeomorphisms that keep each of them, to the identity or to one fixed reflection. The
boundary circles are free to move along themselves, so no twist survives.

Route: the circles are straightened one at a time, and the symmetries fixing them are taken from
the generation of the homeomorphisms of the holed disc by twists and half twists, and for the
annulus from the motion of one point in a disc; the sources quote the mapping class groups.

## Main results

* `Canon.isotopicThrough_pants`, `Canon.isotopicThrough_annulus`: the two models.
* `Canon.exists_isotopy_of_rim_image_eq`: two homeomorphisms of a space homeomorphic to a model
  differ by an isotopy, or by an isotopy and the reflection.
-/

open Set unitInterval
open BordismPresentation.GenusZero

noncomputable section

namespace Canon

/-- An isotopy of a compact Hausdorff space is a family with jointly continuous inverses. -/
theorem exists_family_of_isotopicThrough {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {H : Subgroup (X ≃ₜ X)} {f g : X ≃ₜ X}
    (h : Homeomorph.IsotopicThrough H f g) :
    ∃ ψ : I → X ≃ₜ X, ψ 0 = f ∧ ψ 1 = g ∧ (∀ t, ψ t ∈ H) ∧
      (Continuous fun x : I × X => ψ x.1 x.2) ∧
      Continuous fun x : I × X => (ψ x.1).symm x.2 := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose ψ hψ hψF using hF
  have hc : Continuous fun x : I × X => ψ x.1 x.2 := by
    simp only [hψF]
    exact F.continuous
  let E : I × X ≃ I × X :=
    { toFun := fun x => (x.1, ψ x.1 x.2)
      invFun := fun x => (x.1, (ψ x.1).symm x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  refine ⟨ψ, Homeomorph.ext fun x => (hψF 0 x).trans (h0 x),
    Homeomorph.ext fun x => (hψF 1 x).trans (h1 x), hψ, hc, ?_⟩
  exact continuous_snd.comp
    (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E) (continuous_fst.prodMk hc))

variable {ι : Type*} {p : ι → ℂ} {R : ℝ}

/-- Carrying each boundary circle onto itself is membership in the group. -/
theorem mem_circleGroup_of_image_eq {φ : holeModel p R ≃ₜ holeModel p R}
    (h : ∀ q, φ '' (Subtype.val ⁻¹' rim p R q) = Subtype.val ⁻¹' rim p R q) :
    φ ∈ circleGroup p R := by
  have key : ∀ q z, ((φ z : ℂ) ∈ rim p R q ↔ (z : ℂ) ∈ rim p R q) := fun q z => by
    conv_lhs => rw [← mem_preimage, ← h q, φ.injective.mem_set_image]
    rfl
  refine fun z => ⟨?_, fun i => ?_⟩
  · simpa [mem_rim, holeRimCentre, rimRadius] using key none z
  · simpa [mem_rim, holeRimCentre, rimRadius] using key (some i) z

/-- A member of the group carries each boundary circle onto itself. -/
theorem image_rim_eq {φ : holeModel p R ≃ₜ holeModel p R} (hφ : φ ∈ circleGroup p R)
    (q : Option ι) : φ '' (Subtype.val ⁻¹' rim p R q) = Subtype.val ⁻¹' rim p R q := by
  have key : ∀ z, ((φ z : ℂ) ∈ rim p R q ↔ (z : ℂ) ∈ rim p R q) := fun z => by
    cases q with
    | none => simpa [mem_rim, holeRimCentre, rimRadius] using (hφ z).1
    | some i => simpa [mem_rim, holeRimCentre, rimRadius] using (hφ z).2 i
  ext z
  refine ⟨?_, fun hz => ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact (key w).2 hw
  · refine (key (φ.symm z)).1 ?_
    rwa [φ.apply_symm_apply]

/-- The reflection of a layout in the real axis. -/
def HoleLayout.reflection (hp : HoleLayout p R) : holeModel p R ≃ₜ holeModel p R :=
  keepingRestrict ⟨_, hp.conj_mem_keepingGroup⟩

@[simp]
theorem HoleLayout.coe_reflection (hp : HoleLayout p R) (z : holeModel p R) :
    (hp.reflection z : ℂ) = (starRingEnd ℂ) z := rfl

/-- The reflection keeps each boundary circle. -/
theorem HoleLayout.reflection_mem (hp : HoleLayout p R) : hp.reflection ∈ circleGroup p R :=
  keepingRestrict_mem _

/-- If no twist survives, a symmetry is isotopic to the identity or to the reflection. -/
theorem HoleLayout.isotopicThrough_one_or_reflection [Finite ι] (hp : HoleLayout p R)
    (hfix : ∀ G ∈ Homeomorph.fixing (heldSet p R (1 / 2)),
      Homeomorph.IsotopicThrough (keepingGroup p R) G 1)
    {φ : holeModel p R ≃ₜ holeModel p R} (hφ : φ ∈ circleGroup p R) :
    Homeomorph.IsotopicThrough (circleGroup p R) φ 1 ∨
      Homeomorph.IsotopicThrough (circleGroup p R) φ hp.reflection := by
  obtain ⟨G, hG, h⟩ := hp.exists_isotopic_fixing hφ
  have h1 := isotopicThrough_keepingRestrict (hfix G hG)
  rw [show keepingRestrict (⟨1, (hfix G hG).mem_right⟩ : keepingGroup p R) = 1 from map_one _] at h1
  exact h.imp (·.trans h1) (·.trans (by
    simpa [HoleLayout.reflection] using
      (Homeomorph.IsotopicThrough.refl hp.reflection_mem).mul h1))

/-- **The pair of pants.**  A symmetry keeping the three boundary circles is isotopic to the
identity or to the reflection, through such symmetries. -/
theorem isotopicThrough_pants {φ : holeModel (holePoint 2) (nodeRadius 2) ≃ₜ
      holeModel (holePoint 2) (nodeRadius 2)}
    (hφ : φ ∈ circleGroup (holePoint 2) (nodeRadius 2)) :
    Homeomorph.IsotopicThrough (circleGroup (holePoint 2) (nodeRadius 2)) φ 1 ∨
      Homeomorph.IsotopicThrough (circleGroup (holePoint 2) (nodeRadius 2)) φ
        holeLayout_pants.reflection :=
  holeLayout_pants.isotopicThrough_one_or_reflection
    (fun _ hG => isotopicThrough_keeping_pants hG) hφ

/-- **The annulus.**  A symmetry keeping the two boundary circles is isotopic to the identity or
to the reflection, through such symmetries. -/
theorem isotopicThrough_annulus {φ : holeModel annulusCentre (7 / 4) ≃ₜ
      holeModel annulusCentre (7 / 4)} (hφ : φ ∈ circleGroup annulusCentre (7 / 4)) :
    Homeomorph.IsotopicThrough (circleGroup annulusCentre (7 / 4)) φ 1 ∨
      Homeomorph.IsotopicThrough (circleGroup annulusCentre (7 / 4)) φ
        holeLayout_annulus.reflection :=
  holeLayout_annulus.isotopicThrough_one_or_reflection
    (fun _ hG => isotopicThrough_keeping_annulus hG) hφ

/-- **Two homeomorphisms of a space homeomorphic to a model.**  If both carry each boundary
circle onto itself they differ by an isotopy keeping the circles, or by one and the reflection;
the family and its inverses are jointly continuous. -/
theorem exists_isotopy_of_rim_image_eq (hp : HoleLayout p R)
    (hmain : ∀ φ ∈ circleGroup p R, Homeomorph.IsotopicThrough (circleGroup p R) φ 1 ∨
      Homeomorph.IsotopicThrough (circleGroup p R) φ hp.reflection)
    {F : Type*} [TopologicalSpace F] (e : F ≃ₜ holeModel p R) (f g : F ≃ₜ F)
    (hf : ∀ q, f '' (e ⁻¹' (Subtype.val ⁻¹' rim p R q)) = e ⁻¹' (Subtype.val ⁻¹' rim p R q))
    (hg : ∀ q, g '' (e ⁻¹' (Subtype.val ⁻¹' rim p R q)) = e ⁻¹' (Subtype.val ⁻¹' rim p R q)) :
    ∃ ψ : I → F ≃ₜ F, (Continuous fun x : I × F => ψ x.1 x.2) ∧
      (Continuous fun x : I × F => (ψ x.1).symm x.2) ∧ ψ 0 = f ∧
      (ψ 1 = g ∨ ψ 1 = ((e.trans hp.reflection).trans e.symm).trans g) ∧
      ∀ t q, ψ t '' (e ⁻¹' (Subtype.val ⁻¹' rim p R q)) = e ⁻¹' (Subtype.val ⁻¹' rim p R q) := by
  have : CompactSpace (holeModel p R) := isCompact_iff_compactSpace.1 isCompact_holeModel
  let c : (F ≃ₜ F) → (holeModel p R ≃ₜ holeModel p R) := fun u => (e.symm.trans u).trans e
  have hc : ∀ u : F ≃ₜ F,
      (∀ q, u '' (e ⁻¹' (Subtype.val ⁻¹' rim p R q)) = e ⁻¹' (Subtype.val ⁻¹' rim p R q)) →
      c u ∈ circleGroup p R := fun u hu => mem_circleGroup_of_image_eq fun q => by
    show (e ∘ u ∘ e.symm) '' _ = _
    rw [image_comp, image_comp, e.image_symm, hu, e.image_preimage]
  have hk := mul_mem (inv_mem (hc g hg)) (hc f hf)
  obtain ⟨l, hl, hiso⟩ : ∃ l, (l = 1 ∨ l = hp.reflection) ∧
      Homeomorph.IsotopicThrough (circleGroup p R) ((c g)⁻¹ * c f) l :=
    (hmain _ hk).elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  obtain ⟨ψ, h0, h1, hψ, hψc, hψs⟩ := exists_family_of_isotopicThrough hiso
  refine ⟨fun t => ((e.trans (ψ t)).trans e.symm).trans g,
    g.continuous.comp (e.symm.continuous.comp
      (hψc.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))),
    e.symm.continuous.comp (hψs.comp (continuous_fst.prodMk
      (e.continuous.comp (g.symm.continuous.comp continuous_snd)))),
    Homeomorph.ext fun x => ?_, ?_, fun t q => ?_⟩
  · simp [h0, c, Homeomorph.inv_def]
  · rcases hl with rfl | rfl
    · exact .inl (Homeomorph.ext fun x => by simp [h1])
    · exact .inr (by simp only [h1])
  · show (g ∘ e.symm ∘ ψ t ∘ e) '' _ = _
    rw [image_comp, image_comp, image_comp, e.image_preimage, image_rim_eq (hψ t), e.image_symm,
      hg]

end Canon

end
