/-
The rest of a sheet cut along an interval as a patch from the cut sheet to the sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPart
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Implant
import Canon.Lemmas.DefectTQFT.Manifold.InjOnPart
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The rest of a cut as a patch

Off the closed halves of its two half discs a sheet cut along an interval is the sheet without the
interval.  The inverse of the rest is a patch from the cut sheet to the sheet, which carries the
old insertions back.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_restPatch`: this patch.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ ψ')

/-- The rest is the cut sheet off the closed halves of the half discs. -/
theorem image_rest_eq (hf : IsIntervalCollar X f ε M N) :
    Y.rest '' (f '' chord)ᶜ = (⋃ b, Y.capRegion 0 b)ᶜ := by
  have hε := hf.width.1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ h
    obtain ⟨b, p, ⟨hp, hpb⟩, e⟩ := mem_iUnion.1 h
    exact absurd ((Y.overlap x hx b p ⟨hp, by linarith⟩).1 e.symm).1 (by linarith)
  · intro hy
    rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
    · exact mem_image_of_mem _ hx
    have hneg : side b * p.2 < 0 := not_le.1 fun h =>
      hy (mem_iUnion.2 ⟨b, p, ⟨hp.1, by linarith⟩, rfl⟩)
    have hps : p ∈ discStrip ε := ⟨hp.1, by
      have h := hp.2
      cases b <;> simp [side] at h hneg ⊢ <;> rw [abs_lt] <;> constructor <;> linarith⟩
    have hx : f p ∉ f '' chord := by
      rintro ⟨q, hq, e⟩
      have hqs : q ∈ discStrip ε := ⟨hq.1, by rw [hq.2, abs_zero]; exact hε⟩
      rw [← hf.injOn hqs hps e, hq.2, mul_zero] at hneg
      exact lt_irrefl 0 hneg
    exact ⟨f p, hx, (Y.overlap _ hx b p hp).2 ⟨hneg, rfl⟩⟩

/-- **The patch of a cut**: off the closed halves of the half discs it is the inverse of the
rest. -/
theorem exists_restPatch (hf : IsIntervalCollar X f ε M N) :
    ∃ P : SheetPatch Y.sheet X, P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ ∧
      P.toPart.target = (f '' chord)ᶜ ∧
      (∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) ∧
      ∀ b, P.bulk (Y.bulkEquiv b) = b := by
  have : Nonempty X.carrier := ⟨f 0⟩
  obtain ⟨R, hRs, hRt, hR, hsm, hsm'⟩ := DefectTQFT.exists_openPartialHomeomorph_of_injOn
    hf.isClosed_interval.isOpen_compl (fun _ hx => Y.isLocalDiffeomorphAt_rest hf hx) Y.rest_injOn
  have hinv : ∀ x ∉ f '' chord, R.symm (Y.rest x) = x := fun x hx => by
    rw [← hR]
    exact R.left_inv (hRs.symm ▸ hx)
  have hsurj : ∀ y ∈ R.target, ∃ x ∉ f '' chord, Y.rest x = y := fun y hy => by
    rw [hRt] at hy
    obtain ⟨x, hx, e⟩ := hy
    exact ⟨x, hx, e⟩
  have hmem : ∀ x ∉ f '' chord, Y.rest x ∈ R.target := fun x hx =>
    hRt.symm ▸ mem_image_of_mem _ hx
  have hid : ∀ x ∉ f '' chord, R.symm ∘ Y.rest =ᶠ[𝓝 x] id := fun x hx =>
    eventually_of_mem (hf.isClosed_interval.isOpen_compl.mem_nhds hx) hinv
  have hd : ∀ y ∈ R.target, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) R.symm y := fun y hy =>
    (hsm'.contMDiffAt (R.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hdr : ∀ x ∉ f '' chord, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) Y.rest x := fun x hx =>
    (Y.rest_smooth x hx).1.mdifferentiableAt (by simp)
  have hchain : ∀ x ∉ f '' chord, ∀ v : TangentSpace (𝓡∂ 2) x,
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) R.symm (Y.rest x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest x v) :
        EuclideanSpace ℝ (Fin 2)) = v := fun x hx v => by
    have h := (hid x hx).mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2)
    rw [mfderiv_comp x (hd _ (hmem x hx)) (hdr x hx), mfderiv_id] at h
    exact DFunLike.congr_fun h v
  have hvec : ∀ {y : Y.sheet.carrier} (x : X.carrier), x ∉ f '' chord → y = Y.rest x →
      ∀ {v : EuclideanSpace ℝ (Fin 2)} {v₀ : TangentSpace (𝓡∂ 2) x},
      (∃ c > (0 : ℝ), v = c • (mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest x v₀ : EuclideanSpace ℝ (Fin 2))) →
      ∃ c > (0 : ℝ), (v₀ : EuclideanSpace ℝ (Fin 2)) =
        c • (mfderiv (𝓡∂ 2) (𝓡∂ 2) R.symm y v : EuclideanSpace ℝ (Fin 2)) := by
    rintro y x hx rfl v v₀ ⟨c, hc, rfl⟩
    refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    refine Eq.trans ?_ (congrArg (c⁻¹ • ·) (map_smul _ c _)).symm
    exact (hchain x hx v₀).symm.trans (inv_smul_smul₀ hc.ne'
      (_ : EuclideanSpace ℝ (Fin 2))).symm
  have hnew : ∀ b, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∉ R.target := fun b h => by
    rw [hRt, Y.image_rest_eq hf, (Y.bdry_new b).1] at h
    exact h (mem_iUnion.2 ⟨b, _, ⟨by cases b <;> simp [unitDisc, side],
      by cases b <;> simp [side]⟩, rfl⟩)
  have hold : ∀ p, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inl p)) ∈ R.target := fun p => by
    rw [(Y.bdry_old p).1]
    exact hmem _ (hf.bdry_notMem p)
  let e : {b // Y.sheet.bdryPt b ∈ R.target} ≃ {b // X.bdryPt b ∈ R.source} :=
    (Equiv.ofBijective (fun p => ⟨Y.bdryEquiv (Sum.inl p.1), hold p.1⟩) ⟨fun p p' h =>
      Subtype.ext (Sum.inl_injective (Y.bdryEquiv.injective (congrArg Subtype.val h))), by
      rintro ⟨b, hb⟩
      obtain ⟨(p | b'), rfl⟩ := Y.bdryEquiv.surjective b
      · exact ⟨⟨p, hRs.symm ▸ hf.bdry_notMem p⟩, rfl⟩
      · exact absurd hb (hnew b')⟩).symm
  have he : ∀ b, b.1 = Y.bdryEquiv (Sum.inl (e b).1) := fun b =>
    (congrArg Subtype.val (e.symm_apply_apply b)).symm
  refine ⟨
    { toPart := R.symm
      isSmoothPart := ⟨hsm', hsm⟩
      preserves := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hsurj y hy
        exact (Y.rest_smooth x hx).2.1.of_comp_right
          ((X.orientation.preservesAt_id x).congr_of_eventuallyEq (hid x hx).symm)
          (hd _ hy) (hdr x hx)
      boundary_iff := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hsurj y hy
        rw [hinv x hx]
        exact ((Y.rest_smooth x hx).2.2).symm
      bulk := Y.bulkEquiv.symm
      bulk_injective := Y.bulkEquiv.symm.injective
      bulk_source := fun p => by
        obtain ⟨b, rfl⟩ := Y.bulkEquiv.surjective p
        rw [(Y.bulk_old b).1]
        exact hmem _ (hf.bulk_notMem b)
      bulk_pt := fun p => by
        obtain ⟨b, rfl⟩ := Y.bulkEquiv.surjective p
        rw [Equiv.symm_apply_apply, (Y.bulk_old b).1, hinv _ (hf.bulk_notMem b)]
      bulk_vec := fun p => by
        obtain ⟨b, rfl⟩ := Y.bulkEquiv.surjective p
        rw [Equiv.symm_apply_apply]
        exact hvec _ (hf.bulk_notMem b) (Y.bulk_old b).1 (Y.bulk_old b).2.1
      bulk_left := fun p => by
        obtain ⟨b, rfl⟩ := Y.bulkEquiv.surjective p
        rw [Equiv.symm_apply_apply]
        exact (Y.bulk_old b).2.2.1.symm
      bulk_right := fun p => by
        obtain ⟨b, rfl⟩ := Y.bulkEquiv.surjective p
        rw [Equiv.symm_apply_apply]
        exact (Y.bulk_old b).2.2.2.1.symm
      bulk_field := fun p => by
        obtain ⟨b, rfl⟩ := Y.bulkEquiv.surjective p
        rw [Equiv.symm_apply_apply]
        exact (Y.bulk_old b).2.2.2.2.symm
      bdry := e
      bdry_pt := fun b => by
        rw [he b, (Y.bdry_old _).1]
        exact (hinv _ (hf.bdry_notMem _)).symm
      bdry_vec := fun b => by
        rw [he b]
        exact hvec _ (hf.bdry_notMem _) (Y.bdry_old _).1 (Y.bdry_old _).2.1
      bdry_colour := fun b => ((congrArg Y.sheet.bdryColour (he b)).trans
        (Y.bdry_old _).2.2.1).symm
      bdry_source := fun b => ((congrArg Y.sheet.bdrySource (he b)).trans
        (Y.bdry_old _).2.2.2.1).symm
      bdry_target := fun b => ((congrArg Y.sheet.bdryTarget (he b)).trans
        (Y.bdry_old _).2.2.2.2.1).symm
      bdry_field := fun b => by
        rw [he b]
        exact (Y.bdry_old _).2.2.2.2.2.symm
      segment := fun y x hy h => by
        obtain ⟨x', hx', e'⟩ := hsurj y.1 hy
        rw [← e', hinv x' hx'] at h
        exact (Y.segment_old x y (h ▸ hx') (h ▸ e')).symm },
    (R.symm_source).trans (hRt.trans (Y.image_rest_eq hf)), R.symm_target.trans hRs, hinv,
    Y.bulkEquiv.symm_apply_apply⟩

end IntervalCut

end DefectTQFT.FRS

end
