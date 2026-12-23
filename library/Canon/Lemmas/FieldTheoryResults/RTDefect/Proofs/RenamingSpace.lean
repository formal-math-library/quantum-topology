/-
The manifold of a renaming cylinder as a product.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.FieldTheoryResults.RTDefect.PrismCollar
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.RealisedEquivalence

/-!
# The manifold of a renaming cylinder

A defect cobordism that renames the vertices of a surface has as manifold the product of the
surface with the interval, its two ends at heights zero and one and its strata those of the
projection.

## Main results

* `FieldTheoryResults.RTDefect.prismSpace_markedPoint_left`,
  `FieldTheoryResults.RTDefect.prismSpace_markedPoint_right`: the ends of a prism in the product.
* `FieldTheoryResults.RTDefect.exists_renaming_homeomorph`: the product of a renaming cylinder.
-/

open Set DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism DefectTQFT.RTDefect

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {D : DefectData.{u} 3}

/-- The lower end of a prism is at depth zero over its projection. -/
theorem prismSpace_markedPoint_left {M : StratifiedComplex D.Label 1} {f : ℕ → ℕ}
    (hf : Set.InjOn f M.vertices) (hfs : ∀ s ∈ M.faces, s.image f ∈ (prism M).faces)
    (hev : ∀ v ∈ M.vertices, f v = 3 * v) (z : M.Space) :
    prismSpace M (markedPoint hf hfs z) = (z, ⟨0, by norm_num⟩) := by
  classical
  have h := isProduct_prism (M := M) two_pos
  suffices h0 : (prismSpace M).symm (z, ⟨0, by norm_num⟩) = markedPoint hf hfs z by
    rw [← h0, Homeomorph.apply_symm_apply]
  have hz : evalAt (prism M) (prismPlace 0 2)
      ((prismSpace M).symm (z, ⟨0, by norm_num⟩)) = (z.1, (0 : ℝ)) := by
    have h' := (prismSpace M).apply_symm_apply (z, ⟨0, by norm_num⟩)
    exact Prod.ext (congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => p.1.1) h')
      (congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => (p.2 : ℝ)) h')
  refine Subtype.ext (funext fun p => ?_)
  rw [IsProduct.apply_of_snd_eq h.left_apply h.exists_left h.left_side _ (by rw [hz]) p, hz]
  exact Finset.sum_congr (Finset.filter_congr fun v hv => by
    rw [hev v (mem_vertexFinset.1 hv)]) fun _ _ => rfl

/-- The upper end of a prism is at depth two over its projection. -/
theorem prismSpace_markedPoint_right {M : StratifiedComplex D.Label 1} {f : ℕ → ℕ}
    (hf : Set.InjOn f M.vertices) (hfs : ∀ s ∈ M.faces, s.image f ∈ (prism M).faces)
    (hev : ∀ v ∈ M.vertices, f v = 3 * v + 2) (z : M.Space) :
    prismSpace M (markedPoint hf hfs z) = (z, ⟨2, by norm_num⟩) := by
  classical
  have h := isProduct_prism (M := M) two_pos
  suffices h0 : (prismSpace M).symm (z, ⟨2, by norm_num⟩) = markedPoint hf hfs z by
    rw [← h0, Homeomorph.apply_symm_apply]
  have hz : evalAt (prism M) (prismPlace 0 2)
      ((prismSpace M).symm (z, ⟨2, by norm_num⟩)) = (z.1, (2 : ℝ)) := by
    have h' := (prismSpace M).apply_symm_apply (z, ⟨2, by norm_num⟩)
    exact Prod.ext (congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => p.1.1) h')
      (congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => (p.2 : ℝ)) h')
  refine Subtype.ext (funext fun p => ?_)
  rw [IsProduct.apply_of_snd_eq h.right_apply h.exists_right h.right_side _ (by rw [hz]) p, hz]
  exact Finset.sum_congr (Finset.filter_congr fun v hv => by
    rw [hev v (mem_vertexFinset.1 hv)]) fun _ _ => rfl

variable {S S' : DefectSurface D} {X : DefectCobordism S S'} {f : ℕ → ℕ}

/-- **The manifold of a renaming cylinder is a product** of the surface with the interval: the
incoming end at height zero, a point of the outgoing end over the point it renames at height one,
the strata those of the projection. -/
theorem exists_renaming_homeomorph (hf : Set.InjOn f S.shape.complex.vertices)
    (hN : S'.shape.complex = S.shape.complex.map f) (hX : X.IsRenaming f) :
    ∃ φ : X.toExtendedBordismB.toBordismB.carrier ≃ₜ
        S.toExtendedSurface.surface.carrier × Icc (0 : ℝ) 1,
      (∀ p, φ (X.toExtendedBordismB.toBordismB.inEnd p) = (p, 0)) ∧
      (∀ (z : S.shape.complex.Space) (z' : S'.shape.complex.Space),
        z'.1 = markPoint f S.shape.complex.vertexFinset z.1 →
          φ (X.toExtendedBordismB.toBordismB.outEnd (surfaceSpace S' z')) =
            (surfaceSpace S z, 1)) ∧
      ∀ x, X.shape.complex.labelAt ((bordismSpace X).symm x) =
        S.shape.complex.labelAt ((surfaceSpace S).symm (φ x).1) := by
  classical
  obtain ⟨e, hi, ho⟩ : ∃ e : Iso X.shape.complex (prism S.shape.complex),
      e.Fixes S.shape.complex.faces X.shape.inMap (fun v => 3 * v) ∧
        e.Fixes S'.shape.complex.faces X.shape.outMap
          (fun v => 3 * Function.invFunOn f S.shape.complex.vertices v + 2) :=
    DefectBordism.equivalent_iff_isoRelEnds.1
      (show X.shape.Equivalent (DefectBordism.renumber f hf hN) from hX.2)
  let c : Icc (0 : ℝ) 2 ≃ₜ Icc (0 : ℝ) 1 :=
    { toFun := fun s => ⟨s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
      invFun := fun s => ⟨2 * s, by constructor <;> linarith [s.2.1, s.2.2]⟩
      left_inv := fun s => Subtype.ext (mul_div_cancel₀ (s : ℝ) two_ne_zero)
      right_inv := fun s => Subtype.ext (mul_div_cancel_left₀ (s : ℝ) two_ne_zero)
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.div_const 2) fun s => by
        constructor <;> linarith [s.2.1, s.2.2]
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.const_mul 2) fun s => by
        constructor <;> linarith [s.2.1, s.2.2] }
  have hRin : ∀ s ∈ S.shape.complex.faces,
      s.image (fun v => 3 * v) ∈ (prism S.shape.complex).faces :=
    fun _ hs => Prebordism.image_in_mem_faces (DefectBordism.renumber f hf hN).hasEnds hs
  have hRout : ∀ s ∈ S'.shape.complex.faces,
      s.image (fun v => 3 * Function.invFunOn f S.shape.complex.vertices v + 2) ∈
        (prism S.shape.complex).faces :=
    fun _ hs => Prebordism.image_out_mem_faces (DefectBordism.renumber f hf hN).hasEnds hs
  refine ⟨(bordismSpace X).symm.trans (e.toHomeomorph.trans
    ((prismSpace S.shape.complex).trans ((surfaceSpace S).prodCongr c))), fun p => ?_,
      fun z z' hz => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := (surfaceSpace S).surjective p
    rw [← bordismSpace_inPoint]
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    have h1 : e.toHomeomorph (inPoint X z) =
        markedPoint (DefectBordism.renumber f hf hN).injOn_in hRin z :=
      iso_markedPoint e hi _ _ _ _ z
    rw [h1, show prismSpace S.shape.complex
      (markedPoint (DefectBordism.renumber f hf hN).injOn_in hRin z) = _ from
        prismSpace_markedPoint_left _ _ (fun _ _ => rfl) z]
    exact Prod.ext rfl (Subtype.ext (by simp [c]))
  · rw [← bordismSpace_outPoint]
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    have h1 : e.toHomeomorph (outPoint X z') =
        markedPoint (DefectBordism.renumber f hf hN).injOn_out hRout z' :=
      iso_markedPoint e ho _ _ _ _ z'
    have hmaps : ∀ v ∈ S.shape.complex.vertices, f v ∈ S'.shape.complex.vertices := fun v hv => by
      rw [hN, StratifiedComplex.vertices_map hf]
      exact mem_image_of_mem f hv
    have hjf : ∀ s ∈ S.shape.complex.faces,
        s.image f ∈ S'.shape.complex.faces := fun s hs => by
      rw [hN]
      exact (mem_faces_map hf).2 ⟨s, hs, rfl⟩
    have hinj : Set.InjOn ((fun v => 3 * Function.invFunOn f S.shape.complex.vertices v + 2) ∘ f)
        S.shape.complex.vertices :=
      (DefectBordism.renumber f hf hN).injOn_out.comp hf hmaps
    have hfs : ∀ s ∈ S.shape.complex.faces,
        s.image ((fun v => 3 * Function.invFunOn f S.shape.complex.vertices v + 2) ∘ f) ∈
          (prism S.shape.complex).faces := fun s hs => by
      rw [← Finset.image_image]
      exact hRout _ (hjf s hs)
    have h2 : markedPoint (DefectBordism.renumber f hf hN).injOn_out hRout z' =
        markedPoint hinj hfs z := Subtype.ext (by
      show markPoint _ S'.shape.complex.vertexFinset z'.1 = _
      rw [hz]
      exact markPoint_markPoint fun v hv _ =>
        mem_vertexFinset.2 (hmaps v (mem_vertexFinset.1 hv)))
    rw [h1, h2, show prismSpace S.shape.complex (markedPoint hinj hfs z) = _ from
      prismSpace_markedPoint_right _ _ (fun v hv => by
        show 3 * Function.invFunOn f S.shape.complex.vertices (f v) + 2 = _
        rw [hf.leftInvOn_invFunOn hv]) z]
    exact Prod.ext rfl (Subtype.ext (by simp [c]))
  · rw [← e.labelAt_eq, Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply]
    set q := e.toHomeomorph ((bordismSpace X).symm x)
    obtain ⟨w, hw⟩ : ∃ w, (prismSpace S.shape.complex).symm w = q :=
      ⟨_, Homeomorph.symm_apply_apply _ q⟩
    show (prism S.shape.complex).labelAt q = _
    rw [← hw, labelAt_prismSpace_symm, Homeomorph.apply_symm_apply]
    exact congrArg _ ((surfaceSpace S).symm_apply_apply w.1).symm

end FieldTheoryResults.RTDefect

end
