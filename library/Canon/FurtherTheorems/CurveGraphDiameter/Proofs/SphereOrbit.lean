/-
The essential curves of a sphere with four marked points under the marked diffeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.ForgetPuncture
import Canon.Lemmas.Checks.Surface.EssentialCurve
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.EssentialCurves

/-!
# Essential curves of a sphere with four marked points

The diffeomorphisms of a surface that keep the marked points act on the curve classes of the
punctured surface, isotopic ones in the same way.  On a sphere with four marked points there is one
orbit.

## Main definition

* `FurtherTheorems.CurveGraphDiameter.off o P`: the restriction to the punctured surface.

## Main results

* `FurtherTheorems.CurveGraphDiameter.map_off_eq`: isotopic diffeomorphisms act in the same way.
* `FurtherTheorems.CurveGraphDiameter.exists_map_off_eq`: the action is transitive.
-/

open Function Set Surface Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {o : Manifold.Orientation (𝓡 2) M} {P : Set M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- A simple closed curve off finitely many marked points is essential in the punctured surface
exactly when it is a system of essential curves. -/
theorem isEssentialCurve_preimage_iff [T2Space M] (hP : P.Finite) {C : Set M}
    (hC : IsSimpleClosedCurve C) (hCP : C ⊆ Pᶜ) :
    IsEssentialCurve (Subtype.val ⁻¹' C : Set ↥Pᶜ) ↔ IsEssentialCurveSystem (𝓡 2) P C := by
  have hint : Pᶜ = (𝓡 2).interior M \ P := by
    rw [ModelWithCorners.interior_eq_univ, compl_eq_univ_sdiff]
  have hU : IsOpen Pᶜ := hP.isClosed.isOpen_compl
  generalize Pᶜ = U at hint hU hCP
  subst hint
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := isEssentialCurveSystem_iUnion (I := 𝓡 2) (P := P) one_ne_zero (fun _ => C) (fun _ =>
      ⟨h.1, fun h' => h.2.1 (h'.boundsDisk_of_hasPlaneCharts
        (Checks.EssentialCurve.hasPlaneCharts_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal)),
        h.2.2⟩) (fun _ => hCP) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    rwa [iUnion_const] at this
  · obtain ⟨h1, h2⟩ := h.essential_of_isSimpleClosedCurve hC
    exact ⟨(EssentialCurve.isSimpleClosedCurve_image_val_iff _).1
      ((EssentialCurve.image_val_preimage hCP).symm ▸ hC), fun h => h1 h.isContractibleCurve, h2⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] in
/-- A homeomorphism that keeps the marked points keeps the others. -/
theorem mem_compl_iff_apply {f : M ≃ₜ M} (h : f '' P = P) (x : M) : x ∈ Pᶜ ↔ f x ∈ Pᶜ := by
  rw [mem_compl_iff, mem_compl_iff, not_iff_not]
  conv_rhs => rw [← h]
  exact f.injective.mem_set_image.symm

/-- The restriction of the marked diffeomorphisms to the punctured surface. -/
def off (o : Manifold.Orientation (𝓡 2) M) (P : Set M) : diffeoGroup o P →* (↥Pᶜ ≃ₜ ↥Pᶜ) where
  toFun f := (f : M ≃ₜ M).subtype (mem_compl_iff_apply f.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The restriction carries the curves off the marked points as the diffeomorphism does. -/
theorem off_image_preimage (f : diffeoGroup o P) {C D : Set M} (hC : C ⊆ Pᶜ) (hD : D ⊆ Pᶜ)
    (h : (f : M ≃ₜ M) '' C = D) :
    off o P f '' (Subtype.val ⁻¹' C) = Subtype.val ⁻¹' D := by
  refine Subtype.val_injective.image_injective ?_
  rw [EssentialCurve.image_val_preimage hD, ← h]
  nth_rw 2 [← EssentialCurve.image_val_preimage hC]
  rw [image_image, image_image]
  rfl

/-- Isotopic diffeomorphisms carry a curve class to the same class. -/
theorem map_off_eq {f g : diffeoGroup o P}
    (h : (QuotientGroup.mk f : Mod o P) = QuotientGroup.mk g) (a : EssentialCurveClass ↥Pᶜ) :
    EssentialCurveClass.map (off o P f) a = EssentialCurveClass.map (off o P g) a := by
  obtain ⟨F, hF, hFs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 h
  obtain ⟨C, hC⟩ := a.exists_mk
  have h0' : off o P ⟨F 0, hF 0⟩ = off o P f := congrArg _ (Subtype.ext h0)
  have h1' : off o P ⟨F 1, hF 1⟩ = off o P g := congrArg _ (Subtype.ext h1)
  have hG := isotopicB_image_of_family (X := ↥Pᶜ)
    (G := fun t => (off o P f).symm.trans (off o P ⟨F t, hF t⟩))
    (Continuous.subtype_mk (hFs.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
        ((off o P f).symm.continuous.comp continuous_snd)))) _)
    (by rw [Icc.coe_zero, h0', Homeomorph.symm_trans_self]) (off o P f '' C)
  rw [Icc.coe_one, h1', ← image_comp, show ⇑((off o P f).symm.trans (off o P g)) ∘ off o P f =
    off o P g from funext fun x => congrArg (off o P g) ((off o P f).symm_apply_apply x)] at hG
  exact EssentialCurveClass.eq_of_mem (EssentialCurveClass.mem_of_isotopicB
    (EssentialCurveClass.mem_map hC) (hC.1.image _) hG) (EssentialCurveClass.mem_map hC)

/-- Every curve class of the punctured surface has a member that is smooth on the surface. -/
theorem exists_smooth_mem [T2Space M] [CompactSpace M] (hP : P.Finite)
    (a : EssentialCurveClass ↥Pᶜ) :
    ∃ c : Canon.SimpleClosedCurve (𝓡 2) M, c.range ⊆ Pᶜ ∧ (Subtype.val ⁻¹' c.range) ∈ a := by
  obtain ⟨C, hC⟩ := a.exists_mk
  obtain ⟨c, F, hF, hF0, hfix, h1⟩ := exists_isotopy_image_eq_smooth hP.isClosed
    (hC.1.1.image IsEmbedding.subtypeVal) (disjoint_left.2 fun x ⟨y, _, h⟩ => h ▸ y.2)
  have hFP : ∀ t, F t '' P = P := fun t => by rw [image_congr (hfix t), image_id']
  have hG := isotopicB_image_of_family (X := ↥Pᶜ)
    (G := fun t => (F t).subtype (mem_compl_iff_apply (hFP t)))
    (Continuous.subtype_mk (hF.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _)
    (Homeomorph.ext fun x => Subtype.ext (DFunLike.congr_fun hF0 _)) C
  have h2 : Subtype.val '' ((F 1).subtype (mem_compl_iff_apply (hFP 1)) '' C) = c.range := by
    rw [← h1, image_image, image_image]
    rfl
  refine ⟨c, h2 ▸ image_subset_iff.2 fun x _ => x.2, ?_⟩
  rw [← h2, preimage_image_eq _ Subtype.val_injective]
  exact EssentialCurveClass.mem_of_isotopicB hC (hC.1.image _) hG

/-- On a sphere with four marked points every curve class is carried to every other. -/
theorem exists_map_off_eq [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 2) M)
    (hM : IsOfType M 0 0 0) {P : Finset M} (hP : P.card = 4)
    (a b : EssentialCurveClass ↥(P : Set M)ᶜ) :
    ∃ f : diffeoGroup o (P : Set M), EssentialCurveClass.map (off o P f) a = b := by
  obtain ⟨x, hx, hxa⟩ := exists_smooth_mem P.finite_toSet a
  obtain ⟨y, hy, hyb⟩ := exists_smooth_mem P.finite_toSet b
  have hsys : ∀ {c : Canon.SimpleClosedCurve (𝓡 2) M} {a : EssentialCurveClass ↥(P : Set M)ᶜ},
      c.range ⊆ (P : Set M)ᶜ → Subtype.val ⁻¹' c.range ∈ a →
        IsEssentialCurveSystem (𝓡 2) (P : Set M) c.range := fun {c a} hc ha =>
    (isEssentialCurve_preimage_iff P.finite_toSet
      (EssentialCurve.image_val_preimage hc ▸ ha.1.1.image IsEmbedding.subtypeVal) hc).1 ha.1
  obtain ⟨D, hD⟩ := Checks.SphereFour.exists_image_range_eq o hM.isSurfaceOfType hP
    (hsys hx hxa) (hsys hy hyb)
  refine ⟨D, EssentialCurveClass.eq_of_mem (EssentialCurveClass.mem_map hxa) ?_⟩
  rwa [off_image_preimage D hx hy hD]

end FurtherTheorems.CurveGraphDiameter
