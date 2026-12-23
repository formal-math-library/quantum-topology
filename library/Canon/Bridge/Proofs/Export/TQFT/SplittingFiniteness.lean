/-
The space of a Heegaard splitting is finite at every root of unity with `A⁴ ≠ 1`.
-/
import Canon.Bridge.Proofs.Export.TQFT.EmbeddingNullIdeal
import Canon.Bridge.Proofs.BHMV.SplittingSpace
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Lemmas.Skein.ClopenParts
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Finiteness of the spaces of Heegaard splittings

The interior of the first handlebody of a splitting is a thickened planar region, and it lifts to
space together with the second one.  So the skeins of the region that vanish under every
embedding pair to zero with the second handlebody, and the space of the splitting is an image of
a finite quotient, over any field, at every root of unity with `A⁴ ≠ 1`.

## Main results

* `Export.finite_bhmvSpace`: the space of a splitting is finite.
* `Export.finite_piTensorProduct_bhmvSpace`: so is that of a family of splittings.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Export

open Canon Canon.BHMVPlanar Skein.OtherBridge
open Canon.Skein.Torus (planeManifoldOrientation)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : WRT.HeegaardSplitting oF g) {R : Type*} [CommRing R] {A : Rˣ}

/-- A chart carries the union of two lifted links to the union of the links. -/
theorem chart_map_union {M M₁ M₂ S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁] [TopologicalSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] [IsManifold (𝓡 3) ∞ M₂] [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [IsManifold (𝓡 3) ∞ S]
    {f : M → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
    (hfm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    {f₂ : M₂ → EuclideanSpace ℝ (Fin 3)} (hf₂ : ContMDiff (𝓡 3) (𝓡 3) ∞ f₂)
    (hfi₂ : Injective f₂) (hfm₂ : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f₂ x))
    {σ : EuclideanSpace ℝ (Fin 3) → S} (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ) (hσi : Injective σ)
    (hσm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) σ x))
    {j : M₁ → S} {e : M → M₁} (hje : ContMDiff (𝓡 3) (𝓡 3) ∞ (j ∘ e))
    (hjei : Injective (j ∘ e)) (hjem : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (j ∘ e) x))
    (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e) (hei : Injective e)
    (hem : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) e x))
    (hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j) (hji : Injective j)
    (hjm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) j x))
    {j₂ : M₂ → S} (hj₂ : ContMDiff (𝓡 3) (𝓡 3) ∞ j₂) (hji₂ : Injective j₂)
    (hjm₂ : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) j₂ x))
    (h₁ : σ ∘ f = j ∘ e) (h₂ : σ ∘ f₂ = j₂) (L : Canon.FramedLink (𝓡 3) M)
    (K : Canon.FramedLink (𝓡 3) M₂)
    (hd : Disjoint (L.map hf hfi hfm).image (K.map hf₂ hfi₂ hfm₂).image)
    (hh : Disjoint ((L.map hes hei hem).map hj hji hjm).image (K.map hj₂ hji₂ hjm₂).image) :
    ((L.map hes hei hem).map hj hji hjm).union (K.map hj₂ hji₂ hjm₂) hh =
      ((L.map hf hfi hfm).union (K.map hf₂ hfi₂ hfm₂) hd).map hσ hσi hσm := by
  have hdm : Disjoint ((L.map hf hfi hfm).map hσ hσi hσm).image
      ((K.map hf₂ hfi₂ hfm₂).map hσ hσi hσm).image := by
    rw [Canon.FramedLink.image_map, Canon.FramedLink.image_map (L := K.map hf₂ hfi₂ hfm₂)]
    exact disjoint_image_of_injective hσi hd
  rw [Canon.FramedLink.map_union_eq _ _ _ hσ hσi hσm hdm]
  refine Canon.FramedLink.union_congr ?_ ?_ _ _
  · rw [Canon.FramedLink.map_map (hgf := hσ.comp hf) (hgfinj := hσi.comp hfi)
        (hgfimm := injective_mfderiv_comp hσ hf hσm hfm),
      Canon.FramedLink.map_map (hgf := hje) (hgfinj := hjei) (hgfimm := hjem)]
    exact Canon.FramedLink.map_congr _ h₁.symm
  · rw [Canon.FramedLink.map_map (hgf := hσ.comp hf₂) (hgfinj := hσi.comp hfi₂)
        (hgfimm := injective_mfderiv_comp hσ hf₂ hσm hfm₂)]
    exact Canon.FramedLink.map_congr _ h₂.symm

/-- The pairing of the thickenings of links of the two sides is the thickening of their union,
over any ring. -/
theorem hopfPairing_thicken
    (ΦL : Canon.SkeinModule s.lowerOrientation.toOther R A →ₗ[R]
      Skein.SkeinModule s.lowerOrientation R A)
    (hΦL : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      ΦL (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk s.lowerOrientation R A V)
    (ΦS : Canon.SkeinModule s.orientation.toOther R A →ₗ[R]
      Skein.SkeinModule s.orientation R A)
    (hΦS : ∀ L V,
      linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) SphereThree) V →
      ΦS (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk s.orientation R A V)
    (L : Canon.FramedLink (𝓡 3) s.lower) (K : Canon.FramedLink (𝓡 3) s.upper)
    (U : Skein.FramedLink (𝓡 3) s.upper)
    (hK : linkClass K = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.upper) U)
    (h : Disjoint (L.map contMDiff_subtype_val Subtype.val_injective
        s.isOrientationPreserving_val_lower.injective_mfderiv).image
      (K.map contMDiff_subtype_val Subtype.val_injective
        s.isOrientationPreserving_val_upper.injective_mfderiv).image) :
    WRT.BHMVSpace.hopfPairing s R A (ΦL (Canon.SkeinModule.mk _ R A L))
        (Skein.SkeinModule.mk s.upperOrientation R A U) =
      ΦS (Canon.SkeinModule.mk _ R A ((L.map contMDiff_subtype_val Subtype.val_injective
        s.isOrientationPreserving_val_lower.injective_mfderiv).union
          (K.map contMDiff_subtype_val Subtype.val_injective
            s.isOrientationPreserving_val_upper.injective_mfderiv) h)) := by
  have hdis : Disjoint (range (Subtype.val : s.lower → SphereThree))
      ((Subtype.val : s.upper → SphereThree) '' univ) := by
    rw [image_univ, Subtype.range_coe, Subtype.range_coe]
    exact s.isSplittingCollar.disjoint
  obtain ⟨V, U', W, hV, hU', -, hW, hWc⟩ := exists_thickenings_union contMDiff_subtype_val
    Subtype.val_injective s.isOrientationPreserving_val_lower contMDiff_subtype_val
    Subtype.val_injective s.isOrientationPreserving_val_upper L K isOpen_univ (subset_univ _) hdis h
  rw [hΦL _ V hV, Skein.SkeinModule.mk_eq_of_isotopic _ _ _ (Quotient.exact (hK.symm.trans hU')),
    s.isUnionPairing_hopfPairing R A V U' W hW, hΦS _ W hWc]

/-- A skein of a thickened planar region that vanishes under every embedding in space pairs to
zero with the second handlebody, wherever the region is embedded in the first. -/
theorem hopfPairing_map_eq_zero
    (ΦL : Canon.SkeinModule s.lowerOrientation.toOther R A →ₗ[R]
      Skein.SkeinModule s.lowerOrientation R A)
    (hΦL : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      ΦL (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk s.lowerOrientation R A V)
    (ΦS : Canon.SkeinModule s.orientation.toOther R A →ₗ[R]
      Skein.SkeinModule s.orientation R A)
    (hΦS : ∀ L V,
      linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) SphereThree) V →
      ΦS (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk s.orientation R A V)
    {n : ℕ} {e : standardHandlebodyUnion [n] → s.lower} (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (hei : Injective e)
    (he : IsOrientationPreserving (standardHandlebodyOrientation [n])
      s.lowerOrientation.toOther e)
    {x : Canon.SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion n)) R A}
    (hx : x ∈ embeddingNullModule (planeManifoldOrientation.restrict (planarRegion n)) R A) :
    WRT.BHMVSpace.hopfPairing s R A
      (ΦL (Canon.SkeinModule.map R A hes hei he (regionSkein n R A x))) = 0 := by
  obtain ⟨a⟩ := s.nonempty_surface
  set q := s.bicollar (a, 0) with hq
  have hqlow : ∀ y : s.lower, (y : SphereThree) ≠ q := fun y h =>
    lt_irrefl (0 : ℝ) ((s.isSplittingCollar.mem_left_iff a 0).1 (show q ∈ s.lower from h ▸ y.2))
  have hqup : ∀ y : s.upper, (y : SphereThree) ≠ q := fun y h =>
    lt_irrefl (0 : ℝ) ((s.isSplittingCollar.mem_right_iff a 0).1 (show q ∈ s.upper from h ▸ y.2))
  obtain ⟨σ, hσ, hσi, hσr, hσo⟩ := exists_chart_compl_singleton s.orientation.toOther q
  have hLe : IsOrientationPreserving (standardHandlebodyOrientation [n]) s.orientation.toOther
      (Subtype.val ∘ e) :=
    s.isOrientationPreserving_val_lower.comp he
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) (hes.mdifferentiable (by simp))
  obtain ⟨f, hf, hfi, hfo, hσf⟩ := exists_lift_chart hσ hσi hσo (contMDiff_subtype_val.comp hes)
    (Subtype.val_injective.comp hei) hLe (by
      rw [hσr]; rintro _ ⟨u, rfl⟩; exact hqlow (e u))
  obtain ⟨f₂, hf₂, hfi₂, hfo₂, hσf₂⟩ := exists_lift_chart hσ hσi hσo contMDiff_subtype_val
    Subtype.val_injective s.isOrientationPreserving_val_upper (by
      rw [hσr]; rintro _ ⟨u, rfl⟩; exact hqup u)
  refine Skein.SkeinModule.hom_ext s.upperOrientation R A fun U => ?_
  rw [LinearMap.zero_apply]
  obtain ⟨K, hK⟩ :=
    exists_linkClass_eq (Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.upper) U)
  have hd : ∀ (u : s.lower) (v : s.upper), (u : SphereThree) ≠ v := fun u v h =>
    Set.disjoint_left.1 s.isSplittingCollar.disjoint u.2 (h ▸ v.2)
  have hK₂ : Disjoint (K.map hf₂ hfi₂ hfo₂.injective_mfderiv).image (range f) := by
    rw [Canon.FramedLink.image_map, Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨v, hv⟩
    exact hd (e v) u
      ((congrFun hσf v).symm.trans ((congrArg σ hv).trans (congrFun hσf₂ u)))
  have hzero : Canon.SkeinModule.unionMap R A hf hfi hfo (K.map hf₂ hfi₂ hfo₂.injective_mfderiv)
      hK₂ (regionSkein n R A x) = 0 := by
    unfold regionSkein
    exact (Canon.SkeinModule.unionMap_map ..).trans (mem_embeddingNullModule.1 hx _ _ _ _ _)
  refine (LinearMap.congr_fun (Canon.SkeinModule.hom_ext
    (g := ((WRT.BHMVSpace.hopfPairing s R A).flip
      (Skein.SkeinModule.mk s.upperOrientation R A U)).comp
      (ΦL.comp (Canon.SkeinModule.map R A hes hei he)))
    (h := ΦS.comp ((Canon.SkeinModule.map R A hσ.contMDiff hσi hσo).comp
      (Canon.SkeinModule.unionMap R A hf hfi hfo (K.map hf₂ hfi₂ hfo₂.injective_mfderiv) hK₂)))
    fun L => ?_) (regionSkein n R A x)).trans ?_
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply, Canon.SkeinModule.map_mk,
      Canon.SkeinModule.unionMap_mk]
    let L' := L.map hes hei he.injective_mfderiv
    have hh : Disjoint (L'.map contMDiff_subtype_val
        Subtype.val_injective s.isOrientationPreserving_val_lower.injective_mfderiv).image
        (K.map contMDiff_subtype_val Subtype.val_injective
          s.isOrientationPreserving_val_upper.injective_mfderiv).image := by
      simp only [L', Canon.FramedLink.image_map]
      rw [Set.disjoint_left]
      rintro _ ⟨u, -, rfl⟩ ⟨v, -, hv⟩
      exact hd u v hv.symm
    rw [hopfPairing_thicken s ΦL hΦL ΦS hΦS L' K U hK hh]
    exact congrArg ΦS (congrArg _ (chart_map_union hf hfi hfo.injective_mfderiv hf₂ hfi₂
      hfo₂.injective_mfderiv hσ.contMDiff hσi hσo.injective_mfderiv
      (contMDiff_subtype_val.comp hes) (Subtype.val_injective.comp hei) hLe.injective_mfderiv
      hes hei he.injective_mfderiv contMDiff_subtype_val Subtype.val_injective
      s.isOrientationPreserving_val_lower.injective_mfderiv contMDiff_subtype_val
      Subtype.val_injective s.isOrientationPreserving_val_upper.injective_mfderiv
      hσf hσf₂ L K _ hh))
  · simp only [LinearMap.comp_apply, hzero, map_zero]

include s in
/-- The space of a Heegaard splitting is a finite module if `A² - A⁻²` and `r` are regular and
`A` is a `4r`-th root of unity. -/
theorem finite_bhmvSpace_of_regular [Nontrivial R] [CompactSpace F] [T2Space F]
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0) :
    Module.Finite R (WRT.BHMVSpace s R A) := by
  obtain ⟨ΦL, hΦLs, hΦL⟩ := exists_hom_of_triple s.lowerOrientation R A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨ΦS, -, hΦS⟩ := exists_hom_of_triple s.orientation R A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨e, he⟩ := s.exists_sideDiffeomorph
  let P := planeManifoldOrientation.restrict (planarRegion g)
  let m : Canon.SkeinAlgebra P R A →ₗ[R] WRT.BHMVSpace s R A :=
    (WRT.BHMVSpace.mk s R A).comp
      (ΦL.comp ((Canon.SkeinModule.map R A e.contMDiff e.injective he).comp (regionSkein g R A)))
  have hker : (embeddingNullIdeal P R A).restrictScalars R ≤ LinearMap.ker m := fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).2
      (hopfPairing_map_eq_zero s ΦL hΦL ΦS hΦS e.contMDiff e.injective he hx)
  let f := (Submodule.liftQ ((embeddingNullIdeal P R A).restrictScalars R) m hker).comp
    (Submodule.Quotient.restrictScalarsEquiv R (embeddingNullIdeal P R A)).symm.toLinearMap
  have := finite_quotient_embeddingNullIdeal (A := A) hreg hr hA hrr g
  refine Module.Finite.of_surjective f fun y => ?_
  suffices h : ∃ x, m x = y by
    obtain ⟨x, rfl⟩ := h
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (WRT.BHMVSpace.kernel s R A) y
  obtain ⟨v, rfl⟩ := hΦLs u
  induction v using Canon.SkeinModule.induction_on with
  | h0 => exact ⟨0, by rw [map_zero, map_zero, map_zero]; rfl⟩
  | hadd a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨z, hz⟩ := hb
    exact ⟨x + z, by rw [map_add, hx, hz, map_add, map_add]; rfl⟩
  | hmk c K =>
    have himm : ∀ y : standardHandlebodyUnion [g], Injective
        (mfderiv (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (thickenedRegionInv g) y) := fun y => by
      refine Injective.of_comp (f := mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3)
        (thickenedRegionMap g) (thickenedRegionInv g y)) ?_
      have h := mfderiv_comp y ((contMDiff_thickenedRegionMap g).mdifferentiableAt (by simp))
        ((contMDiff_thickenedRegionInv g).mdifferentiableAt (by simp))
      rw [(rightInverse_thickenedRegionInv g).comp_eq_id, mfderiv_id] at h
      intro a b e
      exact (DFunLike.congr_fun h a).trans (e.trans (DFunLike.congr_fun h b).symm)
    have hd : ∀ v, MDifferentiableAt (𝓡 3) (𝓡 3) e v :=
      fun v => e.contMDiff.mdifferentiableAt (by simp)
    let K' := (K.map e.symm.contMDiff e.symm.injective
      he.symm_diffeomorph.injective_mfderiv).map (contMDiff_thickenedRegionInv g)
      (rightInverse_thickenedRegionInv g).injective himm
    refine ⟨c • Canon.SkeinAlgebra.mk P R A K', ?_⟩
    rw [map_smul, map_smul, map_smul]
    refine congrArg (c • ·) ?_
    show (WRT.BHMVSpace.mk s R A) (ΦL (Canon.SkeinModule.map R A e.contMDiff e.injective he
      (regionSkein g R A (Canon.SkeinAlgebra.mk P R A K')))) = _
    rw [regionSkein_mk, Canon.SkeinModule.map_mk]
    refine congrArg _ (congrArg ΦL (Canon.SkeinModule.mk_eq_mk_of_isIsotopic
      (Canon.FramedLink.isIsotopic_of_support_eq ?_)))
    simp only [K', Canon.FramedLink.support_map, image_image]
    refine (image_congr fun v _ => ?_).trans (image_id _)
    rw [← tangentMap_comp_at _ ((contMDiff_thickenedRegionMap g).mdifferentiableAt (by simp))
      ((contMDiff_thickenedRegionInv g).mdifferentiableAt (by simp)),
      (rightInverse_thickenedRegionInv g).comp_eq_id, tangentMap_id]
    simp only [id]
    rw [← tangentMap_comp_at _ (hd _) (e.symm.contMDiff.mdifferentiableAt (by simp)),
      show (e : standardHandlebodyUnion [g] → s.lower) ∘ e.symm = id from
        funext e.apply_symm_apply, tangentMap_id]
    rfl

omit [CommRing R] in
/-- Over a field, the space of every Heegaard splitting is finite at every root of unity with
`A⁴ ≠ 1`. -/
theorem finite_bhmvSpace {k : Type*} [Field k] {A : kˣ} (hA : IsOfFinOrder A) (hA4 : A ^ 4 ≠ 1)
    [CompactSpace F] [T2Space F] : Module.Finite k (WRT.BHMVSpace s k A) := by
  have hreg : ∀ x : k,
      (((A ^ (2 : ℤ) : kˣ) : k) - ((A ^ (-2 : ℤ) : kˣ) : k)) * x = 0 → x = 0 := fun x hx =>
    (mul_eq_zero.1 hx).resolve_left fun h => hA4 (by
      have h2 : A ^ (2 : ℤ) = A ^ (-2 : ℤ) := Units.ext (sub_eq_zero.1 h)
      calc A ^ 4 = A ^ (2 : ℤ) * A ^ (2 : ℤ) := by rw [← zpow_add]; rfl
        _ = 1 := by nth_rw 2 [h2]; rw [← zpow_add, add_neg_cancel, zpow_zero])
  have : NeZero (orderOf (A ^ 4)) := ⟨(hA.pow.orderOf_pos).ne'⟩
  have hroot : IsPrimitiveRoot ((A ^ 4 : kˣ) : k) (orderOf (A ^ 4)) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf (A ^ 4))
  exact finite_bhmvSpace_of_regular s hreg hA.pow.orderOf_pos
    (by rw [pow_mul, pow_orderOf_eq_one])
    fun x hx => (mul_eq_zero.1 hx).resolve_left hroot.neZero'.out

omit [CommRing R] in
/-- Over a field, the tensor product of the spaces of finitely many splittings is finite. -/
theorem finite_piTensorProduct_bhmvSpace {k : Type*} [Field k] {A : kˣ} (hA : IsOfFinOrder A)
    (hA4 : A ^ 4 ≠ 1) [CompactSpace F] [T2Space F] {ι : Type*} [Finite ι]
    {U : ι → TopologicalSpace.Opens F} {oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)} {g : ι → ℕ}
    (hU : ∀ x : F, ∃! i, x ∈ U i) (s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)) :
    Module.Finite k (⨂[k] i, WRT.BHMVSpace (s i) k A) := by
  have : ∀ i, CompactSpace (U i) := fun i => isCompact_iff_compactSpace.1
    (Skein.isClopen_of_partition hU i).isClosed.isCompact
  have : ∀ i, Module.Finite k (WRT.BHMVSpace (s i) k A) := fun i =>
    finite_bhmvSpace (s i) hA hA4
  infer_instance

end Export

end
