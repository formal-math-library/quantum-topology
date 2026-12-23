/-
Skeins of a thickened surface that vanish under every embedding in space.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourNullSkein
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StateSpaceFinite

/-!
# Skeins that vanish under every embedding in space

A skein of a thickened surface that, under each orientation-preserving embedding in space, pairs
to zero with each link outside the image, still does so after multiplication on either side, as
the other factor only adds to the link outside.  At a root of unity with `A⁴ ≠ 1` the colour
`r - 1` on a curve is such a skein, so modulo these skeins the algebra of a planar region is a
finite module.

## Main definitions

* `Export.embeddingNullIdeal`: the two-sided ideal.

## Main results

* `Export.finite_quotient_embeddingNullIdeal`: the quotient for a planar region is finite.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Export

open Canon Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

/-- A link of a stack with a further link outside, seen as the upper link with a larger link
outside. -/
theorem unionMap_stack_upper {f : F × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving (thickeningOrientation o) (standardOrientation 3) f)
    (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hK : Disjoint K.image (range f))
    (M : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (x : Canon.SkeinAlgebra o R A)
    (hx : ∀ {f' : F × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
      (hf' : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f') (hinj' : Injective f')
      (ho' : IsOrientationPreserving (thickeningOrientation o) (standardOrientation 3) f')
      (K' : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hK' : Disjoint K'.image (range f')),
      Canon.SkeinModule.unionMap R A hf' hinj' ho' K' hK' x = 0) :
    Canon.SkeinModule.unionMap R A hf hinj ho K hK (x * Canon.SkeinAlgebra.mk o R A M) = 0 ∧
      Canon.SkeinModule.unionMap R A hf hinj ho K hK (Canon.SkeinAlgebra.mk o R A M * x) = 0 := by
  have hd := hf.mdifferentiable (n := ∞) (by simp)
  have hu := ho.comp (isOrientationPreserving_raise o) hd
    ((contMDiff_raise (I := I) (F := F)).mdifferentiable (by simp))
  have hl := ho.comp (isOrientationPreserving_lower o) hd
    ((contMDiff_lower (I := I) (F := F)).mdifferentiable (by simp))
  have hru : range (f ∘ raise) ⊆ range f := range_comp_subset_range _ _
  have hrl : range (f ∘ lower) ⊆ range f := range_comp_subset_range _ _
  have hdis : Disjoint (range (f ∘ raise)) (range (f ∘ lower)) := by
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hinj).2 disjoint_range_raise_lower
  let Mu := M.map (hf.comp contMDiff_raise) (hinj.comp raise_injective) hu.injective_mfderiv
  let Ml := M.map (hf.comp contMDiff_lower) (hinj.comp lower_injective) hl.injective_mfderiv
  have hMu : Mu.image ⊆ range (f ∘ raise) := by
    rw [Canon.FramedLink.image_map]; exact image_subset_range _ _
  have hMl : Ml.image ⊆ range (f ∘ lower) := by
    rw [Canon.FramedLink.image_map]; exact image_subset_range _ _
  have dl : Disjoint Ml.image K.image := hK.symm.mono_left (hMl.trans hrl)
  have du : Disjoint Mu.image K.image := hK.symm.mono_left (hMu.trans hru)
  have hKu : Disjoint (Ml.union K dl).image (range (f ∘ raise)) := by
    rw [Canon.FramedLink.image_union]
    exact Disjoint.union_left (hdis.symm.mono_left hMl) (hK.mono_right hru)
  have hKl : Disjoint (Mu.union K du).image (range (f ∘ lower)) := by
    rw [Canon.FramedLink.image_union]
    exact Disjoint.union_left (hdis.mono_left hMu) (hK.mono_right hrl)
  constructor
  · refine Eq.trans ?_ (hx (hf.comp contMDiff_raise) (hinj.comp raise_injective) hu
      (Ml.union K dl) hKu)
    refine LinearMap.congr_fun
      (f := (Canon.SkeinModule.unionMap R A hf hinj ho K hK).comp
        ((Canon.SkeinAlgebra.mulHom o R A).flip (Canon.SkeinAlgebra.mk o R A M)))
      (g := Canon.SkeinModule.unionMap R A (hf.comp contMDiff_raise)
        (hinj.comp raise_injective) hu (Ml.union K dl) hKu)
      (Canon.SkeinModule.hom_ext fun L => ?_) x
    show Canon.SkeinModule.unionMap R A hf hinj ho K hK
      (Canon.SkeinAlgebra.mulHom o R A (Canon.SkeinAlgebra.mk o R A L)
        (Canon.SkeinAlgebra.mk o R A M)) = _
    rw [Canon.SkeinAlgebra.mulHom_mk]
    refine (Canon.SkeinModule.unionMap_mk ..).trans (Eq.trans ?_
      (Canon.SkeinModule.unionMap_mk ..).symm)
    refine Canon.SkeinModule.mk_eq_mk_of_isIsotopic
      (Canon.FramedLink.isIsotopic_of_support_eq ?_)
    simp only [Canon.FramedLink.support_union, Canon.FramedLink.support_map,
      Canon.FramedLink.stack, image_union, image_image, Ml, union_assoc]
    simp only [← tangentMap_comp_at _ (hd _)
      ((contMDiff_raise (I := I) (F := F)).mdifferentiable (by simp) _),
      ← tangentMap_comp_at _ (hd _)
      ((contMDiff_lower (I := I) (F := F)).mdifferentiable (by simp) _)]
  · refine Eq.trans ?_ (hx (hf.comp contMDiff_lower) (hinj.comp lower_injective) hl
      (Mu.union K du) hKl)
    refine LinearMap.congr_fun
      (f := (Canon.SkeinModule.unionMap R A hf hinj ho K hK).comp
        (Canon.SkeinAlgebra.mulHom o R A (Canon.SkeinAlgebra.mk o R A M)))
      (g := Canon.SkeinModule.unionMap R A (hf.comp contMDiff_lower)
        (hinj.comp lower_injective) hl (Mu.union K du) hKl)
      (Canon.SkeinModule.hom_ext fun L => ?_) x
    show Canon.SkeinModule.unionMap R A hf hinj ho K hK
      (Canon.SkeinAlgebra.mulHom o R A (Canon.SkeinAlgebra.mk o R A M)
        (Canon.SkeinAlgebra.mk o R A L)) = _
    rw [Canon.SkeinAlgebra.mulHom_mk]
    refine (Canon.SkeinModule.unionMap_mk ..).trans (Eq.trans ?_
      (Canon.SkeinModule.unionMap_mk ..).symm)
    refine Canon.SkeinModule.mk_eq_mk_of_isIsotopic
      (Canon.FramedLink.isIsotopic_of_support_eq ?_)
    simp only [Canon.FramedLink.support_union, Canon.FramedLink.support_map,
      Canon.FramedLink.stack, image_union, image_image, Mu, union_assoc]
    simp only [← tangentMap_comp_at _ (hd _)
      ((contMDiff_raise (I := I) (F := F)).mdifferentiable (by simp) _),
      ← tangentMap_comp_at _ (hd _)
      ((contMDiff_lower (I := I) (F := F)).mdifferentiable (by simp) _)]
    ac_rfl

variable (o R A) in
/-- The skeins of the thickened surface that pair to zero, under every embedding in space, with
every link outside the image. -/
def embeddingNullModule : Submodule R (Canon.SkeinAlgebra o R A) :=
  ⨅ (f : F × openUnitInterval → EuclideanSpace ℝ (Fin 3))
    (hf : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving (thickeningOrientation o) (standardOrientation 3) f)
    (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hK : Disjoint K.image (range f)),
    LinearMap.ker (Canon.SkeinModule.unionMap R A hf hinj ho K hK)

/-- Membership, spelled out. -/
theorem mem_embeddingNullModule {x : Canon.SkeinAlgebra o R A} :
    x ∈ embeddingNullModule o R A ↔
      ∀ {f : F × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
        (hf : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hinj : Injective f)
        (ho : IsOrientationPreserving (thickeningOrientation o) (standardOrientation 3) f)
        (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hK : Disjoint K.image (range f)),
        Canon.SkeinModule.unionMap R A hf hinj ho K hK x = 0 := by
  simp only [embeddingNullModule, Submodule.mem_iInf]
  exact Iff.rfl

/-- The null skeins absorb products on either side. -/
theorem mul_mem_embeddingNullModule {x : Canon.SkeinAlgebra o R A}
    (hx : x ∈ embeddingNullModule o R A) (y : Canon.SkeinAlgebra o R A) :
    x * y ∈ embeddingNullModule o R A ∧ y * x ∈ embeddingNullModule o R A := by
  induction y using Canon.SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb =>
    exact ⟨by rw [mul_add]; exact add_mem ha.1 hb.1, by rw [add_mul]; exact add_mem ha.2 hb.2⟩
  | hmk r L =>
    rw [mul_smul_comm, smul_mul_assoc]
    have h : ∀ {f : F × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
        (hf : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hinj : Injective f)
        (ho : IsOrientationPreserving (thickeningOrientation o) (standardOrientation 3) f)
        (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hK : Disjoint K.image (range f)), _ := fun hf hinj ho K hK =>
      unionMap_stack_upper hf hinj ho K hK L x (mem_embeddingNullModule.1 hx)
    exact ⟨Submodule.smul_mem _ r (mem_embeddingNullModule.2 fun hf hinj ho K hK =>
      (h hf hinj ho K hK).1), Submodule.smul_mem _ r (mem_embeddingNullModule.2
        fun hf hinj ho K hK => (h hf hinj ho K hK).2)⟩

variable (o R A) in
/-- The null skeins as an ideal. -/
def embeddingNullIdeal : Ideal (Canon.SkeinAlgebra o R A) where
  carrier := embeddingNullModule o R A
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' c _ hx := (mul_mem_embeddingNullModule hx c).2

/-- The ideal is two-sided. -/
theorem isTwoSided_embeddingNullIdeal : (embeddingNullIdeal o R A).IsTwoSided :=
  ⟨fun b ha => (mul_mem_embeddingNullModule ha b).1⟩

open Canon.BHMVPlanar Canon.ChordCalculus Canon.Skein.BandModel in
open Canon.Skein.Torus (planeManifoldOrientation) in
/-- Modulo the null skeins the algebra of a planar region is a finite module, if `A² - A⁻²` and
`r` are regular and `A` is a `4r`-th root of unity. -/
theorem finite_quotient_embeddingNullIdeal [Nontrivial R]
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0) (n : ℕ) :
    Module.Finite R
      (Canon.SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion n)) R A ⧸
        embeddingNullIdeal (planeManifoldOrientation.restrict (planarRegion n)) R A) := by
  obtain ⟨G, hG, htop⟩ := exists_bandGraph_adjoin_eq_top (isFiniteTypeSurface_planarRegion n)
    (planeManifoldOrientation.restrict (planarRegion n))
  obtain ⟨C, hpos, hdisc, hval⟩ := hG.exists_rules R A (by simp)
  have hspan := C.span_eq_top_of_adjoin_eq_top (by rw [hval, hdisc]; exact htop R A)
  have := isTwoSided_embeddingNullIdeal (o := planeManifoldOrientation.restrict (planarRegion n))
    (R := R) (A := A)
  refine Rules.moduleFinite_of_isIntegral (Ideal.Quotient.mkₐ R
    (embeddingNullIdeal (planeManifoldOrientation.restrict (planarRegion n)) R A))
    Ideal.Quotient.mk_surjective hspan fun l hl hcl _ hcon => ?_
  rw [hdisc] at hl hcon
  rw [hpos] at hcl
  obtain ⟨γ, hγ⟩ := exists_diagramSkein_eq_flatLift hG hl R A hcon hcl
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  refine ⟨Chebyshev.S R (m : ℤ), (chebyshevS_monic_and_natDegree R m).1, ?_⟩
  rw [hval, hγ, ← aeval_def, aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  refine mem_embeddingNullModule.2 fun {f} hf hinj ho K hK => ?_
  have h := (isThreading_flatBand_iff (planeManifoldOrientation.restrict (planarRegion n)) R A
    (fun _ : Fin 1 => γ) (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (Chebyshev.S R (m : ℤ))
    (aeval (Canon.SkeinAlgebra.mk _ R A γ.flatLift) (Chebyshev.S R (m : ℤ)))).2 (by simp)
  refine (congrArg (Canon.SkeinModule.unionMap R A hf hinj ho K hK)
    (Canon.SkeinModule.isThreading_iff_eq_threadEach.1 h)).trans ?_
  exact Canon.SkeinModule.unionMap_threadEach_eq_zero hreg hr hA hrr hf hinj ho K hK γ.flatLift _
    (0 : Fin 1) (by simp)

end Export

end
