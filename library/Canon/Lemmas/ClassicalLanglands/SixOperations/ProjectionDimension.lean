import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftRefinement
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekComposition
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame

/-!
# The relative dimension of a projection

A point of `X × Y` over parts of dimension `i` and `m` lies in the part of dimension `i + m`.  So
the componentwise shift by the relative dimension of the projection `p : X × Y → Y` is the one by
the dimension of `X` on the preimages of its parts.

## Main results

* `ClassicalLanglands.ProperComparison.eq_add_of_mem_dimensionLocus`.
* `ClassicalLanglands.ProperComparison.componentShiftProjectionIso`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits TopologicalSpace

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] (X Y : SmoothVariety k)

/-- The part of `X × Y` over the part of `X` of dimension `i`. -/
abbrev fstDimensionLocus (i : ℕ) : (pullbackVariety (toPoint X) (toPoint Y)).obj.left.Opens :=
  (pullbackFst (toPoint X) (toPoint Y)).hom.left ⁻¹ᵁ dimensionLocus X.obj i

/-- A point over parts of dimension `i` and `m` lies in the part of dimension `i + m`. -/
theorem eq_add_of_mem_dimensionLocus {i m n : ℕ}
    {x : (pullbackVariety (toPoint X) (toPoint Y)).obj.left} (hi : x ∈ fstDimensionLocus X Y i)
    (hm : (pullbackSnd (toPoint X) (toPoint Y)).hom.left x ∈ dimensionLocus Y.obj m)
    (hn : x ∈ dimensionLocus (pullbackVariety (toPoint X) (toPoint Y)).obj n) : n = i + m := by
  obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.1 (show _ ∈ dimensionLocus X.obj i from hi)
  change X.obj.left.Opens at U
  obtain ⟨V, hV, hxV⟩ := Opens.mem_sSup.1 hm
  change Y.obj.left.Opens at V
  have hU : SmoothOfRelativeDimension i (U.ι ≫ toSchemeHom (toPoint X)) := hU
  have hV : SmoothOfRelativeDimension m (V.ι ≫ toSchemeHom (toPoint Y)) := hV
  let a := pullback.map (U.ι ≫ toSchemeHom (toPoint X)) (V.ι ≫ toSchemeHom (toPoint Y))
    (toSchemeHom (toPoint X)) (toSchemeHom (toPoint Y)) U.ι V.ι (𝟙 _) (Category.comp_id _)
    (Category.comp_id _)
  let W := a.opensRange
  refine dimensionLocus_unique hn (Opens.mem_sSup.2 ⟨W, ?_, ?_⟩)
  · have h₁ : SmoothOfRelativeDimension i (pullback.snd (U.ι ≫ toSchemeHom (toPoint X))
        (V.ι ≫ toSchemeHom (toPoint Y))) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := i)).of_isPullback
        (IsPullback.of_hasPullback _ _) hU
    have h₂ := smoothOfRelativeDimension_comp (n := i) (m := m)
      (pullback.snd (U.ι ≫ toSchemeHom (toPoint X)) (V.ι ≫ toSchemeHom (toPoint Y)))
      (V.ι ≫ toSchemeHom (toPoint Y))
    have e : W.ι ≫ (pullbackVariety (toPoint X) (toPoint Y)).obj.hom =
        (IsOpenImmersion.isoOfRangeEq W.ι a (by simp [W])).hom ≫
          pullback.snd (U.ι ≫ toSchemeHom (toPoint X)) (V.ι ≫ toSchemeHom (toPoint Y)) ≫
            V.ι ≫ toSchemeHom (toPoint Y) := by
      refine (congrArg (· ≫ _)
        (IsOpenImmersion.isoOfRangeEq_hom_fac W.ι a (by simp [W])).symm).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)
    show SmoothOfRelativeDimension (i + m)
      (W.ι ≫ (pullbackVariety (toPoint X) (toPoint Y)).obj.hom)
    rw [e, ← Nat.zero_add (i + m)]
    exact smoothOfRelativeDimension_comp (n := 0) (m := i + m) (hg := h₂) _ _
  · show x ∈ Set.range a
    rw [Scheme.Pullback.range_map, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact ⟨hxU, hxV⟩

theorem pairwise_disjoint_fstDimensionLocus :
    Pairwise fun i j => fstDimensionLocus X Y i ⊓ fstDimensionLocus X Y j = ⊥ :=
  pairwise_disjoint_preimage _ (pairwise_disjoint_dimensionLocus X.obj)

theorem iSup_fstDimensionLocus : ⨆ i, fstDimensionLocus X Y i = ⊤ :=
  iSup_preimage _ (iSup_dimensionLocus X.obj)

variable [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The componentwise shift on `X × Y` by numbers attached to the dimensions of `X`. -/
abbrev fstShift (d : ℕ → ℤ) :=
  haveI : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  componentShift (differentialOperatorSheaf (pullbackVariety (toPoint X) (toPoint Y)).obj)
    (pairwise_disjoint_fstDimensionLocus X Y) (iSup_fstDimensionLocus X Y) d

/-- **The relative dimension of a projection is the dimension of the first factor.** -/
def componentShiftProjectionIso (g : ℤ → ℤ) :
    haveI : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
      compactSpace_of_quasiCompact _
    componentShift (differentialOperatorSheaf (pullbackVariety (toPoint X) (toPoint Y)).obj)
        (pairwise_disjoint_dimensionPairLocus (pullbackSnd (toPoint X) (toPoint Y)).hom)
        (iSup_dimensionPairLocus (pullbackSnd (toPoint X) (toPoint Y)).hom)
        (fun p => g ((p.1 : ℤ) - p.2)) ≅
      fstShift X Y fun i => g i :=
  haveI : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  let hd := pairwise_disjoint_inf
    (pairwise_disjoint_dimensionPairLocus (pullbackSnd (toPoint X) (toPoint Y)).hom)
    (pairwise_disjoint_fstDimensionLocus X Y)
  let hc := iSup_inf_eq_top
    (iSup_dimensionPairLocus (pullbackSnd (toPoint X) (toPoint Y)).hom)
    (iSup_fstDimensionLocus X Y)
  letI : ∀ j : (ℕ × ℕ) × ℕ, HasDerivedCategory (SheafOfModules.{u} (restrictSheafRing
      (dimensionPairLocus (pullbackSnd (toPoint X) (toPoint Y)).hom j.1 ⊓
        fstDimensionLocus X Y j.2)
      (differentialOperatorSheaf (pullbackVariety (toPoint X) (toPoint Y)).obj))) :=
    fun _ => HasDerivedCategory.standard _
  componentShiftRefineIso _ _ hd hc Prod.fst (fun _ => inf_le_left) _ ≪≫
    componentShiftCongr hd hc (fun p hp => by
      obtain ⟨x, ⟨hn, hm⟩, hi⟩ := (Opens.ne_bot_iff_nonempty _).1 hp
      show g ((p.1.1 : ℤ) - p.1.2) = g p.2
      rw [eq_add_of_mem_dimensionLocus X Y hi hm hn]
      exact congrArg g (by push_cast; ring)) ≪≫
    (componentShiftRefineIso _ _ hd hc Prod.snd (fun _ => inf_le_right) fun i => g i).symm

end ClassicalLanglands.ProperComparison
