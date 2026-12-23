import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Star

/-!
# Gluing modifications along open subschemes

Classes of torsors on `Y` trivialised on an open `O` are determined by their restrictions to an
open cover whose members meet pairwise in `O`, and classes on two such members have a common
extension.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace BeilinsonDrinfeldGrassmannian

open AlgebraicGeometry

variable {B : Scheme.{u}} {Y : Over B}

/-- The inclusion of one open subscheme into a larger one, over the base. -/
def openLE {U U' : Y.left.Opens} (h : U ≤ U') :
    Over.mk (U.ι ≫ Y.hom) ⟶ Over.mk (U'.ι ≫ Y.hom) :=
  Over.homMk (Y.left.homOfLE h) (by simp)

/-- The inclusion into a larger open followed by its inclusion is the inclusion. -/
@[reassoc]
theorem openLE_comp_inclusion {U U' : Y.left.Opens} (h : U ≤ U') :
    openLE h ≫ openInclusion U' = openInclusion U :=
  Over.OverMorphism.ext (Y.left.homOfLE_ι h)

/-- An open as a subscheme of a larger one and in the larger one. -/
theorem exists_preimage_iso {U O : Y.left.Opens} (h : O ≤ U) :
    ∃ g : Over.mk (O.ι ≫ Y.hom) ⟶ Over.mk ((U.ι ⁻¹ᵁ O).ι ≫ U.ι ≫ Y.hom),
      g ≫ openInclusion (Y := Over.mk (U.ι ≫ Y.hom)) (U.ι ⁻¹ᵁ O) = openLE h ∧
      g ≫ openRestriction (openInclusion U) (le_rfl : U.ι ⁻¹ᵁ O ≤ U.ι ⁻¹ᵁ O) = 𝟙 _ ∧
      openRestriction (openInclusion U) (le_rfl : U.ι ⁻¹ᵁ O ≤ U.ι ⁻¹ᵁ O) ≫ g = 𝟙 _ := by
  have hP := isPullback_openInclusion U O
  refine ⟨hP.lift (openLE h) (𝟙 _)
      ((openLE_comp_inclusion h).trans (Category.id_comp _).symm),
    hP.lift_fst _ _ _, hP.lift_snd _ _ _, hP.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hP.lift_fst]
    refine hom_ext_openInclusion ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (openLE_comp_inclusion h)).trans
      (hP.w.symm.trans (congrArg (· ≫ openInclusion U) (Category.id_comp _).symm)))
  · rw [Category.assoc, hP.lift_snd, Category.comp_id]
    exact (Category.id_comp _).symm

/-- The inclusions of two opens and of their intersection form a cartesian square. -/
theorem isPullback_openLE {U U' O : Y.left.Opens} (h : O ≤ U) (h' : O ≤ U') (hO : U ⊓ U' ≤ O) :
    IsPullback (openLE h) (openLE h') (openInclusion U) (openInclusion U') := by
  have : IsOpenImmersion (openLE h).left := inferInstanceAs (IsOpenImmersion (Y.left.homOfLE h))
  have : IsOpenImmersion (openInclusion U').left := inferInstanceAs (IsOpenImmersion U'.ι)
  have w : openLE h ≫ openInclusion U = openLE h' ≫ openInclusion U' :=
    (openLE_comp_inclusion h).trans (openLE_comp_inclusion h').symm
  refine isPullback_of_preimage w fun z y hy => ?_
  have hz : U.ι z ∈ U' := by
    rw [show U.ι z = U'.ι y from hy.symm]
    exact y.2
  refine ⟨⟨U.ι z, hO ⟨z.2, hz⟩⟩, Subtype.ext ?_⟩
  exact Y.left.homOfLE_apply h _

variable {G : Over B} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- **Classes trivialised on `O` are determined on opens covering `Y` which meet pairwise in
`O`.** -/
theorem eq_of_pullbackOpen_family {L : Type v} [Nonempty L] {W : L → Y.left.Opens}
    {O : Y.left.Opens} (hcov : ∀ z : Y.left, ∃ l, z ∈ W l) (hle : ∀ l, O ≤ W l)
    (hinf : ∀ l m, l ≠ m → W l ⊓ W m ≤ O)
    {c c' : TrivialisedTorsor.Class G (openInclusion O)}
    (h : ∀ l, c.pullbackOpen (openInclusion (W l)) (le_rfl : (W l).ι ⁻¹ᵁ O ≤ (W l).ι ⁻¹ᵁ O) =
      c'.pullbackOpen (openInclusion (W l)) le_rfl) : c = c' := by
  refine eq_of_pullback_star (j := fun l => openInclusion (W l))
    ⟨fun l => inferInstanceAs (IsOpenImmersion (W l).ι),
      fun z => (hcov z).imp fun l hl => ⟨⟨z, hl⟩, rfl⟩⟩
    (i := fun l => openLE (hle l)) (fun l m hlm => isPullback_openLE _ _ (hinf l m hlm))
    (fun l => (Category.id_comp _).trans (openLE_comp_inclusion (hle l)).symm) fun l => ?_
  obtain ⟨g, hg, hg', -⟩ := exists_preimage_iso (hle l)
  have key : ∀ d : TrivialisedTorsor.Class G (openInclusion O),
      d.pullback (openInclusion (W l)) (𝟙 _)
          ((Category.id_comp _).trans (openLE_comp_inclusion (hle l)).symm) =
        (d.pullbackOpen (openInclusion (W l))
            (le_rfl : (W l).ι ⁻¹ᵁ O ≤ (W l).ι ⁻¹ᵁ O)).pullback (j' := openLE (hle l)) (𝟙 _) g
          (hg.trans (Category.comp_id _).symm) := fun d => by
    refine Eq.trans ?_ (TrivialisedTorsor.Class.pullback_pullback d _ _ _ _ _ _).symm
    exact d.pullback_congr (Category.id_comp _).symm hg'.symm _
  exact (key c).trans ((congrArg (fun t => TrivialisedTorsor.Class.pullback t (j' := openLE (hle l))
    (𝟙 _) g (hg.trans (Category.comp_id _).symm)) (h l)).trans (key c').symm)

/-- **Classes on two opens trivialised on their intersection have a common extension.** -/
theorem exists_pullbackOpen_pair {W W' O : Y.left.Opens} (hsup : W ⊔ W' = ⊤) (h : O ≤ W)
    (h' : O ≤ W') (hinf : W ⊓ W' ≤ O)
    (c : TrivialisedTorsor.Class G (openInclusion (Y := Over.mk (W.ι ≫ Y.hom)) (W.ι ⁻¹ᵁ O)))
    (c' : TrivialisedTorsor.Class G (openInclusion (Y := Over.mk (W'.ι ≫ Y.hom)) (W'.ι ⁻¹ᵁ O))) :
    ∃ d : TrivialisedTorsor.Class G (openInclusion O),
      d.pullbackOpen (openInclusion W) (le_rfl : W.ι ⁻¹ᵁ O ≤ W.ι ⁻¹ᵁ O) = c ∧
      d.pullbackOpen (openInclusion W') (le_rfl : W'.ι ⁻¹ᵁ O ≤ W'.ι ⁻¹ᵁ O) = c' := by
  obtain ⟨g, hg, hg', hgg⟩ := exists_preimage_iso h
  obtain ⟨g', hg₁, hg₁', hgg'⟩ := exists_preimage_iso h'
  obtain ⟨d, hd, hd'⟩ := exists_pullback_pair (isPullback_openLE h h' hinf)
    (isOpenPair_openInclusion hsup) ((Category.id_comp _).trans (openLE_comp_inclusion h).symm)
    ((Category.id_comp _).trans (openLE_comp_inclusion h').symm)
    (c.pullback (j' := openLE h) (𝟙 _) g (hg.trans (Category.comp_id _).symm))
    (c'.pullback (j' := openLE h') (𝟙 _) g' (hg₁.trans (Category.comp_id _).symm))
  have key : ∀ {U : Y.left.Opens} (hU : O ≤ U)
      (g : Over.mk (O.ι ≫ Y.hom) ⟶ Over.mk ((U.ι ⁻¹ᵁ O).ι ≫ U.ι ≫ Y.hom))
      (hg : g ≫ openInclusion (Y := Over.mk (U.ι ≫ Y.hom)) (U.ι ⁻¹ᵁ O) = openLE hU)
      (_ : openRestriction (openInclusion U) (le_rfl : U.ι ⁻¹ᵁ O ≤ U.ι ⁻¹ᵁ O) ≫ g = 𝟙 _)
      (c : TrivialisedTorsor.Class G (openInclusion (Y := Over.mk (U.ι ≫ Y.hom)) (U.ι ⁻¹ᵁ O))),
      d.pullback (openInclusion U) (𝟙 _)
          ((Category.id_comp _).trans (openLE_comp_inclusion hU).symm) =
        c.pullback (j' := openLE hU) (𝟙 _) g (hg.trans (Category.comp_id _).symm) →
      d.pullbackOpen (openInclusion U) (le_rfl : U.ι ⁻¹ᵁ O ≤ U.ι ⁻¹ᵁ O) = c := by
    intro U hU g hg hgg c hc
    have w : openRestriction (openInclusion U) (le_rfl : U.ι ⁻¹ᵁ O ≤ U.ι ⁻¹ᵁ O) ≫ openLE hU =
        openInclusion (Y := Over.mk (U.ι ≫ Y.hom)) (U.ι ⁻¹ᵁ O) ≫ 𝟙 _ := by
      rw [← hg, reassoc_of% hgg, Category.comp_id]
    have e := congrArg (fun t => TrivialisedTorsor.Class.pullback t (𝟙 _)
      (openRestriction (openInclusion U) (le_rfl : U.ι ⁻¹ᵁ O ≤ U.ι ⁻¹ᵁ O)) w) hc
    simp only [TrivialisedTorsor.Class.pullback_pullback] at e
    refine Eq.trans ?_ ((e.trans (c.pullback_congr (Category.id_comp _) hgg _)).trans
      (c.pullback_id (by simp)))
    exact d.pullback_congr (Category.id_comp _).symm (Category.comp_id _).symm _
  exact ⟨d, key h g hg hgg c hd, key h' g' hg₁ hgg' c' hd'⟩

end BeilinsonDrinfeldGrassmannian
