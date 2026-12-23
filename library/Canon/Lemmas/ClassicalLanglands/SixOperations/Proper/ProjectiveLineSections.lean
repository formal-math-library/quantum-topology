import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.LineComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLinePoints
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SectionComparison

/-!
# Sections of a projective line over a variety

Every point of `P¹ × Y` lies on a horizontal section whose complement is `A¹ × Y`. Hence, when the
inverse image along `A¹ × Y ⟶ Y` is fully faithful, `p_! ≅ p_*` for `p : P¹ × Y ⟶ Y`.

## Main results

* `ClassicalLanglands.ProperComparison.exists_section_complement`
* `ClassicalLanglands.ProperComparison.Operations.nonempty_bang_iso_push_line`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {X Y : SmoothVariety k}

/-- The affine line as a smooth variety. -/
def affineLineVariety : SmoothVariety k :=
  ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))),
    haveI : SmoothOfRelativeDimension 1 (Spec.map
        (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))) :=
      (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
        (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))).2
        (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
          (projectiveLine.isStandardSmooth_algebraMap k))
    SmoothOfRelativeDimension.smooth 1
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))),
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩

/-- Two maps into a fibre product over the point agree if their projections do. -/
theorem hom_ext_pullback {W : SmoothVariety k} {l l' : W ⟶ pullbackVariety (toPoint X) (toPoint Y)}
    (h₁ : l ≫ pullbackFst (toPoint X) (toPoint Y) = l' ≫ pullbackFst (toPoint X) (toPoint Y))
    (h₂ : l ≫ pullbackSnd (toPoint X) (toPoint Y) = l' ≫ pullbackSnd (toPoint X) (toPoint Y)) :
    l = l' :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((isPullback_pullbackVariety (toPoint X) (toPoint Y)).hom_ext (congrArg toSchemeHom h₁)
      (congrArg toSchemeHom h₂)))

/-- The point is terminal. -/
theorem hom_ext_point (a b : X ⟶ point) : a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((Category.comp_id _).symm.trans ((Over.w a.hom).trans
      ((Over.w b.hom).symm.trans (Category.comp_id _)))))

/-- **Horizontal sections.** Every point of a projective line over `Y` lies on a section whose
complement is an affine line over `Y`. -/
theorem exists_section_complement (x : point ⟶ pullbackVariety (toPoint lineVariety) (toPoint Y)) :
    ∃ (s : Y ⟶ pullbackVariety (toPoint lineVariety) (toPoint Y))
      (U : (pullbackVariety (toPoint lineVariety) (toPoint Y)).obj.left.Opens),
      IsSectionComplement (pullbackSnd (toPoint lineVariety) (toPoint Y)) s U ∧
      (∃ φ : restrictOpen _ U ⟶ pullbackVariety (toPoint affineLineVariety) (toPoint Y),
        IsIso φ ∧ φ ≫ pullbackSnd (toPoint affineLineVariety) (toPoint Y) =
          openInclusion _ U ≫ pullbackSnd (toPoint lineVariety) (toPoint Y)) ∧
      (x ≫ pullbackSnd (toPoint lineVariety) (toPoint Y)) ≫ s = x := by
  let fst := pullbackFst (toPoint lineVariety) (toPoint Y)
  let pr := pullbackSnd (toPoint lineVariety) (toPoint Y)
  let a : point ⟶ lineVariety := x ≫ fst
  have ha : toSchemeHom a ≫ (projectiveLine k).hom = 𝟙 _ := Over.w a.hom
  obtain ⟨j, _, hj, hrange⟩ := projectiveLine.exists_affineLine_compl_point k (toSchemeHom a) ha
  obtain ⟨s, hs₁, hs₂⟩ := exists_lift (toPoint lineVariety) (toPoint Y) (toPoint Y ≫ a) (𝟙 Y)
    (hom_ext_point _ _)
  let U := toSchemeHom fst ⁻¹ᵁ j.opensRange
  have hfst : ∀ z : point ⟶ pullbackVariety (toPoint lineVariety) (toPoint Y),
      pointImage z ∈ U ↔ pointImage (z ≫ fst) ≠ pointImage a := fun z => by
    have e : toSchemeHom a (default : Spec (.of k)) = pointImage a :=
      congrArg (toSchemeHom a) (Subsingleton.elim _ _)
    exact (hrange _).trans (Iff.of_eq (congrArg _ e))
  have hsec : ∀ y : point ⟶ Y, (y ≫ s) ≫ fst = a := fun y => by
    rw [Category.assoc, hs₁, ← Category.assoc, hom_ext_point (y ≫ toPoint Y) (𝟙 _),
      Category.id_comp]
  have hmem : ∀ z : point ⟶ pullbackVariety (toPoint lineVariety) (toPoint Y),
      z ≫ fst = a → (z ≫ pr) ≫ s = z := fun z hz => by
    refine hom_ext_pullback ((hsec _).trans hz.symm) ?_
    rw [Category.assoc, hs₂, Category.comp_id]
  refine ⟨s, U, ⟨hs₂, fun y hy => (hfst _).1 hy (by rw [hsec]), fun z => ?_⟩, ?_, hmem x rfl⟩
  · by_cases hz : pointImage (z ≫ fst) = pointImage a
    · refine Or.inr (hmem z (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)))
      exact projectiveLine.eq_of_apply_eq k (Over.w (z ≫ fst).hom) ha
        ((congrArg (toSchemeHom (z ≫ fst)) (Subsingleton.elim _ _)).trans
          (hz.trans (congrArg (toSchemeHom a) (Subsingleton.elim _ _))))
    · exact Or.inl ((hfst z).2 hz)
  · have hsub : Set.range (U.ι ≫ toSchemeHom fst) ⊆ Set.range j := by
      rintro _ ⟨p, rfl⟩
      exact p.2
    let b₀ := IsOpenImmersion.lift j (U.ι ≫ toSchemeHom fst) hsub
    have hb₀ : b₀ ≫ j = U.ι ≫ toSchemeHom fst := IsOpenImmersion.lift_fac _ _ _
    let b : restrictOpen _ U ⟶ affineLineVariety := ObjectProperty.homMk (Over.homMk b₀ (by
      exact (congrArg (b₀ ≫ ·) hj.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (projectiveLine k).hom) hb₀).trans
          ((Category.assoc _ _ _).trans (congrArg (U.ι ≫ ·) (Over.w fst.hom)))))))
    obtain ⟨φ, hφ₁, hφ₂⟩ := exists_lift (toPoint affineLineVariety) (toPoint Y) b
      (openInclusion _ U ≫ pr) (hom_ext_point _ _)
    refine ⟨φ, ?_, hφ₂⟩
    have h₁ : IsPullback b₀ U.ι j (toSchemeHom fst) :=
      IsOpenImmersion.isPullback b₀ U.ι j (toSchemeHom fst) hb₀.symm (by
        exact U.opensRange_ι.symm)
    have h₂ := h₁.paste_vert (isPullback_pullbackVariety (toPoint lineVariety) (toPoint Y))
    have h₃ : IsPullback b₀ (U.ι ≫ toSchemeHom pr) (toSchemeHom (toPoint affineLineVariety))
        (toSchemeHom (toPoint Y)) := by
      rwa [show j ≫ toSchemeHom (toPoint (lineVariety (k := k))) =
        toSchemeHom (toPoint affineLineVariety) from hj] at h₂
    have h₄ := isPullback_pullbackVariety (toPoint (affineLineVariety (k := k))) (toPoint Y)
    have hφ : toSchemeHom φ = (h₃.isoIsPullback _ _ h₄).hom := h₄.hom_ext
      ((congrArg toSchemeHom hφ₁).trans (h₃.isoIsPullback_hom_fst _ _ h₄).symm)
      ((congrArg toSchemeHom hφ₂).trans (h₃.isoIsPullback_hom_snd _ _ h₄).symm)
    have : IsIso ((Over.forget _).map φ.hom) := by
      change IsIso (toSchemeHom φ)
      rw [hφ]; exact (h₃.isoIsPullback _ _ h₄).isIso_hom
    have : IsIso φ.hom := isIso_of_reflects_iso φ.hom (Over.forget _)
    have : IsIso ((ObjectProperty.ι _).map φ) := ‹IsIso φ.hom›
    exact isIso_of_fully_faithful (ObjectProperty.ι _) φ

namespace Operations

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)

/-- The inverse image along the identity is the identity. -/
theorem star_id (X : SmoothVariety k) : Nonempty (O.star (𝟙 X) ≅ 𝟭 _) :=
  ⟨((O.starAdj (𝟙 X)).ofNatIsoRight (O.push_id X).some).leftAdjointUniq Adjunction.id⟩

/-- The inverse image along an isomorphism is an equivalence. -/
theorem isEquivalence_star (φ : X ⟶ Y) [IsIso φ] : (O.star φ).IsEquivalence := by
  have h : ∀ {A B : SmoothVariety k} (f : A ⟶ B) (g : B ⟶ A), f ≫ g = 𝟙 A →
      Nonempty (O.star g ⋙ O.star f ≅ 𝟭 _) := fun {A B} f g e =>
    ⟨(O.starComp f g).some ≪≫ eqToIso (congrArg O.star e) ≪≫ (O.star_id A).some⟩
  exact (CategoryTheory.Equivalence.mk (O.star φ) (O.star (inv φ))
    (h (inv φ) φ (by simp)).some.symm (h φ (inv φ) (by simp)).some).isEquivalence_functor

/-- **The comparison for a projective line over a variety**, from homotopy invariance. -/
theorem nonempty_bang_iso_push_line
    (hpull : ∀ {Z : SmoothVariety k} (M : H Z),
      (∀ x : point ⟶ Z, IsZero ((O.pull x).obj M)) → IsZero M)
    (hpt : ∀ m : ℤ, m ≠ 0 → ∀ g : O.unitObject ⟶ O.unitObject⟦m⟧, g = 0)
    (Y : SmoothVariety k) {n : ℤ} (hn : n ≠ 0)
    (e : shiftFunctor (H Y) n ⋙ O.star (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
      O.pull (pullbackSnd (toPoint lineVariety) (toPoint Y)))
    [(O.star (pullbackSnd (toPoint affineLineVariety) (toPoint Y))).Full]
    [(O.star (pullbackSnd (toPoint affineLineVariety) (toPoint Y))).Faithful] :
    Nonempty (O.bang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
      O.push (pullbackSnd (toPoint lineVariety) (toPoint Y))) := by
  refine O.nonempty_bang_iso_push_of_sections hpull _ hn e hpt fun x => ?_
  obtain ⟨s, U, h, ⟨φ, _, hφ⟩, hx⟩ := exists_section_complement x
  have := O.isEquivalence_star φ
  let i := (O.starComp φ (pullbackSnd (toPoint affineLineVariety) (toPoint Y))).some ≪≫
    eqToIso (congrArg O.star hφ)
  exact ⟨s, U, h, Functor.Full.of_iso i, Functor.Faithful.of_iso i, hx⟩

end Operations

end ClassicalLanglands.ProperComparison
