import Canon.Lemmas.DerivedGeometry.IndProper.CoverSheaves
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints

/-!
# Covers over a point of the base

Over a point of the base a cover of a prestack by two subprestacks gives a cover of the fibre
products, so sheaves on these glue.  Maps of the first factor commute with one another and with
changes of the point, and the latter keep universal arrows of left adjointable maps.

## Main results

* `DerivedGeometry.Prestack.exists_gluedPair_fibreProduct`: sheaves glue over a point of the base.
* `DerivedGeometry.Prestack.IsLeftAdjointableAt.isKeptUniversal_mapLeft_mapRight`: kept universal
  arrows.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X X₁ X₂ W V S S' : Prestack k}

/-- Maps of the first factor over a commutative square commute. -/
theorem mapLeft_square {pX : X ⟶ V} {p₁ : X₁ ⟶ V} {p₂ : X₂ ⟶ V} {pW : W ⟶ V} {t : S ⟶ V}
    {a : X ⟶ X₁} {b : X₁ ⟶ W} {c : X ⟶ X₂} {d : X₂ ⟶ W} (ha : a ≫ p₁ = pX) (hb : b ≫ pW = p₁)
    (hc : c ≫ p₂ = pX) (hd : d ≫ pW = p₂) (w : a ≫ b = c ≫ d) :
    fibreProduct.mapLeft (g := t) a ha ≫ fibreProduct.mapLeft b hb =
      fibreProduct.mapLeft c hc ≫ fibreProduct.mapLeft d hd := by
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · simp [fibreProduct.mapLeft_fst, fibreProduct.mapLeft_fst_assoc, w]
  · simp [fibreProduct.mapLeft_snd]
  · simp [fibreProduct.mapLeft_path]

/-- Maps of the first factor commute with changes of the point. -/
theorem mapLeft_mapRight_of_eq {pX : X ⟶ V} {g : W ⟶ V} {t : S ⟶ V} {t' : S' ⟶ V} {f : X ⟶ W}
    (hf : f ≫ g = pX) (r : S' ⟶ S) (h : r ≫ t = t') :
    fibreProduct.mapRight pX r h ≫ fibreProduct.mapLeft f hf =
      fibreProduct.mapLeft f hf ≫ fibreProduct.mapRight g r h := by
  subst hf
  exact (fibreProduct.mapLeft_mapRight f g r h).symm

/-- The map to the path replacement factors through maps of the first factor. -/
theorem mapLeft_comp_toPathReplacement {pX : X ⟶ V} {g : W ⟶ V} {t : S ⟶ V} {f : X ⟶ W}
    (hf : f ≫ g = pX) :
    fibreProduct.mapLeft f hf ≫ fibreProduct.toPathReplacement g t =
      fibreProduct.toPathReplacement pX t := by
  subst hf
  exact fibreProduct.mapLeft_toPathReplacement f g t

variable [Algebra ℚ k]

/-- **Sheaves glue along a cover over a point of the base.** -/
theorem exists_gluedPair_fibreProduct {Y U₀ U₁ U₀₁ : Prestack k} {i : U₀ ⟶ Y} {j : U₁ ⟶ Y}
    {a : U₀₁ ⟶ U₀} {b : U₀₁ ⟶ U₁} (w : a ≫ i = b ≫ j) [Mono (Hom.points i)] [Mono (Hom.points j)]
    [Mono (Hom.points b)]
    (hcov : ∀ (Δ : SimplexCategoryᵒᵖ) (x : Y.points.obj Δ),
      (∃ y, (Hom.points i).app Δ y = x) ∨ ∃ y, (Hom.points j).app Δ y = x)
    (hint : ∀ (Δ : SimplexCategoryᵒᵖ) (x : U₀.points.obj Δ) (y : U₁.points.obj Δ),
      (Hom.points i).app Δ x = (Hom.points j).app Δ y →
        ∃ p, (Hom.points a).app Δ p = x ∧ (Hom.points b).app Δ p = y)
    {p : Y ⟶ V} {p₀ : U₀ ⟶ V} {p₁ : U₁ ⟶ V} {p₀₁ : U₀₁ ⟶ V} (hi : i ≫ p = p₀) (hj : j ≫ p = p₁)
    (ha : a ≫ p₀ = p₀₁) (hb : b ≫ p₁ = p₀₁) (t : S ⟶ V) :
    ∃ P : Triangulated.GluedPair (sheafPullback (fibreProduct.mapLeft (g := t) i hi))
        (sheafPullback (fibreProduct.mapLeft (g := t) j hj))
        (sheafPullback (fibreProduct.mapLeft (g := t) a ha))
        (sheafPullback (fibreProduct.mapLeft (g := t) b hb)),
      ∀ M, P.iso M = eqToIso (CategoryTheory.Functor.congr_obj
        (sheafPullback_square (mapLeft_square ha hi hb hj w)) M) := by
  subst hi hj ha
  have sqi := fun Δ => (fibreProduct.isPullback_fst_mapLeft i p t).map
    ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj Δ)
  have sqj := fun Δ => (fibreProduct.isPullback_fst_mapLeft j p t).map
    ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj Δ)
  have : Mono (Hom.points (fibreProduct.mapLeft (g := t) (f := i ≫ p) i rfl)) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
      (fibreProduct.isPullback_fst_mapLeft i p t) (inferInstanceAs (Mono (Hom.points i)))
  have : Mono (Hom.points (fibreProduct.mapLeft (g := t) (f := j ≫ p) j rfl)) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
      (fibreProduct.isPullback_fst_mapLeft j p t) (inferInstanceAs (Mono (Hom.points j)))
  have : Mono (Hom.points (fibreProduct.mapLeft (g := t) b hb)) := by
    have key : ∀ {q : U₀₁ ⟶ V} (e : b ≫ j ≫ p = q),
        Mono (Hom.points (fibreProduct.mapLeft (g := t) b e)) := by
      rintro q rfl
      exact MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
        (fibreProduct.isPullback_fst_mapLeft b (j ≫ p) t)
        (inferInstanceAs (Mono (Hom.points b)))
    exact key hb
  refine exists_gluedPair _ _ _ _ (mapLeft_square rfl rfl hb rfl w) (fun Δ x => ?_)
    fun Δ x y e => ?_
  · obtain ⟨y, hy⟩ | ⟨y, hy⟩ := hcov Δ ((Hom.points (fibreProduct.fst p t)).app Δ x)
    · obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback (sqi Δ) y x hy
      exact Or.inl ⟨z, hz⟩
    · obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback (sqj Δ) y x hy
      exact Or.inr ⟨z, hz⟩
  · have hf : ∀ {A : Prestack k} (f : A ⟶ Y) {q : A ⟶ V} (h : f ≫ p = q)
        (z : (fibreProduct q t).points.obj Δ), (Hom.points f).app Δ
          ((Hom.points (fibreProduct.fst q t)).app Δ z) = (Hom.points (fibreProduct.fst p t)).app Δ
            ((Hom.points (fibreProduct.mapLeft f h)).app Δ z) := fun f q h z =>
      (congrArg (fun φ : fibreProduct q t ⟶ Y => (Hom.points φ).app Δ z)
        (fibreProduct.mapLeft_fst (g := t) f h)).symm
    obtain ⟨q, hq₀, hq₁⟩ := hint Δ _ _
      ((hf i rfl x).trans ((congrArg _ e).trans (hf j rfl y).symm))
    have sqa := (fibreProduct.isPullback_fst_mapLeft a (i ≫ p) t).map
      ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj Δ)
    obtain ⟨z, hz₁, hz⟩ := Types.exists_of_isPullback sqa q x hq₀
    refine ⟨z, hz, ?_⟩
    apply (mono_iff_injective ((Hom.points (fibreProduct.mapLeft (g := t) (f := j ≫ p) j
      rfl)).app Δ)).1 inferInstance
    refine ((congrArg (fun φ : fibreProduct (a ≫ i ≫ p) t ⟶ fibreProduct p t =>
      (Hom.points φ).app Δ z) (mapLeft_square rfl rfl hb rfl w)).symm.trans
        ((congrArg ((Hom.points (fibreProduct.mapLeft i rfl)).app Δ) hz).trans e))

variable [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]

/-- Changes of the point keep all universal arrows of pullback along the change of the first
factor by a left adjointable map. -/
theorem IsLeftAdjointableAt.isKeptUniversal_mapLeft_mapRight {f : X ⟶ W} {g : W ⟶ V} {t : S ⟶ V}
    (hf : IsLeftAdjointableAt f (fibreProduct.fst g t)) {pX : X ⟶ V} {hX : f ≫ g = pX}
    {M : qcohHo.obj (op (fibreProduct pX t))} {P : qcohHo.obj (op (fibreProduct g t))}
    {σ : M ⟶ (sheafPullback (fibreProduct.mapLeft f hX)).obj P}
    (hσ : (sheafPullback (fibreProduct.mapLeft f hX)).IsUniversalArrowTo σ) {r : S' ⟶ S}
    {t' : S' ⟶ V} (h : r ≫ t = t') : IsKeptUniversal (mapLeft_mapRight_of_eq hX r h) σ := by
  subst hX
  obtain ⟨P₀, σ₀, hσ₀, hk⟩ := hf.exists_universalArrow_mapLeft M
  exact Functor.IsUniversalArrowTo.map_of_unique
    (sheafPullback_square (mapLeft_mapRight_of_eq rfl r h)) hσ₀ hσ (hk S' r t' h)

end DerivedGeometry.Prestack

end
