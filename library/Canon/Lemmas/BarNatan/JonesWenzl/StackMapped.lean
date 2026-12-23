/-
Functors that commute with stacking commute with products of complexes of tangles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexAssoc
import Canon.Lemmas.BarNatan.JonesWenzl.StackExchange

/-!
# Products of mapped complexes

If additive functors on shifted smoothings commute with stacking, naturally in both factors, then
applying them summand by summand commutes with the product of complexes bounded above.

## Main results

* `BarNatan.nonempty_stackComplex_map`: this isomorphism.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c a' b' c' : ℕ}

/-- The entries of the identity of a mapped complex are the images of those of the complex. -/
theorem summandId_mapMat {k k' : ℕ} (G : ShiftedDotted R k ⥤ ShiftedDotted R k') [G.Additive]
    (K : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh)
    (u v : ComplexSummand ((G.mapMat_.mapHomologicalComplex sh).obj K)) :
    summandId ((G.mapMat_.mapHomologicalComplex sh).obj K) u v =
      G.map (sigmaId K ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩) := by
  classical
  by_cases h : u = v
  · subst h
    exact (dif_pos rfl).trans ((congrArg G.map (sigmaId_self K ⟨u.1.1, u.2⟩)).trans (G.map_id _)).symm
  · refine (dif_neg h).trans ((congrArg G.map (dif_neg fun e => h ?_)).trans (G.map_zero _ _)).symm
    obtain ⟨⟨p, hp⟩, x⟩ := u
    obtain ⟨⟨q, hq⟩, y⟩ := v
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
    obtain rfl := eq_of_heq e'
    rfl

/-- A functor carries a square to a square. -/
theorem map_comp_hom_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A A' B B' : C}
    {e : A ≅ B} {e' : A' ≅ B'} {u : A ⟶ A'} {v : B ⟶ B'} (h : u ≫ e'.hom = e.hom ≫ v) :
    F.map u ≫ (F.mapIso e').hom = (F.mapIso e).hom ≫ F.map v :=
  (F.map_comp u e'.hom).symm.trans ((congrArg F.map h).trans (F.map_comp e.hom v))

variable {G₁ : ShiftedDotted R (b + c) ⥤ ShiftedDotted R (b' + c')}
  {G₂ : ShiftedDotted R (a + b) ⥤ ShiftedDotted R (a' + b')}
  {G₃ : ShiftedDotted R (a + c) ⥤ ShiftedDotted R (a' + c')} [G₁.Additive] [G₂.Additive]
  [G₃.Additive]

/-- The entry between two stacks of mapped summands is the image of the entry of the stacks. -/
theorem stackEntry_mapMat
    (φ : ∀ x y, stackObj (G₁.obj x) (G₂.obj y) ≅ G₃.obj (stackObj x y))
    (hφ : ∀ {x x' : ShiftedDotted R (b + c)} {y y' : ShiftedDotted R (a + b)} (f : x ⟶ x')
      (g : y ⟶ y'), stackMap (G₁.map f) (G₂.map g) ≫ (φ x' y').hom =
        (φ x y).hom ≫ G₃.map (stackMap f g))
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh}
    (x x' : ComplexSummand ((G₁.mapMat_.mapHomologicalComplex sh).obj X))
    (y y' : ComplexSummand ((G₂.mapMat_.mapHomologicalComplex sh).obj Y)) :
    stackEntry x x' y y' ≫ (φ ((X.X x'.1).X x'.2) ((Y.X y'.1).X y'.2)).hom =
      (φ ((X.X x.1).X x.2) ((Y.X y.1).X y.2)).hom ≫
        G₃.map (stackMap (X.d x.1 x'.1 x.2 x'.2) (sigmaId Y ⟨y.1.1, y.2⟩ ⟨y'.1.1, y'.2⟩) +
          ((x.1 : ℤ).negOnePow : ℤ) • stackMap (sigmaId X ⟨x.1.1, x.2⟩ ⟨x'.1.1, x'.2⟩)
            (Y.d y.1 y'.1 y.2 y'.2)) := by
  have e₁ := hφ (X.d x.1 x'.1 x.2 x'.2) (sigmaId Y ⟨y.1.1, y.2⟩ ⟨y'.1.1, y'.2⟩)
  have e₂ := hφ (sigmaId X ⟨x.1.1, x.2⟩ ⟨x'.1.1, x'.2⟩) (Y.d y.1 y'.1 y.2 y'.2)
  rw [← summandId_mapMat G₂ Y y y'] at e₁
  rw [← summandId_mapMat G₁ X x x'] at e₂
  rw [G₃.map_add, G₃.map_zsmul, Preadditive.comp_add, Preadditive.comp_zsmul, ← e₁, ← e₂]
  exact (Preadditive.add_comp _ _ _ _ _ _).trans
    (congrArg _ (Preadditive.zsmul_comp _ _ _))

/-- **Functors commuting with stacking commute with products of complexes.** -/
theorem nonempty_stackComplex_map
    (φ : ∀ x y, stackObj (G₁.obj x) (G₂.obj y) ≅ G₃.obj (stackObj x y))
    (hφ : ∀ {x x' : ShiftedDotted R (b + c)} {y y' : ShiftedDotted R (a + b)} (f : x ⟶ x')
      (g : y ⟶ y'), stackMap (G₁.map f) (G₂.map g) ≫ (φ x' y').hom =
        (φ x y).hom ≫ G₃.map (stackMap f g))
    (hc : StepsByOne sh) {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y)
    (hX' : boundedAbove ((G₁.mapMat_.mapHomologicalComplex sh).obj X))
    (hY' : boundedAbove ((G₂.mapMat_.mapHomologicalComplex sh).obj Y)) :
    Nonempty (stackComplex hc ((G₁.mapMat_.mapHomologicalComplex sh).obj X)
        ((G₂.mapMat_.mapHomologicalComplex sh).obj Y) hX' hY' ≅
      (G₃.mapMat_.mapHomologicalComplex sh).obj (stackComplex hc X Y hX hY)) := by
  classical
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => {t : (Σ p, (X.X p).ι) × (Σ q, (Y.X q).ι) // t.1.1 + t.2.1 = r})
    (O := fun r t => G₃.obj (stackObj ((X.X t.1.1.1).X t.1.1.2) ((Y.X t.1.2.1).X t.1.2.2)))
    (fun r z => ⟨(⟨(upperSummand z.1).1.1, (upperSummand z.1).2⟩,
      ⟨(lowerSummand z.1).1.1, (lowerSummand z.1).2⟩), upperSummand_add_lowerSummand z⟩)
    (fun r z => ⟨(⟨(upperSummand (Subtype.val z)).1.1, (upperSummand (Subtype.val z)).2⟩,
      ⟨(lowerSummand (Subtype.val z)).1.1, (lowerSummand (Subtype.val z)).2⟩),
      upperSummand_add_lowerSummand z⟩)
    (fun r z w h => ?_) (fun r z w h => ?_)
    (fun r z => stackSummandIso z.1 ≪≫ φ _ _) (fun r z => G₃.mapIso (stackSummandIso z.1))
    (fun r t ht => ?_) (fun r t ht => ?_)
    (fun r s t t' => G₃.map (stackMap (X.d t.1.1.1 t'.1.1.1 t.1.1.2 t'.1.1.2)
        (sigmaId Y t.1.2 t'.1.2) +
      (t.1.1.1.negOnePow : ℤ) • stackMap (sigmaId X t.1.1 t'.1.1)
        (Y.d t.1.2.1 t'.1.2.1 t.1.2.2 t'.1.2.2)))
    (fun r s hrs z w => ?_) (fun r s hrs z w => ?_)⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨p₁, q₁⟩ := Sigma.mk.inj h₁
    obtain ⟨p₂, q₂⟩ := Sigma.mk.inj h₂
    exact Subtype.ext (summands_ext (Sigma.ext (Subtype.ext p₁) q₁) (Sigma.ext (Subtype.ext p₂) q₂))
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨p₁, q₁⟩ := Sigma.mk.inj h₁
    obtain ⟨p₂, q₂⟩ := Sigma.mk.inj h₂
    exact Subtype.ext (summands_ext (Sigma.ext (Subtype.ext p₁) q₁) (Sigma.ext (Subtype.ext p₂) q₂))
  · obtain ⟨⟨⟨p, x⟩, ⟨q, y⟩⟩, rfl⟩ := t
    by_cases hp : IsZero (((G₁.mapMat_.mapHomologicalComplex sh).obj X).X p)
    · exact ((stackBot c' (G₂.obj ((Y.X q).X y))).map_isZero
        (Mat_.isZero_summand hp x)).of_iso (φ _ _).symm
    by_cases hq : IsZero (((G₂.mapMat_.mapHomologicalComplex sh).obj Y).X q)
    · exact ((stackTop a' (G₁.obj ((X.X p).X x))).map_isZero
        (Mat_.isZero_summand hq y)).of_iso (φ _ _).symm
    exact absurd rfl (ht ⟨pairSummand ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩, Fin.sum_univ_two _⟩)
  · obtain ⟨⟨⟨p, x⟩, ⟨q, y⟩⟩, rfl⟩ := t
    by_cases hp : IsZero (X.X p)
    · exact G₃.map_isZero
        ((stackBot c ((Y.X q).X y)).map_isZero (Mat_.isZero_summand hp x))
    by_cases hq : IsZero (Y.X q)
    · exact G₃.map_isZero
        ((stackTop a ((X.X p).X x)).map_isZero (Mat_.isZero_summand hq y))
    exact absurd rfl (ht ⟨pairSummand ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩, Fin.sum_univ_two _⟩)
  · exact comp_trans_hom_eq (stackComplex_d_apply z w) (stackEntry_mapMat φ hφ _ _ _ _)
  · let z' : AboveIndex (stackFamily X Y) r := z
    let w' : AboveIndex (stackFamily X Y) s := w
    have h := stackComplex_d_apply (hc := hc) (hX := hX) (hY := hY) z' w'
    rw [stackEntry, summandId_eq_sigmaId, summandId_eq_sigmaId] at h
    exact map_comp_hom_eq G₃ h

end BarNatan

end
