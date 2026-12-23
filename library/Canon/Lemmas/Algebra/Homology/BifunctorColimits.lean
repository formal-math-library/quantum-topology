import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Colimits and bifunctors on complexes

The functor that a bifunctor gives on complexes in the first variable preserves the colimits that
the bifunctor preserves there in every degree of the second complex.

## Main results

* `HomologicalComplex.ι_map₂_flip_map`: the functor on the summands.
* `HomologicalComplex.mono_map₂_flip_map`: it preserves a monomorphism that the bifunctor preserves.
* `HomologicalComplex.preservesColimitsOfShape_map₂_flip`
-/

open CategoryTheory Limits

namespace HomologicalComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [HasZeroMorphisms C₁]
  [HasZeroMorphisms C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
  [∀ X₁, (F.obj X₁).PreservesZeroMorphisms] {I₁ I₂ I : Type*} {c₁ : ComplexShape I₁}
  {c₂ : ComplexShape I₂} {c : ComplexShape I} [DecidableEq I] [TotalComplexShape c₁ c₂ c]
  [∀ (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂), HasMapBifunctor K₁ K₂ F c]
  (M : HomologicalComplex C₂ c₂)

/-- The inclusions of the summands are natural in the first complex. -/
theorem ι_map₂_flip_map {K L : HomologicalComplex C₁ c₁} (f : K ⟶ L) (p : I₁) (q : I₂) (m : I)
    (h : ComplexShape.π c₁ c₂ c (p, q) = m) :
    ιMapBifunctor K M F c p q m h ≫ (((F.map₂HomologicalComplex c₁ c₂ c).flip.obj M).map f).f m =
      (F.map (f.f p)).app (M.X q) ≫ ιMapBifunctor L M F c p q m h := by
  refine (ι_mapBifunctorMap f (𝟙 M) F c p q m h).trans ?_
  rw [id_f, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The functor on complexes gives a monomorphism where the bifunctor does so on the summands, if
sums of monomorphisms are monomorphisms. -/
theorem mono_map₂_flip_map
    [∀ m, HasColimitsOfShape (Discrete ((fun i => ComplexShape.π c₁ c₂ c i) ⁻¹' {m})) D]
    [∀ m, (colim : (Discrete ((fun i => ComplexShape.π c₁ c₂ c i) ⁻¹' {m}) ⥤ D) ⥤
      D).PreservesMonomorphisms] {K L : HomologicalComplex C₁ c₁} (f : K ⟶ L)
    (hf : ∀ p q, Mono ((F.map (f.f p)).app (M.X q))) :
    Mono (((F.map₂HomologicalComplex c₁ c₂ c).flip.obj M).map f) := by
  refine mono_of_mono_f _ fun m => ?_
  let τ : Discrete.functor (fun i : (fun i => ComplexShape.π c₁ c₂ c i) ⁻¹' {m} =>
      (F.obj (K.X i.1.1)).obj (M.X i.1.2)) ⟶
        Discrete.functor fun i => (F.obj (L.X i.1.1)).obj (M.X i.1.2) :=
    Discrete.natTrans fun i => (F.map (f.f i.as.1.1)).app (M.X i.as.1.2)
  have : ∀ i, Mono (τ.app i) := fun i => hf _ _
  have : Mono τ := NatTrans.mono_of_mono_app τ
  refine (congrArg Mono ?_).mpr (colim.map_mono τ)
  refine mapBifunctor.hom_ext fun p q hpq => ?_
  exact (ι_map₂_flip_map F M f p q m hpq).trans (ι_colimMap τ ⟨⟨(p, q), hpq⟩⟩).symm

variable {J : Type*} [Category* J] [HasColimitsOfShape J C₁]

/-- The functor on complexes preserves the colimits that the bifunctor preserves degreewise. -/
theorem preservesColimitsOfShape_map₂_flip
    [∀ q, PreservesColimitsOfShape J (F.flip.obj (M.X q))] :
    PreservesColimitsOfShape J ((F.map₂HomologicalComplex c₁ c₂ c).flip.obj M) :=
  ⟨fun {G} => ⟨fun {s} hs => ⟨isColimitOfEval _ _ fun m => by
    have H : ∀ p q, IsColimit ((eval C₁ c₁ p ⋙ F.flip.obj (M.X q)).mapCocone s) :=
      fun p q => isColimitOfPreserves _ hs
    refine
      { desc := fun t => mapBifunctorDesc fun p q hpq => (H p q).desc
          { pt := t.pt
            ι :=
              { app := fun j => ιMapBifunctor (G.obj j) M F c p q m hpq ≫ t.ι.app j
                naturality := fun j j' φ => ?_ } }
        fac := fun t j => mapBifunctor.hom_ext fun p q hpq => ?_
        uniq := fun t g hg => mapBifunctor.hom_ext fun p q hpq => (H p q).hom_ext fun j => ?_ }
    · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.ι.app j')
        (ι_map₂_flip_map F M (G.map φ) p q m hpq)).symm.trans
          ((Category.assoc _ _ _).trans ?_))).trans (Category.comp_id _).symm
      exact congrArg (ιMapBifunctor (G.obj j) M F c p q m hpq ≫ ·) (t.w φ)
    · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (ι_map₂_flip_map F M (s.ι.app j) p q m hpq)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (ι_mapBifunctorDesc _ p q hpq)).trans ?_))))
      exact (H p q).fac _ j
    · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g)
        (ι_map₂_flip_map F M (s.ι.app j) p q m hpq)).symm.trans ((Category.assoc _ _ _).trans
          (congrArg (ιMapBifunctor (G.obj j) M F c p q m hpq ≫ ·) (hg j))))).trans
        ((congrArg (_ ≫ ·) (ι_mapBifunctorDesc _ p q hpq)).trans ((H p q).fac _ j)).symm⟩⟩⟩

end HomologicalComplex
