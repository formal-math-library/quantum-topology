import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.DerivedGeometry.FlatDescent.Conerve
import Canon.Lemmas.DerivedGeometry.FlatDescent.ExtensionSections
import Canon.Lemmas.DerivedGeometry.FlatDescent.LimitCone
import Canon.Lemmas.DerivedGeometry.FlatDescent.SectionsClauses
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexFlatness

/-!
# Sections of modules over a Čech conerve of a faithfully flat map

Let `X` be an augmented Čech conerve of a faithfully flat map of semifree algebras.  The maps of
algebras of a diagram of modules over `X` are read on the arrows of `X`, so coCartesian sections
of single modules over `X` are limit cones, and those over its restriction to the simplex category
extend to the augmentation.  Hence restriction and evaluation at the augmentation are symmetric
monoidal equivalences.

## Main results

* `DerivedGeometry.IsReadOn.zeroHomologyMap_comp`: the rings `H₀` of read maps are functorial.
* `DerivedGeometry.isLimitCone_of_conerve`, `DerivedGeometry.exists_extension_of_conerve`.
* `DerivedGeometry.sections_clauses_of_conerve`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  CoherentNerve CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]
  {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k}

namespace IsReadOn

/-- The map of algebras of an arrow of a diagram of modules over `X` is read there. -/
theorem algebraHom {P : Type u} [Category.{u} P] (D : ModuleDiagram k P)
    (F : P ⥤ AsSmall.{u + 1} AugmentedSimplexCategory)
    (hD : ∀ x : ComposableArrows P 1,
      (moduleFamilyToAlgebra k).app (op ⦋1⦌) (D.simplex x) = X.app (op ⦋1⦌) (x ⋙ F))
    {p q : P} (a : p ⟶ q) :
    IsReadOn X (AsSmall.down.map (F.map a)) (D.algebraHom a) := by
  have e : ComposableArrows.mk₁ a ⋙ F =
      ComposableArrows.mk₁ (AsSmall.up.map (AsSmall.down.map (F.map a))) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (X.app (op ⦋1⦌)) e).symm.trans
    ((hD _).symm.trans (D.toAlgebra_simplex_mk₁ a))

variable [Algebra ℚ k] {x y z : AugmentedSimplexCategory} {g : x ⟶ y} {g' : y ⟶ z}
  {g'' : x ⟶ z} {A B C : (semifreeAlgebras k).Obj} {f : A.1 ⟶ B.1} {f' : B.1 ⟶ C.1}
  {f'' : A.1 ⟶ C.1}

/-- The rings `H₀` of maps read on composable arrows compose. -/
theorem zeroRingMap_comp (hf : IsReadOn X g f) (hf' : IsReadOn X g' f')
    (hf'' : IsReadOn X g'' f'') (hg : g ≫ g' = g'') :
    zeroRingMap f ≫ zeroRingMap f' = zeroRingMap f'' := by
  obtain ⟨eA, eB, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf.arrow_eq
  obtain ⟨_, eC, e'⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf'.arrow_eq
  obtain ⟨_, _, e''⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf''.arrow_eq
  subst hg
  rw [Functor.map_comp, Functor.map_comp, e, e'] at e''
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at e''
  have h := (cancel_epi (eqToHom eA)).1 e''
  rw [← Category.assoc, cancel_mono] at h
  rw [← classesZeroRing_map_homOfMap f, ← classesZeroRing_map_homOfMap f',
    ← classesZeroRing_map_homOfMap f'', ← h, Functor.map_comp]
  rfl

/-- The homology algebras of degree zero of maps read on composable arrows compose. -/
theorem zeroHomologyMap_comp (hf : IsReadOn X g f) (hf' : IsReadOn X g' f')
    (hf'' : IsReadOn X g'' f'') (hg : g ≫ g' = g'') (r : A.1.zeroHomology) :
    zeroHomologyMap f' (zeroHomologyMap f r) = zeroHomologyMap f'' r := by
  refine (zeroClassEquiv C.1).injective ?_
  rw [zeroClassEquiv_zeroHomologyMap, zeroClassEquiv_zeroHomologyMap,
    zeroClassEquiv_zeroHomologyMap]
  exact congrArg (fun φ : zeroRing A.1 ⟶ zeroRing C.1 => φ.hom (zeroClassEquiv A.1 r))
    (zeroRingMap_comp hf hf' hf'' hg)

end IsReadOn

/-- Faithful flatness on `H₀` is faithful flatness of the map of homology algebras. -/
theorem faithfullyFlat_zeroHomologyMap {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (hf : (homologyZeroMap f).FaithfullyFlat) : (zeroHomologyMap f).toRingHom.FaithfullyFlat := by
  have h : (zeroHomologyMap f).toRingHom = ((zeroClassEquiv B).symm.toRingHom.comp
      (homologyZeroMap f)).comp (zeroClassEquiv A).toRingHom :=
    RingHom.ext fun r => ((zeroClassEquiv B).symm_apply_eq.2
      (zeroClassEquiv_zeroHomologyMap f r).symm).symm
  rw [h]
  exact RingHom.FaithfullyFlat.respectsIso.2 _ _ (RingHom.FaithfullyFlat.respectsIso.1 _ _ hf)

variable [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1}
  (hX : IsAugmentedCechConerve (algebraEdge φ) X) (hφ : IsFaithfullyFlatMap φ)
include hX hφ

omit [Algebra ℚ k] hX in
/-- A faithfully flat map is flat. -/
theorem isFlatMap_of_isFaithfullyFlatMap : IsFlatMap φ :=
  ⟨RingHom.FaithfullyFlat.flat hφ.1, hφ.2⟩

/-- CoCartesian sections of single modules over a conerve of a faithfully flat map are limit
cones. -/
theorem isLimitCone_of_conerve
    (c : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶
      (singleModules k : SSet.{u + 1}))
    (hc : c ≫ singleModulesProj k = augmentedNerveIso.hom ≫ X)
    (he : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c.app _ e).1) :
    ConeCylinder.IsLimitCone (singleModulesProj k) c := by
  let D := ModuleDiagram.ofSection (WithInitial.map ofSmallSimplices.{u}) c
  let F : WithInitial SmallSimplex.{u} ⥤ AsSmall.{u + 1} AugmentedSimplexCategory :=
    WithInitial.map ofSmallSimplices ⋙ augmentedSimplices
  have hread : ∀ {p q : WithInitial SmallSimplex.{u}} (a : p ⟶ q),
      IsReadOn X (AsSmall.down.map (F.map a)) (D.algebraHom a) := fun a =>
    IsReadOn.algebraHom D F (fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋1⦌))
        (x ⋙ WithInitial.map ofSmallSimplices)) a
  have hflat := isFlatMap_of_isFaithfullyFlatMap hφ
  refine isLimitCone_of_quasiIso (toSmallSimplices.{u}) ofSmallSimplices rfl c D (fun x => rfl) ?_
  have h0 : ∀ n : ℕ, IsReadOn X
      (WithInitial.starInitial.to (WithInitial.of ⦋n⦌) :
        (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋n⦌)
      (D.algebraHom (ModuleDiagram.augmentationArrow ⦋n⦌)) := fun n =>
    hread (ModuleDiagram.augmentationArrow ⦋n⦌)
  have h1 : ∀ n : ℕ, IsReadOn X
      (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ (0 : Fin (n + 2))))
      (D.algebraHom (ModuleDiagram.simplexArrow WithInitial.incl
        (SimplexCategory.δ (0 : Fin (n + 2))))) := fun n =>
    hread (ModuleDiagram.simplexArrow WithInitial.incl (SimplexCategory.δ (0 : Fin (n + 2))))
  have h2 : ∀ n : ℕ, IsReadOn X
      (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0))
      (D.algebraHom (ModuleDiagram.simplexArrow WithInitial.incl
        (ModuleDiagram.firstVertex (n + 1)))) := fun n =>
    hread (ModuleDiagram.simplexArrow WithInitial.incl (ModuleDiagram.firstVertex (n + 1)))
  exact ModuleDiagram.isQuasiIsoAtVertices_apexConeMap_of_isFlatMap D
    ⟨faithfullyFlat_of_isReadOn_augmentation hX hflat hφ.1 (h0 0),
      (isFlatMap_of_isReadOn_augmentation hX hflat (h0 0)).2⟩
    (fun n => isFlatMap_of_isReadOn_δ hX hflat (h1 n))
    (fun n => isPushout_zeroRing_of_isReadOn hX hflat (h0 0) (h0 n) (h2 n) (h1 n))
    fun x => he _

variable (hR : X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R)
include hR

/-- CoCartesian sections of single modules over the cosimplicial object extend to the
augmentation. -/
theorem exists_extension_of_conerve
    (c : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ (singleModules k : SSet.{u + 1}))
    (hc : c ≫ singleModulesProj k = ConeCylinder.inclMap _ ≫ augmentedNerveIso.hom ≫ X)
    (he : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c.app _ e).1) :
    ∃ c' : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶
        (singleModules k : SSet.{u + 1}),
      ConeCylinder.inclMap _ ≫ c' = c ∧ c' ≫ singleModulesProj k = augmentedNerveIso.hom ≫ X ∧
        ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c'.app _ e).1 := by
  refine exists_extension_section X R hR hc he fun K g hg p => ?_
  let D := sectionDiagram c
  let Y := sectionAlgebraCone X hc R hR
  let F : WithInitial SmallSimplex.{u} ⥤ AsSmall.{u + 1} AugmentedSimplexCategory :=
    WithInitial.map ofSmallSimplices ⋙ augmentedSimplices
  have hflat := isFlatMap_of_isFaithfullyFlatMap hφ
  have hread : ∀ {p q : SmallSimplex.{u}} (a : p ⟶ q),
      IsReadOn X (AsSmall.down.map ((WithInitial.incl ⋙ F).map a)) (D.algebraHom a) := fun a =>
    IsReadOn.algebraHom D (WithInitial.incl ⋙ F) (fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋1⦌)) (x ⋙ ofSmallSimplices)) a
  choose f hf _ _ using fun p => Y.exists_apexPairHom g p
  let s : ∀ p, R.1 ⟶ (D.pair p).alg.1 := fun p => SemifreePair.algMap (f p)
  have hedge : ∀ p, Y.simplex (ComposableArrows.mk₁
      (WithInitial.starInitial.to (WithInitial.of p))) = (algebraEdge (s p)).edge := fun p =>
    (Y.algebra_extension g _).symm.trans
      ((congrArg ((moduleFamilyToAlgebra k).app _) (hf p).symm).trans
        (SemifreePair.moduleFamilyToAlgebra_edge (f p)))
  have hs : ∀ p, IsReadOn X
      (AsSmall.down.map (F.map (WithInitial.starInitial.to (WithInitial.of p)))) (s p) := fun p => by
    refine Eq.trans ?_ (hedge p)
    exact congrArg (X.app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  let h : D.DescentSystem (𝟭 _) R.1.zeroHomology :=
    { scalars := fun Δ => (zeroHomologyMap (s (AsSmall.up.obj Δ))).toRingHom
      zeroMap_scalars := fun {Δ Δ'} a r =>
        IsReadOn.zeroHomologyMap_comp (hs _) (hread _) (hs _)
          (WithInitial.starInitial.hom_ext _ _) r
      isPushout := fun n =>
        isPushout_zeroHomology_of_isReadOn hX hflat (hs _) (hs _) (hread _) (hread _)
      isSemilinearBaseChange_δ_zero := fun n e => D.isSemilinearBaseChange_homologyMap _
        (isFlatMap_of_isReadOn_δ hX hflat (hread _)) (he _) e }
  exact ModuleDiagram.AlgebraCone.isCoCartesianEdge_extension Y g (fun σ => he _) h
    (faithfullyFlat_zeroHomologyMap _
      (faithfullyFlat_of_isReadOn_augmentation hX hflat hφ.1 (hs _)))
    (isFlatMap_of_isReadOn_augmentation hX hflat (hs _)) (hedge (smallSimplex 0)) rfl
    hg.quasiIsomorphisms _

/-- **Descent along a faithfully flat map**: the symmetric monoidal equivalences between modules
over the value at the augmentation, coCartesian sections over the conerve and those over its
restriction to the simplex category. -/
theorem sections_clauses_of_conerve :
    let q := moduleFamilyProj k
    let g := X ▷ NFin.{u + 1}
    let ι := nerveMap ((AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up) :
      AsSmall.{u + 1} SimplexCategory ⥤ AsSmall.{u + 1} AugmentedSimplexCategory)
    IsSymmetricMonoidal (coCartesianSectionsProj q g) ∧
      IsSymmetricMonoidal (coCartesianSectionsProj q (ι ▷ NFin.{u + 1} ≫ g)) ∧
      IsSymMonFunctor (coCartesianSectionsProj q g)
        (coCartesianSectionsProj q (ι ▷ NFin.{u + 1} ≫ g))
        (coCartesianSectionsRestrict q g ι) ∧
      InfinityCat.IsEquivalence (coCartesianSectionsRestrict q g ι) ∧
      ∃ e : (coCartesianSections q g : SSet.{u + 1}) ⟶ Mod (algebraVertex R),
        e ≫ (Mod (algebraVertex R)).ι = coCartesianSectionsEval q g
            (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) ∧
          IsSymMonFunctor (coCartesianSectionsProj q g) (modProj (algebraVertex R)) e ∧
          InfinityCat.IsEquivalence e :=
  sections_clauses_of_cones R X hR (fun c hc he => isLimitCone_of_conerve hX hφ c hc he)
    fun c hc he => exists_extension_of_conerve hX hφ hR c hc he

end DerivedGeometry

end
