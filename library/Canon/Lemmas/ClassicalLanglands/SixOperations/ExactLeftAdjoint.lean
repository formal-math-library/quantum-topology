import Canon.Lemmas.ClassicalLanglands.DerivedAdjunction
import Canon.Lemmas.MicrolocalSheaf.KInjectiveHom
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# The right adjoint of an exact functor on derived categories

Let `F ⊣ G` be an adjunction of abelian categories with `F` exact, and suppose that every complex
in the target of `F` has a K-injective resolution.  Then the functor induced by `F` on derived
categories has a right adjoint, the right derived functor of `G`.  When `G` is fully faithful its
counit is invertible, so the cone of the unit is killed by `F`: this is restriction to an open
subspace and derived direct image from it.

## Main results

* `CategoryTheory.Adjunction.exists_derived_adjunction`.
* `CategoryTheory.Adjunction.exists_derived_adjunction_isIso_counit`.
* `CategoryTheory.Adjunction.isZero_map_cone_unit`: the cone of the unit is killed.
-/

universe w w' v v' u u'

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)

/-- Taking adjuncts of morphisms of complexes is involutive, the other way round. -/
theorem transpose_untranspose {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (ψ : (F.mapHomologicalComplex _).obj K ⟶ L) :
    transposeComplexHom adj (untransposeComplexHom adj ψ) = ψ := by
  ext n : 1
  exact Equiv.symm_apply_apply _ _

/-- Homotopic morphisms have homotopic adjuncts. -/
noncomputable def untransposeHomotopy {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    {ψ ψ' : (F.mapHomologicalComplex _).obj K ⟶ L} (h : Homotopy ψ ψ') :
    Homotopy (untransposeComplexHom adj ψ) (untransposeComplexHom adj ψ') where
  hom i j := adj.homEquiv _ _ (h.hom i j)
  zero i j hij := by
    rw [h.zero i j hij]
    change adj.homEquiv (K.X i) (L.X j) 0 = 0
    simp [Adjunction.homEquiv_unit]
  comm n := by
    have e := h.comm n
    simp only [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)] at e ⊢
    let a : F.obj (K.X (n + 1)) ⟶ L.X n := h.hom (n + 1) n
    let b : F.obj (K.X n) ⟶ L.X (n - 1) := h.hom n (n - 1)
    let p : F.obj (K.X n) ⟶ L.X n := ψ'.f n
    have e' : (show F.obj (K.X n) ⟶ L.X n from ψ.f n) =
        F.map (K.d n (n + 1)) ≫ a + b ≫ L.d (n - 1) n + p := e
    refine (congrArg (adj.homEquiv (K.X n) (L.X n)) e').trans ?_
    erw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
    change _ = K.d n (n + 1) ≫ adj.homEquiv _ _ a +
      adj.homEquiv _ _ b ≫ G.map (L.d (n - 1) n) + adj.homEquiv (K.X n) (L.X n) p
    simp only [Adjunction.homEquiv_unit, Functor.map_add, Functor.map_comp, Preadditive.comp_add,
      Category.assoc, adj.unit_naturality_assoc]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A right adjoint of an exact functor preserves K-injective complexes. -/
theorem isKInjective_map (adj : F ⊣ G) (L : CochainComplex D ℤ) [L.IsKInjective] :
    CochainComplex.IsKInjective ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) := by
  refine ⟨fun {K} φ hK ↦ ?_⟩
  have hFK : ((F.mapHomologicalComplex _).obj K).Acyclic := fun n ↦ (hK n).map F
  refine ⟨(Homotopy.ofEq (untranspose_transpose adj φ).symm).trans
    ((untransposeHomotopy adj
      (CochainComplex.IsKInjective.homotopyZero (transposeComplexHom adj φ) hFK)).trans
      (Homotopy.ofEq ?_))⟩
  ext n : 1
  change adj.homEquiv (K.X n) (L.X n) 0 = 0
  simp [Adjunction.homEquiv_unit]

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

/-- The map from the extension of the direct image of a complex to the complex, in the derived
category. -/
noncomputable def derivedCounitAt (L : CochainComplex D ℤ) :
    F.mapDerivedCategory.obj (DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj L)) ⟶
      DerivedCategory.Q.obj L :=
  F.mapDerivedCategoryFactors.hom.app _ ≫
    DerivedCategory.Q.map (transposeComplexHom adj (𝟙 ((G.mapHomologicalComplex _).obj L)))

/-- The image of a morphism followed by the counit gives the adjunct. -/
theorem map_derivedCounitAt {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (φ : K ⟶ (G.mapHomologicalComplex _).obj L) :
    F.mapDerivedCategory.map (DerivedCategory.Q.map φ) ≫ derivedCounitAt adj L =
      F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map (transposeComplexHom adj φ) := by
  have h := F.mapDerivedCategoryFactors.hom.naturality φ
  dsimp at h
  rw [derivedCounitAt, ← Category.assoc, h, Category.assoc, ← Functor.map_comp]
  congr 2
  ext n : 1
  exact (adj.homEquiv_naturality_left_symm _ _).symm.trans (congrArg _ (Category.comp_id _))

/-- For a K-injective complex `L`, composing with the counit identifies maps into the direct
image of `L` with maps into `L`. -/
theorem bijective_map_comp_derivedCounitAt (L : CochainComplex D ℤ) [L.IsKInjective]
    (X : DerivedCategory C) :
    Function.Bijective (fun g : X ⟶ DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj L) ↦
      F.mapDerivedCategory.map g ≫ derivedCounitAt adj L) := by
  have := isKInjective_map adj L
  obtain ⟨K, ⟨e⟩⟩ : ∃ K : CochainComplex C ℤ, Nonempty (DerivedCategory.Q.obj K ≅ X) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso X⟩⟩
  constructor
  · intro g g' h
    obtain ⟨φ, hφ⟩ := DerivedCategory.Q_map_surjective_of_isKInjective K _ (e.hom ≫ g)
    obtain ⟨φ', hφ'⟩ := DerivedCategory.Q_map_surjective_of_isKInjective K _ (e.hom ≫ g')
    dsimp at h hφ hφ'
    have h' : F.mapDerivedCategory.map (DerivedCategory.Q.map φ) ≫ derivedCounitAt adj L =
        F.mapDerivedCategory.map (DerivedCategory.Q.map φ') ≫ derivedCounitAt adj L := by
      rw [hφ, hφ', Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h]
    rw [map_derivedCounitAt, map_derivedCounitAt, cancel_epi] at h'
    rw [← sub_eq_zero, ← Functor.map_sub, DerivedCategory.Q_map_eq_zero_iff_of_isKInjective,
      Functor.map_sub, sub_eq_zero] at h'
    have H := HomotopyCategory.homotopyOfEq _ _ h'
    have H' : Homotopy φ φ' :=
      (Homotopy.ofEq (untranspose_transpose adj φ).symm).trans
        ((untransposeHomotopy adj H).trans (Homotopy.ofEq (untranspose_transpose adj φ')))
    have hQ := DerivedCategory.Q_map_eq_of_homotopy C H'
    rw [hφ, hφ'] at hQ
    exact (cancel_epi e.hom).1 hQ
  · intro t
    obtain ⟨ψ, hψ⟩ := DerivedCategory.Q_map_surjective_of_isKInjective
      ((F.mapHomologicalComplex _).obj K) L
      (F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map e.hom ≫ t)
    refine ⟨e.inv ≫ DerivedCategory.Q.map (untransposeComplexHom adj ψ), ?_⟩
    dsimp at hψ ⊢
    rw [Functor.map_comp, Category.assoc, map_derivedCounitAt, transpose_untranspose, hψ]
    simp [← Functor.map_comp_assoc]

/-- The derived right adjoint of an exact functor, with its values: `R Y` is the direct image of
a K-injective complex representing `Y`, and the counit is that of complexes. -/
theorem exists_derived_adjunction (adj : F ⊣ G)
    (h : ∀ L : CochainComplex D ℤ,
      ∃ (I : CochainComplex D ℤ) (i : L ⟶ I), I.IsKInjective ∧ QuasiIso i) :
    ∃ (R : DerivedCategory D ⥤ DerivedCategory C) (adj' : F.mapDerivedCategory ⊣ R),
      ∀ Y, ∃ (I : CochainComplex D ℤ) (_ : I.IsKInjective) (e : DerivedCategory.Q.obj I ≅ Y)
        (e' : R.obj Y ≅ DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj I)),
        adj'.counit.app Y = F.mapDerivedCategory.map e'.hom ≫ derivedCounitAt adj I ≫ e.hom := by
  have h' (Y : DerivedCategory D) :
      ∃ I : CochainComplex D ℤ, I.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj I ≅ Y) := by
    obtain ⟨I, i, hI, hi⟩ := h (DerivedCategory.Q.objPreimage Y)
    exact ⟨I, hI, ⟨(asIso (DerivedCategory.Q.map i)).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso Y⟩⟩
  choose I hI e using h'
  let E (X : DerivedCategory C) (Y : DerivedCategory D) :
      (F.mapDerivedCategory.obj X ⟶ Y) ≃
        (X ⟶ DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj (I Y))) :=
    ((e Y).some.homToEquiv (Z := F.mapDerivedCategory.obj X)).symm.trans (Equiv.ofBijective _
      (@bijective_map_comp_derivedCounitAt _ _ _ _ _ _ _ _ _ _ adj _ _ _ _ (I Y) (hI Y) X)).symm
  have he : ∀ X' X Y (f : X' ⟶ X) (g : F.mapDerivedCategory.obj X ⟶ Y),
      E X' Y (F.mapDerivedCategory.map f ≫ g) = f ≫ E X Y g := by
    intro X' X Y f g
    obtain ⟨g, rfl⟩ := (E X Y).symm.surjective g
    rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
    simp [E]
  refine ⟨_, Adjunction.adjunctionOfEquivRight E he, fun Y =>
    ⟨I Y, hI Y, (e Y).some, Iso.refl _, ?_⟩⟩
  simp [Adjunction.adjunctionOfEquivRight, E]

/-- **A fully faithful right adjoint stays one on derived categories**: the derived counit is
invertible. -/
theorem exists_derived_adjunction_isIso_counit (adj : F ⊣ G) [IsIso adj.counit]
    (h : ∀ L : CochainComplex D ℤ,
      ∃ (I : CochainComplex D ℤ) (i : L ⟶ I), I.IsKInjective ∧ QuasiIso i) :
    ∃ (R : DerivedCategory D ⥤ DerivedCategory C) (adj' : F.mapDerivedCategory ⊣ R),
      IsIso adj'.counit := by
  obtain ⟨R, adj', hR⟩ := exists_derived_adjunction adj h
  refine ⟨R, adj', ?_⟩
  suffices ∀ Y, IsIso (adj'.counit.app Y) from NatIso.isIso_of_isIso_app _
  intro Y
  obtain ⟨I, _, e, e', hc⟩ := hR Y
  have : ∀ n, IsIso ((transposeComplexHom adj (𝟙 ((G.mapHomologicalComplex _).obj I))).f n) :=
    fun n => by
      change IsIso ((adj.homEquiv _ _).symm (𝟙 (G.obj (I.X n))))
      rw [Adjunction.homEquiv_counit, Functor.map_id, Category.id_comp]
      infer_instance
  have := HomologicalComplex.Hom.isIso_of_components
    (transposeComplexHom adj (𝟙 ((G.mapHomologicalComplex _).obj I)))
  have : IsIso (derivedCounitAt adj I) := by
    unfold derivedCounitAt
    infer_instance
  rw [hc]
  infer_instance

omit [G.Additive] in
/-- When the derived counit is invertible, the cone of the unit is killed by the functor. -/
theorem isZero_map_cone_unit {R : DerivedCategory D ⥤ DerivedCategory C}
    (adj' : F.mapDerivedCategory ⊣ R) [IsIso adj'.counit] {X Z : DerivedCategory C}
    {p : R.obj (F.mapDerivedCategory.obj X) ⟶ Z} {q : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adj'.unit.app X) p q ∈ distTriang (DerivedCategory C)) :
    IsZero (F.mapDerivedCategory.obj Z) := by
  have : IsIso (F.mapDerivedCategory.map (adj'.unit.app X) ≫
      adj'.counit.app (F.mapDerivedCategory.obj X)) := by
    erw [adj'.left_triangle_components X]
    exact inferInstanceAs (IsIso (𝟙 (F.mapDerivedCategory.obj X)))
  have : IsIso (F.mapDerivedCategory.map (adj'.unit.app X)) :=
    IsIso.of_isIso_comp_right _ (adj'.counit.app (F.mapDerivedCategory.obj X))
  exact Triangle.isZero₃_of_isIso₁ _ (F.mapDerivedCategory.map_distinguished _ hT) this

end CategoryTheory.Adjunction
