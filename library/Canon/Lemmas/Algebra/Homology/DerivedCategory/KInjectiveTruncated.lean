import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure

/-!
# Cochains into K-injective complexes with bounded cohomology

Let `L` be a K-injective cochain complex.  If the cohomology of `K` lives in degrees at most `a`
and that of `L` in degrees at least `b`, every cocycle of degree `n` with `a + n < b` is a
coboundary.  If both have cohomology in degree `0` alone, homotopy classes of maps `K ⟶ L` are the
morphisms of their cohomology in degree `0`.

## Main results

* `CochainComplex.IsKInjective.exists_δ_eq_of_isLE_of_isGE`
* `CochainComplex.IsKInjective.exists_map_eq_of_isLE_of_isGE`
* `CochainComplex.IsKInjective.nonempty_homotopy_of_homologyMap_eq`
-/

universe w v u

open CategoryTheory Limits DerivedCategory CochainComplex.HomComplex

namespace CochainComplex.IsKInjective

variable {C : Type u} [Category.{v} C] [Abelian C] {K L : CochainComplex C ℤ}

attribute [local instance] HasDerivedCategory.standard

/-- A cocycle of degree `n` from a complex with cohomology in degrees at most `a` to a K-injective
one with cohomology in degrees at least `b` is a coboundary when `a + n < b`. -/
theorem exists_δ_eq_of_isLE_of_isGE [L.IsKInjective] (a b : ℤ) [K.IsLE a] [L.IsGE b] {n : ℤ}
    (hn : a + n < b) (z : Cocycle K L n) (m : ℤ) (hm : m + 1 = n) :
    ∃ w : Cochain K L m, δ m n w = z.1 := by
  rw [← mem_coboundaries_iff z m hm, ← CohomologyClass.toHom_mk_eq_zero_iff]
  refine (Qh_map_bijective _ _).injective ?_
  rw [Functor.map_zero]
  have h₁ : DerivedCategory.TStructure.t.IsLE (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) a :=
    DerivedCategory.TStructure.t.isLE_of_iso ((quotientCompQhIso C).symm.app K) a
  have h₂ : DerivedCategory.TStructure.t.IsGE
      (Qh.obj ((HomotopyCategory.quotient _ _).obj (L⟦n⟧))) (b - n) := by
    have := DerivedCategory.TStructure.t.isGE_shift (Q.obj L) b n (b - n)
    exact DerivedCategory.TStructure.t.isGE_of_iso (X := (Q.obj L)⟦n⟧)
      ((Q.commShiftIso n).symm.app L ≪≫ (quotientCompQhIso C).symm.app (L⟦n⟧)) (b - n)
  exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ a (b - n) (by omega) h₁ h₂

variable (K) in
/-- An object with cohomology in degree `0` alone lies in the heart. -/
theorem heart_Q_obj [K.IsLE 0] [K.IsGE 0] :
    (DerivedCategory.TStructure.t : Triangulated.TStructure (DerivedCategory C)).heart
      (Q.obj K) := by
  rw [Triangulated.TStructure.mem_heart_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- Between complexes with cohomology in degree `0` alone, the target K-injective, every morphism
of cohomology in degree `0` comes from a map of complexes. -/
theorem exists_map_eq_of_isLE_of_isGE [L.IsKInjective] [K.IsLE 0] [K.IsGE 0] [L.IsLE 0] [L.IsGE 0]
    (h : K.homology 0 ⟶ L.homology 0) :
    ∃ f : K ⟶ L, HomologicalComplex.homologyMap f 0 = h := by
  let F := (DerivedCategory.TStructure.t : Triangulated.TStructure (DerivedCategory C)).heart.ι ⋙
    DerivedCategory.homologyFunctor C 0
  have : F.IsEquivalence := isEquivalence_heart_homologyFunctor
  let X : (DerivedCategory.TStructure.t :
      Triangulated.TStructure (DerivedCategory C)).heart.FullSubcategory :=
    ⟨Q.obj K, heart_Q_obj K⟩
  let Y : (DerivedCategory.TStructure.t :
      Triangulated.TStructure (DerivedCategory C)).heart.FullSubcategory :=
    ⟨Q.obj L, heart_Q_obj L⟩
  let h' : F.obj X ⟶ F.obj Y :=
    (homologyFunctorFactors C 0).hom.app K ≫ h ≫ (homologyFunctorFactors C 0).inv.app L
  obtain ⟨g, hg⟩ := F.map_surjective h' 
  obtain ⟨φ, hφ⟩ := (Qh_map_bijective _ L).surjective
    ((quotientCompQhIso C).hom.app K ≫ g.hom ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective φ
  have hQ : Q.map f = g.hom := by
    have := hφ =≫ (quotientCompQhIso C).hom.app L
    rw [quotientCompQhIso_hom_naturality] at this
    simp only [Category.assoc, Iso.inv_hom_id_app, cancel_epi] at this
    exact this.trans (Category.comp_id _)
  refine ⟨f, ?_⟩
  have hn := (homologyFunctorFactors C 0).hom.naturality f
  dsimp [F, h'] at hg hn
  rw [hQ, hg] at hn
  refine ((cancel_epi ((homologyFunctorFactors C 0).hom.app K)).1 (hn.symm.trans ?_))
  exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    ((congrArg _ ((homologyFunctorFactors C 0).inv_hom_id_app L)).trans (Category.comp_id h))))

/-- Between complexes with cohomology in degree `0` alone, the target K-injective, two maps with
the same effect on cohomology in degree `0` are homotopic. -/
theorem nonempty_homotopy_of_homologyMap_eq [L.IsKInjective] [K.IsLE 0] [K.IsGE 0] [L.IsLE 0]
    [L.IsGE 0] (f g : K ⟶ L)
    (h : HomologicalComplex.homologyMap f 0 = HomologicalComplex.homologyMap g 0) :
    Nonempty (Homotopy f g) := by
  let F := (DerivedCategory.TStructure.t : Triangulated.TStructure (DerivedCategory C)).heart.ι ⋙
    DerivedCategory.homologyFunctor C 0
  have : F.IsEquivalence := isEquivalence_heart_homologyFunctor
  let X : (DerivedCategory.TStructure.t :
      Triangulated.TStructure (DerivedCategory C)).heart.FullSubcategory :=
    ⟨Q.obj K, heart_Q_obj K⟩
  let Y : (DerivedCategory.TStructure.t :
      Triangulated.TStructure (DerivedCategory C)).heart.FullSubcategory :=
    ⟨Q.obj L, heart_Q_obj L⟩
  let f' : X ⟶ Y := ObjectProperty.homMk (Q.map f)
  let g' : X ⟶ Y := ObjectProperty.homMk (Q.map g)
  have hQ : Q.map f = Q.map g := by
    suffices f' = g' from congrArg (·.hom) this
    refine F.map_injective ?_
    refine (cancel_mono ((homologyFunctorFactors C 0).hom.app L)).1 ?_
    exact ((homologyFunctorFactors C 0).hom.naturality f).trans
      ((congrArg _ h).trans ((homologyFunctorFactors C 0).hom.naturality g).symm)
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ((Qh_map_bijective _ L).injective ?_)⟩
  rw [← cancel_mono ((quotientCompQhIso C).hom.app L), quotientCompQhIso_hom_naturality,
    quotientCompQhIso_hom_naturality, hQ]

end CochainComplex.IsKInjective
