/-
Adjunctions between exact functors on bounded coherent objects, from cohomology.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherentEndomorphisms
import Canon.Lemmas.CategoryTheory.Abelian.ZigzagExact
import Canon.Lemmas.CategoryTheory.Adjunction.OfIsIsoZigzags
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Adjunctions from the amplitudes of two exact functors

Let `F` send coherent sheaves to sheaves, and let a second exact functor in the opposite direction
have amplitude `[0, 2]`, or `[-2, 0]`, such that every coherent sheaf is a quotient of one whose
image has no cohomology in the lowest degree.  A would-be counit, respectively unit, that is
split on the images of the functors is then the counit, respectively unit, of an adjunction as
soon as there is a transformation in the other direction which is an isomorphism in the degrees
where the amplitude leaves no room for anything else.  These are the cap and the shifted cup of
Cautis and Kamnitzer, whose composite is the identity and a shift of the identity by two.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.boundedCoherentRestrict`
* `AlgebraicGeometry.GradedRingDiagram.exists_adjunction_of_counit`
* `AlgebraicGeometry.GradedRingDiagram.exists_adjunction_of_unit`
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open DerivedCategory (homologyFunctor singleFunctor)

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- An exact functor makes an epimorphism of sheaves an epimorphism in a degree of cohomology
above which the image of the kernel has none. -/
theorem epi_homology_map_single (F : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules)
    [F.CommShift ℤ] [F.IsTriangulated] {L M : X.Modules} (f : L ⟶ M) [Epi f] (n j : ℤ)
    (h : IsZero ((homologyFunctor Y.Modules (j + 1)).obj
      (F.obj ((singleFunctor X.Modules n).obj (kernel f))))) :
    Epi ((homologyFunctor Y.Modules j).map (F.map ((singleFunctor X.Modules n).map f))) := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f) }
  let hS' := hS.map_of_exact (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) n)
  have hT := F.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS')
  let e := DerivedCategory.singleFunctorIsoCompQ X.Modules n
  have : Epi ((homologyFunctor Y.Modules j).map (F.map (DerivedCategory.Q.map
      ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) n).map f)))) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT j (j + 1) rfl).2
      ((h.of_iso ((homologyFunctor Y.Modules (j + 1)).mapIso (F.mapIso (e.app _).symm))).eq_of_tgt
        _ _)
  have := (MorphismProperty.epimorphisms Y.Modules).arrow_mk_iso_iff
    (Arrow.isoMk ((homologyFunctor Y.Modules j).mapIso (F.mapIso (e.app L)))
      ((homologyFunctor Y.Modules j).mapIso (F.mapIso (e.app M)))
      (by
        simp only [Functor.mapIso_hom, Arrow.mk_hom, ← Functor.map_comp]
        exact congrArg (homologyFunctor Y.Modules j).map ((F.map_comp _ _).symm.trans
          ((congrArg F.map (e.hom.naturality f).symm).trans (F.map_comp _ _)))))
    (f := (homologyFunctor Y.Modules j).map (F.map ((singleFunctor X.Modules n).map f)))
    (g := (homologyFunctor Y.Modules j).map (F.map (DerivedCategory.Q.map
      ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) n).map f))))
  exact this.2 ‹_›

/-- The restriction to bounded coherent objects of a functor that preserves them. -/
abbrev boundedCoherentRestrict (F : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules)
    (hF : ∀ A, isBoundedCoherent X A → isBoundedCoherent Y (F.obj A)) :
    BoundedCoherentDerived X ⥤ BoundedCoherentDerived Y :=
  ObjectProperty.lift (isBoundedCoherent Y) ((isBoundedCoherent X).ι ⋙ F)
    fun A => hF _ A.property

variable [IsNoetherianFlat X] [IsNoetherianFlat Y]
  (F : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules) [F.CommShift ℤ] [F.IsTriangulated]
  (R : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules) [R.CommShift ℤ] [R.IsTriangulated]
  (hF : ∀ A, isBoundedCoherent X A → isBoundedCoherent Y (F.obj A))
  (hR : ∀ B, isBoundedCoherent Y B → isBoundedCoherent X (R.obj B))

/-- **A counit from amplitudes.**  If `F` keeps sheaves in their degree and `R` has amplitude
`[0, 2]`, with enough coherent sheaves whose images have no cohomology in degree zero, then a
transformation `R ⋙ F ⟶ 𝟭` that is split after `F` and `R` is the counit of an adjunction, given
one `𝟭 ⟶ F ⋙ R` that is epi in cohomology wherever the amplitude forces it. -/
theorem exists_adjunction_of_counit (η : 𝟭 _ ⟶ boundedCoherentRestrict F hF ⋙ boundedCoherentRestrict R hR) (ε : boundedCoherentRestrict R hR ⋙ boundedCoherentRestrict F hF ⟶ 𝟭 _)
    (hF₀ : ∀ (M : X.Modules), IsCoherent M → ∀ n j : ℤ, j ≠ n →
      IsZero ((homologyFunctor Y.Modules j).obj (F.obj ((singleFunctor X.Modules n).obj M))))
    (hR₀ : ∀ (N : Y.Modules), IsCoherent N → ∀ n j : ℤ, j < n ∨ n + 2 < j →
      IsZero ((homologyFunctor X.Modules j).obj (R.obj ((singleFunctor Y.Modules n).obj N))))
    (hcover : ∀ (N : Y.Modules), IsCoherent N → ∃ (L : Y.Modules) (f : L ⟶ N),
      IsCoherent L ∧ Epi f ∧ ∀ n : ℤ,
        IsZero ((homologyFunctor X.Modules n).obj (R.obj ((singleFunctor Y.Modules n).obj L))))
    (hη₁ : ∀ (M : X.Modules) (hM : IsCoherent M) (n : ℤ),
      Epi ((homologyFunctor Y.Modules n).map
        (F.map (η.app ⟨_, isBoundedCoherent_singleFunctor hM n⟩).hom)))
    (hη₂ : ∀ (B : BoundedCoherentDerived Y) (j : ℤ),
      IsZero ((homologyFunctor X.Modules (j - 2)).obj (R.obj B.obj)) →
        Epi ((homologyFunctor X.Modules j).map (η.app ((boundedCoherentRestrict R hR).obj B)).hom))
    (hε₁ : ∀ A, IsSplitEpi (ε.app ((boundedCoherentRestrict F hF).obj A)))
    (hε₂ : ∀ B, IsSplitEpi ((boundedCoherentRestrict R hR).map (ε.app B))) :
    ∃ adj : boundedCoherentRestrict F hF ⊣ boundedCoherentRestrict R hR, adj.counit = ε := by
  let t₁ : (isBoundedCoherent X).ι ⋙ F ⟶ (isBoundedCoherent X).ι ⋙ F :=
    Functor.whiskerRight (Functor.whiskerRight η (boundedCoherentRestrict F hF) ≫ Functor.whiskerLeft (boundedCoherentRestrict F hF) ε)
      (isBoundedCoherent Y).ι
  let t₂ : (isBoundedCoherent Y).ι ⋙ R ⟶ (isBoundedCoherent Y).ι ⋙ R :=
    Functor.whiskerRight (Functor.whiskerLeft (boundedCoherentRestrict R hR) η ≫ Functor.whiskerRight ε (boundedCoherentRestrict R hR))
      (isBoundedCoherent X).ι
  have z₁ : ∀ A, IsIso (t₁.app A) := by
    refine isIso_app_of_epi_or_isSplitMono_homology hF t₁ fun M hM n j => Or.inl ?_
    by_cases hj : j = n
    · subst hj
      have := hη₁ M hM j
      have := hε₁ ⟨_, isBoundedCoherent_singleFunctor hM j⟩
      show Epi ((homologyFunctor Y.Modules j).map (F.map
        (η.app ⟨_, isBoundedCoherent_singleFunctor hM j⟩).hom ≫
        (isBoundedCoherent Y).ι.map (ε.app ((boundedCoherentRestrict F hF).obj ⟨_, isBoundedCoherent_singleFunctor hM j⟩))))
      rw [Functor.map_comp]
      exact epi_comp _ _
    · exact ⟨fun g h _ => (hF₀ M hM n j hj).eq_of_src g h⟩
  have z₂ : ∀ B, IsIso (t₂.app B) := by
    have hepi : ∀ (N : Y.Modules) (hN : IsCoherent N) (n j : ℤ),
        IsZero ((homologyFunctor X.Modules (j - 2)).obj
          (R.obj ((singleFunctor Y.Modules n).obj N))) →
        Epi ((homologyFunctor X.Modules j).map
          (t₂.app ⟨_, isBoundedCoherent_singleFunctor hN n⟩)) := by
      intro N hN n j hj
      have := hη₂ ⟨_, isBoundedCoherent_singleFunctor hN n⟩ j hj
      have := hε₂ ⟨_, isBoundedCoherent_singleFunctor hN n⟩
      show Epi ((homologyFunctor X.Modules j).map
        ((η.app ((boundedCoherentRestrict R hR).obj ⟨_, isBoundedCoherent_singleFunctor hN n⟩)).hom ≫
        (isBoundedCoherent X).ι.map ((boundedCoherentRestrict R hR).map (ε.app ⟨_, isBoundedCoherent_singleFunctor hN n⟩))))
      rw [Functor.map_comp]
      exact epi_comp _ _
    refine isIso_app_of_epi_or_isSplitMono_homology hR t₂ fun N hN n j => Or.inl ?_
    by_cases hj : j = n + 2
    · subst hj
      obtain ⟨L, f, hL, hf, hL₀⟩ := hcover N hN
      have hK : IsCoherent (kernel f) := IsCoherent.kernel
        (S := ShortComplex.mk (kernel.ι f) f (kernel.condition f))
        (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)) hL hN
      have := epi_homology_map_single R f n (n + 2) (hR₀ _ hK n _ (by omega))
      have := hepi L hL n (n + 2) (by rw [show n + 2 - 2 = n by ring]; exact hL₀ n)
      exact epi_homology_app_of_cover t₂ hL hN f n (n + 2)
    by_cases hj' : n ≤ j ∧ j < n + 2
    · exact hepi N hN n j (hR₀ N hN n _ (by omega))
    · exact ⟨fun g h _ => (hR₀ N hN n j (by omega)).eq_of_src g h⟩
  refine ⟨Adjunction.ofIsIsoZigzags η ε (fun A => ?_) (fun B => ?_),
    Adjunction.ofIsIsoZigzags_counit η ε _ _⟩
  · exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (isBoundedCoherent Y).ι (z₁ A) _
  · exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (isBoundedCoherent X).ι (z₂ B) _

/-- **A unit from amplitudes.**  If `F` keeps sheaves in their degree and `R` has amplitude
`[-2, 0]`, with enough coherent sheaves whose images have no cohomology in the lowest degree,
then a transformation `𝟭 ⟶ R ⋙ F` that is split after `F` and `R`, the latter naturally, is the
unit of an adjunction, given one `F ⋙ R ⟶ 𝟭` whose kernel lies two degrees down. -/
theorem exists_adjunction_of_unit (η : 𝟭 _ ⟶ boundedCoherentRestrict R hR ⋙ boundedCoherentRestrict F hF) (ε : boundedCoherentRestrict F hF ⋙ boundedCoherentRestrict R hR ⟶ 𝟭 _)
    (T : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules) [T.CommShift ℤ] [T.IsTriangulated]
    (k : (isBoundedCoherent X).ι ⋙ T ⟶ (boundedCoherentRestrict F hF ⋙ boundedCoherentRestrict R hR) ⋙ (isBoundedCoherent X).ι)
    (r : ((boundedCoherentRestrict R hR ⋙ boundedCoherentRestrict F hF) ⋙ boundedCoherentRestrict R hR) ⋙ (isBoundedCoherent X).ι ⟶ boundedCoherentRestrict R hR ⋙ (isBoundedCoherent X).ι)
    (hF₀ : ∀ (M : X.Modules), IsCoherent M → ∀ n j : ℤ, j ≠ n →
      IsZero ((homologyFunctor Y.Modules j).obj (F.obj ((singleFunctor X.Modules n).obj M))))
    (hR₀ : ∀ (N : Y.Modules), IsCoherent N → ∀ n j : ℤ, j < n - 2 ∨ n < j →
      IsZero ((homologyFunctor X.Modules j).obj (R.obj ((singleFunctor Y.Modules n).obj N))))
    (hcover : ∀ (N : Y.Modules), IsCoherent N → ∃ (L : Y.Modules) (f : L ⟶ N),
      IsCoherent L ∧ Epi f ∧ ∀ n : ℤ, IsZero ((homologyFunctor X.Modules (n - 2)).obj
        (R.obj ((singleFunctor Y.Modules n).obj L))))
    (hT : ∀ (A : BoundedCoherentDerived X) (j : ℤ),
      IsZero ((homologyFunctor X.Modules (j + 2)).obj A.obj) →
        IsZero ((homologyFunctor X.Modules j).obj (T.obj A.obj)))
    (hε₁ : ∀ (M : X.Modules) (hM : IsCoherent M) (n : ℤ),
      IsIso ((homologyFunctor Y.Modules n).map
        (F.map (ε.app ⟨_, isBoundedCoherent_singleFunctor hM n⟩).hom)))
    (hk : ∀ A, k.app A ≫ (ε.app A).hom = 0)
    (hε₂ : ∀ (A : BoundedCoherentDerived X) (j : ℤ),
      (ShortComplex.mk ((homologyFunctor X.Modules j).map (k.app A))
        ((homologyFunctor X.Modules j).map (ε.app A).hom)
        (by rw [← Functor.map_comp, hk, Functor.map_zero])).Exact)
    (hε₃ : ∀ (A : BoundedCoherentDerived X) (j : ℤ),
      IsZero ((homologyFunctor X.Modules (j + 1)).obj (T.obj A.obj)) →
        Epi ((homologyFunctor X.Modules j).map (ε.app A).hom))
    (hη₁ : ∀ A, IsSplitMono (η.app ((boundedCoherentRestrict F hF).obj A)))
    (hr : ∀ B, ((boundedCoherentRestrict R hR).map (η.app B)).hom ≫ r.app B = 𝟙 _) :
    ∃ adj : boundedCoherentRestrict R hR ⊣ boundedCoherentRestrict F hF, adj.unit = η := by
  let t₁ : (isBoundedCoherent X).ι ⋙ F ⟶ (isBoundedCoherent X).ι ⋙ F :=
    Functor.whiskerRight (Functor.whiskerLeft (boundedCoherentRestrict F hF) η ≫ Functor.whiskerRight ε (boundedCoherentRestrict F hF))
      (isBoundedCoherent Y).ι
  let t₂ : (isBoundedCoherent Y).ι ⋙ R ⟶ (isBoundedCoherent Y).ι ⋙ R :=
    Functor.whiskerRight (Functor.whiskerRight η (boundedCoherentRestrict R hR) ≫ Functor.whiskerLeft (boundedCoherentRestrict R hR) ε)
      (isBoundedCoherent X).ι
  have z₁ : ∀ A, IsIso (t₁.app A) := by
    refine isIso_app_of_epi_or_isSplitMono_homology hF t₁ fun M hM n j => ?_
    by_cases hj : j = n
    · subst hj
      refine Or.inr ?_
      have := hε₁ M hM j
      have := hη₁ ⟨_, isBoundedCoherent_singleFunctor hM j⟩
      show IsSplitMono ((homologyFunctor Y.Modules j).map ((isBoundedCoherent Y).ι.map
        (η.app ((boundedCoherentRestrict F hF).obj ⟨_, isBoundedCoherent_singleFunctor hM j⟩)) ≫
        F.map (ε.app ⟨_, isBoundedCoherent_singleFunctor hM j⟩).hom))
      rw [Functor.map_comp]
      infer_instance
    · exact Or.inl ⟨fun g h _ => (hF₀ M hM n j hj).eq_of_src g h⟩
  have z₂ : ∀ B, IsIso (t₂.app B) := by
    refine isIso_app_of_epi_or_isSplitMono_homology hR t₂ fun N hN n j => ?_
    by_cases hj' : n - 2 ≤ j ∧ j ≤ n
    swap
    · exact Or.inl ⟨fun g h _ => (hR₀ N hN n j (by omega)).eq_of_src g h⟩
    refine Or.inr ?_
    let B : BoundedCoherentDerived Y := ⟨_, isBoundedCoherent_singleFunctor hN n⟩
    have hepi := hε₃ ((boundedCoherentRestrict R hR).obj B) j (hT ((boundedCoherentRestrict R hR).obj B) _ (hR₀ N hN n _ (by omega)))
    show IsSplitMono ((homologyFunctor X.Modules j).map
      (((boundedCoherentRestrict R hR).map (η.app B)).hom ≫ (ε.app ((boundedCoherentRestrict R hR).obj B)).hom))
    rw [Functor.map_comp]
    refine (hε₂ ((boundedCoherentRestrict R hR).obj B) j).isSplitMono_comp_g_of_retraction _
      ((homologyFunctor X.Modules j).map (r.app B))
      (by rw [← Functor.map_comp, hr, CategoryTheory.Functor.map_id]) ?_
    by_cases hj : j = n - 2
    swap
    · exact (hT ((boundedCoherentRestrict R hR).obj B) _ (hR₀ N hN n _ (by omega))).eq_of_src _ _
    subst hj
    -- the composite is natural in `N`, from a right exact functor to one killing a cover
    obtain ⟨L, f, hL, hf, hL₀⟩ := hcover N hN
    have hK : IsCoherent (kernel f) := IsCoherent.kernel
      (S := ShortComplex.mk (kernel.ι f) f (kernel.condition f))
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)) hL hN
    let φ : (⟨_, isBoundedCoherent_singleFunctor hL n⟩ : BoundedCoherentDerived Y) ⟶ B :=
      ObjectProperty.homMk ((singleFunctor Y.Modules n).map f)
    let σ := Functor.whiskerRight (Functor.whiskerLeft (boundedCoherentRestrict R hR) k ≫ r)
      (homologyFunctor X.Modules (n - 2))
    have : Epi (((boundedCoherentRestrict R hR ⋙ (isBoundedCoherent X).ι ⋙ T) ⋙
        homologyFunctor X.Modules (n - 2)).map φ) := epi_homology_map_single (R ⋙ T) f n (n - 2)
      (hT ⟨_, hR _ (isBoundedCoherent_singleFunctor hK n)⟩ _ (hR₀ _ hK n _ (by omega)))
    have hσ : σ.app B = 0 := NatTrans.app_eq_zero_of_epi σ φ (hL₀ n)
    exact ((homologyFunctor X.Modules (n - 2)).map_comp _ _).symm.trans hσ
  refine ⟨Adjunction.ofIsIsoZigzags' η ε (fun B => ?_) (fun A => ?_),
    Adjunction.ofIsIsoZigzags'_unit η ε _ _⟩
  · exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (isBoundedCoherent X).ι (z₂ B) _
  · exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (isBoundedCoherent Y).ι (z₁ A) _

end AlgebraicGeometry.GradedRingDiagram
