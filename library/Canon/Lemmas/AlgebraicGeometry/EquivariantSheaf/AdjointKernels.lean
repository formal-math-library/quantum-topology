/-
Adjoint kernels from triangles of kernels.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistAdd
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ZigzagCriteria
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Adjoint kernels from triangles of kernels

Let a kernel `G` move sheaves to sheaves and a kernel `Q` in the other direction have amplitude
`[0, 2]`, or `[-2, 0]`.  If a morphism of kernels from the identity to the composite of one order
has as third object a twist of the identity two degrees up, then a morphism from the composite of
the other order to the identity whose transform is split after `G` and after `Q` has as transform
the counit of an adjunction, and dually for a unit.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.exists_counit_of_kernels`
* `AlgebraicGeometry.GradedRingDiagram.exists_unit_of_kernels`
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open DerivedCategory (homologyFunctor singleFunctor)

section TwistShift

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- The cohomology of a twisted shift, naturally. -/
def homologyTwistShiftIso (c s j i : ℤ) (h : s + j = i) :
    (X.derivedTwist c ⋙ shiftFunctor _ s) ⋙ homologyFunctor X.Modules j ≅
      homologyFunctor X.Modules i ⋙ X.twist c :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((homologyFunctor X.Modules 0).shiftIso s j i h) ≪≫
    (X.twist c).mapDerivedHomologyIso i

/-- A twisted shift has no cohomology in a degree if the object has none in the moved degree. -/
theorem isZero_homology_twist_shift {A : DerivedCategory X.Modules} (c s j i : ℤ) (h : s + j = i)
    (hA : IsZero ((homologyFunctor X.Modules i).obj A)) :
    IsZero ((homologyFunctor X.Modules j).obj (((X.derivedTwist c).obj A)⟦s⟧)) :=
  ((X.twist c).map_isZero hA).of_iso ((homologyTwistShiftIso c s j i h).app A)

end TwistShift

/-- An isomorphism on either side keeps a split epimorphism. -/
theorem isSplitEpi_comp_comp {C : Type*} [Category C] {W X Y Z : C} (e : W ⟶ X) [IsIso e]
    {f : X ⟶ Y} (hf : IsSplitEpi f) (e' : Y ⟶ Z) [IsIso e'] : IsSplitEpi (e ≫ f ≫ e') :=
  IsSplitEpi.mk' ⟨inv e' ≫ section_ f ≫ inv e, by simp⟩

/-- An isomorphism on either side keeps a split monomorphism. -/
theorem isSplitMono_comp_comp {C : Type*} [Category C] {W X Y Z : C} (e : W ⟶ X) [IsIso e]
    {f : X ⟶ Y} (hf : IsSplitMono f) (e' : Y ⟶ Z) [IsIso e'] : IsSplitMono (e ≫ f ≫ e') :=
  IsSplitMono.mk' ⟨inv e' ≫ retraction f ≫ inv e, by simp⟩

/-- The composite of two conjugated maps is zero if that of the maps is. -/
theorem conj_comp_conj_eq_zero {C : Type*} [Category C] [HasZeroMorphisms C] {X X' Y Y' Z Z' : C}
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0) :
    (a.inv ≫ f ≫ b.hom) ≫ b.inv ≫ g ≫ c.hom = 0 := by
  simp [reassoc_of% h]

/-- Conjugation keeps exactness in cohomology. -/
theorem exact_map_conj {C A : Type*} [Category C] [Category A] [Preadditive A]
    [HasZeroMorphisms C] (H : C ⥤ A) {X X' Y Y' Z Z' : C} (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    {f : X ⟶ Y} {g : Y ⟶ Z} {w : H.map f ≫ H.map g = 0}
    (h : (ShortComplex.mk (H.map f) (H.map g) w).Exact)
    (w' : H.map (a.inv ≫ f ≫ b.hom) ≫ H.map (b.inv ≫ g ≫ c.hom) = 0) :
    (ShortComplex.mk (H.map (a.inv ≫ f ≫ b.hom)) (H.map (b.inv ≫ g ≫ c.hom)) w').Exact :=
  ShortComplex.exact_of_iso (ShortComplex.isoMk (H.mapIso a) (H.mapIso b) (H.mapIso c)
    (by dsimp; rw [← H.map_comp, Iso.hom_inv_id_assoc, H.map_comp])
    (by dsimp; rw [← H.map_comp, Iso.hom_inv_id_assoc, H.map_comp])) h

/-- A retraction after conjugation. -/
theorem map_conj_comp_retraction {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {V W W' Z : C} (u : W ≅ V) (c : W' ≅ Z) {b : W ⟶ W'} {r : F.obj W' ⟶ F.obj W}
    (h : F.map b ≫ r = 𝟙 _) :
    F.map (u.inv ≫ b ≫ c.hom) ≫ F.map c.inv ≫ r ≫ F.map u.hom = 𝟙 _ := by
  simp only [F.map_comp, Category.assoc]
  rw [← F.map_comp_assoc c.hom, c.hom_inv_id, F.map_id, Category.id_comp, reassoc_of% h,
    ← F.map_comp, u.inv_hom_id, F.map_id]

variable {ι κ : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ] [Fintype κ]
  [Nonempty κ] {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Y : GradedRingDiagram {s : Finset κ // s.Nonempty}} [IsNoetherianFlat X] [IsNoetherianFlat Y]
  (G : DerivedCategory (X.prod Y).Modules) (Q : DerivedCategory (Y.prod X).Modules)
  (hF : ∀ A, isBoundedCoherent X A → isBoundedCoherent Y (((fourierMukai X Y).obj G).obj A))
  (hR : ∀ B, isBoundedCoherent Y B → isBoundedCoherent X (((fourierMukai Y X).obj Q).obj B))
  {OX KX TX : DerivedCategory (X.prod X).Modules} {OY KY : DerivedCategory (Y.prod Y).Modules}
  (cX : (isBoundedCoherent X).ι ⋙ (fourierMukai X X).obj KX ≅
    (isBoundedCoherent X).ι ⋙ (fourierMukai X Y).obj G ⋙ (fourierMukai Y X).obj Q)
  (uX : (isBoundedCoherent X).ι ⋙ (fourierMukai X X).obj OX ≅ (isBoundedCoherent X).ι)
  (cY : (isBoundedCoherent Y).ι ⋙ (fourierMukai Y Y).obj KY ≅
    (isBoundedCoherent Y).ι ⋙ (fourierMukai Y X).obj Q ⋙ (fourierMukai X Y).obj G)
  (uY : (isBoundedCoherent Y).ι ⋙ (fourierMukai Y Y).obj OY ≅ (isBoundedCoherent Y).ι)
  (c : ℤ)

omit [IsNoetherianFlat X] in
/-- The transforms of a triangle of kernels at an object form a triangle. -/
theorem exists_distTriang_fourierMukai_app (A : DerivedCategory X.Modules)
    {K₁ K₂ K₃ : DerivedCategory (X.prod X).Modules} {f : K₁ ⟶ K₂} {g : K₂ ⟶ K₃}
    {h : K₃ ⟶ K₁⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _) :
    ∃ δ, Triangle.mk (((fourierMukai X X).map f).app A) (((fourierMukai X X).map g).app A) δ ∈
      distTriang _ := by
  let Φ := (derivedTensor (X.prod X)).obj ((derivedPullback (Map.fst X X)).obj A) ⋙
    derivedPushforwardSnd X X
  exact ⟨_, Φ.map_distinguished _ hT⟩

include uX cX uY cY in
/-- **The right adjoint of a kernel.** -/
theorem exists_counit_of_kernels (η₀ : OX ⟶ KX) (g : KX ⟶ TX) (δ : TX ⟶ OX⟦(1 : ℤ)⟧)
    (hT : Triangle.mk η₀ g δ ∈ distTriang _)
    (eT : ∀ A, isBoundedCoherent X A → Nonempty
      (((fourierMukai X X).obj TX).obj A ≅ ((X.derivedTwist c).obj A)⟦(-2 : ℤ)⟧))
    (β : KY ⟶ OY)
    (hF₀ : ∀ (M : X.Modules), IsCoherent M → ∀ n j : ℤ, j ≠ n → IsZero
      ((homologyFunctor Y.Modules j).obj
        (((fourierMukai X Y).obj G).obj ((singleFunctor X.Modules n).obj M))))
    (hR₀ : ∀ (N : Y.Modules), IsCoherent N → ∀ n j : ℤ, j < n ∨ n + 2 < j → IsZero
      ((homologyFunctor X.Modules j).obj
        (((fourierMukai Y X).obj Q).obj ((singleFunctor Y.Modules n).obj N))))
    (hcover : ∀ (N : Y.Modules), IsCoherent N → ∃ (L : Y.Modules) (f : L ⟶ N),
      IsCoherent L ∧ Epi f ∧ ∀ n : ℤ, IsZero ((homologyFunctor X.Modules n).obj
        (((fourierMukai Y X).obj Q).obj ((singleFunctor Y.Modules n).obj L))))
    (hβ₁ : ∀ A, isBoundedCoherent X A →
      IsSplitEpi (((fourierMukai Y Y).map β).app (((fourierMukai X Y).obj G).obj A)))
    (hβ₂ : ∀ B, isBoundedCoherent Y B →
      IsSplitEpi (((fourierMukai Y X).obj Q).map (((fourierMukai Y Y).map β).app B))) :
    ∃ adj : boundedCoherentRestrict ((fourierMukai X Y).obj G) hF ⊣
        boundedCoherentRestrict ((fourierMukai Y X).obj Q) hR,
      ∀ B, ((fourierMukai Y Y).map β).app B.obj =
        cY.hom.app B ≫ (isBoundedCoherent Y).ι.map (adj.counit.app B) ≫ uY.inv.app B := by
  let F := boundedCoherentRestrict ((fourierMukai X Y).obj G) hF
  let R := boundedCoherentRestrict ((fourierMukai Y X).obj Q) hR
  let η : 𝟭 (BoundedCoherentDerived X) ⟶ F ⋙ R :=
    (((isBoundedCoherent X).fullyFaithfulι.whiskeringRight (BoundedCoherentDerived X)).preimage
      (X := 𝟭 _) (Y := F ⋙ R)
      (uX.inv ≫ Functor.whiskerLeft (isBoundedCoherent X).ι ((fourierMukai X X).map η₀) ≫ cX.hom))
  let ε : R ⋙ F ⟶ 𝟭 (BoundedCoherentDerived Y) :=
    (((isBoundedCoherent Y).fullyFaithfulι.whiskeringRight (BoundedCoherentDerived Y)).preimage
      (X := R ⋙ F) (Y := 𝟭 _)
      (cY.inv ≫ Functor.whiskerLeft (isBoundedCoherent Y).ι ((fourierMukai Y Y).map β) ≫ uY.hom))
  have hη (A : BoundedCoherentDerived X) : (η.app A).hom = uX.inv.app A ≫
      ((fourierMukai X X).map η₀).app A.obj ≫ cX.hom.app A := rfl
  have hε (B : BoundedCoherentDerived Y) : (ε.app B).hom = cY.inv.app B ≫
      ((fourierMukai Y Y).map β).app B.obj ≫ uY.hom.app B := rfl
  have h₁ : ∀ (M : X.Modules) (hM : IsCoherent M) (n : ℤ),
      Epi ((homologyFunctor Y.Modules n).map (((fourierMukai X Y).obj G).map
        (η.app ⟨_, isBoundedCoherent_singleFunctor hM n⟩).hom)) := by
    intro M hM n
    let A : BoundedCoherentDerived X := ⟨_, isBoundedCoherent_singleFunctor hM n⟩
    obtain ⟨δ', hδ⟩ := exists_distTriang_fourierMukai_app A.obj hT
    have hT' := ((fourierMukai X Y).obj G).map_distinguished _ hδ
    have := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT' n).2 (by
      refine IsZero.eq_of_tgt (IsZero.of_iso ?_ ((homologyFunctor Y.Modules n).mapIso
        (((fourierMukai X Y).obj G).mapIso ((eT A.obj A.property).some ≪≫
          (shiftFunctor _ (-2 : ℤ)).mapIso ((derivedTwistSingleIso X c n).app M) ≪≫
          ((DerivedCategory.singleFunctors X.Modules).shiftIso (-2) (n + 2) n (by omega)).app _))))
        _ _
      exact hF₀ _ (hM.twist c) (n + 2) n (by omega))
    show Epi ((homologyFunctor Y.Modules n).map (((fourierMukai X Y).obj G).map (η.app A).hom))
    rw [hη, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    exact epi_comp' inferInstance (epi_comp' this inferInstance)
  have h₂ : ∀ (B : BoundedCoherentDerived Y) (j : ℤ),
      IsZero ((homologyFunctor X.Modules (j - 2)).obj (((fourierMukai Y X).obj Q).obj B.obj)) →
        Epi ((homologyFunctor X.Modules j).map (η.app (R.obj B)).hom) := by
    intro B j hj
    obtain ⟨δ', hδ⟩ := exists_distTriang_fourierMukai_app (R.obj B).obj hT
    have := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hδ j).2 (by
      refine IsZero.eq_of_tgt (IsZero.of_iso ?_ ((homologyFunctor X.Modules j).mapIso
        (eT (R.obj B).obj (R.obj B).property).some)) _ _
      exact isZero_homology_twist_shift c (-2) j (j - 2) (by omega) hj)
    rw [hη, Functor.map_comp, Functor.map_comp]
    exact epi_comp' inferInstance (epi_comp' this inferInstance)
  have h₃ : ∀ A, IsSplitEpi (ε.app (F.obj A)) := fun A => by
    have := hβ₁ A.obj A.property
    have : IsSplitEpi ((isBoundedCoherent Y).ι.map (ε.app (F.obj A))) := by
      show IsSplitEpi (ε.app (F.obj A)).hom
      rw [hε]
      exact isSplitEpi_comp_comp _ this _
    exact IsSplitEpi.mk' ⟨ObjectProperty.homMk (section_ _), ObjectProperty.hom_ext _
      (IsSplitEpi.id ((isBoundedCoherent Y).ι.map (ε.app (F.obj A))))⟩
  have h₄ : ∀ B, IsSplitEpi (R.map (ε.app B)) := fun B => by
    have := hβ₂ B.obj B.property
    have : IsSplitEpi ((isBoundedCoherent X).ι.map (R.map (ε.app B))) := by
      show IsSplitEpi (((fourierMukai Y X).obj Q).map (ε.app B).hom)
      rw [hε, Functor.map_comp, Functor.map_comp]
      exact isSplitEpi_comp_comp _ this _
    exact IsSplitEpi.mk' ⟨ObjectProperty.homMk (section_ _), ObjectProperty.hom_ext _
      (IsSplitEpi.id ((isBoundedCoherent X).ι.map (R.map (ε.app B))))⟩
  obtain ⟨adj, hadj⟩ := exists_adjunction_of_counit _ _ hF hR η ε hF₀ hR₀ hcover h₁ h₂ h₃ h₄
  refine ⟨adj, fun B => ?_⟩
  rw [hadj]
  show _ = cY.hom.app B ≫ (ε.app B).hom ≫ uY.inv.app B
  rw [hε]
  simp

include uX cX uY cY in
/-- **The left adjoint of a kernel.** -/
theorem exists_unit_of_kernels (ε₀ : KX ⟶ OX) (k₀ : TX ⟶ KX) (δ : OX ⟶ TX⟦(1 : ℤ)⟧)
    (hT : Triangle.mk k₀ ε₀ δ ∈ distTriang _)
    (eT : ∀ A, isBoundedCoherent X A → Nonempty
      (((fourierMukai X X).obj TX).obj A ≅ ((X.derivedTwist c).obj A)⟦(2 : ℤ)⟧))
    (β : OY ⟶ KY)
    (hF₀ : ∀ (M : X.Modules), IsCoherent M → ∀ n j : ℤ, j ≠ n → IsZero
      ((homologyFunctor Y.Modules j).obj
        (((fourierMukai X Y).obj G).obj ((singleFunctor X.Modules n).obj M))))
    (hR₀ : ∀ (N : Y.Modules), IsCoherent N → ∀ n j : ℤ, j < n - 2 ∨ n < j → IsZero
      ((homologyFunctor X.Modules j).obj
        (((fourierMukai Y X).obj Q).obj ((singleFunctor Y.Modules n).obj N))))
    (hcover : ∀ (N : Y.Modules), IsCoherent N → ∃ (L : Y.Modules) (f : L ⟶ N),
      IsCoherent L ∧ Epi f ∧ ∀ n : ℤ, IsZero ((homologyFunctor X.Modules (n - 2)).obj
        (((fourierMukai Y X).obj Q).obj ((singleFunctor Y.Modules n).obj L))))
    (hβ₁ : ∀ A, isBoundedCoherent X A →
      IsSplitMono (((fourierMukai Y Y).map β).app (((fourierMukai X Y).obj G).obj A)))
    (r : (isBoundedCoherent Y).ι ⋙ (fourierMukai Y Y).obj KY ⋙ (fourierMukai Y X).obj Q ⟶
      (isBoundedCoherent Y).ι ⋙ (fourierMukai Y Y).obj OY ⋙ (fourierMukai Y X).obj Q)
    (hr : Functor.whiskerLeft (isBoundedCoherent Y).ι
      (Functor.whiskerRight ((fourierMukai Y Y).map β) ((fourierMukai Y X).obj Q)) ≫ r = 𝟙 _) :
    ∃ adj : boundedCoherentRestrict ((fourierMukai Y X).obj Q) hR ⊣
        boundedCoherentRestrict ((fourierMukai X Y).obj G) hF,
      ∀ B, ((fourierMukai Y Y).map β).app B.obj =
        uY.hom.app B ≫ (isBoundedCoherent Y).ι.map (adj.unit.app B) ≫ cY.inv.app B := by
  let F := boundedCoherentRestrict ((fourierMukai X Y).obj G) hF
  let R := boundedCoherentRestrict ((fourierMukai Y X).obj Q) hR
  let η : 𝟭 (BoundedCoherentDerived Y) ⟶ R ⋙ F :=
    (((isBoundedCoherent Y).fullyFaithfulι.whiskeringRight (BoundedCoherentDerived Y)).preimage
      (X := 𝟭 _) (Y := R ⋙ F)
      (uY.inv ≫ Functor.whiskerLeft (isBoundedCoherent Y).ι ((fourierMukai Y Y).map β) ≫ cY.hom))
  let ε : F ⋙ R ⟶ 𝟭 (BoundedCoherentDerived X) :=
    (((isBoundedCoherent X).fullyFaithfulι.whiskeringRight (BoundedCoherentDerived X)).preimage
      (X := F ⋙ R) (Y := 𝟭 _)
      (cX.inv ≫ Functor.whiskerLeft (isBoundedCoherent X).ι ((fourierMukai X X).map ε₀) ≫ uX.hom))
  let k : (isBoundedCoherent X).ι ⋙ (fourierMukai X X).obj TX ⟶
      (F ⋙ R) ⋙ (isBoundedCoherent X).ι :=
    𝟙 _ ≫ Functor.whiskerLeft (isBoundedCoherent X).ι ((fourierMukai X X).map k₀) ≫ cX.hom
  let r' : ((R ⋙ F) ⋙ R) ⋙ (isBoundedCoherent X).ι ⟶ R ⋙ (isBoundedCoherent X).ι :=
    Functor.whiskerRight cY.inv ((fourierMukai Y X).obj Q) ≫ r ≫
      Functor.whiskerRight uY.hom ((fourierMukai Y X).obj Q)
  have hη (B : BoundedCoherentDerived Y) : (η.app B).hom = uY.inv.app B ≫
      ((fourierMukai Y Y).map β).app B.obj ≫ cY.hom.app B := rfl
  have hε (A : BoundedCoherentDerived X) : (ε.app A).hom = cX.inv.app A ≫
      ((fourierMukai X X).map ε₀).app A.obj ≫ uX.hom.app A := rfl
  have hk : ∀ A, k.app A ≫ (ε.app A).hom = 0 := fun A => by
    obtain ⟨δ', hδ⟩ := exists_distTriang_fourierMukai_app A.obj hT
    have h0 := comp_distTriang_mor_zero₁₂ _ hδ
    rw [hε]
    exact conj_comp_conj_eq_zero (Iso.refl _) (cX.app A) (uX.app A) h0
  have hex : ∀ (A : BoundedCoherentDerived X) (j : ℤ),
      (ShortComplex.mk ((homologyFunctor X.Modules j).map (k.app A))
        ((homologyFunctor X.Modules j).map (ε.app A).hom)
        (by rw [← Functor.map_comp, hk, Functor.map_zero])).Exact := fun A j => by
    obtain ⟨δ', hδ⟩ := exists_distTriang_fourierMukai_app A.obj hT
    exact exact_map_conj (homologyFunctor X.Modules j) (Iso.refl _) (cX.app A) (uX.app A)
      (DerivedCategory.HomologySequence.exact₂ _ hδ j) _
  have hepi : ∀ (A : BoundedCoherentDerived X) (j : ℤ),
      IsZero ((homologyFunctor X.Modules (j + 1)).obj
        (((fourierMukai X X).obj TX).obj A.obj)) →
        Epi ((homologyFunctor X.Modules j).map (ε.app A).hom) := fun A j hj => by
    obtain ⟨δ', hδ⟩ := exists_distTriang_fourierMukai_app A.obj hT
    have := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hδ j (j + 1) rfl).2
      (hj.eq_of_tgt _ _)
    rw [hε, Functor.map_comp, Functor.map_comp]
    exact epi_comp' inferInstance (epi_comp' this inferInstance)
  have h₁ : ∀ (M : X.Modules) (hM : IsCoherent M) (n : ℤ),
      IsIso ((homologyFunctor Y.Modules n).map (((fourierMukai X Y).obj G).map
        (ε.app ⟨_, isBoundedCoherent_singleFunctor hM n⟩).hom)) := by
    intro M hM n
    let A : BoundedCoherentDerived X := ⟨_, isBoundedCoherent_singleFunctor hM n⟩
    obtain ⟨δ', hδ⟩ := exists_distTriang_fourierMukai_app A.obj hT
    have hT' := ((fourierMukai X Y).obj G).map_distinguished _ hδ
    have hz : ∀ j, j ≠ n - 2 → IsZero ((homologyFunctor Y.Modules j).obj
        (((fourierMukai X Y).obj G).obj (((fourierMukai X X).obj TX).obj A.obj))) := fun j hj =>
      (hF₀ _ (hM.twist c) (n - 2) j hj).of_iso ((homologyFunctor Y.Modules j).mapIso
        (((fourierMukai X Y).obj G).mapIso ((eT A.obj A.property).some ≪≫
          (shiftFunctor _ (2 : ℤ)).mapIso ((derivedTwistSingleIso X c n).app M) ≪≫
          ((DerivedCategory.singleFunctors X.Modules).shiftIso 2 (n - 2) n (by omega)).app _)))
    have he := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT' n (n + 1) rfl).2
      ((hz (n + 1) (by omega)).eq_of_tgt _ _)
    have hm := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT' n).2
      ((hz n (by omega)).eq_of_src _ _)
    have : IsIso ((homologyFunctor Y.Modules n).map (((fourierMukai X Y).obj G).map
        (((fourierMukai X X).map ε₀).app A.obj))) := @isIso_of_mono_of_epi _ _ _ _ _ _ hm he
    show IsIso ((homologyFunctor Y.Modules n).map (((fourierMukai X Y).obj G).map (ε.app A).hom))
    rw [hε, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    infer_instance
  have h₂ : ∀ A, IsSplitMono (η.app (F.obj A)) := fun A => by
    have := hβ₁ A.obj A.property
    have : IsSplitMono ((isBoundedCoherent Y).ι.map (η.app (F.obj A))) := by
      show IsSplitMono (η.app (F.obj A)).hom
      rw [hη]
      exact isSplitMono_comp_comp _ this _
    exact IsSplitMono.mk' ⟨ObjectProperty.homMk (retraction _), ObjectProperty.hom_ext _
      (IsSplitMono.id ((isBoundedCoherent Y).ι.map (η.app (F.obj A))))⟩
  have h₃ : ∀ B, (R.map (η.app B)).hom ≫ r'.app B = 𝟙 _ := fun B => by
    show ((fourierMukai Y X).obj Q).map (η.app B).hom ≫
      ((fourierMukai Y X).obj Q).map (cY.inv.app B) ≫ r.app B ≫
        ((fourierMukai Y X).obj Q).map (uY.hom.app B) = _
    rw [hη]
    exact map_conj_comp_retraction ((fourierMukai Y X).obj Q) (uY.app B) (cY.app B)
      (NatTrans.congr_app hr B)
  obtain ⟨adj, hadj⟩ := exists_adjunction_of_unit _ _ hF hR η ε
    ((fourierMukai X X).obj TX) k r' hF₀ hR₀ hcover
    (fun A j hA => (isZero_homology_twist_shift c 2 j (j + 2) (by omega) hA).of_iso
      ((homologyFunctor X.Modules j).mapIso (eT A.obj A.property).some))
    h₁ hk hex hepi h₂ h₃
  refine ⟨adj, fun B => ?_⟩
  rw [hadj]
  show _ = uY.hom.app B ≫ (η.app B).hom ≫ cY.inv.app B
  rw [hη]
  simp

end AlgebraicGeometry.GradedRingDiagram
