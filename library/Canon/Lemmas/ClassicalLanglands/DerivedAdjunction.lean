import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# The left adjoint of an exact functor on derived categories

Let `F ⊣ G` be an adjunction of abelian categories with `G` exact, and suppose that every
complex in the source of `F` has a K-projective resolution. Then the functor induced by `G` on
derived categories has a left adjoint, the left derived functor of `F`.
-/

universe w w' v v' u u'

open CategoryTheory Limits

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)

/-- The adjunct of a morphism of complexes, degree by degree. -/
noncomputable def transposeComplexHom {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (φ : K ⟶ (G.mapHomologicalComplex _).obj L) : (F.mapHomologicalComplex _).obj K ⟶ L where
  f n := (adj.homEquiv _ _).symm (φ.f n)
  comm' i j _ := by
    refine (adj.homEquiv_naturality_right_symm _ _).symm.trans ?_
    exact (congrArg (adj.homEquiv _ _).symm (φ.comm i j)).trans
      (adj.homEquiv_naturality_left_symm _ _)

/-- The adjunct of a morphism of complexes from an extended complex, degree by degree. -/
noncomputable def untransposeComplexHom {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (ψ : (F.mapHomologicalComplex _).obj K ⟶ L) : K ⟶ (G.mapHomologicalComplex _).obj L where
  f n := adj.homEquiv _ _ (ψ.f n)
  comm' i j _ := by
    refine (adj.homEquiv_naturality_right _ _).symm.trans ?_
    exact (congrArg (adj.homEquiv _ _) (ψ.comm i j)).trans (adj.homEquiv_naturality_left _ _)

/-- Taking adjuncts of morphisms of complexes is involutive. -/
theorem untranspose_transpose {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (φ : K ⟶ (G.mapHomologicalComplex _).obj L) :
    untransposeComplexHom adj (transposeComplexHom adj φ) = φ := by
  ext n : 1
  exact Equiv.apply_symm_apply _ _

/-- Homotopic morphisms have homotopic adjuncts. -/
noncomputable def transposeHomotopy {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    {ψ ψ' : (F.mapHomologicalComplex _).obj K ⟶ L}
    (h : Homotopy (untransposeComplexHom adj ψ) (untransposeComplexHom adj ψ')) :
    Homotopy ψ ψ' where
  hom i j := (adj.homEquiv _ _).symm (h.hom i j)
  zero i j hij := by
    rw [h.zero i j hij]
    change (adj.homEquiv (K.X i) (L.X j)).symm (0 : K.X i ⟶ G.obj (L.X j)) = 0
    rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  comm n := by
    have e := h.comm n
    simp only [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)] at e ⊢
    let a : K.X (n + 1) ⟶ G.obj (L.X n) := h.hom (n + 1) n
    let b : K.X n ⟶ G.obj (L.X (n - 1)) := h.hom n (n - 1)
    have e' : adj.homEquiv (K.X n) (L.X n) (ψ.f n) =
        K.d n (n + 1) ≫ a + b ≫ G.map (L.d (n - 1) n) +
          adj.homEquiv (K.X n) (L.X n) (ψ'.f n) := e
    replace e' := congrArg (adj.homEquiv (K.X n) (L.X n)).symm e'
    refine ((Equiv.symm_apply_apply (adj.homEquiv (K.X n) (L.X n)) (ψ.f n)).symm.trans e').trans ?_
    erw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
    change _ = F.map (K.d n (n + 1)) ≫ (adj.homEquiv (K.X (n + 1)) (L.X n)).symm a +
      (adj.homEquiv (K.X n) (L.X (n - 1))).symm b ≫ L.d (n - 1) n + (show F.obj (K.X n) ⟶ L.X n from ψ'.f n)
    simp [Adjunction.homEquiv_counit, Functor.map_add]
    congr 1
    exact (adj.homEquiv_counit (K.X n) (L.X n) _).symm.trans (Equiv.symm_apply_apply _ _)

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A left adjoint of an exact functor preserves K-projective complexes. -/
theorem isKProjective_map (adj : F ⊣ G) (K : CochainComplex C ℤ) [K.IsKProjective] :
    CochainComplex.IsKProjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  refine ⟨fun {L} ψ hL ↦ ?_⟩
  have hGL : ((G.mapHomologicalComplex _).obj L).Acyclic := fun n ↦ (hL n).map G
  refine ⟨transposeHomotopy adj ((CochainComplex.IsKProjective.homotopyZero _ hGL).trans
    (Homotopy.ofEq ?_))⟩
  ext n : 1
  change 0 = adj.homEquiv (K.X n) (L.X n) 0
  simp [Adjunction.homEquiv_unit]

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

/-- The map from a complex to the restriction of its extension, in the derived category. -/
noncomputable def derivedUnitAt (K : CochainComplex C ℤ) :
    DerivedCategory.Q.obj K ⟶
      G.mapDerivedCategory.obj (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K)) :=
  DerivedCategory.Q.map (untransposeComplexHom adj (𝟙 ((F.mapHomologicalComplex _).obj K))) ≫
    G.mapDerivedCategoryFactors.inv.app _

/-- Following the unit by the image of a morphism gives the adjunct. -/
theorem derivedUnitAt_comp {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (ψ : (F.mapHomologicalComplex _).obj K ⟶ L) :
    derivedUnitAt adj K ≫ G.mapDerivedCategory.map (DerivedCategory.Q.map ψ) =
      DerivedCategory.Q.map (untransposeComplexHom adj ψ) ≫
        G.mapDerivedCategoryFactors.inv.app L := by
  have h := G.mapDerivedCategoryFactors.inv.naturality ψ
  dsimp at h
  rw [derivedUnitAt, Category.assoc, ← h, ← Functor.map_comp_assoc]
  congr 2
  ext n : 1
  exact (adj.homEquiv_naturality_right _ _).symm.trans (congrArg _ (Category.id_comp _))

/-- Every morphism from a K-projective complex in the derived category is the image of a
morphism of complexes, unique up to homotopy. -/
theorem Q_map_surjective {E : Type u} [Category.{v} E] [Abelian E] [HasDerivedCategory.{w} E]
    {K L : CochainComplex E ℤ} [K.IsKProjective] :
    Function.Surjective (fun f : K ⟶ L ↦ DerivedCategory.Q.map f) := by
  intro g
  obtain ⟨g', hg'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj L)).surjective
    ((DerivedCategory.quotientCompQhIso E).hom.app K ≫ g ≫
      (DerivedCategory.quotientCompQhIso E).inv.app L)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g'
  refine ⟨f, ?_⟩
  rw [← cancel_epi ((DerivedCategory.quotientCompQhIso E).hom.app K)]
  have h := (DerivedCategory.quotientCompQhIso E).hom.naturality f
  dsimp at h
  rw [← h, hg']
  simp

/-- Morphisms of complexes from a K-projective complex that agree in the derived category are
homotopic. -/
theorem nonempty_homotopy_of_Q_map_eq {E : Type u} [Category.{v} E] [Abelian E]
    [HasDerivedCategory.{w} E] {K L : CochainComplex E ℤ} [K.IsKProjective] {f g : K ⟶ L}
    (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) : Nonempty (Homotopy f g) := by
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  apply (CochainComplex.IsKProjective.Qh_map_bijective K _).injective
  rw [← cancel_mono ((DerivedCategory.quotientCompQhIso E).hom.app L)]
  have hf := (DerivedCategory.quotientCompQhIso E).hom.naturality f
  have hg := (DerivedCategory.quotientCompQhIso E).hom.naturality g
  dsimp at hf hg
  rw [hf, hg, h]

/-- For a K-projective complex `K`, composing with the unit identifies maps out of the extension
of `K` with maps out of `K`. -/
theorem bijective_derivedUnitAt_comp (K : CochainComplex C ℤ) [K.IsKProjective]
    (Y : DerivedCategory D) :
    Function.Bijective (fun g : DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K) ⟶ Y ↦
      derivedUnitAt adj K ≫ G.mapDerivedCategory.map g) := by
  have := isKProjective_map adj K
  obtain ⟨L, ⟨e⟩⟩ : ∃ L : CochainComplex D ℤ, Nonempty (DerivedCategory.Q.obj L ≅ Y) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso Y⟩⟩
  constructor
  · intro g g' h
    obtain ⟨ψ, hψ⟩ := Q_map_surjective (g ≫ e.inv)
    obtain ⟨ψ', hψ'⟩ := Q_map_surjective (g' ≫ e.inv)
    dsimp at h hψ hψ'
    have h' : derivedUnitAt adj K ≫ G.mapDerivedCategory.map (DerivedCategory.Q.map ψ) =
        derivedUnitAt adj K ≫ G.mapDerivedCategory.map (DerivedCategory.Q.map ψ') := by
      rw [hψ, hψ', Functor.map_comp, Functor.map_comp, reassoc_of% h]
    rw [derivedUnitAt_comp, derivedUnitAt_comp, cancel_mono] at h'
    obtain ⟨H⟩ := nonempty_homotopy_of_Q_map_eq h'
    have hQ : DerivedCategory.Q.map ψ = DerivedCategory.Q.map ψ' := by
      have := congrArg DerivedCategory.Qh.map
        (HomotopyCategory.eq_of_homotopy _ _ (transposeHomotopy adj H))
      exact (NatIso.naturality_2 (DerivedCategory.quotientCompQhIso D) ψ).symm.trans
        ((congrArg (fun t ↦ _ ≫ t ≫ _) this).trans
          (NatIso.naturality_2 (DerivedCategory.quotientCompQhIso D) ψ'))
    rw [hψ, hψ'] at hQ
    exact (cancel_mono e.inv).1 hQ
  · intro t
    obtain ⟨φ, hφ⟩ := Q_map_surjective (L := (G.mapHomologicalComplex _).obj L)
      (t ≫ G.mapDerivedCategory.map e.inv ≫ G.mapDerivedCategoryFactors.hom.app L)
    refine ⟨DerivedCategory.Q.map (transposeComplexHom adj φ) ≫ e.hom, ?_⟩
    dsimp at hφ ⊢
    rw [Functor.map_comp, ← Category.assoc, derivedUnitAt_comp, untranspose_transpose, hφ]
    simp [← Functor.map_comp]

/-- If every complex has a K-projective resolution, an exact functor with a left adjoint
induces a functor with a left adjoint on derived categories. -/
theorem isRightAdjoint_mapDerivedCategory (adj : F ⊣ G)
    (h : ∀ K : CochainComplex C ℤ,
      ∃ (P : CochainComplex C ℤ) (p : P ⟶ K), P.IsKProjective ∧ QuasiIso p) :
    G.mapDerivedCategory.IsRightAdjoint := by
  have h' (X : DerivedCategory C) :
      ∃ P : CochainComplex C ℤ, P.IsKProjective ∧ Nonempty (DerivedCategory.Q.obj P ≅ X) := by
    obtain ⟨P, p, hP, hp⟩ := h (DerivedCategory.Q.objPreimage X)
    exact ⟨P, hP, ⟨asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X⟩⟩
  choose P hP e using h'
  let E (X : DerivedCategory C) (Y : DerivedCategory D) :=
    (Equiv.ofBijective _ (@bijective_derivedUnitAt_comp _ _ _ _ _ _ _ _ _ _ adj _ _ _ _
      (P X) (hP X) Y)).trans ((e X).some.homFromEquiv)
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivLeft E fun X Y Y' g f ↦ by simp [E]⟩⟩

end CategoryTheory.Adjunction
