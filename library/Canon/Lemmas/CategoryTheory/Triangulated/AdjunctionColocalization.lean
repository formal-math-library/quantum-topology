import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# The colocalisation of an adjunction with invertible counit

Let `F ⊣ R` be an adjunction of triangulated categories with invertible counit, such as
restriction to an open subspace and derived direct image from it.  The fibres of the units
`X ⟶ R (F X)` form a functor `Γ` with a natural map to the identity, and `Γ X ⟶ X` is universal
among maps to `X` from objects killed by `F`.  For restriction to an open this is the cohomology
supported on the complement.

## Main results

* `CategoryTheory.Adjunction.exists_colocalisation`.
* `CategoryTheory.Adjunction.isIso_map_of_kills_rightAdjoint`: a triangulated functor killing the
  values of `R` inverts the map `Γ X ⟶ X`.
* `CategoryTheory.ObjectProperty.exists_iso_of_bijective_comp`: universality determines `Γ`.
* `CategoryTheory.Adjunction.exists_iso_colocalisation`: a functor with values killed by `F` whose
  map to the identity is inverted by `Γ` is `Γ`.
-/

namespace CategoryTheory

open Category Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {R : D ⥤ C}

namespace ObjectProperty

/-- Two functors over the identity with values in `P`, both universal among maps from `P`, are
isomorphic over the identity. -/
theorem exists_iso_of_bijective_comp (P : ObjectProperty C)
    {G G' : C ⥤ C} (τ : G ⟶ 𝟭 C) (σ : G' ⟶ 𝟭 C) (hG : ∀ X, P (G.obj X)) (hG' : ∀ X, P (G'.obj X))
    (hτ : ∀ X A, P A → Function.Bijective fun a : A ⟶ G.obj X => a ≫ τ.app X)
    (hσ : ∀ X A, P A → Function.Bijective fun a : A ⟶ G'.obj X => a ≫ σ.app X) :
    ∃ e : G ≅ G', e.hom ≫ σ = τ := by
  choose u hu using fun X => (hσ X _ (hG X)).2 (τ.app X)
  choose v hv using fun X => (hτ X _ (hG' X)).2 (σ.app X)
  dsimp at hu hv
  refine ⟨NatIso.ofComponents (fun X =>
    ⟨u X, v X, (hτ X _ (hG X)).1 ?_, (hσ X _ (hG' X)).1 ?_⟩) fun {X Y} g => ?_, ?_⟩
  · simp [hu, hv]
  · simp [hu, hv]
  · refine (hσ Y _ (hG X)).1 ?_
    dsimp
    rw [assoc, assoc, hu]
    erw [σ.naturality g, τ.naturality g]
    exact (congrArg (· ≫ g) (hu X)).symm.trans (assoc _ _ _)
  · ext X
    exact hu X

end ObjectProperty

namespace Adjunction

/-- An object killed by the left adjoint has only one map to a value of the right adjoint. -/
theorem subsingleton_hom_of_isZero_obj (adj : F ⊣ R) {A : C} (hA : IsZero (F.obj A)) (Y : D) :
    Subsingleton (A ⟶ R.obj Y) :=
  ⟨fun _ _ => (adj.homEquiv A Y).symm.injective (hA.eq_of_src _ _)⟩

variable [Preadditive C] [Preadditive D]

omit [Preadditive C] in
/-- The objects killed by `F` are exactly those with no nonzero map to a value of the right
adjoint. -/
theorem kernel_iff_forall_subsingleton_hom (adj : F ⊣ R) (A : C) :
    F.kernel A ↔ ∀ Y : D, Subsingleton (A ⟶ R.obj Y) := by
  refine ⟨fun hA Y => adj.subsingleton_hom_of_isZero_obj hA Y, fun h => ?_⟩
  change IsZero (F.obj A)
  rw [IsZero.iff_id_eq_zero]
  exact (adj.homEquiv A (F.obj A)).injective ((h (F.obj A)).elim _ _)

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [Preadditive D] in
/-- A triangulated functor killing the values of the right adjoint inverts the first map of a
triangle with second map the unit. -/
theorem isIso_map_of_kills_rightAdjoint (adj : F ⊣ R) {E : Type*} [Category* E] [Preadditive E]
    [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (S : C ⥤ E) [S.CommShift ℤ] [S.IsTriangulated] (hS : ∀ Y : D, IsZero (S.obj (R.obj Y)))
    {X Z : C} {t : Z ⟶ X} {h : R.obj (F.obj X) ⟶ Z⟦(1 : ℤ)⟧}
    (hT : Triangle.mk t (adj.unit.app X) h ∈ distTriang C) : IsIso (S.map t) :=
  (Triangle.isZero₃_iff_isIso₁ _ (S.map_distinguished _ hT)).1 (hS (F.obj X))

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.CommShift ℤ] [F.IsTriangulated]

/-- **Colocalisation.** The fibres of the units form a functor `Γ` over the identity whose values
are killed by `F` and are universal among such objects. -/
theorem exists_colocalisation (adj : F ⊣ R) [IsIso adj.counit] :
    ∃ (Γ : C ⥤ C) (τ : Γ ⟶ 𝟭 C), ∀ X : C, IsZero (F.obj (Γ.obj X)) ∧
      (∃ h : R.obj (F.obj X) ⟶ (Γ.obj X)⟦(1 : ℤ)⟧,
        Triangle.mk (τ.app X) (adj.unit.app X) h ∈ distTriang C) ∧
      ∀ A : C, IsZero (F.obj A) → Function.Bijective fun a : A ⟶ Γ.obj X => a ≫ τ.app X := by
  choose Z f h hT using fun X : C => distinguished_cocone_triangle₁ (adj.unit.app X)
  have hz (X : C) : IsZero (F.obj (Z X)) := by
    have : IsIso (F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X)) := by
      erw [adj.left_triangle_components X]
      exact inferInstanceAs (IsIso (𝟙 (F.obj X)))
    exact Triangle.isZero₁_of_isIso₂ _ (F.map_distinguished _ (hT X))
      (@IsIso.of_isIso_comp_right _ _ _ _ _ _ (adj.counit.app (F.obj X))
        (NatIso.isIso_app_of_isIso adj.counit (F.obj X)) this)
  have hbij (X A : C) (hA : IsZero (F.obj A)) :
      Function.Bijective fun a : A ⟶ Z X => a ≫ f X := by
    refine ⟨fun a b hab => sub_eq_zero.1 ?_, fun a => ?_⟩
    · obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ (hT X)) (a - b)
        ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hab))
      have hA' : IsZero (F.obj (A⟦(1 : ℤ)⟧)) :=
        ((shiftFunctor D (1 : ℤ)).map_isZero hA).of_iso ((F.commShiftIso (1 : ℤ)).app A)
      have := adj.subsingleton_hom_of_isZero_obj hA' (F.obj X)
      rw [hl, show l = 0 from ((shiftEquiv C (1 : ℤ)).toAdjunction.homEquiv A _).symm.injective
        (this.elim _ _)]
      exact zero_comp
    · have := adj.subsingleton_hom_of_isZero_obj hA (F.obj X)
      obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ (hT X) a (this.elim _ _)
      exact ⟨l, hl.symm⟩
  choose m hm using fun (X Y : C) (g : X ⟶ Y) => (hbij Y (Z X) (hz X)).2 (f X ≫ g)
  refine ⟨{ obj := Z
            map := fun g => m _ _ g
            map_id := fun X => (hbij X _ (hz X)).1 ((hm X X (𝟙 X)).trans (by simp))
            map_comp := fun {X Y W} g g' => (hbij W _ (hz X)).1 ((hm X W (g ≫ g')).trans ?_) },
    { app := f, naturality := fun X Y g => hm X Y g }, fun X => ⟨hz X, ⟨h X, hT X⟩, hbij X⟩⟩
  have h₁ : m X Y g ≫ f Y = f X ≫ g := hm X Y g
  have h₂ : m Y W g' ≫ f W = f Y ≫ g' := hm Y W g'
  simp only [assoc, h₂]
  rw [← assoc _ (f Y), h₁, assoc]

/-- The colocalisation is the right adjoint of the inclusion of the objects killed by `F`. -/
theorem exists_adjunction_kernel_ι (adj : F ⊣ R) [IsIso adj.counit] :
    ∃ (G : C ⥤ F.kernel.FullSubcategory) (adj' : F.kernel.ι ⊣ G), ∀ X : C,
      ∃ h : R.obj (F.obj X) ⟶ ((G.obj X).obj)⟦(1 : ℤ)⟧,
        Triangle.mk (adj'.counit.app X) (adj.unit.app X) h ∈ distTriang C := by
  obtain ⟨Γ, τ, hΓ⟩ := adj.exists_colocalisation
  let e : ∀ (A : F.kernel.FullSubcategory) (X : C),
      (F.kernel.ι.obj A ⟶ X) ≃ (A ⟶ (F.kernel.lift Γ fun X => (hΓ X).1).obj X) := fun A X =>
    (Equiv.ofBijective _ ((hΓ X).2.2 A.obj A.property)).symm.trans
      (F.kernel.fullyFaithfulι.homEquiv (Y := (F.kernel.lift Γ fun X => (hΓ X).1).obj X)).symm
  refine ⟨_, Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := fun f g => assoc f.hom g.hom _
      homEquiv_naturality_right := fun {A X Y} f g => by
        apply (e A Y).symm.injective
        rw [Equiv.symm_apply_apply]
        obtain ⟨a, rfl⟩ := (e A X).symm.surjective f
        rw [Equiv.apply_symm_apply]
        change (a.hom ≫ τ.app X) ≫ g = (a.hom ≫ Γ.map g) ≫ τ.app Y
        rw [assoc, assoc, τ.naturality g]
        rfl }, fun X => ?_⟩
  obtain ⟨h, hT⟩ := (hΓ X).2.1
  refine ⟨h, isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ((comp_id _).trans (id_comp _).symm)
    ((congrArg (h ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id _)).trans
      ((comp_id h).trans (id_comp h).symm)))⟩
  exact (comp_id _).trans rfl

omit [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated] in
/-- A functor over the identity with values killed by `F`, whose map to the identity is inverted
by the colocalisation, is the colocalisation. -/
theorem exists_iso_colocalisation {Γ : C ⥤ C} (τ : Γ ⟶ 𝟭 C)
    (hΓ : ∀ X, IsZero (F.obj (Γ.obj X)))
    (hτ : ∀ X A, IsZero (F.obj A) → Function.Bijective fun a : A ⟶ Γ.obj X => a ≫ τ.app X)
    {G : C ⥤ C} (σ : G ⟶ 𝟭 C) (hG : ∀ X, IsZero (F.obj (G.obj X)))
    (hσ : ∀ X, IsIso (Γ.map (σ.app X))) : ∃ e : Γ ≅ G, e.hom ≫ σ = τ := by
  refine F.kernel.exists_iso_of_bijective_comp τ σ hΓ hG hτ fun X A hA => ?_
  have : IsIso (τ.app (G.obj X)) := by
    obtain ⟨b, hb⟩ := (hτ (G.obj X) _ (hG X)).2 (𝟙 _)
    exact ⟨b, (hτ (G.obj X) _ (hΓ _)).1 (by
      dsimp at hb ⊢
      rw [assoc, hb]
      erw [comp_id, id_comp]), hb⟩
  have h : (fun a : A ⟶ G.obj X => a ≫ σ.app X) = (fun a : A ⟶ Γ.obj X => a ≫ τ.app X) ∘
      fun a : A ⟶ G.obj X => a ≫ inv (τ.app (G.obj X)) ≫ Γ.map (σ.app X) := by
    funext a
    dsimp
    rw [assoc, assoc]
    erw [τ.naturality (σ.app X), IsIso.inv_hom_id_assoc]
    rfl
  rw [h]
  have := hσ X
  exact (hτ X A hA).comp
    (asIso (inv (τ.app (G.obj X)) ≫ Γ.map (σ.app X))).homToEquiv.bijective

end Adjunction

end CategoryTheory
