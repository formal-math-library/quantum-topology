import Canon.BraidedDualizability.Invertible.Proofs.IndCompletion.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.ModuleCat
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Scalars
import Canon.PrTensor.IndCompletion
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# A model of the ind-completion of a split semisimple category

For a linear category with a finite split family `S` of simple objects, sending an object `x` to
the family of vector spaces `S i ⟶ x` exhibits the category of families of vector spaces as the
ind-completion.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace BraidedDualizability.Invertible

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (k : Type u) [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  {n : ℕ} (S : Fin n → A)

/-- The functor sending an object `x` to the family of vector spaces `S i ⟶ x`. -/
noncomputable def homFamily : A ⥤ Discrete (Fin n) ⥤ ModuleCat.{u} k :=
  (Discrete.functor fun i => (linearCoyoneda k A).obj (op (S i))).flip

theorem homFamily_map_app_apply {x y : A} (f : x ⟶ y) (i : Fin n) (g : S i ⟶ x) :
    (((homFamily k S).map f).app ⟨i⟩).hom g = g ≫ f :=
  rfl

instance additive_homFamily : (homFamily k S).Additive where
  map_add {x y f g} := by
    ext ⟨i⟩ (h : S i ⟶ x)
    exact Preadditive.comp_add _ _ _ _ _ _

instance linear_homFamily : (homFamily k S).Linear k where
  map_smul {x y} f c := by
    ext ⟨i⟩ (h : S i ⟶ x)
    exact Linear.comp_smul _ _ _ _ _ _

variable {k S}

namespace IsSplitFamily

variable (hS : IsSplitFamily k S)

include hS

/-- The functor to families of vector spaces is faithful. -/
theorem faithful_homFamily : (homFamily k S).Faithful where
  map_injective {x y f g} h := by
    obtain ⟨N, σ, p, q, hpq⟩ := hS.decomp x
    rw [← Category.id_comp f, ← Category.id_comp g, ← hpq, Preadditive.sum_comp,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (((homFamily k S).map f).app ⟨σ j⟩).hom (q j) =
        (((homFamily k S).map g).app ⟨σ j⟩).hom (q j) := by rw [h]
    rw [homFamily_map_app_apply, homFamily_map_app_apply] at hj
    rw [Category.assoc, Category.assoc, hj]

/-- Transformations between the families commute with the morphisms between the members. -/
theorem comp_app_apply {x y : A}
    (α : ∀ i, (S i ⟶ x) →ₗ[k] (S i ⟶ y)) {i l : Fin n} (h : S i ⟶ S l) (q : S l ⟶ x) :
    h ≫ α l q = α i (h ≫ q) := by
  by_cases hil : i = l
  · subst hil
    have := hS.hasScalarEnd i
    rw [← Canon.endScalar_smul_id (k := k) h, Linear.smul_comp, Linear.smul_comp,
      Category.id_comp, Category.id_comp, map_smul]
  · rw [hS.hom_eq_zero i l hil h, zero_comp, zero_comp, map_zero]

/-- The functor to families of vector spaces is full. -/
theorem full_homFamily : (homFamily k S).Full where
  map_surjective {x y} α := by
    obtain ⟨N, σ, p, q, hpq⟩ := hS.decomp x
    let β : ∀ i, (S i ⟶ x) →ₗ[k] (S i ⟶ y) := fun i => (α.app ⟨i⟩).hom
    refine ⟨∑ j, p j ≫ β (σ j) (q j), ?_⟩
    ext ⟨i⟩ (g : S i ⟶ x)
    rw [homFamily_map_app_apply, Preadditive.comp_sum]
    change ∑ j, g ≫ p j ≫ β (σ j) (q j) = β i g
    calc ∑ j, g ≫ p j ≫ β (σ j) (q j)
        = ∑ j, β i ((g ≫ p j) ≫ q j) := Finset.sum_congr rfl fun j _ =>
          (Category.assoc _ _ _).symm.trans (hS.comp_app_apply β (g ≫ p j) (q j))
      _ = β i (g ≫ ∑ j, p j ≫ q j) := by
          rw [Preadditive.comp_sum, map_sum]
          simp only [Category.assoc]
      _ = β i g := by rw [hpq, Category.comp_id]

/-- The value at a member is the family concentrated at its index with a one-dimensional
value. -/
theorem nonempty_singleAt_iso (i : Fin n) :
    Nonempty (Canon.singleAt i (ModuleCat.of k k) ≅ (homFamily k S).obj (S i)) := by
  let φ : ModuleCat.of k k ⟶ ((homFamily k S).obj (S i)).obj ⟨i⟩ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k (S i ⟶ S i) (𝟙 (S i)))
  let α : Canon.singleAt i (ModuleCat.of k k) ⟶ (homFamily k S).obj (S i) :=
    (Canon.singleAtHomEquiv i _ _).symm φ
  have hφ : IsIso φ := by
    have := hS.hasScalarEnd i
    exact (ConcreteCategory.isIso_iff_bijective φ).2
      (Canon.HasScalarEnd_o.bijective_smul_id (k := k) (X := S i))
  have : ∀ j, IsIso (α.app j) := by
    rintro ⟨j⟩
    by_cases h : j = i
    · subst h
      have hα : Canon.singleAtInc j _ ≫ α.app ⟨j⟩ = φ :=
        (Canon.singleAtHomEquiv j _ _).apply_symm_apply φ
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ (Canon.singleAtInc j (ModuleCat.of k k))
        (α.app ⟨j⟩) inferInstance (hα ▸ hφ)
    · have hz : IsZero (((homFamily k S).obj (S i)).obj ⟨j⟩) :=
        have : Subsingleton (S j ⟶ S i) :=
          ⟨fun f g => (hS.hom_eq_zero j i h f).trans (hS.hom_eq_zero j i h g).symm⟩
        ModuleCat.isZero_of_subsingleton (ModuleCat.of k (S j ⟶ S i))
      rw [hz.eq_of_tgt (α.app ⟨j⟩) ((Canon.isZero_singleAt_obj h _).iso hz).hom]
      exact Iso.isIso_hom _
  have := NatIso.isIso_of_isIso_app α
  exact ⟨asIso α⟩

/-- The values at the members form a split family of simple families. -/
theorem isSplitSimpleFamily_homFamily :
    Canon.IsSplitSimpleFamily k fun i => (homFamily k S).obj (S i) := by
  have := hS.faithful_homFamily
  have := hS.full_homFamily
  have hstd := (Canon.VectorSpaces.isSplitSimpleFamily_line (k := k)).singleAt (ι := Fin n)
  refine ⟨fun i => ?_, fun i => ?_, fun i j h f => ?_, fun T hT => ?_⟩
  · have := hstd.simple (i, ())
    exact Simple.of_iso (hS.nonempty_singleAt_iso i).some.symm
  · have := hS.hasScalarEnd i
    refine ⟨fun c d h => (Canon.HasScalarEnd_o.bijective_smul_id (k := k) (X := S i)).1
      ((homFamily k S).map_injective (by simpa using h)), fun f => ?_⟩
    obtain ⟨g, rfl⟩ := (homFamily k S).map_surjective f
    exact ⟨Canon.endScalar k g, by
      conv_rhs =>
        rw [← Canon.endScalar_smul_id (k := k) g, Functor.map_smul, (homFamily k S).map_id]⟩
  · obtain ⟨g, rfl⟩ := (homFamily k S).map_surjective f
    rw [hS.hom_eq_zero i j h g, Functor.map_zero]
  · obtain ⟨x, ⟨a⟩⟩ := hstd.exists_iso T hT
    exact ⟨x.1, ⟨(hS.nonempty_singleAt_iso x.1).some.symm ≪≫ a⟩⟩

/-- The values of the functor to families of vector spaces are compact. -/
theorem isFinitelyPresentable_homFamily_obj (x : A) :
    IsFinitelyPresentable.{u} ((homFamily k S).obj x) := by
  have := Canon.IsIndFiniteSemisimple.discrete_functor k (ι := Fin n) (M := ModuleCat.{u} k)
  have := Abelian.hasFiniteBiproducts (C := Discrete (Fin n) ⥤ ModuleCat.{u} k)
  obtain ⟨N, σ, p, q, hpq⟩ := hS.decomp x
  let f : ULift.{u} (Fin N) → Discrete (Fin n) ⥤ ModuleCat.{u} k :=
    fun j => (homFamily k S).obj (S (σ j.down))
  have : IsFinitelyPresentable.{u} (⨁ f) :=
    Canon.isFinitelyPresentable_of_cofan (biproduct.isColimit f) fun j =>
      Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _
        (hS.isSplitSimpleFamily_homFamily.simple _)
  let r : Retract ((homFamily k S).obj x) (⨁ f) :=
    ⟨biproduct.lift fun j => (homFamily k S).map (p j.down),
      biproduct.desc fun j => (homFamily k S).map (q j.down), by
        rw [← Category.comp_id (biproduct.lift _), ← IsBilimit.total (biproduct.isBilimit f)]
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
          biproduct.bicone_π, biproduct.bicone_ι, biproduct.ι_desc, biproduct.lift_π_assoc]
        refine (Fintype.sum_equiv Equiv.ulift _
          (fun j => (homFamily k S).map (p j ≫ q j))
          fun j => ((homFamily k S).map_comp _ _).symm).trans ?_
        rw [← Functor.map_sum, hpq, (homFamily k S).map_id]⟩
  exact r.isCardinalPresentable _

variable [HasFiniteBiproducts A]

/-- Every compact family of vector spaces is a value of the functor. -/
theorem essImage_homFamily (Y : Discrete (Fin n) ⥤ ModuleCat.{u} k)
    (hY : IsFinitelyPresentable.{u} Y) : (homFamily k S).essImage Y := by
  have := Canon.IsIndFiniteSemisimple.discrete_functor k (ι := Fin n) (M := ModuleCat.{u} k)
  have := Abelian.hasFiniteBiproducts (C := Discrete (Fin n) ⥤ ModuleCat.{u} k)
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := Discrete (Fin n) ⥤ ModuleCat.{u} k)
  obtain ⟨κ, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ :=
    (Canon.IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan k Y).1 hY
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  choose σ hσ using fun x => hS.isSplitSimpleFamily_homFamily.exists_iso _ (hf (e.symm x))
  let g : Fin m → Discrete (Fin n) ⥤ ModuleCat.{u} k := fun x => (homFamily k S).obj (S (σ x))
  exact ⟨⨁ fun x => S (σ x), ⟨(homFamily k S).mapBiproduct (fun x => S (σ x)) ≪≫
    biproduct.isoCoproduct g ≪≫ Sigma.whiskerEquiv e.symm (fun x => (hσ x).some.symm) ≪≫
    (coproductIsCoproduct f).coconePointUniqueUpToIso hc ≪≫ a⟩⟩

/-- The functor to families of vector spaces exhibits an ind-completion. -/
theorem isIndCompletion_homFamily : PrTensor.IsIndCompletion (homFamily k S) := by
  have := hS.faithful_homFamily
  have := hS.full_homFamily
  have := Canon.IsIndFiniteSemisimple.discrete_functor k (ι := Fin n) (M := ModuleCat.{u} k)
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := Discrete (Fin n) ⥤ ModuleCat.{u} k)
  refine ⟨inferInstance, inferInstance, hS.isFinitelyPresentable_homFamily_obj,
    ⟨fun _ _ _ => inferInstance⟩, fun Y => ?_⟩
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ :=
    Canon.IsIndFiniteSemisimple.exists_simple_cofan (k := k) Y
  let G := CoproductsFromFiniteFiltered.liftToFinsetObj (Discrete.functor f)
  have hG : ∀ s, (homFamily k S).essImage (G.obj s) := fun s =>
    hS.essImage_homFamily _ (Canon.isFinitelyPresentable_of_cofan (coproductIsCoproduct _)
      fun x => Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hf x.1.as))
  let F := ObjectProperty.lift _ G hG ⋙ (homFamily k S).toEssImage.inv
  let e : F ⋙ homFamily k S ≅ G :=
    Functor.isoWhiskerLeft F (homFamily k S).toEssImageCompι.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (homFamily k S).toEssImage.asEquivalence.counitIso ≪≫
          Functor.rightUnitor _) _
  exact ⟨Finset (Discrete ι), inferInstance, inferInstance, F,
    (Cocone.precompose e.hom).obj (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone f),
    ⟨(IsColimit.precomposeHomEquiv e _).symm
      (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone f)⟩,
    ⟨(coproductIsCoproduct f).coconePointUniqueUpToIso hc ≪≫ a⟩⟩

end IsSplitFamily

end BraidedDualizability.Invertible
