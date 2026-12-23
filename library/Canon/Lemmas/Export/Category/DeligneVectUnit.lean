import Canon.Lemmas.TensorCat.DeligneUnique
import Canon.Lemmas.TensorCat.Dual.VectTensoring
import Canon.Lemmas.TensorCat.DualNumberModules

/-!
# Tensorings by finite-dimensional vector spaces

A functor of two variables on `Vect × C` that is linear on morphisms in each variable and is the
identity of `C` at the one-dimensional space is right exact in each variable: every space is a
sum of lines, so fixing it gives a retract of a finite sum of identity functors, and every
additive functor out of `Vect` is exact. It is then a Deligne tensor product, and every other
Deligne tensor product of `Vect` and `C` is linearly equivalent to `C`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w

namespace Export

variable {k : Type w} [Field k]

/-- The identity of a finite-dimensional space is a finite sum of morphisms through the line. -/
theorem exists_sum_lines (V : FGModuleCat.{w} k) :
    ∃ (n : ℕ) (π : Fin n → (V ⟶ 𝟙_ (FGModuleCat.{w} k)))
      (ι : Fin n → (𝟙_ (FGModuleCat.{w} k) ⟶ V)), ∑ i, π i ≫ ι i = 𝟙 V := by
  let b := Module.finBasis k V
  refine ⟨_, fun i => FGModuleCat.ofHom (b.coord i),
    fun i => FGModuleCat.ofHom (LinearMap.toSpanSingleton k V (b i)), ?_⟩
  apply FGModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  let φ : (V ⟶ V) →+ V :=
    { toFun := fun f => f.hom.hom x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change φ (∑ i, _) = x
  rw [map_sum]
  exact b.sum_repr x

/-- A functor that is a retract of a finite sum of copies of a functor preserving finite colimits
preserves finite colimits. -/
theorem preservesFiniteColimits_of_sum_factor {C : Type*} [Category* C] {D : Type*} [Category* D]
    [Preadditive D] {F G : C ⥤ D} [PreservesFiniteColimits G] {n : ℕ} (π : Fin n → (F ⟶ G))
    (ι : Fin n → (G ⟶ F)) (h : ∀ X, ∑ i, (π i).app X ≫ (ι i).app X = 𝟙 (F.obj X)) :
    PreservesFiniteColimits F := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  have hG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
  let s' : Cocone (K ⋙ F) → Fin n → Cocone (K ⋙ G) := fun s i =>
    (Cocone.precompose (Functor.whiskerLeft K (ι i))).obj s
  exact
    { desc := fun s => ∑ i, (π i).app c.pt ≫ hG.desc (s' s i)
      fac := fun s j => by
        rw [Preadditive.comp_sum]
        calc ∑ i, (F.mapCocone c).ι.app j ≫ (π i).app c.pt ≫ hG.desc (s' s i)
            = ∑ i, ((π i).app (K.obj j) ≫ (ι i).app (K.obj j)) ≫ s.ι.app j :=
              Finset.sum_congr rfl fun i _ => by
                have h1 := hG.fac (s' s i) j
                simp only [Functor.mapCocone_ι_app, Functor.mapCocone_pt] at h1 ⊢
                rw [← Category.assoc, (π i).naturality, Category.assoc, h1, Category.assoc]
                rfl
          _ = s.ι.app j := by rw [← Preadditive.sum_comp, h]; exact Category.id_comp _
      uniq := fun s m hm => by
        have h2 : ∀ i, (ι i).app c.pt ≫ m = hG.desc (s' s i) := fun i =>
          hG.uniq (s' s i) _ fun j => by
            have h3 := hm j
            simp only [Functor.mapCocone_ι_app, Functor.mapCocone_pt] at h3 ⊢
            rw [← Category.assoc, (ι i).naturality, Category.assoc, h3]
            rfl
        calc m = (∑ i, (π i).app c.pt ≫ (ι i).app c.pt) ≫ m := by
              rw [h]; exact (Category.id_comp m).symm
          _ = _ := by
              rw [Preadditive.sum_comp]
              exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, h2] }

variable {C : Type (w + 1)} [Category.{w} C] [Abelian C] [Linear k C]
  {act : FGModuleCat.{w} k ⥤ C ⥤ C}

/-- A bilinear functor on `Vect × C` that is the identity at the line is right exact in each
variable. -/
theorem isRightExactBilinear_of_unit_iso
    (h₁ : ∀ V, (act.obj V).Additive ∧ (act.obj V).Linear k)
    (h₂ : ∀ X, (act.flip.obj X).Additive ∧ (act.flip.obj X).Linear k)
    (ψ : act.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟭 C) : IsRightExactBilinear k act := by
  refine ⟨fun V => ⟨(h₁ V).1, (h₁ V).2, ?_⟩, fun X => ⟨(h₂ X).1, (h₂ X).2, ?_⟩⟩
  · obtain ⟨n, π, ι, h⟩ := exists_sum_lines V
    have : PreservesFiniteColimits (act.obj (𝟙_ (FGModuleCat.{w} k))) :=
      preservesFiniteColimits_of_natIso ψ.symm
    refine preservesFiniteColimits_of_sum_factor (fun i => act.map (π i))
      (fun i => act.map (ι i)) fun X => ?_
    have := (h₂ X).1
    change ∑ i, (act.flip.obj X).map (π i) ≫ (act.flip.obj X).map (ι i) = 𝟙 _
    simp only [← Functor.map_comp, ← Functor.map_sum, h]
    exact (act.flip.obj X).map_id V
  · have := (h₂ X).1
    exact preservesFiniteColimits_of_forall_projective _ fun V =>
      FiniteModules.projective_of_module_projective V

/-- A bilinear functor on `Vect × C` that is the identity at the line exhibits `C` as the Deligne
tensor product of `Vect` and `C`. -/
theorem isDeligneTensorProduct_of_bilinear_of_unit_iso
    (h₁ : ∀ V, (act.obj V).Additive ∧ (act.obj V).Linear k)
    (h₂ : ∀ X, (act.flip.obj X).Additive ∧ (act.flip.obj X).Linear k)
    (ψ : act.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟭 C) : IsDeligneTensorProduct k act :=
  (isDeligneTensorProduct_of_unitIso (T := act.flip) ψ
    (isRightExactBilinear_of_unit_iso h₁ h₂ ψ).flip ⟨inferInstance, rfl⟩).flip

/-- Every Deligne tensor product of `Vect` and `C` is linearly equivalent to `C`, compatibly with
the two functors of two variables. -/
theorem exists_equivalence_of_deligneTensorProduct_vect
    (h₁ : ∀ V, (act.obj V).Additive ∧ (act.obj V).Linear k)
    (h₂ : ∀ X, (act.flip.obj X).Additive ∧ (act.flip.obj X).Linear k)
    (ψ : act.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟭 C)
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
    {T : FGModuleCat.{w} k ⥤ C ⥤ P} (hT : IsDeligneTensorProduct k T) :
    ∃ (e : C ≌ P) (_ : IsRightExactLinear k e.functor),
      Nonempty (act ⋙ (Functor.whiskeringRight C C P).obj e.functor ≅ T) :=
  (isDeligneTensorProduct_of_bilinear_of_unit_iso h₁ h₂ ψ).exists_equivalence hT

end Export
