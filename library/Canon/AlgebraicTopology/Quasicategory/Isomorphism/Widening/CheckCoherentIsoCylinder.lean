import Canon.AlgebraicTopology.Quasicategory.Isomorphism
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Limits.FunctorToTypes
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

namespace SSet

/-- The map `A ⨿ A ⟶ A × J` induced by the two ends `j₀`, `j₁` of the cylinder via `J` is a
monomorphism, for every simplicial set `A`: the two ends lie over the distinct vertices `x₀ ≠ x₁`
of `J`, and each end is a section of the projection.
Catalogue: ht-con-cylinder-object-for-simplicial-sets-via-j. -/
theorem coherentIsoCylinder_mono_desc (A : SSet.{u}) :
    Mono (coprod.desc (coherentIsoCylinder A).i₀ (coherentIsoCylinder A).i₁) := by
  suffices h : ∀ n, Function.Injective
      ((coprod.desc (coherentIsoCylinder A).i₀ (coherentIsoCylinder A).i₁).app n) by
    have : ∀ n, Mono ((coprod.desc (coherentIsoCylinder A).i₀ (coherentIsoCylinder A).i₁).app n) :=
      fun n ↦ (mono_iff_injective _).mpr (h n)
    exact NatTrans.mono_of_mono_app _
  intro n x y hxy
  obtain ⟨⟨jx⟩, a, rfl⟩ := FunctorToTypes.jointly_surjective' (pair A A) n x
  obtain ⟨⟨jy⟩, b, rfl⟩ := FunctorToTypes.jointly_surjective' (pair A A) n y
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply] at hxy
  have hl : colimit.ι (pair A A) ⟨WalkingPair.left⟩ ≫
      coprod.desc (coherentIsoCylinder A).i₀ (coherentIsoCylinder A).i₁ =
        (coherentIsoCylinder A).i₀ :=
    coprod.inl_desc _ _
  have hr : colimit.ι (pair A A) ⟨WalkingPair.right⟩ ≫
      coprod.desc (coherentIsoCylinder A).i₀ (coherentIsoCylinder A).i₁ =
        (coherentIsoCylinder A).i₁ :=
    coprod.inr_desc _ _
  cases jx <;> cases jy <;> simp only [hl, hr] at hxy
  · exact congrArg _ (show a = b from congrArg Prod.fst hxy)
  · have := congrArg (fun p ↦ (Codiscrete.equivFun p.2 0).down) hxy
    exact absurd this Bool.false_ne_true
  · have := congrArg (fun p ↦ (Codiscrete.equivFun p.2 0).down) hxy
    exact absurd this.symm Bool.false_ne_true
  · exact congrArg _ (show a = b from congrArg Prod.fst hxy)

/-- The projection `π : A × J ⟶ A` of the cylinder via `J` has the right lifting property against
every monomorphism of simplicial sets: given `K ↪ L`, a map `K ⟶ A × J` and a map `L ⟶ A` that
agree on `K`, there is a map `L ⟶ A × J` under the first and over the second.
Catalogue: ht-con-cylinder-object-for-simplicial-sets-via-j. -/
theorem coherentIsoCylinder_π_rlp (A : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coherentIsoCylinder A).π := by
  intro K L i hi
  have hi0 : Function.Injective (i.app (Opposite.op ⦋0⦌)) := by
    have := NatTrans.mono_iff_mono_app i |>.mp hi (Opposite.op ⦋0⦌)
    exact (mono_iff_injective _).mp this
  have vert : ∀ {X : SSet.{u}} (g : X ⟶ coherentIso.{u}) (n : SimplexCategoryᵒᵖ) (σ : X.obj n)
      (k : Fin (n.unop.len + 1)),
      Codiscrete.equivFun (g.app n σ) k =
        Codiscrete.equivFun (g.app _ (X.map (SimplexCategory.const ⦋0⦌ n.unop k).op σ)) 0 := by
    intro X g n σ k
    rw [NatTrans.naturality_apply]
    rfl
  let ext : ∀ {X : SSet.{u}} (φ : X _⦋0⦌ → ULift.{u} Bool), X ⟶ coherentIso.{u} :=
    fun {X} φ ↦
    { app n := TypeCat.ofHom fun σ ↦ Codiscrete.equivFun.symm
        fun k ↦ φ (X.map (SimplexCategory.const ⦋0⦌ n.unop k).op σ)
      naturality n m θ := by
        refine ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
        apply Codiscrete.equivFun.injective
        funext k
        simp only [types_comp_apply, TypeCat.ofHom_apply, Equiv.apply_symm_apply]
        rw [← Functor.map_comp_apply]
        have e : θ ≫ (SimplexCategory.const ⦋0⦌ m.unop k).op =
            (SimplexCategory.const ⦋0⦌ n.unop (θ.unop.toOrderHom k)).op := by
          rw [← SimplexCategory.const_comp, op_comp]
          rfl
        rw [e]
        rfl }
  have ext_app : ∀ {X : SSet.{u}} (φ : X _⦋0⦌ → ULift.{u} Bool) (n : SimplexCategoryᵒᵖ)
      (σ : X.obj n) (k : Fin (n.unop.len + 1)),
      Codiscrete.equivFun ((ext φ).app n σ) k =
        φ (X.map (SimplexCategory.const ⦋0⦌ n.unop k).op σ) := by
    intro X φ n σ k
    exact congrFun (Codiscrete.equivFun.apply_symm_apply _) k
  have key : ∀ (f : K ⟶ A ⊗ coherentIso.{u}) (g : L ⟶ A), f ≫ fst _ _ = i ≫ g →
      ∃ l : L ⟶ A ⊗ coherentIso.{u}, i ≫ l = f ∧ l ≫ fst _ _ = g := by
    intro f g w
    classical
    let a : K ⟶ coherentIso.{u} := f ≫ snd _ _
    let φ : L _⦋0⦌ → ULift.{u} Bool := fun v ↦
      if h : ∃ w, i.app _ w = v then Codiscrete.equivFun (a.app _ h.choose) 0 else ULift.up false
    have hext : i ≫ ext φ = a := by
      refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
      apply Codiscrete.equivFun.injective
      funext k
      rw [NatTrans.comp_app_apply, ext_app, ← NatTrans.naturality_apply, vert a n σ k]
      have h : ∃ w, i.app _ w = i.app _ (K.map (SimplexCategory.const ⦋0⦌ n.unop k).op σ) :=
        ⟨_, rfl⟩
      simp only [φ, dif_pos h]
      rw [hi0 h.choose_spec]
    refine ⟨lift g (ext φ), ?_, lift_fst _ _⟩
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, w]
    · rw [Category.assoc, lift_snd, hext]
  refine ⟨fun {f g} sq ↦ ⟨?_⟩⟩
  obtain ⟨l, h₁, h₂⟩ := key f g sq.w
  exact ⟨⟨l, h₁, h₂⟩⟩

/-- The projection `π : A × J ⟶ A` of the cylinder via `J` has the right lifting property against
every boundary inclusion `∂Δ[n] ⟶ Δ[n]`: it is a trivial fibration.
Catalogue: ht-con-cylinder-object-for-simplicial-sets-via-j. -/
theorem coherentIsoCylinder_π_hasLiftingProperty_boundary (A : SSet.{u}) (n : ℕ) :
    HasLiftingProperty (boundary.{u} n).ι (coherentIsoCylinder A).π :=
  coherentIsoCylinder_π_rlp A _ (inferInstance : Mono (boundary.{u} n).ι)

/-- The end `j₀` of the cylinder via `J` is natural in `A`: for `f : A ⟶ B`, the map `f × J` of
cylinders carries `j₀` on `A` to `j₀` on `B`.
Catalogue: ht-con-cylinder-object-for-simplicial-sets-via-j. -/
theorem coherentIsoCylinder_i₀_natural {A B : SSet.{u}} (f : A ⟶ B) :
    (coherentIsoCylinder A).i₀ ≫
        (f ▷ coherentIso.{u} : (coherentIsoCylinder A).I ⟶ (coherentIsoCylinder B).I) =
      f ≫ (coherentIsoCylinder B).i₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [coherentIsoCylinder]
  · simp [coherentIsoCylinder]

/-- The end `j₁` of the cylinder via `J` is natural in `A`: for `f : A ⟶ B`, the map `f × J` of
cylinders carries `j₁` on `A` to `j₁` on `B`.
Catalogue: ht-con-cylinder-object-for-simplicial-sets-via-j. -/
theorem coherentIsoCylinder_i₁_natural {A B : SSet.{u}} (f : A ⟶ B) :
    (coherentIsoCylinder A).i₁ ≫
        (f ▷ coherentIso.{u} : (coherentIsoCylinder A).I ⟶ (coherentIsoCylinder B).I) =
      f ≫ (coherentIsoCylinder B).i₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [coherentIsoCylinder]
  · simp [coherentIsoCylinder]

/-- The projection `π` of the cylinder via `J` is natural in `A`: for `f : A ⟶ B`, the map `f × J`
of cylinders lies over `f`.
Catalogue: ht-con-cylinder-object-for-simplicial-sets-via-j. -/
theorem coherentIsoCylinder_π_natural {A B : SSet.{u}} (f : A ⟶ B) :
    (f ▷ coherentIso.{u} : (coherentIsoCylinder A).I ⟶ (coherentIsoCylinder B).I) ≫
        (coherentIsoCylinder B).π =
      (coherentIsoCylinder A).π ≫ f := by
  simp [coherentIsoCylinder]

end SSet
