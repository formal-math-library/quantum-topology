/-
Bimodules of linear categories are linear functors on the linear product.
-/
import Canon.CategoryTheory.Linear.RightModules.LinearBimodule
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Published3.Category.LinearTensor

/-!
# Bimodules as functors on the linear product

A bimodule between two linear categories `C` and `D` over a field, given as a functor from `Cᵒᵖ` to
right modules over `D`, is a linear functor from the linear product `Cᵒᵖ ⊠ D` to vector spaces.

## Main definition

* `CategoryTheory.Linear.RightModule.toBimodule`: the bimodule `X ↦ (Y ↦ G (X, Y))` of a linear
  functor `G` on the linear product.

## Main result

* `CategoryTheory.Linear.RightModule.isEquivalence_toBimodule`: every bimodule is of this form, and
  the transformations are the same.
-/

universe v

open CategoryTheory TensorProduct

noncomputable section

namespace CategoryTheory.Linear.RightModule

attribute [local instance] TensorCat.opLinear

variable (k : Type v) [Field k] (C : Type v) [SmallCategory C] [Preadditive C] [Linear k C]
  (D : Type v) [SmallCategory D] [Preadditive D] [Linear k D]

variable {k C D} in
/-- Two transformations between bimodules agree if they agree at all pairs of objects. -/
theorem bimodule_hom_ext {K L : Bimodule k C D} {φ ψ : K ⟶ L}
    (h : ∀ X Y, (φ.hom.app X).hom.app Y = (ψ.hom.app X).hom.app Y) : φ = ψ :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun X =>
    ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun Y => h X Y

/-- The bimodule `X ↦ (Y ↦ G (X, Y))` of a linear functor `G` on the linear product `Cᵒᵖ ⊠ D`. -/
def toBimodule : RightModule k (LinearTensor k Cᵒᵖ D) ⥤ Bimodule k C D where
  obj G :=
    { obj :=
        { obj X := ⟨(Published3.LinearTensor.pair k Cᵒᵖ D).obj X ⋙ G.obj, fun _ _ r f g =>
            (congrArg G.obj.map ((tmul_add (𝟙 X) (r • f) g).trans
              (congrArg (· + _) (tmul_smul r (𝟙 X) f)))).trans (G.property r _ _)⟩
          map f := ⟨Functor.whiskerRight ((Published3.LinearTensor.pair k Cᵒᵖ D).map f) G.obj⟩
          map_id X := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun Y =>
            (congrArg G.obj.map (congr_app (Functor.map_id _ X) Y)).trans (G.obj.map_id _)
          map_comp f g := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun Y =>
            (congrArg G.obj.map (congr_app (Functor.map_comp _ f g) Y)).trans
              (G.obj.map_comp _ _) }
      property := ⟨fun _ _ r f g => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun Y =>
        (congrArg G.obj.map ((add_tmul (r • f.op) g.op (𝟙 Y)).trans
          (congrArg (· + _) (smul_tmul' r f.op (𝟙 Y)).symm))).trans (G.property r _ _)⟩ }
  map φ := ⟨{ app X := ⟨Functor.whiskerLeft _ φ.hom⟩
              naturality _ _ f := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun Y =>
                φ.hom.naturality _ }⟩

instance (G : RightModule k (LinearTensor k Cᵒᵖ D)) : G.obj.Additive :=
  ⟨fun {_ _ f g} => by simpa using G.property 1 f g⟩

/-- A linear functor to vector spaces is additive and linear. -/
theorem additive_linear_of_isLinearCopresheaf {E : Type*} [Category.{v} E] [Preadditive E]
    [Linear k E] {G : E ⥤ ModuleCat.{v} k} (h : IsLinearCopresheaf k E G) :
    ∃ _ : G.Additive, G.Linear k :=
  have h1 : G.Additive := ⟨fun {_ _ f g} => by
    have := h 1 f g
    rwa [one_smul, one_smul] at this⟩
  ⟨h1, ⟨fun f r => by
    have := h r f 0
    rwa [add_zero, G.map_zero, add_zero] at this⟩⟩

variable {k C D} in
/-- A tensor of two morphisms is the composite of its two factors. -/
theorem tmul_eq_compₗ {X X' : Cᵒᵖ} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    LinearTensor.compₗ (k := k) ⟨X, Y⟩ ⟨X', Y⟩ ⟨X', Y'⟩ (f ⊗ₜ[k] 𝟙 Y) (𝟙 X' ⊗ₜ[k] g) =
      f ⊗ₜ[k] g := by
  simp [LinearTensor.compₗ]

/-- **Bimodules are linear functors on the linear product.** Every bimodule between the linear
categories `C` and `D` comes from a linear functor `Cᵒᵖ ⊠ D ⥤ Vect`, and the transformations between
two bimodules are those of the functors. -/
theorem isEquivalence_toBimodule : (toBimodule k C D).IsEquivalence where
  faithful := ⟨fun {G H φ ψ} h => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun ⟨X, Y⟩ =>
    congrArg (fun χ => (χ.hom.app X).hom.app Y) h⟩
  full := ⟨fun {G H} φ => ⟨⟨Published3.LinearTensor.natTrans
    (fun p => (φ.hom.app p.fst).hom.app p.snd) fun {p p'} f g => by
      have h1 := congrArg (fun χ => χ.hom.app p.snd) (φ.hom.naturality f)
      have h2 := (φ.hom.app p'.fst).hom.naturality g
      have key (G : RightModule k (LinearTensor k Cᵒᵖ D)) :=
        (congrArg G.obj.map (tmul_eq_compₗ (k := k) f g)).symm.trans (G.obj.map_comp _ _)
      exact (congrArg (· ≫ _) (key G)).trans <| (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) h2).trans <| (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _) h1).trans <| (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (key H)).symm⟩,
    bimodule_hom_ext fun X Y => rfl⟩⟩
  essSurj := ⟨fun K => by
    let F : Cᵒᵖ ⥤ D ⥤ ModuleCat.{v} k := K.obj ⋙ (IsLinearCopresheaf k D).ι
    have h1 (X) := additive_linear_of_isLinearCopresheaf k (G := F.obj X) (K.obj.obj X).property
    have h2 (Y) := additive_linear_of_isLinearCopresheaf k (G := F.flip.obj Y) fun _ _ r f g =>
      congrArg (fun χ => χ.hom.app Y) (K.property.map_linear r f.unop g.unop)
    have h3 (X) : (F.obj X).Additive := (h1 X).1
    have h4 (X) : (F.obj X).Linear k := (h1 X).2
    have h5 (Y) : (F.flip.obj Y).Additive := (h2 Y).1
    have h6 (Y) : (F.flip.obj Y).Linear k := (h2 Y).2
    refine ⟨⟨Published3.LinearTensor.lift F, fun _ _ r f g => ?_⟩, ⟨?_⟩⟩
    · rw [Functor.map_add, Functor.map_smul]
    · refine ObjectProperty.isoMk _ <| NatIso.ofComponents (fun X => ObjectProperty.isoMk _ <|
        NatIso.ofComponents (fun Y => Iso.refl _) fun {Y Y'} g => ?_) fun {X X'} f =>
          ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun Y => ?_
      · have h : (F.map (𝟙 X)).app Y ≫ (F.obj X).map g = (F.obj X).map g := by
          rw [F.map_id, NatTrans.id_app, Category.id_comp]
        exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)
      · have h : (F.map f).app Y ≫ (F.obj X').map (𝟙 Y) = (F.map f).app Y := by
          rw [(F.obj X').map_id, Category.comp_id]
        exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)⟩

end CategoryTheory.Linear.RightModule

end
