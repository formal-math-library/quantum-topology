import Canon.Lemmas.CategoryTheory.FiberCategory.ComapMonoidal

/-!
# Composition of restrictions of scalars along automorphisms of a central commutative algebra

Restriction of scalars along `f₂`, followed by restriction along `f₁`, is restriction along
`f₁ ≫ f₂`; the comparison is the identity on underlying objects. For automorphisms of a
commutative algebra of the Drinfeld centre that commute with the half-braiding, this comparison
is an isomorphism of monoidal functors for the relative tensor product
(`CentralCommAlgebra.TargetData.comapCoreMonoidal`), and each restriction is an equivalence.

## Main results

* `CentralCommAlgebra.comapCompIso`: the comparison isomorphism.
* `CentralCommAlgebra.TargetData.isMonoidal_comapCompIso`: it is monoidal.
-/

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits

namespace CategoryTheory.CentralCommAlgebra

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {𝔸 : CentralCommAlgebra D}

section Comp

variable (f₁ f₂ f₃ : 𝔸.obj.1 ⟶ 𝔸.obj.1) [IsMonHom f₁] [IsMonHom f₂] [IsMonHom f₃]

/-- Restriction of scalars along `f₂`, then along `f₁`, is restriction along `f₁ ≫ f₂`: the
identity on underlying objects. -/
def comapCompIso (h : f₁ ≫ f₂ = f₃) :
    Mod.comap (D := D) f₂ ⋙ Mod.comap (D := D) f₁ ≅ Mod.comap (D := D) f₃ :=
  NatIso.ofComponents
    (fun M =>
      { hom := Mod.Hom.mk' (𝟙 M.X) (by
          change (f₁ ▷ M.X ≫ f₂ ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)) ≫ 𝟙 M.X =
            𝔸.obj.1 ◁ 𝟙 M.X ≫ f₃ ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)
          rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← h,
            comp_whiskerRight, Category.assoc])
        inv := Mod.Hom.mk' (𝟙 M.X) (by
          change (f₃ ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)) ≫ 𝟙 M.X =
            𝔸.obj.1 ◁ 𝟙 M.X ≫ f₁ ▷ M.X ≫ f₂ ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)
          rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← h,
            comp_whiskerRight, Category.assoc])
        hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
        inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Restriction of scalars along `f₂`, then along `f₁`, is the identity functor when
`f₁ ≫ f₂ = 𝟙`: the identity on underlying objects. -/
def comapCompIdIso (h : f₁ ≫ f₂ = 𝟙 _) :
    Mod.comap (D := D) f₂ ⋙ Mod.comap (D := D) f₁ ≅ 𝟭 (Mod D 𝔸.obj.1) :=
  NatIso.ofComponents
    (fun M =>
      { hom := Mod.Hom.mk' (𝟙 M.X) (by
          change (f₁ ▷ M.X ≫ f₂ ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)) ≫ 𝟙 M.X =
            𝔸.obj.1 ◁ 𝟙 M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)
          rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
            ← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp])
        inv := Mod.Hom.mk' (𝟙 M.X) (by
          change ModObj.smul (M := 𝔸.obj.1) (X := M.X) ≫ 𝟙 M.X =
            𝔸.obj.1 ◁ 𝟙 M.X ≫ f₁ ▷ M.X ≫ f₂ ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)
          rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
            ← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp])
        hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
        inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

end Comp

/-- Restriction of scalars along an automorphism of the algebra is an equivalence of
categories, with inverse the restriction along the inverse automorphism. -/
theorem isEquivalence_comap (e : 𝔸.obj.1 ≅ 𝔸.obj.1) [IsMonHom e.hom] :
    (Mod.comap (D := D) e.hom).IsEquivalence :=
  (Equivalence.mk (Mod.comap (D := D) e.hom) (Mod.comap (D := D) e.inv)
    (comapCompIdIso e.inv e.hom e.inv_hom_id).symm
    (comapCompIdIso e.hom e.inv e.hom_inv_id)).isEquivalence_functor

/-- Along an equality of indices, the comparison of two restrictions of a module is the
identity on underlying objects. -/
theorem eqToHom_comap_hom {ι : Type*} (f : ι → (𝔸.obj.1 ⟶ 𝔸.obj.1)) [∀ i, IsMonHom (f i)]
    {i j : ι} (h : i = j) (M : Mod D 𝔸.obj.1) :
    (eqToHom (congrArg (fun i => (Mod.comap (D := D) (f i)).obj M) h)).hom = 𝟙 M.X := by
  subst h
  rfl

namespace TargetData

variable {m : MonoidalCategory (Mod D 𝔸.obj.1)} (t : 𝔸.TargetData m)
  (hs : ∀ M N : Mod D 𝔸.obj.1, IsSplitEpi (t.mu M N))
  (e₁ e₂ e₃ : 𝔸.obj.1 ≅ 𝔸.obj.1) [IsMonHom e₁.hom] [IsMonHom e₂.hom] [IsMonHom e₃.hom]
  (he₁ : ∀ X : D, e₁.hom ▷ X ≫ (𝔸.obj.2.β X).hom = (𝔸.obj.2.β X).hom ≫ X ◁ e₁.hom)
  (he₂ : ∀ X : D, e₂.hom ▷ X ≫ (𝔸.obj.2.β X).hom = (𝔸.obj.2.β X).hom ≫ X ◁ e₂.hom)
  (he₃ : ∀ X : D, e₃.hom ▷ X ≫ (𝔸.obj.2.β X).hom = (𝔸.obj.2.β X).hom ≫ X ◁ e₃.hom)

/-- The comparison of restriction along `e₂`, then along `e₁`, with restriction along their
composite is an isomorphism of monoidal functors. -/
theorem isMonoidal_comapCompIso (h : e₁.hom ≫ e₂.hom = e₃.hom) :
    letI := (t.comapCoreMonoidal e₁ he₁ hs).toMonoidal
    letI := (t.comapCoreMonoidal e₂ he₂ hs).toMonoidal
    letI := (t.comapCoreMonoidal e₃ he₃ hs).toMonoidal
    NatTrans.IsMonoidal (comapCompIso e₁.hom e₂.hom e₃.hom h).hom := by
  let := (t.comapCoreMonoidal e₁ he₁ hs).toMonoidal
  let := (t.comapCoreMonoidal e₂ he₂ hs).toMonoidal
  let := (t.comapCoreMonoidal e₃ he₃ hs).toMonoidal
  refine ⟨Mod.hom_ext _ _ ?_, fun M N => Mod.hom_ext _ _ ?_⟩
  · exact (Category.comp_id _).trans
      ((conj_comp_conj t.unitIso.hom.hom t.unitIso.inv.hom
        (congrArg Mod.Hom.hom t.unitIso.hom_inv_id) e₁.hom e₂.hom).trans
        (congrArg (fun x => t.unitIso.inv.hom ≫ x ≫ t.unitIso.hom.hom) h))
  · exact (Category.comp_id _).trans
      (t.tensorDesc_comp_eq_tensorHom_comp
        (M'' := (Mod.comap (D := D) e₁.hom).obj ((Mod.comap (D := D) e₂.hom).obj M))
        (M' := (Mod.comap (D := D) e₂.hom).obj M) (M := M)
        (N'' := (Mod.comap (D := D) e₁.hom).obj ((Mod.comap (D := D) e₂.hom).obj N))
        (N' := (Mod.comap (D := D) e₂.hom).obj N) (N := N)
        (M₃ := (Mod.comap (D := D) e₃.hom).obj M) (N₃ := (Mod.comap (D := D) e₃.hom).obj N)
        (𝟙 M.X) (𝟙 N.X) (𝟙 M.X) (𝟙 N.X) ((comapCompIso e₁.hom e₂.hom e₃.hom h).hom.app M)
        ((comapCompIso e₁.hom e₂.hom e₃.hom h).hom.app N) (𝟙 M.X) (𝟙 N.X) rfl rfl
        (t.condition_comap e₁ he₁ _ _) (t.condition_comap e₂ he₂ M N)
        (t.condition_comap e₃ he₃ M N))

end TargetData

end CategoryTheory.CentralCommAlgebra
