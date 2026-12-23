/-
The right regular central algebras as module categories over their target.
-/
import Canon.PrTensor.RightRegular

/-!
# Right regular central algebras are regular modules

An `A`–`B`-central algebra `C` is a module category over `B` by `c ⊙ b = c ⊗ F (𝟙 ⊠ b)`, Mathlib's
right action `PrTensor.CentralAlg.rightAction`. `PrTensor.CentralAlg.IsRightRegular` asks that
`b ↦ F (𝟙 ⊠ b)` is an equivalence of `B` with `C`.

## Main results

* `Checks.RightRegularModule.isRightRegular_iff_exists_rightLinear`: this holds exactly if some
  equivalence of `B` with `C` is one of module categories over `B`, where `B` acts on itself by its
  tensor product.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal PrTensor

universe u

namespace Checks.RightRegularModule

/-- Tensoring with an object that has a tensor inverse is an equivalence. -/
theorem isEquivalence_tensorLeft {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}
    (i : X ⊗ Y ≅ 𝟙_ C) (j : Y ⊗ X ≅ 𝟙_ C) : (tensorLeft X).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Y)
    ((leftUnitorNatIso C).symm ≪≫ (curriedTensor C).mapIso j.symm ≪≫ tensorLeftTensor Y X)
    ((tensorLeftTensor X Y).symm ≪≫ (curriedTensor C).mapIso i ≪≫
      leftUnitorNatIso C)).isEquivalence_functor

attribute [local instance] CentralAlg.rightAction sectRMonoidal

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The functor `b ↦ F (𝟙 ⊠ b)` is one of module categories over `B`. -/
theorem nonempty_rightLinear (C : CentralAlg A B) :
    Nonempty (Functor.RightLinear (D := B.carrier) (C.right ⋙ Center.forget C.carrier)
      B.carrier) := by
  let F : B.carrier ⥤ C.carrier := C.right ⋙ Center.forget C.carrier
  let _ : F.Monoidal := inferInstanceAs (C.right ⋙ Center.forget C.carrier).Monoidal
  exact ⟨({
    μᵣ d c := μ F d c
    δᵣ d c := δ F d c
    μᵣ_naturality_right d c c' f := μ_natural_right F d f
    μᵣ_naturality_left f c := μ_natural_left F f c
    μᵣ_associativity d c c' := show μ F d (c ⊗ c') ≫ F.map (α_ d c c').inv =
        (F.obj d ◁ δ F c c' ≫ (α_ (F.obj d) (F.obj c) (F.obj c')).inv) ≫ μ F d c ▷ F.obj c' ≫
          μ F (d ⊗ c) c' by simp [← Functor.LaxMonoidal.associativity_inv]
    μᵣ_unitality d := show F.obj d ◁ η F ≫ (ρ_ (F.obj d)).hom =
        μ F d (𝟙_ B.carrier) ≫ F.map (ρ_ d).hom by simp [Functor.LaxMonoidal.right_unitality]
    δᵣ_naturality_right d c c' f := (δ_natural_right F d f).symm
    δᵣ_naturality_left f c := (δ_natural_left F f c).symm
    δᵣ_associativity d c c' := show δ F d (c ⊗ c') ≫ F.obj d ◁ δ F c c' ≫
        (α_ (F.obj d) (F.obj c) (F.obj c')).inv =
          F.map (α_ d c c').inv ≫ δ F (d ⊗ c) c' ≫ δ F d c ▷ F.obj c' by simp
    δᵣ_unitality_inv d := show (ρ_ (F.obj d)).inv ≫ F.obj d ◁ ε F =
      F.map (ρ_ d).inv ≫ δ F d (𝟙_ B.carrier) by simp
    μᵣ_comp_δᵣ d c := Functor.Monoidal.μ_δ F d c
    δᵣ_comp_μᵣ d c := Functor.Monoidal.δ_μ F d c } : F.RightLinear B.carrier)⟩

/-- **Right regular central algebras are regular modules.** An `A`–`B`-central algebra is right
regular exactly if it is equivalent to `B` as a module category over `B`. -/
theorem isRightRegular_iff_exists_rightLinear (C : CentralAlg A B) :
    C.IsRightRegular ↔ ∃ e : B.carrier ⥤ C.carrier,
      e.IsEquivalence ∧ Nonempty (e.RightLinear B.carrier) := by
  refine ⟨fun h => ⟨C.right ⋙ Center.forget C.carrier, h, nonempty_rightLinear C⟩,
    fun ⟨e, he, ⟨hl⟩⟩ => ?_⟩
  let F : B.carrier ⥤ C.carrier := C.right ⋙ Center.forget C.carrier
  let X := e.obj (𝟙_ B.carrier)
  let i : F ⋙ tensorLeft X ≅ e := NatIso.ofComponents
    (fun b => Functor.RightLinear.μᵣIso e (𝟙_ B.carrier) b ≪≫ e.mapIso (λ_ b)) fun {b b'} f => by
      have h := Functor.LaxRightLinear.μᵣ_naturality_right e (𝟙_ B.carrier) f
      have h' : e.map (𝟙_ B.carrier ◁ f) ≫ e.map (λ_ b').hom = e.map (λ_ b).hom ≫ e.map f :=
        (e.map_comp _ _).symm.trans
          ((congrArg e.map (leftUnitor_naturality f)).trans (e.map_comp _ _))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))
  let j := i.app (e.objPreimage (𝟙_ C.carrier)) ≪≫ e.objObjPreimageIso (𝟙_ C.carrier)
  have := isEquivalence_tensorLeft j ((C.right.obj (e.objPreimage (𝟙_ C.carrier))).2.β X ≪≫ j)
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_right F (tensorLeft X)

end Checks.RightRegularModule
