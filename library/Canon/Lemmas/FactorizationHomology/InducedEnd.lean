/-
The endomorphisms of a relative tensor product in a module category.
-/
import Canon.FactorizationHomology.MarkedPointModule.InducedModule
import Canon.Lemmas.CategoryTheory.Monoidal.InducedModule

/-!
# The relative tensor product as a coequalizer

`FactorizationHomology.IsInducedEnd k 𝔸 φ ρ` says that an algebra is that of the endomorphisms of
the module `B ⊗_R N`, which is given there by its universal property.  Here it is the usual
quotient of `B ⊗ N`.

* `FactorizationHomology.isInducedEnd_iff_of_isColimit`: the algebra is that of the endomorphisms
  of the coequalizer of `b ⊗ r ⊗ n ↦ b ⊗ r n` and `b ⊗ r ⊗ n ↦ b φ(r) ⊗ n`.
-/

universe v u u'

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction Opposite
open MonoidalRightAction (internalEnd internalHomEv)
open scoped MonObj

namespace FactorizationHomology

attribute [local instance] Bridge.leftActionOfRight

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M] [Preadditive M]
  {k : Type*} [CommSemiring k] [Linear k M] {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]
  {R B : Mon A} {φ : R ⟶ B} {N : M} [(MonoidalRightAction.actionLeft A N).IsLeftAdjoint]
  {ρ : R ⟶ Mon.braidedOpposite (internalEnd N)}

/-- **The relative tensor product as a coequalizer.**  Let `R` act on `N` by `r n = ev (ρ(r) ⊗ n)`,
and let `π : B ⊗ N ⟶ P` be a `B`-linear map to a `B`-module that is the coequalizer of the two maps
`b ⊗ r ⊗ n ↦ b ⊗ r n` and `b ⊗ r ⊗ n ↦ b φ(r) ⊗ n`.  If `B ⊗ -` preserves this coequalizer, the
algebra of the endomorphisms of the induced module is that of the endomorphisms of `P`. -/
theorem isInducedEnd_iff_of_isColimit {P : Mod M B.X} {π : B.X ⊙ₗ N ⟶ P.X}
    (hlin : B.X ⊴ₗ π ≫ γ[B.X, P.X] = (αₗ B.X B.X N).inv ≫ μ[B.X] ⊵ₗ N ≫ π)
    (w : (B.X ⊴ₗ (ρ.hom ⊵ₗ N ≫ internalHomEv N N)) ≫ π =
      ((αₗ B.X R.X N).inv ≫ (B.X ◁ φ.hom ≫ μ[B.X]) ⊵ₗ N) ≫ π)
    (h : IsColimit (Cofork.ofπ π w))
    [PreservesColimit (parallelPair (B.X ⊴ₗ (ρ.hom ⊵ₗ N ≫ internalHomEv N N))
      ((αₗ B.X R.X N).inv ≫ (B.X ◁ φ.hom ≫ μ[B.X]) ⊵ₗ N)) (actionLeft M B.X)] :
    IsInducedEnd k 𝔸 φ ρ ↔ ∃ e : 𝔸 ≃* (End P)ᵐᵒᵖ, IsLinearMap k fun a => (e a).unop.hom := by
  let _ : ModObj R.X N := ((Mod.comap ρ.hom).obj (moduleOverEnd N)).mod
  have : Epi (B.X ⊴ₗ π) :=
    epi_of_isColimit_cofork (isColimitCoforkMapOfIsColimit (actionLeft M B.X) w h)
  -- the map `n ↦ 1 ⊗ n` is linear over `R`
  have hu : γ[R.X, N] ≫ (λₗ N).inv ≫ η[B.X] ⊵ₗ N ≫ π =
      R.X ⊴ₗ ((λₗ N).inv ≫ η[B.X] ⊵ₗ N ≫ π) ≫ φ.hom ⊵ₗ P.X ≫ γ[B.X, P.X] := by
    rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc]
    refine (congrArg (fun t => _ ≫ _ ≫ t) w).trans ?_
    rw [action_exchange_assoc, Mod.smul_unit hlin]
    have h₁ := Mod.one_actMiddle φ.hom N
    exact (reassoc_of% h₁) π
  let u : (Mod.comap ρ.hom).obj (moduleOverEnd N) ⟶ (Mod.comap φ.hom).obj P := Mod.Hom.mk' _ hu
  have r : (Mod.comap φ.hom ⋙
      coyoneda.obj (op ((Mod.comap ρ.hom).obj (moduleOverEnd N)))).CorepresentableBy P :=
    { homEquiv := fun {Q} => Equiv.ofBijective (fun g => u ≫ (Mod.comap φ.hom).map g)
        ((Function.bijective_iff_existsUnique _).2 fun v => by
          obtain ⟨g, hg, hg'⟩ := Mod.existsUnique_hom w h hlin v.hom v.isModHom.smul_hom
          exact ⟨g, Mod.hom_ext _ _ hg, fun g' h' => hg' g' (congrArg Mod.Hom.hom h')⟩)
      homEquiv_comp := fun g f => by
        change u ≫ (Mod.comap φ.hom).map (f ≫ g) =
          (u ≫ (Mod.comap φ.hom).map f) ≫ (Mod.comap φ.hom).map g
        rw [Functor.map_comp, Category.assoc] }
  refine ⟨fun ⟨P', r', e, he⟩ => ?_, fun ⟨e, he⟩ => ⟨P, r, e, he⟩⟩
  -- induced modules are isomorphic
  let i := r'.uniqueUpToIso r
  refine ⟨e.trans i.conj.op, fun a b => ?_, fun c a => ?_⟩
  · change i.inv.hom ≫ (e (a + b)).unop.hom ≫ i.hom.hom =
      i.inv.hom ≫ (e a).unop.hom ≫ i.hom.hom + i.inv.hom ≫ (e b).unop.hom ≫ i.hom.hom
    simp only [he.map_add, Preadditive.add_comp, Preadditive.comp_add]
  · change i.inv.hom ≫ (e (c • a)).unop.hom ≫ i.hom.hom =
      c • (i.inv.hom ≫ (e a).unop.hom ≫ i.hom.hom)
    simp only [he.map_smul, Linear.smul_comp, Linear.comp_smul]

end FactorizationHomology
