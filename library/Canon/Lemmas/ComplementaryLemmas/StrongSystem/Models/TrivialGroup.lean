/-
The invariants under the trivial group, for systems of categories with compatible actions.
-/
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.Published3.ModuleCategory.ObjectModuleFunctor.Sanity
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.StrongAction

/-!
# Invariants under the trivial group

Let a monoidal category `H` act on `C`, and let `H'` act on `D` and on `C` through a monoidal functor
`π` from `H'` to `H`. If `π` is an equivalence, the `H'`-linear functors from `H` to `D` are given
by the objects of `D`: the invariants under the trivial group are the whole category. So the objects
of `C` give all these functors, through an `H'`-linear functor `F` from `C` to `D`, exactly if `F`
is an equivalence.

## Main results

* `ComplementaryLemmas.StrongSystem.isEquivalence_precomp`: an equivalence of module categories gives an
  equivalence of the categories of linear functors from them.
* `ComplementaryLemmas.StrongSystem.isEquivalence_toInvariants_iff`: the statement above.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat Functor.OplaxLeftLinear
  Functor.LaxLeftLinear Functor.LeftLinear

namespace ComplementaryLemmas.StrongSystem

variable {H' : Type*} [Category H'] [MonoidalCategory H'] {D : Type*} [Category D]
  [MonoidalLeftAction H' D]

section Precomp

variable {M N : Type*} [Category M] [Category N] [MonoidalLeftAction H' M]
  [MonoidalLeftAction H' N]

variable (D) in
/-- A linear functor followed by linear functors. -/
def precomp (Q : ModuleFunctor H' M N) : ModuleFunctor H' N D ⥤ ModuleFunctor H' M D where
  obj G := ⟨Q.toFunctor ⋙ G.toFunctor⟩
  map {G G'} α :=
    { natTrans := Functor.whiskerLeft Q.toFunctor α.natTrans
      comm c m := by
        show α.natTrans.app _ ≫ G'.toFunctor.map _ ≫ δₗ G'.toFunctor c _ =
          (G.toFunctor.map _ ≫ δₗ G.toFunctor c _) ≫ c ⊴ₗ α.natTrans.app _
        rw [Category.assoc, ← α.comm, NatTrans.naturality_assoc] }

/-- An equivalence of module categories gives an equivalence of the categories of linear functors
from them. -/
theorem isEquivalence_precomp (Q : ModuleFunctor H' M N) [Q.toFunctor.IsEquivalence] :
    (precomp D Q).IsEquivalence where
  faithful := ⟨fun {G G' α β} h => ModuleFunctor.hom_ext
    (((Functor.whiskeringLeft M N D).obj Q.toFunctor).map_injective
      (congrArg (fun α : ModuleFunctor.Hom _ _ => α.natTrans) h))⟩
  full := ⟨fun {G G'} α => by
    obtain ⟨β, hβ⟩ := ((Functor.whiskeringLeft M N D).obj Q.toFunctor).map_surjective α.natTrans
    have hβ' (m : M) : β.app (Q.toFunctor.obj m) = α.natTrans.app m :=
      congrArg (fun γ : Q.toFunctor ⋙ G.toFunctor ⟶ Q.toFunctor ⋙ G'.toFunctor => γ.app m) hβ
    have h (c : H') (m : M) : β.app (c ⊙ₗ Q.toFunctor.obj m) ≫ δₗ G'.toFunctor c _ =
        δₗ G.toFunctor c _ ≫ c ⊴ₗ β.app (Q.toFunctor.obj m) := by
      have h : β.app (Q.toFunctor.obj (c ⊙ₗ m)) ≫ G'.toFunctor.map (δₗ Q.toFunctor c m) ≫
          δₗ G'.toFunctor c _ = (G.toFunctor.map (δₗ Q.toFunctor c m) ≫ δₗ G.toFunctor c _) ≫
            c ⊴ₗ β.app (Q.toFunctor.obj m) := by
        rw [hβ', hβ']
        exact α.comm c m
      rw [← β.naturality_assoc, Category.assoc] at h
      exact (cancel_epi (G.toFunctor.map (δₗ Q.toFunctor c m))).1 h
    refine ⟨⟨β, fun c n => ?_⟩, ModuleFunctor.hom_ext hβ⟩
    let e := Q.toFunctor.objObjPreimageIso n
    rw [← cancel_epi (G.toFunctor.map (c ⊴ₗ e.hom)), NatTrans.naturality_assoc,
      δₗ_naturality_right, reassoc_of% (h c _), reassoc_of% (δₗ_naturality_right G.toFunctor c e.hom),
      ← actionHomRight_comp, ← actionHomRight_comp, β.naturality]⟩
  essSurj := ⟨fun K => by
    let e := Q.toFunctor.asEquivalence
    let _ : e.functor.LeftLinear H' := Q.leftLinear
    let _ := inverseLeftLinear (C := H') e
    refine ⟨⟨e.inverse ⋙ K.toFunctor⟩, ⟨ModuleFunctor.isoMk
      (Functor.isoWhiskerRight e.unitIso.symm K.toFunctor) fun c m => ?_⟩⟩
    change K.toFunctor.map (e.unitInv.app (c ⊙ₗ m)) ≫ δₗ K.toFunctor c m =
      (K.toFunctor.map (e.inverse.map (δₗ e.functor c m)) ≫ K.toFunctor.map (δₗ e.inverse c _) ≫
        δₗ K.toFunctor c (e.inverse.obj (e.functor.obj m))) ≫ c ⊴ₗ K.toFunctor.map (e.unitInv.app m)
    have h := unit_comp_map_δₗ_comp_δₗ_inverse (C := H') e c m
    rw [Category.assoc, Category.assoc, ← δₗ_naturality_right, ← K.toFunctor.map_comp_assoc,
      ← K.toFunctor.map_comp_assoc, ← cancel_epi (K.toFunctor.map (e.unit.app (c ⊙ₗ m))),
      ← K.toFunctor.map_comp_assoc, ← K.toFunctor.map_comp_assoc, Category.assoc, reassoc_of% h,
      ← actionHomRight_comp]
    simp⟩

end Precomp

variable {H : Type*} [Category H] [MonoidalCategory H] (π : H' ⥤ H) [π.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A monoidal functor as a linear functor. -/
def ofMonoidal : ModuleFunctor H' H' (RestrictAlong π H) where
  toFunctor := π
  leftLinear :=
    { μₗ := fun c c' => μ π c c'
      δₗ := fun c c' => δ π c c'
      μₗ_naturality_left := fun f c => μ_natural_left π f c
      μₗ_naturality_right := fun c _ _ f => μ_natural_right π c f
      μₗ_associativity := fun c d m => by
        change μ π (c ⊗ d) m ≫ π.map (α_ c d m).hom = (δ π c d ▷ π.obj m ≫ (α_ _ _ _).hom) ≫
          π.obj c ◁ μ π d m ≫ μ π c (d ⊗ m)
        rw [Category.assoc, ← Functor.LaxMonoidal.associativity,
          Functor.Monoidal.whiskerRight_δ_μ_assoc]
      μₗ_unitality := fun m => by
        change η π ▷ π.obj m ≫ (λ_ (π.obj m)).hom = μ π (𝟙_ H') m ≫ π.map (λ_ m).hom
        simp
      δₗ_naturality_left := fun f c => (δ_natural_left π f c).symm
      δₗ_naturality_right := fun c _ _ f => (δ_natural_right π c f).symm
      δₗ_associativity := fun c d m => by
        change δ π (c ⊗ d) m ≫ δ π c d ▷ π.obj m ≫ (α_ _ _ _).hom =
          π.map (α_ c d m).hom ≫ δ π c (d ⊗ m) ≫ π.obj c ◁ δ π d m
        simp
      δₗ_unitality_inv := fun m => by
        change (λ_ (π.obj m)).inv ≫ ε π ▷ π.obj m = π.map (λ_ m).inv ≫ δ π (𝟙_ H') m
        simp
      μₗ_comp_δₗ := fun c c' => Functor.Monoidal.μ_δ π c c'
      δₗ_comp_μₗ := fun c c' => Functor.Monoidal.δ_μ π c c' }

variable {C : Type*} [Category C] [MonoidalLeftAction H C]

/-- The linear functors that belong to the objects of `C`, through a linear functor `F` from `C` to
`D`, are those that belong to the values of `F`. -/
def toInvariantsCompIso (F : ModuleFunctor H' (RestrictAlong π C) D) :
    toInvariants π F ⋙ precomp D (ofMonoidal π) ≅
      (show C ⥤ D from F.toFunctor) ⋙ Published3.objectModuleFunctor H' D :=
  NatIso.ofComponents (fun X => ModuleFunctor.isoMk
    (NatIso.ofComponents (fun c => (μₗIso F.toFunctor c X).symm)
      fun f => δₗ_naturality_left F.toFunctor f X)
    fun c c' => by
      let F' : C ⥤ D := F.toFunctor
      let d := Functor.OplaxMonoidal.δ π c c' ⊵ₗ X
      let a := (αₗ (π.obj c) (π.obj c') X).hom
      let Y : C := π.obj c' ⊙ₗ X
      have h : δₗ F.toFunctor (c ⊗ c') X ≫ (αₗ c c' (F'.obj X)).hom =
        F'.map (d ≫ a) ≫ δₗ F.toFunctor c Y ≫ c ⊴ₗ δₗ F.toFunctor c' X :=
          δₗ_associativity F.toFunctor c c' X
      refine h.trans ?_
      change _ = (F'.map d ≫ F'.map a ≫ δₗ F.toFunctor c Y) ≫ c ⊴ₗ δₗ F.toFunctor c' X
      rw [F'.map_comp, Category.assoc, Category.assoc]
      exact congrArg (F'.map d ≫ ·) (Category.assoc _ _ _).symm)
    fun {X Y} f => ModuleFunctor.hom_ext (NatTrans.ext (funext fun c =>
      δₗ_naturality_right F.toFunctor c f))

/-- If `π` is an equivalence, the linear functors from `H` to `D` are given by the objects of `C`,
through a linear functor from `C` to `D`, exactly if this functor is an equivalence. -/
theorem isEquivalence_toInvariants_iff [π.IsEquivalence]
    (F : ModuleFunctor H' (RestrictAlong π C) D) :
    (toInvariants π F).IsEquivalence ↔ F.toFunctor.IsEquivalence := by
  let F' : C ⥤ D := F.toFunctor
  let T := Published3.objectModuleFunctor H' D
  let P := precomp D (ofMonoidal π)
  have : T.IsEquivalence := Published3.ObjectModuleFunctorSanity.isEquivalence H' D
  have : (ofMonoidal π).toFunctor.IsEquivalence := inferInstanceAs π.IsEquivalence
  have : P.IsEquivalence := isEquivalence_precomp _
  constructor
  · intro _
    have : (F' ⋙ T).IsEquivalence := Functor.isEquivalence_of_iso (toInvariantsCompIso π F)
    exact Functor.isEquivalence_of_comp_right F' T
  · intro (_ : F'.IsEquivalence)
    have : (toInvariants π F ⋙ P).IsEquivalence :=
      Functor.isEquivalence_of_iso (toInvariantsCompIso π F).symm
    exact Functor.isEquivalence_of_comp_right _ P

variable {π} in
/-- If `π` is an equivalence and the linear functors from `H` to `D` are given by the objects of `C`,
through a linear functor from `C` to `D`, then this functor is an equivalence. -/
theorem isEquivalence_of_toInvariants [π.IsEquivalence]
    (F : ModuleFunctor H' (RestrictAlong π C) D) [h : (toInvariants π F).IsEquivalence] :
    F.toFunctor.IsEquivalence :=
  (isEquivalence_toInvariants_iff π F).1 h

end ComplementaryLemmas.StrongSystem
