import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedTrivial
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# The bundle of a trivial representation is free

The inverse image of a free module is free, and the bundle of a trivial representation with a
basis of `n` members is the free module of rank `n`, compatibly with inverse images.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (I : Type u)

/-- The preimage map of opens is final, as it reaches the whole space. -/
theorem final_opensMap : (TopologicalSpace.Opens.map g.base).Final :=
  ⟨fun U => isConnected_of_isTerminal _ (x := StructuredArrow.mk (homOfLE le_top :
      U ⟶ (TopologicalSpace.Opens.map g.base).obj ⊤)) (IsTerminal.ofUniqueHom
        (fun _ => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
        (fun _ _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)))⟩

/-- The free module on a type of generators. -/
abbrev freeModule (X : Scheme.{u}) (I : Type u) : X.Modules :=
  SheafOfModules.free I

/-- The inverse image of a free module is free. -/
def freePullback :
    (pullback g).obj (freeModule Y I) ≅ (freeModule X I) :=
  haveI : (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (pushforward g).IsRightAdjoint
  haveI := final_opensMap g
  SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I

variable {I}

/-- A generator of a free module. -/
abbrev freeGen (i : I) : structureModule X ⟶ (freeModule X I) :=
  SheafOfModules.ιFree (R := X.ringCatSheaf) i

/-- The identification of the inverse image of a free module on generators. -/
theorem map_ιFree_freePullback (i : I) :
    (pullback g).map (Scheme.Modules.freeGen (X := Y) i) ≫ (freePullback g I).hom =
      unitPullback g ≫ Scheme.Modules.freeGen (X := X) i :=
  haveI : (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (pushforward g).IsRightAdjoint
  haveI := final_opensMap g
  SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom g.toRingCatSheafHom i

/-- Maps out of an inverse image of a free module agree if they agree on its generators. -/
theorem pullback_free_hom_ext {M : X.Modules}
    {φ ψ : (pullback g).obj (freeModule Y I) ⟶ M}
    (h : ∀ i : I, (pullback g).map (Scheme.Modules.freeGen (X := Y) i) ≫ φ =
      (pullback g).map (Scheme.Modules.freeGen (X := Y) i) ≫ ψ) : φ = ψ := by
  refine ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
    (Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ fun i => ?_)
  exact (Adjunction.homEquiv_naturality_left _ _ _).symm.trans
    ((congrArg _ (h i)).trans (Adjunction.homEquiv_naturality_left _ _ _))

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.SquareRoot

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
variable {V : FDComod.{u, u} k H} (htriv : ∀ v : V, V.coact v = TensorProduct.tmul k v (1 : H))
  {n : ℕ} (b : Module.Basis (Fin n) k V)
  (hfix : ∀ (U : Y.Opens) (a : totalSections f π U),
    projMap (H := H) f π U a = actMap f π α hα U a → ∃! r : Γ(Y, U), toTotal f π U r = a)

include hfix in
lemma constHom_coordHom (i j : Fin n) :
    constHom f π α hα htriv (b i) ≫ coordHom f π α hα htriv (b.coord j) hfix =
      if i = j then 𝟙 _ else 0 := by
  have h := congrArg (fun φ => biproduct.ι (fun _ : Fin n => Scheme.Modules.structureModule Y) i ≫
    φ ≫ biproduct.π (fun _ : Fin n => Scheme.Modules.structureModule Y) j)
      (trivialIso f π α hα htriv hfix b).hom_inv_id
  simpa [trivialIso, biproduct.ι_π] using h

include hfix in
lemma sum_coordHom_constHom :
    ∑ i, coordHom f π α hα htriv (b.coord i) hfix ≫ constHom f π α hα htriv (b i) =
      𝟙 (associatedBundle f π α hα V) :=
  biproduct.lift_desc.symm.trans (trivialIso f π α hα htriv hfix b).inv_hom_id

/-- The free module of rank `n` is the bundle of a trivial representation with `n` basis
vectors. -/
def trivialFreeIso :
    Scheme.Modules.freeModule Y (ULift.{u} (Fin n)) ≅ associatedBundle f π α hα V where
  hom := Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan (ULift.{u} (Fin n)))
    fun i => constHom f π α hα htriv (b i.down)
  inv := ∑ i : Fin n, coordHom f π α hα htriv (b.coord i) hfix ≫
    Scheme.Modules.freeGen (X := Y) (ULift.up i)
  hom_inv_id := by
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _) _ _ fun i => ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Cofan.IsColimit.fac _ _ i))).trans ?_
    refine (Preadditive.comp_sum _ _ _).trans ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    rw [Finset.sum_eq_single i.down]
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((constHom_coordHom f π α hα htriv b hfix i.down i.down).trans (if_pos rfl)))).trans
          (Category.id_comp _)
    · intro j _ hj
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((constHom_coordHom f π α hα htriv b hfix i.down j).trans (if_neg (Ne.symm hj))))).trans
          zero_comp
    · simp
  inv_hom_id := by
    refine (Preadditive.sum_comp _ _ _).trans ?_
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (sum_coordHom_constHom f π α hα htriv b hfix)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Cofan.IsColimit.fac _ _ (ULift.up i)))

/-- The generators of the free module go to the constant sections. -/
theorem ιFree_trivialFreeIso (i : ULift.{u} (Fin n)) :
    Scheme.Modules.freeGen (X := Y) i ≫ (trivialFreeIso f π α hα htriv b hfix).hom =
      constHom f π α hα htriv (b i.down) :=
  Cofan.IsColimit.fac _ _ i

variable {Y₁ P₁ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (π₁ : P₁ ⟶ Y₁)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (hfix₁ : ∀ (U : Y₁.Opens) (a : totalSections f₁ π₁ U),
    projMap (H := H) f₁ π₁ U a = actMap f₁ π₁ α₁ hα₁ U a →
      ∃! r : Γ(Y₁, U), toTotal f₁ π₁ U r = a)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ g)
  (hequiv : α₁ ≫ q = productMap f f₁ π π₁ g hg q hq ≫ α)

/-- The identification with a free module commutes with inverse images. -/
theorem trivialFreeIso_comparison :
    (Scheme.Modules.pullback g).map (trivialFreeIso f π α hα htriv b hfix).hom ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
          (associatedBundlePullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V) =
      (Scheme.Modules.freePullback g _).hom ≫
        (trivialFreeIso f₁ π₁ α₁ hα₁ htriv b hfix₁).hom := by
  refine Scheme.Modules.pullback_free_hom_ext g fun i => ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg _ (ιFree_trivialFreeIso f π α hα htriv b hfix i))))).trans ?_
  refine (constHom_comparison f π α hα htriv f₁ π₁ α₁ hα₁ g hg q hq hequiv (b i.down)).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (Scheme.Modules.map_ιFree_freePullback g i)).symm.trans
    (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (ιFree_trivialFreeIso f₁ π₁ α₁ hα₁ htriv b hfix₁ i))).symm

end ClassicalLanglands.SquareRoot
