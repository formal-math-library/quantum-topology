import Canon.Lemmas.Algebra.Homology.DerivedCategory.SingleDetection
import Canon.Lemmas.CategoryTheory.ForgetfulEquivalence
import Canon.Lemmas.CategoryTheory.HeartRestriction
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Endofunctors of a derived category over an exact functor

Let `l ⊣ F` be exact adjoint functors of abelian categories, `F` faithful, and `φ` an endofunctor
with a right adjoint of the derived category of the source of `F` that lies over the derived
functor of `F`.  It is an equivalence as soon as, for every endofunctor of the abelian category
over `F`, the maps of free objects that agree with it on generators are invertible.

## Main results

* `DerivedCategory.bijective_map_homologyFunctor`: homology is fully faithful on a shifted heart.
* `DerivedCategory.isEquivalence_of_forgetful`: the criterion.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

open CategoryTheory Limits

namespace DerivedCategory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

/-- Homology in degree `n` is bijective on maps between objects concentrated in degree `n`. -/
theorem bijective_map_homologyFunctor {n : ℤ} {X Y : DerivedCategory A} {a b : A}
    (eX : X ≅ (singleFunctor A n).obj a) (eY : Y ≅ (singleFunctor A n).obj b) :
    Function.Bijective fun g : X ⟶ Y => (homologyFunctor A n).map g := by
  let ι := singleFunctorCompHomologyFunctorIso A n
  refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
    ((((homologyFunctor A n).mapIso eX).homCongr ((homologyFunctor A n).mapIso eY)).symm.bijective.comp
      (((ι.app a).homCongr (ι.app b)).symm.bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful (singleFunctor A n)).homEquiv.symm.bijective.comp
          (eX.homCongr eY).bijective)))
  let g' := (Functor.FullyFaithful.ofFullyFaithful (singleFunctor A n)).preimage
    (eX.inv ≫ g ≫ eY.hom)
  have h : (ι.app a).hom ≫ g' ≫ (ι.app b).inv =
      (homologyFunctor A n).map ((singleFunctor A n).map g') :=
    NatIso.naturality_2 ι g'
  simp only [Function.comp_apply, Iso.homCongr_symm, Iso.homCongr_apply,
    Functor.FullyFaithful.homEquiv_symm_apply, Iso.symm_inv, Iso.symm_hom]
  change (homologyFunctor A n).map eX.hom ≫ ((ι.app a).hom ≫ g' ≫ (ι.app b).inv) ≫
    (homologyFunctor A n).map eY.inv = _
  rw [h, Functor.FullyFaithful.map_preimage, ← Functor.map_comp, ← Functor.map_comp]
  simp

variable {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.Faithful] {l : B ⥤ A} [l.Additive] [PreservesFiniteLimits l] [PreservesFiniteColimits l]

/-- **Equivalences over an exact functor.** -/
theorem isEquivalence_of_forgetful (adjF : l ⊣ F) {φ r : DerivedCategory A ⥤ DerivedCategory A}
    (adj' : φ ⊣ r) (γ : F.mapDerivedCategory ≅ φ ⋙ F.mapDerivedCategory)
    (h : ∀ (Φ : A ⥤ A) (γ₀ : F ≅ Φ ⋙ F) (N : B) (ν : l.obj N ⟶ Φ.obj (l.obj N)),
      adjF.unit.app N ≫ F.map ν = adjF.unit.app N ≫ γ₀.hom.app (l.obj N) → IsIso ν) :
    φ.IsEquivalence := by
  let P := F.mapDerivedCategory
  let adj : l.mapDerivedCategory ⊣ P := adjF.mapDerived
  let e := fun n => F.mapDerivedHomologyIso n
  have : F.ReflectsIsomorphisms := inferInstance
  have hdet : ∀ ⦃a b : DerivedCategory A⦄ (g : a ⟶ b),
      (∀ n, IsIso ((homologyFunctor A n).map g)) → IsIso g := fun a b g hg => by
    rw [isIso_iff]
    exact hg
  have : P.ReflectsIsomorphisms := ⟨fun {a b} g hg => hdet g fun n => by
    have h₁ : IsIso ((P ⋙ homologyFunctor B n).map g) := by dsimp; infer_instance
    have : IsIso (F.map ((homologyFunctor A n).map g)) :=
      (NatIso.isIso_map_iff (e n) g).1 h₁
    exact isIso_of_reflects_iso _ F⟩
  refine adj.isEquivalence_of_forgetful adj' γ
    {x | ∃ N n, x = (singleFunctor B n).obj N}
    (fun a b g hg => isIso_of_bijective_single g fun N n => hg _ ⟨N, n, rfl⟩) ?_
  rintro _ ⟨N, n, rfl⟩
  let x := (singleFunctor B n).obj N
  let M := l.obj N
  let y := (singleFunctor A n).obj M
  let i : l.mapDerivedCategory.obj x ≅ y := (l.mapDerivedCategorySingleFunctor n).app N
  let ι := singleFunctorCompHomologyFunctorIso A n
  let ι' := singleFunctorCompHomologyFunctorIso B n
  let u : x ⟶ P.obj y := adj.unit.app x ≫ P.map i.hom
  let mate := (adj.forgetfulMate γ).app x
  suffices IsIso (i.inv ≫ mate ≫ φ.map i.hom) by
    have : IsIso (mate ≫ φ.map i.hom) := IsIso.of_isIso_comp_left i.inv _
    exact IsIso.of_isIso_comp_right mate (φ.map i.hom)
  have hu : adj.unit.app x ≫ P.map mate = adj.unit.app x ≫ γ.hom.app _ :=
    (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  refine isIso_of_heartRestriction (H := homologyFunctor A) (H' := homologyFunctor B) e ι γ hdet
    (fun m hm => (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) n M m hm).of_iso
      ((homologyFunctor A m).mapIso ((singleFunctorIsoCompQ A n).app M) ≪≫
        (homologyFunctorFactors A m).app _)) u _ ?_ fun ν₀ hν₀ => ?_
  · have hγ := γ.hom.naturality i.hom
    dsimp at hγ hu
    simp only [u, Functor.map_comp, Category.assoc]
    rw [← P.map_comp_assoc i.hom, Iso.hom_inv_id, P.map_id, Category.id_comp, reassoc_of% hu,
      hγ]
  let v : N ⟶ F.obj M := (ι'.app N).inv ≫
    (homologyFunctor B n).map u ≫ (e n).hom.app y ≫ F.map (ι.hom.app M)
  let c := (adjF.homEquiv N M).symm v
  have hc : ∀ Z, Function.Bijective fun ψ : M ⟶ Z => v ≫ F.map ψ := fun Z => by
    let eP : P.obj ((singleFunctor A n).obj Z) ≅ (singleFunctor B n).obj (F.obj Z) :=
      (F.mapDerivedCategorySingleFunctor n).app Z
    let j : (homologyFunctor B n).obj (P.obj ((singleFunctor A n).obj Z)) ≅ F.obj Z :=
      (e n).app _ ≪≫ F.mapIso (ι.app Z)
    refine Eq.mp (congrArg Function.Bijective (funext fun ψ => ?_))
      (((ι'.app N).homCongr j).bijective.comp
        ((bijective_map_homologyFunctor (Iso.refl x) eP).comp
          ((adj.homEquiv x _).bijective.comp (i.symm.homFromEquiv.bijective.comp
            (Functor.FullyFaithful.ofFullyFaithful (singleFunctor A n)).homEquiv.bijective))))
    have hn := (e n).hom.naturality ((singleFunctor A n).map ψ)
    have hι := ι.hom.naturality ψ
    dsimp at hn hι
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.homFromEquiv_apply,
      Functor.FullyFaithful.homEquiv_apply, Adjunction.homEquiv_unit, v, u, j, Iso.trans_hom,
      Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, Iso.symm_inv]
    erw [reassoc_of% hn, ← F.map_comp, hι, F.map_comp]
  have : IsIso c := isIso_of_coyoneda_map_bijective c fun Z => by
    refine Eq.mp (congrArg Function.Bijective (funext fun ψ => ?_))
      ((adjF.homEquiv N Z).symm.bijective.comp (hc Z))
    exact (Adjunction.homEquiv_naturality_right_symm _ _ _)
  have hv : adjF.unit.app N ≫ F.map c = v :=
    (adjF.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have hv' : adjF.unit.app N = v ≫ F.map (inv c) := by
    rw [← hv, Category.assoc, ← F.map_comp, IsIso.hom_inv_id, F.map_id]
    exact (Category.comp_id _).symm
  let γ₀ := heartRestrictionIso e ι γ
  have hv₀ : v ≫ F.map ν₀ = v ≫ γ₀.hom.app M := by
    simp only [v, γ₀, Category.assoc]
    exact congrArg ((ι'.app N).inv ≫ ·) (by simpa only [Category.assoc] using hν₀)
  have := h _ γ₀ N (c ≫ ν₀ ≫ (singleFunctor A n ⋙ φ ⋙ homologyFunctor A n).map (inv c)) (by
    refine Eq.trans ?_ ((congrArg (v ≫ ·) (γ₀.hom.naturality (inv c)).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ γ₀.hom.app _) hv'.symm)))
    rw [F.map_comp, F.map_comp, reassoc_of% hv, reassoc_of% hv₀]
    rfl)
  have : IsIso (ν₀ ≫ (singleFunctor A n ⋙ φ ⋙ homologyFunctor A n).map (inv c)) :=
    IsIso.of_isIso_comp_left c _
  exact IsIso.of_isIso_comp_right ν₀
    ((singleFunctor A n ⋙ φ ⋙ homologyFunctor A n).map (inv c))

end DerivedCategory
