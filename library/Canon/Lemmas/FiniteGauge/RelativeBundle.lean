/-
Bundles with an identification of their pull-back along a map: the comma category of the
pull-back functor.
-/
import Canon.FiniteGauge.PullbackFunctor
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.Sections
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Bundles with an identification of their pull-back

For a continuous map `ι : Y → X` and a principal bundle `Q` over `Y`, the pairs `(P, θ)` of a
principal bundle `P` over `X` and a morphism `θ` from the pull-back of `P` to `Q` are the
objects of the comma category of the pull-back functor over `Q`.  This file describes this
category in the cases that serve as tests for the push-pull sum of finite gauge theory.

## Main results

* `CategoryTheory.CostructuredArrow.isGroupoid_of_isGroupoid`: the comma category of a functor
  from a groupoid over an object is a groupoid.
* `CategoryTheory.CostructuredArrow.homEquivSubtype`: its morphisms are the morphisms of the
  sources that are compatible with the structure maps.
* `CategoryTheory.CostructuredArrow.nonempty_unique_hom`: for a fully faithful functor to a
  groupoid, there is exactly one morphism between any two objects.
* `CategoryTheory.exists_finsum_isoClass_out_eq`,
  `CategoryTheory.finsum_isoClass_out_eq_of_homEquiv`: sums over isomorphism classes, computed
  on representatives.
* `FiniteGauge.PrincipalBundleB.pullbackIdIso`: pulling back along the identity is isomorphic to
  the identity functor.
* `FiniteGauge.PrincipalBundleB.full_pullbackFunctor_of_simplyConnectedSpace`,
  `FiniteGauge.PrincipalBundleB.faithful_pullbackFunctor`: restriction of bundles from a simply
  connected space to a path-connected space is fully faithful.
* `FiniteGauge.PrincipalBundleB.nonempty_unique_hom_of_isEmpty`: over the empty space there is
  exactly one morphism between two bundles.
* `FiniteGauge.PrincipalBundleB.finite_aut_costructuredArrow`,
  `FiniteGauge.PrincipalBundleB.finite_isoClass_costructuredArrow`: finiteness for a finite group.
* `FiniteGauge.PrincipalBundleB.nonempty_hom_equiv_left_of_isEmpty`,
  `FiniteGauge.PrincipalBundleB.exists_costructuredArrow_left_eq_of_isEmpty`: when `Y` is empty,
  the bundles with an identification of their pull-back are the bundles.
-/

universe u v

open Function

namespace CategoryTheory

variable {C D : Type*} [Category C] [Category D]

namespace CostructuredArrow

/-- The comma category of a functor from a groupoid, over an object, is a groupoid. -/
theorem isGroupoid_of_isGroupoid [IsGroupoid C] (F : C ⥤ D) (Q : D) :
    IsGroupoid (CostructuredArrow F Q) :=
  ⟨fun f => isIso_of_reflects_iso f (CostructuredArrow.proj F Q)⟩

/-- The morphisms of the comma category of `F` over `Q` from `a` to `b` are the morphisms `φ`
from the source of `a` to the source of `b` with `F φ ≫ b.hom = a.hom`. -/
def homEquivSubtype (F : C ⥤ D) {Q : D} (a b : CostructuredArrow F Q) :
    (a ⟶ b) ≃ {φ : a.left ⟶ b.left // F.map φ ≫ b.hom = a.hom} where
  toFun f := ⟨f.left, CostructuredArrow.w f⟩
  invFun φ := CostructuredArrow.homMk φ.1 φ.2
  left_inv _ := CostructuredArrow.hom_ext _ _ rfl
  right_inv _ := rfl

/-- For a fully faithful functor `F` to a groupoid, there is exactly one morphism between any
two objects of the comma category of `F` over an object. -/
theorem nonempty_unique_hom [IsGroupoid D] (F : C ⥤ D) [F.Full] [F.Faithful] {Q : D}
    (a b : CostructuredArrow F Q) : Nonempty (Unique (a ⟶ b)) := by
  refine ⟨⟨⟨CostructuredArrow.homMk (F.preimage (a.hom ≫ inv b.hom)) (by simp)⟩, fun f => ?_⟩⟩
  refine CostructuredArrow.hom_ext _ _ (F.map_injective ?_)
  exact ((IsIso.eq_comp_inv b.hom).2 (CostructuredArrow.w f)).trans (F.map_preimage _).symm

end CostructuredArrow

/-- If all objects of a category are isomorphic, a sum over its isomorphism classes, computed
on representatives, is the value at one object. -/
theorem exists_finsum_isoClass_out_eq [Nonempty C] (h : ∀ a b : C, IsIsomorphic a b)
    {K : Type*} [AddCommMonoid K] (f : C → K) :
    ∃ a : C, ∑ᶠ c : Quotient (isIsomorphicSetoid C), f c.out = f a := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty C)
  have : Unique (Quotient (isIsomorphicSetoid C)) :=
    { default := Quotient.mk _ a₀
      uniq := fun c => by
        induction c using Quotient.inductionOn with | h b =>
        exact Quotient.sound (h b a₀) }
  exact ⟨_, finsum_unique _⟩

/-- **Sums over the isomorphism classes of equivalent groupoids, on representatives.**  Let
`F` send the objects of the groupoid `C` to objects of the groupoid `D`, in such a way that
the morphisms `P ⟶ Q` correspond to the morphisms `F P ⟶ F Q`, and that every object of `D`
receives a morphism from some `F P`.  If `f` and `g` are functions on the objects of `C` and
of `D`, the same on isomorphic objects, with `f P = g (F P)`, then the sum of `f` over
representatives of the classes of `C` is the sum of `g` over representatives of the classes
of `D`. -/
theorem finsum_isoClass_out_eq_of_homEquiv [IsGroupoid C] [IsGroupoid D] {K : Type*}
    [AddCommMonoid K] (F : C → D) (hF : ∀ P Q : C, Nonempty ((P ⟶ Q) ≃ (F P ⟶ F Q)))
    (hsurj : ∀ R : D, ∃ P : C, Nonempty (F P ⟶ R)) (f : C → K) (g : D → K)
    (hf : ∀ a b : C, IsIsomorphic a b → f a = f b)
    (hg : ∀ a b : D, IsIsomorphic a b → g a = g b) (h : ∀ P : C, f P = g (F P)) :
    ∑ᶠ c : Quotient (isIsomorphicSetoid C), f c.out =
      ∑ᶠ d : Quotient (isIsomorphicSetoid D), g d.out :=
  finsum_isoClass_eq_of_homEquiv' F hF hsurj _ _ fun P =>
    (hf _ _ (Quotient.mk_out (s := isIsomorphicSetoid C) P)).trans
      ((h P).trans (hg _ _ (Quotient.mk_out (s := isIsomorphicSetoid D) (F P))).symm)

end CategoryTheory

namespace FiniteGauge

namespace PrincipalBundleB

open CategoryTheory

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Over the empty space a principal bundle has an empty total space. -/
theorem isEmpty_totalSpace [IsEmpty Y] (P : PrincipalBundleB Γ Y) : IsEmpty P.TotalSpace :=
  ⟨fun p => isEmptyElim (P.proj p)⟩

/-- Over the empty space there is exactly one morphism between two principal bundles. -/
theorem nonempty_unique_hom_of_isEmpty [IsEmpty Y] (P Q : PrincipalBundleB Γ Y) :
    Nonempty (Unique (P ⟶ Q)) :=
  haveI := P.isEmpty_totalSpace
  ⟨{ default := ⟨fun p => isEmptyElim p, continuous_of_discreteTopology,
      fun _ p => isEmptyElim p, fun p => isEmptyElim p⟩
     uniq := fun _ => Hom.ext (funext fun p => isEmptyElim p) }⟩

/-- The morphism from the pull-back of a bundle along the identity to the bundle: the pair
`(x, e)` goes to `e`. -/
def pullbackIdHom (P : PrincipalBundleB Γ X) : P.pullback (ContinuousMap.id X) ⟶ P where
  toFun := fun q : {q : X × P.TotalSpace // ContinuousMap.id X q.1 = P.proj q.2} => q.1.2
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  map_smul' := fun _ _ => rfl
  proj_toFun := fun q => q.2.symm

/-- A bundle is isomorphic to its pull-back along the identity. -/
noncomputable def pullbackIdIsoApp (P : PrincipalBundleB Γ X) :
    P.pullback (ContinuousMap.id X) ≅ P :=
  asIso (pullbackIdHom P)

variable (Γ X) in
/-- Pulling back along the identity is naturally isomorphic to the identity functor. -/
noncomputable def pullbackIdIso :
    pullbackFunctor Γ (ContinuousMap.id X) ≅ 𝟭 (PrincipalBundleB Γ X) :=
  NatIso.ofComponents (fun P => pullbackIdIsoApp P) fun _ => rfl

instance full_pullbackFunctor_id : (pullbackFunctor Γ (ContinuousMap.id X)).Full :=
  Functor.Full.of_iso (pullbackIdIso Γ X).symm

instance faithful_pullbackFunctor_id : (pullbackFunctor Γ (ContinuousMap.id X)).Faithful :=
  Functor.Faithful.of_iso (pullbackIdIso Γ X).symm

section Restriction

variable (ι : C(Y, X))

/-- Restriction of bundles over a path-connected space to a nonempty space is faithful: a
morphism of bundles is determined by its pull-back. -/
theorem faithful_pullbackFunctor [PathConnectedSpace X] [Nonempty Y] :
    (pullbackFunctor Γ ι).Faithful where
  map_injective {P P'} φ ψ h := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    obtain ⟨e⟩ := P.nonempty_fiber (ι y)
    refine hom_ext_of_apply_eq φ ψ e ?_
    have h1 := congrArg (fun χ : P.pullback ι ⟶ P'.pullback ι =>
      (χ.toFun (⟨(y, (e : P.TotalSpace)), e.2.symm⟩ :
        {q : Y × P.TotalSpace // ι q.1 = P.proj q.2})).1.2) h
    exact h1

/-- Restriction of bundles over a simply connected, locally path-connected space to a
path-connected space is full: every morphism between the pull-backs of two bundles is the
pull-back of a morphism. -/
theorem full_pullbackFunctor_of_simplyConnectedSpace [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [PathConnectedSpace Y] : (pullbackFunctor Γ ι).Full where
  map_surjective {P P'} χ := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    obtain ⟨e⟩ := P.nonempty_fiber (ι y)
    let q : {q : Y × P.TotalSpace // ι q.1 = P.proj q.2} := ⟨(y, (e : P.TotalSpace)), e.2.symm⟩
    have hq1 : (χ.toFun q).1.1 = y := χ.proj_toFun q
    let e' : P'.proj ⁻¹' {ι y} := ⟨(χ.toFun q).1.2, by
      have h2 := (χ.toFun q).2
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← h2, hq1]⟩
    obtain ⟨φ, hφ⟩ := (exists_hom_apply_eq_smul_iff P P' e e' 1).2 fun γ => by
      rw [holonomy_eq_one_of_simplyConnectedSpace, holonomy_eq_one_of_simplyConnectedSpace]
      simp
    rw [MulOpposite.op_one, one_smul] at hφ
    refine ⟨φ, hom_ext_of_apply_eq _ _ q (Subtype.ext (Prod.ext hq1.symm hφ))⟩

end Restriction

section Empty

variable [IsEmpty Y] (ι : C(Y, X)) {Q : PrincipalBundleB Γ Y}

/-- When `Y` is empty, the morphisms between two bundles over `X` with an identification of
their pull-backs to `Y` are all the morphisms between the bundles: there is no condition. -/
theorem nonempty_hom_equiv_left_of_isEmpty (a b : CostructuredArrow (pullbackFunctor Γ ι) Q) :
    Nonempty ((a ⟶ b) ≃ (a.left ⟶ b.left)) := by
  obtain ⟨hu⟩ := nonempty_unique_hom_of_isEmpty (a.left.pullback ι) Q
  have hs : Subsingleton ((pullbackFunctor Γ ι).obj a.left ⟶ Q) := @Unique.instSubsingleton _ hu
  exact ⟨(CostructuredArrow.homEquivSubtype (pullbackFunctor Γ ι) a b).trans
    (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)⟩

/-- When `Y` is empty, every bundle over `X` has an identification of its pull-back to `Y` with
a given bundle. -/
theorem exists_costructuredArrow_left_eq_of_isEmpty (Q : PrincipalBundleB Γ Y)
    (P : PrincipalBundleB Γ X) : ∃ a : CostructuredArrow (pullbackFunctor Γ ι) Q, a.left = P := by
  obtain ⟨hu⟩ := nonempty_unique_hom_of_isEmpty (P.pullback ι) Q
  exact ⟨CostructuredArrow.mk (Y := P) (S := pullbackFunctor Γ ι) (default : P.pullback ι ⟶ Q),
    rfl⟩

end Empty


section Finite

variable [Finite Γ] (ι : C(Y, X)) {Q : PrincipalBundleB Γ Y}

/-- For a finite group and a space with finitely many connected components, there are finitely
many morphisms between two bundles with an identification of their pull-backs. -/
theorem finite_hom_costructuredArrow [Finite (ConnectedComponents X)]
    (a b : CostructuredArrow (pullbackFunctor Γ ι) Q) : Finite (a ⟶ b) :=
  have := finite_hom a.left b.left
  Finite.of_injective (fun f : a ⟶ b => f.left) fun _ _ h => CostructuredArrow.hom_ext _ _ h

/-- For a finite group and a space with finitely many connected components, a bundle with an
identification of its pull-back has finitely many automorphisms. -/
theorem finite_aut_costructuredArrow [Finite (ConnectedComponents X)]
    (a : CostructuredArrow (pullbackFunctor Γ ι) Q) : Finite (Aut a) :=
  have := finite_hom_costructuredArrow ι a a
  Finite.of_injective (fun α : Aut a => α.hom) fun _ _ h => Iso.ext h

/-- For a finite group, if the bundles over `X` form finitely many isomorphism classes and `Y`
has finitely many connected components, the bundles over `X` with an identification of their
pull-back to `Y` with a given bundle form finitely many isomorphism classes: a class is given
by the class of the bundle and one of the finitely many identifications. -/
theorem finite_isoClass_costructuredArrow [Finite (ConnectedComponents Y)]
    [Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)))] (Q : PrincipalBundleB Γ Y) :
    Finite (Quotient (isIsomorphicSetoid (CostructuredArrow (pullbackFunctor Γ ι) Q))) := by
  have : ∀ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
      Finite (c.out.pullback ι ⟶ Q) := fun c => finite_hom _ _
  let Φ : (Σ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)), (c.out.pullback ι ⟶ Q)) →
      Quotient (isIsomorphicSetoid (CostructuredArrow (pullbackFunctor Γ ι) Q)) :=
    fun p => Quotient.mk _ (CostructuredArrow.mk (S := pullbackFunctor Γ ι) p.2)
  refine Finite.of_surjective Φ fun d => ?_
  induction d using Quotient.inductionOn with | h a =>
  obtain ⟨e⟩ : IsIsomorphic (Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ X)) a.left).out
      a.left := Quotient.mk_out (s := isIsomorphicSetoid (PrincipalBundleB Γ X)) a.left
  have := CostructuredArrow.isGroupoid_of_isGroupoid (pullbackFunctor Γ ι) Q
  exact ⟨⟨Quotient.mk _ a.left, (pullbackFunctor Γ ι).map e.hom ≫ a.hom⟩,
    Quotient.sound (isIsomorphic_iff_nonempty_hom.2 ⟨CostructuredArrow.homMk e.hom rfl⟩)⟩

end Finite

end PrincipalBundleB

end FiniteGauge
