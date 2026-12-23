/-
Tests for compact projective objects of a linear category.
-/
import Canon.CategoryTheory.Linear.CompactProjective
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.PrTensor.CompactProjective
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `CategoryTheory.Linear.IsCompactProjective`

In the category of modules over a commutative ring `k`, the module `k` is compact projective.
The `ℤ`-module `ℤ/2` is not compact projective. Every compact projective object is projective,
and an object isomorphic to a compact projective object is compact projective. Filtered colimits
and finite colimits together suffice to test the notion. Over a field the notion is
`PrTensor.IsCompactProjective`, and the compact projective vector spaces are the finite-dimensional
ones.
-/

namespace CategoryTheory

namespace Linear

namespace IsCompactProjective

open Opposite Limits

universe w v u

/-- The functor of morphisms out of the module `k` is the identity functor. -/
noncomputable def coyonedaSelfIso (k : Type v) [CommRing k] :
    (linearCoyoneda k (ModuleCat.{v} k)).obj (op (ModuleCat.of k k)) ≅ 𝟭 (ModuleCat.{v} k) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)).toModuleIso)
    (fun {M N} f => by
      ext g
      rfl)

/-- The module `k` is a compact projective object of the category of `k`-modules. -/
theorem self (k : Type v) [CommRing k] :
    IsCompactProjective k (ModuleCat.of k k : ModuleCat.{v} k) :=
  preservesColimits_of_natIso (coyonedaSelfIso k).symm

/-- A compact projective object is projective: the functor of morphisms out of it preserves
epimorphisms. -/
theorem preservesEpimorphisms {k : Type w} [CommRing k] {X : Type u} [Category.{v} X]
    [Preadditive X] [Linear k X] {x : X} (h : IsCompactProjective k x) :
    ((linearCoyoneda k X).obj (op x)).PreservesEpimorphisms := by
  have : PreservesColimitsOfSize.{v, v} ((linearCoyoneda k X).obj (op x)) := h
  have : PreservesColimitsOfShape WalkingSpan ((linearCoyoneda k X).obj (op x)) :=
    preservesColimitsOfShape_of_equiv (ULiftHomULiftCategory.equiv.{v, v} WalkingSpan).symm _
  infer_instance

/-- A compact projective object is projective. -/
theorem projective {k : Type w} [CommRing k] {X : Type u} [Category.{v} X]
    [Preadditive X] [Linear k X] {x : X} (h : IsCompactProjective k x) : Projective x := by
  have := h.preservesEpimorphisms
  refine ⟨fun {E Y} f e _ => ?_⟩
  have hepi : Epi (((linearCoyoneda k X).obj (op x)).map e) := inferInstance
  obtain ⟨g, hg⟩ := (ModuleCat.epi_iff_surjective _).1 hepi f
  exact ⟨g, hg⟩

/-- The `ℤ`-module `ℤ/2` is not projective: no linear map from `ℤ/2` to `ℤ` lifts the identity
of `ℤ/2` along the quotient map. -/
theorem not_projective_zmod_two : ¬ Projective (ModuleCat.of ℤ (ZMod 2) : ModuleCat.{0} ℤ) := by
  intro hproj
  let π : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hπ : Epi π := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (n := 2) y
    exact ⟨n, hn⟩
  obtain ⟨g, hg⟩ := hproj.factors (𝟙 (ModuleCat.of ℤ (ZMod 2))) π
  have h2 : (2 : ℤ) • g.hom (1 : ZMod 2) = 0 := by
    rw [← map_smul]
    have : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [this, map_zero]
  have h0 : g.hom (1 : ZMod 2) = 0 := by
    have h3 : (2 : ℤ) * (g.hom (1 : ZMod 2) : ℤ) = 0 := h2
    exact (mul_eq_zero.1 h3).resolve_left (by norm_num)
  have h1 : π.hom (g.hom (1 : ZMod 2)) = (1 : ZMod 2) :=
    congrArg (fun φ => φ.hom (1 : ZMod 2)) hg
  rw [h0, map_zero] at h1
  exact absurd h1 (by decide)

/-- The `ℤ`-module `ℤ/2` is not compact projective. -/
theorem not_zmod_two :
    ¬ IsCompactProjective ℤ (ModuleCat.of ℤ (ZMod 2) : ModuleCat.{0} ℤ) :=
  fun h => not_projective_zmod_two h.projective


/-- The property of being compact projective is invariant under isomorphism. -/
theorem of_iso {k : Type w} [CommRing k] {X : Type u} [Category.{v} X] [Preadditive X]
    [Linear k X] {x y : X} (e : x ≅ y) (h : IsCompactProjective k x) :
    IsCompactProjective k y :=
  have : PreservesColimitsOfSize.{v, v} ((linearCoyoneda k X).obj (op x)) := h
  preservesColimits_of_natIso ((linearCoyoneda k X).mapIso e.symm.op)

/-- The module `k` is an object of the subcategory of compact projective `k`-modules, and an
object of this subcategory is a `k`-module that is compact projective. -/
theorem fullSubcategory_moduleCat (k : Type v) [CommRing k] (M : ModuleCat.{v} k) :
    (∃ P : (IsCompactProjective k (X := ModuleCat.{v} k)).FullSubcategory, Nonempty (P.obj ≅ M)) ↔
      IsCompactProjective k M :=
  ⟨fun ⟨P, ⟨e⟩⟩ => of_iso e P.property, fun h => ⟨⟨M, h⟩, ⟨Iso.refl _⟩⟩⟩

/-- Over a field `k`, for a `k`-linear category whose objects form a type one universe above
its morphisms, the notion is `PrTensor.IsCompactProjective`. -/
theorem iff_prTensor (k : Type v) [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
    [Linear k C] (c : C) : IsCompactProjective k c ↔ PrTensor.IsCompactProjective k c :=
  Iff.rfl

/-- A vector space over a field is compact projective exactly when it is finite-dimensional. -/
theorem moduleCat_iff_finite (k : Type v) [Field k] (V : ModuleCat.{v} k) :
    IsCompactProjective k V ↔ Module.Finite k V :=
  ⟨PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k V,
    fun _ => PrTensorLemmas.preservesColimits_linearCoyoneda_of_finite k V⟩

/-- The space of finitely supported sequences in a field is not compact projective. -/
theorem not_finsupp_nat (k : Type v) [Field k] :
    ¬ IsCompactProjective k (ModuleCat.of k (ℕ →₀ k)) := fun h =>
  PrTensorLemmas.not_finite_finsupp_nat k ((moduleCat_iff_finite k _).1 h)

open CoproductsFromFiniteFiltered in
/-- A functor that preserves filtered colimits and finite colimits preserves coproducts: a coproduct
is the filtered colimit of the finite coproducts of its terms. -/
theorem preservesColimitsOfShape_discrete {C : Type u} [Category.{v} C] {D : Type*} [Category D]
    [HasColimitsOfSize.{v, v} C] (F : C ⥤ D) [PreservesFilteredColimitsOfSize.{v, v} F]
    [PreservesFiniteColimits F] (α : Type v) : PreservesColimitsOfShape (Discrete α) F := by
  classical
  have key : ∀ f : α → C, PreservesColimit (Discrete.functor f) F := fun f => by
    let hfin := isColimitOfPreserves F (isColimitFiniteSubproductsCocone f)
    let hsub : ∀ S : Finset (Discrete α), IsColimit (F.mapCocone
        (colimit.cocone (Discrete.functor fun x : S => f x.1.as))) :=
      fun S => isColimitOfPreserves F (colimit.isColimit _)
    let t₀ : ∀ (s : Cocone (Discrete.functor f ⋙ F)) (S : Finset (Discrete α)),
        Cocone ((Discrete.functor fun x : S => f x.1.as) ⋙ F) :=
      fun s S => ⟨s.pt, Discrete.natTrans fun x => s.ι.app x.as.1⟩
    have hfac : ∀ (s : Cocone (Discrete.functor f ⋙ F)) (S : Finset (Discrete α)) (x : S),
        F.map (Sigma.ι (fun x : S => f x.1.as) x) ≫ (hsub S).desc (t₀ s S) = s.ι.app x.1 :=
      fun s S x => (hsub S).fac (t₀ s S) ⟨x⟩
    let t : ∀ s : Cocone (Discrete.functor f ⋙ F),
        Cocone (liftToFinsetObj (Discrete.functor f) ⋙ F) := fun s =>
        { pt := s.pt
          ι :=
            { app := fun S => (hsub S).desc (t₀ s S)
              naturality := fun S T g => (hsub S).hom_ext fun x => by
                change F.map (Sigma.ι (fun x : S => f x.1.as) x.as) ≫ F.map (Sigma.desc fun y : S =>
                  Sigma.ι (fun x : T => f x.1.as) ⟨y.1, g.down.down y.2⟩) ≫ (hsub T).desc (t₀ s T) =
                    F.map (Sigma.ι (fun x : S => f x.1.as) x.as) ≫ (hsub S).desc (t₀ s S) ≫ 𝟙 _
                rw [← F.map_comp_assoc, Sigma.ι_desc, hfac, Category.comp_id, hfac] } }
    refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct f)
      { desc := fun s => hfin.desc (t s)
        fac := fun s x => ?_
        uniq := fun s m hm => hfin.hom_ext fun S => (hsub S).hom_ext fun x => ?_ }
    · have e : F.map (Sigma.ι (fun y : ({x} : Finset (Discrete α)) => f y.1.as)
          ⟨x, Finset.mem_singleton_self x⟩) ≫
            F.map (Sigma.desc fun y : ({x} : Finset (Discrete α)) => Sigma.ι f y.1.as) =
          F.map (Sigma.ι f x.as) := by
        rw [← F.map_comp, Sigma.ι_desc]
      rw [← hfac s {x} ⟨x, Finset.mem_singleton_self x⟩]
      exact (congrArg (· ≫ hfin.desc (t s)) e).symm.trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (hfin.fac (t s) {x})))
    · rw [hfin.fac (t s) S]
      change F.map (Sigma.ι (fun x : S => f x.1.as) x.as) ≫
        F.map (Sigma.desc fun y : S => Sigma.ι f y.1.as) ≫ m = _ ≫ (hsub S).desc (t₀ s S)
      rw [← F.map_comp_assoc, Sigma.ι_desc]
      exact (hm x.as.1).trans (hfac s S x.as).symm
  exact preservesColimitsOfShape_of_discrete F

/-- The two halves of the notion: where small colimits exist, `x` has it as soon as the functor of
morphisms out of `x` preserves the filtered ones among them and the finite ones. -/
theorem iff_filtered_finite {k : Type w} [CommRing k] {X : Type u} [Category.{v} X]
    [Preadditive X] [Linear k X] [HasColimitsOfSize.{v, v} X] (x : X) :
    IsCompactProjective k x ↔
      PreservesFilteredColimitsOfSize.{v, v} ((linearCoyoneda k X).obj (op x)) ∧
        PreservesFiniteColimits ((linearCoyoneda k X).obj (op x)) := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
  · have : PreservesColimitsOfSize.{v, v} ((linearCoyoneda k X).obj (op x)) := h
    have : PreservesColimitsOfSize.{0, 0} ((linearCoyoneda k X).obj (op x)) :=
      preservesColimitsOfSize_shrink.{0, v, 0, v} _
    exact ⟨⟨fun J _ _ => inferInstance⟩, ⟨fun J _ _ => inferInstance⟩⟩
  · have : ∀ J : Type v, PreservesColimitsOfShape (Discrete J)
        ((linearCoyoneda k X).obj (op x)) := preservesColimitsOfShape_discrete _
    exact preservesColimits_of_preservesCoequalizers_and_coproducts _

end IsCompactProjective

end Linear

end CategoryTheory
