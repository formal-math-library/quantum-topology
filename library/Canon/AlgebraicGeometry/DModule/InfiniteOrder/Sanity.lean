import Canon.AlgebraicGeometry.DModule.InfiniteOrder
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

noncomputable section

open CategoryTheory Limits

universe u

namespace SheafOfModules

section Identity

variable {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}

/-- Base change along a morphism of sheaves of rings equal to the identity is isomorphic to the
identity (Mathlib's `pullbackIso` and `pullbackId`).
Catalogue: rt-def-differential-system-infinite-order. -/
private theorem nonempty_baseChange_iso_of_eq_id {S : Sheaf K RingCat.{u}} (ψ : S ⟶ S)
    (hψ : ψ = 𝟙 S) (N : SheafOfModules.{u} S) : Nonempty ((baseChange ψ).obj N ≅ N) := by
  subst hψ
  have : (PresheafOfModules.pushforward.{u}
      (𝟙 S : S ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{u} K K).obj S).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward (F := 𝟭 D) (R := S.obj) _
  exact ⟨((pullbackIso.{u} (F := 𝟭 D) (R := S) (𝟙 S)).app N).symm ≪≫ (pullbackId.{u} S).app N⟩

end Identity

section Unit

variable {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}

/-- The presentation of the free module of rank one by one generator and no relations.
Catalogue: rt-def-differential-system-infinite-order. -/
noncomputable def unitPresentation (R : Sheaf K RingCat.{u}) : (unit R).Presentation :=
  (presentationOfIsCokernelFree (0 : free PEmpty.{u + 1} ⟶ free PUnit.{u + 1}) (𝟙 _)
    zero_comp (CokernelCofork.IsColimit.ofId _ rfl)).ofIsIso
      (coproductUniqueIso (fun _ : PUnit.{u + 1} => unit R)).hom

instance (R : Sheaf K RingCat.{u}) : (unitPresentation R).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite PUnit.{u + 1})⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite PEmpty.{u + 1})⟩

/-- The family of all objects of a site covers it.
Catalogue: rt-def-differential-system-infinite-order. -/
private theorem coversTop_self : K.CoversTop fun X : D => X := fun Y => by
  convert K.top_mem Y
  exact Sieve.id_mem_iff_eq_top.1 ((Sieve.mem_ofObjects_iff ..).2 ⟨Y, ⟨𝟙 Y⟩⟩)

/-- The free module of rank one is finitely presented (on the covering by all objects).
Catalogue: rt-def-differential-system-infinite-order. -/
theorem isFinitePresentation_unit (R : Sheaf K RingCat.{u}) : (unit R).IsFinitePresentation := by
  let q : QuasicoherentData (J := K) (R := R) (unit R) :=
    { I := D, X := fun X => X, coversTop := coversTop_self
      presentation := fun X => unitPresentation (R.over X) }
  exact @IsFinitePresentation.mk D _ K R _ _ (unit R)
    ⟨q, @QuasicoherentData.IsFinitePresentation.mk D _ K R _ _ (unit R) q
      fun X => inferInstanceAs (unitPresentation (R.over X)).IsFinite⟩

end Unit

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {𝒟 𝒮 : Sheaf J RingCat.{u}}

/-- Without operators of infinite order (`φ = 𝟙 𝒟`), a differential system of infinite order is
exactly a `𝒟`-module that is finitely presented on the members of a covering family.
Catalogue: rt-def-differential-system-infinite-order. -/
theorem isInfiniteOrderSystem_id_iff (M : SheafOfModules.{u} 𝒟) :
    IsInfiniteOrderSystem (𝟙 𝒟) M ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧ ∀ i, (M.over (X i)).IsFinitePresentation := by
  constructor
  · rintro ⟨I, X, hX, h⟩
    refine ⟨I, X, hX, fun i => ?_⟩
    obtain ⟨N, hN, ⟨e⟩⟩ := h i
    obtain ⟨e'⟩ := nonempty_baseChange_iso_of_eq_id _
      ((J.overPullback RingCat.{u} (X i)).map_id 𝒟) N
    exact (isFinitePresentation (𝒟.over (X i))).prop_of_iso (e'.symm ≪≫ e) hN
  · rintro ⟨I, X, hX, h⟩
    exact ⟨I, X, hX, fun i => ⟨M.over (X i), h i,
      nonempty_baseChange_iso_of_eq_id _ ((J.overPullback RingCat.{u} (X i)).map_id 𝒟) _⟩⟩

/-- Agreement with Mathlib: the base change `baseChange φ` (sheafified presheaf pullback) is
isomorphic to Mathlib's `SheafOfModules.pullback` along `𝟭 C`, for every `φ : 𝒟 ⟶ 𝒮`. The
presheaf-level right-adjoint instance is supplied locally: the sheaf-level one does not fire for
`φ` with its target written as `𝒮` rather than `((𝟭 C).sheafPushforwardContinuous _ J J).obj 𝒮`.
Catalogue: rt-def-differential-system-infinite-order. -/
noncomputable def baseChangeIsoPullback (φ : 𝒟 ⟶ 𝒮) :
    let ψ : 𝒟 ⟶ ((𝟭 C).sheafPushforwardContinuous RingCat.{u} J J).obj 𝒮 := φ
    letI := PresheafOfModules.instIsRightAdjointPushforward (F := 𝟭 C) (R := 𝒮.obj) ψ.hom
    baseChange φ ≅ pullback.{u} (F := 𝟭 C) ψ :=
  letI := PresheafOfModules.instIsRightAdjointPushforward (F := 𝟭 C) (R := 𝒮.obj)
    (φ : 𝒟 ⟶ ((𝟭 C).sheafPushforwardContinuous RingCat.{u} J J).obj 𝒮).hom
  (pullbackIso.{u} (F := 𝟭 C) _).symm

/-- Base change along `φ` sends the free module of rank one to the free module of rank one:
`𝒮 ⊗_𝒟 𝒟 ≅ 𝒮` (Mathlib's `pullbackObjUnitToUnit`, through `baseChangeIsoPullback`).
Catalogue: rt-def-differential-system-infinite-order. -/
noncomputable def baseChangeObjUnitIso (φ : 𝒟 ⟶ 𝒮) : (baseChange φ).obj (unit 𝒟) ≅ unit 𝒮 :=
  let ψ : 𝒟 ⟶ ((𝟭 C).sheafPushforwardContinuous RingCat.{u} J J).obj 𝒮 := φ
  letI := PresheafOfModules.instIsRightAdjointPushforward (F := 𝟭 C) (R := 𝒮.obj) ψ.hom
  (baseChangeIsoPullback φ).app _ ≪≫ asIso (pullbackObjUnitToUnit ψ)

/-- For any `φ : 𝒟 ⟶ 𝒮`, the free `𝒮`-module of rank one is a differential system of infinite
order: over every object `X`, `𝒮|_X ≅ 𝒮|_X ⊗_{𝒟|_X} 𝒟|_X` with `𝒟|_X` finitely presented.
Catalogue: rt-def-differential-system-infinite-order. -/
theorem isInfiniteOrderSystem_unit (φ : 𝒟 ⟶ 𝒮) : IsInfiniteOrderSystem φ (unit 𝒮) :=
  ⟨C, fun X => X, coversTop_self, fun _ => ⟨unit _, isFinitePresentation_unit _,
    ⟨baseChangeObjUnitIso _⟩⟩⟩

/-- A holonomic differential system of infinite order is a differential system of infinite order.
Catalogue: rt-def-differential-system-infinite-order. -/
theorem IsHolonomicSystem.isInfiniteOrderSystem {φ : 𝒟 ⟶ 𝒮}
    {hol : ∀ X : C, ObjectProperty (SheafOfModules.{u} (𝒟.over X))} {M : SheafOfModules.{u} 𝒮}
    (h : IsHolonomicSystem φ hol M) : IsInfiniteOrderSystem φ M := by
  obtain ⟨I, X, hX, h⟩ := h
  exact ⟨I, X, hX, fun i => (h i).imp fun _ hN => ⟨hN.1, hN.2.2⟩⟩

/-- Without operators of infinite order (`φ = 𝟙 𝒟`), a holonomic system is exactly a `𝒟`-module
that is finitely presented and holonomic on the members of a covering family.
Catalogue: rt-def-holonomic-differential-system. -/
theorem isHolonomicSystem_id_iff (hol : ∀ X : C, ObjectProperty (SheafOfModules.{u} (𝒟.over X)))
    [∀ X, (hol X).IsClosedUnderIsomorphisms] (M : SheafOfModules.{u} 𝒟) :
    IsHolonomicSystem (𝟙 𝒟) hol M ↔ ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
      ∀ i, (M.over (X i)).IsFinitePresentation ∧ hol (X i) (M.over (X i)) := by
  constructor
  · rintro ⟨I, X, hX, h⟩
    refine ⟨I, X, hX, fun i => ?_⟩
    obtain ⟨N, hN, hhol, ⟨e⟩⟩ := h i
    obtain ⟨e'⟩ := nonempty_baseChange_iso_of_eq_id _
      ((J.overPullback RingCat.{u} (X i)).map_id 𝒟) N
    exact ⟨(isFinitePresentation (𝒟.over (X i))).prop_of_iso (e'.symm ≪≫ e) hN,
      (hol (X i)).prop_of_iso (e'.symm ≪≫ e) hhol⟩
  · rintro ⟨I, X, hX, h⟩
    exact ⟨I, X, hX, fun i => ⟨M.over (X i), (h i).1, (h i).2,
      nonempty_baseChange_iso_of_eq_id _ ((J.overPullback RingCat.{u} (X i)).map_id 𝒟) _⟩⟩

/-- If there are no holonomic modules (`hol = ⊥`) and some object `Y` is not covered by the empty
sieve, no `𝒮`-module is a holonomic system: the covering family cannot be empty.
Catalogue: rt-def-holonomic-differential-system. -/
theorem not_isHolonomicSystem_bot (φ : 𝒟 ⟶ 𝒮) (M : SheafOfModules.{u} 𝒮) {Y : C}
    (hY : ⊥ ∉ J Y) : ¬ IsHolonomicSystem φ (fun _ => ⊥) M := by
  rintro ⟨I, X, hX, h⟩
  by_cases hI : Nonempty I
  · obtain ⟨i⟩ := hI
    obtain ⟨N, -, hN, -⟩ := h i
    exact hN
  · apply hY
    convert hX Y
    refine Sieve.ext fun ⦃Z⦄ f => ?_
    simp only [Sieve.bot_apply, Sieve.mem_ofObjects_iff, false_iff, not_exists]
    exact fun i _ => hI ⟨i⟩

/-- Without operators of infinite order (`φ = 𝟙 𝒟`), a holonomic `𝒮`-module is exactly a finitely
presented `𝒟`-module all of whose restrictions are holonomic.
Catalogue: rt-def-holonomic-module-sheaf-infinite-order-differential-operators. -/
theorem isHolonomicInfiniteOrder_id_iff
    (hol : ∀ X : C, ObjectProperty (SheafOfModules.{u} (𝒟.over X)))
    [∀ X, (hol X).IsClosedUnderIsomorphisms] (M : SheafOfModules.{u} 𝒟) :
    IsHolonomicInfiniteOrder (𝟙 𝒟) hol M ↔
      M.IsFinitePresentation ∧ ∀ X : C, hol X (M.over X) := by
  constructor
  · rintro ⟨N, hN, hhol, ⟨e⟩⟩
    obtain ⟨e'⟩ := nonempty_baseChange_iso_of_eq_id (𝟙 𝒟) rfl N
    exact ⟨(isFinitePresentation 𝒟).prop_of_iso (e'.symm ≪≫ e) hN,
      fun X => (hol X).prop_of_iso ((overFunctor 𝒟 X).mapIso (e'.symm ≪≫ e)) (hhol X)⟩
  · rintro ⟨hM, hhol⟩
    exact ⟨M, hM, hhol, nonempty_baseChange_iso_of_eq_id (𝟙 𝒟) rfl M⟩

/-- If there are no holonomic modules (`hol = ⊥`), on a site with an object no `𝒮`-module is
a holonomic `𝒮`-module.
Catalogue: rt-def-holonomic-module-sheaf-infinite-order-differential-operators. -/
theorem not_isHolonomicInfiniteOrder_bot (φ : 𝒟 ⟶ 𝒮) (M : SheafOfModules.{u} 𝒮) (Y : C) :
    ¬ IsHolonomicInfiniteOrder φ (fun _ => ⊥) M := by
  rintro ⟨N, -, h, -⟩
  exact h Y

end SheafOfModules
