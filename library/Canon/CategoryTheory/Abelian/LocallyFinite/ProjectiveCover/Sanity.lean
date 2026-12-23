import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover.Widening.SubquotientSurjectiveRat
import Canon.RepresentationTheory.Modular.ProjectiveCover
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.PUnit
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.Injective
import Canon.CategoryTheory.Abelian.Subobject

open CategoryTheory.MonObj

namespace CategoryTheory.ProjectiveCoverSanity

open Limits ZeroObject MonoidalCategory MonoidalOpposite Module

/-- `ℚ` as a `ℚ`-module. -/
abbrev Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- `ℚ ⊕ ℚ` as a `ℚ`-module. -/
abbrev Q2 : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

instance : Simple Q := simple_iff_isSimpleModule.mpr inferInstance

instance : Projective Q := ModuleCat.projective_of_free (Module.Basis.singleton Unit ℚ)

instance : Injective Q :=
  have := Module.injective_of_isSemisimpleRing ℚ ℚ
  Module.injective_object_of_injective_module ℚ ℚ

/-- `ℚ` is a simple projective `ℚ`-module, and it is its own projective cover via `𝟙`. -/
theorem simple_and_isProjectiveCover_id_rat : Simple Q ∧ IsUniversalProjectiveCover (𝟙 Q) :=
  ⟨inferInstance, ⟨inferInstance, inferInstance, fun g _ hg => ⟨g, hg, Category.comp_id g⟩⟩⟩

/-- Non-instance: the projection `ℚ ⊕ ℚ → ℚ` is not a projective cover (it is not minimal: `𝟙 ℚ`
would have to factor through an epimorphism `ℚ → ℚ ⊕ ℚ`). -/
theorem not_isProjectiveCover_fst :
    ¬ IsUniversalProjectiveCover (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) : Q2 ⟶ Q) := by
  intro h
  obtain ⟨k, hk, -⟩ := h.exists_epi_fac (𝟙 Q) inferInstance inferInstance
  have hs : Function.Surjective k.hom := (ModuleCat.epi_iff_surjective k).mp hk
  have h1 := LinearMap.finrank_range_le k.hom
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod, Module.finrank_self] at h1
  omega

/-- Non-instance: the surjection `(x₀, x₁, …) ↦ (x₁, x₂, …)` of the rational sequences with
finitely many non-zero entries is an epimorphism of projective objects and no projective cover. An
epimorphism `h` with `h ≫ p = 𝟙` would make it injective, so it is not enough that the source
covers every projective object over the target. -/
theorem epi_and_not_isProjectiveCover_shift :
    Epi (ModuleCat.ofHom (Finsupp.lcomapDomain Nat.succ Nat.succ_injective :
        (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ))) ∧
      ¬ IsUniversalProjectiveCover (ModuleCat.ofHom (Finsupp.lcomapDomain Nat.succ
        Nat.succ_injective : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ))) := by
  refine ⟨(ModuleCat.epi_iff_surjective _).mpr fun x =>
    ⟨Finsupp.mapDomain Nat.succ x, Finsupp.comapDomain_mapDomain _ Nat.succ_injective x⟩,
    fun h => ?_⟩
  obtain ⟨k, hk, hkp⟩ := h.exists_epi_fac (𝟙 _) h.projective inferInstance
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective k).mp hk (Finsupp.single 0 1)
  have h0 : Finsupp.lcomapDomain (R := ℚ) Nat.succ Nat.succ_injective (k.hom x) = x :=
    congrArg (fun f => f.hom x) hkp
  have h1 : Finsupp.lcomapDomain (R := ℚ) Nat.succ Nat.succ_injective
      (Finsupp.single 0 (1 : ℚ)) = 0 := by
    ext n
    simp [Finsupp.lcomapDomain]
  rw [hx, h1] at h0
  rw [← h0, map_zero] at hx
  simpa using (Finsupp.single_eq_zero.mp hx.symm)

/-- Non-instance: `𝟙 (ℤ/2)` is not a projective cover in `ℤ`-modules, since `ℤ/2` is not
projective (`ℤ → ℤ/2` does not split). -/
theorem not_isProjectiveCover_id_zmod_two :
    ¬ IsUniversalProjectiveCover (𝟙 (ModuleCat.of ℤ (ZMod 2))) := by
  intro h
  have := h.projective
  let π : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have : Epi π := (ModuleCat.epi_iff_surjective π).mpr fun (z : ZMod 2) => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective (n := 2) z
    exact ⟨n, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f ≫ π = 𝟙 _ := ⟨_, Projective.factorThru_comp (𝟙 _) π⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, f.hom (1 : ZMod 2) = n := ⟨_, rfl⟩
  have e : f.hom ((2 : ℤ) • (1 : ZMod 2)) = (2 : ℤ) • f.hom 1 := map_zsmul f.hom 2 1
  rw [show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, map_zero, hn] at e
  have e' : (0 : ℤ) = 2 * n := e
  have h0 : n = 0 := by omega
  have h1 : ((f.hom 1 : ℤ) : ZMod 2) = 1 := congrArg (fun k => k.hom (1 : ZMod 2)) hf
  rw [hn, h0] at h1
  exact absurd h1 (by decide)

/-- Agreement: a projective cover in the essential-epimorphism sense of
`Canon.RepresentationTheory.Modular.ProjectiveCover` (every `g` with `g ≫ p` epi is epi) is a
projective cover in EGNO's universal sense: lift `g : Q ↠ X` through `p` by projectivity of `Q`,
and the lift is epi by essentiality. -/
theorem isUniversalProjectiveCover_of_isProjectiveCover {C : Type*} [Category C] {P X : C}
    {p : P ⟶ X} (hp : IsProjectiveCover p) : IsUniversalProjectiveCover p := by
  obtain ⟨hP, hp, hess⟩ := hp
  refine ⟨hP, hp, fun g _ hg => ⟨Projective.factorThru g p, hess _ ?_, ?_⟩⟩
  · rw [Projective.factorThru_comp]
    exact hg
  · exact Projective.factorThru_comp g p

/-- `ℚ` is a simple injective `ℚ`-module, and it is its own injective hull via `𝟙`. -/
theorem simple_and_isInjectiveHull_id_rat : Simple Q ∧ IsInjectiveHull (𝟙 Q) :=
  ⟨inferInstance, ⟨inferInstance, inferInstance, fun g _ hg => ⟨g, hg, Category.id_comp g⟩⟩⟩

/-- Non-instance: the inclusion `ℚ → ℚ ⊕ ℚ` is not an injective hull (it is not minimal: `𝟙 ℚ`
would have to factor through a monomorphism `ℚ ⊕ ℚ → ℚ`). -/
theorem not_isInjectiveHull_inl :
    ¬ IsInjectiveHull (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ) : Q ⟶ Q2) := by
  intro h
  obtain ⟨k, hk, -⟩ := h.exists_mono_fac (𝟙 Q) inferInstance inferInstance
  have hi : Function.Injective k.hom := (ModuleCat.mono_iff_injective k).mp hk
  have h1 := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod, Module.finrank_self] at h1
  omega

/-- Non-instance: the injection `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` of the rational sequences with
finitely many non-zero entries is a monomorphism of injective objects and no injective hull. A
monomorphism `h` with `i ≫ h = 𝟙` would make it surjective. -/
theorem mono_and_not_isInjectiveHull_shift :
    Mono (ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ Nat.succ)) ∧
      ¬ IsInjectiveHull (ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ Nat.succ)) := by
  refine ⟨(ModuleCat.mono_iff_injective _).mpr (Finsupp.mapDomain_injective Nat.succ_injective),
    fun h => ?_⟩
  obtain ⟨k, hk, hik⟩ := h.exists_mono_fac (𝟙 _) h.injective inferInstance
  have h0 : ∀ x, k.hom (Finsupp.lmapDomain ℚ ℚ Nat.succ x) = x := fun x =>
    congrArg (fun f => f.hom x) hik
  have h1 := (ModuleCat.mono_iff_injective k).mp hk (h0 (k.hom (Finsupp.single 0 1)))
  have h2 := DFunLike.congr_fun h1 0
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h2
  simp at h2

/-- Non-instance: `𝟙 ℤ` is not an injective hull in `ℤ`-modules, since `ℤ` is not injective
(`𝟙 ℤ` does not extend along `2 • · : ℤ → ℤ`). -/
theorem not_isInjectiveHull_id_int : ¬ IsInjectiveHull (𝟙 (ModuleCat.of ℤ ℤ)) := by
  intro h
  have := h.injective
  let m : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  have : Mono m := (ModuleCat.mono_iff_injective m).mpr fun (a b : ℤ) hab => by
    have hab' : (2 : ℤ) * a = 2 * b := hab
    have hab'' : a = b := by omega
    exact hab''
  obtain ⟨f, hf⟩ : ∃ f, m ≫ f = 𝟙 _ := ⟨_, Injective.comp_factorThru (𝟙 _) m⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, f.hom (1 : ℤ) = n := ⟨_, rfl⟩
  have h1 : f.hom ((2 : ℤ) • (1 : ℤ)) = 1 := congrArg (fun k => k.hom (1 : ℤ)) hf
  rw [map_zsmul, hn] at h1
  have h2 : (2 : ℤ) * n = 1 := h1
  omega

/-- The category of finite abelian groups. -/
abbrev FiniteGroups := ObjectProperty.FullSubcategory fun M : ModuleCat.{0} ℤ => Finite M

/-- The finite abelian group `ℤ/n`, for `n ≠ 0`. -/
abbrev cyclic (n : ℕ) [NeZero n] : FiniteGroups :=
  ⟨ModuleCat.of ℤ (ZMod n), inferInstanceAs (Finite (ZMod n))⟩

/-- No projective finite abelian group `P` maps onto `ℤ/2`: a homomorphism lifts to `ℤ/2n`, for `n`
the order of `P`, where the elements killed by `n` are even, so it is zero. -/
theorem not_epi_of_projective {P : FiniteGroups} (hP : Projective P) (p : P ⟶ cyclic 2) :
    ¬ Epi p := by
  intro _
  suffices h : ∀ x, p.hom.hom x = 0 by
    have h0 : p ≫ 𝟙 (cyclic 2) = p ≫ 0 := by
      ext x
      exact h x
    have h1 := congr_arg (fun f : cyclic 2 ⟶ cyclic 2 => f.hom.hom (1 : ZMod 2))
      ((cancel_epi p).1 h0)
    exact one_ne_zero (α := ZMod 2) h1
  intro x
  have : Finite P.obj := P.property
  have : NeZero (Nat.card P.obj) := ⟨Nat.card_pos.ne'⟩
  let π : cyclic (2 * Nat.card P.obj) ⟶ cyclic 2 :=
    ObjectProperty.homMk (ModuleCat.ofHom
      (ZMod.castHom (dvd_mul_right 2 _) (ZMod 2)).toAddMonoidHom.toIntLinearMap)
  have hπ (m : ℤ) : π.hom.hom (m : ZMod (2 * Nat.card P.obj)) = (m : ZMod 2) :=
    map_intCast (ZMod.castHom (dvd_mul_right 2 _) (ZMod 2)) m
  have : Epi ((ObjectProperty.ι _).map π) := (ModuleCat.epi_iff_surjective _).2 fun y => by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective (n := 2) y
    exact ⟨_, hπ m⟩
  have : Epi π := (ObjectProperty.ι _).epi_of_epi_map this
  obtain ⟨f, rfl⟩ := hP.factors p π
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (n := 2 * Nat.card P.obj) (f.hom.hom x)
  have h1 : (Nat.card P.obj : ℤ) • f.hom.hom x = 0 := by
    rw [← map_zsmul, natCast_zsmul, card_nsmul_eq_zero', map_zero]
  have h2 : ((Nat.card P.obj * m : ℤ) : ZMod (2 * Nat.card P.obj)) = 0 := by
    rw [← hm, zsmul_eq_mul] at h1
    push_cast
    push_cast at h1
    exact h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul, mul_comm,
    mul_dvd_mul_iff_left (mod_cast NeZero.ne (Nat.card P.obj))] at h2
  have h3 : (f ≫ π).hom.hom x = π.hom.hom (f.hom.hom x) := rfl
  rw [h3, ← hm, hπ]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h2

/-- Non-instance: `ℤ/2` has no projective cover among the finite abelian groups, since no projective
one maps onto it; in particular `0 ⟶ ℤ/2` is not one. -/
theorem not_exists_isUniversalProjectiveCover_cyclic_two :
    ¬ ∃ (P : FiniteGroups) (p : P ⟶ cyclic 2), IsUniversalProjectiveCover p :=
  fun ⟨_, p, h⟩ => not_epi_of_projective h.projective p h.epi

/-- `ℤ/2` embeds in no injective finite abelian group `J`: a homomorphism extends to `ℤ/2n`, for `n`
the order of `J`, along an inclusion whose values are multiples of `n`, so it is zero. -/
theorem not_mono_of_injective {J : FiniteGroups} (hJ : Injective J) (i : cyclic 2 ⟶ J) :
    ¬ Mono i := by
  intro _
  suffices h : ∀ x : ZMod 2, i.hom.hom x = 0 by
    have h0 : 𝟙 (cyclic 2) ≫ i = 0 ≫ i := by
      ext x
      exact (h x).trans (map_zero i.hom.hom).symm
    have h1 := congr_arg (fun f : cyclic 2 ⟶ cyclic 2 => f.hom.hom (1 : ZMod 2))
      ((cancel_mono i).1 h0)
    exact one_ne_zero (α := ZMod 2) h1
  intro x
  have : Finite J.obj := J.property
  have : NeZero (Nat.card J.obj) := ⟨Nat.card_pos.ne'⟩
  let φ : {f : ℤ →+ ZMod (2 * Nat.card J.obj) // f 2 = 0} :=
    ⟨zmultiplesHom _ (Nat.card J.obj : ZMod (2 * Nat.card J.obj)), by
      rw [zmultiplesHom_apply, two_zsmul, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]⟩
  let ι : cyclic 2 ⟶ cyclic (2 * Nat.card J.obj) :=
    ObjectProperty.homMk (ModuleCat.ofHom (ZMod.lift 2 φ).toIntLinearMap)
  have hι (m : ℤ) : ι.hom.hom (m : ZMod 2) = m • (Nat.card J.obj : ZMod (2 * Nat.card J.obj)) :=
    ZMod.lift_coe 2 φ m
  have : Mono ((ObjectProperty.ι _).map ι) := (ModuleCat.mono_iff_injective _).2 <|
    (injective_iff_map_eq_zero ι.hom.hom).2 fun y hy => by
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective (n := 2) y
      have h2 : ((m * Nat.card J.obj : ℤ) : ZMod (2 * Nat.card J.obj)) = 0 := by
        rw [Int.cast_mul, Int.cast_natCast, ← zsmul_eq_mul]
        exact (hι m).symm.trans hy
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul,
        mul_dvd_mul_iff_right (mod_cast NeZero.ne (Nat.card J.obj))] at h2
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h2
  have : Mono ι := (ObjectProperty.ι _).mono_of_mono_map this
  obtain ⟨f, rfl⟩ := hJ.factors i ι
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective (n := 2) x
  have h3 : (ι ≫ f).hom.hom (m : ZMod 2) = f.hom.hom (ι.hom.hom (m : ZMod 2)) := rfl
  have h4 : m • (Nat.card J.obj : ZMod (2 * Nat.card J.obj)) =
      Nat.card J.obj • (m : ZMod (2 * Nat.card J.obj)) := by
    rw [nsmul_eq_mul, zsmul_eq_mul]
    exact mul_comm _ _
  rw [h3, hι, h4, map_nsmul, card_nsmul_eq_zero']

/-- Non-instance: `ℤ/2` has no injective hull among the finite abelian groups, since it embeds in no
injective one; in particular `ℤ/2 ⟶ 0` is not one. -/
theorem not_exists_isInjectiveHull_cyclic_two :
    ¬ ∃ (J : FiniteGroups) (i : cyclic 2 ⟶ J), IsInjectiveHull i :=
  fun ⟨_, i, h⟩ => not_mono_of_injective h.injective i h.mono

/-- Agreement: an essentially surjective functor is surjective in EGNO's sense. -/
theorem isSubquotientSurjective_of_essSurj {C D : Type} [Category C] [Category D]
    [HasZeroMorphisms D] (F : C ⥤ D) [F.EssSurj] : F.IsSubquotientSurjective where
  exists_subquotient Y _ :=
    ⟨F.objPreimage Y, Y, (F.objObjPreimageIso Y).inv, 𝟙 Y, inferInstance, inferInstance⟩

/-- Non-instance: the zero functor is not surjective onto a category with a simple object. -/
theorem not_isSubquotientSurjective_const_zero {C D : Type} [Category C] [Category D]
    [HasZeroMorphisms D] [HasZeroObject D] (Y : D) [Simple Y] :
    ¬ ((Functor.const C).obj (0 : D)).IsSubquotientSurjective := by
  rintro ⟨h⟩
  obtain ⟨X, W, i, q, hi, hq⟩ := h Y inferInstance
  exact Simple.not_isZero Y ((IsZero.of_mono i (isZero_zero D)).of_epi q)

/-- Non-instance: the zero functor `Vec_ℚ ⥤ Vec_ℚ` does not satisfy the auxiliary condition
either: the simple object `ℚ` is not a quotient of a subobject of `0`. -/
theorem not_isSubquotientSurjective_zero_rat :
    ¬ (0 : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ).IsSubquotientSurjective := by
  rintro ⟨h⟩
  obtain ⟨X, W, i, q, hi, hq⟩ := h Q inferInstance
  exact Simple.not_isZero Q ((IsZero.of_mono i (Functor.zero_obj X)).of_epi q)

/-- Characterisation, easiest instance: the functor `PUnit ⥤ Vec_ℚ` picking `ℚ` is surjective
(every simple `ℚ`-module is a quotient of `ℚ`), although it is not essentially surjective. -/
theorem isSubquotientSurjective_fromPUnit_rat :
    (Functor.fromPUnit.{0} Q).IsSubquotientSurjective where
  exists_subquotient Y hY := by
    have hs : IsSimpleModule ℚ Y := (simple_iff_isSimpleModule' Y).mp hY
    obtain ⟨hnt, hsurj⟩ :=
      (isSimpleModule_iff_toSpanSingleton_surjective (R := ℚ) (M := Y)).mp hs
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    exact ⟨⟨⟨⟩⟩, Q, 𝟙 Q, ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ Y y), inferInstance,
      (ModuleCat.epi_iff_surjective _).mpr (hsurj y hy)⟩

/-- Agreement: an additive essentially surjective functor is surjective in EGNO's sense. -/
theorem isAdditiveSubquotientSurjective_of_essSurj {C D : Type} [Category C] [Preadditive C]
    [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive] [F.EssSurj] :
    F.IsAdditiveSubquotientSurjective :=
  { exists_subquotient := fun Y _ =>
      ⟨F.objPreimage Y, Y, (F.objObjPreimageIso Y).inv, 𝟙 Y, inferInstance, inferInstance⟩ }

/-- Agreement: on an additive functor, EGNO's surjectivity is the condition
`Functor.IsSubquotientSurjective` asks of any functor. -/
theorem isAdditiveSubquotientSurjective_iff {C D : Type} [Category C] [Preadditive C]
    [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    F.IsAdditiveSubquotientSurjective ↔ F.IsSubquotientSurjective :=
  ⟨fun h => ⟨h.exists_subquotient⟩, fun h => ⟨h.exists_subquotient⟩⟩

/-- Agreement: the span `F X ↩ W ↠ Y` is a `Subquotient` of `Canon.CategoryTheory.Abelian.Subobject`
(a quotient object of a subobject) whose subquotient object is isomorphic to `Y`. -/
theorem isAdditiveSubquotientSurjective_iff_subquotient {C D : Type} [Category C]
    [Preadditive C] [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    F.IsAdditiveSubquotientSurjective ↔
      ∀ Y : D, Simple Y → ∃ (X : C) (S : Subquotient (F.obj X)), Nonempty (S.quot.obj ≅ Y) := by
  constructor
  · rintro ⟨h⟩ Y hY
    obtain ⟨X, W, i, q, hi, hq⟩ := h Y hY
    exact ⟨X, { sub := MonoOver.mk i, quot := { obj := Y, π := q, epi := hq } }, ⟨Iso.refl _⟩⟩
  · intro h
    refine ⟨fun Y hY => ?_⟩
    obtain ⟨X, S, ⟨e⟩⟩ := h Y hY
    have := S.quot.epi
    exact ⟨X, (S.sub : D), S.sub.arrow, S.quot.π ≫ e.hom, inferInstance, inferInstance⟩

/-- Non-instance: the zero functor `Vec_ℚ ⥤ Vec_ℚ` (additive) is not surjective: the simple
object `ℚ` is not a quotient of a subobject of `0`. -/
theorem not_isAdditiveSubquotientSurjective_zero_rat :
    ¬ (0 : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ).IsAdditiveSubquotientSurjective := by
  rintro ⟨h⟩
  obtain ⟨X, W, i, q, hi, hq⟩ := h Q inferInstance
  exact Simple.not_isZero Q ((IsZero.of_mono i (Functor.zero_obj X)).of_epi q)

/-- A functor outside EGNO's notion: the constant functor `Vec_ℚ ⥤ Vec_ℚ` at `ℚ` satisfies the
condition `Functor.IsSubquotientSurjective`, though it is not additive
(`not_additive_const_rat`). -/
theorem isSubquotientSurjective_const_rat :
    ((Functor.const (ModuleCat.{0} ℚ)).obj Q).IsSubquotientSurjective :=
  { exists_subquotient := fun Y hY => by
      obtain ⟨_, W, i, q, hi, hq⟩ := isSubquotientSurjective_fromPUnit_rat.exists_subquotient Y hY
      exact ⟨Q, W, i, q, hi, hq⟩ }

/-- The constant functor `Vec_ℚ ⥤ Vec_ℚ` at `ℚ` is not additive (it sends `0 : ℚ ⟶ ℚ` to
`𝟙 ℚ ≠ 0`), so `Functor.IsAdditiveSubquotientSurjective` cannot be asked of it. -/
theorem not_additive_const_rat : ¬ ((Functor.const (ModuleCat.{0} ℚ)).obj Q).Additive := by
  intro h
  have h0 : ((Functor.const (ModuleCat.{0} ℚ)).obj Q).map (0 : Q ⟶ Q) = 0 := Functor.map_zero _ _ _
  have h1 : (𝟙 Q : Q ⟶ Q) = 0 := h0
  exact (Simple.not_isZero Q) ((IsZero.iff_id_eq_zero Q).mpr h1)

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- `ℤ/2` (multiplicatively) as a monoid object of `Type`. -/
noncomputable abbrev zmodTwoMon : Mon Type :=
  monTypeEquivalenceMon.inverse.obj (MonCat.of (Multiplicative (ZMod 2)))

/-- Base change of the two-element set along `A = ℤ/2` in `Type` is the free right
`A`-set `Bool × A`, with `2 · 2 = 4` elements (rank `|X|` over `A`). -/
theorem card_baseChange_bool : Nat.card ((Mod.baseChange zmodTwoMon.X).obj Bool).X = 4 := by
  change Nat.card (Bool × Multiplicative (ZMod 2)) = 4
  rw [Nat.card_eq_fintype_card]
  rfl

/-- Characterisation, easiest instance: on `X_A = X × A` in `Type`, `A` acts by right
multiplication on the `A` factor, `((x, a), b) ↦ (x, a * b)`. -/
theorem baseChange_smul_apply (x : Bool) (a b : Multiplicative (ZMod 2)) :
    (ModObj.baseChange zmodTwoMon.X Bool).smul ((x, a), b) = (x, a * b) :=
  rfl

/-- Degenerate case: the base change of the empty set along `A = ℤ/2` in `Type` is empty. -/
theorem card_baseChange_pempty :
    Nat.card ((Mod.baseChange zmodTwoMon.X).obj PEmpty).X = 0 := by
  change Nat.card (PEmpty × Multiplicative (ZMod 2)) = 0
  simp

/-- The regular right `A`-module: `A` acted on by `mop A` through `μ : A ⊗ A ⟶ A`. -/
abbrev regularRight {C : Type*} [Category C] [MonoidalCategory C] (A : C) [MonObj A] :
    Mod C (mop A) where
  X := A
  mod :=
    { smul := μ[A]
      one_smul := by
        change A ◁ η[A] ≫ μ[A] = (ρ_ A).hom
        exact MonObj.mul_one A
      mul_smul := by
        change A ◁ μ[A] ≫ μ[A] = (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A]
        rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc] }

/-- Degenerate case: the base change of the unit object is the regular right `A`-module, via the
left unitor `λ_ A : 𝟙_ C ⊗ A ≅ A`. -/
theorem nonempty_baseChange_unit_iso_regularRight {C : Type*} [Category C] [MonoidalCategory C]
    (A : C) [MonObj A] : Nonempty ((Mod.baseChange A).obj (𝟙_ C) ≅ regularRight A) :=
  ⟨{hom := Mod.Hom.mk' (λ_ A).hom (by
        change ((α_ (𝟙_ C) A A).hom ≫ 𝟙_ C ◁ μ[A]) ≫ (λ_ A).hom = (λ_ A).hom ▷ A ≫ μ[A]
        rw [Category.assoc, leftUnitor_naturality]
        monoidal),
    inv := Mod.Hom.mk' (λ_ A).inv (by
        change μ[A] ≫ (λ_ A).inv = (λ_ A).inv ▷ A ≫ (α_ (𝟙_ C) A A).hom ≫ 𝟙_ C ◁ μ[A]
        rw [leftUnitor_inv_naturality]
        monoidal),
    hom_inv_id := Mod.hom_ext _ _ (λ_ A).hom_inv_id,
    inv_hom_id := Mod.hom_ext _ _ (λ_ A).inv_hom_id}⟩

end CategoryTheory.ProjectiveCoverSanity

namespace CategoryTheory.ProjectiveCoverSanity.ZModFour

noncomputable section

/-- Every element of `ℤ/4` is one of `0, 1, 2, 3`. -/
theorem zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

/-- Every element of `ℤ/2` is `0` or `1`. -/
theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

/-- `2 ∣ 4`, as an explicit term (for the reduction `ℤ/4 ↠ ℤ/2`). -/
theorem two_dvd_four : (2 : ℕ) ∣ 4 := ⟨2, rfl⟩

/-- The maximal ideal `(2) ⊂ ℤ/4`: the radical and the socle of the regular module. -/
abbrev rad : Submodule (ZMod 4) (ZMod 4) := Submodule.span (ZMod 4) {2}

theorem mem_rad_iff (x : ZMod 4) : x ∈ rad ↔ x = 0 ∨ x = 2 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases zmod4_cases a with rfl | rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- The regular module `ℤ/4`. -/
abbrev P4 : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 4)

/-- The simple `ℤ/4`-module `ℤ/2`, as the top `(ℤ/4)/(2)` of the regular module. -/
abbrev top2 : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 4 ⧸ rad)

/-- The simple `ℤ/4`-module `ℤ/2`, as the socle `(2) ⊂ ℤ/4` of the regular module. -/
abbrev soc2 : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) rad

instance : Projective P4 := ModuleCat.projective_of_free (Module.Basis.singleton Unit (ZMod 4))

/-- `ℤ/4` is self-injective: Baer's criterion, checked on the ideals `0`, `(2)`, `ℤ/4`. -/
theorem baer_zmod_four : Module.Baer (ZMod 4) (ZMod 4) := by
  intro I g
  have h13 : (3 : ZMod 4) ∈ I → (1 : ZMod 4) ∈ I := fun h3 => by
    have := I.smul_mem (3 : ZMod 4) h3
    rwa [show (3 : ZMod 4) • (3 : ZMod 4) = 1 by decide] at this
  have g0 : ∀ h0 : (0 : ZMod 4) ∈ I, g ⟨0, h0⟩ = 0 := fun _ => map_zero g
  by_cases h1 : (1 : ZMod 4) ∈ I
  · refine ⟨g ⟨1, h1⟩ • LinearMap.id, fun x hx => ?_⟩
    have e : (⟨x, hx⟩ : I) = x • ⟨1, h1⟩ := Subtype.ext (by simp)
    rw [e, map_smul]
    simp [smul_eq_mul, mul_comm]
  · by_cases h2 : (2 : ZMod 4) ∈ I
    · obtain ⟨d, hd⟩ : ∃ d : ZMod 4, d * 2 = g ⟨2, h2⟩ := by
        have e : (2 : ZMod 4) • (⟨2, h2⟩ : I) = ⟨0, I.zero_mem⟩ :=
          Subtype.ext (show (2 : ZMod 4) • (2 : ZMod 4) = 0 by decide)
        have h0 : (2 : ZMod 4) • g ⟨2, h2⟩ = 0 := by rw [← map_smul, e, g0]
        rcases zmod4_cases (g ⟨2, h2⟩) with e | e | e | e <;> rw [e] at h0 ⊢
        · exact ⟨0, by decide⟩
        · exact absurd h0 (by decide)
        · exact ⟨1, by decide⟩
        · exact absurd h0 (by decide)
      refine ⟨d • LinearMap.id, fun x hx => ?_⟩
      rcases zmod4_cases x with rfl | rfl | rfl | rfl
      · simp [g0]
      · exact absurd hx h1
      · simpa [smul_eq_mul] using hd
      · exact absurd (h13 hx) h1
    · refine ⟨0, fun x hx => ?_⟩
      rcases zmod4_cases x with rfl | rfl | rfl | rfl
      · simp [g0]
      · exact absurd hx h1
      · exact absurd hx h2
      · exact absurd (h13 hx) h1

instance : Injective P4 :=
  have := baer_zmod_four.injective
  Module.injective_object_of_injective_module (ZMod 4) (ZMod 4)

/-- Restriction of scalars along `ℤ/4 ↠ ℤ/2`, from `ℤ/2`-modules to `ℤ/4`-modules. -/
abbrev restrictZModTwo : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} (ZMod 4) :=
  ModuleCat.restrictScalars (ZMod.castHom two_dvd_four (ZMod 2))

/-- In a simple `ℤ/4`-module, `2` acts by zero. -/
theorem two_smul_eq_zero_of_isSimpleModule (Y : Type) [AddCommGroup Y] [Module (ZMod 4) Y]
    [IsSimpleModule (ZMod 4) Y] (y : Y) : (2 : ZMod 4) • y = 0 := by
  let t : Y →ₗ[ZMod 4] Y := (2 : ZMod 4) • LinearMap.id
  show t y = 0
  rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker t) with h | h
  · refine LinearMap.ker_eq_bot.mp h ?_
    simp only [t, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, smul_zero]
    rw [show (2 : ZMod 4) * 2 = 0 by decide, zero_smul]
  · exact (h ▸ Submodule.mem_top : y ∈ LinearMap.ker t)

/-- The function `ℤ/2 → Y` sending `0 ↦ 0` and `1 ↦ y`. -/
def pointFun {Y : Type} [Zero Y] (y : Y) (z : ZMod 2) : Y := if z = 0 then 0 else y

theorem pointFun_add (Y : Type) [AddCommGroup Y] [Module (ZMod 4) Y]
    [IsSimpleModule (ZMod 4) Y] (y : Y) (z₁ z₂ : ZMod 2) :
    pointFun y (z₁ + z₂) = pointFun y z₁ + pointFun y z₂ := by
  have h2 := two_smul_eq_zero_of_isSimpleModule Y y
  rw [two_smul] at h2
  unfold pointFun
  rcases zmod2_cases z₁ with rfl | rfl <;> rcases zmod2_cases z₂ with rfl | rfl
  · rw [if_pos (by decide), if_pos rfl, add_zero]
  · rw [if_neg (by decide), if_pos rfl, if_neg (by decide), zero_add]
  · rw [if_neg (by decide), if_pos rfl, if_neg (by decide), add_zero]
  · rw [if_pos (by decide), if_neg (by decide), h2]

theorem pointFun_smul (Y : Type) [AddCommGroup Y] [Module (ZMod 4) Y]
    [IsSimpleModule (ZMod 4) Y] (y : Y) (r : ZMod 4) (z : ZMod 2) :
    pointFun y (ZMod.castHom two_dvd_four (ZMod 2) r * z) = r • pointFun y z := by
  have h2 := two_smul_eq_zero_of_isSimpleModule Y y
  unfold pointFun
  rcases zmod2_cases z with rfl | rfl
  · simp
  · rcases zmod4_cases r with rfl | rfl | rfl | rfl
    · simp
    · simp
    · rw [if_pos (by decide), if_neg (by decide), h2]
    · rw [if_neg (by decide), if_neg (by decide),
        show (3 : ZMod 4) = 1 + 2 by decide, add_smul, h2, one_smul, add_zero]

/-- The `ℤ/4`-linear map from the restricted `ℤ/2` to a simple `ℤ/4`-module sending `1` to `y`. -/
def pointMap (Y : ModuleCat.{0} (ZMod 4)) [IsSimpleModule (ZMod 4) Y] (y : Y) :
    restrictZModTwo.obj (ModuleCat.of (ZMod 2) (ZMod 2)) ⟶ Y :=
  ModuleCat.ofHom (X := restrictZModTwo.obj (ModuleCat.of (ZMod 2) (ZMod 2))) (Y := Y)
    { toFun := fun (z : ZMod 2) => pointFun y z
      map_add' := fun (z₁ z₂ : ZMod 2) => pointFun_add Y y z₁ z₂
      map_smul' := fun r (z : ZMod 2) => pointFun_smul Y y r z }

end

end CategoryTheory.ProjectiveCoverSanity.ZModFour

namespace CategoryTheory.ProjectiveCoverSanity

open ZModFour

/-- **Model.** The quotient map `ℤ/4 ↠ (ℤ/4)/(2) ≅ ℤ/2` is a projective cover of the simple
`ℤ/4`-module `ℤ/2` (which is not projective): the regular module covers its top.
Catalogue: qt-def-projective-cover. -/
theorem projCover_zmod4_prepWitness :
    IsUniversalProjectiveCover (ModuleCat.ofHom rad.mkQ : P4 ⟶ top2) := by
  have hp : Epi (ModuleCat.ofHom rad.mkQ : P4 ⟶ top2) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  refine ⟨inferInstance, hp, fun {Q} g _ hg => ?_⟩
  have hfac := Projective.factorThru_comp g (ModuleCat.ofHom rad.mkQ : P4 ⟶ top2)
  refine ⟨Projective.factorThru g _, (ModuleCat.epi_iff_surjective _).mpr ?_, hfac⟩
  obtain ⟨q, hq⟩ := (ModuleCat.epi_iff_surjective g).mp hg (Submodule.Quotient.mk 1)
  set u := (Projective.factorThru g (ModuleCat.ofHom rad.mkQ : P4 ⟶ top2)).hom q with hu
  have h1 : rad.mkQ u = rad.mkQ 1 := by
    have := congrArg (fun k => k.hom q) hfac
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply] at this
    rw [hu, this, hq]; rfl
  have huu : u * u = 1 := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_rad_iff] at h1
    rcases zmod4_cases u with e | e | e | e <;> rw [e] at h1 ⊢ <;> revert h1 <;> decide
  intro y
  refine ⟨(y * u) • q, ?_⟩
  rw [map_smul, ← hu]
  have huu' : (u : ZMod 4) * (u : ZMod 4) = 1 := huu
  change ((y : ZMod 4) * (u : ZMod 4)) * (u : ZMod 4) = (y : ZMod 4)
  calc ((y : ZMod 4) * (u : ZMod 4)) * (u : ZMod 4)
      = (y : ZMod 4) * ((u : ZMod 4) * (u : ZMod 4)) := mul_assoc _ _ _
    _ = (y : ZMod 4) := by rw [huu']; exact mul_one _

/-- **Model.** The inclusion of the socle `ℤ/2 ≅ (2) ↪ ℤ/4` is an injective hull of the simple
`ℤ/4`-module `ℤ/2` (which is not injective): `ℤ/4` is self-injective and `(2) ⊂ ℤ/4` is an
essential submodule.
Catalogue: qt-def-injective-hull. -/
theorem injHull_zmod4_prepWitness :
    IsInjectiveHull (ModuleCat.ofHom rad.subtype : soc2 ⟶ P4) := by
  have hi : Mono (ModuleCat.ofHom rad.subtype : soc2 ⟶ P4) :=
    (ModuleCat.mono_iff_injective _).mpr rad.injective_subtype
  refine ⟨inferInstance, hi, fun {J} g _ hg => ?_⟩
  have hfac := Injective.comp_factorThru g (ModuleCat.ofHom rad.subtype : soc2 ⟶ P4)
  refine ⟨Injective.factorThru g _, (ModuleCat.mono_iff_injective _).mpr ?_, hfac⟩
  have hg' := (ModuleCat.mono_iff_injective g).mp hg
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a : ZMod 4, a * x = 2 := by
    rcases zmod4_cases x with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have h2 : (2 : ZMod 4) ∈ rad := (mem_rad_iff 2).mpr (Or.inr rfl)
  have e1 := congrArg (fun k => k.hom ⟨2, h2⟩) hfac
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, Submodule.coe_subtype] at e1
  have e2 : (Injective.factorThru g (ModuleCat.ofHom rad.subtype : soc2 ⟶ P4)).hom 2 = 0 := by
    rw [← ha, ← smul_eq_mul, map_smul]
    erw [hx]
    rw [smul_zero]
  rw [e2] at e1
  have : (⟨2, h2⟩ : rad) = 0 := hg' (by rw [← e1, map_zero])
  exact (show (2 : ZMod 4) ≠ 0 by decide) (congrArg Subtype.val this)

/-- **Model.** Restriction of scalars along `ℤ/4 ↠ ℤ/2` is surjective in EGNO's sense: the
unique simple `ℤ/4`-module is a quotient of the restricted `ℤ/2`. It is not essentially
surjective (the regular module `ℤ/4` is not killed by `2`).
Catalogue: qt-def-surjective-functor-in-the-locally-finite-abelian-sense. -/
theorem subquotSurj_zmod4_prepWitness : restrictZModTwo.IsSubquotientSurjective where
  exists_subquotient Y hY := by
    have hs : IsSimpleModule (ZMod 4) Y := (simple_iff_isSimpleModule' Y).mp hY
    have := IsSimpleModule.nontrivial (ZMod 4) Y
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    refine ⟨ModuleCat.of (ZMod 2) (ZMod 2), _, 𝟙 _, pointMap Y y, inferInstance, ?_⟩
    refine epi_of_nonzero_to_simple fun h0 => hy ?_
    have := congrArg (fun k => k.hom (1 : ZMod 2)) h0
    change (if (1 : ZMod 2) = 0 then (0 : Y) else y) = 0 at this
    rwa [if_neg (by decide)] at this

/-- **Model.** Restriction of scalars along `ℤ/4 ↠ ℤ/2` is additive, and surjective in EGNO's
sense (`subquotSurj_zmod4_prepWitness`), though not essentially surjective (not proved in this
file).
Catalogue: qt-def-surjective-functor-in-the-locally-finite-abelian-sense. -/
theorem subquotSurjAdditive_zmod4_prepWitness : restrictZModTwo.IsAdditiveSubquotientSurjective :=
  ⟨subquotSurj_zmod4_prepWitness.exists_subquotient⟩

theorem restrictScalars_zmod_four_isAdditiveSubquotientSurjective :
    (ModuleCat.restrictScalars.{0}
      (ZMod.castHom (show (2 : ℕ) ∣ 4 from ⟨2, rfl⟩) (ZMod 2))).IsAdditiveSubquotientSurjective :=
  ⟨subquotSurj_zmod4_prepWitness.exists_subquotient⟩

/-- A subquotient is more than a quotient or a subobject: restriction of scalars from `ℚ` to `ℤ` is
surjective in EGNO's sense, since every simple `ℤ`-module is a quotient of `ℤ ⊂ ℚ`, but `ℤ/2` is
neither a quotient nor a subobject of a rational vector space. -/
theorem restrictScalars_rat_isAdditiveSubquotientSurjective :
    (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).IsAdditiveSubquotientSurjective ∧
      ∀ V : ModuleCat.{0} ℚ,
        (∀ q : (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).obj V ⟶
          ModuleCat.of ℤ (ZMod 2), ¬ Epi q) ∧
        ∀ i : ModuleCat.of ℤ (ZMod 2) ⟶
          (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).obj V, ¬ Mono i := by
  refine ⟨SubquotientSurjectiveWidening.isAdditiveSubquotientSurjective_restrict_rat,
    fun V => ⟨fun q hq => ?_, fun i hi => ?_⟩⟩
  · let f : V →+ ZMod 2 := q.hom.toAddMonoidHom
    obtain ⟨v, hv⟩ : ∃ v, f v = 1 := (ModuleCat.epi_iff_surjective q).mp hq (1 : ZMod 2)
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    have h1 : f ((2⁻¹ : ℚ) • v + (2⁻¹ : ℚ) • v) = 1 := by
      rw [← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul, hv]
    rw [map_add, h2] at h1
    exact zero_ne_one h1
  · let f : ZMod 2 →+ V := i.hom.toAddMonoidHom
    have h1 : f 1 + f 1 = 0 := by
      rw [← map_add, show (1 + 1 : ZMod 2) = 0 by decide, map_zero]
    have h2 : f 1 = f 0 := by
      rw [map_zero, ← one_smul ℚ (f 1), ← inv_mul_cancel₀ (two_ne_zero (α := ℚ)), mul_smul, two_smul,
        h1, smul_zero]
    exact one_ne_zero ((ModuleCat.mono_iff_injective i).mp hi h2)

end CategoryTheory.ProjectiveCoverSanity

