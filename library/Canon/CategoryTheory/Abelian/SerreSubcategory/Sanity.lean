import Canon.CategoryTheory.Abelian.SerreSubcategory
import Canon.CategoryTheory.Abelian.DerivedFunctor.Sanity
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Data.Complex.Basic

namespace CategoryTheory.SerreSubcategory.Sanity

open Limits Opposite TensorProduct

universe v u v' u'

/-- The short complex `ℤ →(2·) ℤ → ℤ/2` of abelian groups. -/
def twoSES : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk
    (AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x : ℤ => 2 * x) (fun a b => mul_add 2 a b)))
    (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2)))
    (by
      ext
      change (((2 : ℤ) * 1 : ℤ) : ZMod 2) = 0
      decide)

/-- `0 → ℤ →(2·) ℤ → ℤ/2 → 0` is short exact. -/
lemma twoSES_shortExact : twoSES.ShortExact where
  exact := by
    rw [ShortComplex.ab_exact_iff_function_exact]
    change Function.Exact (fun x : ℤ => 2 * x) (fun x : ℤ => (x : ZMod 2))
    intro x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
      exact ⟨k, by dsimp only; push_cast at hk; omega⟩
    · rintro ⟨k, rfl⟩
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * k) 2).2 ⟨k, by norm_num⟩
  mono_f := by
    rw [AddCommGrpCat.mono_iff_injective]
    change Function.Injective (fun x : ℤ => 2 * x)
    intro a b h
    dsimp only at h
    omega
  epi_g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    change Function.Surjective (fun x : ℤ => (x : ZMod 2))
    exact ZMod.intCast_surjective

/-- `Hom(ℤ/2, -)` on abelian groups. -/
abbrev homZModTwo : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  preadditiveCoyoneda.obj (op (AddCommGrpCat.of (ZMod 2)))

/-- Every homomorphism `ℤ/2 → ℤ` is zero. -/
lemma addMonoidHom_zmodTwo_int_apply (ψ : ZMod 2 →+ ℤ) (x : ZMod 2) : ψ x = 0 := by
  have h := _root_.map_add ψ x x
  have hx : ∀ y : ZMod 2, y + y = 0 := by decide
  rw [hx x, _root_.map_zero] at h
  omega

/-- `Hom(ℤ/2, ℤ) → Hom(ℤ/2, ℤ/2)` is not onto: the identity does not lift. -/
lemma homZModTwo_map_g_not_epi : ¬ Epi (homZModTwo.map twoSES.g) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro hs
  obtain ⟨φ, hφ⟩ := hs (𝟙 (AddCommGrpCat.of (ZMod 2)))
  let φ' : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of ℤ := φ
  change φ' ≫ twoSES.g = 𝟙 _ at hφ
  have h1 : ((φ'.hom 1 : ℤ) : ZMod 2) = 1 := congrArg
    (fun χ : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2) => χ.hom (1 : ZMod 2)) hφ
  rw [addMonoidHom_zmodTwo_int_apply, Int.cast_zero] at h1
  exact absurd h1 (by decide)

/-- Test (EGNO, Example 1.6.2): `Hom(ℤ/2, -)` is left exact but not exact; on
`0 → ℤ →(2·) ℤ → ℤ/2 → 0` the map `Hom(ℤ/2, ℤ) → Hom(ℤ/2, ℤ/2)` is not onto.
Catalogue: qt-def-exact-functor. -/
theorem homZModTwo_isLeftExact_not_isExact :
    homZModTwo.IsLeftExact ∧ ¬ homZModTwo.IsLeftAndRightExact := by
  refine ⟨fun S hS => ?_, fun h => homZModTwo_map_g_not_epi (h.2 twoSES twoSES_shortExact).2⟩
  have h := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono homZModTwo).1
    inferInstance S hS
  exact ⟨h.2, h.1⟩

/-- The identity functor of a category with zero morphisms is exact.
Catalogue: qt-def-exact-functor. -/
theorem isExact_id (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : (𝟭 C).IsLeftAndRightExact :=
  ⟨fun _ hS => ⟨hS.mono_f, hS.exact⟩, fun _ hS => ⟨hS.exact, hS.epi_g⟩⟩

/-- For an additive functor between abelian categories, exactness on short exact sequences
(EGNO 1.6.1, `Functor.IsLeftAndRightExact`) agrees with Milne's Hom-wise exactness
(`Functor.IsExact` of `Canon.CategoryTheory.Abelian.DerivedFunctor`, `nt-def-exact-functor`).
Catalogue: qt-def-exact-functor. -/
theorem isLeftAndRightExact_iff_isExact {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive] :
    F.IsLeftAndRightExact ↔ F.IsExact := by
  constructor
  · rintro ⟨hl, hr⟩
    have : PreservesFiniteLimits F :=
      (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).2
        fun S hS => ⟨(hl S hS).2, (hl S hS).1⟩
    have : PreservesFiniteColimits F :=
      (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).2 hr
    refine ⟨fun f g h => ?_, fun f g h => ?_⟩
    · obtain ⟨w, ⟨hc⟩⟩ := (isLeftExactSequence_iff_isLimit f g).1 h
      exact (isLeftExactSequence_iff_isLimit _ _).2
        ⟨by rw [← F.map_comp, w, F.map_zero], ⟨KernelFork.mapIsLimit _ hc F⟩⟩
    · obtain ⟨w, ⟨hc⟩⟩ := (isRightExactSequence_iff_isColimit f g).1 h
      exact (isRightExactSequence_iff_isColimit _ _).2
        ⟨by rw [← F.map_comp, w, F.map_zero], ⟨CokernelCofork.mapIsColimit _ hc F⟩⟩
  · rintro ⟨hl, hr⟩
    refine ⟨fun S hS => ?_, fun S hS => ?_⟩
    · have h := hl S.f S.g ((isLeftExactSequence_iff_isLimit _ _).2
        ⟨S.zero, (S.exact_and_mono_f_iff_f_is_kernel.1 ⟨hS.exact, hS.mono_f⟩)⟩)
      obtain ⟨w, hc⟩ := (isLeftExactSequence_iff_isLimit _ _).1 h
      obtain ⟨hex, hm⟩ := (S.map F).exact_and_mono_f_iff_f_is_kernel.2 hc
      exact ⟨hm, hex⟩
    · have h := hr S.f S.g ((isRightExactSequence_iff_isColimit _ _).2
        ⟨S.zero, (S.exact_and_epi_g_iff_g_is_cokernel.1 ⟨hS.exact, hS.epi_g⟩)⟩)
      obtain ⟨w, hc⟩ := (isRightExactSequence_iff_isColimit _ _).1 h
      exact (S.map F).exact_and_epi_g_iff_g_is_cokernel.2 hc

/-- `3· : ℤ → ℤ`. -/
def triple : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x : ℤ => 3 * x) (fun a b => mul_add 3 a b))

/-- `x ↦ ε x mod 3 : ℤ → ℤ/3`. -/
def signedProj (ε : ℤ) : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 3) :=
  AddCommGrpCat.ofHom ((Int.castAddHom (ZMod 3)).comp
    (AddMonoidHom.mk' (fun x : ℤ => ε * x) (fun a b => mul_add ε a b)))

/-- `ℤ →(3·) ℤ →(ε·) ℤ/3` is a complex. -/
lemma triple_signedProj (ε : ℤ) : triple ≫ signedProj ε = 0 := by
  ext
  change ((ε * (3 * 1) : ℤ) : ZMod 3) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨ε, by push_cast; ring⟩

/-- `0 → ℤ →(3·) ℤ →(ε·) ℤ/3 → 0` is short exact for `ε = ±1`. -/
lemma signedSES_shortExact (ε : ℤ) (hε : ε * ε = 1) :
    (ShortComplex.mk triple (signedProj ε) (triple_signedProj ε)).ShortExact where
  exact := by
    rw [ShortComplex.ab_exact_iff_function_exact]
    change Function.Exact (fun x : ℤ => 3 * x) (fun x : ℤ => ((ε * x : ℤ) : ZMod 3))
    intro x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (ε * x) 3).1 hx
      push_cast at hk
      refine ⟨ε * k, ?_⟩
      dsimp only
      calc 3 * (ε * k) = ε * (3 * k) := by ring
        _ = ε * (ε * x) := by rw [hk]
        _ = x := by rw [← mul_assoc, hε, one_mul]
    · rintro ⟨k, rfl⟩
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 ⟨ε * k, by push_cast; ring⟩
  mono_f := by
    rw [AddCommGrpCat.mono_iff_injective]
    change Function.Injective (fun x : ℤ => 3 * x)
    intro a b h
    dsimp only at h
    omega
  epi_g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro y
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (show ZMod 3 from y)
    refine ⟨ε * m, ?_⟩
    change ((ε * (ε * m) : ℤ) : ZMod 3) = y
    rw [← mul_assoc, hε, one_mul, hm]

/-- The extension `0 → ℤ →(3·) ℤ →(ε·) ℤ/3 → 0` of `ℤ/3` by `ℤ`, for `ε = ±1`. -/
def signedExt (ε : ℤ) (hε : ε * ε = 1) :
    Extension (AddCommGrpCat.of (ZMod 3)) (AddCommGrpCat.of ℤ) :=
  ⟨_, triple, signedProj ε, triple_signedProj ε, signedSES_shortExact ε hε⟩

/-- Non-instance: the extensions `0 → ℤ →(3·) ℤ →(±1) ℤ/3 → 0` have the same middle term but are
different elements of `Ext¹(ℤ/3, ℤ)`: a morphism of extensions `f : ℤ → ℤ` fixing `3·` is the
identity, which does not turn `x ↦ x mod 3` into `x ↦ -x mod 3`.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
theorem signedExt_one_ne_neg_one :
    YonedaExt.mk (signedExt 1 (by norm_num)) ≠ YonedaExt.mk (signedExt (-1) (by norm_num)) := by
  intro h
  obtain ⟨e⟩ := _root_.Quotient.exact h
  let f : ℤ →+ ℤ := (Extension.Hom.hom e.hom).hom
  have hi := congrArg (fun χ : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => χ.hom 1)
    (Extension.Hom.comm_i e.hom)
  have hp := congrArg (fun χ : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 3) => χ.hom 1)
    (Extension.Hom.comm_p e.hom)
  change f (3 * 1) = 3 * 1 at hi
  change (((-1) * f 1 : ℤ) : ZMod 3) = ((1 * 1 : ℤ) : ZMod 3) at hp
  have h3 : f 3 = 3 * f 1 := by simpa using map_zsmul f 3 1
  have h1 : f 1 = 1 := by rw [mul_one, h3] at hi; omega
  rw [h1, ZMod.intCast_eq_intCast_iff_dvd_sub] at hp
  push_cast at hp

/-- Degenerate case `X = 0`: `Ext¹(Y, 0)` has at most one element, since in every extension
`0 → 0 → Z → Y → 0` the map `Z → Y` is an isomorphism.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
theorem subsingleton_yonedaExt_of_isZero {C : Type u} [Category.{v} C] [Abelian C] (Y X : C)
    (hX : IsZero X) : Subsingleton (YonedaExt Y X) := by
  have key : ∀ E : Extension Y X, IsIso E.p := fun E => by
    have : Epi E.p := E.shortExact.epi_g
    have : Mono E.p := E.shortExact.exact.mono_g (hX.eq_of_src _ _)
    exact isIso_of_mono_of_epi E.p
  refine ⟨fun a b => _root_.Quotient.inductionOn₂ a b fun E E' => ?_⟩
  have := key E
  have := key E'
  exact _root_.Quotient.sound ⟨{
    hom := ⟨E.p ≫ inv E'.p, hX.eq_of_src _ _, by simp⟩
    inv := ⟨E'.p ≫ inv E.p, hX.eq_of_src _ _, by simp⟩
    hom_inv_id := Extension.Hom.ext (by simp)
    inv_hom_id := Extension.Hom.ext (by simp) }⟩

section Baer

variable {C : Type u} [Category.{v} C] [Abelian C] {Y X : C} (E E' : Extension Y X)

/-- In `S + S'` the two inclusions `x ↦ (i x, 0)` and `x ↦ (0, i' x)` of `X` agree modulo the
antidiagonal, so the map from `X` to the quotient of `Z̃` by the antidiagonal copy of `X` is
well defined. Catalogue: qt-con-baer-sum. -/
theorem baerSum_f_eq :
    (Extension.baerSum E E').f =
      pullback.lift 0 E'.i (by simp [E'.w]) ≫ cokernel.π (Extension.baerAntidiagonal E E') := by
  have h : pullback.lift E.i 0 (by simp [E.w]) =
      Extension.baerAntidiagonal E E' + pullback.lift 0 E'.i (by simp [E'.w]) := by
    apply pullback.hom_ext <;>
      simp [Extension.baerAntidiagonal, Preadditive.add_comp, pullback.lift_fst, pullback.lift_snd]
  change pullback.lift E.i 0 _ ≫ cokernel.π _ = _
  rw [h, Preadditive.add_comp, cokernel.condition, zero_add]

/-- In `S + S'` the map from the quotient of `Z̃` by the antidiagonal copy of `X` to `Y` is
induced by `(z, z') ↦ π z` and equally by `(z, z') ↦ π' z'`: `Z̃` is the kernel of
`π p - π' p'`. Catalogue: qt-con-baer-sum. -/
theorem baerSum_π_g :
    cokernel.π (Extension.baerAntidiagonal E E') ≫ (Extension.baerSum E E').g =
      pullback.snd _ _ ≫ E'.p := by
  change cokernel.π _ ≫ cokernel.desc _ _ _ = _
  exact (cokernel.π_desc _ _ _).trans pullback.condition

end Baer

/-- Degenerate case `X = 0`: the Baer sum of two extensions of `Y` by `0` is short exact (it is
`0 → 0 → Y → Y → 0`, as `p`, `p'`, `Z ×_Y Z' → Z` and `Z̃ → Z̃/0` are isomorphisms).
Catalogue: qt-con-baer-sum. -/
theorem baerSum_shortExact_of_isZero {C : Type u} [Category.{v} C] [Abelian C] {Y X : C}
    (E E' : Extension Y X) (hX : IsZero X) : (E.baerSum E').ShortExact := by
  have key : ∀ E : Extension Y X, IsIso E.p := fun E => by
    have : Epi E.p := E.shortExact.epi_g
    have : Mono E.p := E.shortExact.exact.mono_g (hX.eq_of_src _ _)
    exact isIso_of_mono_of_epi E.p
  have := key E
  have := key E'
  have : IsIso (pullback.fst E.p E'.p) := ⟨⟨pullback.lift (𝟙 _) (E.p ≫ inv E'.p) (by simp),
    pullback.hom_ext (by simp [pullback.lift_fst])
      (by simp [pullback.lift_snd, pullback.condition_assoc]), by simp [pullback.lift_fst]⟩⟩
  have : IsIso (cokernel.π (E.baerAntidiagonal E')) := cokernel.π_of_zero (hX.eq_of_src _ _)
  have w : E.baerAntidiagonal E' ≫ pullback.fst _ _ ≫ E.p = 0 := by
    simp [Extension.baerAntidiagonal, pullback.lift_fst_assoc, E.w]
  have : IsIso (cokernel.desc _ _ w) := by
    have : IsIso (cokernel.π _ ≫ cokernel.desc _ _ w) := by
      rw [cokernel.π_desc]; infer_instance
    exact IsIso.of_isIso_comp_left (cokernel.π _) _
  unfold Extension.baerSum
  exact
    { exact := (ShortComplex.exact_iff_mono _ (hX.eq_of_src _ _)).2 inferInstance
      mono_f := mono_of_source_iso_zero _ hX.isoZero
      epi_g := inferInstance }

section Split

variable {C : Type u} [Category.{v} C] [Abelian C] {Y X : C}

/-- The split extension `0 → X → X ⊞ Y → Y → 0`. -/
noncomputable def splitExt (Y X : C) : Extension Y X :=
  ⟨X ⊞ Y, biprod.inl, biprod.snd, biprod.inl_snd,
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact⟩

variable (E : Extension Y X) {S : Extension Y X} {r : S.Z ⟶ X} {s : Y ⟶ S.Z}
  (hr : S.i ≫ r = 𝟙 X) (hs : s ≫ S.p = 𝟙 Y) (hsr : s ≫ r = 0)
  (htot : r ≫ S.i + S.p ≫ s = 𝟙 S.Z)

include hr in
lemma baerAntidiagonal_fst_add :
    E.baerAntidiagonal S ≫ (pullback.fst _ _ + pullback.snd _ _ ≫ r ≫ E.i) = 0 := by
  simp [Extension.baerAntidiagonal, reassoc_of% hr, pullback.lift_fst, pullback.lift_snd_assoc]

/-- For `S` split by `r`, `s`: the map `(E + S).X₂ → Z`, `[(z, w)] ↦ z + i (r w)`. -/
noncomputable def baerSplitToZ : (E.baerSum S).X₂ ⟶ E.Z :=
  cokernel.desc _ (pullback.fst _ _ + pullback.snd _ _ ≫ r ≫ E.i)
    (baerAntidiagonal_fst_add E hr)

/-- For `S` split by `r`, `s`: the map `Z → (E + S).X₂`, `z ↦ [(z, s (p z))]`. -/
noncomputable def zToBaerSplit : E.Z ⟶ (E.baerSum S).X₂ :=
  pullback.lift (𝟙 E.Z) (E.p ≫ s) (by simp [hs]) ≫ cokernel.π _

include hsr in
lemma zToBaerSplit_baerSplitToZ :
    zToBaerSplit E hs ≫ baerSplitToZ E hr = 𝟙 E.Z := by
  simp only [zToBaerSplit, baerSplitToZ]
  erw [Category.assoc, cokernel.π_desc]
  simp [reassoc_of% hsr, pullback.lift_fst, pullback.lift_snd_assoc]

include htot in
lemma baerSplitToZ_zToBaerSplit :
    baerSplitToZ E hr ≫ zToBaerSplit E hs = 𝟙 (E.baerSum S).X₂ := by
  refine coequalizer.hom_ext ?_
  have h : (pullback.fst _ _ + pullback.snd _ _ ≫ r ≫ E.i) ≫
      pullback.lift (𝟙 E.Z) (E.p ≫ s) (by simp [hs]) =
      𝟙 _ + pullback.snd _ _ ≫ r ≫ E.baerAntidiagonal S := by
    apply pullback.hom_ext
    · simp [Extension.baerAntidiagonal, pullback.lift_fst]
    · have hc : pullback.fst E.p S.p ≫ E.p = pullback.snd _ _ ≫ S.p := pullback.condition
      have ht : S.p ≫ s = 𝟙 S.Z - r ≫ S.i := eq_sub_of_add_eq' htot
      simp [Extension.baerAntidiagonal, reassoc_of% hc, reassoc_of% E.w, ht,
        pullback.lift_snd, sub_eq_add_neg]
  change cokernel.π _ ≫ cokernel.desc _ _ _ ≫ pullback.lift _ _ _ ≫ cokernel.π _ = _
  rw [cokernel.π_desc_assoc, ← Category.assoc, h, Preadditive.add_comp, Category.assoc,
    Category.assoc, cokernel.condition]
  rw [comp_zero, comp_zero, add_zero, Category.id_comp]
  exact (Category.comp_id (cokernel.π (E.baerAntidiagonal S))).symm

include hr hs hsr htot in
/-- A split extension is a right identity for the Baer sum. -/
lemma baerSum_split_eq :
    ∃ h : (E.baerSum S).ShortExact,
      YonedaExt.mk ⟨_, _, _, (E.baerSum S).zero, h⟩ = YonedaExt.mk E := by
  let e : (E.baerSum S).X₂ ≅ E.Z := ⟨baerSplitToZ E hr, zToBaerSplit E hs,
    baerSplitToZ_zToBaerSplit E hr hs htot, zToBaerSplit_baerSplitToZ E hr hs hsr⟩
  have h₁ : (E.baerSum S).f ≫ e.hom = E.i := by
    change (pullback.lift E.i 0 _ ≫ cokernel.π _) ≫ cokernel.desc _ _ _ = _
    simp [pullback.lift_fst, pullback.lift_snd_assoc]
  have h₂ : e.hom ≫ E.p = (E.baerSum S).g := by
    refine coequalizer.hom_ext ?_
    change cokernel.π _ ≫ cokernel.desc _ _ _ ≫ E.p = cokernel.π _ ≫ cokernel.desc _ _ _
    simp [E.w]
  have hE : (E.baerSum S).ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := E.baerSum S) (S₂ := ShortComplex.mk E.i E.p E.w)
      (Iso.refl _) e (Iso.refl _)
      (by rw [h₁]; exact Category.id_comp E.i)
      (by rw [h₂]; exact (Category.comp_id (E.baerSum S).g).symm)).symm E.shortExact
  refine ⟨hE, _root_.Quotient.sound ⟨{
    hom := ⟨e.hom, h₁, h₂⟩
    inv := ⟨e.inv, by rw [← h₁, Category.assoc, e.hom_inv_id, Category.comp_id],
      by change e.inv ≫ (E.baerSum S).g = E.p; rw [← h₂]; exact e.inv_hom_id_assoc E.p⟩
    hom_inv_id := Extension.Hom.ext e.hom_inv_id
    inv_hom_id := Extension.Hom.ext e.inv_hom_id }⟩⟩

end Split

/-- Test (EGNO, Definition 1.4.2 and Exercise 1.4.3): the split extension
`0 → X → X ⊞ Y → Y → 0` represents zero in `Ext¹(Y, X)`. Stated without the group structure:
for every extension `E`, the Baer sum `E + (X ⊞ Y)` is short exact and has the class of `E`.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
theorem baerSum_splitExt {C : Type u} [Category.{v} C] [Abelian C] (Y X : C)
    (E : Extension Y X) :
    ∃ h : (E.baerSum (splitExt Y X)).ShortExact,
      YonedaExt.mk ⟨_, _, _, (E.baerSum (splitExt Y X)).zero, h⟩ = YonedaExt.mk E :=
  baerSum_split_eq E (S := splitExt Y X) (r := biprod.fst) (s := biprod.inr)
    biprod.inl_fst biprod.inr_snd biprod.inr_fst (biprod.total :
      biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (X ⊞ Y))

section Unit

variable {A : Type u} [Ring A] (M : ModuleCat.{u} A)

/-- The action map `A ⊗_ℤ M → M`, `a ⊗ m ↦ a m`. -/
def actTensor : A ⊗[ℤ] M →ₗ[A] M where
  toFun := TensorProduct.lift (LinearMap.mk₂ ℤ (fun (a : A) (m : M) => a • m) add_smul
    (fun c a m => smul_assoc c a m) smul_add (fun c a m => smul_comm a c m))
  map_add' := map_add _
  map_smul' b x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => simp [TensorProduct.smul_tmul', mul_smul]
    | add x y hx hy => simp_all [smul_add]

/-- In `A ⊗_A M` the balancing relation holds: `1 ⊗ a m = 1 a ⊗ m = a ⊗ m`.
Catalogue: qt-def-tensor-representable-functor. -/
theorem mk_one_tmul_smul (a : A) (m : M) :
    (Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] (a • m)) :
        ModuleCat.BalancedTensor (A := A) (B := A) A M) =
      Submodule.Quotient.mk (a ⊗ₜ m) := by
  refine (Submodule.Quotient.eq _).2 ?_
  have h : (MulOpposite.op a • (1 : A)) ⊗ₜ[ℤ] m - (1 : A) ⊗ₜ (a • m) ∈
      ModuleCat.balancingRelations (A := A) (B := A) A M := Submodule.subset_span ⟨1, a, m, rfl⟩
  rw [op_smul_eq_mul, one_mul] at h
  simpa using neg_mem h

/-- The map `M → A ⊗_A M`, `m ↦ 1 ⊗ m`. -/
def unitTensor : M →ₗ[A] ModuleCat.BalancedTensor (A := A) (B := A) A M where
  toFun m := Submodule.Quotient.mk ((1 : A) ⊗ₜ m)
  map_add' m n := by simp [TensorProduct.tmul_add]
  map_smul' a m := by
    rw [RingHom.id_apply, mk_one_tmul_smul, ← Submodule.Quotient.mk_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- `A ⊗_A M ≅ M`. -/
def tensorUnitIso : (ModuleCat.balancedTensorLeft (A := A) (B := A) A).obj M ≅ M where
  hom := ModuleCat.ofHom (Submodule.liftQ _ (actTensor M) (Submodule.span_le.2 (by
    rintro _ ⟨v, a, m, rfl⟩
    simp [actTensor, mul_smul])))
  inv := ModuleCat.ofHom (unitTensor M)
  hom_inv_id := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    AlgebraTensorModule.ext fun a m => mk_one_tmul_smul M a m
  inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun m => one_smul A m

end Unit

/-- The identity functor `A-mod → A-mod` is represented by the bimodule `A`, via
`A ⊗_A - ≅ id`. Catalogue: qt-def-tensor-representable-functor. -/
theorem id_isTensorRepresentable (A : Type u) [Ring A] :
    (𝟭 (ModuleCat.{u} A)).IsTensorRepresentable :=
  ⟨A, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(NatIso.ofComponents tensorUnitIso fun {M N} f => ModuleCat.hom_ext <|
      Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun a m => by
        exact (f.hom.map_smul a m).symm).symm⟩⟩

/-- Non-instance: the constant functor at `ℤ` on `ℤ`-modules is not ⊗-representable, since
`V ⊗_ℤ 0 = 0` for every bimodule `V`. Catalogue: qt-def-tensor-representable-functor. -/
theorem const_int_not_isTensorRepresentable :
    ¬ ((Functor.const (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).IsTensorRepresentable := by
  rintro ⟨V, _, _, _, _, ⟨e⟩⟩
  have hZ : IsZero ((ModuleCat.balancedTensorLeft (A := ℤ) (B := ℤ) V).obj
      (ModuleCat.of ℤ PUnit)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    have h0 : ∀ x : @TensorProduct ℤ _ V PUnit _ _ (AddCommGroup.toIntModule V) _, x = 0 :=
      fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul v u => rw [Subsingleton.elim u 0, TensorProduct.tmul_zero]
      | add x x' hx hx' => rw [hx, hx', add_zero]
    exact ⟨fun x y => Quot.induction_on₂ x y fun a b =>
      congrArg (Quot.mk _) ((h0 a).trans (h0 b).symm)⟩
  have h : Subsingleton ℤ :=
    ModuleCat.isZero_iff_subsingleton.1 (hZ.of_iso (e.app (ModuleCat.of ℤ PUnit)))
  exact absurd (Subsingleton.elim (0 : ℤ) 1) (by norm_num)

/-- The identity functor of finitely generated `A`-modules is represented by the bimodule
`A`, via `A ⊗_A - ≅ id`. Catalogue: qt-def-tensor-representable-functor. -/
theorem id_isFGTensorRepresentable (A : Type u) [Ring A] :
    (𝟭 (FGModuleCat.{u} A)).IsFGTensorRepresentable ℤ :=
  ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, fun c v => Algebra.commutes c v,
    ⟨(NatIso.ofComponents (fun M => tensorUnitIso M.obj) fun {M N} f => ModuleCat.hom_ext <|
      Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun a m => by
        exact (f.hom.hom.map_smul a m).symm).symm⟩⟩

/-- Non-instance: the constant functor at `ℤ` on finitely generated `ℤ`-modules is not
⊗-representable, since `V ⊗_ℤ 0 = 0` for every bimodule `V`.
Catalogue: qt-def-tensor-representable-functor. -/
theorem const_int_not_isFGTensorRepresentable :
    ¬ ((Functor.const (FGModuleCat.{0} ℤ)).obj (FGModuleCat.of ℤ ℤ)).IsFGTensorRepresentable ℤ := by
  rintro ⟨V, _, _, _, _, -, ⟨e⟩⟩
  have hZ : IsZero ((ModuleCat.balancedTensorLeft (A := ℤ) (B := ℤ) V).obj
      (ModuleCat.of ℤ PUnit)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    have h0 : ∀ x : @TensorProduct ℤ _ V PUnit _ _ (AddCommGroup.toIntModule V) _, x = 0 :=
      fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul v u => rw [Subsingleton.elim u 0, TensorProduct.tmul_zero]
      | add x x' hx hx' => rw [hx, hx', add_zero]
    exact ⟨fun x y => Quot.induction_on₂ x y fun a b =>
      congrArg (Quot.mk _) ((h0 a).trans (h0 b).symm)⟩
  have h : Subsingleton ℤ :=
    ModuleCat.isZero_iff_subsingleton.1 (hZ.of_iso (e.app (FGModuleCat.of ℤ PUnit)))
  exact absurd (Subsingleton.elim (0 : ℤ) 1) (by norm_num)

/-- Over any commutative ring `k`, the identity functor of finitely generated modules
over a `k`-algebra `A` is represented by the bimodule `A`, which is `k`-central since `k` acts
through the centre of `A`. Catalogue: qt-def-tensor-representable-functor. -/
theorem id_isFGTensorRepresentable_algebra (k : Type v) [CommRing k] (A : Type u) [Ring A]
    [Algebra k A] : (𝟭 (FGModuleCat.{u} A)).IsFGTensorRepresentable k :=
  ⟨A, inferInstance, inferInstance, inferInstance, inferInstance,
    fun c v => Algebra.commutes c v, ⟨(NatIso.ofComponents (fun M => tensorUnitIso M.obj)
      fun {M N} f => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
        AlgebraTensorModule.ext fun a m => by
          exact (f.hom.hom.map_smul a m).symm).symm⟩⟩

/-- Non-instance: the conjugation functor `M ↦ M̄` of finite-dimensional `ℂ`-spaces (`z` acts on
`M̄` as `z̄` acts on `M`), though isomorphic to `V ⊗_ℂ -` for `V = ℂ` with `v • a = ā v`, is not
⊗-representable over `ℂ`: it sends `i · id` to `-i · id`, while `V ⊗_ℂ -` for a `ℂ`-central `V`
sends it to `i · id`. Catalogue: qt-def-tensor-representable-functor. -/
theorem conj_not_isFGTensorRepresentable :
    ¬ ((ModuleCat.isFG ℂ).lift
      ((ModuleCat.isFG ℂ).ι ⋙ ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) (fun M => by
        let _ : Module ℂ ((ModuleCat.restrictScalars (starRingEnd ℂ)).obj M.obj) :=
          ((ModuleCat.restrictScalars (starRingEnd ℂ)).obj M.obj).isModule
        have : Module.Finite ℂ M.obj := (ModuleCat.isFG_iff _).1 M.property
        exact Module.Finite.of_surjective (M := M.obj) (σ := starRingEnd ℂ)
          (P := (ModuleCat.restrictScalars (starRingEnd ℂ)).obj M.obj)
          { toFun := fun m => m, map_add' := fun _ _ => rfl,
            map_smul' := fun c m => by
              change c • m = (starRingEnd ℂ (starRingEnd ℂ c)) • (show M.obj from m)
              rw [Complex.conj_conj] }
          Function.surjective_id)).IsFGTensorRepresentable ℂ := by
  rintro ⟨V, _, _, _, _, hc, ⟨e⟩⟩
  let M : FGModuleCat.{0} ℂ := FGModuleCat.of ℂ ℂ
  let f : M ⟶ M := FGModuleCat.ofHom (Complex.I • LinearMap.id)
  have hG : ∀ y : ModuleCat.BalancedTensor (A := ℂ) (B := ℂ) V ℂ,
      ((ModuleCat.balancedTensorLeft (A := ℂ) (B := ℂ) V).map f.hom).hom y = Complex.I • y := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H t =>
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul v m =>
      change Submodule.Quotient.mk (v ⊗ₜ[ℤ] (Complex.I • m)) = _
      rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul']
      refine ((Submodule.Quotient.eq _).2 ?_).symm
      have h := hc Complex.I v
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
      rw [h]
      exact Submodule.subset_span ⟨v, Complex.I, m, rfl⟩
    | add t t' ht ht' =>
      rw [Submodule.Quotient.mk_add]
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ht ht').trans (smul_add _ _ _).symm)
  have hn := congrArg (fun g => g.hom (1 : ℂ)) (e.hom.naturality f)
  have hs := (e.hom.app M).hom.map_smul (-Complex.I) (1 : ℂ)
  have hI : (Complex.I * 1 : ℂ) = starRingEnd ℂ (-Complex.I) * 1 := by
    rw [map_neg, Complex.conj_I, neg_neg]
  change (e.hom.app M).hom (Complex.I * 1 : ℂ) = _ at hn
  rw [hI] at hn
  change (e.hom.app M).hom (starRingEnd ℂ (-Complex.I) * 1 : ℂ) = _ at hs
  rw [hs] at hn
  change _ = ((ModuleCat.balancedTensorLeft (A := ℂ) (B := ℂ) V).map f.hom).hom
    ((e.hom.app M).hom (1 : ℂ)) at hn
  replace hn := hn.trans (hG _)
  have key : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (y : W),
      -Complex.I • y = Complex.I • y → y = 0 := by
    intro W _ _ y h
    have h2 : (Complex.I + Complex.I) • y = 0 := by
      rw [add_smul, ← sub_neg_eq_add, ← neg_smul, h, sub_self]
    refine (smul_eq_zero.1 h2).resolve_left ?_
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hy := key _ hn
  have h1 := congrArg (fun g => g.hom (1 : ℂ)) (e.hom_inv_id_app M)
  change (e.inv.app M).hom ((e.hom.app M).hom (1 : ℂ)) = (1 : ℂ) at h1
  have h0 : (e.inv.app M).hom ((e.hom.app M).hom (1 : ℂ)) = (0 : ℂ) :=
    (congrArg (e.inv.app M).hom hy).trans (map_zero _)
  have h2 : (1 : ℂ) = 0 := h1.symm.trans h0
  exact one_ne_zero h2

section Inhabitants

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {Y X : C}

/-- The transported maps `i ≫ e.hom`, `e.inv ≫ p` still compose to zero. -/
lemma transport_w (E : Extension Y X) {Z' : C} (e : E.Z ≅ Z') :
    (E.i ≫ e.hom) ≫ (e.inv ≫ E.p) = 0 := by
  simp [E.w]

/-- Transport of an extension `0 → X → Z → Y → 0` along an isomorphism `e : Z ≅ Z'` of middle
objects: the extension `0 → X →(i ≫ e) Z' →(e⁻¹ ≫ p) Y → 0`. -/
def transportExt (E : Extension Y X) {Z' : C} (e : E.Z ≅ Z') : Extension Y X where
  Z := Z'
  i := E.i ≫ e.hom
  p := e.inv ≫ E.p
  w := transport_w E e
  shortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk E.i E.p E.w)
      (S₂ := ShortComplex.mk (E.i ≫ e.hom) (e.inv ≫ E.p) (transport_w E e))
      (Iso.refl _) e (Iso.refl _) (by simp) (by simp)) E.shortExact

/-- The morphism of extensions `E → transportExt E e` whose middle map is `e.hom`. -/
def transportHom (E : Extension Y X) {Z' : C} (e : E.Z ≅ Z') :
    Extension.Hom E (transportExt E e) where
  hom := e.hom
  comm_i := rfl
  comm_p := by simp [transportExt]

/-- The extension `0 → ℤ →(3·) ℤ →(mod 3) ℤ/3 → 0` of `ℤ/3` by `ℤ` in `Ab`: the smallest
genuine extension (EGNO, Definition 1.4.2, gives no example; Exercise 1.4.3 (ii) treats
`A`-modules). Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
def extZ3 : Extension (AddCommGrpCat.of (ZMod 3)) (AddCommGrpCat.of ℤ) :=
  signedExt 1 (by norm_num)

/-- Negation `x ↦ -x` on `ℤ`. -/
def negZ : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x : ℤ => -x) (fun a b => neg_add a b))

/-- Negation as an automorphism of `ℤ` in `Ab`. -/
def negIsoZ : AddCommGrpCat.of ℤ ≅ AddCommGrpCat.of ℤ where
  hom := negZ
  inv := negZ
  hom_inv_id := AddCommGrpCat.ext fun x : ℤ => show -(-x) = x from neg_neg x
  inv_hom_id := AddCommGrpCat.ext fun x : ℤ => show -(-x) = x from neg_neg x

/-- The extension `0 → ℤ →(-3·) ℤ →(x ↦ -x mod 3) ℤ/3 → 0`, the transport of `extZ3` along
negation. Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
def negExtZ3 : Extension (AddCommGrpCat.of (ZMod 3)) (AddCommGrpCat.of ℤ) :=
  transportExt extZ3 negIsoZ

/-- A genuine non-identity morphism of extensions `extZ3 → negExtZ3`: the middle map is
`x ↦ -x`, which carries `3·` to `-3·` and `x ↦ x mod 3` to `x ↦ -x mod 3`.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
def negHomZ3 : Extension.Hom extZ3 negExtZ3 :=
  transportHom extZ3 negIsoZ

/-- Sanity: the middle map of `negHomZ3` is not the identity of `ℤ` (it sends `1` to `-1`). -/
theorem negHomZ3_hom_ne_id : negHomZ3.hom ≠ 𝟙 (AddCommGrpCat.of ℤ) := by
  intro h
  have h1 := congrArg (fun χ : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => χ.hom 1) h
  change (-1 : ℤ) = 1 at h1
  omega

end Inhabitants

/-- Agreement for Serre subcategories (Mathlib's `ObjectProperty.IsSerreClass`): a property `P`
of objects of an abelian category is a Serre class exactly when it holds for some object and, for
every short exact sequence `0 → X → Y → Z → 0`, `P Y ↔ P X ∧ P Z` (EGNO, Definition 4.14.1; the
nonemptiness clause excludes the empty subcategory, which EGNO's wording alone admits).
Catalogue: qt-def-serre-subcategory. -/
theorem isSerreClass_agreement {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C) :
    P.IsSerreClass ↔
      (∃ X, P X) ∧ ∀ S : ShortComplex C, S.ShortExact → (P S.X₂ ↔ P S.X₁ ∧ P S.X₃) := by
  constructor
  · intro _
    obtain ⟨Z, -, hZ⟩ := P.exists_prop_of_containsZero
    exact ⟨⟨Z, hZ⟩, fun S hS => P.prop_iff_of_shortExact hS⟩
  · rintro ⟨⟨Y, hY⟩, h⟩
    have hm : ∀ {X Y : C} (f : X ⟶ Y) [Mono f],
        (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      fun f _ => { exact := ShortComplex.exact_cokernel f }
    have he : ∀ {X Y : C} (f : X ⟶ Y) [Epi f],
        (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
      fun f _ => { exact := ShortComplex.exact_kernel f }
    exact
      { exists_zero := ⟨cokernel (𝟙 Y), isZero_cokernel_of_epi _, ((h _ (hm (𝟙 Y))).1 hY).2⟩
        prop_of_mono := fun f _ hY => ((h _ (hm f)).1 hY).1
        prop_of_epi := fun f _ hX => ((h _ (he f)).1 hX).2
        prop_X₂_of_shortExact := fun hS h₁ h₃ => (h _ hS).2 ⟨h₁, h₃⟩ }

open MonoidalCategory in
/-- Agreement for EGNO's left duality functor `X ↦ X*, f ↦ f*` (Mathlib's `rightDualFunctor`, as
EGNO's `X*` with `ev : X* ⊗ X → 𝟙` is Mathlib's right dual `Xᘁ`): it sends `X` to `Xᘁ` and
`f : X → Y` to the composite `Y* → Y* ⊗ X ⊗ X* → Y* ⊗ Y ⊗ X* → X*` built from `coev_X`, `f`,
`ev_Y` (EGNO, (2.10.5)), which is the unique `g : Y* → X*` with `ev_X ∘ (g ⊗ X) = ev_Y ∘ (Y* ⊗ f)`.
Catalogue: qt-def-duality-functor. -/
theorem rightDualFunctor_agreement (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] :
    (∀ X : C, ((rightDualFunctor C).obj X).unmop.unop = Xᘁ) ∧
      ∀ {X Y : C} (f : X ⟶ Y),
        ((rightDualFunctor C).map f).unmop.unop =
          (ρ_ (Yᘁ)).inv ≫ (Yᘁ) ◁ η_ X (Xᘁ) ≫ (Yᘁ) ◁ f ▷ (Xᘁ) ≫ (α_ _ _ _).inv ≫
            ε_ Y (Yᘁ) ▷ (Xᘁ) ≫ (λ_ (Xᘁ)).hom ∧
        ∀ g : Yᘁ ⟶ Xᘁ, (g ▷ X ≫ ε_ X (Xᘁ) = (Yᘁ) ◁ f ≫ ε_ Y (Yᘁ) ↔
          g = ((rightDualFunctor C).map f).unmop.unop) := by
  refine ⟨fun _ => rfl, fun {X Y} f => ⟨rfl, fun g => ⟨fun h => ?_, ?_⟩⟩⟩
  · change g = fᘁ
    rw [← rightAdjointMate_comp_evaluation] at h
    have h' := congrArg (tensorRightHomEquiv _ X (Xᘁ) _) h
    simpa using h'
  · rintro rfl
    exact rightAdjointMate_comp_evaluation f

open MonoidalCategory in
/-- Agreement for EGNO's right duality functor `X ↦ *X, f ↦ *f` (Mathlib's `leftDualFunctor`): it
sends `X` to `ᘁX` and `f : X → Y` to the composite `*Y → *X ⊗ X ⊗ *Y → *X ⊗ Y ⊗ *Y → *X` built
from `coev`, `f`, `ev`, which is the unique `g : *Y → *X` with `ev ∘ (X ⊗ g) = ev ∘ (f ⊗ *Y)`.
Catalogue: qt-def-duality-functor. -/
theorem leftDualFunctor_agreement (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] :
    (∀ X : C, ((leftDualFunctor C).obj X).unmop.unop = (ᘁX : C)) ∧
      ∀ {X Y : C} (f : X ⟶ Y),
        ((leftDualFunctor C).map f).unmop.unop =
          (λ_ (ᘁY : C)).inv ≫ η_ (ᘁX : C) X ▷ (ᘁY : C) ≫ ((ᘁX : C) ◁ f) ▷ (ᘁY : C) ≫
            (α_ _ _ _).hom ≫ (ᘁX : C) ◁ ε_ (ᘁY : C) Y ≫ (ρ_ (ᘁX : C)).hom ∧
        ∀ g : (ᘁY : C) ⟶ (ᘁX : C), (X ◁ g ≫ ε_ (ᘁX : C) X = f ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y ↔
          g = ((leftDualFunctor C).map f).unmop.unop) := by
  refine ⟨fun _ => rfl, fun {X Y} f => ⟨rfl, fun g => ⟨fun h => ?_, ?_⟩⟩⟩
  · change g = ᘁf
    rw [← leftAdjointMate_comp_evaluation] at h
    have h' := congrArg (tensorLeftHomEquiv _ (ᘁX : C) X _) h
    simpa using h'
  · rintro rfl
    exact leftAdjointMate_comp_evaluation f

end CategoryTheory.SerreSubcategory.Sanity
