/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Localization/LocalizerMorphism.lean
  Copyright (c) 2023 Joël Riou. Authors: Joël Riou
-/
import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedCategory.Widening.TodaBracketVanishing
import Canon.Lemmas.ComplementaryLemmas.RationalSpectra
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Thin

/-!
# The derived category of a ring spectrum and Toda brackets: tests

`D(R)` is the localization of all modules at the stable equivalences, whichever class of flat
modules is taken, and the geometric representative of Construction IV.2.8 lies up to sign in the
Toda bracket. The example is the rational sphere spectrum.
-/

namespace ComplementaryLemmas.DerivedModules

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SymmetricSpectrum

universe w v u v' u'

noncomputable section

section Localizer

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] {W₁ : MorphismProperty C₁}
  {W₂ : MorphismProperty C₂}

/-- A morphism of localizers with a homotopy inverse that resolves from the left is a localized
equivalence. -/
theorem isLocalizedEquivalence_of_counit (Φ : LocalizerMorphism W₁ W₂) (Ψ : LocalizerMorphism W₂ W₁)
    (ε₁ : Φ.functor ⋙ Ψ.functor ⟶ 𝟭 C₁) (ε₂ : Ψ.functor ⋙ Φ.functor ⟶ 𝟭 C₂)
    (hε₁ : ∀ X, W₁ (ε₁.app X)) (hε₂ : ∀ X, W₂ (ε₂.app X)) : Φ.IsLocalizedEquivalence where
  isEquivalence := by
    have : IsIso (Functor.whiskerRight ε₁ W₁.Q) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun _ ↦ Localization.inverts W₁.Q W₁ _ (hε₁ _)
    have : IsIso (Functor.whiskerRight ε₂ W₂.Q) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun _ ↦ Localization.inverts W₂.Q W₂ _ (hε₂ _)
    refine (Localization.equivalence W₁.Q W₁ W₂.Q W₂ (Φ.functor ⋙ W₂.Q)
      (Φ.localizedFunctor W₁.Q W₂.Q)
      (Ψ.functor ⋙ W₁.Q) (Ψ.localizedFunctor W₂.Q W₁.Q) ?_ ?_).isEquivalence_functor
    · exact Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (CatCommSq.iso Ψ.functor W₂.Q W₁.Q _).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        asIso (Functor.whiskerRight ε₁ W₁.Q) ≪≫ Functor.leftUnitor _
    · exact Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (CatCommSq.iso Φ.functor W₁.Q W₂.Q _).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        asIso (Functor.whiskerRight ε₂ W₂.Q) ≪≫ Functor.leftUnitor _

end Localizer

section Flat

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C}

/-- The inclusion of the flat modules into all modules, as a morphism of localizers. -/
def flatInclusion (R : RingSpectrum S) : LocalizerMorphism (weakEquivalences R.FlatModule)
    (S.stableEquivalence.inverseImage R.forget) where
  functor := ObjectProperty.ι R.IsFlat
  map _ _ _ h := h

/-- `D(R)` is the localization of all right `R`-modules at the stable equivalences. -/
theorem isLocalizedEquivalence_flatInclusion (R : RingSpectrum S) :
    (flatInclusion R).IsLocalizedEquivalence := by
  obtain ⟨P, r, hr⟩ := R.exists_flatResolution
  let Ψ : LocalizerMorphism (S.stableEquivalence.inverseImage R.forget)
      (weakEquivalences R.FlatModule) :=
    { functor := ObjectProperty.lift R.IsFlat P fun M => (hr M).1
      map := fun M N f hf => by
        have e : R.forget.map (P.map f) ≫ R.forget.map (r.app N) =
            R.forget.map (r.app M) ≫ R.forget.map f := by
          rw [← Functor.map_comp, ← Functor.map_comp, r.naturality]; rfl
        refine S.stableEquivalence.of_postcomp _ (R.forget.map (r.app N)) (hr N).2 ?_
        exact e ▸ S.stableEquivalence.comp_mem _ _ (hr M).2 hf }
  refine isLocalizedEquivalence_of_counit (flatInclusion R) Ψ
    { app := fun M => ObjectProperty.homMk (r.app M.obj)
      naturality := fun M N f => by ext; exact r.naturality _ }
    { app := fun M => r.app M, naturality := fun M N f => r.naturality f } ?_ ?_
  · exact fun M => (hr M.obj).2
  · exact fun M => (hr M).2

/-- Isomorphisms are stable equivalences, so stable equivalences respect isomorphisms. -/
theorem respectsIso_stableEquivalence (S : HomotopySetting.{w} C) :
    S.stableEquivalence.RespectsIso :=
  have h : MorphismProperty.isomorphisms C ≤ S.stableEquivalence := fun _ _ f (_ : IsIso f) =>
    S.stableEquivalence_of_isIso_naive f fun _ => inferInstance
  MorphismProperty.RespectsIso.mk _
    (fun e _ hf => S.stableEquivalence.comp_mem _ _ (h _ (inferInstance : IsIso e.hom)) hf)
    (fun e _ hf => S.stableEquivalence.comp_mem _ _ hf (h _ (inferInstance : IsIso e.hom)))

/-- The derived category depends only on the modules and their underlying spectra: two ring spectra
with equivalent module categories over `C` have equivalent derived categories, whatever their flat
modules are. -/
theorem nonempty_derivedCategory_equivalence (R R' : RingSpectrum S) (e : R.Mod ≌ R'.Mod)
    (i : e.functor ⋙ R'.forget ≅ R.forget) : Nonempty (R.DerivedCategory ≌ R'.DerivedCategory) := by
  have := isLocalizedEquivalence_flatInclusion R
  have := isLocalizedEquivalence_flatInclusion R'
  have := respectsIso_stableEquivalence S
  have hi {M N : R.Mod} (f : M ⟶ N) : S.stableEquivalence (R'.forget.map (e.functor.map f)) ↔
      S.stableEquivalence (R.forget.map f) :=
    S.stableEquivalence.arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso i).app (Arrow.mk f))
  let Φ : LocalizerMorphism (S.stableEquivalence.inverseImage R.forget)
      (S.stableEquivalence.inverseImage R'.forget) := ⟨e.functor, fun _ _ f hf => (hi f).2 hf⟩
  have : Φ.functor.IsEquivalence := inferInstanceAs e.functor.IsEquivalence
  have hΦ : Φ.IsLocalizedEquivalence := .of_equivalence Φ fun M N g hg => by
    refine ⟨_, _, e.inverse.map g, (hi _).1 ?_,
      ⟨((Functor.mapArrowFunctor _ _).mapIso e.counitIso).app (Arrow.mk g)⟩⟩
    exact (S.stableEquivalence.arrow_mk_iso_iff (R'.forget.mapArrow.mapIso
      (((Functor.mapArrowFunctor _ _).mapIso e.counitIso).app (Arrow.mk g)))).2 hg
  let L := (S.stableEquivalence.inverseImage R.forget).Q
  let L' := (S.stableEquivalence.inverseImage R'.forget).Q
  let F := (flatInclusion R).localizedFunctor (weakEquivalences R.FlatModule).Q L
  let F' := (flatInclusion R').localizedFunctor (weakEquivalences R'.FlatModule).Q L'
  exact ⟨F.asEquivalence.trans
    ((Φ.localizedFunctor L L').asEquivalence.trans F'.asEquivalence.symm)⟩

end Flat

section Toda

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C} {R : RingSpectrum S}
  {M : R.Mod} {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [HasPushouts V]
  (L : R.GeometricLevels M V) {a b c n m p : ℕ} {k l j : ℤ}

/-- `λ_x` is the left multiplication by `x` on homotopy groups: it takes `ι · y` to `x · y`. -/
theorem map_leftMultiplication {x : (S.trueHomotopy k).obj (R.forget.obj M)}
    (lam : R.LeftMultiplication M x) (h : k + l = j) (y : (S.trueHomotopy l).obj R.spectrum) :
    (S.trueHomotopy j).map (R.forget.map lam.hom)
        (R.act (R.free lam.n lam.m) h (R.freeClass lam.n lam.m lam.hk) y) = R.act M h x y := by
  rw [R.map_act, lam.map_freeClass]

/-- If `f·g` is nullhomotopic, then `⟨f⟩·⟨g⟩ = 0`. -/
theorem act_levelClass_eq_zero (hk : (a : ℤ) - n = k) (hl : (b : ℤ) - m = l)
    {f : L.sphere a ⟶ L.modLevel n} {g : L.sphere b ⟶ L.ringLevel m}
    (H : L.Nullhomotopy (L.product f g)) :
    R.act M rfl ((S.comparison k).app _ (L.levelClass hk f))
      ((S.comparison l).app _ (L.ringLevelClass hl g)) = 0 := by
  rw [L.comparison_levelClass_product hk hl]
  have h : L.levelClass (k := k + l) (by push_cast; omega) (L.product f g) = 0 := by
    rw [← H.coneIncl_comp, L.levelClass_coneIncl]
  exact (congrArg (fun x => _ • (S.comparison (k + l)).app _ x) h).trans (by simp)

/-- Proposition IV.2.9: up to sign, the class of the glued map lies in the Toda bracket. -/
theorem representative_mem_todaBracket (hk : (a : ℤ) - n = k) (hl : (b : ℤ) - m = l)
    (hj : (c : ℤ) - p = j) {f : L.sphere a ⟶ L.modLevel n} {g : L.sphere b ⟶ L.ringLevel m}
    {h : L.sphere c ⟶ L.ringLevel p} (H : L.Nullhomotopy (L.product f g))
    (H' : L.Nullhomotopy (L.ringProduct g h))
    (lam : R.LeftMultiplication M ((S.comparison k).app _ (L.levelClass hk f))) :
    ∃ s : ℤˣ, s • L.representative H H' hk hl hj ∈
      lam.todaBracket ((S.comparison l).app _ (L.ringLevelClass hl g))
        ((S.comparison j).app _ (L.ringLevelClass hj h)) := by
  obtain ⟨yt, h₁, h₂⟩ := L.exists_lift hk hl f g H.hom H.coneIncl_comp lam
  obtain ⟨s, hs⟩ := h₂ hj h H'.hom (L.glue H H') H'.coneIncl_comp
    (by rw [RingSpectrum.GeometricLevels.glue, Iso.hom_inv_id_assoc, pushout.inl_desc])
    (by rw [RingSpectrum.GeometricLevels.glue, Iso.hom_inv_id_assoc, pushout.inr_desc])
  exact ⟨s, yt, h₁, hs⟩

end Toda

section Example

open RationalSpectra

/-- The rational sphere spectrum `𝕊_ℚ = Hℚ`: its modules are the graded `ℚ`-vector spaces, all of
them flat, `F_n Sᵐ ∧ 𝕊_ℚ` is `ℚ` in degree `m - n`, and `π_* 𝕊_ℚ = ℚ` acts by scalars. -/
def ratSphere : RingSpectrum S where
  Mod := G
  forget := 𝟭 G
  IsFlat _ := True
  self := free 0 0
  unit := 𝟙 _
  act := act
  free n m := free n m
  freeClass n m _ h := freeOne n m h
  cone := coneFunctor
  coneIncl := coneIncl
  forgetCone _ := Iso.refl _
  forget_coneIncl _ := Category.comp_id _
  isFlat_free _ _ := trivial
  isFlat_of_iso _ _ := trivial
  isFlat_cone _ _ _ := trivial
  exists_flatResolution := ⟨𝟭 G, 𝟙 _, fun M => ⟨trivial, (inferInstance : IsIso (𝟙 M))⟩⟩
  freeZeroIso := Iso.refl _
  map_freeClass_zero := rfl
  map_act g _ _ _ h w y := actLin_natural g h w y
  act_one M _ w := actLin_one M w _ rfl
  connecting_act f _ _ _ h w y :=
    actLin_comm (P := coneFunctor.obj f) (Q := f.left)
      (fun k => (S.coneConnecting k f.hom).hom) h _ w y
  act_assoc M _ _ _ _ _ _ h₁ h₂ h₃ h₄ w y z := actLin_assoc M h₁ h₂ h₃ h₄ w y z
  homEquiv _ _ _ := Equiv.refl _
  homEquiv_comp _ _ _ _ _ _ := rfl
  map_homEquiv_fundamentalClass _ _ _ _ := rfl
  act_freeClass_bijective n m _ _ _ hk h := actLin_freeOne_bijective n m hk h

/-- The class `q ∈ π_0 𝕊_ℚ = ℚ`. -/
def scalar (q : ℚ) : freeSub 0 0 0 := ⟨q, fun h => absurd rfl h⟩

/-- The left multiplication `λ_q : 𝕊_ℚ → 𝕊_ℚ` by `q ∈ π_0 𝕊_ℚ`. -/
def leftMul (q : ℚ) : ratSphere.LeftMultiplication (M := ratSphere.self) (k := 0) (scalar q) where
  n := 0
  m := 0
  hk := by simp
  hom := fun _ => ModuleCat.ofHom (q • LinearMap.id)
  map_freeClass := by exact Subtype.ext (mul_one q)

/-- The product of `π_0 𝕊_ℚ = ℚ` is that of `ℚ`. -/
theorem act_scalar (q r : ℚ) :
    ratSphere.act ratSphere.self (add_zero (0 : ℤ)) (scalar q) (scalar r) = scalar (r * q) := by
  refine val_injective ((congrArg val (actLin_pos (free 0 0) (add_zero 0) _ _)).trans ?_)
  simp [tr]
  rfl

/-- `⟨2, 1, 0⟩` is empty, since `2 · 1 ≠ 0`. -/
theorem todaBracket_two_one_zero :
    (leftMul 2).todaBracket (l := 0) (j := 0) (scalar 1) (scalar 0) = ∅ :=
  DerivedCategoryWidening.todaBracket_eq_empty_of_act_ne_zero _ _ _ fun h =>
    two_ne_zero ((one_mul (2 : ℚ)).symm.trans (congrArg val ((act_scalar 2 1).symm.trans h)))

/-- `⟨0, 1, 1⟩` is empty, since `1 · 1 ≠ 0`. -/
theorem todaBracket_zero_one_one :
    (leftMul 0).todaBracket (l := 0) (j := 0) (scalar 1) (scalar 1) = ∅ :=
  DerivedCategoryWidening.todaBracket_eq_empty_of_act_ne_zero_right _ _ _ fun h =>
    one_ne_zero ((one_mul (1 : ℚ)).symm.trans (congrArg val ((act_scalar 1 1).symm.trans h)))

/-- `⟨2, 0, 0⟩` contains `0`. -/
theorem zero_mem_todaBracket_two_zero_zero :
    0 ∈ (leftMul 2).todaBracket (l := 0) (j := 0) 0 0 :=
  ⟨0, (map_zero _).trans (map_zero _).symm, (map_zero _).trans (map_zero _).symm⟩

/-- Dimensions: `ℕ` with its order, as a thin category (`x ⟶ y` iff `x ≤ y`). -/
def Dim : Type := ℕ

namespace Dim

/-- The dimension `n`. -/
def of (n : ℕ) : Dim := n

/-- The natural number of a dimension. -/
def val (x : Dim) : ℕ := x

@[simp] theorem val_of (n : ℕ) : (of n).val = n := rfl

instance : LinearOrder Dim := inferInstanceAs (LinearOrder ℕ)

instance : OrderBot Dim := inferInstanceAs (OrderBot ℕ)

/-- The map `x → y` for `x ≤ y`. -/
def hom {x y : Dim} (h : x.val ≤ y.val) : x ⟶ y := homOfLE h

theorem le {x y : Dim} (f : x ⟶ y) : x.val ≤ y.val := leOfHom f

/-- The sum `x + y`, as a monoidal structure on `Dim` (thin, so every law holds). -/
instance : MonoidalCategory Dim where
  tensorObj x y := of (x.val + y.val)
  whiskerLeft x _ _ f := hom (by simp only [val_of]; have := le f; omega)
  whiskerRight f y := hom (by simp only [val_of]; have := le f; omega)
  tensorHom f g := hom (by simp only [val_of]; have := le f; have := le g; omega)
  tensorUnit := of 0
  associator x y z := eqToIso (congrArg of (Nat.add_assoc x.val y.val z.val))
  leftUnitor x := eqToIso (Nat.zero_add x.val)
  rightUnitor x := eqToIso (Nat.add_zero x.val)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

end Dim

open Dim

/-- The element `1 ∈ π_0 𝕊_ℚ = ℚ` in degree `0`, and `0` in every other degree. -/
def unitClass (k : ℤ) : free 0 0 k :=
  (⟨if k = 0 then 1 else 0, fun h => if_neg (by simpa using h)⟩ : freeSub 0 0 k)

theorem unitClass_eq_zero {k : ℤ} (hk : k ≠ 0) : unitClass k = 0 :=
  val_injective (if_neg hk)

/-- The signed product law of the dimension levels: for degrees `k, l ≤ 0` the classes multiply, and
the sign is `+1` where they are nonzero. -/
theorem actLin_unitClass {n : ℕ} {k l e : ℤ} (h : k + l = e) (hk : k ≤ 0) (hl : l ≤ 0) :
    actLin (free 0 0) h (unitClass k) (unitClass l) = ((-1 : ℤˣ) ^ (n * l)) • unitClass e := by
  rcases hl.eq_or_lt with rfl | hl
  · obtain rfl : k = e := by omega
    rw [mul_zero, zpow_zero, one_smul]
    exact actLin_one _ _ _ rfl
  · rw [unitClass_eq_zero hl.ne, unitClass_eq_zero (show e ≠ 0 by omega), map_zero, smul_zero]

/-- A class over `ι · y` in the mapping cone of `λ_x`, `x` of degree `k < 0`: it may be taken to be
`0` when `y = 0`. -/
theorem exists_connecting_eq {k l : ℤ} (hk : k < 0)
    {x : (S.trueHomotopy k).obj (ratSphere.forget.obj ratSphere.self)}
    (lam : ratSphere.LeftMultiplication ratSphere.self x) :
    ∃ yt, lam.connecting (k + l) yt = ratSphere.act (ratSphere.free lam.n lam.m) rfl
      (ratSphere.freeClass lam.n lam.m lam.hk) (unitClass l) ∧ (l ≠ 0 → yt = 0) := by
  by_cases h : l = 0
  · obtain ⟨yt, hy⟩ := exists_coneConnecting_eq lam.hom (k + l)
      (ratSphere.act (ratSphere.free lam.n lam.m) rfl
        (ratSphere.freeClass lam.n lam.m lam.hk) (unitClass l))
      (val_injective (val_eq_zero _ (by simp; omega)))
    exact ⟨yt, hy, fun h' => absurd h h'⟩
  · exact ⟨0, (map_zero _).trans ((congrArg _ (unitClass_eq_zero h)).trans (map_zero _)).symm,
      fun _ => rfl⟩

/-- Geometric levels of `𝕊_ℚ` over the dimensions `(ℕ, ≤, +)`: `Sᵈ`, `Mₙ` and `Rₙ` are the
dimensions `d` and `n`, the cone `C(Sᵈ)` is `d + 1`, and the class of `Sᵈ → R_q` is `1 ∈ π_0 𝕊_ℚ` if
`d = q` and `0` if `d < q`. This is the dimension shadow of the levels of Construction IV.2.8, not a
category of based spaces. -/
def dimLevels : ratSphere.GeometricLevels (M := ratSphere.self) Dim where
  sphere d := of d
  cone d := of (d + 1)
  coneIncl d := hom (by simp)
  sphereMul _ _ := Iso.refl _
  modLevel q := of q
  ringLevel q := of q
  act _ _ := 𝟙 _
  mul _ _ := 𝟙 _
  gluedSphere a b c := iso_of_both_ways
    (pushout.desc (hom (show a + b + 1 + c ≤ 1 + (a + b + c) by omega))
      (hom (show a + (b + c + 1) ≤ 1 + (a + b + c) by omega))
      (Subsingleton.elim _ _))
    (hom (show 1 + (a + b + c) ≤ a + b + 1 + c by omega) ≫ pushout.inl _ _)
  levelClass {_ _ k} _ _ := unitClass k
  levelClass_coneIncl hk u := unitClass_eq_zero (by
    have := le u
    simp only [val_of] at this
    omega)
  ringLevelClass {_ _ k} _ _ := unitClass k
  ringLevelClass_coneIncl hk u := unitClass_eq_zero (by
    have := le u
    simp only [val_of] at this
    omega)
  comparison_levelClass_product hk hl f g := actLin_unitClass rfl
    (by have := le f; simp only [val_of] at this; omega)
    (by have := le g; simp only [val_of] at this; omega)
  comparison_ringLevelClass_ringProduct hl hj g h := actLin_unitClass rfl
    (by have := le g; simp only [val_of] at this; omega)
    (by have := le h; simp only [val_of] at this; omega)
  sphereMul_assoc _ _ _ := Subsingleton.elim _ _
  act_assoc _ _ _ := Subsingleton.elim _ _
  exists_lift {a b n m k l} hk hl f g H _ lam := by
    have hf := le f
    have hg := le g
    have hH := le H
    simp only [val_of] at hf hg hH
    by_cases hk₀ : k = 0
    · subst hk₀
      have (e : ℤ) : Subsingleton ((S.trueHomotopy e).obj (ratSphere.forget.obj lam.quotient)) :=
        subsingleton_cone lam.hom (bijective_of_val_eq_one lam.hk lam.hom
          (congrArg RationalSpectra.val lam.map_freeClass)) e
      obtain ⟨yt, h, -⟩ : ∃ yt, lam.connecting (0 + l) yt = ratSphere.act
        (ratSphere.free lam.n lam.m) rfl (ratSphere.freeClass lam.n lam.m lam.hk) (unitClass l) ∧
          yt = 0 :=
        ⟨0, (map_zero _).trans ((congrArg _ (unitClass_eq_zero (show l ≠ 0 by omega))).trans
          (map_zero _)).symm, rfl⟩
      exact ⟨yt, h, fun {c p j} hj h H' u _ _ _ => ⟨1, Subsingleton.elim _ _⟩⟩
    · obtain ⟨yt, h₁, h₂⟩ := exists_connecting_eq (l := l) (show k < 0 by omega) lam
      refine ⟨yt, h₁, fun {c p j} hj h H' u _ _ _ => ⟨1, ?_⟩⟩
      have hh := le h
      have hH' := le H'
      simp only [val_of] at hh hH'
      have e₁ : (1 : ℤˣ) • unitClass (1 + (k + l) + j) = 0 :=
        (one_smul _ _).trans (unitClass_eq_zero (by omega))
      refine (congrArg _ e₁).trans ((map_zero _).trans (Eq.symm ?_))
      by_cases hl₀ : l = 0
      · exact (congrArg _ (unitClass_eq_zero (show j ≠ 0 by omega))).trans (map_zero _)
      · rw [h₂ hl₀, map_zero]
        rfl

/-- The map `S⁰ → R₁` of degree `-1`, whose class is `0`. -/
abbrev zeroMap : dimLevels.sphere 0 ⟶ dimLevels.ringLevel 1 := hom (show 0 ≤ 1 by omega)

/-- A nullhomotopy of `1·0 : S⁰ → M₁`. -/
def leftNullhomotopy : dimLevels.Nullhomotopy
    (dimLevels.product (𝟙 _ : dimLevels.sphere 0 ⟶ dimLevels.modLevel 0) zeroMap) :=
  ⟨𝟙 _, Subsingleton.elim _ _⟩

/-- A nullhomotopy of `0·1 : S⁰ → R₁`. -/
def rightNullhomotopy : dimLevels.Nullhomotopy
    (dimLevels.ringProduct zeroMap (𝟙 _ : dimLevels.sphere 0 ⟶ dimLevels.ringLevel 0)) :=
  ⟨𝟙 _, Subsingleton.elim _ _⟩

/-- The two nullhomotopies glue to a map `S¹ → M₁` of class `1`, an element of `⟨1, 0, 1⟩`. -/
theorem representative_eq_one : dimLevels.representative leftNullhomotopy rightNullhomotopy
    (k := 0) (l := -1) (j := 0) rfl rfl rfl = unitClass 0 := rfl

/-- So the geometric representative need not be `0`. -/
theorem representative_ne_zero : dimLevels.representative leftNullhomotopy rightNullhomotopy
    (k := 0) (l := -1) (j := 0) rfl rfl rfl ≠ 0 := fun h =>
  one_ne_zero (α := ℚ) (congrArg RationalSpectra.val h)

end Example

end

end ComplementaryLemmas.DerivedModules
