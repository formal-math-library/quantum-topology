import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups.Settings
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Discrete.Basic

open CategoryTheory Limits Equiv SymmetricSpectrum InjectionMonoid

noncomputable section

attribute [local instance high] Rep.hV2 Finsupp.module Submodule.Quotient.module

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups

/-- The coefficients `n ↦ ℤ^(n) = ℤ` of `Hℤ`: `eilenbergMacLaneCoefficients` at the trivial
`M`-module `ℤ`.
See more: Schwede, Symmetric spectra, Example 8.10 (Eilenberg-Mac Lane spectra). -/
def hzCoeffs : CoefficientSystem.{0} :=
  eilenbergMacLaneCoefficients (Representation.trivial ℤ InjectionMonoid ℤ)

/-- Non-degeneracy: every integer lies in every level `ℤ^(n)` of `hzCoeffs`, and
`Σₙ` acts trivially on it. -/
theorem hzCoeffs_levels (n : ℕ) (a : ℤ) :
    ∃ x : hzCoeffs.levels.obj n,
      (x : filtration (Representation.trivial ℤ InjectionMonoid ℤ) n).1 = a ∧
        ∀ σ, hzCoeffs.act n σ x = x :=
  ⟨⟨a, fun _ _ => rfl⟩, rfl, fun _ => Subtype.ext rfl⟩

/-- ℤ-graded abelian groups. -/
abbrev Gr : Type 1 := Discrete ℤ ⥤ AddCommGrpCat.{0}

/-- `k ↦ 1 + k` on `Discrete ℤ`, inverse `k ↦ k - 1`. -/
def succEquiv : Discrete ℤ ≌ Discrete ℤ :=
  Discrete.equivalence ⟨fun k => 1 + k, fun k => k - 1, fun k => by simp, fun k => by simp⟩

/-- The shift equivalence of `Gr`: `(S¹ ∧ X)_k = X_{k-1}`, inverse `(ΩX)_k = X_{1+k}`. -/
def shiftEquiv : Gr ≌ Gr := succEquiv.congrLeft

/-- Transport along an equality of degrees. -/
def tr (X : Gr) {a b : ℤ} (h : a = b) : X.obj ⟨a⟩ ⟶ X.obj ⟨b⟩ := X.map (eqToHom (by rw [h]))

theorem map_eq_map (X : Gr) {a b : Discrete ℤ} (g g' : a ⟶ b) : X.map g = X.map g' :=
  congrArg X.map (Subsingleton.elim _ _)

/-- `ker a × coker b`. -/
def kc {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (a.hom.ker × (D ⧸ b.hom.range))

/-- The map `ker a × coker b → ker a' × coker b'` of compatible squares. -/
def kcMap {A B C D A' B' C' D' : AddCommGrpCat.{0}} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : kc a b ⟶ kc a' b' :=
  AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    ((p.hom.comp a.hom.ker.subtype).codRestrict a'.hom.ker fun x => by
      change a' (p x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply, x.2, map_zero])
    (QuotientAddGroup.map _ _ s.hom fun _ ⟨x, hx⟩ =>
      ⟨r x, by rw [← hx, ← ConcreteCategory.comp_apply, ← hr, ConcreteCategory.comp_apply]⟩))

/-- The homotopy fibre `F(f)_k = ker f_k × coker f_{1+k}`. -/
def fib (f : Arrow Gr) : Gr :=
  Discrete.functor fun k => kc (f.hom.app ⟨k⟩) (f.hom.app ⟨1 + k⟩)

/-- The homotopy fibre on arrows. -/
def fibFunctor : Arrow Gr ⥤ Gr where
  obj := fib
  map φ := Discrete.natTrans fun k => kcMap (φ.left.app k) (φ.right.app k)
    (φ.left.app ⟨1 + k.as⟩) (φ.right.app ⟨1 + k.as⟩)
    (NatTrans.congr_app (Arrow.w φ) k).symm (NatTrans.congr_app (Arrow.w φ) _).symm
  map_id _ := by
    ext k ⟨_, y⟩
    induction y using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := by
    ext k ⟨_, y⟩
    induction y using QuotientAddGroup.induction_on
    rfl

/-- `coker a × ker b`. -/
def ck {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of ((B ⧸ a.hom.range) × b.hom.ker)

/-- The map `coker a × ker b → coker a' × ker b'` of compatible squares. -/
def ckMap {A B C D A' B' C' D' : AddCommGrpCat.{0}} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : ck a b ⟶ ck a' b' :=
  AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    (QuotientAddGroup.map _ _ q.hom fun _ ⟨x, hx⟩ =>
      ⟨p x, by rw [← hx, ← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply]⟩)
    ((r.hom.comp b.hom.ker.subtype).codRestrict b'.hom.ker fun x => by
      change b' (r x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← hr, ConcreteCategory.comp_apply, x.2, map_zero]))

/-- The mapping cone `C(f)_k = coker f_k × ker f_{k-1}`. -/
def cone (f : Arrow Gr) : Gr :=
  Discrete.functor fun k => ck (f.hom.app ⟨k⟩) (f.hom.app ⟨k - 1⟩)

/-- The mapping cone on arrows. -/
def coneFunctor : Arrow Gr ⥤ Gr where
  obj := cone
  map φ := Discrete.natTrans fun k => ckMap (φ.left.app k) (φ.right.app k)
    (φ.left.app ⟨k.as - 1⟩) (φ.right.app ⟨k.as - 1⟩)
    (NatTrans.congr_app (Arrow.w φ) k).symm (NatTrans.congr_app (Arrow.w φ) _).symm
  map_id _ := by
    ext k ⟨y, _⟩
    induction y using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := by
    ext k ⟨y, _⟩
    induction y using QuotientAddGroup.induction_on
    rfl

/-- `S¹ ∧ −`: `(S¹ ∧ X)_k = X_{k-1}`. -/
abbrev susp : Gr ⥤ Gr := shiftEquiv.functor

/-- `Ω`: `(ΩX)_k = X_{1+k}`. -/
abbrev loop : Gr ⥤ Gr := shiftEquiv.inverse

/-- `π_k X = X_k`. -/
abbrev naive (k : ℤ) : Gr ⥤ AddCommGrpCat.{0} := (evaluation _ _).obj ⟨k⟩

/-- The morphism `a ⟶ b` of `Discrete ℤ` for `a = b`. -/
def dh {a b : Discrete ℤ} (h : a.as = b.as) : a ⟶ b := eqToHom (Discrete.ext h)

/-- The inclusion `D → coker b → ker a × coker b`. -/
def kcIncl {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : D ⟶ kc a b :=
  AddCommGrpCat.ofHom ((AddMonoidHom.inr _ _).comp (QuotientAddGroup.mk' _))

/-- The projection `ker a × coker b → A`. -/
def kcProj {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : kc a b ⟶ A :=
  AddCommGrpCat.ofHom (a.hom.ker.subtype.comp (AddMonoidHom.fst _ _))

/-- The inclusion `B → coker a → coker a × ker b`. -/
def ckIncl {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : B ⟶ ck a b :=
  AddCommGrpCat.ofHom ((AddMonoidHom.inl _ _).comp (QuotientAddGroup.mk' _))

/-- The projection `coker a × ker b → C`. -/
def ckProj {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : ck a b ⟶ C :=
  AddCommGrpCat.ofHom (b.hom.ker.subtype.comp (AddMonoidHom.snd _ _))

/-- The inclusion `i : ΩY → F(f)`, `y ↦ (0, [y])`. -/
def fiberIncl : Arrow.rightFunc ⋙ loop ⟶ fibFunctor where
  app f := Discrete.natTrans fun k => kcIncl (f.hom.app k) (f.hom.app ⟨1 + k.as⟩)
  naturality _ _ _ := by
    ext k y
    exact Prod.ext (Subtype.ext (map_zero _).symm) rfl

/-- The projection `p : F(f) → X`, `(x, c) ↦ x`. -/
def fiberProj : fibFunctor ⟶ Arrow.leftFunc where
  app f := Discrete.natTrans fun k => kcProj (f.hom.app k) (f.hom.app ⟨1 + k.as⟩)
  naturality _ _ _ := by
    ext k y
    rfl

/-- The inclusion `Y → C(f)`, `y ↦ ([y], 0)`. -/
def coneIncl : Arrow.rightFunc ⟶ coneFunctor where
  app f := Discrete.natTrans fun k => ckIncl (f.hom.app k) (f.hom.app ⟨k.as - 1⟩)
  naturality _ _ _ := by
    ext k y
    exact Prod.ext rfl (Subtype.ext (map_zero _).symm)

/-- The projection `C(f) → S¹ ∧ X`, `(c, x) ↦ x`. -/
def coneProj : coneFunctor ⟶ Arrow.leftFunc ⋙ susp where
  app f := Discrete.natTrans fun k => ckProj (f.hom.app k) (f.hom.app ⟨k.as - 1⟩)
  naturality _ _ _ := by
    ext k y
    rfl

/-- Transport of kernels along a morphism of degrees. -/
def kerTr {X Y : Gr} (f : X ⟶ Y) {a b : Discrete ℤ} (g : a ⟶ b) :
    (f.app a).hom.ker →+ (f.app b).hom.ker :=
  ((X.map g).hom.comp (f.app a).hom.ker.subtype).codRestrict _ fun x => by
    change f.app b (X.map g x.1) = 0
    rw [← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply, x.2, map_zero]

theorem kerTr_kerTr {X Y : Gr} (f : X ⟶ Y) {a b : Discrete ℤ} (g : a ⟶ b) (g' : b ⟶ a)
    (x : (f.app a).hom.ker) : kerTr f g' (kerTr f g x) = x := by
  refine Subtype.ext ?_
  change X.map g' (X.map g x.1) = x.1
  rw [← ConcreteCategory.comp_apply, ← X.map_comp, map_eq_map X _ (𝟙 _), X.map_id]
  rfl

/-- `F(f)_k → (Ω C(f))_k`, `(x, c) ↦ (-c, x)`. -/
def fiberToLoopConeApp (f : Arrow Gr) (k : Discrete ℤ) :
    kc (f.hom.app k) (f.hom.app ⟨1 + k.as⟩) ⟶
      ck (f.hom.app ⟨1 + k.as⟩) (f.hom.app ⟨1 + k.as - 1⟩) :=
  AddCommGrpCat.ofHom (AddMonoidHom.prod ((-AddMonoidHom.id _).comp (AddMonoidHom.snd _ _))
    ((kerTr f.hom (dh (by simp))).comp (AddMonoidHom.fst _ _)))

/-- The inverse of `fiberToLoopConeApp`, `(c, x) ↦ (x, -c)`. -/
def fiberToLoopConeInv (f : Arrow Gr) (k : Discrete ℤ) :
    ck (f.hom.app ⟨1 + k.as⟩) (f.hom.app ⟨1 + k.as - 1⟩) ⟶
      kc (f.hom.app k) (f.hom.app ⟨1 + k.as⟩) :=
  AddCommGrpCat.ofHom (AddMonoidHom.prod ((kerTr f.hom (dh (by simp))).comp (AddMonoidHom.snd _ _))
    ((-AddMonoidHom.id _).comp (AddMonoidHom.fst _ _)))

/-- The comparison `F(f) → Ω C(f)`. -/
def fiberToLoopCone : fibFunctor ⟶ coneFunctor ⋙ loop where
  app f := Discrete.natTrans fun k => fiberToLoopConeApp f k
  naturality f g φ := by
    ext k ⟨x, c⟩
    induction c using QuotientAddGroup.induction_on
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change QuotientAddGroup.mk (-_) = QuotientAddGroup.mk (φ.right.app _ (-_))
      rw [map_neg]
    · exact (NatTrans.naturality_apply φ.left _ x.1).symm

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂ {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D) (w : ∀ x, b (a x) = 0)
    (h : ∀ y, b y = 0 → ∃ x, a x = y) : (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃)
    (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact) (h₂ : (ComposableArrows.mk₂ b c).Exact)
    (h₃ : (ComposableArrows.mk₂ c d).Exact) : (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

/-- The part of `ℤ` in degree `j` of `F_m Sⁿ`: all of `ℤ` if `j = n - m`, else `0`. -/
def freeSub (m n : ℕ) (j : ℤ) : AddSubgroup ℤ where
  carrier := {z | j ≠ (n : ℤ) - m → z = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

/-- The free spectrum `F_m Sⁿ`: `ℤ` in degree `n - m`, `0` elsewhere. -/
def free (m n : ℕ) : Gr := Discrete.functor fun j => AddCommGrpCat.of (freeSub m n j)

/-- The generator of `(F_m Sⁿ)_{n-m} = ℤ`. -/
def freeGen (m n : ℕ) : freeSub m n ((n : ℤ) - m) := ⟨1, fun h => absurd rfl h⟩

/-- The map `F_m Sⁿ → X` classifying `x ∈ X_{n-m}`. -/
def freeMap (m n : ℕ) (X : Gr) (x : X.obj ⟨(n : ℤ) - m⟩) : free m n ⟶ X :=
  Discrete.natTrans fun j => AddCommGrpCat.ofHom
    { toFun := fun g => if h : j.as = (n : ℤ) - m then (g : ℤ) • X.map (dh h.symm) x else 0
      map_zero' := by split_ifs <;> simp
      map_add' := fun g g' => by split_ifs <;> simp [add_smul] }

/-- The graded model of the homotopy setting (see the module doc). -/
def gradedSetting : HomotopySetting.{0} Gr where
  naive := naive
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f h := by
    have : ∀ k, IsIso (f.app k) := fun k => h k.as
    exact (NatIso.isIso_of_isIso_app f : IsIso f)
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := (inferInstance : IsIso (𝟙 X))
  stableEquivalence_Q _ hf := hf
  isIso_naive k _ _ f hf _ _ := by
    have : IsIso f := hf
    exact (inferInstance : IsIso ((naive k).map f))
  susp := susp
  loop := loop
  adj := shiftEquiv.toAdjunction
  stableEquivalence_susp f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (susp.map f))
  stableEquivalence_loop f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (loop.map f))
  stableEquivalence_unit X := (inferInstance : IsIso (shiftEquiv.unit.app X))
  isOmegaSpectrum_loop _ := trivial
  naiveSusp k :=
    { app := fun X => X.map (dh (show k = 1 + k - 1 by omega))
      naturality := fun _ _ f => (f.naturality _).symm }
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app k X := by
    simp [shiftEquiv]
    exact map_eq_map X _ _
  free := free
  freeClass m n X f := f.app ⟨(n : ℤ) - m⟩ (freeGen m n)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective m n X _ x := ⟨freeMap m n X x, by
    change (if h : (n : ℤ) - m = (n : ℤ) - m then ((1 : ℤ)) • X.map (dh h.symm) x else 0) = x
    rw [dif_pos rfl, one_smul, dh, eqToHom_refl, X.map_id]
    rfl⟩
  sphere := free 0 0
  sphereIso := Iso.refl _
  fiber := fibFunctor
  fiberIncl := fiberIncl
  fiberProj := fiberProj
  exact_naive_fiber k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _ (fun x => x.1.2) (fun y hy => ⟨(⟨y, hy⟩, 0), rfl⟩)
    · exact exact_mk₂ _ _
        (fun x => Prod.ext rfl ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩))
        (fun _ hy => (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.snd hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.2
        exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)
  stableEquivalence_fiber_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (fibFunctor.map φ))
  isOmegaSpectrum_fiber _ _ := trivial
  cone := coneFunctor
  coneIncl := coneIncl
  coneProj := coneProj
  exact_naive_cone k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _
        (fun x => Prod.ext ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩) rfl)
        (fun _ hy => (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.fst hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.1
        exact ⟨y, Prod.ext hy (Subtype.ext hz.symm)⟩)
    · exact exact_mk₂ _ _ (fun x => x.2.2) (fun y hy => ⟨(0, ⟨y, hy⟩), rfl⟩)
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (coneFunctor.map φ))
  fiberToLoopCone := fiberToLoopCone
  stableEquivalence_fiberToLoopCone f := by
    have : ∀ k, IsIso ((fiberToLoopCone.app f).app k) := fun k =>
      ⟨fiberToLoopConeInv f k, by
        ext ⟨x, c⟩
        exact Prod.ext (kerTr_kerTr _ _ _ x) (neg_neg c), by
        ext ⟨c, x⟩
        exact Prod.ext (neg_neg c) (kerTr_kerTr _ _ _ x)⟩
    exact (NatIso.isIso_of_isIso_app (fiberToLoopCone.app f) : IsIso _)
  map_fiberIncl_comp_fiberToLoopCone k f := by
    ext y
    exact Prod.ext rfl (Subtype.ext ((map_zero _).trans neg_zero.symm))
  map_fiberToLoopCone_comp_loop_map_coneProj k f := by
    ext x
    change (f.left.map (dh (show k = 1 + k - 1 by omega))) x.1.1 =
      (shiftEquiv.unit.app f.left).app ⟨k⟩ x.1.1
    simp [shiftEquiv]
    rw [map_eq_map f.left (succEquiv.unit.app _) (dh (show k = 1 + k - 1 by omega))]
    rfl

/-- `π_{k+n} Xₙ` inside `X_k`: all of `X_k` for `k + n ≥ 2`, `0` below. -/
def lvl (k : ℤ) (n : ℕ) (G : AddCommGrpCat.{0}) : AddSubgroup G where
  carrier := {x | k + n < 2 → x = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

theorem lvl_mono (k : ℤ) {n m : ℕ} (h : n ≤ m) (G : AddCommGrpCat.{0}) : lvl k n G ≤ lvl k m G :=
  fun _ hx hn => hx (by omega)

/-- The groups `n ↦ π_{k+n} Xₙ` with the stabilisations (inclusions). -/
def lvlFun (k : ℤ) (G : AddCommGrpCat.{0}) : ℕ ⥤ AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (lvl k n G)
  map h := AddCommGrpCat.ofHom (AddSubgroup.inclusion (lvl_mono k (leOfHom h) G))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `γ ∈ Σₙ` acts on `π_{k+n} Xₙ` by `sgn(γ)`. -/
def lvlAct (k : ℤ) (G : AddCommGrpCat.{0}) (n : ℕ) :
    Representation ℤ (Perm (Fin n)) ((lvlFun k G).obj n) where
  toFun σ := ((Perm.sign σ : ℤˣ) : ℤ) • LinearMap.id
  map_one' := by ext; simp [← Module.End.one_eq_id]
  map_mul' σ τ := by ext; simp [mul_smul, ← Module.End.one_eq_id]

/-- `π^k X` of the graded model: `X_k` from level `2 - k` on, `γ_* = sgn(γ)`. -/
def levelHomotopy (k : ℤ) (G : AddCommGrpCat.{0}) : LevelHomotopy.{0} where
  levels := lvlFun k G
  act := lvlAct k G
  act_map {n} _ _ σ γ _ x := Subtype.ext (by
    change ((Perm.sign γ : ℤˣ) : ℤ) • (show lvl k n G from x).1 =
      ((Perm.sign γ * Perm.sign σ : ℤˣ) : ℤ) •
        (((Perm.sign σ : ℤˣ) : ℤ) • (show lvl k n G from x).1)
    rw [smul_smul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one])

/-- `f_*` on `π^k`. -/
def levelMap (k : ℤ) {G H : AddCommGrpCat.{0}} (f : G ⟶ H) : lvlFun k G ⟶ lvlFun k H where
  app n := AddCommGrpCat.ofHom (((f.hom).comp (lvl k n G).subtype).codRestrict (lvl k n H)
    fun x h => by
      change f x.1 = 0
      rw [x.2 h, map_zero])
  naturality _ _ _ := rfl

/-- The index `(2 - k).toNat`, from which `π_{k+n} Xₙ = X_k`. -/
def bound (k : ℤ) : ℕ := (2 - k).toNat

theorem bound_spec (k : ℤ) : ¬ k + (bound k : ℤ) < 2 := by
  have := Int.self_le_toNat (2 - k)
  unfold bound
  omega

/-- The cocone `π_{k+n} Xₙ ⊆ X_k`. -/
def lvlCocone (k : ℤ) (G : AddCommGrpCat.{0}) : Cocone (lvlFun k G) where
  pt := G
  ι :=
    { app n := AddCommGrpCat.ofHom (lvl k n G).subtype
      naturality _ _ _ := rfl }

/-- `x ∈ X_k` in level `2 - k`. -/
def toBound (k : ℤ) (G : AddCommGrpCat.{0}) : G →+ lvl k (bound k) G :=
  (AddMonoidHom.id G).codRestrict _ fun _ h => absurd h (bound_spec k)

/-- `X_k = colim_n π_{k+n} Xₙ`. -/
def lvlIsColimit (k : ℤ) (G : AddCommGrpCat.{0}) : IsColimit (lvlCocone k G) where
  desc s := AddCommGrpCat.ofHom ((s.ι.app (bound k)).hom.comp (toBound k G))
  fac s n := by
    ext x
    obtain ⟨x, hx⟩ := x
    change s.ι.app (bound k) (toBound k G x) = s.ι.app n ⟨x, hx⟩
    by_cases h : k + (n : ℤ) < 2
    · obtain rfl := hx h
      have e1 : toBound k G 0 = 0 := map_zero _
      rw [e1]
      exact (AddMonoidHom.map_zero _).trans (AddMonoidHom.map_zero _).symm
    · rw [← s.w (homOfLE (Nat.le_add_right n (bound k))),
        ← s.w (homOfLE (Nat.le_add_left (bound k) n))]
      rfl
  uniq s m hm := by
    ext x
    rw [← hm (bound k)]
    rfl

/-- `colim_n π_{k+n} Xₙ ≅ X_k`. -/
def lvlIso (k : ℤ) (G : AddCommGrpCat.{0}) : colimit (lvlFun k G) ≅ G :=
  colimit.isoColimitCocone ⟨_, lvlIsColimit k G⟩

/-- The trivial `M`-action on `π̂_k` of the graded model satisfies Schwede's formula. -/
def levelAction (k : ℤ) (G : AddCommGrpCat.{0}) : (levelHomotopy k G).NaiveAction where
  ρ := Representation.trivial ℤ _ _
  ρ_ι f n m h γ _ x := by
    change colimit.ι (lvlFun k G) n x = colimit.ι (lvlFun k G) m
      (((Perm.sign γ : ℤˣ) : ℤ) • (((Perm.sign γ : ℤˣ) : ℤ) • (lvlFun k G).map (homOfLE h) x))
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    exact (colimit.w_apply (lvlFun k G) (homOfLE h) x).symm

/-- The level homotopy groups of the graded model `Gr` of `Hℤ`-module spectra: `π_{k+n} Xₙ = X_k`
for `k + n ≥ 2`, identity stabilisations, `γ_* = sgn(γ)`, `M` acting trivially on `π̂_k X = X_k`.
See more: Schwede, Symmetric spectra, Construction 8.2. -/
def gradedLevelSetting : LevelSetting gradedSetting where
  homotopy k X := levelHomotopy k (X.obj ⟨k⟩)
  homotopyMap k _ _ f := levelMap k (f.app ⟨k⟩)
  homotopyMap_act k X Y f n γ x := Subtype.ext (by
    change f.app ⟨k⟩ (((Perm.sign γ : ℤˣ) : ℤ) • x.1) = ((Perm.sign γ : ℤˣ) : ℤ) • f.app ⟨k⟩ x.1
    exact map_zsmul _ _ _)
  homotopyMap_id _ _ := rfl
  homotopyMap_comp _ _ _ _ _ _ := rfl
  subsingleton k X n h := ⟨fun a b => Subtype.ext ((a.2 h).trans (b.2 h).symm)⟩
  action k X := levelAction k (X.obj ⟨k⟩)
  naiveIso k X := lvlIso k (X.obj ⟨k⟩)
  naiveIso_naturality k X Y f := by
    refine colimit.hom_ext fun n => ?_
    change colimit.ι (lvlFun k (X.obj ⟨k⟩)) n ≫ colimMap (levelMap k (f.app ⟨k⟩)) ≫
        (lvlIso k (Y.obj ⟨k⟩)).hom =
      colimit.ι (lvlFun k (X.obj ⟨k⟩)) n ≫ (lvlIso k (X.obj ⟨k⟩)).hom ≫ f.app ⟨k⟩
    rw [ι_colimMap_assoc, lvlIso, lvlIso]
    erw [colimit.isoColimitCocone_ι_hom, colimit.isoColimitCocone_ι_hom_assoc]
    rfl

/-- Non-degeneracy: in the graded model, `π̂_k X = X_k` and every `x ∈ X_k` is the class of
`x ∈ π_{k+n} Xₙ` for `k + n ≥ 2`. -/
theorem gradedLevelSetting_naiveIso (k : ℤ) (X : Gr) (n : ℕ) (h : ¬ k + (n : ℤ) < 2)
    (x : X.obj ⟨k⟩) :
    (gradedLevelSetting.naiveIso k X).hom
      (colimit.ι (gradedLevelSetting.homotopy k X).levels n ⟨x, fun h' => absurd h' h⟩) = x := by
  change (lvlIso k (X.obj ⟨k⟩)).hom (colimit.ι (lvlFun k (X.obj ⟨k⟩)) n _) = x
  exact ConcreteCategory.congr_hom (colimit.isoColimitCocone_ι_hom
    (⟨_, lvlIsColimit k (X.obj ⟨k⟩)⟩ : ColimitCocone _) n) _

/-- `G ↦ G^c`, the smash with the based set `{1, …, c}₊`. -/
def powFun (c : ℕ) : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj G := AddCommGrpCat.of (Fin c → G)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.pi fun i => f.hom.comp (Pi.evalAddMonoidHom _ i))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `L ∧ X` for `L = {1, …, c}₊`, in the graded model. -/
def wedgeSmash (c : ℕ) (X : Gr) : Gr := X ⋙ powFun c

/-- The graded model carries no `TruncationSetting`: its level groups are constant from level
`2 - k` on, so keeping level `0` of `π^2` and killing level `1` forces `X_2 = 0` (here for
`X = F_0 S²`). A truncation needs a carrier with arbitrary level groups. -/
theorem isEmpty_truncationSetting : IsEmpty (TruncationSetting gradedLevelSetting) := ⟨fun T => by
  let X : Gr := free 0 2
  have hs : Subsingleton (((T.truncate 0).obj X).obj ⟨2⟩) := by
    have h2 := T.subsingleton_homotopy 0 1 (by omega) 2 X
    exact ⟨fun u v => congrArg (fun z => (show lvl 2 1 _ from z).1)
      (@Subsingleton.elim _ h2 ⟨u, fun h => absurd h (by omega)⟩ ⟨v, fun h => absurd h (by omega)⟩)⟩
  have := T.isIso_homotopyMap 0 0 le_rfl 2 X
  have inj := (ConcreteCategory.bijective_of_isIso
    ((gradedLevelSetting.homotopyMap 2 ((T.toTruncate 0).app X)).app 0)).1
  let e : X.obj ⟨2⟩ := ⟨1, fun h => (h (by dsimp only; omega)).elim⟩
  let a : (lvlFun 2 (X.obj ⟨2⟩)).obj 0 := ⟨e, fun h => absurd h (by omega)⟩
  have h0 := @inj a 0 (Subtype.ext (Subsingleton.elim _ _))
  exact one_ne_zero (congrArg (fun z => ((show lvl 2 0 _ from z).1 : freeSub 0 2 2).1) h0)⟩

/-- The graded model carries no `EilenbergMacLaneSetting`: its stabilisations `π_{n+2} → π_{m+2}`
are bijective, so `π_{n+2}(A_{n+2} ⊗ ℤ̃[S^{n+2}]) ≅ A_{n+2}` fails for `A = (0, 0, 0, ℤ, ℤ, …)`
(here `A₂ = 0`, `A₃ = ℤ`). `HW` needs a carrier with arbitrary level groups. -/
theorem isEmpty_eilenbergMacLaneSetting :
    IsEmpty (EilenbergMacLaneSetting gradedLevelSetting) := ⟨fun E => by
  let A : CoefficientSystem.{0} :=
    { levels := lvlFun (-1) (AddCommGrpCat.of ℤ)
      act _ := Representation.trivial ℤ _ _
      act_map _ _ _ _ _ := rfl }
  let one : A.levels.obj (1 + 2) := ⟨(1 : ℤ), fun h => absurd h (by omega)⟩
  let y := (E.homotopyIso A 1).inv one
  let y' : (gradedLevelSetting.homotopy 0 (E.linearize A)).levels.obj (0 + 2) :=
    ⟨(show lvl 0 (1 + 2) _ from y).1, fun h => absurd h (by omega)⟩
  have h := ConcreteCategory.congr_hom (E.homotopyIso_map A (Nat.zero_le 1)) y'
  have hmap : (gradedLevelSetting.homotopy 0 (E.linearize A)).levels.map
      (homOfLE (Nat.add_le_add_right (Nat.zero_le 1) 2)) y' = y := Subtype.ext rfl
  have h0 : (E.homotopyIso A 0).hom y' = 0 :=
    Subtype.ext (((E.homotopyIso A 0).hom y').2 (by omega))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hmap, Iso.inv_hom_id_apply, h0,
    map_zero] at h
  exact one_ne_zero (congrArg (fun z => (show lvl (-1) (1 + 2) _ from z).1) h)⟩

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups
