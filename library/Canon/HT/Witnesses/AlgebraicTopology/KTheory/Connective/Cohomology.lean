import Canon.AlgebraicTopology.KTheory.Connective.Cohomology
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Data.ZMod.Basic

open CategoryTheory Limits SymmetricSpectrum

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.KTheory.Connective.Cohomology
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

/-- The identity of `Gr` is a localization at the isomorphisms, the stable equivalences of the
graded model. -/
instance : (𝟭 Gr).IsLocalization gradedSetting.stableEquivalence :=
  inferInstanceAs ((𝟭 Gr).IsLocalization (MorphismProperty.isomorphisms Gr))

/-- In the graded model the true homotopy group `π_k Y` is `Y_k`: one vanishes iff the other
does (the lifting iso `𝟭 ⋙ π_k ≅ π_k`, with `Q = 𝟭`). -/
theorem isZero_trueHomotopyLift_iff (k : ℤ) (Y : Gr) :
    IsZero ((gradedSetting.trueHomotopyLift (𝟭 Gr) k).obj Y) ↔ IsZero (Y.obj ⟨k⟩) :=
  Iso.isZero_iff ((Localization.Lifting.iso (𝟭 Gr) gradedSetting.stableEquivalence
    (gradedSetting.trueHomotopy k) (gradedSetting.trueHomotopyLift (𝟭 Gr) k)).app Y)

/-- In an `(n-1)`-connected graded group, every element of degree `k < n` vanishes. -/
theorem eq_zero_of_isConnectedBelow {n : ℤ} {Y : Gr}
    (hY : gradedSetting.IsConnectedBelow (𝟭 Gr) n Y) (k : ℤ) (hk : k < n) (y : Y.obj ⟨k⟩) :
    y = 0 := by
  have hZ := (isZero_trueHomotopyLift_iff k Y).1 (hY k hk)
  simpa using ConcreteCategory.congr_hom (hZ.eq_of_src (𝟙 _) 0) y

/-- The part of `X_k` in the `(n-1)`-connected cover: all of it for `k ≥ n`, `0` for `k < n`. -/
def truncSub (n : ℤ) (X : Gr) (k : Discrete ℤ) : AddSubgroup (X.obj k) where
  carrier := {x | k.as < n → x = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

/-- The `(n-1)`-connected cover `X⟨n⟩` of a graded group: `X` in degrees `≥ n`, `0` below. -/
def truncObj (n : ℤ) (X : Gr) : Gr := Discrete.functor fun k => AddCommGrpCat.of (truncSub n X ⟨k⟩)

/-- The inclusion `X⟨n⟩ → X`. -/
def truncIncl (n : ℤ) (X : Gr) : truncObj n X ⟶ X :=
  Discrete.natTrans fun k => AddCommGrpCat.ofHom (truncSub n X k).subtype

/-- The `(n-1)`-connected cover `X⟨n⟩ → X` of any graded group in the graded model: it kills
`π_k` for `k < n` and is the identity on `π_k` for `k ≥ n`; maps from `(n-1)`-connected `Y` lift
uniquely since `Y_k = 0` for `k < n`. -/
def truncCover (n : ℤ) (X : Gr) : gradedSetting.ConnectedCover (𝟭 Gr) n X where
  cover := truncObj n X
  toSelf := truncIncl n X
  isConnectiveCover := by
    refine ⟨fun k hk => (isZero_trueHomotopyLift_iff k _).2 ?_, fun Y hY => ?_⟩
    · refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun x y => Subtype.ext ?_⟩
      exact (x.2 hk).trans (y.2 hk).symm
    refine ⟨fun g g' hgg' => ?_, fun g => ?_⟩
    · ext k y
      exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app hgg' k) y)
    · refine ⟨Discrete.natTrans fun k => AddCommGrpCat.ofHom ((g.app k).hom.codRestrict
        (truncSub n X k) fun y hk => ?_), ?_⟩
      · change g.app k y = 0
        rw [eq_zero_of_isConnectedBelow hY k.as hk y, map_zero]
      · ext k y
        rfl

/-- The order of `π_k ko`: `ℤ` (order `0`) for `k ≡ 0, 4 (mod 8)`, `ℤ/2` for `k ≡ 1, 2`, else `0`
(Bott periodicity), and `0` for `k < 0`. -/
def koOrder (k : ℤ) : ℕ :=
  if k < 0 then 1 else if k % 8 = 0 ∨ k % 8 = 4 then 0 else if k % 8 = 1 ∨ k % 8 = 2 then 2 else 1

/-- The graded group `π_* ko = ℤ, ℤ/2, ℤ/2, 0, ℤ, 0, 0, 0, ℤ, …`. -/
def koGr : Gr := Discrete.functor fun k => AddCommGrpCat.of (ZMod (koOrder k))

/-- `bo = ko⟨1⟩ → ko` in the graded model: the `0`-connected cover of `π_* ko`, `ℤ/2, ℤ/2, 0, ℤ, …`
from degree `1` on (Bruner–Rognes, Example 2.31, read on homotopy groups). -/
def boCover : gradedSetting.ConnectedCover (𝟭 Gr) 1 koGr := truncCover 1 koGr

/-- Non-degeneracy: `π₁ bo = ℤ/2` is nonzero. -/
theorem boCover_pi_one_ne_zero : ∃ x : boCover.cover.obj ⟨1⟩, x ≠ 0 :=
  ⟨⟨(1 : ZMod 2), fun h => absurd h (by decide)⟩, fun h =>
    (show (1 : ZMod 2) ≠ 0 by decide) (congrArg Subtype.val h)⟩

/-- Non-degeneracy: `bo → ko` is not an isomorphism (it kills `π₀ ko = ℤ`). -/
theorem not_isIso_boCover_toSelf : ¬ IsIso boCover.toSelf := fun _ => by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.inv_hom_id boCover.toSelf) ⟨0⟩) (1 : ZMod 0)
  have h0 : ((inv boCover.toSelf).app ⟨0⟩ (1 : ZMod 0)).1 = 0 :=
    ((inv boCover.toSelf).app ⟨0⟩ (1 : ZMod 0)).2 (by decide)
  exact one_ne_zero (α := ℤ) (h.symm.trans h0)

end HT.Witnesses.AlgebraicTopology.KTheory.Connective.Cohomology
