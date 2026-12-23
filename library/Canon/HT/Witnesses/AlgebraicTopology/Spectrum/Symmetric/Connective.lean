import Canon.AlgebraicTopology.Spectrum.Symmetric.Connective
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Discrete.Basic

open CategoryTheory Limits SymmetricSpectrum

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Connective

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

/-- `τ≥0 X` in degree `k`: all of `X_k` for `k ≥ 0`, `0` for `k < 0`. -/
def coverSub (X : Gr) (k : Discrete ℤ) : AddSubgroup (X.obj k) where
  carrier := {x | k.as < 0 → x = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

/-- The connective cover `τ≥0 X` of a graded group: `X` in degrees `≥ 0`, `0` below. -/
def coverObj (X : Gr) : Gr := Discrete.functor fun k => AddCommGrpCat.of (coverSub X ⟨k⟩)

/-- `τ≥0` on morphisms. -/
def coverMap {X Y : Gr} (f : X ⟶ Y) : coverObj X ⟶ coverObj Y :=
  Discrete.natTrans fun k => AddCommGrpCat.ofHom
    (((f.app k).hom.comp (coverSub X k).subtype).codRestrict (coverSub Y k) fun x h => by
      change f.app k x.1 = 0
      rw [x.2 h, map_zero])

/-- The functor `τ≥0`. -/
def cover : Gr ⥤ Gr where
  obj := coverObj
  map := coverMap

/-- The inclusion `τ≥0 X → X`. -/
def coverIncl : cover ⟶ 𝟭 Gr where
  app X := Discrete.natTrans fun k => AddCommGrpCat.ofHom (coverSub X k).subtype

/-- The connective cover in the graded model: the category `A` is the graded groups themselves,
`U` the identity, and `τ≥0 X → X` the inclusion of the degrees `≥ 0`. It kills `π_k` for `k < 0`
and is the identity on `π_k` for `k ≥ 0`. Not the source's `O`-algebras in `Sp_sS`. -/
def gradedConnectiveCover : gradedSetting.ConnectiveCover (𝟭 Gr) where
  cover := cover
  toSelf := coverIncl
  isNConnected_cover X k hk := by
    have : Subsingleton (coverSub X ⟨k⟩) :=
      ⟨fun a b => Subtype.ext ((a.2 (show k < 0 by omega)).trans (b.2 (show k < 0 by omega)).symm)⟩
    exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (coverSub X ⟨k⟩))
  isIso_map_toSelf X k hk := by
    refine ⟨AddCommGrpCat.ofHom
      { toFun := fun x => ⟨x, fun h => absurd h (not_lt.2 hk)⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }, ?_, ?_⟩
    · ext x
      rfl
    · ext x
      rfl

/-- The λ-setting of the graded model: `S¹ ∧ − = sh` moves degrees up by one with `λ = 1`,
`Ω = Σ` down by one, the two adjunctions are those of the shift equivalence, and the interchange
`Ω sh ≅ sh Ω` is the composite of the two identifications with `𝟭`. -/
def gradedLambdaSetting : LambdaSetting Gr where
  susp := susp
  loop := loop
  adj := shiftEquiv.toAdjunction
  shift := susp
  desusp := loop
  shiftAdj := shiftEquiv.symm.toAdjunction
  shiftLoop := shiftEquiv.unitIso.symm ≪≫ shiftEquiv.counitIso.symm
  lambda := 𝟙 _

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Connective

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Connective

/-- The model is not the point: `π_0 𝕊 = ℤ` in the graded setting is nonzero. -/
theorem not_isZero_trueHomotopy_sphere :
    ¬ IsZero ((gradedSetting.trueHomotopy 0).obj gradedSetting.sphere) := fun h =>
  one_ne_zero (α := ℤ) (congrArg Subtype.val
    (ConcreteCategory.congr_hom (h.eq_of_src (𝟙 _) 0) (freeGen 0 0)))

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Connective
