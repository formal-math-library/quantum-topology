import Canon.AlgebraicTopology.SpectralSequence.AtiyahHirzebruch
import Canon.AlgebraicTopology.SpectralSequence.AtiyahHirzebruch.Sanity
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.Bitwise
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

open CategoryTheory Limits SymmetricSpectrum

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.SpectralSequence.AtiyahHirzebruch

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

/-- Degree `j` of the skeleton `𝕊⁽ⁿ⁾`: all of `ℤ` if `n ≥ 0` and `j = 0`, else `0`. -/
def skelSub (n j : ℤ) : AddSubgroup ℤ where
  carrier := {z | n < 0 ∨ j ≠ 0 → z = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

/-- The skeleton `𝕊⁽ⁿ⁾`: `0` for `n < 0`, `ℤ` in degree `0` for `n ≥ 0`. -/
def skelObj (n : ℤ) : Gr := Discrete.functor fun j => AddCommGrpCat.of (skelSub n j)

theorem skelSub_mono {n n' : ℤ} (h : n ≤ n') (j : ℤ) : skelSub n j ≤ skelSub n' j :=
  fun _ hz h' => hz (h'.imp (fun h'' => by omega) id)

/-- The skeletal inclusion `𝕊⁽ⁿ⁾ → 𝕊⁽ⁿ'⁾`, `n ≤ n'`. -/
def skelMap {n n' : ℤ} (h : n ≤ n') : skelObj n ⟶ skelObj n' :=
  Discrete.natTrans fun j => AddCommGrpCat.ofHom (AddSubgroup.inclusion (skelSub_mono h j.as))

/-- The skeleta of `𝕊` as a functor `ℤ ⥤ Gr`. -/
def skeleton : ℤ ⥤ Gr where
  obj := skelObj
  map f := skelMap (leOfHom f)
  map_id _ := by
    ext
    rfl
  map_comp _ _ := by
    ext
    rfl

theorem isZero_skelObj {n : ℤ} (hn : n < 0) : IsZero (skelObj n) :=
  Functor.isZero _ fun _ => @AddCommGrpCat.isZero_of_subsingleton _
    ⟨fun a b => Subtype.ext ((a.2 (Or.inl hn)).trans (b.2 (Or.inl hn)).symm)⟩

theorem isZero_skeleton_obj {n : ℤ} (hn : n < 0) : IsZero (skeleton.obj n) :=
  isZero_skelObj hn

/-- The sphere `𝕊 = F_0 S⁰`, `ℤ` in degree `0`. -/
abbrev sphere : Gr := gradedSetting.sphere

/-- The inclusions `𝕊⁽ⁿ⁾ → 𝕊`. -/
def skelι : skeleton ⟶ (Functor.const ℤ).obj sphere where
  app n := Discrete.natTrans fun j => AddCommGrpCat.ofHom (AddSubgroup.inclusion
    (fun _ hz hj => hz (Or.inr (by simpa using hj)) : skelSub n j.as ≤ freeSub 0 0 j.as))
  naturality _ _ _ := by
    ext
    rfl

/-- The inverse `𝕊 → 𝕊⁽⁰⁾` of the inclusion of the `0`-skeleton. -/
def toSkel0 : sphere ⟶ skeleton.obj 0 :=
  Discrete.natTrans fun j => AddCommGrpCat.ofHom (AddSubgroup.inclusion
    (fun _ hz h => hz (by rcases h with h | h <;> [omega; simpa using h]) :
      freeSub 0 0 j.as ≤ skelSub 0 j.as))

/-- `𝕊⁽ⁿ⁾ → 𝕊⁽ⁿ'⁾` for `0 ≤ n'` (inverse to the skeletal inclusions above `0`). -/
def skelBack (n : ℤ) {n' : ℤ} (h : 0 ≤ n') : skelObj n ⟶ skelObj n' :=
  Discrete.natTrans fun j => AddCommGrpCat.ofHom (AddSubgroup.inclusion
    (fun _ hz h' => hz (Or.inr (h'.resolve_left (by omega))) : skelSub n j.as ≤ skelSub n' j.as))

/-- `𝕊` is the union of its skeleta. -/
def isColimit : IsColimit (Cocone.mk sphere skelι) where
  desc s := toSkel0 ≫ s.ι.app 0
  fac s n := by
    by_cases hn : n < 0
    · exact (isZero_skelObj hn).eq_of_src _ _
    · have hw := s.w (homOfLE (by omega : (0 : ℤ) ≤ n))
      have e : skelι.app n ≫ toSkel0 ≫ skeleton.map (homOfLE (by omega : (0 : ℤ) ≤ n)) = 𝟙 _ := by
        ext
        rfl
      dsimp only
      rw [← hw, reassoc_of% e]
  uniq s m hm := by
    have e : toSkel0 ≫ skelι.app 0 = 𝟙 _ := by
      ext
      rfl
    rw [← hm 0]
    dsimp only
    rw [reassoc_of% e]

/-- The cone of the zero map `F_1 S⁰ → 𝕊⁽⁻¹⁾` in degree `j`: `coker 0 × ker 0 ≅ ℤ` (for `j = 0`). -/
def coneIsoApp (j : ℤ) :
    (gradedSetting.cone.obj (Arrow.mk (0 : free 1 0 ⟶ skelObj (0 - 1)))).obj ⟨j⟩ ≅
      (skelObj 0).obj ⟨j⟩ :=
  AddEquiv.toAddCommGrpIso
    { toFun := fun c => ⟨c.2.1.1, fun h => c.2.1.2 (by dsimp only at h ⊢; push_cast; omega)⟩
      invFun := fun z => (0, ⟨⟨z.1, fun h => z.2 (Or.inr (by
        dsimp only at h ⊢; push_cast at h; omega))⟩, by simp; exact AddSubgroup.mem_top _⟩)
      left_inv := fun c => by
        obtain ⟨c, x⟩ := c
        induction c using QuotientAddGroup.induction_on with | H c =>
        refine Prod.ext ?_ rfl
        change (0 : _ ⧸ _) = QuotientAddGroup.mk c
        rw [show c = 0 from Subtype.ext (c.2 (Or.inl (by omega)))]
        rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

/-- The sphere with its one `0`-cell: `I = {0}`, skeleta `0` below `0` and `𝕊` from `0` on, the
cell attached along the zero map `F_1 S⁰ → 𝕊⁽⁻¹⁾ = 0`, with `C(0) ≅ 𝕊 = 𝕊⁽⁰⁾`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14 (a CW spectrum with one cell in each dimension of `I`). -/
def sphereOneCell : gradedSetting.OneCellCWStructure sphere where
  cells := {0}
  skeleton := skeleton
  ι := skelι
  isColimit := isColimit
  eq_zero_of_cone c n := by
    rw [← c.w (homOfLE (min_le_left n (-1))), (isZero_skeleton_obj (lt_of_le_of_lt
      (min_le_right n (-1)) (by norm_num))).eq_of_tgt (c.π.app _) 0, zero_comp]
  level _ := 1
  sphereDim _ := 0
  sphereDim_sub_level n h := by
    rw [Set.mem_singleton_iff.1 h]
    norm_num
  attach _ _ := 0
  coneIso n h := by
    obtain rfl : n = 0 := h
    exact Discrete.natIso fun j => coneIsoApp j.as
  coneIncl_comp_coneIso n h := by
    obtain rfl : n = 0 := h
    exact (isZero_skelObj (by omega)).eq_of_src _ _
  isIso_of_not_mem n h := by
    have hn : n ≠ 0 := h
    by_cases hneg : n < 0
    · exact ⟨(isZero_skelObj hneg).to_ _, (isZero_skelObj (by omega)).eq_of_src _ _,
        (isZero_skelObj hneg).eq_of_src _ _⟩
    · refine ⟨skelBack n (by omega), ?_, ?_⟩ <;>
      · ext
        rfl

/-- The relations of `(𝕊/2)⁽ⁿ⁾`: `2ℤ` for `n ≥ 1`, `0` otherwise. -/
def mooreRel (n : ℤ) : AddSubgroup ℤ where
  carrier := {z | 2 ∣ z ∧ (n < 1 → z = 0)}
  zero_mem' := ⟨dvd_zero 2, fun _ => rfl⟩
  add_mem' ha hb := ⟨dvd_add ha.1 hb.1, fun h => by rw [ha.2 h, hb.2 h, add_zero]⟩
  neg_mem' ha := ⟨(dvd_neg).2 ha.1, fun h => by rw [ha.2 h, neg_zero]⟩

/-- The relations grow with `n`. -/
theorem mooreRel_mono {n n' : ℤ} (h : n ≤ n') : mooreRel n ≤ mooreRel n' :=
  fun _ hz => ⟨hz.1, fun h' => hz.2 (by omega)⟩

/-- The skeleton `(𝕊/2)⁽ⁿ⁾`: `0` for `n < 0`, `ℤ` in degree `0` for `n = 0`, `ℤ/2` in degree `0`
for `n ≥ 1`. -/
def mooreObj (n : ℤ) : Gr :=
  Discrete.functor fun j =>
    AddCommGrpCat.of (skelSub n j ⧸ (mooreRel n).addSubgroupOf (skelSub n j))

/-- The map `(𝕊/2)⁽ⁿ⁾ → (𝕊/2)⁽ⁿ'⁾` induced by the identity of `ℤ`. -/
def mooreMap {n n' : ℤ} (hA : ∀ j, skelSub n j ≤ skelSub n' j) (hR : mooreRel n ≤ mooreRel n') :
    mooreObj n ⟶ mooreObj n' :=
  Discrete.natTrans fun j => AddCommGrpCat.ofHom
    (QuotientAddGroup.map _ _ (AddSubgroup.inclusion (hA j.as)) fun _ hx => hR hx)

/-- The skeleta of `𝕊/2`. -/
def mooreSkeleton : ℤ ⥤ Gr where
  obj := mooreObj
  map f := mooreMap (skelSub_mono (leOfHom f)) (mooreRel_mono (leOfHom f))
  map_id _ := by
    ext j x
    induction x using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := by
    ext j x
    induction x using QuotientAddGroup.induction_on
    rfl

/-- `(𝕊/2)⁽ⁿ⁾ = 0` for `n < 0`. -/
theorem isZero_mooreObj {n : ℤ} (hn : n < 0) : IsZero (mooreObj n) :=
  Functor.isZero _ fun j => @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => by
    induction a using QuotientAddGroup.induction_on with | H a =>
    induction b using QuotientAddGroup.induction_on with | H b =>
    rw [Subtype.ext ((a.2 (Or.inl hn)).trans (b.2 (Or.inl hn)).symm)]⟩

/-- Degree `j` of `(𝕊/2)⁽ⁿ⁾` lies in that of `(𝕊/2)⁽¹⁾`. -/
theorem skelSub_le_one (n j : ℤ) : skelSub n j ≤ skelSub 1 j :=
  fun _ hz h => hz (h.imp (fun h => by omega) id)

/-- The relations of `(𝕊/2)⁽ⁿ⁾` lie in those of `(𝕊/2)⁽¹⁾`. -/
theorem mooreRel_le_one (n : ℤ) : mooreRel n ≤ mooreRel 1 :=
  fun _ hz => ⟨hz.1, fun h => by omega⟩

/-- The Moore spectrum `𝕊/2`: `ℤ/2` in degree `0`. -/
abbrev moore : Gr := mooreObj 1

/-- The inclusions `(𝕊/2)⁽ⁿ⁾ → 𝕊/2`. -/
def mooreι : mooreSkeleton ⟶ (Functor.const ℤ).obj moore where
  app n := mooreMap (skelSub_le_one n) (mooreRel_le_one n)
  naturality _ _ _ := by
    ext j x
    induction x using QuotientAddGroup.induction_on
    rfl

/-- For `n ≥ 1`, `(𝕊/2)⁽ⁿ⁾ → 𝕊/2 → (𝕊/2)⁽ⁿ⁾` is the identity. -/
theorem mooreι_comp_map {n : ℤ} (hn : 1 ≤ n) :
    mooreι.app n ≫ mooreSkeleton.map (homOfLE hn) = 𝟙 _ := by
  ext j x
  induction x using QuotientAddGroup.induction_on
  rfl

/-- `𝕊/2` is the union of its skeleta. -/
def mooreIsColimit : IsColimit (Cocone.mk moore mooreι) where
  desc s := s.ι.app 1
  fac s n := by
    by_cases hn : n ≤ 1
    · exact s.w (homOfLE hn)
    · have hw := s.w (homOfLE (by omega : (1 : ℤ) ≤ n))
      dsimp only at hw ⊢
      rw [← hw]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.ι.app n)
        (mooreι_comp_map (by omega : (1 : ℤ) ≤ n))).trans (Category.id_comp _))
  uniq s m hm := by
    have e : mooreι.app 1 = 𝟙 _ := by
      ext j x
      induction x using QuotientAddGroup.induction_on
      rfl
    rw [← hm 1]
    dsimp only
    rw [e]
    exact (Category.id_comp m).symm

/-- The level of the free spectrum carrying the attaching map of the `n`-cell: `F_0 S⁰` for the
`1`-cell, `F_1 S⁰` otherwise. -/
def mooreLevel (n : ℤ) : ℕ := if n = 1 then 0 else 1

/-- The class attaching the `n`-cell: `2 ∈ π_0 (𝕊/2)⁽⁰⁾ = ℤ` for `n = 1`, `0` otherwise. -/
def mooreAttachClass (n : ℤ) : (mooreObj (n - 1)).obj ⟨((0 : ℕ) : ℤ) - (mooreLevel n : ℤ)⟩ :=
  QuotientAddGroup.mk ⟨if n = 1 then 2 else 0, fun h => by
    split_ifs with h1
    · subst h1
      simp [mooreLevel] at h
    · rfl⟩

/-- The attaching map `φₙ : F_m S⁰ → (𝕊/2)⁽ⁿ⁻¹⁾` of the `n`-cell (`φ₁ = 2`). -/
abbrev mooreAttach (n : ℤ) : gradedSetting.free (mooreLevel n) 0 ⟶ mooreObj (n - 1) :=
  freeMap (mooreLevel n) 0 (mooreObj (n - 1)) (mooreAttachClass n)

/-- The components of `φₙ`. -/
theorem mooreAttach_app_apply (n : ℤ) (j : Discrete ℤ) (g : freeSub (mooreLevel n) 0 j.as) :
    (mooreAttach n).app j g = if h : j.as = ((0 : ℕ) : ℤ) - (mooreLevel n : ℤ) then
      (g : ℤ) • (mooreObj (n - 1)).map (dh h.symm) (mooreAttachClass n) else 0 := rfl

/-- The skeletal inclusion `(𝕊/2)⁽ⁿ⁻¹⁾ → (𝕊/2)⁽ⁿ⁾`. -/
abbrev mooreStep (n : ℤ) : mooreObj (n - 1) ⟶ mooreObj n :=
  mooreMap (skelSub_mono (by omega : n - 1 ≤ n)) (mooreRel_mono (by omega : n - 1 ≤ n))

/-- The attaching class dies in `(𝕊/2)⁽ⁿ⁾` (`2 = 0` in `ℤ/2`). -/
theorem mooreStep_attachClass (n : ℤ) : (mooreStep n).app _ (mooreAttachClass n) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (by
    change (if n = 1 then (2 : ℤ) else 0) ∈ mooreRel n
    split_ifs with h1
    · exact ⟨dvd_refl 2, fun h2 => by omega⟩
    · exact zero_mem _)

/-- `X⁽ⁿ⁻¹⁾ → X⁽ⁿ⁾` kills `φₙ`. -/
theorem mooreAttach_comp (n : ℤ) : mooreAttach n ≫ mooreStep n = 0 := by
  ext j g
  change (mooreStep n).app j ((mooreAttach n).app j g) = 0
  erw [mooreAttach_app_apply]
  split_ifs with h
  · rw [map_zsmul]
    refine smul_eq_zero_of_right _ ?_
    erw [NatTrans.naturality_apply]
    exact (congrArg _ (mooreStep_attachClass n)).trans (map_zero _)
  · exact map_zero _

/-- `φ₁ = 2` in degree `0`. -/
theorem mooreAttach_one_apply (j : ℤ) (hj : j = 0) (g : freeSub (mooreLevel 1) 0 j) :
    (mooreAttach 1).app ⟨j⟩ g =
      QuotientAddGroup.mk ⟨2 * (g : ℤ), fun h => absurd h (by simp [hj])⟩ := by
  subst hj
  erw [mooreAttach_app_apply]
  rw [dif_pos (by simp [mooreLevel])]
  change (g : ℤ) • (QuotientAddGroup.mk _ : skelSub (1 - 1) 0 ⧸ _) = _
  exact (QuotientAddGroup.mk_zsmul _ _ _).symm.trans
    (congrArg QuotientAddGroup.mk (Subtype.ext (by
      show (g : ℤ) • (if (1 : ℤ) = 1 then (2 : ℤ) else 0) = 2 * g; simp [mul_comm])))

/-- The elements of `(𝕊/2)⁽ᵐ⁾`, `m < 0`, are zero. -/
theorem mooreObj_eq_zero {m : ℤ} (hm : m < 0) (j : Discrete ℤ) (a : (mooreObj m).obj j) :
    a = 0 := by
  induction a using QuotientAddGroup.induction_on with | H a =>
  exact congrArg QuotientAddGroup.mk (Subtype.ext (a.2 (Or.inl hm)))

/-- The `ker φₙ` summand of `C(φₙ)_k → (𝕊/2)⁽ⁿ⁾_k`: the identity of `F_1 S⁰` for the
`0`-cell, `0` for the `1`-cell (where `ker(2) = 0`). -/
def moorePart (n k : ℤ) :
    ((mooreAttach n).app ⟨k - 1⟩).hom.ker →+ (mooreObj n).obj ⟨k⟩ where
  toFun x := QuotientAddGroup.mk ⟨if n = 0 then
    ((show freeSub (mooreLevel n) 0 (k - 1) from x.1) : ℤ) else 0, fun h => by
      split_ifs with h0
      · subst h0
        have hx : k - 1 ≠ ((0 : ℕ) : ℤ) - ((mooreLevel 0 : ℕ) : ℤ) →
            ((show freeSub (mooreLevel 0) 0 (k - 1) from x.1) : ℤ) = 0 := x.1.2
        exact hx (by simp [mooreLevel] at h ⊢; omega)
      · rfl⟩
  map_zero' := by split_ifs <;> rfl
  map_add' x y := by split_ifs <;> [rfl; exact (add_zero _).symm]

/-- The identification `C(φₙ) → (𝕊/2)⁽ⁿ⁾`: `([y], x) ↦ [y] + x`. -/
def mooreConeHom (n : ℤ) : gradedSetting.cone.obj (Arrow.mk (mooreAttach n)) ⟶ mooreObj n :=
  Discrete.natTrans fun k => AddCommGrpCat.ofHom
    ((QuotientAddGroup.lift _ ((mooreStep n).app ⟨k.as⟩).hom (by
        rintro _ ⟨g, rfl⟩
        exact AddMonoidHom.mem_ker.2
          (congrArg (fun φ => (φ.app (⟨k.as⟩ : Discrete ℤ)).hom g) (mooreAttach_comp n)))).comp
      (AddMonoidHom.fst _ _) + (moorePart n k.as).comp (AddMonoidHom.snd _ _))

/-- `C(φₙ) → (𝕊/2)⁽ⁿ⁾` on elements. -/
theorem mooreConeHom_apply (n k : ℤ) (y : (mooreObj (n - 1)).obj ⟨k⟩)
    (x : ((mooreAttach n).app ⟨k - 1⟩).hom.ker) :
    (mooreConeHom n).app ⟨k⟩ (QuotientAddGroup.mk y, x) =
      (mooreStep n).app ⟨k⟩ y + moorePart n k x := rfl

/-- `X⁽ⁿ⁻¹⁾ → C(φₙ) → (𝕊/2)⁽ⁿ⁾` is the skeletal inclusion. -/
theorem coneIncl_comp_mooreConeHom (n : ℤ) :
    gradedSetting.coneIncl.app (Arrow.mk (mooreAttach n)) ≫ mooreConeHom n = mooreStep n := by
  ext k y
  exact (mooreConeHom_apply n k.as y 0).trans ((congrArg _ (map_zero _)).trans (add_zero _))

/-- `C(φ₀) ≅ (𝕊/2)⁽⁰⁾ = 𝕊` degreewise. -/
theorem bijective_mooreConeHom_zero (k : ℤ) :
    Function.Bijective ((mooreConeHom 0).app ⟨k⟩).hom := by
  have hc : ∀ c : (mooreObj (0 - 1)).obj ⟨k⟩ ⧸ ((mooreAttach 0).app ⟨k⟩).hom.range, c = 0 := by
    intro c
    induction c using QuotientAddGroup.induction_on with | H c =>
    rw [mooreObj_eq_zero (by norm_num) _ c]
    rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨c, x⟩ h => ?_, fun y => ?_⟩
  · obtain rfl := hc c
    rw [← QuotientAddGroup.mk_zero] at h
    erw [mooreConeHom_apply, map_zero, zero_add] at h
    have h' := (QuotientAddGroup.eq_zero_iff _).1 h
    refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
    exact h'.2 (by norm_num)
  · induction y using QuotientAddGroup.induction_on with | H y =>
    obtain ⟨z, hz⟩ := y
    have hz' : z ∈ freeSub (mooreLevel 0) 0 (k - 1) := fun h => hz (Or.inr (by
      simp [mooreLevel] at h; omega))
    refine ⟨(0, ⟨⟨z, hz'⟩, mooreObj_eq_zero (by norm_num) _ _⟩), ?_⟩
    rw [← QuotientAddGroup.mk_zero]
    erw [mooreConeHom_apply, map_zero, zero_add]
    rfl

/-- `C(φ₁) ≅ (𝕊/2)⁽¹⁾ = 𝕊/2` degreewise (`coker 2 = ℤ/2`, `ker 2 = 0`). -/
theorem bijective_mooreConeHom_one (k : ℤ) :
    Function.Bijective ((mooreConeHom 1).app ⟨k⟩).hom := by
  have hp : ∀ x, moorePart 1 k x = 0 := fun x => rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨c, x⟩ h => ?_, fun y => ?_⟩
  · induction c using QuotientAddGroup.induction_on with | H c =>
    erw [mooreConeHom_apply, hp, add_zero] at h
    induction c using QuotientAddGroup.induction_on with | H c =>
    obtain ⟨z, hz⟩ := c
    have h' := (QuotientAddGroup.eq_zero_iff _).1 h
    obtain ⟨w, rfl⟩ := h'.1
    refine Prod.ext ((QuotientAddGroup.eq_zero_iff _).2 ?_) ?_
    · by_cases hk : k = 0
      · subst hk
        exact ⟨⟨w, fun h => absurd (by simp [mooreLevel]) h⟩, mooreAttach_one_apply 0 rfl _⟩
      · rw [show (⟨2 * w, hz⟩ : skelSub (1 - 1) k) = 0 from Subtype.ext (hz (Or.inr hk))]
        exact zero_mem _
    · obtain ⟨⟨v, hv⟩, hx⟩ := x
      refine Subtype.ext (Subtype.ext ?_)
      by_cases hk : k - 1 = 0
      · have hx' : (mooreAttach 1).app ⟨k - 1⟩ ⟨v, hv⟩ = 0 := hx
        rw [mooreAttach_one_apply (k - 1) hk ⟨v, hv⟩] at hx'
        have h2 : 2 * v = 0 := ((QuotientAddGroup.eq_zero_iff _).1 hx').2 (by norm_num)
        change v = 0
        omega
      · exact hv (by simp [mooreLevel]; omega)
  · induction y using QuotientAddGroup.induction_on with | H y =>
    obtain ⟨z, hz⟩ := y
    refine ⟨(QuotientAddGroup.mk (QuotientAddGroup.mk ⟨z, fun h => hz (h.imp (by omega) id)⟩),
      0), ?_⟩
    erw [mooreConeHom_apply, map_zero, add_zero]
    rfl

/-- `C(φₙ) → (𝕊/2)⁽ⁿ⁾` is an isomorphism for the two cells. -/
theorem isIso_mooreConeHom (n : ℤ) (hn : n = 0 ∨ n = 1) : IsIso (mooreConeHom n) := by
  have : ∀ k, IsIso ((mooreConeHom n).app k) := fun ⟨k⟩ =>
    (ConcreteCategory.isIso_iff_bijective _).2 (by
      rcases hn with rfl | rfl
      · exact bijective_mooreConeHom_zero k
      · exact bijective_mooreConeHom_one k)
  exact NatIso.isIso_of_isIso_app _

/-- Model: the mod-`2` Moore spectrum `𝕊/2` (`ℤ/2` in degree `0`) of the graded setting, with
cells in dimensions `0` and `1`: skeleta `0` below `0`, `𝕊` at `0`, `𝕊/2` from `1` on; the
`0`-cell attached along `0 : F_1 S⁰ → 0`, the `1`-cell along `φ₁ = 2 : F_0 S⁰ → 𝕊`, with
`C(φ₁) ≅ 𝕊/2`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14 (a CW spectrum with one cell in each dimension of `I`). -/
def mooreTwoCells : gradedSetting.OneCellCWStructure moore where
  cells := {0, 1}
  skeleton := mooreSkeleton
  ι := mooreι
  isColimit := mooreIsColimit
  eq_zero_of_cone c n := by
    have hz := isZero_mooreObj (lt_of_le_of_lt (min_le_right n (-1)) (by norm_num : (-1 : ℤ) < 0))
    rw [← c.w (homOfLE (min_le_left n (-1)))]
    exact (congrArg (· ≫ _) (hz.eq_of_tgt (c.π.app _) 0)).trans zero_comp
  level := mooreLevel
  sphereDim _ := 0
  sphereDim_sub_level n h := by
    rcases h with rfl | rfl <;> simp [mooreLevel]
  attach n _ := mooreAttach n
  coneIso n h := @asIso _ _ _ _ (mooreConeHom n) (isIso_mooreConeHom n h)
  coneIncl_comp_coneIso n _ := coneIncl_comp_mooreConeHom n
  isIso_of_not_mem n h := by
    have h0 : n ≠ 0 := fun e => h (Or.inl e)
    have h1 : n ≠ 1 := fun e => h (Or.inr e)
    by_cases hneg : n < 0
    · exact ⟨(isZero_mooreObj hneg).to_ _, (isZero_mooreObj (by omega)).eq_of_src _ _,
        (isZero_mooreObj hneg).eq_of_src _ _⟩
    · refine ⟨mooreMap (fun _ _ hz h' => hz (h'.imp (fun h'' => absurd h'' (by omega)) id))
        (fun _ hz => ⟨hz.1, fun h' => absurd h' (by omega)⟩), ?_, ?_⟩ <;>
      · ext j x
        induction x using QuotientAddGroup.induction_on
        rfl

/-- Non-degeneracy of the model `mooreTwoCells`: the attaching map `φ₁ = 2 : F_0 S⁰ → 𝕊` of its
`1`-cell is not zero. Fails for the one-cell sphere, whose only attaching map is `0`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem mooreTwoCells_attach_one_ne_zero :
    mooreTwoCells.attach 1 (by simp [mooreTwoCells]) ≠ 0 := by
  intro h
  let g : freeSub (mooreLevel 1) 0 0 := ⟨1, fun h' => absurd (by simp [mooreLevel]) h'⟩
  have e : (mooreAttach 1).app ⟨0⟩ g = 0 :=
    congrArg (fun φ : gradedSetting.free (mooreLevel 1) 0 ⟶ mooreObj (1 - 1) => φ.app ⟨0⟩ g) h
  rw [mooreAttach_one_apply 0 rfl] at e
  have h2 : 2 * (1 : ℤ) = 0 := ((QuotientAddGroup.eq_zero_iff _).1 e).2 (by norm_num)
  omega

universe w v u

section Helpers

open SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity Opposite

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C}

/-- At `r = 1`, `π_{t-s} X(s, s-1) → E_1^{s,t}` is bijective. -/
theorem bijective_toPage_one (T : FilteredSpectrum C) (s t : ℤ) :
    Function.Bijective (T.toPage S 1 s t) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_,
    (QuotientAddGroup.mk'_surjective _).comp (AddMonoidHom.rangeRestrict_surjective _)⟩
  have hb := AddMonoidHom.mem_ker.1 ((QuotientAddGroup.eq_zero_iff _).1 hy)
  have e : T.homotopyFiberMap S (t - s) s (s - 1) s (s - 1) = 𝟙 _ := by
    have hid : FilteredSpectrum.idxMap (by omega : s - 1 ≤ s) (by omega : s - 1 ≤ s) le_rfl
        le_rfl = 𝟙 _ := FilteredSpectrum.idx_hom_ext _ _
    simp only [FilteredSpectrum.homotopyFiberMap, hid, CategoryTheory.Functor.map_id]
  rw [AddMonoidHom.comp_apply, e] at hb
  have : IsIso (FilteredSpectrum.idxMap (by omega : s - 1 ≤ s + 1 - 1) (by omega : s - 1 ≤ s)
      (by omega) le_rfl) :=
    ⟨FilteredSpectrum.idxMap _ _ (by omega) le_rfl, FilteredSpectrum.idx_hom_ext _ _,
      FilteredSpectrum.idx_hom_ext _ _⟩
  have : IsIso (T.homotopyFiberMap S (t - s) (s + 1 - 1) (s - 1) s (s - 1)) := by
    unfold FilteredSpectrum.homotopyFiberMap
    infer_instance
  have hi : Function.Bijective (T.homotopyFiberMap S (t - s) (s + 1 - 1) (s - 1) s (s - 1)) :=
    ConcreteCategory.bijective_of_isIso _
  exact hi.1 (hb.trans (map_zero _).symm)

/-- At `r = 1`, `d_1` is bijective when `δ̃` is. -/
theorem bijective_differential_one (T : FilteredSpectrum C) (s t : ℤ)
    (h : IsIso (T.boundaryLift S 1 s t)) : Function.Bijective (T.differential S 1 s t) := by
  have e : (T.differential S 1 s t) ∘ (T.toPage S 1 s t) =
      (T.toPage S 1 (s + 1) (t + 1 - 1)) ∘ (T.boundaryLift S 1 s t) :=
    funext (differential_toPage T 1 s t le_rfl)
  refine (Function.Bijective.of_comp_iff _ (bijective_toPage_one T s t)).1 ?_
  rw [e]
  exact (bijective_toPage_one T _ _).comp (ConcreteCategory.bijective_of_isIso _)

/-- `π_k(p) : π_k F(f) → π_k A` is invertible on naive groups when `B` has none. -/
theorem isIso_naive_fiberProj {A B : C} (f : A ⟶ B) (hB : ∀ j, IsZero ((S.naive j).obj B))
    (k : ℤ) : IsIso ((S.naive k).map (S.fiberProj.app (Arrow.mk f))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 1 + j := ⟨k - 1, by omega⟩
  have : Mono ((S.naive (1 + j)).map (S.fiberProj.app (Arrow.mk f))) :=
    ((S.exact_naive_fiber (1 + j) f).exact 2).mono_g_iff.2 ((hB (1 + (1 + j))).eq_of_src _ _)
  have : Epi ((S.naive (1 + j)).map (S.fiberProj.app (Arrow.mk f))) :=
    ((S.exact_naive_fiber j f).exact 0).epi_f_iff.2 ((hB (1 + j)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The naive connecting map `π_{1+k} B → π_k F(f)` is invertible when `A` has no
naive groups. -/
theorem isIso_naive_connecting {A B : C} (f : A ⟶ B) (hA : ∀ j, IsZero ((S.naive j).obj A))
    (k : ℤ) :
    IsIso ((S.naiveLoop k).inv.app B ≫ (S.naive k).map (S.fiberIncl.app (Arrow.mk f))) := by
  have : Mono ((S.naiveLoop k).inv.app B ≫ (S.naive k).map (S.fiberIncl.app (Arrow.mk f))) :=
    ((S.exact_naive_fiber k f).exact 1).mono_g_iff.2 ((hA (1 + k)).eq_of_src _ _)
  have : Epi ((S.naiveLoop k).inv.app B ≫ (S.naive k).map (S.fiberIncl.app (Arrow.mk f))) :=
    ((S.exact_naive_fiber k f).exact 2).epi_f_iff.2 ((hA k).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The connecting map `π_{1+k} B → π_k F(f)` of true groups is invertible when `A`
has no naive groups, `A` and `B` Ω-spectra. -/
theorem isIso_fiberConnecting {A B : C} (f : A ⟶ B) (hA₀ : ∀ j, IsZero ((S.naive j).obj A))
    (hA : S.IsOmegaSpectrum A) (hB : S.IsOmegaSpectrum B) (k : ℤ) :
    IsIso (S.fiberConnecting k f) := by
  have := isIso_comparison_app (1 + k) hB
  have := isIso_comparison_app k (S.isOmegaSpectrum_fiber (f := Arrow.mk f) hA hB)
  have := isIso_naive_connecting f hA₀ k
  have n₁ := (S.comparison k).naturality (S.fiberIncl.app (Arrow.mk f))
  have e : S.fiberConnecting k f = inv ((S.comparison (1 + k)).app B) ≫
      ((S.naiveLoop k).inv.app B ≫ (S.naive k).map (S.fiberIncl.app (Arrow.mk f))) ≫
        (S.comparison k).app (S.fiber.obj (Arrow.mk f)) := by
    rw [IsIso.eq_inv_comp, HomotopySetting.fiberConnecting,
      reassoc_of% (comparison_comp_trueLoop k B)]
    simp only [Category.assoc]
    erw [n₁]
    rfl
  rw [e]
  infer_instance

/-- `δ̃ : E_1^{s,t} → E_1^{s+1,t}` is invertible when `X(s-1)` and `X(s+1)` have no
naive groups, all stages Ω-spectra. -/
theorem isIso_boundaryLift_one (T : FilteredSpectrum C)
    (hΩ : ∀ n, S.IsOmegaSpectrum (T.tower.obj (op n))) (s t : ℤ)
    (h₁ : ∀ j, IsZero ((S.naive j).obj (T.tower.obj (op (s - 1)))))
    (h₂ : ∀ j, IsZero ((S.naive j).obj (T.tower.obj (op (s + 1 + 1 - 1))))) :
    IsIso (T.boundaryLift S 1 s t) := by
  have h₁ := isIso_trueHomotopy_map
    (S.fiberProj.app (T.tower.mapArrow.obj (FilteredSpectrum.idx (s + 1 - 1) (s - 1))))
    (S.isOmegaSpectrum_fiber (hΩ _) (hΩ _)) (hΩ _) (t - s)
    (isIso_naive_fiberProj (T.tower.map (homOfLE (by omega : s - 1 ≤ s + 1 - 1)).op) h₁ _)
  have h₃ := isIso_fiberConnecting
    (T.tower.map (homOfLE (by omega : s + 1 - 1 ≤ s + 1 + 1 - 1)).op) h₂ (hΩ _) (hΩ _)
    (t + 1 - 1 - (s + 1))
  unfold FilteredSpectrum.boundaryLift
  exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' (CategoryTheory.instIsIsoEqToHom _) h₃)

end Helpers

section Periodic

open TensorProduct

/-- ℚ-vector spaces. -/
abbrev Vq : Type 1 := ModuleCat.{0} ℚ

/-- ℤ/2-graded ℚ-vector spaces `(X₀, X₁)`. -/
abbrev Pq : Type 1 := Vq × Vq

/-- The underlying abelian group. -/
abbrev fgt : Vq ⥤ AddCommGrpCat.{0} := forget₂ Vq AddCommGrpCat.{0}

instance : HasZeroMorphisms Pq where
  zero X Y := ⟨((0 : X.1 ⟶ Y.1), (0 : X.2 ⟶ Y.2))⟩
  comp_zero _ _ := Prod.hom_ext comp_zero comp_zero
  zero_comp _ _ _ _ := Prod.hom_ext zero_comp zero_comp

/-- The part of parity `b` (`false` even, `true` odd). -/
def par : Bool → (Pq ⥤ Vq)
  | false => CategoryTheory.Prod.fst Vq Vq
  | true => CategoryTheory.Prod.snd Vq Vq

/-- `S¹ ∧ −` and `Ω`: swap the parts. -/
abbrev swapP : Pq ⥤ Pq := CategoryTheory.Prod.swap Vq Vq

theorem bodd_one_add (k : ℤ) : Int.bodd (1 + k) = !Int.bodd k := by
  simp [Int.bodd_add]

theorem bodd_sub' (j x : ℤ) : Int.bodd (j - x) = xor (Int.bodd j) (Int.bodd x) := by
  rw [sub_eq_add_neg, Int.bodd_add, Int.bodd_neg]

theorem sqA {A B A' B' : Vq} {a : A ⟶ B} {a' : A' ⟶ B'} {p : A ⟶ A'} {q : B ⟶ B'}
    (h : a ≫ q = p ≫ a') (x : A) : q.hom (a.hom x) = a'.hom (p.hom x) :=
  congrArg (fun g => g.hom x) h

/-- `ker a × coker b`. -/
def kcV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : Vq :=
  ModuleCat.of ℚ (LinearMap.ker a.hom × (D ⧸ LinearMap.range b.hom))

/-- `ker a × coker b` on compatible squares. -/
def kcMapV {A B C D A' B' C' D' : Vq} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : kcV a b ⟶ kcV a' b' :=
  ModuleCat.ofHom (LinearMap.prodMap
    ((p.hom.comp (LinearMap.ker a.hom).subtype).codRestrict (LinearMap.ker a'.hom) fun x => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← sqA hp,
        LinearMap.mem_ker.1 x.2, map_zero])
    ((LinearMap.range b.hom).mapQ (LinearMap.range b'.hom) s.hom fun _ ⟨x, hx⟩ =>
      ⟨r.hom x, by rw [← sqA hr, hx]⟩))

/-- `coker a × ker b`. -/
def ckV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : Vq :=
  ModuleCat.of ℚ ((B ⧸ LinearMap.range a.hom) × LinearMap.ker b.hom)

/-- `coker a × ker b` on compatible squares. -/
def ckMapV {A B C D A' B' C' D' : Vq} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : ckV a b ⟶ ckV a' b' :=
  ModuleCat.ofHom (LinearMap.prodMap
    ((LinearMap.range a.hom).mapQ (LinearMap.range a'.hom) q.hom fun _ ⟨x, hx⟩ =>
      ⟨p.hom x, by rw [← sqA hp, hx]⟩)
    ((r.hom.comp (LinearMap.ker b.hom).subtype).codRestrict (LinearMap.ker b'.hom) fun x => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← sqA hr,
        LinearMap.mem_ker.1 x.2, map_zero]))

theorem sq1 {f g : Arrow Pq} (φ : f ⟶ g) : f.hom.1 ≫ φ.right.1 = φ.left.1 ≫ g.hom.1 :=
  congrArg Prod.fst (Arrow.w φ).symm

theorem sq2 {f g : Arrow Pq} (φ : f ⟶ g) : f.hom.2 ≫ φ.right.2 = φ.left.2 ≫ g.hom.2 :=
  congrArg Prod.snd (Arrow.w φ).symm

/-- The homotopy fibre `F(f)_i = ker f_i × coker f_{i+1}`. -/
def fibP : Arrow Pq ⥤ Pq where
  obj f := (kcV f.hom.1 f.hom.2, kcV f.hom.2 f.hom.1)
  map φ := (kcMapV _ _ _ _ (sq1 φ) (sq2 φ), kcMapV _ _ _ _ (sq2 φ) (sq1 φ))
  map_id _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext ⟨_, y⟩ <;>
      induction y using Submodule.Quotient.induction_on <;> rfl
  map_comp _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext ⟨_, y⟩ <;>
      induction y using Submodule.Quotient.induction_on <;> rfl

/-- The mapping cone `C(f)_i = coker f_i × ker f_{i+1}`. -/
def coneP : Arrow Pq ⥤ Pq where
  obj f := (ckV f.hom.1 f.hom.2, ckV f.hom.2 f.hom.1)
  map φ := (ckMapV _ _ _ _ (sq1 φ) (sq2 φ), ckMapV _ _ _ _ (sq2 φ) (sq1 φ))
  map_id _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext ⟨y, _⟩ <;>
      induction y using Submodule.Quotient.induction_on <;> rfl
  map_comp _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext ⟨y, _⟩ <;>
      induction y using Submodule.Quotient.induction_on <;> rfl

/-- `D → coker b → ker a × coker b`. -/
def kcInclV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : D ⟶ kcV a b :=
  ModuleCat.ofHom (LinearMap.inr ℚ _ _ ∘ₗ (LinearMap.range b.hom).mkQ)

/-- `ker a × coker b → A`. -/
def kcProjV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : kcV a b ⟶ A :=
  ModuleCat.ofHom ((LinearMap.ker a.hom).subtype ∘ₗ LinearMap.fst ℚ _ _)

/-- `B → coker a → coker a × ker b`. -/
def ckInclV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : B ⟶ ckV a b :=
  ModuleCat.ofHom (LinearMap.inl ℚ _ _ ∘ₗ (LinearMap.range a.hom).mkQ)

/-- `coker a × ker b → C`. -/
def ckProjV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : ckV a b ⟶ C :=
  ModuleCat.ofHom ((LinearMap.ker b.hom).subtype ∘ₗ LinearMap.snd ℚ _ _)

/-- `F(f) → Ω C(f)`, `(x, c) ↦ (-c, x)`. -/
def fltcV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : kcV a b ≅ ckV b a :=
  LinearEquiv.toModuleIso ((LinearEquiv.prodComm ℚ _ _).trans
    (LinearEquiv.prodCongr (LinearEquiv.neg ℚ) (LinearEquiv.refl ℚ _)))

/-- The inclusion `ΩY → F(f)`. -/
def fiberInclP : Arrow.rightFunc ⋙ swapP ⟶ fibP where
  app f := (kcInclV f.hom.1 f.hom.2, kcInclV f.hom.2 f.hom.1)
  naturality _ _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext y <;>
      exact Prod.ext (Subtype.ext (map_zero _).symm) rfl

/-- The projection `F(f) → X`. -/
def fiberProjP : fibP ⟶ Arrow.leftFunc where
  app f := (kcProjV f.hom.1 f.hom.2, kcProjV f.hom.2 f.hom.1)
  naturality _ _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext y <;> rfl

/-- The inclusion `Y → C(f)`. -/
def coneInclP : Arrow.rightFunc ⟶ coneP where
  app f := (ckInclV f.hom.1 f.hom.2, ckInclV f.hom.2 f.hom.1)
  naturality _ _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext y <;>
      exact Prod.ext rfl (Subtype.ext (map_zero _).symm)

/-- The projection `C(f) → S¹ ∧ X`. -/
def coneProjP : coneP ⟶ Arrow.leftFunc ⋙ swapP where
  app f := (ckProjV f.hom.1 f.hom.2, ckProjV f.hom.2 f.hom.1)
  naturality _ _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext y <;> rfl

/-- The comparison `F(f) → Ω C(f)`. -/
def fltcP : fibP ⟶ coneP ⋙ swapP where
  app f := ((fltcV f.hom.1 f.hom.2).hom, (fltcV f.hom.2 f.hom.1).hom)
  naturality _ _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext ⟨x, c⟩ <;>
      induction c using Submodule.Quotient.induction_on <;>
      exact Prod.ext (by
        change -(Submodule.Quotient.mk _) = Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_neg]
        exact congrArg _ (map_neg _ _).symm) rfl

/-- The naive suspension map, parity by parity. -/
def suspAux : (b c : Bool) → c = !b → (par b ⋙ fgt ⟶ swapP ⋙ par c ⋙ fgt)
  | false, true, _ => 𝟙 _
  | true, false, _ => 𝟙 _
  | false, false, h => absurd h (by decide)
  | true, true, h => absurd h (by decide)

/-- The naive loop isomorphism, parity by parity. -/
def loopAux : (b c : Bool) → c = !b → (swapP ⋙ par b ⋙ fgt ≅ par c ⋙ fgt)
  | false, true, _ => Iso.refl _
  | true, false, _ => Iso.refl _
  | false, false, h => absurd h (by decide)
  | true, true, h => absurd h (by decide)

/-- The adjoint of `F_m Sⁿ → X`, parity by parity. -/
def cell : Bool → Pq
  | false => (ModuleCat.of ℚ ℚ, ModuleCat.of ℚ PUnit)
  | true => (ModuleCat.of ℚ PUnit, ModuleCat.of ℚ ℚ)

/-- The class of a map `cell b ⟶ X`: the image of `1`. -/
def clsAux : (b : Bool) → (X : Pq) → (cell b ⟶ X) → (par b ⋙ fgt).obj X
  | false, _, f => f.1.hom (1 : ℚ)
  | true, _, f => f.2.hom (1 : ℚ)

theorem clsAux_comp (b : Bool) {X Y : Pq} (f : cell b ⟶ X) (g : X ⟶ Y) :
    clsAux b Y (f ≫ g) = (par b ⋙ fgt).map g (clsAux b X f) := by
  cases b <;> rfl

theorem clsAux_surj (b : Bool) (X : Pq) : Function.Surjective (clsAux b X) := by
  intro x
  cases b
  · exact ⟨(ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ x), 0), one_smul ℚ (show X.1 from x)⟩
  · exact ⟨(0, ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ x)), one_smul ℚ (show X.2 from x)⟩

theorem exactFibV {A₀ B₀ A₁ B₁ : Vq} (a₀ : A₀ ⟶ B₀) (a₁ : A₁ ⟶ B₁) :
    (ComposableArrows.mk₄ (fgt.map (kcProjV a₁ a₀)) (fgt.map a₁)
      (𝟙 _ ≫ fgt.map (kcInclV a₀ a₁)) (fgt.map (kcProjV a₀ a₁))).Exact := by
  rw [Category.id_comp]
  refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
  · exact exact_mk₂ _ _ (fun x => x.1.2) (fun y hy => ⟨(⟨y, hy⟩, 0), rfl⟩)
  · exact exact_mk₂ _ _
      (fun x => Prod.ext rfl ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))
      (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hy))
  · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.2
      exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)

theorem exactConeV {A₀ B₀ A₁ B₁ : Vq} (a₀ : A₀ ⟶ B₀) (a₁ : A₁ ⟶ B₁) :
    (ComposableArrows.mk₄ (fgt.map a₀) (fgt.map (ckInclV a₀ a₁))
      (fgt.map (ckProjV a₀ a₁)) (fgt.map a₁)).Exact := by
  refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
  · exact exact_mk₂ _ _
      (fun x => Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩) rfl)
      (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hy))
  · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.1
      exact ⟨y, Prod.ext hy (Subtype.ext hz.symm)⟩)
  · exact exact_mk₂ _ _ (fun x => x.2.2) (fun y hy => ⟨(0, ⟨y, hy⟩), rfl⟩)

theorem exactFibAux (b c : Bool) (h : c = !b) {X Y : Pq} (f : X ⟶ Y) :
    (ComposableArrows.mk₄ ((par c ⋙ fgt).map (fiberProjP.app (Arrow.mk f)))
      ((par c ⋙ fgt).map f)
      ((loopAux b c h).inv.app Y ≫ (par b ⋙ fgt).map (fiberInclP.app (Arrow.mk f)))
      ((par b ⋙ fgt).map (fiberProjP.app (Arrow.mk f)))).Exact := by
  cases b <;> cases c
  · exact absurd h (by decide)
  · exact exactFibV f.1 f.2
  · exact exactFibV f.2 f.1
  · exact absurd h (by decide)

theorem exactConeAux (b : Bool) {X Y : Pq} (f : X ⟶ Y) :
    (ComposableArrows.mk₄ ((par b ⋙ fgt).map f)
      ((par b ⋙ fgt).map (coneInclP.app (Arrow.mk f)))
      ((par b ⋙ fgt).map (coneProjP.app (Arrow.mk f)))
      ((par b ⋙ fgt).map (swapP.map f))).Exact := by
  cases b
  · exact exactConeV f.1 f.2
  · exact exactConeV f.2 f.1

theorem triAux (b c : Bool) (h : c = !b) (X : Pq) :
    (suspAux b c h).app X ≫ (loopAux b c h).inv.app (swapP.obj X) =
      (par b ⋙ fgt).map ((Prod.braiding Vq Vq).toAdjunction.unit.app X) := by
  cases b <;> cases c
  · exact absurd h (by decide)
  · exact (Category.comp_id _).trans (CategoryTheory.Functor.map_id _ _).symm
  · exact (Category.comp_id _).trans (CategoryTheory.Functor.map_id _ _).symm
  · exact absurd h (by decide)

theorem signAux (b : Bool) (f : Arrow Pq) :
    (𝟭 Pq ⋙ par b ⋙ fgt).map (fiberInclP.app f ≫ fltcP.app f) =
      -(𝟭 Pq ⋙ par b ⋙ fgt).map (swapP.map (coneInclP.app f)) := by
  cases b <;> (ext y; exact Prod.ext rfl (Subtype.ext neg_zero.symm))

theorem projAux (b : Bool) (f : Arrow Pq) :
    (𝟭 Pq ⋙ par b ⋙ fgt).map (fltcP.app f ≫ swapP.map (coneProjP.app f)) =
      (𝟭 Pq ⋙ par b ⋙ fgt).map
        (fiberProjP.app f ≫ (Prod.braiding Vq Vq).toAdjunction.unit.app f.left) := by
  cases b <;> (ext y; rfl)

/-- The homotopy setting of `KU_ℚ`-modules (see the section doc). -/
def periodicSetting : HomotopySetting.{0} Pq where
  naive k := par (Int.bodd k) ⋙ fgt
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f h := by
    have h0 : IsIso (fgt.map f.1) := h 0
    have h1 : IsIso (fgt.map f.2) := h 1
    have := isIso_of_reflects_iso f.1 fgt
    have := isIso_of_reflects_iso f.2 fgt
    exact ((isIso_prod_iff Vq Vq).2 ⟨inferInstance, inferInstance⟩ : IsIso f)
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := (inferInstance : IsIso (𝟙 X))
  stableEquivalence_Q _ hf := hf
  isIso_naive k _ _ f hf _ _ := by
    have : IsIso f := hf
    exact (inferInstance : IsIso ((par (Int.bodd k) ⋙ fgt).map f))
  susp := swapP
  loop := swapP
  adj := (Prod.braiding Vq Vq).toAdjunction
  stableEquivalence_susp f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (swapP.map f))
  stableEquivalence_loop f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (swapP.map f))
  stableEquivalence_unit X :=
    (inferInstance : IsIso ((Prod.braiding Vq Vq).toAdjunction.unit.app X))
  isOmegaSpectrum_loop _ := trivial
  naiveSusp k := suspAux _ _ (bodd_one_add k)
  naiveLoop k := loopAux _ _ (bodd_one_add k)
  naiveSusp_comp_naiveLoop_inv_app k X := triAux _ _ _ X
  free m n := cell (Int.bodd ((n : ℤ) - m))
  freeClass _ _ X f := clsAux _ X f
  freeClass_comp _ _ _ _ f g := clsAux_comp _ f g
  freeClass_surjective _ _ X _ := clsAux_surj _ X
  sphere := cell false
  sphereIso := Iso.refl _
  fiber := fibP
  fiberIncl := fiberInclP
  fiberProj := fiberProjP
  exact_naive_fiber k _ _ f := exactFibAux _ _ (bodd_one_add k) f
  stableEquivalence_fiber_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (fibP.map φ))
  isOmegaSpectrum_fiber _ _ := trivial
  cone := coneP
  coneIncl := coneInclP
  coneProj := coneProjP
  exact_naive_cone k _ _ f := exactConeAux _ f
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (coneP.map φ))
  fiberToLoopCone := fltcP
  stableEquivalence_fiberToLoopCone f :=
    ((isIso_prod_iff Vq Vq).2 ⟨(fltcV f.hom.1 f.hom.2).isIso_hom,
      (fltcV f.hom.2 f.hom.1).isIso_hom⟩ : IsIso (fltcP.app f))
  map_fiberIncl_comp_fiberToLoopCone k f := signAux _ f
  map_fiberToLoopCone_comp_loop_map_coneProj k f := projAux _ f

/-- `(E ∧ X)₀ = E₀ ⊗ X₀ × E₁ ⊗ X₁`, `(E ∧ X)₁ = E₀ ⊗ X₁ × E₁ ⊗ X₀`. -/
def smO (E X : Pq) : Pq :=
  (ModuleCat.of ℚ ((E.1 ⊗[ℚ] X.1) × (E.2 ⊗[ℚ] X.2)),
    ModuleCat.of ℚ ((E.1 ⊗[ℚ] X.2) × (E.2 ⊗[ℚ] X.1)))

/-- `φ ∧ ψ`. -/
def smM {E E' X X' : Pq} (φ : E ⟶ E') (ψ : X ⟶ X') : smO E X ⟶ smO E' X' :=
  (ModuleCat.ofHom ((map φ.1.hom ψ.1.hom).prodMap (map φ.2.hom ψ.2.hom)),
    ModuleCat.ofHom ((map φ.1.hom ψ.2.hom).prodMap (map φ.2.hom ψ.1.hom)))

/-- `φ ↦ h ∘ φ ∘ g`. -/
def homMap {M M' N N' : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup M'] [Module ℚ M']
    [AddCommGroup N] [Module ℚ N] [AddCommGroup N'] [Module ℚ N'] (g : M' →ₗ[ℚ] M)
    (h : N →ₗ[ℚ] N') : (M →ₗ[ℚ] N) →ₗ[ℚ] (M' →ₗ[ℚ] N') where
  toFun φ := h ∘ₗ φ ∘ₗ g
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

section Laws

variable {A B C D A' B' C' D' A'' B'' C'' D'' Y Y' : Type} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
  [AddCommGroup A'] [Module ℚ A'] [AddCommGroup B'] [Module ℚ B'] [AddCommGroup C']
  [Module ℚ C'] [AddCommGroup D'] [Module ℚ D'] [AddCommGroup A''] [Module ℚ A'']
  [AddCommGroup B''] [Module ℚ B''] [AddCommGroup C''] [Module ℚ C''] [AddCommGroup D'']
  [Module ℚ D''] [AddCommGroup Y] [Module ℚ Y] [AddCommGroup Y'] [Module ℚ Y']

theorem law_sm_id :
    (TensorProduct.map (LinearMap.id : A →ₗ[ℚ] A) (LinearMap.id : B →ₗ[ℚ] B)).prodMap
      (TensorProduct.map (LinearMap.id : C →ₗ[ℚ] C) (LinearMap.id : D →ₗ[ℚ] D)) =
      LinearMap.id := by
  ext <;> simp

theorem law_sm_comp (a : A →ₗ[ℚ] A') (a' : A' →ₗ[ℚ] A'') (b : B →ₗ[ℚ] B') (b' : B' →ₗ[ℚ] B'')
    (c : C →ₗ[ℚ] C') (c' : C' →ₗ[ℚ] C'') (d : D →ₗ[ℚ] D') (d' : D' →ₗ[ℚ] D'') :
    (TensorProduct.map (a' ∘ₗ a) (b' ∘ₗ b)).prodMap (TensorProduct.map (c' ∘ₗ c) (d' ∘ₗ d)) =
      ((TensorProduct.map a' b').prodMap (TensorProduct.map c' d')) ∘ₗ
        ((TensorProduct.map a b).prodMap (TensorProduct.map c d)) := by
  ext <;> simp

theorem law_fn_id :
    (homMap (LinearMap.id : A →ₗ[ℚ] A) (LinearMap.id : B →ₗ[ℚ] B)).prodMap
      (homMap (LinearMap.id : C →ₗ[ℚ] C) (LinearMap.id : D →ₗ[ℚ] D)) = LinearMap.id := by
  ext <;> simp [homMap]

theorem law_fn_comp (a : A' →ₗ[ℚ] A) (a' : A'' →ₗ[ℚ] A') (b : B →ₗ[ℚ] B') (b' : B' →ₗ[ℚ] B'')
    (c : C' →ₗ[ℚ] C) (c' : C'' →ₗ[ℚ] C') (d : D →ₗ[ℚ] D') (d' : D' →ₗ[ℚ] D'') :
    (homMap (a ∘ₗ a') (b' ∘ₗ b)).prodMap (homMap (c ∘ₗ c') (d' ∘ₗ d)) =
      ((homMap a' b').prodMap (homMap c' d')) ∘ₗ ((homMap a b).prodMap (homMap c d)) := by
  ext <;> simp [homMap]

theorem law_left1 (u : (A ⊗[ℚ] B) × (C ⊗[ℚ] D) →ₗ[ℚ] Y) (p : A →ₗ[ℚ] A') (q : C →ₗ[ℚ] C') :
    (TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ
      (TensorProduct.curry (u ∘ₗ LinearMap.inl ℚ _ _)).prod p)).coprod
        (TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ
          q.prod (TensorProduct.curry (u ∘ₗ LinearMap.inr ℚ _ _)))) = u := by
  ext <;> simp

theorem law_left2 (u : (A ⊗[ℚ] B) × (C ⊗[ℚ] D) →ₗ[ℚ] Y) (p : A →ₗ[ℚ] A') (q : C →ₗ[ℚ] C') :
    (TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ
      p.prod (TensorProduct.curry (u ∘ₗ LinearMap.inl ℚ _ _)))).coprod
        (TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ
          (TensorProduct.curry (u ∘ₗ LinearMap.inr ℚ _ _)).prod q)) = u := by
  ext <;> simp

theorem law_right1 (g : A →ₗ[ℚ] (B →ₗ[ℚ] Y) × (C →ₗ[ℚ] Y'))
    (r : D →ₗ[ℚ] Y) (r' : D' →ₗ[ℚ] Y') :
    (TensorProduct.curry ((TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ g)).coprod r ∘ₗ
      LinearMap.inl ℚ _ _)).prod (TensorProduct.curry
        ((TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ g)).coprod r' ∘ₗ LinearMap.inl ℚ _ _)) =
      g := by
  ext <;> simp

theorem law_right2 (g : A →ₗ[ℚ] (B →ₗ[ℚ] Y) × (C →ₗ[ℚ] Y'))
    (r : D →ₗ[ℚ] Y) (r' : D' →ₗ[ℚ] Y') :
    (TensorProduct.curry (r.coprod (TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ g)) ∘ₗ
      LinearMap.inr ℚ _ _)).prod (TensorProduct.curry
        (r'.coprod (TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ g)) ∘ₗ LinearMap.inr ℚ _ _)) =
      g := by
  ext <;> simp

theorem law_natL (a : A'' →ₗ[ℚ] B →ₗ[ℚ] Y) (b : C'' →ₗ[ℚ] D →ₗ[ℚ] Y)
    (f₁ : A' →ₗ[ℚ] A) (f₂ : C' →ₗ[ℚ] C) (g₁ : A →ₗ[ℚ] A'') (g₂ : C →ₗ[ℚ] C'') :
    (TensorProduct.lift (a ∘ₗ g₁ ∘ₗ f₁)).coprod (TensorProduct.lift (b ∘ₗ g₂ ∘ₗ f₂)) =
      ((TensorProduct.lift (a ∘ₗ g₁)).coprod (TensorProduct.lift (b ∘ₗ g₂))) ∘ₗ
        ((TensorProduct.map f₁ LinearMap.id).prodMap (TensorProduct.map f₂ LinearMap.id)) := by
  ext <;> simp

theorem law_natR (u : A ⊗[ℚ] B →ₗ[ℚ] Y) (v : A ⊗[ℚ] D →ₗ[ℚ] C) (g₁ : Y →ₗ[ℚ] Y')
    (g₂ : C →ₗ[ℚ] C') :
    (TensorProduct.curry (g₁ ∘ₗ u)).prod (TensorProduct.curry (g₂ ∘ₗ v)) =
      ((homMap LinearMap.id g₁).prodMap (homMap LinearMap.id g₂)) ∘ₗ
        (TensorProduct.curry u).prod (TensorProduct.curry v) := by
  ext <;> simp [homMap]

end Laws

/-- The smash product as a functor of both variables. -/
def smP : Pq × Pq ⥤ Pq where
  obj p := smO p.1 p.2
  map φ := smM φ.1 φ.2
  map_id _ := Prod.hom_ext (ModuleCat.hom_ext law_sm_id) (ModuleCat.hom_ext law_sm_id)
  map_comp _ _ := Prod.hom_ext (ModuleCat.hom_ext (law_sm_comp _ _ _ _ _ _ _ _))
    (ModuleCat.hom_ext (law_sm_comp _ _ _ _ _ _ _ _))

/-- The smash product `E ∧ X` over `KU_ℚ`. -/
def smashP : Pq ⥤ Pq ⥤ Pq := Functor.curry.obj smP

/-- `F(X, Y)₀ = Hom(X₀, Y₀) × Hom(X₁, Y₁)`, `F(X, Y)₁ = Hom(X₀, Y₁) × Hom(X₁, Y₀)`. -/
def fnO (X Y : Pq) : Pq :=
  (ModuleCat.of ℚ ((X.1 →ₗ[ℚ] Y.1) × (X.2 →ₗ[ℚ] Y.2)),
    ModuleCat.of ℚ ((X.1 →ₗ[ℚ] Y.2) × (X.2 →ₗ[ℚ] Y.1)))

/-- `F(g, h)`. -/
def fnM {X X' Y Y' : Pq} (g : X' ⟶ X) (h : Y ⟶ Y') : fnO X Y ⟶ fnO X' Y' :=
  (ModuleCat.ofHom ((homMap g.1.hom h.1.hom).prodMap (homMap g.2.hom h.2.hom)),
    ModuleCat.ofHom ((homMap g.1.hom h.2.hom).prodMap (homMap g.2.hom h.1.hom)))

/-- The function spectrum as a functor of both variables. -/
def fnP : Pqᵒᵖ × Pq ⥤ Pq where
  obj p := fnO p.1.unop p.2
  map φ := fnM φ.1.unop φ.2
  map_id _ := Prod.hom_ext (ModuleCat.hom_ext law_fn_id) (ModuleCat.hom_ext law_fn_id)
  map_comp _ _ := Prod.hom_ext (ModuleCat.hom_ext (law_fn_comp _ _ _ _ _ _ _ _))
    (ModuleCat.hom_ext (law_fn_comp _ _ _ _ _ _ _ _))

/-- The function spectrum `F(X, Y)` over `KU_ℚ`. -/
def funcP : Pqᵒᵖ ⥤ Pq ⥤ Pq := Functor.curry.obj fnP

/-- `Hom(E ∧ X, Y) ≃ Hom(E, F(X, Y))`. -/
def adjEquiv (X E Y : Pq) : (smO E X ⟶ Y) ≃ (E ⟶ fnO X Y) where
  toFun f :=
    (ModuleCat.ofHom ((TensorProduct.curry (f.1.hom ∘ₗ LinearMap.inl ℚ _ _)).prod
        (TensorProduct.curry (f.2.hom ∘ₗ LinearMap.inl ℚ _ _))),
      ModuleCat.ofHom ((TensorProduct.curry (f.2.hom ∘ₗ LinearMap.inr ℚ _ _)).prod
        (TensorProduct.curry (f.1.hom ∘ₗ LinearMap.inr ℚ _ _))))
  invFun g :=
    (ModuleCat.ofHom ((TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ g.1.hom)).coprod
        (TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ g.2.hom))),
      ModuleCat.ofHom ((TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ g.1.hom)).coprod
        (TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ g.2.hom))))
  left_inv f := Prod.hom_ext (ModuleCat.hom_ext (law_left1 _ _ _))
    (ModuleCat.hom_ext (law_left2 _ _ _))
  right_inv g := Prod.hom_ext (ModuleCat.hom_ext (law_right1 _ _ _))
    (ModuleCat.hom_ext (law_right2 _ _ _))

/-- `− ∧ X ⊣ F(X, −)`. -/
def adjP (X : Pq) : smashP.flip.obj X ⊣ funcP.obj (Opposite.op X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv E Y := adjEquiv X E Y
      homEquiv_naturality_left_symm _ _ := Prod.hom_ext
        (ModuleCat.hom_ext (law_natL _ _ _ _ _ _)) (ModuleCat.hom_ext (law_natL _ _ _ _ _ _))
      homEquiv_naturality_right _ _ := Prod.hom_ext
        (ModuleCat.hom_ext (law_natR _ _ _ _)) (ModuleCat.hom_ext (law_natR _ _ _ _)) }

theorem tmul_punit_eq_zero {M : Type} [AddCommGroup M] [Module ℚ M] (x : M ⊗[ℚ] PUnit.{1}) :
    x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul m u => rw [Subsingleton.elim u 0, tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

theorem punit_tmul_eq_zero {M : Type} [AddCommGroup M] [Module ℚ M] (x : PUnit.{1} ⊗[ℚ] M) :
    x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul u m => rw [Subsingleton.elim u 0, zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

/-- `M ⊗ ℚ × N ⊗ 0 ≃ M`. -/
def eL (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] :
    ((M ⊗[ℚ] ℚ) × (N ⊗[ℚ] PUnit.{1})) ≃ₗ[ℚ] M where
  toFun p := TensorProduct.rid ℚ M p.1
  invFun m := ((TensorProduct.rid ℚ M).symm m, 0)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv p := Prod.ext ((TensorProduct.rid ℚ M).symm_apply_apply p.1)
    (tmul_punit_eq_zero p.2).symm
  right_inv m := (TensorProduct.rid ℚ M).apply_symm_apply m

/-- `M ⊗ 0 × N ⊗ ℚ ≃ N`. -/
def eR (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] :
    ((M ⊗[ℚ] PUnit.{1}) × (N ⊗[ℚ] ℚ)) ≃ₗ[ℚ] N where
  toFun p := TensorProduct.rid ℚ N p.2
  invFun n := (0, (TensorProduct.rid ℚ N).symm n)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv p := Prod.ext (tmul_punit_eq_zero p.1).symm
    ((TensorProduct.rid ℚ N).symm_apply_apply p.2)
  right_inv n := (TensorProduct.rid ℚ N).apply_symm_apply n

theorem law_sphL {A B A' B' : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup A'] [Module ℚ A'] [AddCommGroup B'] [Module ℚ B'] (φ₁ : A →ₗ[ℚ] A')
    (φ₂ : B →ₗ[ℚ] B') :
    (eL A' B').toLinearMap ∘ₗ ((TensorProduct.map φ₁ LinearMap.id).prodMap
      (TensorProduct.map φ₂ LinearMap.id)) = φ₁ ∘ₗ (eL A B).toLinearMap := by
  ext <;> simp [eL]

theorem law_sphR {A B A' B' : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup A'] [Module ℚ A'] [AddCommGroup B'] [Module ℚ B'] (φ₁ : A →ₗ[ℚ] A')
    (φ₂ : B →ₗ[ℚ] B') :
    (eR A' B').toLinearMap ∘ₗ ((TensorProduct.map φ₁ LinearMap.id).prodMap
      (TensorProduct.map φ₂ LinearMap.id)) = φ₂ ∘ₗ (eR A B).toLinearMap := by
  ext <;> simp [eR]

/-- `Hom(ℚ, M) × Hom(0, N) ≃ M`. -/
def fL (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] :
    ((ℚ →ₗ[ℚ] M) × (PUnit.{1} →ₗ[ℚ] N)) ≃ₗ[ℚ] M where
  toFun p := p.1 1
  invFun m := (LinearMap.toSpanSingleton ℚ M m, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Prod.ext (LinearMap.ext_ring (one_smul ℚ _))
    (LinearMap.ext fun u => by rw [Subsingleton.elim u 0, map_zero, map_zero])
  right_inv m := one_smul ℚ m

/-- `Hom(0, M) × Hom(ℚ, N) ≃ N`. -/
def fR (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] :
    ((PUnit.{1} →ₗ[ℚ] M) × (ℚ →ₗ[ℚ] N)) ≃ₗ[ℚ] N where
  toFun p := p.2 1
  invFun n := (0, LinearMap.toSpanSingleton ℚ N n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Prod.ext
    (LinearMap.ext fun u => by rw [Subsingleton.elim u 0, map_zero, map_zero])
    (LinearMap.ext_ring (one_smul ℚ _))
  right_inv n := one_smul ℚ n

/-- An isomorphism of `Pq` from its two parts. -/
def isoP {X Y : Pq} (e₁ : X.1 ≅ Y.1) (e₂ : X.2 ≅ Y.2) : X ≅ Y where
  hom := (e₁.hom, e₂.hom)
  inv := (e₁.inv, e₂.inv)
  hom_inv_id := Prod.hom_ext e₁.hom_inv_id e₂.hom_inv_id
  inv_hom_id := Prod.hom_ext e₁.inv_hom_id e₂.inv_hom_id

/-- `E ∧ 𝕊 ≅ E`. -/
def smashSphereP : smashP.flip.obj (cell false) ≅ 𝟭 Pq :=
  NatIso.ofComponents (fun E => isoP (eL E.1 E.2).toModuleIso (eR E.1 E.2).toModuleIso)
    (fun φ => Prod.hom_ext (ModuleCat.hom_ext (law_sphL φ.1.hom φ.2.hom))
      (ModuleCat.hom_ext (law_sphR φ.1.hom φ.2.hom)))

section Ranks

variable {E A Y K M N M' N' : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup Y] [Module ℚ Y] [AddCommGroup K] [Module ℚ K] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] [AddCommGroup M'] [Module ℚ M'] [AddCommGroup N'] [Module ℚ N']

/-- `p.prod q ≃ p × q`. -/
def prodSubEquiv (p : Submodule ℚ M) (q : Submodule ℚ N) : p.prod q ≃ₗ[ℚ] p × q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem rk_ker_prodMap (u : M →ₗ[ℚ] N) (v : M' →ₗ[ℚ] N') :
    Module.rank ℚ (LinearMap.ker (u.prodMap v)) =
      Module.rank ℚ (LinearMap.ker u) + Module.rank ℚ (LinearMap.ker v) := by
  rw [LinearMap.ker_prodMap, ← rank_prod']
  exact (prodSubEquiv _ _).rank_eq

theorem rk_coker_prodMap (u : M →ₗ[ℚ] N) (v : M' →ₗ[ℚ] N') :
    Module.rank ℚ ((N × N') ⧸ LinearMap.range (u.prodMap v)) =
      Module.rank ℚ (N ⧸ LinearMap.range u) + Module.rank ℚ (N' ⧸ LinearMap.range v) := by
  rw [← rank_prod']
  have hq : Function.Surjective ((LinearMap.range u).mkQ.prodMap (LinearMap.range v).mkQ) := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
    exact ⟨(x, y), rfl⟩
  have hk : LinearMap.ker ((LinearMap.range u).mkQ.prodMap (LinearMap.range v).mkQ) =
      LinearMap.range (u.prodMap v) := by
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ, LinearMap.range_prodMap]
  rw [← hk]
  exact (LinearMap.quotKerEquivOfSurjective _ hq).rank_eq

theorem rk_ker_lT (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ (LinearMap.ker (TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E)
      (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ))) =
      Module.rank ℚ E * Module.rank ℚ (LinearMap.range f) := by
  rw [show TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E) _ = LinearMap.lTensor E _ from rfl,
    LinearMap.lTensor_comp, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2
      (Module.Flat.lTensor_preserves_injective_linearMap _ LinearMap.inl_injective)),
    (lTensor_exact E (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)).linearMap_ker_eq,
    rank_range_of_injective _ (Module.Flat.lTensor_preserves_injective_linearMap _
      (Submodule.injective_subtype _)), rank_tensorProduct']

theorem rk_coker_lT (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ ((E ⊗[ℚ] ((Y ⧸ LinearMap.range f) × K)) ⧸ LinearMap.range
      (TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E)
        (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ))) =
      Module.rank ℚ E * Module.rank ℚ K := by
  rw [show TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E) _ = LinearMap.lTensor E _ from rfl,
    LinearMap.lTensor_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      (LinearMap.lTensor_surjective E (Submodule.mkQ_surjective _))),
    (lTensor.equiv E Function.Exact.inl_snd LinearMap.snd_surjective).rank_eq,
    rank_tensorProduct']

/-- The kernel of `− ∘ c`, for `c = inl ∘ mkQ : Y → Y / range f × K`, is `Hom(K, E)`. -/
def kerHomEquiv (f : A →ₗ[ℚ] Y) :
    LinearMap.ker (homMap (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ)
      (LinearMap.id : E →ₗ[ℚ] E)) ≃ₗ[ℚ] (K →ₗ[ℚ] E) where
  toFun φ := φ.1 ∘ₗ LinearMap.inr ℚ _ _
  invFun ψ := ⟨ψ ∘ₗ LinearMap.snd ℚ _ _, by
    rw [LinearMap.mem_ker]
    ext y
    simp [homMap]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := by
    refine Subtype.ext (LinearMap.ext ?_)
    rintro ⟨q, k⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    have h0 : φ.1 (LinearMap.inl ℚ _ K ((LinearMap.range f).mkQ y)) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2) y
    change φ.1 (0, k) = φ.1 ((LinearMap.range f).mkQ y, k)
    rw [show ((LinearMap.range f).mkQ y, k) =
      LinearMap.inl ℚ _ K ((LinearMap.range f).mkQ y) + (0, k) by simp, map_add, h0, zero_add]
  right_inv ψ := by ext; simp

theorem rk_ker_homMap (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ (LinearMap.ker (homMap (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ)
      (LinearMap.id : E →ₗ[ℚ] E))) = Module.rank ℚ (K →ₗ[ℚ] E) :=
  (kerHomEquiv f).rank_eq

theorem rk_coker_homMap (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ ((Y →ₗ[ℚ] E) ⧸ LinearMap.range
      (homMap (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ) (LinearMap.id : E →ₗ[ℚ] E))) =
      Module.rank ℚ (LinearMap.range f →ₗ[ℚ] E) := by
  have hq : Function.Surjective
      (homMap (LinearMap.range f).subtype (LinearMap.id : E →ₗ[ℚ] E)) := fun ψ => by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ψ
    exact ⟨g, hg⟩
  have hk : LinearMap.ker (homMap (LinearMap.range f).subtype (LinearMap.id : E →ₗ[ℚ] E)) =
      LinearMap.range (homMap (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ)
        (LinearMap.id : E →ₗ[ℚ] E)) := by
    ext φ
    constructor
    · intro hφ
      have hle : LinearMap.range f ≤ LinearMap.ker φ := fun y hy =>
        LinearMap.congr_fun (LinearMap.mem_ker.1 hφ) ⟨y, hy⟩
      refine ⟨LinearMap.coprod ((LinearMap.range f).liftQ φ hle) 0, ?_⟩
      ext y
      simp [homMap]
    · rintro ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker]
      ext ⟨y, hy⟩
      change ψ (LinearMap.inl ℚ _ K ((LinearMap.range f).mkQ y)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hy, map_zero, map_zero]
  rw [← hk]
  exact (LinearMap.quotKerEquivOfSurjective _ hq).rank_eq

theorem rk_hom_split (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ (A →ₗ[ℚ] E) =
      Module.rank ℚ (LinearMap.ker f →ₗ[ℚ] E) + Module.rank ℚ (LinearMap.range f →ₗ[ℚ] E) := by
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  let e₁ : (LinearMap.ker f × p) ≃ₗ[ℚ] A := Submodule.prodEquivOfIsCompl _ _ hp
  let e₂ : p ≃ₗ[ℚ] LinearMap.range f :=
    (Submodule.quotientEquivOfIsCompl _ _ hp).symm.trans f.quotKerEquivRange
  let e : (A →ₗ[ℚ] E) ≃ₗ[ℚ] ((LinearMap.ker f →ₗ[ℚ] E) × (LinearMap.range f →ₗ[ℚ] E)) :=
    ((e₁.symm.trans (LinearEquiv.prodCongr (LinearEquiv.refl ℚ _) e₂)).arrowCongr
      (LinearEquiv.refl ℚ E)).trans (LinearMap.coprodEquiv ℚ).symm
  rw [e.rank_eq, rank_prod']

end Ranks

theorem law_fL {M N M' N' : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    [AddCommGroup M'] [Module ℚ M'] [AddCommGroup N'] [Module ℚ N'] (φ₁ : M →ₗ[ℚ] M')
    (φ₂ : N →ₗ[ℚ] N') :
    (fL M' N').toLinearMap ∘ₗ ((homMap LinearMap.id φ₁).prodMap (homMap LinearMap.id φ₂)) =
      φ₁ ∘ₗ (fL M N).toLinearMap :=
  LinearMap.ext fun _ => rfl

theorem law_fR {M N M' N' : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    [AddCommGroup M'] [Module ℚ M'] [AddCommGroup N'] [Module ℚ N'] (φ₁ : M →ₗ[ℚ] M')
    (φ₂ : N →ₗ[ℚ] N') :
    (fR M' N').toLinearMap ∘ₗ ((homMap LinearMap.id φ₁).prodMap (homMap LinearMap.id φ₂)) =
      φ₂ ∘ₗ (fR M N).toLinearMap :=
  LinearMap.ext fun _ => rfl

/-- `(E ∧ F_m Sᵏ)_b ≅ E_{b + (k - m)}`, naturally in `E`. -/
def sfNat : (b c d : Bool) → d = xor b c →
    (smashP.flip.obj (cell c) ⋙ par b ⋙ fgt ≅ par d ⋙ fgt)
  | false, false, false, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := smashP.flip.obj (cell false) ⋙ par false) (G := par false)
      (fun E => (eL E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_sphL φ.1.hom φ.2.hom))) fgt
  | true, false, true, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := smashP.flip.obj (cell false) ⋙ par true) (G := par true)
      (fun E => (eR E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_sphR φ.1.hom φ.2.hom))) fgt
  | false, true, true, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := smashP.flip.obj (cell true) ⋙ par false) (G := par true)
      (fun E => (eR E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_sphR φ.1.hom φ.2.hom))) fgt
  | true, true, false, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := smashP.flip.obj (cell true) ⋙ par true) (G := par false)
      (fun E => (eL E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_sphL φ.1.hom φ.2.hom))) fgt
  | false, false, true, h => absurd h (by decide)
  | true, false, false, h => absurd h (by decide)
  | false, true, false, h => absurd h (by decide)
  | true, true, true, h => absurd h (by decide)

/-- `F(S¹ ∧ F_m Sᵏ, E)_b ≅ E_{b + 1 + (k - m)}`, naturally in `E`. -/
def ffNat : (b c d : Bool) → d = xor b (!c) →
    (funcP.obj (Opposite.op (swapP.obj (cell c))) ⋙ par b ⋙ fgt ≅ par d ⋙ fgt)
  | false, false, true, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := funcP.obj (Opposite.op (swapP.obj (cell false))) ⋙ par false) (G := par true)
      (fun E => (fR E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_fR φ.1.hom φ.2.hom))) fgt
  | true, false, false, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := funcP.obj (Opposite.op (swapP.obj (cell false))) ⋙ par true) (G := par false)
      (fun E => (fR E.2 E.1).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_fR φ.2.hom φ.1.hom))) fgt
  | false, true, false, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := funcP.obj (Opposite.op (swapP.obj (cell true))) ⋙ par false) (G := par false)
      (fun E => (fL E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_fL φ.1.hom φ.2.hom))) fgt
  | true, true, true, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := funcP.obj (Opposite.op (swapP.obj (cell true))) ⋙ par true) (G := par true)
      (fun E => (fL E.2 E.1).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_fL φ.2.hom φ.1.hom))) fgt
  | false, false, false, h => absurd h (by decide)
  | true, false, true, h => absurd h (by decide)
  | false, true, true, h => absurd h (by decide)
  | true, true, false, h => absurd h (by decide)

section Split

variable {V W₁ W₂ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W₁] [Module ℚ W₁]
  [AddCommGroup W₂] [Module ℚ W₂]

/-- A map `V → W₂` restricting to an isomorphism `ker u ≅ W₂`, zero on a chosen complement. -/
def splitMap (u : V →ₗ[ℚ] W₁) (h : Module.rank ℚ (LinearMap.ker u) = Module.rank ℚ W₂) :
    V →ₗ[ℚ] W₂ :=
  (Classical.choice (nonempty_linearEquiv_of_rank_eq h)).toLinearMap ∘ₗ
    (LinearMap.ker u).projectionOnto _ (Classical.choose_spec (LinearMap.ker u).exists_isCompl)

theorem splitMap_ker (u : V →ₗ[ℚ] W₁) (h : Module.rank ℚ (LinearMap.ker u) = Module.rank ℚ W₂)
    (x : LinearMap.ker u) :
    splitMap u h x.1 = Classical.choice (nonempty_linearEquiv_of_rank_eq h) x := by
  simp only [splitMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.projectionOnto_apply_left]

theorem bijective_splitMap (u : V →ₗ[ℚ] W₁) (hu : Function.Surjective u)
    (h : Module.rank ℚ (LinearMap.ker u) = Module.rank ℚ W₂) :
    Function.Bijective (u.prod (splitMap u h)) := by
  refine ⟨fun v w hvw => ?_, fun ⟨w₁, w₂⟩ => ?_⟩
  · have h1 : u v = u w := congrArg Prod.fst hvw
    have h2 : splitMap u h v = splitMap u h w := congrArg Prod.snd hvw
    let k : LinearMap.ker u := ⟨v - w, by rw [LinearMap.mem_ker, map_sub, h1, sub_self]⟩
    have hk : Classical.choice (nonempty_linearEquiv_of_rank_eq h) k = 0 := by
      rw [← splitMap_ker]
      change splitMap u h (v - w) = 0
      rw [map_sub, h2, sub_self]
    have := congrArg Subtype.val
      ((Classical.choice (nonempty_linearEquiv_of_rank_eq h)).map_eq_zero_iff.1 hk)
    exact sub_eq_zero.1 this
  · obtain ⟨v, rfl⟩ := hu w₁
    let k : LinearMap.ker u :=
      (Classical.choice (nonempty_linearEquiv_of_rank_eq h)).symm (w₂ - splitMap u h v)
    refine ⟨v + k.1, Prod.ext ?_ ?_⟩
    · change u (v + k.1) = u v
      rw [map_add, LinearMap.mem_ker.1 k.2, add_zero]
    · change splitMap u h (v + k.1) = w₂
      rw [map_add, splitMap_ker, LinearEquiv.apply_symm_apply]
      abel

end Split

/-- A map `V → ker a × coker b` over `u : V → A`, split on `ker u` by a rank count. -/
def toKc {V A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) (u : V ⟶ A)
    (hu : ∀ v, a.hom (u.hom v) = 0)
    (h : Module.rank ℚ (LinearMap.ker u.hom) = Module.rank ℚ (D ⧸ LinearMap.range b.hom)) :
    V ⟶ kcV a b :=
  let u' := u.hom.codRestrict (LinearMap.ker a.hom) fun v => LinearMap.mem_ker.2 (hu v)
  ModuleCat.ofHom (u'.prod (splitMap u' (by rw [LinearMap.ker_codRestrict]; exact h)))

theorem toKc_proj {V A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) (u : V ⟶ A)
    (hu : ∀ v, a.hom (u.hom v) = 0)
    (h : Module.rank ℚ (LinearMap.ker u.hom) = Module.rank ℚ (D ⧸ LinearMap.range b.hom)) :
    toKc a b u hu h ≫ kcProjV a b = u := by
  ext v
  rfl

theorem isIso_toKc {V A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) (u : V ⟶ A)
    (hu : ∀ v, a.hom (u.hom v) = 0)
    (h : Module.rank ℚ (LinearMap.ker u.hom) = Module.rank ℚ (D ⧸ LinearMap.range b.hom))
    (hs : ∀ x, a.hom x = 0 → ∃ v, u.hom v = x) : IsIso (toKc a b u hu h) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact bijective_splitMap _ (fun (x : LinearMap.ker a.hom) => by
    obtain ⟨v, hv⟩ := hs x.1 x.2
    exact ⟨v, Subtype.ext hv⟩) _

section Comparison

variable {E E₀ E₁ A A₀ A₁ Y Y₀ Y₁ K Q : Type} [AddCommGroup E] [Module ℚ E]
  [AddCommGroup E₀] [Module ℚ E₀] [AddCommGroup E₁] [Module ℚ E₁] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup A₀] [Module ℚ A₀] [AddCommGroup A₁] [Module ℚ A₁] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup Y₀] [Module ℚ Y₀] [AddCommGroup Y₁] [Module ℚ Y₁] [AddCommGroup K] [Module ℚ K]
  [AddCommGroup Q] [Module ℚ Q]

theorem sm_zero (f : A →ₗ[ℚ] Y) (x : E ⊗[ℚ] A) :
    TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E) (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ)
      (TensorProduct.map LinearMap.id f x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    simp [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self f a), Prod.mk_zero_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem sm_surj (f : A →ₗ[ℚ] Y) (x : E ⊗[ℚ] Y)
    (hx : TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E)
      (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ) x = 0) :
    ∃ v, TensorProduct.map LinearMap.id f v = x := by
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := E)
    (LinearMap.inl ℚ (Y ⧸ LinearMap.range f) K) LinearMap.inl_injective
  have h1 : LinearMap.lTensor E (LinearMap.inl ℚ _ K)
      (LinearMap.lTensor E (LinearMap.range f).mkQ x) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    exact hx
  have h2 : LinearMap.lTensor E (LinearMap.range f).mkQ x = 0 :=
    hinj (h1.trans (map_zero _).symm)
  exact ((lTensor_exact E (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _)) x).1 h2

theorem rk_ker_lTf (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ (LinearMap.ker (TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E) f)) =
      Module.rank ℚ E * Module.rank ℚ (LinearMap.ker f) := by
  rw [show TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E) f = LinearMap.lTensor E f from rfl,
    (Module.Flat.lTensor_exact E (LinearMap.exact_subtype_ker_map f)).linearMap_ker_eq,
    rank_range_of_injective _ (Module.Flat.lTensor_preserves_injective_linearMap _
      (Submodule.injective_subtype _)), rank_tensorProduct']

theorem sm_hu (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁) (v : (E₀ ⊗[ℚ] A₀) × (E₁ ⊗[ℚ] A₁)) :
    ((TensorProduct.map (LinearMap.id : E₀ →ₗ[ℚ] E₀)
        (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)).prodMap
      (TensorProduct.map (LinearMap.id : E₁ →ₗ[ℚ] E₁)
        (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ)))
      (((TensorProduct.map LinearMap.id f₀).prodMap (TensorProduct.map LinearMap.id f₁)) v) = 0 :=
  Prod.ext (sm_zero f₀ v.1) (sm_zero f₁ v.2)

theorem sm_hs (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁) (x : (E₀ ⊗[ℚ] Y₀) × (E₁ ⊗[ℚ] Y₁))
    (hx : ((TensorProduct.map (LinearMap.id : E₀ →ₗ[ℚ] E₀)
        (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)).prodMap
      (TensorProduct.map (LinearMap.id : E₁ →ₗ[ℚ] E₁)
        (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ))) x = 0) :
    ∃ v, ((TensorProduct.map LinearMap.id f₀).prodMap
      (TensorProduct.map LinearMap.id f₁)) v = x := by
  obtain ⟨v, hv⟩ := sm_surj f₀ x.1 (congrArg Prod.fst hx)
  obtain ⟨w, hw⟩ := sm_surj f₁ x.2 (congrArg Prod.snd hx)
  exact ⟨(v, w), Prod.ext hv hw⟩

theorem rk_sm (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁) :
    Module.rank ℚ (LinearMap.ker ((TensorProduct.map (LinearMap.id : E₀ →ₗ[ℚ] E₀) f₀).prodMap
      (TensorProduct.map (LinearMap.id : E₁ →ₗ[ℚ] E₁) f₁))) =
      Module.rank ℚ (_ ⧸ LinearMap.range ((TensorProduct.map (LinearMap.id : E₀ →ₗ[ℚ] E₀)
        (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ)).prodMap
        (TensorProduct.map (LinearMap.id : E₁ →ₗ[ℚ] E₁)
          (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)))) := by
  rw [rk_ker_prodMap, rk_coker_prodMap, rk_ker_lTf, rk_ker_lTf, rk_coker_lT, rk_coker_lT]

/-- Maps vanishing on `ker f` (through `C → ker f → A`) are maps out of `A / ker f`. -/
def kerHomPEquiv (f : A →ₗ[ℚ] Y) :
    LinearMap.ker (homMap ((LinearMap.ker f).subtype ∘ₗ LinearMap.snd ℚ Q _)
      (LinearMap.id : E →ₗ[ℚ] E)) ≃ₗ[ℚ] ((A ⧸ LinearMap.ker f) →ₗ[ℚ] E) where
  toFun φ := (LinearMap.ker f).liftQ φ.1 fun k hk => LinearMap.mem_ker.2 (by
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2) ((0 : Q), ⟨k, hk⟩)
    simpa [homMap] using this)
  invFun ψ := ⟨ψ ∘ₗ (LinearMap.ker f).mkQ, by
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun x => ?_
    change ψ ((LinearMap.ker f).mkQ (x.2 : A)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 x.2.2, map_zero]⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

theorem rk_ker_homMapP (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ (LinearMap.ker (homMap ((LinearMap.ker f).subtype ∘ₗ LinearMap.snd ℚ Q _)
      (LinearMap.id : E →ₗ[ℚ] E))) = Module.rank ℚ (LinearMap.range f →ₗ[ℚ] E) :=
  ((kerHomPEquiv f).trans
    (f.quotKerEquivRange.arrowCongr (LinearEquiv.refl ℚ E))).rank_eq

theorem fn_zero (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁) (φ : A₁ →ₗ[ℚ] E) :
    homMap (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ) LinearMap.id
      (homMap ((LinearMap.ker f₁).subtype ∘ₗ LinearMap.snd ℚ (Y₀ ⧸ LinearMap.range f₀) _)
        LinearMap.id φ) = 0 := by
  ext y
  simp [homMap]

theorem fn_surj (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁)
    (ψ : ((Y₀ ⧸ LinearMap.range f₀) × LinearMap.ker f₁) →ₗ[ℚ] E)
    (hψ : homMap (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)
      LinearMap.id ψ = 0) :
    ∃ φ, homMap ((LinearMap.ker f₁).subtype ∘ₗ LinearMap.snd ℚ (Y₀ ⧸ LinearMap.range f₀) _)
      (LinearMap.id : E →ₗ[ℚ] E) φ = ψ := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (ψ ∘ₗ LinearMap.inr ℚ _ _)
  refine ⟨g, LinearMap.ext fun ⟨q, k⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  have h0 : ψ (LinearMap.inl ℚ _ (LinearMap.ker f₁) ((LinearMap.range f₀).mkQ y)) = 0 :=
    LinearMap.congr_fun hψ y
  change g (k : A₁) = ψ ((LinearMap.range f₀).mkQ y, k)
  rw [show ((LinearMap.range f₀).mkQ y, k) = LinearMap.inl ℚ _ (LinearMap.ker f₁)
      ((LinearMap.range f₀).mkQ y) + LinearMap.inr ℚ _ _ k by simp, map_add, h0, zero_add]
  exact LinearMap.congr_fun hg k

theorem fn_hu (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁)
    (v : (A₁ →ₗ[ℚ] E₀) × (A₀ →ₗ[ℚ] E₁)) :
    ((homMap (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)
        (LinearMap.id : E₀ →ₗ[ℚ] E₀)).prodMap
      (homMap (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ)
        (LinearMap.id : E₁ →ₗ[ℚ] E₁)))
      (((homMap ((LinearMap.ker f₁).subtype ∘ₗ LinearMap.snd ℚ (Y₀ ⧸ LinearMap.range f₀) _)
        LinearMap.id).prodMap
        (homMap ((LinearMap.ker f₀).subtype ∘ₗ LinearMap.snd ℚ (Y₁ ⧸ LinearMap.range f₁) _)
          LinearMap.id)) v) = 0 :=
  Prod.ext (fn_zero f₀ f₁ v.1) (fn_zero f₁ f₀ v.2)

theorem fn_hs (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁)
    (x : (((Y₀ ⧸ LinearMap.range f₀) × LinearMap.ker f₁) →ₗ[ℚ] E₀) ×
      (((Y₁ ⧸ LinearMap.range f₁) × LinearMap.ker f₀) →ₗ[ℚ] E₁))
    (hx : ((homMap (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)
        (LinearMap.id : E₀ →ₗ[ℚ] E₀)).prodMap
      (homMap (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ)
        (LinearMap.id : E₁ →ₗ[ℚ] E₁))) x = 0) :
    ∃ v, ((homMap ((LinearMap.ker f₁).subtype ∘ₗ LinearMap.snd ℚ (Y₀ ⧸ LinearMap.range f₀) _)
        (LinearMap.id : E₀ →ₗ[ℚ] E₀)).prodMap
        (homMap ((LinearMap.ker f₀).subtype ∘ₗ LinearMap.snd ℚ (Y₁ ⧸ LinearMap.range f₁) _)
          (LinearMap.id : E₁ →ₗ[ℚ] E₁))) v = x := by
  obtain ⟨v, hv⟩ := fn_surj f₀ f₁ x.1 (congrArg Prod.fst hx)
  obtain ⟨w, hw⟩ := fn_surj f₁ f₀ x.2 (congrArg Prod.snd hx)
  exact ⟨(v, w), Prod.ext hv hw⟩

theorem rk_fn (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁) :
    Module.rank ℚ (LinearMap.ker
      ((homMap ((LinearMap.ker f₁).subtype ∘ₗ LinearMap.snd ℚ (Y₀ ⧸ LinearMap.range f₀) _)
        (LinearMap.id : E₀ →ₗ[ℚ] E₀)).prodMap
        (homMap ((LinearMap.ker f₀).subtype ∘ₗ LinearMap.snd ℚ (Y₁ ⧸ LinearMap.range f₁) _)
          (LinearMap.id : E₁ →ₗ[ℚ] E₁)))) =
      Module.rank ℚ (_ ⧸ LinearMap.range
        ((homMap (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)
          (LinearMap.id : E₁ →ₗ[ℚ] E₁)).prodMap
        (homMap (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ)
          (LinearMap.id : E₀ →ₗ[ℚ] E₀)))) := by
  rw [rk_ker_prodMap, rk_coker_prodMap, rk_ker_homMapP, rk_ker_homMapP, rk_coker_homMap,
    rk_coker_homMap, add_comm]

end Comparison

/-- The comparison `E ∧ A → F(E ∧ Y → E ∧ C(f))`, over `E ∧ f`. -/
def sfc (E : Pq) {A Y : Pq} (f : A ⟶ Y) :
    (smashP.obj E).obj A ⟶
      fibP.obj (Arrow.mk ((smashP.obj E).map (coneInclP.app (Arrow.mk f)))) :=
  (toKc ((smashP.obj E).map (coneInclP.app (Arrow.mk f))).1
      ((smashP.obj E).map (coneInclP.app (Arrow.mk f))).2 ((smashP.obj E).map f).1
      (sm_hu f.1.hom f.2.hom) (rk_sm f.1.hom f.2.hom),
    toKc ((smashP.obj E).map (coneInclP.app (Arrow.mk f))).2
      ((smashP.obj E).map (coneInclP.app (Arrow.mk f))).1 ((smashP.obj E).map f).2
      (sm_hu f.2.hom f.1.hom) (rk_sm f.2.hom f.1.hom))

theorem sfc_proj (E : Pq) {A Y : Pq} (f : A ⟶ Y) :
    sfc E f ≫ fiberProjP.app _ = (smashP.obj E).map f :=
  Prod.hom_ext (toKc_proj _ _ _ (sm_hu f.1.hom f.2.hom) (rk_sm f.1.hom f.2.hom))
    (toKc_proj _ _ _ (sm_hu f.2.hom f.1.hom) (rk_sm f.2.hom f.1.hom))

theorem isIso_sfc (E : Pq) {A Y : Pq} (f : A ⟶ Y) : IsIso (sfc E f) :=
  (isIso_prod_iff Vq Vq).2
    ⟨isIso_toKc _ _ _ (sm_hu f.1.hom f.2.hom) (rk_sm f.1.hom f.2.hom) (sm_hs f.1.hom f.2.hom),
      isIso_toKc _ _ _ (sm_hu f.2.hom f.1.hom) (rk_sm f.2.hom f.1.hom) (sm_hs f.2.hom f.1.hom)⟩

/-- The comparison `F(S¹ ∧ A, E) → F(F(C(f), E) → F(Y, E))`, over `F(C(f) → S¹ ∧ A, E)`. -/
def ffc (E : Pq) {A Y : Pq} (f : A ⟶ Y) :
    (funcP.obj (Opposite.op (swapP.obj A))).obj E ⟶
      fibP.obj (Arrow.mk ((funcP.map (coneInclP.app (Arrow.mk f)).op).app E)) :=
  (toKc ((funcP.map (coneInclP.app (Arrow.mk f)).op).app E).1
      ((funcP.map (coneInclP.app (Arrow.mk f)).op).app E).2
      ((funcP.map (coneProjP.app (Arrow.mk f)).op).app E).1
      (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom),
    toKc ((funcP.map (coneInclP.app (Arrow.mk f)).op).app E).2
      ((funcP.map (coneInclP.app (Arrow.mk f)).op).app E).1
      ((funcP.map (coneProjP.app (Arrow.mk f)).op).app E).2
      (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom))

theorem ffc_proj (E : Pq) {A Y : Pq} (f : A ⟶ Y) :
    ffc E f ≫ fiberProjP.app _ = (funcP.map (coneProjP.app (Arrow.mk f)).op).app E :=
  Prod.hom_ext (toKc_proj _ _ _ (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom))
    (toKc_proj _ _ _ (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom))

theorem isIso_ffc (E : Pq) {A Y : Pq} (f : A ⟶ Y) : IsIso (ffc E f) :=
  (isIso_prod_iff Vq Vq).2
    ⟨isIso_toKc _ _ _ (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom) (fn_hs f.1.hom f.2.hom),
      isIso_toKc _ _ _ (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom) (fn_hs f.1.hom f.2.hom)⟩

/-- The instance: `KU_ℚ`-module spectra, i.e. ℤ/2-graded ℚ-vector spaces, with the smash
product over `KU_ℚ` (graded tensor product) and function spectra (graded linear maps):
`− ∧ X ⊣ F(X, −)`, `E ∧ KU_ℚ ≅ E`, smashing with / mapping out of `Σ^{k-m} KU_ℚ` shifts parity by
`k - m` naturally in `E`, and the comparison maps of a cofibre sequence `A → Y → C(f)` (over
`E ∧ f` and `F(C(f) → S¹ ∧ A, E)`) are isomorphisms (cofibre sequences split over a field).
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14 (`E`-homology `π_*(E ∧ X)`, `E`-cohomology through function
spectra); here `E` ranges over `KU_ℚ`-modules. -/
def periodicSmashData : periodicSetting.SmashData where
  smash := smashP
  func := funcP
  adj X := adjP X
  smashSphere := smashSphereP
  smashFree _ _ j := sfNat _ _ _ (bodd_sub' j _)
  funcFree _ _ j := ffNat _ _ _ (by rw [Int.bodd_add, bodd_one_add])
  smashFiberCone E _ _ f := sfc E f
  smashFiberCone_fiberProj E _ _ f := sfc_proj E f
  isIso_smashFiberCone := fun E {_ _} f j =>
    ((periodicSetting.trueHomotopy j).mapIso (@asIso _ _ _ _ (sfc E f) (isIso_sfc E f))).isIso_hom
  funcFiberCone E _ _ f := ffc E f
  funcFiberCone_fiberProj E _ _ f := ffc_proj E f
  isIso_funcFiberCone := fun E {_ _} f j =>
    ((periodicSetting.trueHomotopy j).mapIso (@asIso _ _ _ _ (ffc E f) (isIso_ffc E f))).isIso_hom

open SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity Opposite

/-- A `KU_ℚ`-module with both parts zero is a zero object. -/
theorem isZero_of_subsingleton (P : Pq) [Subsingleton P.1] [Subsingleton P.2] : IsZero P :=
  (IsZero.iff_id_eq_zero _).2 (Prod.hom_ext
    (ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
    (ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)))

/-- A `KU_ℚ`-module whose homotopy groups `π_0`, `π_1` vanish is a zero object. -/
theorem isZero_of_naive (P : Pq) (h₀ : IsZero ((periodicSetting.naive 0).obj P))
    (h₁ : IsZero ((periodicSetting.naive 1).obj P)) : IsZero P :=
  have : Subsingleton P.1 := AddCommGrpCat.subsingleton_of_isZero h₀
  have : Subsingleton P.2 := AddCommGrpCat.subsingleton_of_isZero h₁
  isZero_of_subsingleton P

/-- A `KU_ℚ`-module with both parts zero has no homotopy groups. -/
theorem isZero_naive_of_subsingleton (P : Pq) [Subsingleton P.1] [Subsingleton P.2] (k : ℤ) :
    IsZero ((periodicSetting.naive k).obj P) := by
  change IsZero (fgt.obj ((par (Int.bodd k)).obj P))
  cases Int.bodd k
  · exact @AddCommGrpCat.isZero_of_subsingleton _ (inferInstanceAs (Subsingleton P.1))
  · exact @AddCommGrpCat.isZero_of_subsingleton _ (inferInstanceAs (Subsingleton P.2))

/-- The mapping cone of a map `f` with `π_*(f)` invertible has no naive groups. -/
theorem isZero_naive_cone {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) {A B : C}
    (f : A ⟶ B) (hf : ∀ j, IsIso ((S.naive j).map f)) (hf' : ∀ j, IsIso ((S.naive j).map
      (S.susp.map f))) (k : ℤ) : IsZero ((S.naive k).obj (S.cone.obj (Arrow.mk f))) := by
  have hE := S.exact_naive_cone k f
  have h₀ : (S.naive k).map (S.coneIncl.app (Arrow.mk f)) = 0 :=
    (hE.exact 0).epi_f_iff.1 (by have := hf k; exact (inferInstance : Epi ((S.naive k).map f)))
  have : Mono ((S.naive k).map (S.coneProj.app (Arrow.mk f))) := (hE.exact 1).mono_g_iff.2 h₀
  have h₁ : (S.naive k).map (S.coneProj.app (Arrow.mk f)) = 0 :=
    (hE.exact 2).mono_g_iff.1 (by
      have := hf' k; exact (inferInstance : Mono ((S.naive k).map (S.susp.map f))))
  exact IsZero.of_mono_eq_zero _ h₁

/-- `C(f) → S¹ ∧ A` is invertible on naive groups when `B` and `S¹ ∧ B` have none. -/
theorem isIso_naive_coneProj {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)
    {A B : C} (f : A ⟶ B) (hB : ∀ j, IsZero ((S.naive j).obj B))
    (hB' : ∀ j, IsZero ((S.naive j).obj (S.susp.obj B))) (k : ℤ) :
    IsIso ((S.naive k).map (S.coneProj.app (Arrow.mk f))) := by
  have hE := S.exact_naive_cone k f
  have : Mono ((S.naive k).map (S.coneProj.app (Arrow.mk f))) :=
    (hE.exact 1).mono_g_iff.2 ((hB k).eq_of_src _ _)
  have : Epi ((S.naive k).map (S.coneProj.app (Arrow.mk f))) :=
    (hE.exact 2).epi_f_iff.2 ((hB' k).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The zero `KU_ℚ`-module. -/
abbrev zeroP : Pq := (ModuleCat.of ℚ PUnit, ModuleCat.of ℚ PUnit)

/-- The skeleta of the two-cell complex `C(q)`: `KU_ℚ` in dimension `0`, zero elsewhere. -/
def twoCellObj (n : ℤ) : Pq := if n = 0 then periodicSetting.sphere else zeroP

/-- The skeleta of `C(q)` away from dimension `0` are zero. -/
theorem isZero_twoCellObj {n : ℤ} (hn : n ≠ 0) : IsZero (twoCellObj n) := by
  rw [twoCellObj, if_neg hn]
  exact isZero_of_subsingleton _

/-- The skeleta of `C(q)` away from dimension `0` have no homotopy groups, smashed with
any `E`. -/
theorem isZero_naive_smash_twoCellObj (E : Pq) {n : ℤ} (hn : n ≠ 0) (k : ℤ) :
    IsZero ((periodicSetting.naive k).obj ((smashP.obj E).obj (twoCellObj n))) := by
  rw [twoCellObj, if_neg hn]
  have : Subsingleton ((smashP.obj E).obj zeroP).1 :=
    ⟨fun a b => Prod.ext ((tmul_punit_eq_zero a.1).trans (tmul_punit_eq_zero b.1).symm)
      ((tmul_punit_eq_zero a.2).trans (tmul_punit_eq_zero b.2).symm)⟩
  have : Subsingleton ((smashP.obj E).obj zeroP).2 :=
    ⟨fun a b => Prod.ext ((tmul_punit_eq_zero a.1).trans (tmul_punit_eq_zero b.1).symm)
      ((tmul_punit_eq_zero a.2).trans (tmul_punit_eq_zero b.2).symm)⟩
  exact isZero_naive_of_subsingleton _ k

/-- The skeletal maps of `C(q)`: identities, and zero between distinct dimensions. -/
def twoCellMap (m n : ℤ) : twoCellObj m ⟶ twoCellObj n :=
  if h : m = n then eqToHom (congrArg twoCellObj h) else 0

/-- The skeleta of `C(q)` as a functor `ℤ ⥤ Pq`. -/
def twoCellSkeleton : ℤ ⥤ Pq where
  obj := twoCellObj
  map {m n} _ := twoCellMap m n
  map_id n := by simp [twoCellMap]
  map_comp {m n p} f g := by
    have h₁ := leOfHom f
    have h₂ := leOfHom g
    by_cases hmn : m = n
    · subst hmn
      by_cases hmp : m = p
      · subst hmp
        simp [twoCellMap]
      · simp [twoCellMap, hmp]
    · have hmp : m ≠ p := fun h => hmn (by omega)
      simp [twoCellMap, hmn, hmp]

/-- Multiplication by `q` on `KU_ℚ`. -/
def qMul (q : ℚ) : periodicSetting.sphere ⟶ periodicSetting.sphere :=
  (ModuleCat.ofHom (q • LinearMap.id), ModuleCat.ofHom (q • LinearMap.id))

/-- `q` then `q'` is `q' q`. -/
theorem qMul_comp_qMul (q q' : ℚ) : qMul q ≫ qMul q' = qMul (q' * q) :=
  Prod.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x => by
    change q' • q • x = (q' * q) • x
    rw [smul_smul])) (ModuleCat.hom_ext (LinearMap.ext fun x => by
    change q' • q • x = (q' * q) • x
    rw [smul_smul]))

/-- `1` is the identity. -/
theorem qMul_one : qMul 1 = 𝟙 _ :=
  Prod.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x => one_smul ℚ x))
    (ModuleCat.hom_ext (LinearMap.ext fun x => one_smul ℚ x))

/-- Multiplication by `q ≠ 0` is invertible. -/
theorem isIso_qMul {q : ℚ} (hq : q ≠ 0) : IsIso (qMul q) :=
  ⟨qMul q⁻¹, by rw [qMul_comp_qMul, inv_mul_cancel₀ hq, qMul_one],
    by rw [qMul_comp_qMul, mul_inv_cancel₀ hq, qMul_one]⟩

/-- The attaching map `φₙ : F_m S⁰ → C(q)⁽ⁿ⁻¹⁾` of the `n`-cell: `q : KU_ℚ → KU_ℚ` for `n = 1`,
`0` otherwise. -/
def twoCellAttach (q : ℚ) (n : ℤ) :
    periodicSetting.free (mooreLevel n) 0 ⟶ twoCellObj (n - 1) :=
  if h : n = 1 then
    eqToHom (by subst h; rfl) ≫ qMul q ≫ eqToHom (by subst h; simp [twoCellObj])
  else 0

/-- `φ₁ = q` is invertible for `q ≠ 0`. -/
theorem isIso_twoCellAttach_one {q : ℚ} (hq : q ≠ 0) : IsIso (twoCellAttach q 1) := by
  rw [twoCellAttach, dif_pos rfl]
  have := isIso_qMul hq
  infer_instance

/-- The cone of `φ₁ = q` is zero (`C(q) ≃ 0`). -/
theorem isZero_cone_twoCellAttach_one {q : ℚ} (hq : q ≠ 0) :
    IsZero (periodicSetting.cone.obj (Arrow.mk (twoCellAttach q 1))) := by
  have := isIso_twoCellAttach_one hq
  exact isZero_of_naive _ (isZero_naive_cone periodicSetting _ (fun _ => inferInstance)
    (fun _ => inferInstance) 0) (isZero_naive_cone periodicSetting _ (fun _ => inferInstance)
    (fun _ => inferInstance) 1)

/-- The cone projection `C(φ₀) → S¹ ∧ F_1 S⁰` is invertible (`φ₀ : F_1 S⁰ → 0`). -/
theorem isIso_coneProj_twoCellAttach_zero (q : ℚ) :
    IsIso (periodicSetting.coneProj.app (Arrow.mk (twoCellAttach q 0))) := by
  have hz : IsZero (twoCellObj (0 - 1)) := isZero_twoCellObj (by norm_num)
  have : Subsingleton (twoCellObj (0 - 1)).1 := by
    rw [twoCellObj, if_neg (by norm_num)]; infer_instance
  have : Subsingleton (twoCellObj (0 - 1)).2 := by
    rw [twoCellObj, if_neg (by norm_num)]; infer_instance
  have : Subsingleton (swapP.obj (twoCellObj (0 - 1))).1 :=
    inferInstanceAs (Subsingleton (twoCellObj (0 - 1)).2)
  have : Subsingleton (swapP.obj (twoCellObj (0 - 1))).2 :=
    inferInstanceAs (Subsingleton (twoCellObj (0 - 1)).1)
  exact periodicSetting.stableEquivalence_of_isIso_naive _ (isIso_naive_coneProj periodicSetting _
    (isZero_naive_of_subsingleton _) (isZero_naive_of_subsingleton (swapP.obj _)))

/-- Degenerate witness (cancelling cells, `X = 0`) of `OneCellCWStructure` jointly with
`SmashData`: the two-cell complex `C(q)`, `0 ≠ q ∈ ℚ`, over `KU_ℚ` (the setting `periodicSetting`
of `periodicSmashData`): cells in dimensions `0` and `1`, skeleta `0` below `0`, `KU_ℚ` at `0` and
`0` from `1` on; the `0`-cell attached along `0 : F_1 S⁰ → 0`, the `1`-cell along
`φ₁ = q : F_0 S⁰ = KU_ℚ → KU_ℚ`, invertible, so the two cells cancel, `C(φ₁) ≅ 0` and `X = 0`.
Every skeletal map is `0` or `𝟙`, and the cone fields hold because a zero object is involved.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14 (a CW spectrum with one cell in each dimension of `I`). -/
def twoCell (q : ℚ) (hq : q ≠ 0) : periodicSetting.OneCellCWStructure zeroP where
  cells := {0, 1}
  skeleton := twoCellSkeleton
  ι := { app := fun _ => 0, naturality := fun _ _ _ => by simp }
  isColimit :=
    { desc := fun _ => 0
      fac := fun s n => by
        by_cases hn : n = 0
        · subst hn
          rw [← s.w (homOfLE (by norm_num : (0 : ℤ) ≤ 1))]
          change 0 ≫ 0 = twoCellMap 0 1 ≫ s.ι.app 1
          rw [twoCellMap, dif_neg (by norm_num)]
          exact zero_comp.trans zero_comp.symm
        · exact (isZero_twoCellObj hn).eq_of_src _ _
      uniq := fun _ _ _ => (isZero_of_subsingleton zeroP).eq_of_src _ _ }
  eq_zero_of_cone c n := by
    by_cases hn : n = 0
    · subst hn
      rw [← c.w (homOfLE (by norm_num : (-1 : ℤ) ≤ 0))]
      change c.π.app (-1) ≫ twoCellMap (-1) 0 = 0
      rw [twoCellMap, dif_neg (by norm_num)]
      exact comp_zero
    · exact (isZero_twoCellObj hn).eq_of_tgt _ _
  level := mooreLevel
  sphereDim _ := 0
  sphereDim_sub_level n h := by
    rcases h with rfl | rfl <;> simp [mooreLevel]
  attach n _ := twoCellAttach q n
  coneIso n h := by
    by_cases h1 : n = 1
    · subst h1
      exact IsZero.iso (isZero_cone_twoCellAttach_one hq)
        (isZero_twoCellObj (by norm_num : (1 : ℤ) ≠ 0))
    · obtain rfl : n = 0 := h.resolve_right h1
      exact @asIso _ _ _ _ (periodicSetting.coneProj.app (Arrow.mk (twoCellAttach q 0)))
        (isIso_coneProj_twoCellAttach_zero q) ≪≫
          eqToIso (by show _ = twoCellObj 0; exact (if_pos rfl).symm)
  coneIncl_comp_coneIso n h := by
    by_cases hn : n = 0
    · subst hn
      exact (isZero_twoCellObj (by norm_num)).eq_of_src _ _
    · exact (isZero_twoCellObj hn).eq_of_tgt _ _
  isIso_of_not_mem n h := by
    have h₀ : IsZero (twoCellSkeleton.obj n) := isZero_twoCellObj fun e => h (Or.inl e)
    have h₁ : IsZero (twoCellSkeleton.obj (n - 1)) := isZero_twoCellObj fun e =>
      h (Or.inr (show n = 1 by omega))
    exact ⟨h₀.to_ _, h₁.eq_of_src _ _, h₀.eq_of_src _ _⟩

/-- The `1`-cell of the degenerate witness `twoCell`: it is attached along `φ₁ = q`, an
isomorphism `KU_ℚ → KU_ℚ` (so not zero, `KU_ℚ` being non-zero), with cone `C(φ₁) ≅ 0`. Fails for a
degenerate attaching map (`q = 0`, or the zero map of the one-cell sphere).
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem isIso_twoCell_attach_one {q : ℚ} (hq : q ≠ 0) :
    IsIso ((twoCell q hq).attach 1 (Or.inr rfl)) :=
  isIso_twoCellAttach_one hq

/-- Test (the homological AHSS of `C(q)` with coefficients in any `KU_ℚ`-module `E`):
`E^1_{1,t} ≅ π_t E ≅ E^1_{0,t}` and `d_1 : E^1_{1,t} → E^1_{0,t}` is bijective (so `E^2 = 0`, as
`C(q) ≃ 0` forces). Fails for `d_1 = 0` (then `d_1` is not injective for `E = KU_ℚ`, `t = 0`, where
`E^1_{1,0} ≅ ℚ`), for a differential indexed off the cell filtration, or for a tower forgetting
`E`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem bijective_twoCell_homologicalDifferential {q : ℚ} (hq : q ≠ 0) (E : Pq) (t : ℤ) :
    Function.Bijective
      ((twoCell q hq).homologicalDifferential periodicSmashData E 1 1 t) := by
  let T := (twoCell q hq).homologyTower periodicSmashData E
  have hΩ : ∀ n, periodicSetting.IsOmegaSpectrum (T.tower.obj (op n)) := fun _ => trivial
  have hd := bijective_differential_one T (1 - 1) t (isIso_boundaryLift_one T hΩ (1 - 1) t
    (fun j => isZero_naive_smash_twoCellObj E (n := -(1 - 1 - 1)) (by norm_num) j)
    (fun j => isZero_naive_smash_twoCellObj E (n := -(1 - 1 + 1 + 1 - 1)) (by norm_num) j))
  simp only [HomotopySetting.OneCellCWStructure.homologicalDifferential, AddMonoidHom.coe_comp,
    AddEquiv.coe_toAddMonoidHom]
  exact (AddEquiv.bijective _).comp hd

/-- The degenerate case of the definition, `X = 0`, cancelling cells: for the two-cell complex `C(q)`,
`0 ≠ q ∈ ℚ`, over `KU_ℚ` with `periodicSmashData`, `E^1_{0,t} ≅ π_t E`, `E^1_{1,t} ≅ π_t E`, and
`d_1 : E^1_{1,t} → E^1_{0,t}` is an isomorphism. Fails for a `d_1` that is zero or not induced by
`φ₁`, and for an `E^1` that does not read the cells.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem twoCell_test {q : ℚ} (hq : q ≠ 0) (E : Pq) (t : ℤ) :
    Nonempty ((twoCell q hq).homologicalPage periodicSmashData E 1 0 t ≃+
        (periodicSetting.trueHomotopy t).obj E) ∧
      Nonempty ((twoCell q hq).homologicalPage periodicSmashData E 1 1 t ≃+
        (periodicSetting.trueHomotopy t).obj E) ∧
      Function.Bijective ((twoCell q hq).homologicalDifferential periodicSmashData E 1 1 t) :=
  ⟨nonempty_homologicalPage_one_equiv _ _ E 0 t (Or.inl rfl),
    nonempty_homologicalPage_one_equiv _ _ E 1 t (Or.inr rfl),
    bijective_twoCell_homologicalDifferential hq E t⟩

/-- Test (`d_1 ≠ 0`): on `C(q)` with coefficients `E = KU_ℚ`, the differential
`d_1 : E^1_{1,0} → E^1_{0,0}` is not zero, since `E^1_{1,0} ≅ π_0 KU_ℚ = ℚ` and `d_1` is injective.
Fails for `d_1 = 0`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem twoCell_homologicalDifferential_ne_zero {q : ℚ} (hq : q ≠ 0) :
    (twoCell q hq).homologicalDifferential periodicSmashData periodicSetting.sphere 1 1 0 ≠ 0 := by
  intro h
  have hb := bijective_twoCell_homologicalDifferential hq periodicSetting.sphere 0
  obtain ⟨e⟩ := nonempty_homologicalPage_one_equiv (twoCell q hq) periodicSmashData
    periodicSetting.sphere 1 0 (Or.inr rfl)
  have := isIso_comparison_app (S := periodicSetting) 0 (A := periodicSetting.sphere) trivial
  let c := (asIso ((periodicSetting.comparison 0).app
    periodicSetting.sphere)).addCommGroupIsoToAddEquiv
  let x : (periodicSetting.naive 0).obj periodicSetting.sphere := (1 : ℚ)
  have hx : x ≠ 0 := (one_ne_zero : (1 : ℚ) ≠ 0)
  have hz : e.symm (c x) ≠ 0 := by simpa using hx
  refine hz (hb.1 ?_)
  rw [h, map_zero]
  rfl

end Periodic

end HT.Witnesses.AlgebraicTopology.SpectralSequence.AtiyahHirzebruch
