import Canon.AlgebraicTopology.Spectrum.Symmetric.GradedHom
import Canon.AlgebraicTopology.Spectrum.Symmetric.GradedHom.Sanity
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Topology.CWComplex.Classical.Finite

open CategoryTheory Limits MonoidalCategory SymmetricSpectrum

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.GradedHom

/-- `ℚ`-vector spaces. -/
abbrev V : Type 1 := ModuleCat.{0} ℚ

/-- ℤ-graded `ℚ`-vector spaces. -/
abbrev G : Type 1 := GradedObject ℤ V

/-- `− ⊗ X` preserves colimits (it is `X ⊗ −` through the braiding). -/
instance (X : V) : PreservesColimitsOfSize.{0, 0} ((curriedTensor V).flip.obj X) :=
  preservesColimits_of_natIso (show (curriedTensor V).obj X ≅ (curriedTensor V).flip.obj X from
    NatIso.ofComponents (fun Y => β_ X Y) (fun g => by simp [curriedTensor]))

instance (X₁ X₂ X₃ : G) : GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃ :=
  fun _ _ => inferInstance

instance (X₁ X₂ X₃ : G) : GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃ :=
  fun _ _ => inferInstance

instance (X₁ X₂ X₃ X₄ : G) : GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄ :=
  fun _ _ => inferInstance

/-- Transport along an equality of degrees. -/
def tr (X : G) {a b : ℤ} (h : a = b) : X a ⟶ X b := eqToHom (congrArg X h)

theorem tr_naturality {X Y : G} (f : X ⟶ Y) {a b : ℤ} (h : a = b) :
    tr X h ≫ f b = f a ≫ tr Y h := by
  subst h
  simp [tr]

/-- A morphism of graded objects, read in degree `k`. -/
theorem app_eq {X Y : G} {f g : X ⟶ Y} (h : f = g) (k : ℤ) : f k = g k := by
  rw [h]

/-- The shift `k ↦ 1 + k` of degrees. -/
def sh : ℤ ≃ ℤ where
  toFun k := 1 + k
  invFun k := k - 1
  left_inv k := by simp
  right_inv k := by simp

/-- The shift equivalence: `(S¹ ∧ X)_k = X_{k-1}`, inverse `(ΩX)_k = X_{1+k}`. -/
def shiftEquiv : G ≌ G := GradedObject.comapEquiv V sh

/-- `S¹ ∧ −`. -/
abbrev susp : G ⥤ G := shiftEquiv.functor

/-- `Ω`. -/
abbrev loop : G ⥤ G := shiftEquiv.inverse

theorem unit_app (X : G) (k : ℤ) (h : k = 1 + k - 1) : shiftEquiv.unit.app X k = tr X h := by
  simp [shiftEquiv, GradedObject.comapEquiv, Equivalence.unit, GradedObject.comapEq,
    Pi.comapComp, tr]
  rfl

/-- `π̂_k X = X_k`. -/
abbrev naive (k : ℤ) : G ⥤ AddCommGrpCat.{0} :=
  GradedObject.eval k ⋙ forget₂ V AddCommGrpCat.{0}

/-- `ker a × coker b`. -/
def kc {A B C D : V} (a : A ⟶ B) (b : C ⟶ D) : V :=
  ModuleCat.of ℚ (LinearMap.ker a.hom × (D ⧸ LinearMap.range b.hom))

/-- The map `ker a × coker b → ker a' × coker b'` of compatible squares. -/
def kcMap {A B C D A' B' C' D' : V} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : kc a b ⟶ kc a' b' :=
  ModuleCat.ofHom (LinearMap.prodMap
    ((p.hom.comp (LinearMap.ker a.hom).subtype).codRestrict (LinearMap.ker a'.hom) fun x => by
      change a'.hom (p.hom x.1) = 0
      rw [← ModuleCat.comp_apply, ← hp, ModuleCat.comp_apply, LinearMap.mem_ker.1 x.2,
        map_zero])
    ((LinearMap.range b.hom).mapQ (LinearMap.range b'.hom) s.hom fun _ ⟨x, hx⟩ =>
      ⟨r.hom x, by rw [← hx, ← ModuleCat.comp_apply, ← hr, ModuleCat.comp_apply]⟩))

/-- `coker a × ker b`. -/
def ck {A B C D : V} (a : A ⟶ B) (b : C ⟶ D) : V :=
  ModuleCat.of ℚ ((B ⧸ LinearMap.range a.hom) × LinearMap.ker b.hom)

/-- The map `coker a × ker b → coker a' × ker b'` of compatible squares. -/
def ckMap {A B C D A' B' C' D' : V} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : ck a b ⟶ ck a' b' :=
  ModuleCat.ofHom (LinearMap.prodMap
    ((LinearMap.range a.hom).mapQ (LinearMap.range a'.hom) q.hom fun _ ⟨x, hx⟩ =>
      ⟨p.hom x, by rw [← hx, ← ModuleCat.comp_apply, ← hp, ModuleCat.comp_apply]⟩)
    ((r.hom.comp (LinearMap.ker b.hom).subtype).codRestrict (LinearMap.ker b'.hom) fun x => by
      change b'.hom (r.hom x.1) = 0
      rw [← ModuleCat.comp_apply, ← hr, ModuleCat.comp_apply, LinearMap.mem_ker.1 x.2,
        map_zero]))

/-- The inclusion `D → coker b → ker a × coker b`. -/
def kcIncl {A B C D : V} (a : A ⟶ B) (b : C ⟶ D) : D ⟶ kc a b :=
  ModuleCat.ofHom ((LinearMap.inr ℚ _ _).comp (LinearMap.range b.hom).mkQ)

/-- The projection `ker a × coker b → A`. -/
def kcProj {A B C D : V} (a : A ⟶ B) (b : C ⟶ D) : kc a b ⟶ A :=
  ModuleCat.ofHom ((LinearMap.ker a.hom).subtype.comp (LinearMap.fst ℚ _ _))

/-- The inclusion `B → coker a → coker a × ker b`. -/
def ckIncl {A B C D : V} (a : A ⟶ B) (b : C ⟶ D) : B ⟶ ck a b :=
  ModuleCat.ofHom ((LinearMap.inl ℚ _ _).comp (LinearMap.range a.hom).mkQ)

/-- The projection `coker a × ker b → C`. -/
def ckProj {A B C D : V} (a : A ⟶ B) (b : C ⟶ D) : ck a b ⟶ C :=
  ModuleCat.ofHom ((LinearMap.ker b.hom).subtype.comp (LinearMap.snd ℚ _ _))

/-- A commutative square carries `range a` into `range b`. -/
theorem range_le {A B C D : V} {a : A ⟶ B} {b : C ⟶ D} (r : A ⟶ C) (s : B ⟶ D)
    (hr : a ≫ s = r ≫ b) : LinearMap.range a.hom ≤ (LinearMap.range b.hom).comap s.hom :=
  fun _ ⟨y, hy⟩ => ⟨r.hom y, (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hr) y).symm.trans
    (congrArg s.hom hy)⟩

/-- The homotopy fibre `F(f)_k = ker f_k × coker f_{1+k}`. -/
def fib (f : Arrow G) : G := fun k => kc (f.hom k) (f.hom (1 + k))

/-- The homotopy fibre on arrows. -/
def fibFunctor : Arrow G ⥤ G where
  obj := fib
  map φ := fun k => kcMap (φ.left k) (φ.right k) (φ.left (1 + k)) (φ.right (1 + k))
    (app_eq (Arrow.w φ) k).symm (app_eq (Arrow.w φ) _).symm
  map_id _ := funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y⟩ => by
    induction y using Submodule.Quotient.induction_on
    rfl)
  map_comp _ _ := funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y⟩ => by
    induction y using Submodule.Quotient.induction_on
    rfl)

/-- The mapping cone `C(f)_k = coker f_k × ker f_{k-1}`. -/
def cone (f : Arrow G) : G := fun k => ck (f.hom k) (f.hom (k - 1))

/-- The mapping cone on arrows. -/
def coneFunctor : Arrow G ⥤ G where
  obj := cone
  map φ := fun k => ckMap (φ.left k) (φ.right k) (φ.left (k - 1)) (φ.right (k - 1))
    (app_eq (Arrow.w φ) k).symm (app_eq (Arrow.w φ) _).symm
  map_id _ := funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun ⟨y, _⟩ => by
    induction y using Submodule.Quotient.induction_on
    rfl)
  map_comp _ _ := funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun ⟨y, _⟩ => by
    induction y using Submodule.Quotient.induction_on
    rfl)

/-- The inclusion `i : ΩY → F(f)`, `y ↦ (0, [y])`. -/
def fiberIncl : Arrow.rightFunc ⋙ loop ⟶ fibFunctor where
  app f := fun k => kcIncl (f.hom k) (f.hom (1 + k))
  naturality _ _ _ := funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
    Prod.ext (Subtype.ext (map_zero _).symm) rfl)

/-- The projection `p : F(f) → X`, `(x, c) ↦ x`. -/
def fiberProj : fibFunctor ⟶ Arrow.leftFunc where
  app f := fun k => kcProj (f.hom k) (f.hom (1 + k))
  naturality _ _ _ := funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The inclusion `Y → C(f)`, `y ↦ ([y], 0)`. -/
def coneIncl : Arrow.rightFunc ⟶ coneFunctor where
  app f := fun k => ckIncl (f.hom k) (f.hom (k - 1))
  naturality _ _ _ := funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
    Prod.ext rfl (Subtype.ext (map_zero _).symm))

/-- The projection `C(f) → S¹ ∧ X`, `(c, x) ↦ x`. -/
def coneProj : coneFunctor ⟶ Arrow.leftFunc ⋙ susp where
  app f := fun k => ckProj (f.hom k) (f.hom (k - 1))
  naturality _ _ _ := funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Transport of kernels along an equality of degrees. -/
def kerTr {X Y : G} (f : X ⟶ Y) {a b : ℤ} (h : a = b) :
    LinearMap.ker (f a).hom →ₗ[ℚ] LinearMap.ker (f b).hom :=
  ((tr X h).hom.comp (LinearMap.ker (f a).hom).subtype).codRestrict _ fun x => by
    subst h
    simp [tr]

theorem kerTr_kerTr {X Y : G} (f : X ⟶ Y) {a b : ℤ} (h : a = b) (h' : b = a)
    (x : LinearMap.ker (f a).hom) : kerTr f h' (kerTr f h x) = x := by
  subst h
  rfl

/-- `F(f)_k → (Ω C(f))_k`, `(x, c) ↦ (-c, x)`. -/
def fiberToLoopConeApp (f : Arrow G) (k : ℤ) :
    kc (f.hom k) (f.hom (1 + k)) ⟶ ck (f.hom (1 + k)) (f.hom (1 + k - 1)) :=
  ModuleCat.ofHom (LinearMap.prod ((-LinearMap.id).comp (LinearMap.snd ℚ _ _))
    ((kerTr f.hom (show k = 1 + k - 1 by omega)).comp (LinearMap.fst ℚ _ _)))

/-- The inverse of `fiberToLoopConeApp`, `(c, x) ↦ (x, -c)`. -/
def fiberToLoopConeInv (f : Arrow G) (k : ℤ) :
    ck (f.hom (1 + k)) (f.hom (1 + k - 1)) ⟶ kc (f.hom k) (f.hom (1 + k)) :=
  ModuleCat.ofHom (LinearMap.prod
    ((kerTr f.hom (show 1 + k - 1 = k by omega)).comp (LinearMap.snd ℚ _ _))
    ((-LinearMap.id).comp (LinearMap.fst ℚ _ _)))

/-- The comparison `F(f) → Ω C(f)`. -/
def fiberToLoopCone : fibFunctor ⟶ coneFunctor ⋙ loop where
  app f := fun k => fiberToLoopConeApp f k
  naturality f g φ := funext fun k => ModuleCat.hom_ext (LinearMap.ext fun ⟨x, c⟩ => by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact (LinearMap.map_neg (Submodule.mapQ _ _ (φ.right (1 + k)).hom
        (range_le (φ.left (1 + k)) (φ.right (1 + k)) (app_eq (Arrow.w φ) (1 + k)).symm)) c).symm
    · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (tr_naturality φ.left (show k = 1 + k - 1 by omega))) x.1).symm)

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂ {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D) (w : ∀ x, b (a x) = 0)
    (h : ∀ y, b y = 0 → ∃ x, a x = y) : (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃)
    (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact) (h₂ : (ComposableArrows.mk₂ b c).Exact)
    (h₃ : (ComposableArrows.mk₂ c d).Exact) : (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

/-- The part of `ℚ` in degree `j` of `F_m Sⁿ`: all of `ℚ` if `j = n - m`, else `0`. -/
def freeSub (m n : ℕ) (j : ℤ) : Submodule ℚ ℚ where
  carrier := {z | j ≠ (n : ℤ) - m → z = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  smul_mem' c _ ha h := by rw [ha h, smul_zero]

/-- The free spectrum `F_m Sⁿ`: `ℚ` in degree `n - m`, `0` elsewhere. -/
def free (m n : ℕ) : G := fun j => ModuleCat.of ℚ (freeSub m n j)

/-- The generator `1` of `(F_m Sⁿ)_{n-m} = ℚ`. -/
def freeGen (m n : ℕ) : freeSub m n ((n : ℤ) - m) := ⟨1, fun h => absurd rfl h⟩

/-- The map `F_m Sⁿ → X` classifying `x ∈ X_{n-m}`. -/
def freeMap (m n : ℕ) (X : G) (x : X ((n : ℤ) - m)) : free m n ⟶ X := fun j =>
  ModuleCat.ofHom (if h : j = (n : ℤ) - m then
    (LinearMap.toSpanSingleton ℚ (X j) ((tr X h.symm).hom x)).comp (freeSub m n j).subtype
    else 0)

theorem freeMap_gen (m n : ℕ) (X : G) (x : X ((n : ℤ) - m)) :
    (freeMap m n X x ((n : ℤ) - m)).hom (freeGen m n) = x := by
  simp [freeMap, freeGen, tr]
  exact one_smul ℚ x

/-- `F_m Sⁿ` represents `X ↦ X_{n-m}` by evaluation at the generator. -/
theorem free_bijective (m n : ℕ) (Y : G) :
    Function.Bijective (fun f : free m n ⟶ Y => (f ((n : ℤ) - m)).hom (freeGen m n)) := by
  refine ⟨fun f g h => funext fun j => ModuleCat.hom_ext (LinearMap.ext fun (z : freeSub m n j) =>
    ?_),
    fun y => ⟨freeMap m n Y y, freeMap_gen m n Y y⟩⟩
  by_cases hj : j = (n : ℤ) - m
  · subst hj
    have hz : z = (z : ℚ) • freeGen m n := Subtype.ext (by simp [freeGen])
    calc (f ((n : ℤ) - m)).hom z = (f ((n : ℤ) - m)).hom ((z : ℚ) • freeGen m n) := congrArg _ hz
      _ = (z : ℚ) • (f ((n : ℤ) - m)).hom (freeGen m n) := LinearMap.map_smul _ _ _
      _ = (z : ℚ) • (g ((n : ℤ) - m)).hom (freeGen m n) := congrArg _ h
      _ = (g ((n : ℤ) - m)).hom ((z : ℚ) • freeGen m n) := (LinearMap.map_smul _ _ _).symm
      _ = (g ((n : ℤ) - m)).hom z := congrArg _ hz.symm
  · have hz : z = 0 := Subtype.ext (z.2 hj)
    exact (congrArg _ hz).trans ((map_zero _).trans ((map_zero _).symm.trans
      (congrArg _ hz.symm)))

/-- The rational graded model of the homotopy setting (see the module doc). -/
def gradedSetting : HomotopySetting.{0} G where
  naive := naive
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f h := by
    have : ∀ k, IsIso (f k) := fun k =>
      have : IsIso ((forget₂ V AddCommGrpCat.{0}).map (f k)) := h k
      isIso_of_reflects_iso (f k) (forget₂ V AddCommGrpCat.{0})
    exact (GradedObject.isIso_of_isIso_apply f : IsIso f)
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
    { app := fun X => (forget₂ V AddCommGrpCat.{0}).map (tr X (show k = 1 + k - 1 by omega))
      naturality := fun X Y f => by
        change (forget₂ V AddCommGrpCat.{0}).map (f k) ≫
            (forget₂ V AddCommGrpCat.{0}).map (tr Y (show k = 1 + k - 1 by omega)) =
          (forget₂ V AddCommGrpCat.{0}).map (tr X (show k = 1 + k - 1 by omega)) ≫
            (forget₂ V AddCommGrpCat.{0}).map (f (1 + k - 1))
        rw [← Functor.map_comp, ← Functor.map_comp, tr_naturality] }
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app k X := by
    change _ ≫ 𝟙 _ = (forget₂ V AddCommGrpCat.{0}).map (shiftEquiv.unit.app X k)
    exact (Category.comp_id _).trans
      (congrArg (forget₂ V AddCommGrpCat.{0}).map (unit_app X k (by omega)).symm)
  free := free
  freeClass m n X f := (f ((n : ℤ) - m)).hom (freeGen m n)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective m n X _ := (free_bijective m n X).2
  sphere := free 0 0
  sphereIso := Iso.refl _
  fiber := fibFunctor
  fiberIncl := fiberIncl
  fiberProj := fiberProj
  exact_naive_fiber k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _ (fun x => x.1.2) (fun y hy => ⟨(⟨y, hy⟩, 0), rfl⟩)
    · exact exact_mk₂ _ _
        (fun x => Prod.ext rfl ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))
        (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.2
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
        (fun x => Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩) rfl)
        (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.1
        exact ⟨y, Prod.ext hy (Subtype.ext hz.symm)⟩)
    · exact exact_mk₂ _ _ (fun x => x.2.2) (fun y hy => ⟨(0, ⟨y, hy⟩), rfl⟩)
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (coneFunctor.map φ))
  fiberToLoopCone := fiberToLoopCone
  stableEquivalence_fiberToLoopCone f := by
    have : ∀ k, IsIso ((fiberToLoopCone.app f) k) := fun k =>
      ⟨fiberToLoopConeInv f k, ModuleCat.hom_ext (LinearMap.ext fun ⟨x, c⟩ =>
        Prod.ext (kerTr_kerTr _ _ _ x) (neg_neg c)), ModuleCat.hom_ext (LinearMap.ext
          fun ⟨c, x⟩ => Prod.ext (neg_neg c) (kerTr_kerTr _ _ _ x))⟩
    exact (GradedObject.isIso_of_isIso_apply (fiberToLoopCone.app f) : IsIso _)
  map_fiberIncl_comp_fiberToLoopCone k f := by
    ext y
    exact Prod.ext rfl (Subtype.ext ((map_zero _).trans neg_zero.symm))
  map_fiberToLoopCone_comp_loop_map_coneProj k f := by
    ext x
    change (tr f.left (show k = 1 + k - 1 by omega)).hom x.1.1 =
      (shiftEquiv.unit.app f.left k).hom x.1.1
    rw [unit_app f.left k (by omega)]
    rfl

/-- The identity of `G` is a localization at the isomorphisms, the stable equivalences. -/
instance : (𝟭 G).IsLocalization gradedSetting.stableEquivalence :=
  inferInstanceAs ((𝟭 G).IsLocalization (MorphismProperty.isomorphisms G))

/-- The pairing `X_k × Y_l → (X ⊗ Y)_{k+l}`, `(x, y) ↦ x ⊗ y` in the summand `(k, l)`. -/
def pairing (k l : ℤ) (X Y : G) : X k →+ Y l →+ (X ⊗ Y) (k + l) :=
  AddMonoidHom.mk' (fun x => ((TensorProduct.mk ℚ (X k) (Y l)).compr₂
      (GradedObject.Monoidal.ιTensorObj X Y k l (k + l) rfl).hom x).toAddMonoidHom)
    fun a b => by
      ext y
      simp

/-- The unit `𝕊 = F₀S⁰ = ℚ[0]` in degree `j`: `ℚ` for `j = 0`, initial otherwise. -/
def unitIsoApp (j : ℤ) : free 0 0 j ≅ (𝟙_ G) j := by
  by_cases h : j = 0
  · subst h
    have htop : freeSub 0 0 0 = ⊤ := eq_top_iff.2 fun z _ h => absurd (by simp) h
    exact (LinearEquiv.ofTop _ htop).toModuleIso ≪≫ GradedObject.Monoidal.tensorUnit₀.symm
  · have : Subsingleton (freeSub 0 0 j) :=
      ⟨fun a b => Subtype.ext ((a.2 (by simpa using h)).trans (b.2 (by simpa using h)).symm)⟩
    have hz : IsZero (free 0 0 j) := ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ _)
    refine IsInitial.uniqueUpToIso hz.isInitial
      (GradedObject.Monoidal.isInitialTensorUnitApply j h)

/-- The pairing, read on elements. -/
theorem pairing_apply (k l : ℤ) (X Y : G) (x : X k) (y : Y l) :
    pairing k l X Y x y =
      (GradedObject.Monoidal.ιTensorObj X Y k l (k + l) rfl).hom (x ⊗ₜ y) :=
  rfl

/-- Moving a summand inclusion along an equality of degrees. -/
theorem ι_tr (X Y : G) (k l : ℤ) {a b : ℤ} (h : k + l = a) (h' : a = b) (x : X k) (y : Y l) :
    (tr (X ⊗ Y) h').hom ((GradedObject.Monoidal.ιTensorObj X Y k l a h).hom (x ⊗ₜ y)) =
      (GradedObject.Monoidal.ιTensorObj X Y k l b (h.trans h')).hom (x ⊗ₜ y) := by
  subst h'
  rfl

/-- `f ⊗ g` on the summand `(k, l)`. -/
theorem tensorHom_ι {X₁ X₂ Y₁ Y₂ : G} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (k l : ℤ) (x : X₁ k)
    (y : Y₁ l) :
    ((f ⊗ₘ g) (k + l)).hom
        ((GradedObject.Monoidal.ιTensorObj X₁ Y₁ k l (k + l) rfl).hom (x ⊗ₜ y)) =
      (GradedObject.Monoidal.ιTensorObj X₂ Y₂ k l (k + l) rfl).hom ((f k).hom x ⊗ₜ (g l).hom y) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (GradedObject.Monoidal.ι_tensorHom f g k l (k + l) rfl)) (x ⊗ₜ y)

/-- A transport `eqToHom` between true homotopy groups is the transport of degrees. -/
theorem eqToHom_trueHomotopy (Z : G) {a b : ℤ} (h : a = b)
    (p : (gradedSetting.trueHomotopy a).obj Z = (gradedSetting.trueHomotopy b).obj Z)
    (z : Z a) : (eqToHom p) z = (tr Z h).hom z := by
  subst h
  rfl

/-- The unit `𝕊 = F₀S⁰ ≅ 𝟙`. -/
def unitIso : free 0 0 ≅ 𝟙_ G := GradedObject.isoMk _ _ unitIsoApp

/-- The unit element `1 ∈ 𝟙₀ = ℚ`. -/
def unitElt : (𝟙_ G) 0 :=
  (GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := V)).inv.hom (1 : ℚ)

/-- The generator `ι₀ ∈ 𝕊₀ = ℚ`. -/
def gen0 : free 0 0 0 := freeGen 0 0

theorem unitIso_gen : (unitIso.hom 0).hom gen0 = unitElt := by
  simp [unitIso, unitIsoApp, unitElt, gen0]
  rfl

/-- `𝕊 ∧ Y ≅ Y`. -/
def smashLeftUnit : (curriedTensor G).obj (free 0 0) ≅ 𝟭 G :=
  (curriedTensor G).mapIso unitIso ≪≫ leftUnitorNatIso G

/-- `X ∧ 𝕊 ≅ X`. -/
def smashRightUnit : (curriedTensor G).flip.obj (free 0 0) ≅ 𝟭 G :=
  (curriedTensor G).flip.mapIso unitIso ≪≫ rightUnitorNatIso G

/-- `𝕊 ∧ Y ≅ Y` on the summand `(0, l)`: `ι₀ ⊗ y ↦ y`. -/
theorem leftUnit_ι (l : ℤ) (Y : G) (y : Y l) :
    ((smashLeftUnit.hom.app Y) (0 + l)).hom
        ((GradedObject.Monoidal.ιTensorObj (free 0 0) Y 0 l (0 + l) rfl).hom
          (gen0 ⊗ₜ y)) = (tr Y (zero_add l).symm).hom y := by
  change ((λ_ Y).hom (0 + l)).hom (((unitIso.hom ⊗ₘ 𝟙 Y) (0 + l)).hom _) = _
  rw [tensorHom_ι, unitIso_gen]
  have h1 : ((λ_ Y).inv l).hom y =
      (GradedObject.Monoidal.ιTensorObj (𝟙_ G) Y 0 l l (zero_add l)).hom (unitElt ⊗ₜ y) := by
    change ((GradedObject.Monoidal.leftUnitor Y).inv l).hom y = _
    rw [GradedObject.Monoidal.leftUnitor_inv_apply]
    rfl
  calc ((λ_ Y).hom (0 + l)).hom
        ((GradedObject.Monoidal.ιTensorObj (𝟙_ G) Y 0 l (0 + l) rfl).hom (unitElt ⊗ₜ y))
      = ((λ_ Y).hom (0 + l)).hom
          ((tr (𝟙_ G ⊗ Y) (zero_add l).symm).hom (((λ_ Y).inv l).hom y)) := by
        rw [h1, ι_tr]
    _ = ((λ_ Y).hom (0 + l)).hom (((λ_ Y).inv (0 + l)).hom ((tr Y (zero_add l).symm).hom y)) :=
        congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (tr_naturality (λ_ Y).inv (zero_add l).symm)) y).symm
    _ = _ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (app_eq (λ_ Y).inv_hom_id (0 + l))) _

/-- `X ∧ 𝕊 ≅ X` on the summand `(k, 0)`: `x ⊗ ι₀ ↦ x`. -/
theorem rightUnit_ι (k : ℤ) (X : G) (x : X k) :
    ((smashRightUnit.hom.app X) (k + 0)).hom
        ((GradedObject.Monoidal.ιTensorObj X (free 0 0) k 0 (k + 0) rfl).hom
          (x ⊗ₜ gen0)) = (tr X (add_zero k).symm).hom x := by
  change ((ρ_ X).hom (k + 0)).hom (((𝟙 X ⊗ₘ unitIso.hom) (k + 0)).hom _) = _
  rw [tensorHom_ι, unitIso_gen]
  have h1 : ((ρ_ X).inv k).hom x =
      (GradedObject.Monoidal.ιTensorObj X (𝟙_ G) k 0 k (add_zero k)).hom (x ⊗ₜ unitElt) := by
    change ((GradedObject.Monoidal.rightUnitor X).inv k).hom x = _
    rw [GradedObject.Monoidal.rightUnitor_inv_apply]
    rfl
  calc ((ρ_ X).hom (k + 0)).hom
        ((GradedObject.Monoidal.ιTensorObj X (𝟙_ G) k 0 (k + 0) rfl).hom (x ⊗ₜ unitElt))
      = ((ρ_ X).hom (k + 0)).hom
          ((tr (X ⊗ 𝟙_ G) (add_zero k).symm).hom (((ρ_ X).inv k).hom x)) := by
        rw [h1, ι_tr]
    _ = ((ρ_ X).hom (k + 0)).hom (((ρ_ X).inv (k + 0)).hom ((tr X (add_zero k).symm).hom x)) :=
        congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (tr_naturality (ρ_ X).inv (add_zero k).symm)) x).symm
    _ = _ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (app_eq (ρ_ X).inv_hom_id (k + 0))) _

/-- The associator on the summand `(k, l, m)`: `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
theorem assoc_ι (k l m : ℤ) (X Y Z : G) (x : X k) (y : Y l) (z : Z m) :
    ((α_ X Y Z).hom (k + l + m)).hom (pairing (k + l) m (X ⊗ Y) Z (pairing k l X Y x y) z) =
      (tr (X ⊗ (Y ⊗ Z)) (add_assoc k l m).symm).hom
        (pairing k (l + m) X (Y ⊗ Z) x (pairing l m Y Z y z)) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (GradedObject.Monoidal.ιTensorObj₃'_associator_hom X Y Z k l m (k + l + m) rfl))
      ((x ⊗ₜ y) ⊗ₜ z)
  simp only [pairing_apply]
  rw [ι_tr]
  exact h

/-- The comparison `X ∧^L Y → X ∧ Y`: the identity (`L = 𝟭`, `∧^L = ∧ = ⊗`). -/
def idComparison : 𝟭 G ⋙ curriedTensor G ⋙ (Functor.whiskeringLeft G G G).obj (𝟭 G) ⟶
    curriedTensor G ⋙ (Functor.whiskeringRight G G G).obj (𝟭 G) where
  app X := { app := fun Y => 𝟙 (X ⊗ Y) }

/-- `A` is the line `ℚ · e` in degree `p` and zero elsewhere, with coordinates `φ`. -/
def IsLine (A : G) (p : ℤ) (e : A p) : Prop :=
  (∀ i, i ≠ p → ∀ x : A i, x = 0) ∧
    ∃ φ : ∀ i, A i →ₗ[ℚ] ℚ, φ p e = 1 ∧ ∀ x : A p, x = φ p x • e

/-- `F_a S^b` is the line `ℚ` in degree `b - a`. -/
theorem free_isLine (a b : ℕ) : IsLine (free a b) ((b : ℤ) - a) (freeGen a b) :=
  ⟨fun _ h x => Subtype.ext (x.2 h), fun i => (freeSub a b i).subtype, rfl,
    fun _ => Subtype.ext (mul_one _).symm⟩

/-- `Sⁿ = ℚ[n]` is the line spanned by `ιₙ` in degree `n`. -/
theorem sphere_isLine (n : ℤ) :
    IsLine (gradedSetting.gradedSphere n) n (gradedSetting.gradedFundamentalClass n) := by
  rcases n with (_ | k) | k
  · exact free_isLine 0 0
  · exact free_isLine 0 (k + 1)
  · exact free_isLine (k + 1) 0

/-- The tensor product of the lines `ℚ · e` (degree `p`) and `ℚ · e'` (degree `q`) represents
`Y ↦ Y_{p+q}` by evaluation at `e ⊗ e'`. -/
theorem line_tensor_bijective {A B : G} {p q : ℤ} {e : A p} {e' : B q} (hA : IsLine A p e)
    (hB : IsLine B q e') (Y : G) :
    Function.Bijective (fun f : A ⊗ B ⟶ Y =>
      (f (p + q)).hom ((GradedObject.Monoidal.ιTensorObj A B p q (p + q) rfl).hom (e ⊗ₜ e'))) := by
  obtain ⟨hA0, φ, hφ, hAe⟩ := hA
  obtain ⟨hB0, ψ, hψ, hBe⟩ := hB
  refine ⟨fun f g h => ?_, fun y => ?_⟩
  · funext k
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i₁ i₂ hi => ?_
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
    by_cases h₁ : i₁ = p
    · by_cases h₂ : i₂ = q
      · subst h₁ h₂ hi
        rw [hAe a, hBe b, TensorProduct.smul_tmul_smul, map_smul, map_smul]
        exact congrArg _ h
      · rw [hB0 i₂ h₂ b, TensorProduct.tmul_zero, map_zero, map_zero]
    · rw [hA0 i₁ h₁ a, TensorProduct.zero_tmul, map_zero, map_zero]
  · let v : ∀ k, Y k := fun k => if h : p + q = k then (tr Y h).hom y else 0
    refine ⟨fun k => GradedObject.Monoidal.tensorObjDesc fun i₁ i₂ _ =>
      ModuleCat.ofHom ((LinearMap.toSpanSingleton ℚ (Y k) (v k)).comp
        (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (φ i₁) (ψ i₂)))), ?_⟩
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (GradedObject.Monoidal.ι_tensorObjDesc (X₁ := A) (X₂ := B) (k := p + q)
        (fun i₁ i₂ _ => ModuleCat.ofHom ((LinearMap.toSpanSingleton ℚ (Y (p + q)) (v (p + q))).comp
          (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (φ i₁) (ψ i₂))))) p q rfl)) (e ⊗ₜ e')
    refine h.trans ?_
    change (φ p e * ψ q e') • v (p + q) = y
    rw [hφ, hψ, one_mul, one_smul]
    simp [v, tr]

/-- Evaluation on `SHC = G` is evaluation on `G`, moved along the lifting `𝟭 ⋙ πₖ ≅ πₖ`. -/
theorem lift_bijective (k : ℤ) {X Y : G} (z : (gradedSetting.trueHomotopy k).obj X)
    (h : Function.Bijective (fun f : X ⟶ Y => (gradedSetting.trueHomotopy k).map f z)) :
    Function.Bijective (fun f : X ⟶ Y => (gradedSetting.trueHomotopyLift (𝟭 G) k).map f
      ((Localization.Lifting.iso (𝟭 G) gradedSetting.stableEquivalence
        (gradedSetting.trueHomotopy k) (gradedSetting.trueHomotopyLift (𝟭 G) k)).inv.app X z)) := by
  let e := Localization.Lifting.iso (𝟭 G) gradedSetting.stableEquivalence
    (gradedSetting.trueHomotopy k) (gradedSetting.trueHomotopyLift (𝟭 G) k)
  have h' : (fun f : X ⟶ Y => (gradedSetting.trueHomotopyLift (𝟭 G) k).map f (e.inv.app X z)) =
      (e.inv.app Y) ∘ (fun f => (gradedSetting.trueHomotopy k).map f z) :=
    funext fun f => (ConcreteCategory.congr_hom (e.inv.naturality f) _).symm
  have := (ConcreteCategory.bijective_of_isIso (e.inv.app Y)).comp h
  rw [← h'] at this
  exact this

/-- Evaluation at the fundamental class, before the lifting to `SHC`, is bijective. -/
theorem represents_aux (n : ℤ) (Y : G) :
    Function.Bijective (fun f : gradedSetting.gradedSphere n ⟶ Y =>
      (gradedSetting.trueHomotopy n).map f (gradedSetting.gradedFundamentalClass n)) := by
  rcases n with (_ | k) | k
  · exact free_bijective 0 0 Y
  · exact free_bijective 0 (k + 1) Y
  · exact free_bijective (k + 1) 0 Y

/-- Model (Schwede, Symmetric spectra, (4.3), p. 250, read rationally): the sphere pairing data
of the rational stable homotopy category, ℤ-graded `ℚ`-vector spaces with the graded tensor
product. `Sⁿ = ℚ[n]`, the point-set smash is `⊗` with its own unitors (through `𝕊 = ℚ[0] ≅ 𝟙`)
and associator, the pairing is `x · y = x ⊗ y`, the comparison and flatness are identities,
`Sⁿ` represents `X ↦ X_n` at `ιₙ` and `Sᵐ ⊗ Sⁿ` represents `X ↦ X_{m+n}` at `ιₘ ⊗ ιₙ`. -/
def rationalSpherePairingData : SpherePairingData gradedSetting (𝟭 G) where
  smash := curriedTensor G
  smashLeftUnit := smashLeftUnit
  smashRightUnit := smashRightUnit
  smashAssoc := curriedAssociatorNatIso G
  pairing k l X Y := pairing k l X Y
  pairing_map_left k l _ _ f Y x y := (tensorHom_ι f (𝟙 Y) k l x y).symm
  pairing_map_right k l X _ _ g x y := (tensorHom_ι (𝟙 X) g k l x y).symm
  pairing_unit_left l Y y :=
    (leftUnit_ι l Y y).trans (eqToHom_trueHomotopy Y (zero_add l).symm _ y).symm
  pairing_unit_right k X x :=
    (rightUnit_ι k X x).trans (eqToHom_trueHomotopy X (add_zero k).symm _ x).symm
  pairing_assoc k l m X Y Z x y z :=
    (assoc_ι k l m X Y Z x y z).trans (eqToHom_trueHomotopy _ (add_assoc k l m).symm _ _).symm
  unitIso := unitIso
  smashComparison := idComparison
  smashComparison_unit_left Y := by
    change (unitIso.inv ▷ Y) ≫ 𝟙 _ ≫ ((unitIso.hom ▷ Y) ≫ (λ_ Y).hom) = (λ_ Y).hom
    rw [Category.id_comp, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  smashComparison_unit_right X := by
    change (X ◁ unitIso.inv) ≫ 𝟙 _ ≫ ((X ◁ unitIso.hom) ≫ (ρ_ X).hom) = (ρ_ X).hom
    rw [Category.id_comp, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  smashComparison_assoc X Y Z := by
    change (𝟙 (X ⊗ Y) ▷ Z) ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ (X ◁ 𝟙 (Y ⊗ Z)) ≫ 𝟙 _
    simp
  flatIso _ _ := Iso.refl _
  flatIso_inv _ _ := rfl
  represents n Y := lift_bijective n _ (represents_aux n Y)
  represents_pairing m n Y :=
    lift_bijective (m + n) _ (line_tensor_bijective (sphere_isLine m) (sphere_isLine n) Y)

/-- The rational model inhabits `SpherePairingData`. -/
theorem nonempty_spherePairingData : Nonempty (SpherePairingData gradedSetting (𝟭 G)) :=
  ⟨rationalSpherePairingData⟩

section Koszul

open Category GradedObject GradedObject.Monoidal

/-- The Koszul sign `(−1)^{ij}` in `ℚ`. -/
def sgn (i j : ℤ) : ℚ := (((i * j).negOnePow : ℤ) : ℚ)

theorem sgn_comm (i j : ℤ) : sgn i j = sgn j i := by rw [sgn, sgn, mul_comm]

theorem sgn_mul_self (i j : ℤ) : sgn i j * sgn i j = 1 := by
  rw [sgn, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem sgn_add_right (i j k : ℤ) : sgn i (j + k) = sgn i j * sgn i k := by
  rw [sgn, sgn, sgn, mul_add, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

theorem sgn_add_left (i j k : ℤ) : sgn (i + j) k = sgn i k * sgn j k := by
  rw [sgn, sgn, sgn, add_mul, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

/-- The Koszul-signed braiding `X ⊗ Y → Y ⊗ X`. -/
def kHom (X Y : G) : X ⊗ Y ⟶ Y ⊗ X := fun k =>
  tensorObjDesc (fun i j hij => sgn i j • ((β_ (X i) (Y j)).hom ≫
    ιTensorObj Y X j i k (by rw [add_comm]; exact hij)))

@[reassoc]
theorem ι_kHom (X Y : G) (i j k : ℤ) (h : i + j = k) :
    ιTensorObj X Y i j k h ≫ kHom X Y k =
      sgn i j • ((β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i k (by rw [add_comm]; exact h)) :=
  ι_tensorObjDesc _ _ _ _

theorem kHom_kHom (X Y : G) : kHom X Y ≫ kHom Y X = 𝟙 _ := by
  funext k; refine tensorObj_ext _ _ fun i j h => ?_
  change ιTensorObj X Y i j k h ≫ kHom X Y k ≫ kHom Y X k = ιTensorObj X Y i j k h ≫ 𝟙 _
  rw [ι_kHom_assoc, Linear.smul_comp, assoc, ι_kHom, Linear.comp_smul, smul_smul, sgn_comm j i,
    sgn_mul_self, one_smul, SymmetricCategory.symmetry_assoc, comp_id]

theorem kHom_naturality_right (X : G) {Y Z : G} (f : Y ⟶ Z) :
    X ◁ f ≫ kHom X Z = kHom X Y ≫ f ▷ X := by
  funext k; refine tensorObj_ext _ _ fun i j h => ?_
  change ιTensorObj X Y i j k h ≫ Monoidal.tensorHom (𝟙 X) f k ≫ kHom X Z k =
    ιTensorObj X Y i j k h ≫ kHom X Y k ≫ Monoidal.tensorHom f (𝟙 X) k
  rw [ι_tensorHom_assoc, ι_kHom, ι_kHom_assoc, Linear.comp_smul, Linear.smul_comp, assoc,
    ι_tensorHom, BraidedCategory.braiding_naturality_assoc]

theorem kHom_naturality_left {X Y : G} (f : X ⟶ Y) (Z : G) :
    f ▷ Z ≫ kHom Y Z = kHom X Z ≫ Z ◁ f := by
  funext k; refine tensorObj_ext _ _ fun i j h => ?_
  change ιTensorObj X Z i j k h ≫ Monoidal.tensorHom f (𝟙 Z) k ≫ kHom Y Z k =
    ιTensorObj X Z i j k h ≫ kHom X Z k ≫ Monoidal.tensorHom (𝟙 Z) f k
  rw [ι_tensorHom_assoc, ι_kHom, ι_kHom_assoc, Linear.comp_smul, Linear.smul_comp, assoc,
    ι_tensorHom, BraidedCategory.braiding_naturality_assoc]

@[reassoc]
theorem ι₃_kHom (X Y Z : G) (i₁ i₂ i₃ k : ℤ) (h : i₁ + i₂ + i₃ = k) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫ kHom X (Y ⊗ Z) k =
      sgn i₁ (i₂ + i₃) • ((β_ (X i₁) (Y i₂ ⊗ Z i₃)).hom ≫
        ιTensorObj₃' Y Z X i₂ i₃ i₁ k (by omega)) := by
  rw [ιTensorObj₃_eq _ _ _ i₁ i₂ i₃ k h _ rfl, assoc]
  erw [ι_kHom]
  rw [Linear.comp_smul, BraidedCategory.braiding_naturality_right_assoc,
    ιTensorObj₃'_eq Y Z X i₂ i₃ i₁ k (by omega) (i₂ + i₃) rfl]

@[reassoc]
theorem ι₃'_kHom (X Y Z : G) (i₁ i₂ i₃ k : ℤ) (h : i₁ + i₂ + i₃ = k) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ k h ≫ kHom (X ⊗ Y) Z k =
      sgn (i₁ + i₂) i₃ • ((β_ (X i₁ ⊗ Y i₂) (Z i₃)).hom ≫
        ιTensorObj₃ Z X Y i₃ i₁ i₂ k (by omega)) := by
  rw [ιTensorObj₃'_eq _ _ _ i₁ i₂ i₃ k h _ rfl, assoc]
  erw [ι_kHom]
  rw [Linear.comp_smul, BraidedCategory.braiding_naturality_left_assoc,
    ιTensorObj₃_eq Z X Y i₃ i₁ i₂ k (by omega) (i₁ + i₂) rfl]

@[reassoc]
theorem ι₃'_kHom_whiskerRight (X Y Z : G) (i₁ i₂ i₃ k : ℤ) (h : i₁ + i₂ + i₃ = k) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ k h ≫ (kHom X Y ▷ Z) k =
      sgn i₁ i₂ • (((β_ (X i₁) (Y i₂)).hom ▷ Z i₃) ≫
        ιTensorObj₃' Y X Z i₂ i₁ i₃ k (by omega)) := by
  rw [ιTensorObj₃'_eq _ _ _ i₁ i₂ i₃ k h _ rfl, assoc]
  change _ ≫ _ ≫ Monoidal.tensorHom (kHom X Y) (𝟙 Z) k = _
  rw [ι_tensorHom, categoryOfGradedObjects_id, MonoidalCategory.tensorHom_id,
    ← MonoidalCategory.comp_whiskerRight_assoc, ι_kHom, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, MonoidalCategory.comp_whiskerRight, assoc,
    ιTensorObj₃'_eq Y X Z i₂ i₁ i₃ k (by omega) (i₁ + i₂) (add_comm _ _)]
  rfl

@[reassoc]
theorem ι₃_whiskerLeft_kHom (X Y Z : G) (i₁ i₂ i₃ k : ℤ) (h : i₁ + i₂ + i₃ = k) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫ (X ◁ kHom Y Z) k =
      sgn i₂ i₃ • ((X i₁ ◁ (β_ (Y i₂) (Z i₃)).hom) ≫
        ιTensorObj₃ X Z Y i₁ i₃ i₂ k (by omega)) := by
  rw [ιTensorObj₃_eq _ _ _ i₁ i₂ i₃ k h _ rfl, assoc]
  change _ ≫ _ ≫ Monoidal.tensorHom (𝟙 X) (kHom Y Z) k = _
  rw [ι_tensorHom, categoryOfGradedObjects_id, MonoidalCategory.id_tensorHom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ι_kHom, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, MonoidalCategory.whiskerLeft_comp, assoc,
    ιTensorObj₃_eq X Z Y i₁ i₃ i₂ k (by omega) (i₂ + i₃) (add_comm _ _)]
  rfl

theorem kHom_hexagon_forward (X Y Z : G) :
    (α_ X Y Z).hom ≫ kHom X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      (kHom X Y ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ kHom X Z) := by
  funext k
  refine tensorObj₃'_ext _ _ fun i₁ i₂ i₃ h => ?_
  change ιTensorObj₃' X Y Z i₁ i₂ i₃ k h ≫ (Monoidal.associator X Y Z).hom k ≫ kHom X (Y ⊗ Z) k ≫
      (Monoidal.associator Y Z X).hom k =
    ιTensorObj₃' X Y Z i₁ i₂ i₃ k h ≫ (kHom X Y ▷ Z) k ≫ (Monoidal.associator Y X Z).hom k ≫
      (Y ◁ kHom X Z) k
  rw [ιTensorObj₃'_associator_hom_assoc, ι₃_kHom_assoc, Linear.smul_comp, assoc,
    ιTensorObj₃'_associator_hom, Linear.comp_smul, ι₃'_kHom_whiskerRight_assoc,
    Linear.smul_comp, assoc, ιTensorObj₃'_associator_hom_assoc, ι₃_whiskerLeft_kHom,
    Linear.comp_smul, Linear.comp_smul, smul_smul, sgn_add_right,
    ← BraidedCategory.hexagon_forward_assoc]

theorem kHom_hexagon_reverse (X Y Z : G) :
    (α_ X Y Z).inv ≫ kHom (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      (X ◁ kHom Y Z) ≫ (α_ X Z Y).inv ≫ (kHom X Z ▷ Y) := by
  funext k
  refine tensorObj₃_ext _ _ fun i₁ i₂ i₃ h => ?_
  change ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫ (Monoidal.associator X Y Z).inv k ≫ kHom (X ⊗ Y) Z k ≫
      (Monoidal.associator Z X Y).inv k =
    ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫ (X ◁ kHom Y Z) k ≫ (Monoidal.associator X Z Y).inv k ≫
      (kHom X Z ▷ Y) k
  rw [ιTensorObj₃_associator_inv_assoc, ι₃'_kHom_assoc, Linear.smul_comp, assoc,
    ιTensorObj₃_associator_inv, Linear.comp_smul, ι₃_whiskerLeft_kHom_assoc,
    Linear.smul_comp, assoc, ιTensorObj₃_associator_inv_assoc, ι₃'_kHom_whiskerRight,
    Linear.comp_smul, Linear.comp_smul, smul_smul, sgn_add_left, mul_comm (sgn i₁ i₃),
    ← BraidedCategory.hexagon_reverse_assoc]

/-- The Koszul-signed symmetry of ℤ-graded `ℚ`-vector spaces. -/
@[reducible] def koszulSymmetric : SymmetricCategory G where
  braiding X Y := ⟨kHom X Y, kHom Y X, kHom_kHom X Y, kHom_kHom Y X⟩
  braiding_naturality_right X _ _ f := kHom_naturality_right X f
  braiding_naturality_left f Z := kHom_naturality_left f Z
  hexagon_forward X Y Z := kHom_hexagon_forward X Y Z
  hexagon_reverse X Y Z := kHom_hexagon_reverse X Y Z
  symmetry X Y := kHom_kHom X Y

attribute [local instance] koszulSymmetric

/-- The signed braiding on elements: `y ⊗ x ↦ (−1)^{lk} x ⊗ y`, read in degree `l + k`. -/
theorem kHom_pairing (X Y : G) (l k : ℤ) (y : Y l) (x : X k) :
    (gradedSetting.trueHomotopy (l + k)).map
        (((BraidedCategory.curriedBraidingNatIso G).hom.app Y).app X) (pairing l k Y X y x) =
      sgn l k • (GradedObject.Monoidal.ιTensorObj X Y k l (l + k) (add_comm k l)).hom (x ⊗ₜ y) := by
  change (ιTensorObj Y X l k (l + k) rfl ≫ kHom Y X (l + k)).hom (y ⊗ₜ x) = _
  rw [ι_kHom, ModuleCat.hom_smul, ModuleCat.hom_comp]
  rfl

theorem sign_sign_smul {A : Type*} [AddCommGroup A] (k l : ℤ) (a : A) :
    ((k * l).negOnePow : ℤ) • ((l * k).negOnePow : ℤ) • a = a := by
  rw [smul_smul, mul_comm l k, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- Model (Schwede, Symmetric spectra, (4.3), p. 250; (4.7), p. 251; Theorem I.6.16, read
rationally): the rational sphere pairing data with the symmetry of the rational stable homotopy
category, the Koszul-signed symmetry `x ⊗ y ↦ (−1)^{ij} y ⊗ x` of ℤ-graded `ℚ`-vector spaces. The
point-set twist is the signed braiding of `⊗`, graded commutativity of `x · y = x ⊗ y` is the
Koszul sign rule, the comparison is the identity. Not a degenerate model: `α_{1,1} ≫ τ̄ ≠ α_{1,1}`
(`koszul_not_braid_spherePairing_one_one`). -/
def koszulSpherePairingData : SymmetricSpherePairingData gradedSetting (𝟭 G) where
  toSpherePairingData := rationalSpherePairingData
  smashTwist := BraidedCategory.curriedBraidingNatIso G
  pairing_comm k l X Y x y := by
    change pairing k l X Y x y = _ •
      (eqToHom (congrArg (fun a => (gradedSetting.trueHomotopy a).obj (X ⊗ Y)) (add_comm l k)))
        ((gradedSetting.trueHomotopy (l + k)).map
          (((BraidedCategory.curriedBraidingNatIso G).hom.app Y).app X) (pairing l k Y X y x))
    erw [eqToHom_trueHomotopy _ (add_comm l k), kHom_pairing]
    rw [sgn, Int.cast_smul_eq_zsmul, map_zsmul]
    erw [ι_tr]
    exact (sign_sign_smul k l _).symm
  smashComparison_braiding X Y := by
    change (β_ X Y).hom ≫ 𝟙 _ = 𝟙 _ ≫ (β_ X Y).hom
    rw [comp_id, id_comp]

/-- Acceptance (graded commutativity at `m = n = 1`): `α_{1,1} ≫ τ̄` evaluates to `−α_{1,1}`. -/
theorem koszul_evalSHC_braid_one_one :
    gradedSetting.evalSHC (𝟭 G) (1 + 1)
        (koszulSpherePairingData.spherePairing 1 1 ≫ (β_ _ _).hom) =
      -gradedSetting.evalSHC (𝟭 G) (1 + 1) (koszulSpherePairingData.spherePairing 1 1) := by
  rw [SymmetricSpherePairingData.evalSHC_spherePairing_braiding, eqToHom_refl, id_comp,
    one_mul, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul]

/-- In a tensor product of two lines, `e ⊗ e' ≠ −(e ⊗ e')` (detected by a map onto a line). -/
theorem line_tensor_ne_neg {A B Y : G} {p q : ℤ} {a : A p} {b : B q} {y : Y (p + q)}
    (hA : IsLine A p a) (hB : IsLine B q b) (hY : IsLine Y (p + q) y) :
    (ιTensorObj A B p q (p + q) rfl).hom (a ⊗ₜ b) ≠
      -(ιTensorObj A B p q (p + q) rfl).hom (a ⊗ₜ b) := by
  intro h
  obtain ⟨f, hf⟩ := (line_tensor_bijective hA hB Y).2 y
  simp only at hf
  obtain ⟨_, φ, hφ, _⟩ := hY
  have h3 : y = -y := by
    have := (congrArg (f (p + q)).hom h).trans (map_neg _ _)
    rwa [hf] at this
  have h4 := (congrArg (φ (p + q)) h3).trans (map_neg _ _)
  rw [hφ] at h4
  norm_num at h4

theorem koszul_not_braid_spherePairing_one_one :
    koszulSpherePairingData.spherePairing 1 1 ≫ (β_ _ _).hom ≠
      koszulSpherePairingData.spherePairing 1 1 := by
  intro h
  have h1 := koszul_evalSHC_braid_one_one
  rw [h, SpherePairingData.evalSHC_spherePairing] at h1
  let Linv := (Localization.Lifting.iso (𝟭 G) gradedSetting.stableEquivalence
    (gradedSetting.trueHomotopy (1 + 1)) (gradedSetting.trueHomotopyLift (𝟭 G) (1 + 1))).inv.app
      (gradedSetting.gradedSphere 1 ⊗ gradedSetting.gradedSphere 1)
  let z : (gradedSetting.trueHomotopy (1 + 1)).obj
      (gradedSetting.gradedSphere 1 ⊗ gradedSetting.gradedSphere 1) :=
    pairing 1 1 _ _ (gradedSetting.gradedFundamentalClass 1)
      (gradedSetting.gradedFundamentalClass 1)
  have e : koszulSpherePairingData.fundamentalProduct 1 1 = Linv z := by
    rw [SpherePairingData.fundamentalProduct]
    erw [CategoryTheory.Functor.map_id]
    rfl
  rw [e] at h1
  have h2 : z = -z :=
    (ConcreteCategory.bijective_of_isIso Linv).1 (h1.trans (map_neg _ _).symm)
  exact line_tensor_ne_neg (sphere_isLine 1) (sphere_isLine 1) (sphere_isLine (1 + 1)) h2

end Koszul

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.GradedHom
