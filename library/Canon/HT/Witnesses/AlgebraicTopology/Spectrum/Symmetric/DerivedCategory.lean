import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedCategory
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Module.Rat
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Thin

open CategoryTheory Limits SymmetricSpectrum

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.DerivedCategory

/-- `ℚ`-vector spaces. -/
abbrev V : Type 1 := ModuleCat.{0} ℚ

/-- ℤ-graded `ℚ`-vector spaces. -/
abbrev G : Type 1 := GradedObject ℤ V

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

/-- A map that is `0` in degree `n - 1` has a suspension that is `0` in degree `n`. -/
theorem susp_map_eq_zero {X Y : G} (f : X ⟶ Y) (n : ℤ)
    (h : ∀ w : (naive (n - 1)).obj X, (ConcreteCategory.hom ((naive (n - 1)).map f)) w = 0)
    (x : (naive n).obj (susp.obj X)) :
    (ConcreteCategory.hom ((naive n).map (susp.map f))) x = 0 :=
  h x

/-- The first two maps of an exact sequence compose to `0`. -/
theorem comp_eq_zero_of_exact {A B D E F : AddCommGrpCat.{0}} {f : A ⟶ B} {g : B ⟶ D}
    {h : D ⟶ E} {i : E ⟶ F} (hex : (ComposableArrows.mk₄ f g h i).Exact) : f ≫ g = 0 :=
  hex.toIsComplex.zero 0

/-- If the last map of an exact sequence is `0`, then the map before it is onto, also after
composition with isomorphisms. -/
theorem exists_lift_of_exact {A B D E F A₀ Z : AddCommGrpCat.{0}} {f : A ⟶ B} {g : B ⟶ D}
    {h : D ⟶ E} {i : E ⟶ F} (hex : (ComposableArrows.mk₄ f g h i).Exact)
    (hi : ∀ x : E, (ConcreteCategory.hom i) x = 0) (p : A₀ ≅ D) (s : Z ≅ E) (z : Z) :
    ∃ t : A₀, (ConcreteCategory.hom (p.hom ≫ h ≫ s.inv)) t = z := by
  have h2 := hex.exact 2
  rw [ShortComplex.ab_exact_iff] at h2
  have h3 : ∀ x : E, (ConcreteCategory.hom i) x = 0 →
      ∃ t : D, (ConcreteCategory.hom h) t = x := h2
  obtain ⟨t, ht⟩ := h3 ((ConcreteCategory.hom s.hom) z) (hi _)
  have hp : (ConcreteCategory.hom p.hom) ((ConcreteCategory.hom p.inv) t) = t :=
    congrArg (fun γ : D ⟶ D => (ConcreteCategory.hom γ) t) p.inv_hom_id
  have hs : (ConcreteCategory.hom s.inv) ((ConcreteCategory.hom s.hom) z) = z :=
    congrArg (fun γ : Z ⟶ Z => (ConcreteCategory.hom γ) z) s.hom_inv_id
  refine ⟨(ConcreteCategory.hom p.inv) t, ?_⟩
  exact (congrArg (fun x : D => (ConcreteCategory.hom s.inv) ((ConcreteCategory.hom h) x)) hp).trans
    ((congrArg (fun x : E => (ConcreteCategory.hom s.inv) x) ht).trans hs)

/-- Vanishing of a composite may be tested after an isomorphism of the target. -/
theorem map_comp_eq_zero_of_iso.{v₁, v₂, u₁, u₂} {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] [HasZeroMorphisms D] (F : C ⥤ D) {X Y Z W : C} (f : X ⟶ Y) (i : Y ⟶ Z)
    (e : Z ≅ W) (j : Y ⟶ W) (h : i ≫ e.hom = j) (h0 : F.map f ≫ F.map j = 0) :
    F.map f ≫ F.map i = 0 := by
  subst h
  rw [← cancel_mono (F.map e.hom), Category.assoc, ← F.map_comp i e.hom, h0, zero_comp]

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

/-- The setting, for short. -/
abbrev S : HomotopySetting.{0} G := gradedSetting

/-- The coordinate in `ℚ` of an element of `F_m Sⁿ`. -/
def val {m n : ℕ} {j : ℤ} (y : free m n j) : ℚ := (show freeSub m n j from y).1

@[simp] theorem val_add {m n : ℕ} {j : ℤ} (y y' : free m n j) : val (y + y') = val y + val y' :=
  rfl

@[simp] theorem val_smul {m n : ℕ} {j : ℤ} (q : ℚ) (y : free m n j) : val (q • y) = q * val y :=
  rfl

@[simp] theorem val_zero {m n : ℕ} {j : ℤ} : val (0 : free m n j) = 0 := rfl

theorem val_injective {m n : ℕ} {j : ℤ} : Function.Injective (val : free m n j → ℚ) :=
  fun _ _ h => Subtype.ext h

/-- Off degree `n - m`, `F_m Sⁿ` is `0`. -/
theorem val_eq_zero {m n : ℕ} {j : ℤ} (y : free m n j) (hj : j ≠ (n : ℤ) - m) : val y = 0 :=
  (show freeSub m n j from y).2 hj

/-- The raw action `X_a × (𝕊_ℚ)_b → X_c`: scalar multiplication when `b = 0`, else `0`. -/
def actLin (X : G) {a b c : ℤ} (h : a + b = c) : X a →ₗ[ℚ] free 0 0 b →ₗ[ℚ] X c :=
  if hb : b = 0 then
    LinearMap.mk₂ ℚ (fun w y => val y • (tr X (show a = c by omega)).hom w)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp [smul_smul, mul_comm])
      (fun _ _ _ => by simp [add_smul]) (fun _ _ _ => by simp [smul_smul])
  else 0

theorem actLin_pos (X : G) {a c : ℤ} (h : a + 0 = c) (w : X a) (y : free 0 0 0) :
    actLin X h w y = val y • (tr X (show a = c by omega)).hom w := by
  simp [actLin]
  rfl

theorem actLin_neg (X : G) {a b c : ℤ} (h : a + b = c) (hb : b ≠ 0) (w : X a)
    (y : free 0 0 b) : actLin X h w y = 0 := by
  simp [actLin, hb]

/-- The action `π_a X × π_b 𝕊_ℚ → π_c X`. -/
def act (X : G) {a b c : ℤ} (h : a + b = c) : (S.trueHomotopy a).obj X →+
    (S.trueHomotopy b).obj (free 0 0) →+ (S.trueHomotopy c).obj X :=
  AddMonoidHom.mk' (fun w => (actLin X h w).toAddMonoidHom) fun w w' => by
    ext y
    exact LinearMap.congr_fun (map_add (actLin X h) w w') y

/-- `actLin` is natural in maps of graded vector spaces. -/
theorem actLin_natural {X Y : G} (g : X ⟶ Y) {a b c : ℤ} (h : a + b = c) (w : X a)
    (y : free 0 0 b) : (g c).hom (actLin X h w y) = actLin Y h ((g a).hom w) y := by
  by_cases hb : b = 0
  · subst hb
    obtain rfl : a = c := by omega
    simp [actLin_pos, tr]
  · simp [actLin_neg _ h hb]

/-- The unit law of `actLin`. -/
theorem actLin_one (X : G) {a : ℤ} (w : X a) (y : free 0 0 0) (hy : val y = 1) :
    actLin X (add_zero a) w y = w := by
  rw [actLin_pos, hy]
  simp [tr]

/-- `actLin` vanishes on `0` on the left. -/
theorem actLin_zero_left (X : G) {a b c : ℤ} (h : a + b = c) (y : free 0 0 b) :
    actLin X h 0 y = 0 := by
  simp

/-- `actLin` vanishes on `0` on the right. -/
theorem actLin_zero_right (X : G) {a b c : ℤ} (h : a + b = c) (w : X a) :
    actLin X h w (0 : free 0 0 b) = 0 :=
  map_zero _

/-- Additive maps `P_{1+k} → Q_k` commute with `actLin` (they are `ℚ`-linear). -/
theorem actLin_comm {P Q : G} (φ : ∀ k, P (1 + k) →+ Q k) {a b c : ℤ} (h : a + b = c)
    (h' : 1 + a + b = 1 + c) (w : P (1 + a)) (y : free 0 0 b) :
    φ c (actLin P h' w y) = actLin Q h (φ a w) y := by
  by_cases hb : b = 0
  · subst hb
    obtain rfl : a = c := by omega
    simp only [actLin_pos, tr, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
    exact map_rat_smul (φ a) _ w
  · simp [actLin_neg _ h hb, actLin_neg _ h' hb]

/-- `actLin` is associative. -/
theorem actLin_assoc (X : G) {a b c d e f : ℤ} (h₁ : a + b = e) (h₂ : e + c = f)
    (h₃ : b + c = d) (h₄ : a + d = f) (w : X a) (y : free 0 0 b) (z : free 0 0 c) :
    actLin X h₂ (actLin X h₁ w y) z = actLin X h₄ w (actLin (free 0 0) h₃ y z) := by
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · subst hb hc
      obtain rfl : a = e := by omega
      obtain rfl : a = f := by omega
      obtain rfl : 0 = d := by omega
      rw [actLin_pos, actLin_pos, actLin_pos X h₄, actLin_pos (free 0 0) h₃]
      simp [tr, smul_smul, mul_comm]
    · rw [actLin_neg X h₂ hc, actLin_neg (free 0 0) h₃ hc, actLin_zero_right]
  · rw [actLin_neg X h₁ hb, actLin_zero_left]
    by_cases hc : c = 0
    · have hd : d ≠ 0 := by omega
      rw [actLin_neg X h₄ hd]
    · rw [actLin_neg (free 0 0) h₃ hc, actLin_zero_right]

/-- The class `ι · 1 ∈ π_{m-n}(F_n Sᵐ)`. -/
def freeOne (n m : ℕ) {k : ℤ} (h : (m : ℤ) - n = k) : free n m k :=
  (⟨1, fun hk => absurd h.symm hk⟩ : freeSub n m k)

/-- `π_*(F_n Sᵐ)` is free over `π_*𝕊_ℚ` on `ι · 1`. -/
theorem actLin_freeOne_bijective (n m : ℕ) {k b d : ℤ} (hk : (m : ℤ) - n = k)
    (h : k + b = d) :
    Function.Bijective (fun y : free 0 0 b => actLin (free n m) h (freeOne n m hk) y) := by
  by_cases hb : b = 0
  · subst hb
    obtain rfl : k = d := by omega
    have e : ∀ y : free 0 0 0, val (actLin (free n m) h (freeOne n m hk) y) = val y := by
      intro y
      rw [actLin_pos]
      simp [tr]
      exact mul_one _
    refine ⟨fun y y' h' => val_injective ?_, fun z =>
      ⟨(⟨val z, fun h => absurd rfl h⟩ : freeSub 0 0 0), val_injective ?_⟩⟩
    · rw [← e y, ← e y']
      exact congrArg val h'
    · exact e _
  · refine ⟨fun y y' _ => val_injective ?_, fun z => ⟨0, val_injective ?_⟩⟩
    · rw [val_eq_zero y (by omega), val_eq_zero y' (by omega)]
    · rw [val_eq_zero z (by omega), val_eq_zero _ (by omega)]

/-- The rational sphere spectrum `𝕊_ℚ = Hℚ`, `π_*𝕊_ℚ = ℚ` in degree `0`: its right modules are
the graded `ℚ`-vector spaces (all flat), `F_n Sᵐ ∧ 𝕊_ℚ = F_n Sᵐ`, mapping cones those of the
setting, and `π_*𝕊_ℚ` acts by scalars; `D(𝕊_ℚ) = D(Hℚ) ≃ D(ℚ)` (Schwede, Ch. IV, p. 402).
Catalogue: ht-con-derived-category-of-a-ring-spectrum. -/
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
  exists_flatResolution := ⟨𝟭 G, 𝟙 _, fun M => ⟨trivial, by
    change S.stableEquivalence (𝟙 M)
    first
      | exact MorphismProperty.id_mem _ M
      | exact (inferInstance : IsIso (𝟙 M))
      | exact fun _ => inferInstance
      | exact inferInstanceAs (IsIso _)⟩⟩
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

/-- The class `2 ∈ π_0 𝕊_ℚ = ℚ`. -/
def two : freeSub 0 0 0 := ⟨2, fun h => absurd rfl h⟩

/-- Multiplication by `2` on `𝕊_ℚ`. -/
def mulTwo : free 0 0 ⟶ free 0 0 := fun _ => ModuleCat.ofHom ((2 : ℚ) • LinearMap.id)

/-- The left multiplication `λ_2 : F_0 S⁰ ∧ 𝕊_ℚ → 𝕊_ℚ` by `2 ∈ π_0 𝕊_ℚ` (Schwede, E.IV.16).
Catalogue: ht-con-cone-of-left-multiplication-by-a-homotopy-class. -/
def leftMulTwo : ratSphere.LeftMultiplication (M := ratSphere.self) (k := 0) two where
  n := 0
  m := 0
  hk := by simp
  hom := mulTwo
  map_freeClass := Subtype.ext (by
    change (2 : ℚ) • (1 : ℚ) = 2
    simp)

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

theorem val_unitClass (k : ℤ) : val (unitClass k) = if k = 0 then 1 else 0 := rfl

/-- On `𝕊_ℚ`, the action is the product of coordinates. -/
theorem val_actLin {a b c : ℤ} (h : a + b = c) (w : free 0 0 a) (y : free 0 0 b) :
    val (actLin (free 0 0) h w y) = val w * val y := by
  by_cases hb : b = 0
  · subst hb
    obtain rfl : a = c := by omega
    rw [actLin_pos]
    simp [tr, mul_comm]
  · rw [actLin_neg _ h hb, val_zero, val_eq_zero y (by simpa using hb), mul_zero]

theorem comparison_app (k : ℤ) (x : (S.naive k).obj (free 0 0)) :
    (S.comparison k).app (free 0 0) x = x := rfl

/-- The product law of the dimension levels: `[a + b = n + m] = [a = n] · [b = m]` for
`a ≤ n`, `b ≤ m`. -/
theorem val_unitClass_add {a b n m : ℕ} (ha : a ≤ n) (hb : b ≤ m) (h : (a : ℤ) - n + (b - m) =
    ((a + b : ℕ) : ℤ) - ((n + m : ℕ) : ℤ)) :
    val (actLin (free 0 0) h (unitClass ((a : ℤ) - n)) (unitClass ((b : ℤ) - m))) =
      val (unitClass (((a + b : ℕ) : ℤ) - ((n + m : ℕ) : ℤ))) := by
  rw [val_actLin, val_unitClass, val_unitClass, val_unitClass]
  split_ifs <;> first | (exfalso; push_cast at *; omega) | simp

/-- The signed product law of the dimension levels: `[a = n] · [b = m] = (−1)^{n(b−m)} · [a + b =
n + m]` for `a ≤ n`, `b ≤ m` (the sign is `+1` where the classes are nonzero). -/
theorem unitClass_act_sign {a b n m : ℕ} (ha : a ≤ n) (hb : b ≤ m)
    (h : (a : ℤ) - n + (b - m) = ((a + b : ℕ) : ℤ) - ((n + m : ℕ) : ℤ)) :
    actLin (free 0 0) h (unitClass ((a : ℤ) - n)) (unitClass ((b : ℤ) - m)) =
      ((-1 : ℤˣ) ^ ((n : ℤ) * ((b : ℤ) - m))) •
        unitClass (((a + b : ℕ) : ℤ) - ((n + m : ℕ) : ℤ)) := by
  rcases hb.eq_or_lt with rfl | hb
  · have hs : ((-1 : ℤˣ) ^ ((n : ℤ) * ((b : ℤ) - b))) = 1 := by
      rw [sub_self, mul_zero, zpow_zero]
    rw [hs, one_smul]
    exact val_injective (val_unitClass_add ha le_rfl h)
  · have h₁ : unitClass ((b : ℤ) - m) = 0 := val_injective (by
      rw [val_unitClass, if_neg (by omega)]
      rfl)
    have h₂ : unitClass (((a + b : ℕ) : ℤ) - ((n + m : ℕ) : ℤ)) = 0 := val_injective (by
      rw [val_unitClass, if_neg (by push_cast; omega)]
      rfl)
    rw [h₁, h₂, map_zero, smul_zero]

/-- The signed product law of the dimension levels, with the degrees `k = a - n`, `l = b - m` and
`s = k + l` as variables. -/
theorem unitClass_act_hom {a b n m : ℕ} {k l s : ℤ} (f : of a ⟶ of n) (g : of b ⟶ of m)
    (hk : (a : ℤ) - n = k) (hl : (b : ℤ) - m = l) (h : k + l = s) :
    actLin (free 0 0) h (unitClass k) (unitClass l) =
      ((-1 : ℤˣ) ^ ((n : ℤ) * l)) • unitClass s := by
  subst hk hl
  obtain rfl : s = ((a + b : ℕ) : ℤ) - ((n + m : ℕ) : ℤ) := by
    push_cast
    omega
  exact unitClass_act_sign (le f) (le g) h

/-- Geometric levels of `𝕊_ℚ` over the dimension poset `(ℕ, ≤, +)`: the level-`q` sphere
`Sᵈ`, `Mₙ = Rₙ` are the dimensions `d`, `n`, the cone `C(Sᵈ)` is `d + 1`, the actions are
`n + m = n + m`, and the glued sphere `C(S^{a+b}) ∧ Sᶜ ∪ Sᵃ ∧ C(S^{b+c})` is `1 + a + b + c`.
The class of `Sᵈ → R_q` is the unit `1 ∈ π_0 𝕊_ℚ` when `d = q` (the identity `S^q → 𝕊_q` of the
sphere spectrum) and `0` when `d < q` (such maps extend over the cone). This is the dimension
shadow of the based-space levels of Construction 2.8, not a category of based spaces: `V` is
thin, and no model over based spaces is built (Mathlib/Canon have no smash-product monoidal
structure on based spaces or based simplicial sets).
Catalogue: ht-con-geometric-representative-of-a-toda-bracket-from-based-map-nu. -/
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
  levelClass_coneIncl {d q k} hk u := val_injective (by
    have := le u
    simp only [val_of] at this
    rw [val_unitClass, if_neg (by omega)]
    rfl)
  ringLevelClass {_ _ k} _ _ := unitClass k
  ringLevelClass_coneIncl {d q k} hk u := val_injective (by
    have := le u
    simp only [val_of] at this
    rw [val_unitClass, if_neg (by omega)]
    rfl)
  comparison_levelClass_product := by
    intros
    exact unitClass_act_hom (by assumption) (by assumption) (by first | assumption | rfl)
      (by first | assumption | rfl) _
  comparison_ringLevelClass_ringProduct := by
    intros
    exact unitClass_act_hom (by assumption) (by assumption) (by first | assumption | rfl)
      (by first | assumption | rfl) _
  -- Two steps of `exists_lift` are exactness of the mapping cone (`S.exact_naive_cone`).
  -- * `l < 0`: then `y = 0`, so take `yt = 0`. The glued class is `0` unless `k = 0`, and then it is
  --   `x`, which `quotientIncl` kills, as `x` is the image of the free class.
  
  
  
  
  exists_lift := by
    intro a b n m k l hk hl f g H _ lam
    have zero_map : ∀ {A B : AddCommGrpCat.{0}} (α : A ⟶ B) (w : A), w = 0 →
        (ConcreteCategory.hom α) w = 0 := by
      intro A B α w hw
      rw [hw]
      exact map_zero α.hom
    have zero_right : ∀ {A B : AddCommGrpCat.{0}} (α : A →+ B) (w : A), w = 0 → α w = 0 := by
      intro A B α w hw
      rw [hw, map_zero]
    have zero_left : ∀ {A B D : AddCommGrpCat.{0}} (α : A →+ B →+ D) (w : A) (z : B), w = 0 →
        α w z = 0 := by
      intro A B D α w z hw
      rw [hw, map_zero]
      rfl
    have comp_zero : ∀ {A B D : AddCommGrpCat.{0}} (α : A ⟶ B) (β : B ⟶ D) (w : A) (x : B),
        (ConcreteCategory.hom α) w = x → α ≫ β = 0 → (ConcreteCategory.hom β) x = 0 := by
      intro A B D α β w x hw h0
      subst hw
      exact congrArg (fun γ : A ⟶ D => (ConcreteCategory.hom γ) w) h0
    have split : ∀ {T : Type} {P Q : T → Prop}, (∃ t, P t) → (∀ t, Q t) → ∃ t, P t ∧ Q t :=
      fun ⟨t, h⟩ h' => ⟨t, h, h' t⟩
    have hf := le f
    have hg := le g
    have hH := le H
    simp only [val_of] at hf hg hH
    obtain ⟨q, r, hqr, φ, hφ⟩ := lam
    by_cases hl0 : l = 0
    · have hk0 : k ≠ 0 := by omega
      have hφ0 := hφ.trans (zero_map _ _ (val_injective (by
        rw [val_unitClass, if_neg hk0]
        rfl)))
      refine split ?_ ?_
      · -- `φ` kills the free class, which generates, so `φ` is `0` on homotopy and `∂` is onto.
        have hlin : ∀ (i : ℤ)
            (w : (S.trueHomotopy i).obj (ratSphere.forget.obj (ratSphere.free q r))),
            (ConcreteCategory.hom ((S.trueHomotopy i).map (ratSphere.forget.map φ))) w = 0 := by
          intro i w
          have hb : k + (i - k) = i := by omega
          obtain ⟨y, rfl⟩ := (ratSphere.act_freeClass_bijective q r hqr hb).2 w
          refine (ratSphere.map_act φ hb (ratSphere.freeClass q r hqr) y).trans ?_
          exact zero_left _ _ _ hφ0
        exact exists_lift_of_exact
          (S.exact_naive_cone (1 + (k + l)) (ratSphere.forget.map φ))
          (susp_map_eq_zero (ratSphere.forget.map φ) (1 + (k + l)) (hlin (1 + (k + l) - 1)))
          ((S.trueHomotopy (1 + (k + l))).mapIso (ratSphere.forgetCone (Arrow.mk φ)))
          (S.suspIso (k + l) _) _
      · intro yt c p j hj h H' u _ _ _
        have hH' := le H'
        simp only [val_of] at hH'
        have hj0 : j ≠ 0 := by omega
        have hd : 1 + (k + l) + j ≠ 0 := by omega
        refine ⟨1, Eq.trans ?_ (Eq.symm (zero_right _ _ (zero_map _ _ ?_)))⟩
        · rw [one_smul]
          refine zero_map _ _ (zero_map _ _ ?_)
          exact val_injective (by
            rw [val_unitClass, if_neg hd]
            rfl)
        · exact val_injective (by
            rw [val_unitClass, if_neg hj0]
            rfl)
    · refine ⟨0, Eq.trans (zero_map _ _ rfl) (Eq.symm (zero_right _ _ (zero_map _ _ ?_))), ?_⟩
      · exact val_injective (by
          rw [val_unitClass, if_neg hl0]
          rfl)
      · intro c p j hj h H' u _ _ _
        have hh := le h
        simp only [val_of] at hh
        refine ⟨1, Eq.trans ?_ (Eq.symm (zero_left _ _ _ rfl))⟩
        rw [one_smul]
        by_cases hd : 1 + (k + l) + j = 0
        · have hdk : 1 + (k + l) + j = k := by omega
          try dsimp only
          generalize 1 + (k + l) + j = i at hdk ⊢
          subst hdk
          -- The map `φ` followed by the inclusion into its mapping cone is `0` on homotopy.
          refine comp_zero _ _ _ _ hφ ?_
          refine map_comp_eq_zero_of_iso (S.trueHomotopy i) _ _
            (ratSphere.forgetCone (Arrow.mk φ)) _ (ratSphere.forget_coneIncl (Arrow.mk φ)) ?_
          exact comp_eq_zero_of_exact (S.exact_naive_cone i (ratSphere.forget.map φ))
        · refine zero_map _ _ (zero_map _ _ ?_)
          exact val_injective (by
            rw [val_unitClass, if_neg hd]
            rfl)
  sphereMul_assoc _ _ _ := Subsingleton.elim _ _
  act_assoc _ _ _ := Subsingleton.elim _ _

/-- A nullhomotopy in the dimension levels: the product of the unit `S⁰ → M₀` (class `1`) with
the map `S⁰ → R₁` (class `0 ∈ π_{-1} 𝕊_ℚ`) extends over the cone `C(S⁰) = 1`.
Catalogue: ht-con-geometric-representative-of-a-toda-bracket-from-based-map-nu. -/
def dimNullhomotopy :
    dimLevels.Nullhomotopy (dimLevels.product (a := 0) (b := 0) (n := 0) (m := 1) (𝟙 _)
      (hom (show 0 ≤ 1 by omega))) where
  hom := 𝟙 _
  coneIncl_comp := Subsingleton.elim _ _

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.DerivedCategory
