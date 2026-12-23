import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Module.Rat
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.GradedObject

/-!
# Rational spectra

The rational stable homotopy category is the category of graded `ℚ`-vector spaces. Here it is made
into a homotopy setting, with the free spectra, their generators and the action of `π_* 𝕊_ℚ = ℚ`.
-/

open CategoryTheory Limits SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.RationalSpectra

/-- `ℚ`-vector spaces. -/
abbrev V : Type 1 := ModuleCat.{0} ℚ

/-- ℤ-graded `ℚ`-vector spaces. -/
abbrev G : Type 1 := GradedObject ℤ V

/-- Transport along an equality of degrees. -/
def tr (X : G) {a b : ℤ} (h : a = b) : X a ⟶ X b := eqToHom (congrArg X h)

/-- Morphisms of graded objects commute with transport. -/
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

/-- The unit of the shift equivalence is a transport. -/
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

/-- Transport of kernels there and back is the identity. -/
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

/-- `freeMap` sends the generator to the given element. -/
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

/-- The homotopy setting of rational spectra: graded `ℚ`-vector spaces, `π_k X = X_k`, all of them
Ω-spectra, the stable equivalences being the isomorphisms. -/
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

/-- Coordinates are additive. -/
@[simp] theorem val_add {m n : ℕ} {j : ℤ} (y y' : free m n j) : val (y + y') = val y + val y' :=
  rfl

/-- Coordinates are linear. -/
@[simp] theorem val_smul {m n : ℕ} {j : ℤ} (q : ℚ) (y : free m n j) : val (q • y) = q * val y :=
  rfl

/-- The coordinate of `0`. -/
@[simp] theorem val_zero {m n : ℕ} {j : ℤ} : val (0 : free m n j) = 0 := rfl

/-- An element of `F_m Sⁿ` is determined by its coordinate. -/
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

/-- In degree `0` the sphere acts by scalars. -/
theorem actLin_pos (X : G) {a c : ℤ} (h : a + 0 = c) (w : X a) (y : free 0 0 0) :
    actLin X h w y = val y • (tr X (show a = c by omega)).hom w := by
  simp [actLin]
  rfl

/-- Outside degree `0` the sphere acts by `0`. -/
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

/-- The mapping cone sequence of rational spectra is exact at `π_k X`: a class that `f` kills comes
from `π_{1+k} C(f)`. -/
theorem exists_coneConnecting_eq {X Y : G} (f : X ⟶ Y) (k : ℤ) (w : (S.trueHomotopy k).obj X)
    (hw : (S.trueHomotopy k).map f w = 0) :
    ∃ z : (S.trueHomotopy (1 + k)).obj (S.cone.obj (Arrow.mk f)), S.coneConnecting k f z = w := by
  have hn : (S.trueHomotopy (1 + k)).map (S.susp.map f) ((S.suspIso k X).hom w) = 0 := by
    have h := congrArg (fun φ => φ w) (congrArg ConcreteCategory.hom
      ((S.trueSusp k).naturality f))
    have h' : (S.trueHomotopy (1 + k)).map (S.susp.map f) ((S.suspIso k X).hom w) =
        (S.suspIso k Y).hom ((S.trueHomotopy k).map f w) := h.symm
    rw [h', hw, map_zero]
  let v : X (1 + k - 1) := (S.suspIso k X).hom w
  have hv : (f (1 + k - 1)).hom v = 0 := hn
  refine ⟨((0, ⟨v, hv⟩) : _ × LinearMap.ker (f (1 + k - 1)).hom), ?_⟩
  change (S.suspIso k X).inv ((S.suspIso k X).hom w) = w
  rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]
  rfl

/-- If `f` is `0` in degree `k`, then `π_k Y → π_k C(f)` is injective. -/
theorem coneIncl_injective {X Y : G} (f : X ⟶ Y) (k : ℤ) (hf : ∀ x, (f k).hom x = 0) :
    Function.Injective ((S.trueHomotopy k).map (S.coneIncl.app (Arrow.mk f))) := by
  intro y y' h
  have h₁ := congrArg Prod.fst h
  have h₂ := (Submodule.Quotient.eq _).1 h₁
  obtain ⟨x, hx⟩ := h₂
  exact sub_eq_zero.1 (hx.symm.trans (hf x))

/-- The mapping cone of an isomorphism has no homotopy. -/
theorem subsingleton_cone {X Y : G} (f : X ⟶ Y) (hf : ∀ d, Function.Bijective (f d).hom) (e : ℤ) :
    Subsingleton ((S.trueHomotopy e).obj (S.cone.obj (Arrow.mk f))) := by
  refine subsingleton_of_forall_eq (0 : (Y e ⧸ LinearMap.range (f e).hom) ×
    LinearMap.ker (f (e - 1)).hom) fun z => Prod.ext ?_ (Subtype.ext ?_)
  · obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.1
    obtain ⟨v, rfl⟩ := (hf e).2 y
    exact hy.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩)
  · exact (hf _).1 (z.2.2.trans (map_zero _).symm)

/-- A map `F_n Sᵐ → 𝕊_ℚ`, `m = n`, that takes the generator to an element with coordinate `1` is
bijective. -/
theorem bijective_of_val_eq_one {n m : ℕ} (hk : (m : ℤ) - n = 0) (f : free n m ⟶ free 0 0)
    (hf : val ((f 0).hom (freeOne n m hk)) = 1) (d : ℤ) : Function.Bijective (f d).hom := by
  by_cases hd : d = 0
  · subst hd
    have h (v : free n m 0) : val ((f 0).hom v) = val v := by
      have hv : v = val v • freeOne n m hk := val_injective (mul_one _).symm
      conv_lhs => rw [hv, map_smul, val_smul, hf, mul_one]
    exact ⟨fun v w hvw => val_injective ((h v).symm.trans ((congrArg val hvw).trans (h w))),
      fun y => ⟨val y • freeOne n m hk, val_injective ((h _).trans (mul_one _))⟩⟩
  · have h (v : free n m d) : v = 0 := val_injective (val_eq_zero v (by omega))
    have h' (y : free 0 0 d) : y = 0 := val_injective (val_eq_zero y (by simpa))
    exact ⟨fun v w _ => (h v).trans (h w).symm, fun y => ⟨0, (map_zero _).trans (h' y).symm⟩⟩

end ComplementaryLemmas.RationalSpectra
