import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open CategoryTheory CoordinateFree Opposite

open scoped Classical

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.Basic

/-- The zero inner-product space `ℝ⁰`. -/
abbrev R0 : Type := EuclideanSpace ℝ (Fin 0)

/-- `univ` in `ℝ⁰`: its one member is `0`. -/
abbrev univR0 : IndexingSet R0 := IndexingSet.univ

instance : Subsingleton R0 := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

/-- Any two subspaces of `ℝ⁰` agree. -/
theorem submodule_R0_eq (A B : Submodule ℝ R0) : A = B := by
  rw [(Submodule.eq_bot_of_subsingleton : A = ⊥), (Submodule.eq_bot_of_subsingleton : B = ⊥)]

instance : Subsingleton univR0 := ⟨fun V W => Subtype.ext (submodule_R0_eq _ _)⟩

instance (V W : univR0) : DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

instance (V W : univR0) : Subsingleton ↥(W.1 ⊓ V.1ᗮ) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim (a : R0) b)⟩

/-- Over `univ` in `ℝ⁰` every prespectrum is a spectrum. -/
theorem isSpectrum_R0 (X : Prespectrum.{0, 0} univR0) : Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ
      ContinuousMap.BasedMap (OnePoint.infty : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- The member `0` of `univ` in `ℝ⁰`. -/
def V0 : univR0 := ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ R0) from inferInstance⟩

/-- Maps of spectra over `ℝ⁰` agree once their levels agree pointwise. -/
theorem specHom_ext {X Y : Spectrum.{0, 0} univR0} {f g : X ⟶ Y}
    (h : ∀ V x, f.hom.map V x = g.hom.map V x) : f = g :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext (h V)))

/-- `X` with every level made indiscrete. -/
def indPre (X : Prespectrum.{0, 0} univR0) : Prespectrum.{0, 0} univR0 where
  space := X.space
  topologicalSpace _ := ⊤
  base := X.base
  structureMap V W h := @ContinuousMap.mk _ _ (@instTopologicalSpaceProd _ _ ⊤ _) ⊤
    (fun p => X.structureMap V W h p) continuous_top
  structureMap_base V W h a := X.structureMap_base V W h a
  structureMap_infty V W h x := X.structureMap_infty V W h x
  structureMap_self V x := X.structureMap_self V x
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b

/-- The spectrum `X` with indiscrete levels. -/
def indSpec (X : Spectrum.{0, 0} univR0) : Spectrum.{0, 0} univR0 :=
  ⟨indPre X.obj, isSpectrum_R0 _⟩

/-- A map of spectra is a map of the indiscrete ones. -/
def indMap {X Y : Spectrum.{0, 0} univR0} (f : X ⟶ Y) : indSpec X ⟶ indSpec Y :=
  ObjectProperty.homMk
    { map := fun V => ⟨f.hom.map V, continuous_top⟩
      map_base := f.hom.map_base
      map_structureMap := fun V W h p => f.hom.map_structureMap V W h p }

/-- The identity of `X`, into the indiscrete `X`. -/
def indUnit (X : Spectrum.{0, 0} univR0) : X ⟶ indSpec X :=
  ObjectProperty.homMk
    { map := fun V => ⟨id, continuous_top⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }

/-- The identity of the doubly indiscrete `X`, into the indiscrete `X`. -/
def indJoin (X : Spectrum.{0, 0} univR0) : indSpec (indSpec X) ⟶ indSpec X :=
  ObjectProperty.homMk
    { map := fun V => ⟨id, continuous_top⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }

/-- The idempotent monad `𝕃X = X` with indiscrete levels: its algebras are the based sets. -/
def indMonad : Monad (Spectrum.{0, 0} univR0) where
  obj := indSpec
  map := indMap
  map_id _ := specHom_ext fun _ _ => rfl
  map_comp _ _ := specHom_ext fun _ _ => rfl
  η := { app := indUnit, naturality := fun _ _ _ => specHom_ext fun _ _ => rfl }
  μ := { app := indJoin, naturality := fun _ _ _ => specHom_ext fun _ _ => rfl }
  assoc _ := specHom_ext fun _ _ => rfl
  left_unit _ := specHom_ext fun _ _ => rfl
  right_unit _ := specHom_ext fun _ _ => rfl

/-- The `𝕃`-spectra. -/
abbrev Alg : Type 1 := indMonad.Algebra

/-- The based set of an `𝕃`-spectrum: its level at `0`. -/
abbrev car (M : Alg) : Type := M.A.obj.space V0

/-- The base point. -/
abbrev pt (M : Alg) : car M := M.A.obj.base V0

/-- The based function of a map of `𝕃`-spectra. -/
def fn {M N : Alg} (f : M ⟶ N) : car M → car N := f.f.hom.map V0

@[simp] theorem fn_id (M : Alg) (x : car M) : fn (𝟙 M) x = x := rfl

@[simp] theorem fn_comp {M N P : Alg} (f : M ⟶ N) (g : N ⟶ P) (x : car M) :
    fn (f ≫ g) x = fn g (fn f x) := rfl

@[simp] theorem fn_base {M N : Alg} (f : M ⟶ N) : fn f (pt M) = pt N := f.f.hom.map_base V0

/-- The structure map of an algebra is the identity. -/
theorem a_apply (M : Alg) (V : univR0) (x : M.A.obj.space V) : M.a.hom.map V x = x :=
  congrArg (fun f : M.A ⟶ M.A => f.hom.map V x) M.unit

/-- The levels of an `𝕃`-spectrum are indiscrete: every function into one is continuous. -/
theorem continuous_into (M : Alg) (V : univR0) {Y : Type} {t : TopologicalSpace Y}
    (g : Y → M.A.obj.space V) : Continuous g := by
  have hg : @Continuous Y (M.A.obj.space V) _ ⊤ g := continuous_top
  have : Continuous fun y => M.a.hom.map V (g y) := (M.a.hom.map V).continuous.comp hg
  simpa only [a_apply] using this

/-- Maps of `𝕃`-spectra agree once their based functions agree. -/
theorem hom_ext' {M N : Alg} {f g : M ⟶ N} (h : ∀ x, fn f x = fn g x) : f = g := by
  refine Monad.Algebra.Hom.ext (specHom_ext fun V x => ?_)
  obtain rfl : V = V0 := Subsingleton.elim _ _
  exact h x

/-- Transport from level `V` to level `0`. -/
def tr (M : Alg) (V : univR0) (x : M.A.obj.space V) : car M :=
  cast (congrArg M.A.obj.space (Subsingleton.elim V V0)) x

/-- Transport from level `0` to level `V`. -/
def tr' (M : Alg) (V : univR0) (x : car M) : M.A.obj.space V :=
  cast (congrArg M.A.obj.space (Subsingleton.elim V0 V)) x

/-- The constant prespectrum of a set, with indiscrete levels. -/
abbrev cPre (Z : Type) (z : Z) : Prespectrum.{0, 0} univR0 where
  space _ := Z
  topologicalSpace _ := ⊤
  base _ := z
  structureMap _ _ _ := @ContinuousMap.mk _ _ (@instTopologicalSpaceProd _ _ ⊤ _) ⊤
    (fun p => p.2.elim z fun _ => p.1) continuous_top
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The `𝕃`-spectrum of a based set `(Z, z)`. -/
abbrev mkAlg (Z : Type) (z : Z) : Alg where
  A := ⟨cPre Z z, isSpectrum_R0 _⟩
  a := ObjectProperty.homMk
    { map := fun _ => @ContinuousMap.mk Z Z ⊤ ⊤ id continuous_top
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }
  unit := specHom_ext fun _ _ => rfl
  assoc := specHom_ext fun _ _ => rfl

/-- The map `M → (Z, z)` of a based function. -/
def toMk (M : Alg) {Z : Type} {z : Z} (φ : car M → Z) (hφ : φ (pt M) = z) :
    M ⟶ mkAlg Z z where
  f := ObjectProperty.homMk
    { map := fun V => @ContinuousMap.mk _ _ (M.A.obj.topologicalSpace V)
        ((mkAlg Z z).A.obj.topologicalSpace V) (fun x => φ (tr M V x)) continuous_top
      map_base := fun V => by
        obtain rfl : V = V0 := Subsingleton.elim _ _
        exact hφ
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        obtain rfl : V = V0 := Subsingleton.elim _ _
        obtain rfl : W = V0 := Subsingleton.elim _ _
        induction a using OnePoint.rec with
        | infty => exact (congrArg φ (M.A.obj.structureMap_infty _ _ _ x)).trans hφ
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact congrArg φ (M.A.obj.structureMap_self _ x) }
  h := specHom_ext fun V x => congrArg (fun y => φ (tr M V y)) (a_apply M V x).symm

/-- The map `(Z, z) → M` of a based function. -/
def ofMk (M : Alg) {Z : Type} {z : Z} (ψ : Z → car M) (hψ : ψ z = pt M) :
    mkAlg Z z ⟶ M where
  f := ObjectProperty.homMk
    { map := fun V => @ContinuousMap.mk _ _ ((mkAlg Z z).A.obj.topologicalSpace V)
        (M.A.obj.topologicalSpace V) (fun y => tr' M V (ψ y)) (continuous_into M V _)
      map_base := fun V => by
        obtain rfl : V = V0 := Subsingleton.elim _ _
        exact hψ
      map_structureMap := fun V W h p => by
        obtain ⟨y, a⟩ := p
        obtain rfl : V = V0 := Subsingleton.elim _ _
        obtain rfl : W = V0 := Subsingleton.elim _ _
        induction a using OnePoint.rec with
        | infty => exact hψ.trans (M.A.obj.structureMap_infty _ _ _ _).symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact (M.A.obj.structureMap_self _ _).symm }
  h := specHom_ext fun V y => by
    change M.a.hom.map V (tr' M V (ψ y)) = tr' M V (ψ y)
    rw [a_apply]

@[simp] theorem fn_toMk (M : Alg) {Z : Type} {z : Z} (φ : car M → Z) (hφ : φ (pt M) = z)
    (x : car M) : fn (toMk M φ hφ) x = φ x := rfl

@[simp] theorem fn_ofMk (M : Alg) {Z : Type} {z : Z} (ψ : Z → car M) (hψ : ψ z = pt M)
    (y : Z) : fn (ofMk M ψ hψ) y = ψ y := rfl

/-- An isomorphism of based sets is one of `𝕃`-spectra. -/
def isoMk {Z Z' : Type} {z : Z} {z' : Z'} (e : Z ≃ Z') (he : e z = z') :
    mkAlg Z z ≅ mkAlg Z' z' where
  hom := toMk _ e he
  inv := toMk _ e.symm (by subst he; exact e.symm_apply_apply z)
  hom_inv_id := hom_ext' fun x => e.symm_apply_apply x
  inv_hom_id := hom_ext' fun x => e.apply_symm_apply x

/-- The non-base points of an `𝕃`-spectrum. -/
abbrev Pt (M : Alg) : Type := {m : car M // m ≠ pt M}

/-- A based function on non-base points (`none` for the base point). -/
def fo {M N : Alg} (f : M ⟶ N) (m : Pt M) : Option (Pt N) :=
  if h : fn f m.1 = pt N then none else some ⟨fn f m.1, h⟩

@[simp] theorem fo_id (M : Alg) (m : Pt M) : fo (𝟙 M) m = some m := by
  simp [fo, m.2]

@[simp] theorem fo_comp {M N P : Alg} (f : M ⟶ N) (g : N ⟶ P) (m : Pt M) :
    fo (f ≫ g) m = (fo f m).bind (fo g) := by
  unfold fo
  by_cases h : fn f m.1 = pt N
  · simp [h]
  · rw [dif_neg h, Option.bind_some]
    rfl

/-- The non-base point, or the base point. -/
def toCar {M : Alg} : Option (Pt M) → car M
  | none => pt M
  | some m => m.1

/-- A point, as a non-base point or `none`. -/
def ofCar {M : Alg} (m : car M) : Option (Pt M) :=
  if h : m = pt M then none else some ⟨m, h⟩

@[simp] theorem toCar_none (M : Alg) : toCar (none : Option (Pt M)) = pt M := rfl
@[simp] theorem toCar_some {M : Alg} (m : Pt M) : toCar (some m) = m.1 := rfl
@[simp] theorem ofCar_pt (M : Alg) : ofCar (pt M) = none := by simp [ofCar]
@[simp] theorem ofCar_val {M : Alg} (m : Pt M) : ofCar m.1 = some m := by simp [ofCar, m.2]
@[simp] theorem toCar_ofCar {M : Alg} (m : car M) : toCar (ofCar m) = m := by
  unfold ofCar; split_ifs with h <;> simp [h]

theorem fo_eq {M N : Alg} (f : M ⟶ N) (m : Pt M) : fo f m = ofCar (fn f m.1) := rfl

@[simp] theorem toCar_fo {M N : Alg} (f : M ⟶ N) (m : Pt M) : toCar (fo f m) = fn f m.1 := by
  rw [fo_eq, toCar_ofCar]

/-- The pair of two optional non-base points. -/
def pair {α β : Type} (a : Option α) (b : Option β) : Option (α × β) :=
  a.bind fun a => b.map fun b => (a, b)

@[simp] theorem pair_none_left {α β : Type} (b : Option β) : pair (none : Option α) b = none :=
  rfl
@[simp] theorem pair_none_right {α β : Type} (a : Option α) : pair a (none : Option β) = none := by
  cases a <;> rfl
@[simp] theorem pair_some {α β : Type} (a : α) (b : β) : pair (some a) (some b) = some (a, b) :=
  rfl

/-- `M ∧ N = (M ∖ *) × (N ∖ *) ⊔ {*}`. -/
abbrev smObj (M N : Alg) : Alg := mkAlg (Option (Pt M × Pt N)) none

/-- `f ∧ g`. -/
def smMap {M M' N N' : Alg} (f : M ⟶ M') (g : N ⟶ N') : smObj M N ⟶ smObj M' N' :=
  toMk _ (fun x => x.bind fun p => pair (fo f p.1) (fo g p.2)) rfl

@[simp] theorem fn_smMap {M M' N N' : Alg} (f : M ⟶ M') (g : N ⟶ N') (x) :
    fn (smMap f g) x = x.bind fun p => pair (fo f p.1) (fo g p.2) := rfl

theorem smMap_id (M N : Alg) : smMap (𝟙 M) (𝟙 N) = 𝟙 _ :=
  hom_ext' fun x => by rcases x with _ | ⟨a, b⟩ <;> simp

theorem smMap_comp {M M' M'' N N' N'' : Alg} (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N')
    (g' : N' ⟶ N'') : smMap (f ≫ f') (g ≫ g') = smMap f g ≫ smMap f' g' :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · simp only [fn_smMap, Option.bind_some, fo_comp, fn_comp]
      cases fo f a <;> cases fo g b <;> simp

/-- The smash product functor. -/
abbrev smash : Alg ⥤ Alg ⥤ Alg where
  obj M :=
    { obj := smObj M
      map := fun g => smMap (𝟙 M) g
      map_id := fun N => smMap_id M N
      map_comp := fun g g' => by rw [← smMap_comp, Category.id_comp] }
  map f :=
    { app := fun N => smMap f (𝟙 N)
      naturality := fun _ _ g => by
        change smMap (𝟙 _) g ≫ smMap f (𝟙 _) = smMap f (𝟙 _) ≫ smMap (𝟙 _) g
        rw [← smMap_comp, ← smMap_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id M := NatTrans.ext (funext fun N => smMap_id M N)
  map_comp f f' := NatTrans.ext (funext fun N => by
    change smMap (f ≫ f') (𝟙 N) = smMap f (𝟙 N) ≫ smMap f' (𝟙 N)
    rw [← smMap_comp, Category.id_comp])

@[simp] theorem smash_obj_obj (M N : Alg) : (smash.obj M).obj N = smObj M N := rfl
@[simp] theorem smash_obj_map (M : Alg) {N N' : Alg} (g : N ⟶ N') :
    (smash.obj M).map g = smMap (𝟙 M) g := rfl
@[simp] theorem smash_map_app {M M' : Alg} (f : M ⟶ M') (N : Alg) :
    (smash.map f).app N = smMap f (𝟙 N) := rfl

@[simp] theorem ofCar_mk_none {Z : Type} : ofCar (M := mkAlg (Option Z) none) none = none :=
  ofCar_pt _
@[simp] theorem ofCar_mk_some {Z : Type} (p : Z) :
    ofCar (M := mkAlg (Option Z) none) (some p) = some ⟨some p, Option.some_ne_none _⟩ :=
  ofCar_val (M := mkAlg (Option Z) none) ⟨some p, Option.some_ne_none _⟩

theorem ofCar_fn {M N : Alg} (f : M ⟶ N) (m : car M) : ofCar (fn f m) = (ofCar m).bind (fo f) := by
  by_cases h : m = pt M
  · subst h; simp
  · rw [show ofCar m = some ⟨m, h⟩ from dif_neg h, Option.bind_some]; rfl

/-- `α : (M ∧ N) ∧ P → M ∧ (N ∧ P)`. -/
def assocFun (M N P : Alg) : Option (Pt (smObj M N) × Pt P) → Option (Pt M × Pt (smObj N P))
  | none => none
  | some (⟨none, h⟩, _) => (h rfl).elim
  | some (⟨some (a, b), _⟩, c) => some (a, ⟨some (b, c), Option.some_ne_none _⟩)

/-- `α⁻¹`. -/
def assocInv (M N P : Alg) : Option (Pt M × Pt (smObj N P)) → Option (Pt (smObj M N) × Pt P)
  | none => none
  | some (_, ⟨none, h⟩) => (h rfl).elim
  | some (a, ⟨some (b, c), _⟩) => some (⟨some (a, b), Option.some_ne_none _⟩, c)

/-- `α` as an equivalence. -/
def assocEquiv (M N P : Alg) :
    Option (Pt (smObj M N) × Pt P) ≃ Option (Pt M × Pt (smObj N P)) where
  toFun := assocFun M N P
  invFun := assocInv M N P
  left_inv := by
    rintro (_ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩)
    · rfl
    · exact (h rfl).elim
    · rfl
  right_inv := by
    rintro (_ | ⟨a, ⟨_ | ⟨b, c⟩, h⟩⟩)
    · rfl
    · exact (h rfl).elim
    · rfl

/-- `α : (M ∧ N) ∧ P ≅ M ∧ (N ∧ P)`. -/
def assocIso (M N P : Alg) : smObj (smObj M N) P ≅ smObj M (smObj N P) :=
  isoMk (assocEquiv M N P) rfl

@[simp] theorem fn_assocIso (M N P : Alg) (x) : fn (assocIso M N P).hom x = assocFun M N P x :=
  rfl

/-- `τ : M ∧ N ≅ N ∧ M`. -/
def braidIso (M N : Alg) : smObj M N ≅ smObj N M :=
  isoMk (Equiv.optionCongr (Equiv.prodComm _ _)) rfl

@[simp] theorem fn_braidIso (M N : Alg) (x) :
    fn (braidIso M N).hom x = x.map Prod.swap := rfl

/-- The sphere `S = S⁰ = {*, 1}`. -/
abbrev sphere : Alg := mkAlg (Option Unit) none

/-- `λ : S ∧ M → M`, `(1, m) ↦ m`. -/
def unitMapApp (M : Alg) : smObj sphere M ⟶ M :=
  ofMk M (fun x => toCar (x.map Prod.snd)) rfl

@[simp] theorem fn_unitMapApp (M : Alg) (x) : fn (unitMapApp M) x = toCar (x.map Prod.snd) := rfl

/-- `λ` as a natural transformation. -/
def unitMap : smash.obj sphere ⟶ 𝟭 Alg where
  app := unitMapApp
  naturality _ _ f := hom_ext' fun x => by
    rcases x with _ | ⟨s, m⟩
    · exact (fn_base f).symm
    · change toCar ((pair (fo (𝟙 sphere) s) (fo f m)).map Prod.snd) = fn f m.1
      rw [fo_id]
      cases h : fo f m
      · rw [pair_none_right, Option.map_none, toCar_none, ← toCar_fo, h, toCar_none]
      · rw [pair_some, Option.map_some, toCar_some, ← toCar_fo, h, toCar_some]

/-- `F(N, P)`: the based functions `N → P`. -/
abbrev fnObj (N P : Alg) : Alg :=
  mkAlg {φ : car N → car P // φ (pt N) = pt P} ⟨fun _ => pt P, rfl⟩

/-- `F(f, g) : F(N, P) → F(N', P')`, `φ ↦ g ∘ φ ∘ f`. -/
def fnMap {N N' P P' : Alg} (f : N' ⟶ N) (g : P ⟶ P') : fnObj N P ⟶ fnObj N' P' :=
  toMk _ (fun φ => ⟨fun n => fn g (φ.1 (fn f n)), by
      show fn g (φ.1 (fn f (pt N'))) = pt P'
      rw [fn_base, φ.2, fn_base]⟩)
    (Subtype.ext (funext fun _ => fn_base g))

@[simp] theorem fn_fnMap_apply {N N' P P' : Alg} (f : N' ⟶ N) (g : P ⟶ P') (φ) (n : car N') :
    (fn (fnMap f g) φ).1 n = fn g (φ.1 (fn f n)) := rfl

/-- The function-object functor `F`. -/
def function : Algᵒᵖ ⥤ Alg ⥤ Alg where
  obj N :=
    { obj := fnObj N.unop
      map := fun g => fnMap (𝟙 _) g
      map_id := fun _ => hom_ext' fun _ => rfl
      map_comp := fun _ _ => hom_ext' fun _ => rfl }
  map f :=
    { app := fun P => fnMap f.unop (𝟙 P)
      naturality := fun _ _ _ => hom_ext' fun _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => hom_ext' fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => hom_ext' fun _ => rfl)

/-- The unit `M → F(N, M ∧ N)`, `m ↦ (n ↦ m ∧ n)`. -/
def adjUnitApp (N M : Alg) : M ⟶ fnObj N (smObj M N) :=
  toMk M (fun m => ⟨fun n => pair (ofCar m) (ofCar n), by
      show pair (ofCar m) (ofCar (pt N)) = none
      rw [ofCar_pt, pair_none_right]⟩)
    (Subtype.ext (funext fun n => by
      show pair (ofCar (pt M)) (ofCar n) = none
      rw [ofCar_pt, pair_none_left]))

/-- The counit `F(N, P) ∧ N → P`, `(φ, n) ↦ φ(n)`. -/
def adjCounitApp (N P : Alg) : smObj (fnObj N P) N ⟶ P :=
  ofMk P (fun x => x.elim (pt P) fun p => p.1.1.1 p.2.1) rfl

@[simp] theorem fn_adjUnitApp_apply (N M : Alg) (m : car M) (n : car N) :
    (fn (adjUnitApp N M) m).1 n = pair (ofCar m) (ofCar n) := rfl

@[simp] theorem fn_adjCounitApp (N P : Alg) (x) :
    fn (adjCounitApp N P) x = x.elim (pt P) fun p => p.1.1.1 p.2.1 := rfl

theorem counit_eval {X N P : Alg} (F : X ⟶ fnObj N P) (φ : Pt X) (n : Option (Pt N)) :
    (pair (fo F φ) n).elim (pt P) (fun p => p.1.1.1 p.2.1) = (fn F φ.1).1 (toCar n) := by
  unfold fo
  split_ifs with h
  · rw [pair_none_left, h]
    cases n <;> rfl
  · cases n with
    | none => exact ((fn F φ.1).2).symm
    | some n => rfl

/-- `(− ∧ N) ⊣ F(N, −)`. -/
def adj (N : Alg) : smash.flip.obj N ⊣ function.obj (op N) where
  unit :=
    { app := adjUnitApp N
      naturality := fun M M' f => hom_ext' fun m => Subtype.ext (funext fun n => by
        change pair (ofCar (fn f m)) (ofCar n) =
          (pair (ofCar m) (ofCar n)).bind fun p => pair (fo f p.1) (fo (𝟙 N) p.2)
        rw [ofCar_fn]
        cases ofCar m <;> cases ofCar n <;> simp) }
  counit :=
    { app := adjCounitApp N
      naturality := fun P P' g => hom_ext' fun x => by
        rcases x with _ | ⟨φ, n⟩
        · exact (fn_base g).symm
        · change (pair (fo (fnMap (𝟙 N) g) φ) (fo (𝟙 N) n)).elim (pt P')
              (fun p => p.1.1.1 p.2.1) = fn g (φ.1.1 n.1)
          rw [fo_id]
          exact counit_eval (fnMap (𝟙 N) g) φ (some n) }
  left_triangle_components M := hom_ext' fun x => by
    rcases x with _ | ⟨m, n⟩
    · rfl
    · change (pair (fo (adjUnitApp N M) m) (fo (𝟙 N) n)).elim _ (fun p => p.1.1.1 p.2.1) = _
      rw [fo_id]
      refine (counit_eval (adjUnitApp N M) m (some n)).trans ?_
      change pair (ofCar m.1) (ofCar n.1) = some (m, n)
      rw [ofCar_val, ofCar_val, pair_some]
  right_triangle_components P := hom_ext' fun φ => Subtype.ext (funext fun n => by
    change (pair (ofCar (M := fnObj N P) φ) (ofCar (M := N) n)).elim (pt P)
      (fun p => p.1.1.1 p.2.1) = φ.1 n
    by_cases hφ : φ = pt (fnObj N P)
    · subst hφ
      rw [ofCar_pt, pair_none_left]
      rfl
    · rw [show ofCar (M := fnObj N P) φ = some ⟨φ, hφ⟩ from dif_neg hφ]
      by_cases hn : n = pt N
      · subst hn
        rw [ofCar_pt, pair_none_right]
        exact φ.2.symm
      · rw [show ofCar n = some ⟨n, hn⟩ from dif_neg hn, pair_some]
        rfl)

theorem conjugate_flip_map {N N' : Alg} (f : N ⟶ N') :
    conjugateEquiv (adj N') (adj N) (smash.flip.map f) = function.map f.op := by
  refine NatTrans.ext (funext fun P => ?_)
  rw [conjugateEquiv_apply_app]
  refine hom_ext' fun φ => Subtype.ext (funext fun n => ?_)
  change ((pair (ofCar (M := fnObj N' P) φ) (ofCar (M := N) n)).bind fun p =>
      pair (fo (𝟙 (fnObj N' P)) p.1) (fo f p.2)).elim (pt P) (fun p => p.1.1.1 p.2.1) =
    φ.1 (fn f n)
  by_cases hφ : φ = pt (fnObj N' P)
  · subst hφ
    rw [ofCar_pt, pair_none_left]
    rfl
  · rw [show ofCar (M := fnObj N' P) φ = some ⟨φ, hφ⟩ from dif_neg hφ]
    by_cases hn : n = pt N
    · subst hn
      rw [ofCar_pt, pair_none_right, fn_base]
      exact φ.2.symm
    · rw [show ofCar n = some ⟨n, hn⟩ from dif_neg hn, pair_some, Option.bind_some, fo_id]
      have := counit_eval (𝟙 (fnObj N' P)) ⟨φ, hφ⟩ (fo f ⟨n, hn⟩)
      rw [fo_id, toCar_fo] at this
      exact this

/-- `Mʲ = (M ∖ *)ʲ ⊔ {*}`. -/
abbrev pwObj (j : ℕ) (M : Alg) : Alg := mkAlg (Option (Fin j → Pt M)) none

/-- A family is all-`some`. -/
def allSome {j : ℕ} {β : Type} (w : Fin j → Option β) : Option (Fin j → β) :=
  if h : ∀ i, (w i).isSome then some fun i => (w i).get (h i) else none

@[simp] theorem allSome_some {j : ℕ} {β : Type} (u : Fin j → β) :
    allSome (fun i => some (u i)) = some u :=
  dif_pos fun _ => rfl

theorem allSome_eq_none {j : ℕ} {β : Type} (w : Fin j → Option β) (i : Fin j)
    (h : w i = none) : allSome w = none :=
  dif_neg fun h' => by simpa [h] using h' i

theorem allSome_cases {j : ℕ} {β : Type} (w : Fin j → Option β) :
    (∃ u : Fin j → β, w = fun i => some (u i)) ∨ ∃ i, w i = none := by
  by_cases hw : ∀ i, (w i).isSome
  · exact Or.inl ⟨fun i => (w i).get (hw i), funext fun i => (Option.some_get _).symm⟩
  · obtain ⟨i, hi⟩ := not_forall.1 hw
    exact Or.inr ⟨i, Option.not_isSome_iff_eq_none.1 hi⟩

theorem allSome_bind {j : ℕ} {β γ : Type} (w : Fin j → Option β) (G : β → Option γ) :
    allSome (fun i => (w i).bind G) = (allSome w).bind fun u => allSome fun i => G (u i) := by
  rcases allSome_cases w with ⟨u, rfl⟩ | ⟨i, hi⟩
  · simp
  · rw [allSome_eq_none (fun i => (w i).bind G) i (by simp [hi]), allSome_eq_none _ i hi]
    rfl

theorem allSome_perm {j : ℕ} {β : Type} (w : Fin j → Option β) (σ : Equiv.Perm (Fin j)) :
    allSome (fun i => w (σ i)) = (allSome w).map fun u => u ∘ σ := by
  rcases allSome_cases w with ⟨u, rfl⟩ | ⟨i, hi⟩
  · simp only [allSome_some, Option.map_some]
    rfl
  · rw [allSome_eq_none (fun i => w (σ i)) (σ.symm i) (by simp [hi]), allSome_eq_none _ i hi]
    rfl

theorem allSome_one {β : Type} (w : Fin 1 → Option β) :
    allSome w = (w 0).map fun b _ => b := by
  rcases allSome_cases w with ⟨u, rfl⟩ | ⟨i, hi⟩
  · simp only [allSome_some, Option.map_some]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [allSome_eq_none _ 0 hi, hi]
    rfl

/-- `fʲ : Mʲ → Nʲ`. -/
def pwMap (j : ℕ) {M N : Alg} (f : M ⟶ N) : pwObj j M ⟶ pwObj j N :=
  toMk _ (fun x => x.bind fun v => allSome fun i => fo f (v i)) rfl

@[simp] theorem fn_pwMap (j : ℕ) {M N : Alg} (f : M ⟶ N) (x) :
    fn (pwMap j f) x = x.bind fun v => allSome fun i => fo f (v i) := rfl

/-- The power functor `M ↦ Mʲ`. -/
abbrev power (j : ℕ) : Alg ⥤ Alg where
  obj := pwObj j
  map := pwMap j
  map_id M := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · simp
  map_comp f g := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · simp only [fn_pwMap, Option.bind_some, fo_comp, fn_comp]
      exact allSome_bind _ _

/-- `σ ∈ Σⱼ` acting on `Mʲ` by `v ↦ v ∘ σ`. -/
def powerAct (j : ℕ) (σ : Equiv.Perm (Fin j)) : power j ⟶ power j where
  app M := toMk _ (fun x => x.map fun v => v ∘ σ) rfl
  naturality M N f := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · change (allSome fun i => fo f (v i)).map (fun v => v ∘ σ) =
        allSome fun i => fo f (v (σ i))
      rw [allSome_perm (fun i => fo f (v i)) σ]

@[simp] theorem fn_powerAct (j : ℕ) (σ : Equiv.Perm (Fin j)) (M : Alg) (x) :
    fn ((powerAct j σ).app M) x = x.map fun v => v ∘ σ := rfl

/-- `(Fin 0 → α) ≃ Unit`. -/
def finZeroEquiv (α : Type) : (Fin 0 → α) ≃ Unit where
  toFun _ := ()
  invFun _ := fun i => i.elim0
  left_inv _ := funext fun i => i.elim0
  right_inv _ := rfl

/-- `M⁰ = S`. -/
def powerZero : power 0 ≅ (Functor.const Alg).obj sphere :=
  NatIso.ofComponents (fun M => isoMk (Equiv.optionCongr (finZeroEquiv (Pt M))) rfl)
    fun f => hom_ext' fun x => by
      rcases x with _ | v
      · rfl
      · change Option.map _ (allSome fun i => fo f (v i)) = Option.map _ (some v)
        rcases allSome_cases (fun i => fo f (v i)) with ⟨u, hu⟩ | ⟨i, _⟩
        · rw [hu, allSome_some]
          rfl
        · exact i.elim0

/-- `M¹ → M`. -/
def powerOneHom (M : Alg) : pwObj 1 M ⟶ M := ofMk M (fun x => toCar (x.map fun v => v 0)) rfl

/-- `M → M¹`. -/
def powerOneInv (M : Alg) : M ⟶ pwObj 1 M :=
  toMk M (fun m => (ofCar m).map fun a _ => a) (by rw [ofCar_pt]; rfl)

/-- `M¹ = M`. -/
def powerOne : power 1 ≅ 𝟭 Alg :=
  NatIso.ofComponents
    (fun M =>
      { hom := powerOneHom M
        inv := powerOneInv M
        hom_inv_id := hom_ext' fun x => by
          rcases x with _ | v
          · change Option.map _ (ofCar (pt M)) = none
            rw [ofCar_pt]
            rfl
          · change Option.map _ (ofCar (v 0).1) = some v
            rw [ofCar_val, Option.map_some]
            congr 1
            funext i
            rw [Subsingleton.elim i 0]
        inv_hom_id := hom_ext' fun m => by
          change toCar (Option.map _ (Option.map _ (ofCar m))) = m
          rw [Option.map_map]
          exact (congrArg toCar Option.map_id').trans (toCar_ofCar m) })
    fun {M N} f => hom_ext' fun x => by
      rcases x with _ | v
      · exact (fn_base f).symm
      · change toCar (Option.map _ (allSome fun i => fo f (v i))) = fn f (v 0).1
        rw [allSome_one, Option.map_map]
        exact (congrArg toCar Option.map_id').trans (toCar_fo f (v 0))

/-- `M^{j+2} → M^{j+1} ∧ M`, `v ↦ (init v, v last)`. -/
def succFun (j : ℕ) (M : Alg) : Option (Fin (j + 2) → Pt M) →
    Option (Pt (pwObj (j + 1) M) × Pt M) :=
  Option.map fun v => (⟨some (Fin.init v), Option.some_ne_none _⟩, v (Fin.last _))

/-- `M^{j+1} ∧ M → M^{j+2}`, `(w, m) ↦ snoc w m`. -/
def succInv (j : ℕ) (M : Alg) : Option (Pt (pwObj (j + 1) M) × Pt M) →
    Option (Fin (j + 2) → Pt M)
  | none => none
  | some (⟨none, h⟩, _) => (h rfl).elim
  | some (⟨some w, _⟩, m) => some (Fin.snoc (α := fun _ => Pt M) w m)

/-- `M^{j+2} ≅ M^{j+1} ∧ M`. -/
def powerSucc (j : ℕ) (M : Alg) : pwObj (j + 2) M ≅ smObj (pwObj (j + 1) M) M :=
  isoMk
    { toFun := succFun j M
      invFun := succInv j M
      left_inv := by
        rintro (_ | v)
        · rfl
        · exact congrArg some (Fin.snoc_init_self (α := fun _ => Pt M) v)
      right_inv := by
        rintro (_ | ⟨⟨_ | w, h⟩, m⟩)
        · rfl
        · exact (h rfl).elim
        · change some (_, _) = some (_, m)
          simp only [Fin.init_snoc, Fin.snoc_last] }
    rfl

@[simp] theorem fn_powerSucc (j : ℕ) (M : Alg) (x) :
    fn (powerSucc j M).hom x = succFun j M x := rfl

@[simp] theorem fo_mk_some {Z Z' : Type} (F : mkAlg (Option Z) none ⟶ mkAlg (Option Z') none)
    (p : Z) (h) : fo F ⟨some p, h⟩ =
      (fn F (some p)).map fun q => ⟨some q, Option.some_ne_none _⟩ := by
  rw [fo_eq]
  cases fn F (some p) <;> simp

theorem succFun_allSome (j : ℕ) (N : Alg) (w : Fin (j + 2) → Option (Pt N)) :
    succFun j N (allSome w) =
      pair ((allSome fun i : Fin (j + 1) => w i.castSucc).map fun q =>
        (⟨some q, Option.some_ne_none _⟩ : Pt (pwObj (j + 1) N))) (w (Fin.last _)) := by
  rcases allSome_cases w with ⟨u, rfl⟩ | ⟨i, hi⟩
  · simp only [allSome_some]
    rfl
  · rw [allSome_eq_none w i hi]
    revert hi
    refine Fin.lastCases (fun hi => ?_) (fun i hi => ?_) i
    · rw [hi, pair_none_right]
      rfl
    · rw [allSome_eq_none (fun i : Fin (j + 1) => w i.castSucc) i hi]
      rfl

theorem powerSucc_nat (j : ℕ) {M N : Alg} (f : M ⟶ N) :
    pwMap (j + 2) f ≫ (powerSucc j N).hom =
      (powerSucc j M).hom ≫ smMap (pwMap (j + 1) f) f := hom_ext' fun x => by
  rcases x with _ | v
  · rfl
  · change succFun j N (allSome fun i => fo f (v i)) =
      pair (fo (pwMap (j + 1) f) ⟨some (Fin.init v), Option.some_ne_none _⟩)
        (fo f (v (Fin.last _)))
    rw [succFun_allSome]
    exact congrArg (pair · (fo f (v (Fin.last _))))
      (fo_mk_some (Z := Fin (j + 1) → Pt M) (Z' := Fin (j + 1) → Pt N) (pwMap (j + 1) f)
        (Fin.init v) (Option.some_ne_none _)).symm

theorem powerSucc_nat_left (j : ℕ) {M N : Alg} (f : M ⟶ N) :
    pwMap (j + 2) f ≫ (powerSucc j N).hom =
      (powerSucc j M).hom ≫ smMap (pwMap (j + 1) f) (𝟙 M) ≫ smMap (𝟙 (pwObj (j + 1) N)) f := by
  rw [← smMap_comp, Category.comp_id, Category.id_comp]
  exact powerSucc_nat j f

theorem powerSucc_nat_right (j : ℕ) {M N : Alg} (f : M ⟶ N) :
    pwMap (j + 2) f ≫ (powerSucc j N).hom =
      (powerSucc j M).hom ≫ smMap (𝟙 (pwObj (j + 1) M)) f ≫ smMap (pwMap (j + 1) f) (𝟙 N) := by
  rw [← smMap_comp, Category.comp_id, Category.id_comp]
  exact powerSucc_nat j f

@[simp] theorem fn_unitMap_app (M : Alg) (x) : fn (unitMap.app M) x = toCar (x.map Prod.snd) :=
  rfl

@[simp] theorem assocFun_some (M N P : Alg) (a : Pt M) (b : Pt N) (c : Pt P) (h) :
    assocFun M N P (some (⟨some (a, b), h⟩, c)) =
      some (a, ⟨some (b, c), Option.some_ne_none _⟩) := rfl

theorem assoc_nat_left {M M' : Alg} (f : M ⟶ M') (N P : Alg) :
    smMap (smMap f (𝟙 N)) (𝟙 P) ≫ (assocIso M' N P).hom =
      (assocIso M N P).hom ≫ smMap f (𝟙 (smObj N P)) := hom_ext' fun x => by
  rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
  · rfl
  · exact (h rfl).elim
  · simp only [fn_comp, fn_smMap, fn_assocIso, Option.bind_some, fo_mk_some, fo_id,
      pair_some, assocFun_some]
    cases fo f a <;> rfl

theorem assoc_nat_middle (M : Alg) {N N' : Alg} (g : N ⟶ N') (P : Alg) :
    smMap (smMap (𝟙 M) g) (𝟙 P) ≫ (assocIso M N' P).hom =
      (assocIso M N P).hom ≫ smMap (𝟙 M) (smMap g (𝟙 P)) := hom_ext' fun x => by
  rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
  · rfl
  · exact (h rfl).elim
  · simp only [fn_comp, fn_smMap, fn_assocIso, Option.bind_some, fo_mk_some, fo_id,
      pair_some, assocFun_some]
    cases fo g b <;> rfl

theorem assoc_nat_right (M N : Alg) {P P' : Alg} (k : P ⟶ P') :
    smMap (𝟙 (smObj M N)) k ≫ (assocIso M N P').hom =
      (assocIso M N P).hom ≫ smMap (𝟙 M) (smMap (𝟙 N) k) := hom_ext' fun x => by
  rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
  · rfl
  · exact (h rfl).elim
  · simp only [fn_comp, fn_smMap, fn_assocIso, Option.bind_some, fo_mk_some, fo_id,
      pair_some, assocFun_some]
    cases fo k c <;> rfl

theorem pentagon' (M N P Q : Alg) :
    smMap (assocIso M N P).hom (𝟙 Q) ≫ (assocIso M (smObj N P) Q).hom ≫
        smMap (𝟙 M) (assocIso N P Q).hom =
      (assocIso (smObj M N) P Q).hom ≫ (assocIso M N (smObj P Q)).hom := hom_ext' fun x => by
  rcases x with _ | ⟨⟨_ | ⟨⟨_ | ⟨a, b⟩, h₁⟩, c⟩, h₂⟩, d⟩
  · rfl
  · exact (h₂ rfl).elim
  · exact (h₁ rfl).elim
  · simp [fn_assocIso, fn_smMap, assocFun_some, fo_mk_some]

theorem braid_nat_left {M M' : Alg} (f : M ⟶ M') (N : Alg) :
    smMap f (𝟙 N) ≫ (braidIso M' N).hom = (braidIso M N).hom ≫ smMap (𝟙 N) f :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · simp only [fn_comp, fn_smMap, fn_braidIso, Option.bind_some, Option.map_some, fo_id,
        Prod.swap_prod_mk]
      cases fo f a <;> rfl

theorem braid_nat_right (M : Alg) {N N' : Alg} (g : N ⟶ N') :
    smMap (𝟙 M) g ≫ (braidIso M N').hom = (braidIso M N).hom ≫ smMap g (𝟙 M) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · simp only [fn_comp, fn_smMap, fn_braidIso, Option.bind_some, Option.map_some, fo_id,
        Prod.swap_prod_mk]
      cases fo g b <;> rfl

theorem hexagon' (M N P : Alg) :
    (assocIso M N P).hom ≫ (braidIso M (smObj N P)).hom ≫ (assocIso N P M).hom =
      smMap (braidIso M N).hom (𝟙 P) ≫ (assocIso N M P).hom ≫
        smMap (𝟙 N) (braidIso M P).hom := hom_ext' fun x => by
  rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
  · rfl
  · exact (h rfl).elim
  · simp [fn_assocIso, fn_braidIso, fn_smMap, assocFun_some, fo_mk_some]

theorem unitMap_assoc' (M N : Alg) :
    (assocIso sphere M N).hom ≫ unitMap.app (smObj M N) = smMap (unitMap.app M) (𝟙 N) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨s, m⟩, h⟩, n⟩
    · rfl
    · exact (h rfl).elim
    · change some (m, n) = pair (fo (unitMapApp M) ⟨some (s, m), h⟩) (fo (𝟙 N) n)
      rw [fo_id, fo_eq]
      change some (m, n) = pair (ofCar m.1) (some n)
      rw [ofCar_val, pair_some]

theorem ofCar_some_ne {M : Alg} (x : car M) (h : x ≠ pt M) : ofCar x = some ⟨x, h⟩ :=
  dif_neg h

@[simp] theorem ofCar_power_some (j : ℕ) (M : Alg) (w : Fin j → Pt M) :
    ofCar (M := (power j).obj M) (some w) = some ⟨some w, Option.some_ne_none _⟩ :=
  ofCar_mk_some (Z := Fin j → Pt M) w

theorem fo_powerAct (j : ℕ) (σ : Equiv.Perm (Fin j)) (M : Alg) (w : Fin j → Pt M)
    (h : some w ≠ pt ((power j).obj M)) :
    fo ((powerAct j σ).app M) ⟨some w, h⟩ = some ⟨some (w ∘ σ), Option.some_ne_none _⟩ :=
  fo_mk_some (Z := Fin j → Pt M) ((powerAct j σ).app M) w h

theorem castSucc_perm (j : ℕ) (σ : Equiv.Perm (Fin (j + 1))) (i : Fin (j + 1)) :
    (finSuccEquivLast.symm.permCongr σ.optionCongr) i.castSucc = (σ i).castSucc := by
  simp [Equiv.permCongr_apply, finSuccEquivLast_castSucc, finSuccEquivLast_symm_some]

theorem last_perm (j : ℕ) (σ : Equiv.Perm (Fin (j + 1))) :
    (finSuccEquivLast.symm.permCongr σ.optionCongr) (Fin.last _) = Fin.last _ := by
  simp [Equiv.permCongr_apply, finSuccEquivLast_last]

theorem swap_castSucc_castSucc (j : ℕ) (i : Fin (j + 1)) :
    Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2)) i.castSucc.castSucc =
      i.castSucc.castSucc :=
  Equiv.swap_apply_of_ne_of_ne
    (fun h => (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h))
    (Fin.castSucc_lt_last _).ne

/-- The closed symmetric smash structure on based sets, as `𝕃`-spectra over `ℝ⁰` for the
indiscrete monad `𝕃`. Here `M ∧ N = (M ∖ *) × (N ∖ *) ⊔ {*}`, `S = S⁰`, `F(N, P)` is the based
functions, and `Mʲ = (M ∖ *)ʲ ⊔ {*}` with `Σⱼ` permuting the coordinates. -/
def pointedSmash : LSmashStructure indMonad where
  smash := smash
  assoc := assocIso
  assoc_naturality_left f N P := assoc_nat_left f N P
  assoc_naturality_middle M _ _ g P := assoc_nat_middle M g P
  assoc_naturality_right M N _ _ k := assoc_nat_right M N k
  pentagon := pentagon'
  braid := braidIso
  braid_naturality_left f N := braid_nat_left f N
  braid_naturality_right M _ _ g := braid_nat_right M g
  hexagon := hexagon'
  sphere := sphere
  unitMap := unitMap
  unitMap_assoc := unitMap_assoc'
  smash_sphere_nontrivial := ⟨V0, ⟨some (⟨some (), Option.some_ne_none _⟩,
    ⟨some (), Option.some_ne_none _⟩), none, Option.some_ne_none _⟩⟩
  function := function
  adj := adj
  conjugateEquiv_flip_map f := conjugate_flip_map f
  power := power
  powerAct := powerAct
  powerAct_one j := NatTrans.ext (funext fun M => hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · rfl)
  powerAct_mul j σ τ := NatTrans.ext (funext fun M => hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · rfl)
  powerZero := powerZero
  powerOne := powerOne
  powerSucc := powerSucc
  powerSucc_naturality := by
    intros
    first
      | exact powerSucc_nat_left _ _
      | exact powerSucc_nat_right _ _
      | exact (powerSucc_nat_left _ _).symm
      | exact (powerSucc_nat_right _ _).symm
  powerAct_castSucc j σ M := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · simp only [fn_comp, fn_powerAct, fn_powerSucc, succFun, Option.map_some, smash_map_app,
        fn_smMap, Option.bind_some, fo_id, fo_eq, ofCar_power_some]
      have h1 : Fin.init (v ∘ finSuccEquivLast.symm.permCongr σ.optionCongr) = Fin.init v ∘ σ :=
        funext fun i => by simp only [Fin.init, Function.comp_apply, castSucc_perm]
      simp only [Function.comp_apply, last_perm, h1, fn_id, ofCar_val, pair_some]
  powerAct_swap_zero M := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · change pair (fo (powerOneHom M) ⟨some (Fin.init (v ∘ _)), _⟩) (fo (𝟙 M) _) =
        Option.map Prod.swap (pair (fo (powerOneHom M) ⟨some (Fin.init v), _⟩) (fo (𝟙 M) _))
      rw [fo_id, fo_id, fo_eq, fo_eq]
      change pair (ofCar (v (Fin.castSucc 0 |> Equiv.swap 0 1)).1) (some _) =
        Option.map Prod.swap (pair (ofCar (v (Fin.castSucc 0)).1) (some _))
      rw [ofCar_val, ofCar_val]
      rfl
  powerAct_swap_succ j M := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · change assocFun _ _ _ (pair (fo (powerSucc j M).hom ⟨some (Fin.init (v ∘ _)), _⟩)
          (fo (𝟙 M) _)) =
        fn (smMap (𝟙 _) (braidIso M M).hom) (assocFun _ _ _
          (pair (fo (powerSucc j M).hom ⟨some (Fin.init v), _⟩) (fo (𝟙 M) _)))
      rw [fo_id, fo_id]
      simp only [fo_eq, fn_powerSucc, succFun, Option.map_some, ofCar_mk_some, pair_some,
        assocFun_some, fn_smMap, Option.bind_some, fo_id, fo_mk_some, fn_braidIso,
        Prod.swap_prod_mk]
      have h1 : Fin.init (Fin.init (v ∘ ⇑(Equiv.swap (Fin.last (j + 1)).castSucc
          (Fin.last (j + 2))))) = Fin.init (Fin.init v) :=
        funext fun i => by
          simp only [Fin.init, Function.comp_apply]
          rw [swap_castSucc_castSucc]
      have h2 : Fin.init (v ∘ ⇑(Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2))))
          (Fin.last (j + 1)) = v (Fin.last (j + 1 + 1)) := by
        simp only [Fin.init, Function.comp_apply, Equiv.swap_apply_left]
      have h3 : (v ∘ ⇑(Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2))))
          (Fin.last (j + 1 + 1)) = Fin.init v (Fin.last (j + 1)) := by
        simp only [Fin.init, Function.comp_apply]
        exact congrArg v (Equiv.swap_apply_right _ _)
      simp only [h1, h2, h3, fn_id, ofCar_mk_some, pair_some]

/-- The ring `ℤ` in based sets, based at `0`. -/
abbrev intAlg : Alg := mkAlg ℤ 0

/-- The unit `η : S⁰ → ℤ`, `1 ↦ 1`. -/
def intUnit : pointedSmash.sphere ⟶ intAlg :=
  toMk sphere (fun x => x.elim 0 fun _ => 1) rfl

/-- The product `φ : ℤ ∧ ℤ → ℤ`, `(a, b) ↦ ab`. -/
def intMul : (pointedSmash.smash.obj intAlg).obj intAlg ⟶ intAlg :=
  toMk (smObj intAlg intAlg) (fun x => x.elim 0 fun p => p.1.1 * p.2.1) rfl

/-- `ℤ` as a module over itself: `μ = φ`. -/
def intModule : pointedSmash.ModuleSpectrum intUnit intMul where
  carrier := intAlg
  act := intMul
  act_assoc := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact (h rfl).elim
    · change (pair (fo intMul ⟨some (a, b), h⟩) (fo (𝟙 intAlg) c)).elim 0
          (fun p => p.1.1 * p.2.1) =
        (pair (fo (𝟙 intAlg) a) (fo intMul ⟨some (b, c), Option.some_ne_none _⟩)).elim 0
          (fun p => p.1.1 * p.2.1)
      rw [fo_id, fo_id, fo_eq, fo_eq]
      change (pair (ofCar (M := intAlg) (a.1 * b.1)) (some c)).elim 0 (fun p => p.1.1 * p.2.1) =
        (pair (some a) (ofCar (M := intAlg) (b.1 * c.1))).elim 0 (fun p => p.1.1 * p.2.1)
      have ha : a.1 ≠ 0 := a.2
      have hb : b.1 ≠ 0 := b.2
      have hc : c.1 ≠ 0 := c.2
      rw [show ofCar (M := intAlg) (a.1 * b.1) = some ⟨a.1 * b.1, mul_ne_zero ha hb⟩ from
          dif_neg (mul_ne_zero ha hb),
        show ofCar (M := intAlg) (b.1 * c.1) = some ⟨b.1 * c.1, mul_ne_zero hb hc⟩ from
          dif_neg (mul_ne_zero hb hc)]
      exact mul_assoc _ _ _
  act_unit := hom_ext' fun x => by
    rcases x with _ | ⟨s, a⟩
    · rfl
    · change (pair (fo intUnit s) (fo (𝟙 intAlg) a)).elim 0 (fun p => p.1.1 * p.2.1) = a.1
      rw [fo_id, fo_eq]
      obtain ⟨_ | ⟨⟩, hs⟩ := s
      · exact (hs rfl).elim
      · change (pair (ofCar (M := intAlg) 1) (some a)).elim 0 (fun p => p.1.1 * p.2.1) = a.1
        rw [show ofCar (M := intAlg) 1 = some ⟨1, one_ne_zero⟩ from dif_neg one_ne_zero]
        exact one_mul _

/-- Right multiplication by `2`, `x ↦ 2x`, a map of `ℤ`-modules `ℤ → ℤ`. -/
def intModuleDouble : LSmashStructure.ModuleSpectrum.Hom pointedSmash intModule intModule where
  hom := toMk intAlg (fun x => x * 2) (zero_mul _)
  comm := hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · change (pair (fo (𝟙 intAlg) a) (fo (toMk intAlg (fun x : ℤ => x * 2) (zero_mul _)) b)).elim
          0 (fun p => p.1.1 * p.2.1) = (show ℤ from a.1) * (show ℤ from b.1) * 2
      rw [fo_id]
      simp only [fo_eq]
      have hb : (show ℤ from b.1) * 2 ≠ 0 := mul_ne_zero b.2 two_ne_zero
      change (pair (some a) (ofCar (M := intAlg) ((show ℤ from b.1) * 2))).elim 0
        (fun p => p.1.1 * p.2.1) = _
      rw [show ofCar (M := intAlg) ((show ℤ from b.1) * 2) =
        some ⟨(show ℤ from b.1) * 2, hb⟩ from dif_neg hb]
      exact (mul_assoc _ _ _).symm

/-- Apply an optional function to every letter of a word (`none` if one letter goes to `none`). -/
def lmap {α β : Type} (g : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l => (g a).bind fun b => (lmap g l).map (b :: ·)

@[simp] theorem lmap_nil {α β : Type} (g : α → Option β) : lmap g [] = some [] := rfl
@[simp] theorem lmap_cons {α β : Type} (g : α → Option β) (a : α) (l : List α) :
    lmap g (a :: l) = (g a).bind fun b => (lmap g l).map (b :: ·) := rfl

theorem lmap_some_map {α β : Type} (g : α → Option β) (k : α → β) (hk : ∀ a, g a = some (k a))
    (l : List α) : lmap g l = some (l.map k) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hk, ih]

theorem lmap_bind {α β γ : Type} (g : α → Option β) (k : β → Option γ) (l : List α) :
    (lmap g l).bind (lmap k) = lmap (fun a => (g a).bind k) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lmap_cons]
    cases g a with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      rw [← ih]
      cases lmap g l with
      | none => cases k b <;> rfl
      | some l' => rfl

theorem lmap_append {α β : Type} (g : α → Option β) (l₁ l₂ : List α) :
    lmap g (l₁ ++ l₂) = (lmap g l₁).bind fun a => (lmap g l₂).map (a ++ ·) := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, lmap_cons, ih]
    cases g a with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      cases lmap g l with
      | none => rfl
      | some l' => cases lmap g l₂ <;> rfl

theorem allSome_succ {j : ℕ} {β : Type} (w : Fin (j + 1) → Option β) :
    allSome w = (w 0).bind fun b => (allSome fun i => w i.succ).map (Fin.cons b) := by
  rcases allSome_cases w with ⟨u, rfl⟩ | ⟨i, hi⟩
  · simp only [allSome_some, Option.bind_some, Option.map_some]
    exact congrArg some (Fin.cons_self_tail u).symm
  · rw [allSome_eq_none _ i hi]
    induction i using Fin.cases with
    | zero => rw [hi]; rfl
    | succ i => rw [allSome_eq_none (fun i => w i.succ) i hi]; cases w 0 <;> rfl

theorem lmap_ofFn {j : ℕ} {α β : Type} (g : α → Option β) (v : Fin j → α) :
    lmap g (List.ofFn v) = (allSome fun i => g (v i)).map List.ofFn := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.ofFn_succ, lmap_cons, ih, allSome_succ]
    cases g (v 0) with
    | none => rfl
    | some b =>
      simp only [Option.bind_some, Option.map_map]
      cases allSome fun i : Fin j => g (v i.succ) with
      | none => rfl
      | some u => simp [List.ofFn_succ]

/-- The letters of a non-base word. -/
def unT {M : Alg} : Pt (mkAlg (Option (List (Pt M))) none) → List (Pt M)
  | ⟨none, h⟩ => (h rfl).elim
  | ⟨some l, _⟩ => l

@[simp] theorem unT_mk {M : Alg} (l : List (Pt M)) (h) : unT ⟨some l, h⟩ = l := rfl

/-- `TM = ⋁ⱼ Mʲ`: the words in `M ∖ *`, and a base point. -/
abbrev tObj (M : Alg) : Alg := mkAlg (Option (List (Pt M))) none

/-- `Tf`: letterwise, the base point if a letter goes to the base point. -/
def tMap {M N : Alg} (f : M ⟶ N) : tObj M ⟶ tObj N :=
  toMk _ (fun x => x.bind (lmap (fo f))) rfl

/-- `η : M → TM`, `m ↦ (m)`. -/
def tUnit (M : Alg) : M ⟶ tObj M :=
  toMk M (fun m => (ofCar m).map fun a => [a]) (by rw [ofCar_pt]; rfl)

/-- `μ : TTM → TM`, concatenation. -/
def tMul (M : Alg) : tObj (tObj M) ⟶ tObj M :=
  toMk _ (fun x => x.map fun L => L.flatMap unT) rfl

@[simp] theorem fn_tMap {M N : Alg} (f : M ⟶ N) (x) : fn (tMap f) x = x.bind (lmap (fo f)) :=
  rfl
@[simp] theorem fn_tUnit (M : Alg) (m) : fn (tUnit M) m = (ofCar m).map fun a => [a] := rfl
@[simp] theorem fn_tMul (M : Alg) (x) : fn (tMul M) x = x.map fun L => L.flatMap unT := rfl

theorem fo_tMul (M : Alg) (w : Pt (tObj (tObj M))) :
    fo (tMul M) w = some ⟨some ((unT w).flatMap unT), Option.some_ne_none _⟩ := by
  obtain ⟨_ | L, h⟩ := w
  · exact (h rfl).elim
  · simp

theorem fo_tUnit (M : Alg) (a : Pt M) :
    fo (tUnit M) a = some ⟨some [a], Option.some_ne_none _⟩ := by
  rw [fo_eq, fn_tUnit, ofCar_val, Option.map_some, ofCar_mk_some]

theorem fo_tMap {M N : Alg} (f : M ⟶ N) (w : Pt (tObj M)) :
    fo (tMap f) w = (lmap (fo f) (unT w)).map fun l => ⟨some l, Option.some_ne_none _⟩ := by
  obtain ⟨_ | l, h⟩ := w
  · exact (h rfl).elim
  · simp

/-- The free monoid monad `T` on based sets. -/
def tMonad : Monad Alg where
  obj := tObj
  map := tMap
  map_id M := hom_ext' fun x => by
    rcases x with _ | l
    · rfl
    · simp [lmap_some_map (fo (𝟙 M)) id (fo_id M)]
  map_comp f g := hom_ext' fun x => by
    rcases x with _ | l
    · rfl
    · change lmap (fo (f ≫ g)) l = (lmap (fo f) l).bind (lmap (fo g))
      exact ((lmap_bind (fo f) (fo g) l).trans
        (congrArg (lmap · l) (funext fun a => (fo_comp f g a).symm))).symm
  η :=
    { app := tUnit
      naturality := fun M N f => hom_ext' fun m => by
        change (ofCar (fn f m)).map (fun a => [a]) = ((ofCar m).map fun a => [a]).bind _
        rw [ofCar_fn]
        cases ofCar m with
        | none => rfl
        | some a => cases h : fo f a <;> simp [h] }
  μ :=
    { app := tMul
      naturality := fun M N f => hom_ext' fun x => by
        rcases x with _ | L
        · rfl
        · change (lmap (fo (tMap f)) L).map (fun L => L.flatMap unT) =
            lmap (fo f) (L.flatMap unT)
          induction L with
          | nil => rfl
          | cons w L ih =>
            rw [List.flatMap_cons, lmap_append, ← ih, lmap_cons, fo_tMap]
            cases lmap (fo f) (unT w) with
            | none => rfl
            | some l => cases lmap (fo (tMap f)) L <;> simp }
  assoc M := hom_ext' fun x => by
    rcases x with _ | L
    · rfl
    · change (lmap (fo (tMul M)) L).map (fun L => L.flatMap unT) =
        some ((L.flatMap unT).flatMap unT)
      rw [lmap_some_map _ _ (fo_tMul M), Option.map_some, List.flatMap_assoc]
      simp [List.flatMap_map]
  left_unit M := hom_ext' fun x => by
    rcases x with _ | l
    · change ((ofCar (M := tObj M) none).map fun a => [a]).map (fun L => L.flatMap unT) = none
      simp
    · change ((ofCar (M := tObj M) (some l)).map fun a => [a]).map (fun L => L.flatMap unT) =
        some l
      simp
  right_unit M := hom_ext' fun x => by
    rcases x with _ | l
    · rfl
    · change (lmap (fo (tUnit M)) l).map (fun L => L.flatMap unT) = some l
      rw [lmap_some_map _ _ (fo_tUnit M), Option.map_some]
      simp [List.flatMap_map]

/-- `ιⱼ : Mʲ → TM`, `v ↦ (v₁, …, vⱼ)`. -/
def tSummand (j : ℕ) : power j ⟶ (tMonad : Alg ⥤ Alg) where
  app M := toMk _ (fun x => x.map List.ofFn) rfl
  naturality M N f := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · change (allSome fun i => fo f (v i)).map List.ofFn = lmap (fo f) (List.ofFn v)
      rw [lmap_ofFn]

theorem ofFn_transport {A B : Type} (F : ∀ n, Option (Fin n → A) → B) {j : ℕ}
    (v : Fin j → A) : F (List.ofFn v).length (some (List.ofFn v).get) = F j (some v) := by
  suffices ∀ n (h : n = j) (w : Fin n → A), (∀ i, w i = v (Fin.cast h i)) →
      F n (some w) = F j (some v) from
    this _ List.length_ofFn _ fun i => by simp [Fin.cast]
  rintro n rfl w hw
  congr 2
  funext i
  exact hw i

/-- `TM ∧ TM → TM`, the concatenation of two words. -/
def tApp (M : Alg) : smObj (tObj M) (tObj M) ⟶ tObj M :=
  toMk _ (fun x => x.map fun p => unT p.1 ++ unT p.2) rfl

theorem fn_tApp (M : Alg) (x) : fn (tApp M) x = x.map fun p => unT p.1 ++ unT p.2 := rfl

theorem fn_tSummand (j : ℕ) (M : Alg) (x) : fn ((tSummand j).app M) x = x.map List.ofFn := rfl

theorem smMap_three {X Y Z W V P : Alg} (A : X ⟶ Y) (B : Z ⟶ W) (C : Y ⟶ V)
    (D : smObj V W ⟶ P) :
    smMap A (𝟙 Z) ≫ smMap (𝟙 Y) B ≫ smMap C (𝟙 W) ≫ D = smMap (A ≫ C) B ≫ D := by
  rw [← Category.assoc (smMap (𝟙 Y) B), ← smMap_comp, ← Category.assoc, ← smMap_comp,
    Category.id_comp, Category.id_comp, Category.comp_id]

theorem fn_smMap_tSummand_tApp (M : Alg) (a b : ℕ) (v : Fin a → Pt M) (w : Fin b → Pt M) (hv hw) :
    fn (smMap ((tSummand a).app M) ((tSummand b).app M) ≫ tApp M)
        (some (⟨some v, hv⟩, ⟨some w, hw⟩)) = some (List.ofFn v ++ List.ofFn w) := by
  change (pair (fo ((tSummand a).app M) ⟨some v, hv⟩) (fo ((tSummand b).app M) ⟨some w, hw⟩)).map
    (fun p => unT p.1 ++ unT p.2) = _
  rw [fo_eq, fo_eq, show fn ((tSummand a).app M) (some v) = some (List.ofFn v) from rfl,
    show fn ((tSummand b).app M) (some w) = some (List.ofFn w) from rfl]
  erw [ofCar_mk_some, ofCar_mk_some]
  rfl

theorem powerSucc_inv_tSummand (M : Alg) (n : ℕ) :
    (powerSucc n M).inv ≫ (tSummand (n + 2)).app M =
      smMap ((tSummand (n + 1)).app M) (tUnit M) ≫ tApp M := hom_ext' fun x => by
  rcases x with _ | ⟨⟨_ | u, hu⟩, m⟩
  · exact (fn_base _).trans (fn_base _).symm
  · exact (hu rfl).elim
  · change some (List.ofFn (Fin.snoc (α := fun _ => Pt M) u m)) =
      (pair (fo ((tSummand (n + 1)).app M) ⟨some u, hu⟩) (fo (tUnit M) m)).map
        (fun p => unT p.1 ++ unT p.2)
    rw [fo_tUnit, fo_eq, show fn ((tSummand (n + 1)).app M) (some u) = some (List.ofFn u) from rfl]
    erw [ofCar_mk_some]
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
    rfl

theorem powerSucc_inv_tMul (M : Alg) (n : ℕ) :
    (powerSucc n (tObj M)).inv ≫ (tSummand (n + 2)).app (tObj M) ≫ tMul M =
      smMap ((tSummand (n + 1)).app (tObj M) ≫ tMul M) (𝟙 (tObj M)) ≫ tApp M :=
  hom_ext' fun x => by
  rcases x with _ | ⟨⟨_ | u, hu⟩, w⟩
  · exact (fn_base _).trans (fn_base _).symm
  · exact (hu rfl).elim
  · change some ((List.ofFn (Fin.snoc (α := fun _ => Pt (tObj M)) u w)).flatMap unT) =
      (pair (fo ((tSummand (n + 1)).app (tObj M) ≫ tMul M) ⟨some u, hu⟩)
        (fo (𝟙 (tObj M)) w)).map (fun p => unT p.1 ++ unT p.2)
    rw [fo_id, fo_eq, show fn ((tSummand (n + 1)).app (tObj M) ≫ tMul M) (some u) =
      some ((List.ofFn u).flatMap unT) from rfl, ofCar_mk_some, List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.flatMap_append,
      List.flatMap_singleton]
    rfl

theorem powerSucc_concat_tSummand (M : Alg) (a b : ℕ)
    (f : smObj (pwObj a M) (pwObj (b + 1) M) ⟶ pwObj (a + b + 1) M)
    (hf : f ≫ (tSummand (a + b + 1)).app M =
      smMap ((tSummand a).app M) ((tSummand (b + 1)).app M) ≫ tApp M) :
    smMap f (𝟙 M) ≫ (powerSucc (a + b) M).inv ≫ (tSummand (a + b + 2)).app M =
      smMap (smMap ((tSummand a).app M) ((tSummand (b + 1)).app M) ≫ tApp M) (tUnit M) ≫
        tApp M := by
  refine (congrArg (smMap f (𝟙 M) ≫ ·) (powerSucc_inv_tSummand M (a + b))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ tApp M)
    (smMap_comp f ((tSummand (a + b + 1)).app M) (𝟙 M) (tUnit M)).symm).trans ?_
  exact (congrArg (fun t => smMap t (𝟙 M ≫ tUnit M) ≫ tApp M) hf).trans
    (congrArg (fun t => smMap (smMap ((tSummand a).app M) ((tSummand (b + 1)).app M) ≫ tApp M) t ≫
      tApp M) (Category.id_comp (tUnit M)))

theorem concatPair_tSummand (M : Alg) : ∀ a b : ℕ,
    pointedSmash.concatPair M a b ≫ (tSummand (a + b)).app M =
      smMap ((tSummand a).app M) ((tSummand b).app M) ≫ tApp M
  | a, 0 => hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | v, hv⟩, ⟨_ | w, hw⟩⟩
    · exact (fn_base _).trans (fn_base _).symm
    all_goals first | exact (hv rfl).elim | exact (hw rfl).elim | skip
    refine Eq.trans ?_ (fn_smMap_tSummand_tApp M a 0 v w hv hw).symm
    change Option.map List.ofFn (toCar (((pair (fo (𝟙 (pwObj a M)) ⟨some v, hv⟩)
      (fo (powerZero.hom.app M) ⟨some w, hw⟩)).map Prod.swap).map Prod.snd)) = _
    rw [fo_id, fo_eq, show fn (powerZero.hom.app M) (some w) = some () from rfl, ofCar_mk_some,
      List.ofFn_zero, List.append_nil]
    rfl
  | 0, 1 => hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | v, hv⟩, ⟨_ | w, hw⟩⟩
    · exact (fn_base _).trans (fn_base _).symm
    all_goals first | exact (hv rfl).elim | exact (hw rfl).elim | skip
    refine Eq.trans ?_ (fn_smMap_tSummand_tApp M 0 1 v w hv hw).symm
    change Option.map List.ofFn (toCar ((pair (fo (powerZero.hom.app M) ⟨some v, hv⟩)
      (fo (𝟙 (pwObj 1 M)) ⟨some w, hw⟩)).map Prod.snd)) = _
    rw [fo_id, fo_eq, show fn (powerZero.hom.app M) (some v) = some () from rfl, ofCar_mk_some,
      List.ofFn_zero, List.nil_append]
    rfl
  | a + 1, 1 => hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | v, hv⟩, ⟨_ | w, hw⟩⟩
    · exact (fn_base _).trans (fn_base _).symm
    all_goals first | exact (hv rfl).elim | exact (hw rfl).elim | skip
    refine Eq.trans ?_ (fn_smMap_tSummand_tApp M (a + 1) 1 v w hv hw).symm
    change Option.map List.ofFn (fn (powerSucc a M).inv (pair (fo (𝟙 (pwObj (a + 1) M))
      ⟨some v, hv⟩) (fo (powerOne.hom.app M) ⟨some w, hw⟩))) = _
    rw [fo_id, fo_eq, show fn (powerOne.hom.app M) (some w) = (w 0).1 from rfl, ofCar_val,
      pair_some]
    change some (List.ofFn (Fin.snoc (α := fun _ => Pt M) v (w 0))) = _
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.ofFn_succ,
      List.ofFn_zero]
  | a, b + 2 => by
    have e1 := powerSucc_concat_tSummand M a b (pointedSmash.concatPair M a (b + 1))
      (concatPair_tSummand M a (b + 1))
    change (smMap (𝟙 (pwObj a M)) (powerSucc b M).hom ≫
      (assocIso (pwObj a M) (pwObj (b + 1) M) M).inv ≫
        smMap (pointedSmash.concatPair M a (b + 1)) (𝟙 M) ≫ (powerSucc (a + b) M).inv) ≫
          (tSummand (a + b + 2)).app M = _
    erw [Category.assoc, Category.assoc, Category.assoc, e1]
    refine hom_ext' fun x => ?_
    rcases x with _ | ⟨⟨_ | v, hv⟩, ⟨_ | w, hw⟩⟩
    · exact (fn_base _).trans (fn_base _).symm
    all_goals first | exact (hv rfl).elim | exact (hw rfl).elim | skip
    refine Eq.trans ?_ (fn_smMap_tSummand_tApp M a (b + 2) v w hv hw).symm
    change fn (tApp M) (fn (smMap (smMap ((tSummand a).app M) ((tSummand (b + 1)).app M) ≫ tApp M)
      (tUnit M)) (assocInv (pwObj a M) (pwObj (b + 1) M) M (pair (fo (𝟙 (pwObj a M)) ⟨some v, hv⟩)
        (fo (powerSucc b M).hom ⟨some w, hw⟩)))) = _
    rw [fo_id, fo_eq, show fn (powerSucc b M).hom (some w) =
      some (⟨some (Fin.init w), Option.some_ne_none _⟩, w (Fin.last _)) from rfl]
    erw [ofCar_mk_some]
    rw [pair_some]
    change fn (tApp M) (pair (fo (smMap ((tSummand a).app M) ((tSummand (b + 1)).app M) ≫ tApp M)
      ⟨some (⟨some v, hv⟩, ⟨some (Fin.init w), Option.some_ne_none _⟩), Option.some_ne_none _⟩)
        (fo (tUnit M) (w (Fin.last _)))) = _
    rw [fo_tUnit, fo_eq, fn_smMap_tSummand_tApp]
    erw [ofCar_mk_some]
    rw [pair_some]
    change some ((List.ofFn v ++ List.ofFn (Fin.init w)) ++ [w (Fin.last _)]) = _
    rw [List.ofFn_succ' (f := w), List.concat_eq_append, List.append_assoc]
    rfl

/-- `μ` of the free monoid monad on the summands is concatenation of words. -/
theorem tMul_summand (M : Alg) : ∀ (k : ℕ) (j : Fin k → ℕ),
    pointedSmash.smashFamilyToPower k (fun r => (tSummand (j r)).app M) ≫
        (tSummand k).app (tObj M) ≫ tMul M =
      pointedSmash.concat M k j ≫ (tSummand (finSumLeft k j)).app M
  | 0, _ => hom_ext' fun x => by
    rcases x with _ | ⟨⟩
    · exact (fn_base _).trans (fn_base _).symm
    · rfl
  | 1, j => hom_ext' fun x => by
    rcases x with _ | v
    · exact (fn_base _).trans (fn_base _).symm
    · change Option.map (fun L => L.flatMap unT) (Option.map List.ofFn
        ((ofCar (M := tObj M) (some (List.ofFn v))).map fun a _ => a)) = some (List.ofFn v)
      erw [ofCar_mk_some]
      simp only [Option.map_some, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons,
        List.flatMap_nil, unT_mk, List.append_nil]
  | k + 2, j => by
    have ih := tMul_summand M (k + 1) (fun r => j r.castSucc)
    beta_reduce at ih
    change (smMap (pointedSmash.smashFamilyToPower (k + 1)
      (fun r => (tSummand (j r.castSucc)).app M)) (𝟙 _) ≫
        smMap (𝟙 _) ((tSummand (j (Fin.last _))).app M) ≫ (powerSucc k (tObj M)).inv) ≫
          (tSummand (k + 2)).app (tObj M) ≫ tMul M =
      (smMap (pointedSmash.concat M (k + 1) (fun r => j r.castSucc)) (𝟙 _) ≫
        pointedSmash.concatPair M (finSumLeft (k + 1) (fun r => j r.castSucc)) (j (Fin.last _))) ≫
          (tSummand (finSumLeft (k + 1) (fun r => j r.castSucc) + j (Fin.last _))).app M
    erw [Category.assoc, Category.assoc, powerSucc_inv_tMul, smMap_three, ih, Category.assoc,
      concatPair_tSummand, ← Category.assoc, ← smMap_comp, Category.id_comp]
    rfl

/-- The tensor algebra `TM = ⋁ⱼ Mʲ` of based sets: the free monoid monad, with `ιⱼ` the
inclusion of the words of length `j`. -/
def tensorAlgebra : PowerSumMonad pointedSmash fun _ => ⊥ where
  toMonad := tMonad
  summand := tSummand
  summand_invariant j σ hσ := by
    rw [Subgroup.mem_bot.1 hσ]
    exact NatTrans.ext (funext fun M => hom_ext' fun x => by rcases x with _ | v <;> rfl)
  universal M Y g _ := by
    refine ⟨ofMk Y (fun x => x.elim (pt Y) fun l => fn (g l.length) (some l.get)) rfl,
      fun j => hom_ext' fun x => ?_, fun ψ hψ => hom_ext' fun x => ?_⟩
    · rcases x with _ | v
      · exact (fn_base (g j)).symm
      · exact ofFn_transport (fun n x => fn (g n) x) v
    · rcases x with _ | l
      · exact fn_base ψ
      · have := congrArg (fun F => fn F (some l.get)) (hψ l.length)
        change fn ψ (some (List.ofFn l.get)) = fn (g l.length) (some l.get) at this
        rw [List.ofFn_get] at this
        exact this
  unit_eq M := hom_ext' fun m => by
    change (ofCar m).map (fun a => [a]) = ((ofCar m).map fun a _ => a).map List.ofFn
    cases ofCar m <;> simp
  mu_summand M k j := tMul_summand M k j

theorem lmap_perm {α β : Type} (g : α → Option β) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (lmap g l₁).map ((↑) : List β → Multiset β) = (lmap g l₂).map (↑) := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    rw [lmap_cons, lmap_cons]
    cases g a with
    | none => rfl
    | some b =>
      have e : ∀ o : Option (List β), ((some b).bind fun b => o.map (b :: ·)).map
          ((↑) : List β → Multiset β) = (o.map (↑)).map (b ::ₘ ·) := fun o => by cases o <;> rfl
      rw [e, e, ih]
  | swap a b l =>
    rw [lmap_cons, lmap_cons, lmap_cons, lmap_cons]
    cases g a <;> cases g b <;> cases lmap g l
    all_goals first | rfl | exact congrArg some (Multiset.coe_eq_coe.2 (List.Perm.swap _ _ _))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Apply an optional function to every element of a multiset (`none` if one goes to `none`). -/
def mmap {α β : Type} (g : α → Option β) (s : Multiset α) : Option (Multiset β) :=
  Quotient.liftOn s (fun l => (lmap g l).map (↑)) fun _ _ h => lmap_perm g h

theorem mmap_coe {α β : Type} (g : α → Option β) (l : List α) :
    mmap g (l : Multiset α) = (lmap g l).map (↑) := rfl

theorem mmap_some_map {α β : Type} (g : α → Option β) (k : α → β) (hk : ∀ a, g a = some (k a))
    (s : Multiset α) : mmap g s = some (s.map k) := by
  obtain ⟨l⟩ := s
  exact (congrArg (Option.map ((↑) : List β → Multiset β)) (lmap_some_map g k hk l)).trans rfl

theorem mmap_zero {α β : Type} (g : α → Option β) : mmap g 0 = some 0 := rfl

theorem mmap_cons_coe {α β : Type} (g : α → Option β) (a : α) (l : List α) :
    mmap g (a ::ₘ (l : Multiset α)) = (g a).bind fun b => (mmap g l).map (b ::ₘ ·) := by
  change (lmap g (a :: l)).map ((↑) : List β → Multiset β) = _
  rw [mmap_coe, lmap_cons]
  cases g a with
  | none => rfl
  | some b => cases lmap g l <;> rfl

theorem mmap_cons {α β : Type} (g : α → Option β) (a : α) (s : Multiset α) :
    mmap g (a ::ₘ s) = (g a).bind fun b => (mmap g s).map (b ::ₘ ·) := by
  obtain ⟨l⟩ := s
  exact mmap_cons_coe g a l

theorem mmap_add_coe {α β : Type} (g : α → Option β) (l₁ l₂ : List α) :
    mmap g ((l₁ : Multiset α) + l₂) = (mmap g l₁).bind fun a => (mmap g l₂).map (a + ·) := by
  change (lmap g (l₁ ++ l₂)).map ((↑) : List β → Multiset β) = _
  rw [mmap_coe, mmap_coe, lmap_append]
  cases lmap g l₁ with
  | none => rfl
  | some r₁ => cases lmap g l₂ <;> rfl

theorem mmap_add {α β : Type} (g : α → Option β) (s t : Multiset α) :
    mmap g (s + t) = (mmap g s).bind fun a => (mmap g t).map (a + ·) := by
  obtain ⟨l₁⟩ := s
  obtain ⟨l₂⟩ := t
  exact mmap_add_coe g l₁ l₂

/-- The elements of a non-base point of `PM`. -/
def unP {M : Alg} : Pt (mkAlg (Option (Multiset (Pt M))) none) → Multiset (Pt M)
  | ⟨none, h⟩ => (h rfl).elim
  | ⟨some s, _⟩ => s

theorem unP_mk {M : Alg} (s : Multiset (Pt M)) (h) : unP ⟨some s, h⟩ = s := rfl

/-- `PM = ⋁ⱼ Mʲ/Σⱼ`: the finite multisets in `M ∖ *`, and a base point. -/
abbrev pObj (M : Alg) : Alg := mkAlg (Option (Multiset (Pt M))) none

/-- `Pf`: elementwise, the base point if an element goes to the base point. -/
def pMap {M N : Alg} (f : M ⟶ N) : pObj M ⟶ pObj N :=
  toMk _ (fun x => x.bind (mmap (fo f))) rfl

/-- `η : M → PM`, `m ↦ {m}`. -/
def pUnit (M : Alg) : M ⟶ pObj M :=
  toMk M (fun m => (ofCar m).map fun a => {a}) (by rw [ofCar_pt]; rfl)

/-- `μ : PPM → PM`, the sum of multisets. -/
def pMul (M : Alg) : pObj (pObj M) ⟶ pObj M :=
  toMk _ (fun x => x.map fun S => S.bind unP) rfl

theorem fo_pMap {M N : Alg} (f : M ⟶ N) (w : Pt (pObj M)) :
    fo (pMap f) w = (mmap (fo f) (unP w)).map fun s => ⟨some s, Option.some_ne_none _⟩ := by
  obtain ⟨_ | s, h⟩ := w
  · exact (h rfl).elim
  · change ofCar (M := pObj N) (mmap (fo f) s) =
      (mmap (fo f) s).map fun s => ⟨some s, Option.some_ne_none _⟩
    cases mmap (fo f) s with
    | none => exact ofCar_pt (pObj N)
    | some t => exact ofCar_mk_some t

theorem fo_pMul (M : Alg) (w : Pt (pObj (pObj M))) :
    fo (pMul M) w = some ⟨some ((unP w).bind unP), Option.some_ne_none _⟩ := by
  obtain ⟨_ | S, h⟩ := w
  · exact (h rfl).elim
  · exact ofCar_mk_some _

theorem fo_pUnit (M : Alg) (a : Pt M) :
    fo (pUnit M) a = some ⟨some {a}, Option.some_ne_none _⟩ := by
  rw [fo_eq]
  change ofCar (M := pObj M) ((ofCar a.1).map fun a => ({a} : Multiset (Pt M))) = _
  rw [ofCar_val, Option.map_some, ofCar_mk_some]

/-- The free commutative monoid monad `P` on based sets. -/
def pMonad : Monad Alg where
  obj := pObj
  map := pMap
  map_id M := hom_ext' fun x => by
    rcases x with _ | s
    · rfl
    · exact mmap_some_map (fo (𝟙 M)) id (fo_id M) s |>.trans (congrArg some (Multiset.map_id s))
  map_comp f g := hom_ext' fun x => by
    rcases x with _ | s
    · rfl
    · change mmap (fo (f ≫ g)) s = (mmap (fo f) s).bind (mmap (fo g))
      induction s using Quotient.inductionOn with
      | h l =>
        change (lmap (fo (f ≫ g)) l).map _ = ((lmap (fo f) l).map _).bind _
        rw [← congrArg (lmap · l) (funext fun a => (fo_comp f g a).symm), ← lmap_bind]
        cases lmap (fo f) l <;> rfl
  η :=
    { app := pUnit
      naturality := fun M N f => hom_ext' fun m => by
        change (ofCar (fn f m)).map (fun a => ({a} : Multiset _)) =
          ((ofCar m).map fun a => ({a} : Multiset _)).bind (mmap (fo f))
        rw [ofCar_fn]
        cases ofCar m with
        | none => rfl
        | some a =>
          change (fo f a).map (fun b => ({b} : Multiset _)) =
            (lmap (fo f) [a]).map ((↑) : List (Pt N) → Multiset (Pt N))
          rw [lmap_cons]
          cases fo f a <;> rfl }
  μ :=
    { app := pMul
      naturality := fun M N f => hom_ext' fun x => by
        rcases x with _ | S
        · rfl
        · change (mmap (fo (pMap f)) S).map (fun S => S.bind unP) = mmap (fo f) (S.bind unP)
          induction S using Multiset.induction_on with
          | empty => rfl
          | cons w S ih =>
            rw [mmap_cons, Multiset.cons_bind, mmap_add, ← ih, fo_pMap]
            cases mmap (fo f) (unP w) with
            | none => rfl
            | some t =>
              cases mmap (fo (pMap f)) S with
              | none => rfl
              | some S' =>
                change some ((_ ::ₘ S').bind unP) = some (t + S'.bind unP)
                rw [Multiset.cons_bind, unP_mk] }
  assoc M := hom_ext' fun x => by
    rcases x with _ | S
    · rfl
    · change (mmap (fo (pMul M)) S).map (fun S => S.bind unP) = some ((S.bind unP).bind unP)
      rw [mmap_some_map _ _ (fo_pMul M), Option.map_some, Multiset.bind_map, Multiset.bind_assoc]
      rfl
  left_unit M := hom_ext' fun x => by
    rcases x with _ | s
    · change ((ofCar (M := pObj M) none).map fun a => ({a} : Multiset _)).map
        (fun S => S.bind unP) = none
      rw [show (none : Option (Multiset (Pt M))) = pt (pObj M) from rfl, ofCar_pt]
      rfl
    · change ((ofCar (M := pObj M) (some s)).map fun a => ({a} : Multiset _)).map
        (fun S => S.bind unP) = some s
      rw [ofCar_mk_some, Option.map_some, Option.map_some, Multiset.singleton_bind, unP_mk]
  right_unit M := hom_ext' fun x => by
    rcases x with _ | s
    · rfl
    · change (mmap (fo (pUnit M)) s).map (fun S => S.bind unP) = some s
      rw [mmap_some_map _ _ (fo_pUnit M), Option.map_some, Multiset.bind_map]
      exact congrArg some ((Multiset.bind_singleton s id).trans (Multiset.map_id s))

/-- `ιⱼ : Mʲ → PM`, `v ↦ {v₁, …, vⱼ}`. -/
def pSummand (j : ℕ) : power j ⟶ (pMonad : Alg ⥤ Alg) where
  app M := toMk _ (fun x => x.map fun v => ((List.ofFn v : List (Pt M)) : Multiset (Pt M))) rfl
  naturality M N f := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · change (allSome fun i => fo f (v i)).map
          (fun v => ((List.ofFn v : List (Pt N)) : Multiset (Pt N))) =
        (lmap (fo f) (List.ofFn v)).map ((↑) : List (Pt N) → Multiset (Pt N))
      rw [lmap_ofFn, Option.map_map]
      rfl

/-- A family of functions of tuples invariant under permuting the coordinates takes the same value
at two words that are permutations of each other. -/
theorem perm_invariant_get {α Y : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∀ (F : ∀ n, (Fin n → α) → Y), (∀ n (σ : Equiv.Perm (Fin n)) v, F n (v ∘ σ) = F n v) →
      F l₁.length l₁.get = F l₂.length l₂.get := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons a _ ih =>
    intro F hF
    have c : ∀ l : List α, (a :: l).get = Fin.cons a l.get := fun l => by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [c, c]
    refine ih (fun n v => F (n + 1) (Fin.cons a v)) fun n σ v => ?_
    have e : (Fin.cons a (v ∘ σ) : Fin (n + 1) → α) =
        Fin.cons a v ∘ ((finSuccEquiv n).symm.permCongr σ.optionCongr) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm,
          finSuccEquiv_zero, Equiv.optionCongr_apply, Option.map_none, finSuccEquiv_symm_none,
          Fin.cons_zero]
      · simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm,
          finSuccEquiv_succ, Equiv.optionCongr_apply, Option.map_some, finSuccEquiv_symm_some,
          Fin.cons_succ]
    change F (n + 1) (Fin.cons a (v ∘ σ)) = F (n + 1) (Fin.cons a v)
    rw [e, hF]
  | swap a b l =>
    intro F hF
    have e : (b :: a :: l).get = (a :: b :: l).get ∘ Equiv.swap 0 1 := by
      funext i
      refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i
      change (a :: b :: l).get i.succ.succ = (a :: b :: l).get (Equiv.swap 0 1 i.succ.succ)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero i
        (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm)))]
    exact (congrArg (F _) e).trans (hF _ _ _)
  | trans _ _ ih₁ ih₂ => exact fun F hF => (ih₁ F hF).trans (ih₂ F hF)

/-- The sum of two multisets, `PM ∧ PM → PM`. -/
def pApp (M : Alg) : smObj (pObj M) (pObj M) ⟶ pObj M :=
  toMk _ (fun x => x.map fun p => unP p.1 + unP p.2) rfl

/-- `TM → PM`, a word to its multiset of letters. -/
def qT (M : Alg) : tObj M ⟶ pObj M :=
  toMk _ (fun x => x.map ((↑) : List (Pt M) → Multiset (Pt M))) rfl

theorem pSummand_eq (j : ℕ) (M : Alg) : (pSummand j).app M = (tSummand j).app M ≫ qT M :=
  hom_ext' fun x => by rcases x with _ | v <;> rfl

theorem qT_pApp (M : Alg) : smMap (qT M) (qT M) ≫ pApp M = tApp M ≫ qT M := hom_ext' fun x => by
  rcases x with _ | ⟨⟨_ | u, hu⟩, ⟨_ | w, hw⟩⟩
  · exact (fn_base _).trans (fn_base _).symm
  all_goals first | exact (hu rfl).elim | exact (hw rfl).elim | skip
  change (pair (fo (qT M) ⟨some u, hu⟩) (fo (qT M) ⟨some w, hw⟩)).map
    (fun p => unP p.1 + unP p.2) = some ((u ++ w : List (Pt M)) : Multiset (Pt M))
  rw [fo_eq, fo_eq]
  erw [ofCar_mk_some, ofCar_mk_some]
  rfl

theorem concatPair_pSummand (M : Alg) (a b : ℕ) :
    pointedSmash.concatPair M a b ≫ (pSummand (a + b)).app M =
      smMap ((pSummand a).app M) ((pSummand b).app M) ≫ pApp M := by
  rw [pSummand_eq, pSummand_eq, pSummand_eq]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ qT M) (concatPair_tSummand M a b)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (smMap ((tSummand a).app M) ((tSummand b).app M) ≫ ·) (qT_pApp M).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ pApp M) (smMap_comp _ _ _ _).symm

theorem powerSucc_inv_pMul (M : Alg) (n : ℕ) :
    (powerSucc n (pObj M)).inv ≫ (pSummand (n + 2)).app (pObj M) ≫ pMul M =
      smMap ((pSummand (n + 1)).app (pObj M) ≫ pMul M) (𝟙 (pObj M)) ≫ pApp M :=
  hom_ext' fun x => by
  rcases x with _ | ⟨⟨_ | u, hu⟩, w⟩
  · exact (fn_base _).trans (fn_base _).symm
  · exact (hu rfl).elim
  · change some (((List.ofFn (Fin.snoc (α := fun _ => Pt (pObj M)) u w) : List _) :
        Multiset _).bind unP) =
      (pair (fo ((pSummand (n + 1)).app (pObj M) ≫ pMul M) ⟨some u, hu⟩)
        (fo (𝟙 (pObj M)) w)).map (fun p => unP p.1 + unP p.2)
    rw [fo_id, fo_eq, show fn ((pSummand (n + 1)).app (pObj M) ≫ pMul M) (some u) =
      some (((List.ofFn u : List _) : Multiset _).bind unP) from rfl, ofCar_mk_some,
      List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, ← Multiset.coe_add,
      Multiset.add_bind, Multiset.coe_singleton, Multiset.singleton_bind]
    rfl

/-- `μ` of the free commutative monoid monad on the summands is the sum of multisets. -/
theorem pMul_summand (M : Alg) : ∀ (k : ℕ) (j : Fin k → ℕ),
    pointedSmash.smashFamilyToPower k (fun r => (pSummand (j r)).app M) ≫
        (pSummand k).app (pObj M) ≫ pMul M =
      pointedSmash.concat M k j ≫ (pSummand (finSumLeft k j)).app M
  | 0, _ => hom_ext' fun x => by
    rcases x with _ | ⟨⟩
    · exact (fn_base _).trans (fn_base _).symm
    · rfl
  | 1, j => hom_ext' fun x => by
    rcases x with _ | v
    · exact (fn_base _).trans (fn_base _).symm
    · change Option.map (fun S => S.bind unP) (Option.map
        (fun w : Fin 1 → Pt (pObj M) => ((List.ofFn w : List (Pt (pObj M))) : Multiset _))
        ((ofCar (M := pObj M) (some ((List.ofFn v : List (Pt M)) : Multiset (Pt M)))).map
          fun a _ => a)) = some ((List.ofFn v : List (Pt M)) : Multiset (Pt M))
      erw [ofCar_mk_some]
      simp only [Option.map_some, List.ofFn_succ, List.ofFn_zero, Multiset.coe_singleton,
        Multiset.singleton_bind, unP_mk]
  | k + 2, j => by
    have ih := pMul_summand M (k + 1) (fun r => j r.castSucc)
    beta_reduce at ih
    change (smMap (pointedSmash.smashFamilyToPower (k + 1)
      (fun r => (pSummand (j r.castSucc)).app M)) (𝟙 _) ≫
        smMap (𝟙 _) ((pSummand (j (Fin.last _))).app M) ≫ (powerSucc k (pObj M)).inv) ≫
          (pSummand (k + 2)).app (pObj M) ≫ pMul M =
      (smMap (pointedSmash.concat M (k + 1) (fun r => j r.castSucc)) (𝟙 _) ≫
        pointedSmash.concatPair M (finSumLeft (k + 1) (fun r => j r.castSucc)) (j (Fin.last _))) ≫
          (pSummand (finSumLeft (k + 1) (fun r => j r.castSucc) + j (Fin.last _))).app M
    erw [Category.assoc, Category.assoc, powerSucc_inv_pMul, smMap_three, ih, Category.assoc,
      concatPair_pSummand, ← Category.assoc, ← smMap_comp, Category.id_comp]
    rfl

/-- The symmetric algebra `PM = ⋁ⱼ Mʲ/Σⱼ` of based sets: the free commutative monoid monad, with
`ιⱼ` sending a `j`-tuple to its multiset of entries. -/
def symmetricAlgebra : PowerSumMonad pointedSmash fun _ => ⊤ where
  toMonad := pMonad
  summand := pSummand
  summand_invariant j σ _ :=
    NatTrans.ext (funext fun M => hom_ext' fun x => by
      rcases x with _ | v
      · rfl
      · exact congrArg some (Multiset.coe_eq_coe.2 (Equiv.Perm.ofFn_comp_perm σ v)))
  universal M Y g hg := by
    have hF : ∀ n (σ : Equiv.Perm (Fin n)) (v : Fin n → Pt M),
        fn (g n) (some (v ∘ σ)) = fn (g n) (some v) :=
      fun n σ v => congrArg (fun F : pwObj n M ⟶ Y => fn F (some v))
        (hg n σ (Subgroup.mem_top σ))
    refine ⟨ofMk Y (fun x => x.elim (pt Y) fun s => Quotient.liftOn s
        (fun l => fn (g l.length) (some l.get))
        (fun _ _ h => perm_invariant_get h (fun n v => fn (g n) (some v)) hF)) rfl,
      fun j => hom_ext' fun x => ?_, fun ψ hψ => hom_ext' fun x => ?_⟩
    · rcases x with _ | v
      · exact (fn_base (g j)).symm
      · exact ofFn_transport (fun n x => fn (g n) x) v
    · rcases x with _ | s
      · exact fn_base ψ
      · obtain ⟨l⟩ := s
        have := congrArg (fun F => fn F (some l.get)) (hψ l.length)
        change fn ψ (some ((List.ofFn l.get : List _) : Multiset _)) =
          fn (g l.length) (some l.get) at this
        rw [List.ofFn_get] at this
        exact this
  unit_eq M := hom_ext' fun m => by
    change (ofCar m).map (fun a => ({a} : Multiset (Pt M))) =
      ((ofCar m).map fun a _ => a).map
        fun v : Fin 1 → Pt M => ((List.ofFn v : List (Pt M)) : Multiset (Pt M))
    cases ofCar m with
    | none => rfl
    | some a =>
      simp only [Option.map_some, List.ofFn_succ, List.ofFn_zero, Multiset.coe_singleton]
  mu_summand M k j := pMul_summand M k j

end HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.Basic
