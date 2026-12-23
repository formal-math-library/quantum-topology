import Canon.AlgebraicTopology.Spectrum.SModule.Duality
import Canon.AlgebraicTopology.Spectrum.SModule.CellModule.Sanity
import Mathlib.Analysis.InnerProductSpace.PiL2

open CategoryTheory CategoryTheory.Limits CoordinateFree Opposite

open scoped Classical

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.SModule.Duality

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
    · erw [show ofCar (M := fnObj N P) φ = some ⟨φ, hφ⟩ from dif_neg hφ]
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
  · erw [show ofCar (M := fnObj N' P) φ = some ⟨φ, hφ⟩ from dif_neg hφ]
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
  · rw [allSome_eq_none _ (σ.symm i) (by simpa using hi), allSome_eq_none _ i hi]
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
        · exact congrArg some (Prod.ext (Subtype.ext (congrArg some (Fin.init_snoc _ _)))
            (Fin.snoc_last (α := fun _ => Pt M) _ _)) }
    rfl

@[simp] theorem fn_powerSucc (j : ℕ) (M : Alg) (x) :
    fn (powerSucc j M).hom x = succFun j M x := rfl

theorem powerSucc_naturality' (j : ℕ) {M N : Alg} (f : M ⟶ N) :
    pwMap (j + 2) f ≫ (powerSucc j N).hom =
      (powerSucc j M).hom ≫ smMap (pwMap (j + 1) f) f :=
  hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · change succFun j N (allSome fun i => fo f (v i)) =
        pair (ofCar (M := pwObj (j + 1) N)
          (allSome (β := Pt N) fun i : Fin (j + 1) => fo f (v i.castSucc)))
          (fo f (v (Fin.last (j + 1))))
      rcases allSome_cases (fun i => fo f (v i)) with ⟨u, hu⟩ | ⟨i, hi⟩
      · have h1 : (allSome fun i => fo f (v i)) = some u := by rw [hu, allSome_some]
        have h2 : (allSome (β := Pt N) fun i : Fin (j + 1) => fo f (v i.castSucc)) =
            some fun i => u i.castSucc := by
          have h : (fun i : Fin (j + 1) => fo f (v i.castSucc)) =
              fun i => some (u i.castSucc) := funext fun i => congrFun hu i.castSucc
          rw [h, allSome_some]
        have h3 : fo f (v (Fin.last (j + 1))) = some (u (Fin.last (j + 1))) := congrFun hu _
        rw [h1, h2, h3]
        exact (congrArg (fun t => pair t (some (u (Fin.last (j + 1)))))
          (ofCar_mk_some (fun i : Fin (j + 1) => u i.castSucc))).symm
      · have h1 : (allSome fun i => fo f (v i)) = none := allSome_eq_none _ i hi
        rw [h1]
        induction i using Fin.lastCases with
        | last =>
          rw [show fo f (v (Fin.last (j + 1))) = none from hi]
          exact (pair_none_right _).symm
        | cast k =>
          have h2 : (allSome (β := Pt N) fun i : Fin (j + 1) => fo f (v i.castSucc)) = none :=
            allSome_eq_none _ k hi
          rw [h2]
          exact (congrArg (fun t => pair t (fo f (v (Fin.last (j + 1)))))
            (ofCar_mk_none (Z := Fin (j + 1) → Pt N))).symm

theorem fo_val {M N : Alg} (f : M ⟶ N) (m : Pt M) : fo f m = ofCar (fn f m.1) := rfl

theorem assoc_nat_left {M M' : Alg} (f : M ⟶ M') (N P : Alg) :
    smMap (smMap f (𝟙 N)) (𝟙 P) ≫ (assocIso M' N P).hom =
      (assocIso M N P).hom ≫ smMap f (𝟙 (smObj N P)) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · simp only [fn_comp, fn_smMap, fn_assocIso, Option.bind_some, fo_val, fn_id, ofCar_val,
        assocFun, pair_some]
      cases ofCar (fn f a.1) <;> simp [assocFun]

theorem assoc_nat_middle (M : Alg) {N N' : Alg} (g : N ⟶ N') (P : Alg) :
    smMap (smMap (𝟙 M) g) (𝟙 P) ≫ (assocIso M N' P).hom =
      (assocIso M N P).hom ≫ smMap (𝟙 M) (smMap g (𝟙 P)) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · simp only [fn_comp, fn_smMap, fn_assocIso, Option.bind_some, fo_val, fn_id, ofCar_val,
        assocFun, pair_some]
      cases ofCar (fn g b.1) <;> simp [assocFun]

theorem assoc_nat_right (M N : Alg) {P P' : Alg} (k : P ⟶ P') :
    smMap (𝟙 (smObj M N)) k ≫ (assocIso M N P').hom =
      (assocIso M N P).hom ≫ smMap (𝟙 M) (smMap (𝟙 N) k) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · simp only [fn_comp, fn_smMap, fn_assocIso, Option.bind_some, fo_val, fn_id, ofCar_val,
        assocFun, pair_some]
      cases ofCar (fn k c.1) <;> simp [assocFun]

theorem pentagon' (M N P Q : Alg) :
    smMap (assocIso M N P).hom (𝟙 Q) ≫ (assocIso M (smObj N P) Q).hom ≫
        smMap (𝟙 M) (assocIso N P Q).hom =
      (assocIso (smObj M N) P Q).hom ≫ (assocIso M N (smObj P Q)).hom :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨⟨_ | ⟨a, b⟩, h2⟩, c⟩, h3⟩, d⟩
    · rfl
    · exact absurd rfl h3
    · exact absurd rfl h2
    · simp [fo_val, assocFun]

theorem braid_nat_left {M M' : Alg} (f : M ⟶ M') (N : Alg) :
    smMap f (𝟙 N) ≫ (braidIso M' N).hom = (braidIso M N).hom ≫ smMap (𝟙 N) f :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · simp only [fn_comp, fn_smMap, fn_braidIso, Option.bind_some, fo_val, fn_id, ofCar_val,
        Option.map_some, Prod.swap_prod_mk]
      cases ofCar (fn f a.1) <;> simp

theorem braid_nat_right (M : Alg) {N N' : Alg} (g : N ⟶ N') :
    smMap (𝟙 M) g ≫ (braidIso M N').hom = (braidIso M N).hom ≫ smMap g (𝟙 M) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · simp only [fn_comp, fn_smMap, fn_braidIso, Option.bind_some, fo_val, fn_id, ofCar_val,
        Option.map_some, Prod.swap_prod_mk]
      cases ofCar (fn g b.1) <;> simp

theorem hexagon' (M N P : Alg) :
    (assocIso M N P).hom ≫ (braidIso M (smObj N P)).hom ≫ (assocIso N P M).hom =
      smMap (braidIso M N).hom (𝟙 P) ≫ (assocIso N M P).hom ≫ smMap (𝟙 N) (braidIso M P).hom :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · simp [fo_val, assocFun]

theorem unitMap_assoc' (M N : Alg) :
    (assocIso sphere M N).hom ≫ unitMapApp (smObj M N) = smMap (unitMapApp M) (𝟙 N) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨s, m⟩, h⟩, n⟩
    · rfl
    · exact absurd rfl h
    · simp [fo_val, assocFun]

/-- `λ⁻¹ : M → S ∧ M`, `m ↦ (1, m)`. -/
def unitMapInv (M : Alg) : M ⟶ smObj sphere M :=
  toMk M (fun m => (ofCar m).map fun a => (⟨some (), Option.some_ne_none _⟩, a))
    (by rw [ofCar_pt]; rfl)

/-- `λ` is invertible: every based set is an S-module. -/
instance isIso_unitMapApp (M : Alg) : IsIso (unitMapApp M) :=
  ⟨⟨unitMapInv M,
    hom_ext' fun x => by
      rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, m⟩
      · change (ofCar (pt M)).map _ = none
        rw [ofCar_pt]
        rfl
      · exact absurd rfl h
      · change (ofCar (toCar (some m))).map _ = _
        rw [toCar_some, ofCar_val]
        rfl,
    hom_ext' fun m => by
      change toCar (((ofCar m).map _).map Prod.snd) = m
      rw [Option.map_map]
      exact (congrArg toCar Option.map_id').trans (toCar_ofCar m)⟩⟩

theorem castSucc_perm {j : ℕ} (σ : Equiv.Perm (Fin (j + 1))) (i : Fin (j + 1)) :
    (finSuccEquivLast.symm.permCongr σ.optionCongr) i.castSucc = (σ i).castSucc := by
  simp [Equiv.permCongr_apply]

theorem last_perm {j : ℕ} (σ : Equiv.Perm (Fin (j + 1))) :
    (finSuccEquivLast.symm.permCongr σ.optionCongr) (Fin.last _) = Fin.last _ := by
  simp [Equiv.permCongr_apply]

theorem powerAct_castSucc' (j : ℕ) (σ : Equiv.Perm (Fin (j + 1))) (M : Alg) :
    (powerAct (j + 2) (finSuccEquivLast.symm.permCongr σ.optionCongr)).app M ≫
        (powerSucc j M).hom =
      (powerSucc j M).hom ≫ smMap ((powerAct (j + 1) σ).app M) (𝟙 M) :=
  hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · simp only [fn_comp, fn_powerAct, fn_powerSucc, fn_smMap, succFun, Option.map_some,
        Option.bind_some, fo_val, fn_id, ofCar_val, ofCar_mk_some, pair_some, Function.comp_apply,
        last_perm]
      congr 3
      exact congrArg some (funext fun i => by simp [Fin.init, castSucc_perm])

theorem swap_castSucc_castSucc {j : ℕ} (i : Fin (j + 1)) :
    Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2)) i.castSucc.castSucc =
      i.castSucc.castSucc := by
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega

theorem powerAct_swap_succ' (j : ℕ) (M : Alg) :
    (powerAct (j + 3) (Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2)))).app M ≫
        (powerSucc (j + 1) M).hom ≫ smMap (powerSucc j M).hom (𝟙 M) ≫
          (assocIso (pwObj (j + 1) M) M M).hom =
      ((powerSucc (j + 1) M).hom ≫ smMap (powerSucc j M).hom (𝟙 M) ≫
          (assocIso (pwObj (j + 1) M) M M).hom) ≫
        smMap (𝟙 (pwObj (j + 1) M)) (braidIso M M).hom :=
  hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · simp only [fn_comp, fn_powerAct, fn_powerSucc, fn_smMap, succFun, Option.map_some,
        Option.bind_some, fo_val, fn_id, ofCar_val, ofCar_mk_some, pair_some, assocFun,
        fn_assocIso, fn_braidIso, Function.comp_apply, Prod.swap_prod_mk]
      congr 3
      all_goals first
        | exact congrArg some (funext fun i => by simp [Fin.init, swap_castSucc_castSucc])
        | simp [Fin.init]

theorem powerAct_swap_zero' (M : Alg) :
    (powerAct 2 (Equiv.swap 0 1)).app M ≫ (powerSucc 0 M).hom ≫ smMap (powerOneHom M) (𝟙 M) =
      ((powerSucc 0 M).hom ≫ smMap (powerOneHom M) (𝟙 M)) ≫ (braidIso M M).hom :=
  hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · show pair (ofCar (toCar (Option.map (fun w => w 0)
            (some (Fin.init (v ∘ ⇑(Equiv.swap (0 : Fin 2) 1))))))) (ofCar (v 0).1) =
          Option.map Prod.swap
            (pair (ofCar (toCar (Option.map (fun w => w 0) (some (Fin.init v))))) (ofCar (v 1).1))
      simp only [Option.map_some, toCar_some, ofCar_val, pair_some, Prod.swap_prod_mk]
      simp [Fin.init]

/-- The closed symmetric smash structure of based sets. -/
abbrev pointedSmash : LSmashStructure indMonad where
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
  conjugateEquiv_flip_map := conjugate_flip_map
  power := power
  powerAct := powerAct
  powerAct_one j := NatTrans.ext (funext fun _ => hom_ext' fun x => by cases x <;> rfl)
  powerAct_mul j _ _ := NatTrans.ext (funext fun _ => hom_ext' fun x => by cases x <;> rfl)
  powerZero := powerZero
  powerOne := powerOne
  powerSucc := powerSucc
  powerSucc_naturality := by
    intro j M N f
    have h₁ : pwMap (j + 2) f ≫ (powerSucc j N).hom = (powerSucc j M).hom ≫
        smMap (pwMap (j + 1) f) (𝟙 M) ≫ smMap (𝟙 (pwObj (j + 1) N)) f := by
      rw [← smMap_comp, Category.comp_id, Category.id_comp, powerSucc_naturality']
    have h₂ : pwMap (j + 2) f ≫ (powerSucc j N).hom = (powerSucc j M).hom ≫
        smMap (𝟙 (pwObj (j + 1) M)) f ≫ smMap (pwMap (j + 1) f) (𝟙 N) := by
      rw [← smMap_comp, Category.comp_id, Category.id_comp, powerSucc_naturality']
    first
      | exact h₁
      | exact h₂
  powerAct_castSucc := powerAct_castSucc'
  powerAct_swap_zero := powerAct_swap_zero'
  powerAct_swap_succ := powerAct_swap_succ'

/-- Every based set is an S-module. -/
theorem isSModule (M : Alg) : pointedSmash.IsSModule M := isIso_unitMapApp M

/-- The based set `(ℤ, 0)`. -/
abbrev intAlg : Alg := mkAlg ℤ 0

theorem ofCar_int (n : ℤ) (h : n ≠ 0) : ofCar (M := intAlg) n = some ⟨n, h⟩ := dif_neg h

/-- The unit `S⁰ → ℤ`, `1 ↦ 1`. -/
def intUnit : sphere ⟶ intAlg := toMk sphere (fun x => x.elim 0 fun _ => 1) rfl

/-- The product `ℤ ∧ ℤ → ℤ`, `(a, b) ↦ ab`. -/
def intMul : smObj intAlg intAlg ⟶ intAlg :=
  toMk _ (fun x => x.elim 0 fun p => p.1.1 * p.2.1) rfl

@[simp] theorem fn_intMul_some (a b : Pt intAlg) : fn intMul (some (a, b)) = a.1 * b.1 := rfl
@[simp] theorem fn_intUnit_some (u : Unit) : fn intUnit (some u) = 1 := rfl

/-- The ring `ℤ` (based at `0`) as an S-algebra over based sets. -/
abbrev intSAlgebra : pointedSmash.SAlgebra where
  carrier := ⟨intAlg, isSModule intAlg⟩
  unit := intUnit
  mul := intMul
  mul_assoc := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · change fn intMul (pair (ofCar (M := intAlg) (a.1 * b.1)) (ofCar (M := intAlg) c.1)) =
        fn intMul (pair (ofCar (M := intAlg) a.1) (ofCar (M := intAlg) (b.1 * c.1)))
      rw [ofCar_int _ (mul_ne_zero a.2 b.2), ofCar_int _ (mul_ne_zero b.2 c.2), ofCar_val,
        ofCar_val, pair_some, pair_some, fn_intMul_some, fn_intMul_some, _root_.mul_assoc]
  unit_mul := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, m⟩
    · rfl
    · exact absurd rfl h
    · change fn intMul (pair (ofCar (M := intAlg) 1) (ofCar (M := intAlg) m.1)) = m.1
      rw [ofCar_int 1 one_ne_zero, ofCar_val, pair_some, fn_intMul_some, one_mul]
  mul_unit := hom_ext' fun x => by
    rcases x with _ | ⟨m, ⟨_ | ⟨⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · change fn intMul (pair (ofCar (M := intAlg) m.1) (ofCar (M := intAlg) 1)) = m.1
      rw [ofCar_int 1 one_ne_zero, ofCar_val, pair_some, fn_intMul_some, mul_one]

/-- The relation `f x ~ g x`. -/
def coeqRel {X Y : Alg} (f g : X ⟶ Y) (y y' : car Y) : Prop := ∃ x, fn f x = y ∧ fn g x = y'

/-- The quotient `Y / (f x ~ g x)`, based at the class of the base point. -/
abbrev coeqObj {X Y : Alg} (f g : X ⟶ Y) : Alg := mkAlg (Quot (coeqRel f g)) (Quot.mk _ (pt Y))

/-- The coequalizing cofork. -/
def coeqCofork {X Y : Alg} (f g : X ⟶ Y) : Cofork f g :=
  Cofork.ofπ (toMk Y (Quot.mk (coeqRel f g)) rfl)
    (hom_ext' fun x => Quot.sound ⟨x, rfl, rfl⟩)

/-- The quotient is the coequalizer. -/
def coeqIsColimit {X Y : Alg} (f g : X ⟶ Y) : IsColimit (coeqCofork f g) :=
  Cofork.IsColimit.mk _
    (fun s => ofMk s.pt (Quot.lift (fn s.π) (by
        rintro _ _ ⟨x, rfl, rfl⟩
        exact congrArg (fun k => fn k x) s.condition)) (fn_base s.π))
    (fun _ => hom_ext' fun _ => rfl)
    (fun s m hm => hom_ext' fun q => by
      induction q using Quot.ind with
      | mk y => exact congrArg (fun k => fn k y) hm)

instance hasColimit_parallelPair {X Y : Alg} (f g : X ⟶ Y) : HasColimit (parallelPair f g) :=
  HasColimit.mk ⟨_, coeqIsColimit f g⟩

instance hasCoequalizers : HasCoequalizers Alg :=
  hasCoequalizers_of_hasColimit_parallelPair Alg

/-- The based subset `{x | f x = g x}`. -/
abbrev eqObj {X Y : Alg} (f g : X ⟶ Y) : Alg :=
  mkAlg {x : car X // fn f x = fn g x} ⟨pt X, by rw [fn_base, fn_base]⟩

/-- The equalizing fork. -/
def eqFork {X Y : Alg} (f g : X ⟶ Y) : Fork f g :=
  Fork.ofι (ofMk X (fun x : {x : car X // fn f x = fn g x} => x.1) rfl : eqObj f g ⟶ X)
    (hom_ext' fun x => x.2)

/-- The subset is the equalizer. -/
def eqIsLimit {X Y : Alg} (f g : X ⟶ Y) : IsLimit (eqFork f g) :=
  Fork.IsLimit.mk _
    (fun s => (toMk s.pt (fun y => (⟨fn s.ι y, congrArg (fun k => fn k y) s.condition⟩ :
      {x : car X // fn f x = fn g x})) (Subtype.ext (fn_base s.ι)) : s.pt ⟶ eqObj f g))
    (fun _ => hom_ext' fun _ => rfl)
    (fun _ _ hm => hom_ext' fun y => Subtype.ext (congrArg (fun k => fn k y) hm))

instance hasLimit_parallelPair {X Y : Alg} (f g : X ⟶ Y) : HasLimit (parallelPair f g) :=
  HasLimit.mk ⟨_, eqIsLimit f g⟩

instance hasEqualizers : HasEqualizers Alg :=
  hasEqualizers_of_hasLimit_parallelPair Alg

/-- A mono of based sets is injective. -/
theorem fn_injective_of_mono {A B : Alg} (i : A ⟶ B) [Mono i] : Function.Injective (fn i) := by
  intro a a' h
  let p : car A → (sphere ⟶ A) := fun a =>
    ofMk A (fun s : Option Unit => s.elim (pt A) fun _ => a) rfl
  have hp : p a ≫ i = p a' ≫ i := hom_ext' fun s => by
    rcases s with _ | ⟨⟩
    · rfl
    · exact h
  exact congrArg (fun g => fn g (some ())) ((cancel_mono i).1 hp)

/-- The point `a ∧ b` of `A ∧ B` (the base point if `a` or `b` is). -/
def sm {A B : Alg} (a : car A) (b : car B) : car ((pointedSmash.smash.obj A).obj B) :=
  pair (ofCar a) (ofCar b)

theorem sm_pt_left {A B : Alg} (b : car B) :
    sm (pt A) b = pt ((pointedSmash.smash.obj A).obj B) := by
  show pair (ofCar (pt A)) (ofCar b) = none
  rw [ofCar_pt, pair_none_left]

theorem sm_pt_right {A B : Alg} (a : car A) :
    sm a (pt B) = pt ((pointedSmash.smash.obj A).obj B) := by
  show pair (ofCar a) (ofCar (pt B)) = none
  rw [ofCar_pt, pair_none_right]

theorem sm_surj {A B : Alg} (x : car ((pointedSmash.smash.obj A).obj B)) : ∃ a b, x = sm a b := by
  rcases x with _ | ⟨a, b⟩
  · exact ⟨pt A, pt B, (sm_pt_left _).symm⟩
  · refine ⟨a.1, b.1, ?_⟩
    show some (a, b) = pair (ofCar a.1) (ofCar b.1)
    rw [ofCar_val, ofCar_val, pair_some]

theorem fn_smMap_sm {M M' N N' : Alg} (f : M ⟶ M') (g : N ⟶ N') (a : car M) (b : car N) :
    fn (smMap f g) (sm a b) = sm (fn f a) (fn g b) := by
  simp only [sm, fn_smMap, ofCar_fn]
  cases ofCar a <;> cases ofCar b <;> simp

@[simp] theorem fn_map_app_sm {M M' : Alg} (f : M ⟶ M') (N : Alg) (a : car M) (b : car N) :
    fn ((pointedSmash.smash.map f).app N) (sm a b) = sm (fn f a) b :=
  fn_smMap_sm f (𝟙 N) a b

@[simp] theorem fn_obj_map_sm (M : Alg) {N N' : Alg} (g : N ⟶ N') (a : car M) (b : car N) :
    fn ((pointedSmash.smash.obj M).map g) (sm a b) = sm a (fn g b) :=
  fn_smMap_sm (𝟙 M) g a b

@[simp] theorem fn_assoc_sm (M N P : Alg) (a : car M) (b : car N) (c : car P) :
    fn (pointedSmash.assoc M N P).hom (sm (A := (pointedSmash.smash.obj M).obj N) (sm a b) c) =
      sm (B := (pointedSmash.smash.obj N).obj P) a (sm b c) := by
  show assocFun M N P (pair (ofCar (M := smObj M N) (pair (ofCar a) (ofCar b))) (ofCar c)) =
    pair (ofCar a) (ofCar (M := smObj N P) (pair (ofCar b) (ofCar c)))
  cases ofCar a <;> cases ofCar b <;> cases ofCar c <;> simp [assocFun]

theorem fn_inv_eq {M N : Alg} (e : M ≅ N) {x : car N} {y : car M} (h : fn e.hom y = x) :
    fn e.inv x = y := by
  rw [← h, ← fn_comp, e.hom_inv_id, fn_id]

@[simp] theorem fn_assoc_inv_sm (M N P : Alg) (a : car M) (b : car N) (c : car P) :
    fn (pointedSmash.assoc M N P).inv (sm (B := (pointedSmash.smash.obj N).obj P) a (sm b c)) =
      sm (A := (pointedSmash.smash.obj M).obj N) (sm a b) c :=
  fn_inv_eq _ (fn_assoc_sm M N P a b c)

@[simp] theorem fn_braid_sm (M N : Alg) (a : car M) (b : car N) :
    fn (pointedSmash.braid M N).hom (sm a b) = sm b a := by
  show (pair (ofCar a) (ofCar b)).map Prod.swap = pair (ofCar b) (ofCar a)
  cases ofCar a <;> cases ofCar b <;> rfl

@[simp] theorem fn_unitMap_sm (M : Alg) (m : car M) :
    fn (pointedSmash.unitMap.app M) (sm (A := pointedSmash.sphere) (some ()) m) = m := by
  show toCar ((pair (ofCar (M := sphere) (some ())) (ofCar m)).map Prod.snd) = m
  conv_rhs => rw [← toCar_ofCar m]
  rw [ofCar_mk_some]
  cases ofCar m <;> rfl

@[simp] theorem fn_counit_sm (N P : Alg) (φ : car ((pointedSmash.function.obj (op N)).obj P))
    (n : car N) : fn ((pointedSmash.adj N).counit.app P) (sm φ n) = φ.1 n := by
  by_cases hφ : φ = pt _
  · subst hφ
    exact (congrArg _ (sm_pt_left n)).trans (fn_base _)
  · by_cases hn : n = pt N
    · subst hn
      exact (congrArg _ (sm_pt_right φ)).trans ((fn_base _).trans φ.2.symm)
    · show (pair (ofCar φ) (ofCar n)).elim (pt P) (fun p => p.1.1.1 p.2.1) = φ.1 n
      unfold ofCar
      rw [dif_neg hφ, dif_neg hn]
      rfl

theorem fn_homEquiv (N : Alg) {X P : Alg} (g : (pointedSmash.smash.flip.obj N).obj X ⟶ P)
    (x : car X) (n : car N) :
    (fn ((pointedSmash.adj N).homEquiv X P g) x).1 n = fn g (sm x n) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- `τ` is symmetric on based sets. -/
theorem hsymmZ (X Y : Alg) :
    (pointedSmash.braid X Y).hom ≫ (pointedSmash.braid Y X).hom = 𝟙 _ :=
  hom_ext' fun x => by rcases x with _ | ⟨a, b⟩ <;> rfl

@[simp] theorem fn_intMul_sm (a b : ℤ) :
    fn intMul (sm (A := intAlg) (B := intAlg) a b) = a * b := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_mul]
    exact (congrArg (fn intMul) (sm_pt_left (A := intAlg) (B := intAlg) b)).trans
      (fn_base intMul)
  · by_cases hb : b = 0
    · subst hb
      rw [mul_zero]
      exact (congrArg (fn intMul) (sm_pt_right (A := intAlg) (B := intAlg) a)).trans
        (fn_base intMul)
    · show fn intMul (pair (ofCar (M := intAlg) a) (ofCar (M := intAlg) b)) = a * b
      rw [ofCar_int a ha, ofCar_int b hb, pair_some]
      rfl

/-- The ring `ℤ` (based at `0`) as a commutative S-algebra over based sets. -/
abbrev intComm : pointedSmash.CommSAlgebra where
  toSAlgebra := intSAlgebra
  mul_comm := hom_ext' fun x => by
    obtain ⟨a, b, rfl⟩ := sm_surj x
    erw [fn_comp, fn_braid_sm]
    exact (fn_intMul_sm b a).trans ((@_root_.mul_comm ℤ _ b a).trans (fn_intMul_sm a b).symm)

/-- `ℤ` as a module over itself. -/
abbrev Rm : intComm.Mod :=
  ⟨⟨intComm.carrier.obj, intComm.mul, intComm.mul_assoc, intComm.unit_mul⟩,
    intComm.carrier.property⟩

@[simp] theorem Rm_act (a b : ℤ) :
    fn Rm.obj.act (sm (A := intComm.carrier.obj) (B := Rm.obj.carrier) a b) = a * b :=
  fn_intMul_sm a b

@[simp] theorem mul_sm (a b : ℤ) :
    fn intComm.mul (sm (A := intComm.carrier.obj) (B := intComm.carrier.obj) a b) = a * b :=
  fn_intMul_sm a b

@[simp] theorem unit_one : fn intComm.unit (some () : car pointedSmash.sphere) = (1 : ℤ) := rfl

local notation "εZ" => LSmashStructure.SAlgebra.evalSModule intComm.toSAlgebra Rm Rm
local notation "ιZ" => LSmashStructure.SAlgebra.functionEqι intComm.toSAlgebra Rm Rm
local notation "FZ" => LSmashStructure.SAlgebra.functionSModule intComm.toSAlgebra Rm Rm
local notation "EZ" => LSmashStructure.SAlgebra.functionEq intComm.toSAlgebra Rm Rm
local notation "s₁" => (some () : car pointedSmash.sphere)

/-- A point of `ℤ`, read as an integer. -/
abbrev toInt (x : car intAlg) : ℤ := x

theorem E_one (q : car EZ) (k : ℤ) : fn εZ (sm (sm s₁ q) k) = (fn ιZ q).1 k := by
  unfold LSmashStructure.SAlgebra.evalSModule
  erw [fn_comp, fn_comp, fn_assoc_sm, fn_obj_map_sm, fn_comp, fn_map_app_sm, fn_counit_sm,
    fn_unitMap_sm]

theorem E_surj (f : car FZ) : ∃ q : car EZ, f = sm s₁ q := by
  obtain ⟨u, q, rfl⟩ := sm_surj (A := pointedSmash.sphere) (B := EZ) f
  rcases u with _ | ⟨⟩
  · exact ⟨pt _, (sm_pt_left q).trans (sm_pt_right _).symm⟩
  · exact ⟨q, rfl⟩

theorem functionLeft_apply (φ : car (fnObj intAlg intAlg)) (r k : ℤ) :
    (fn (intComm.functionLeft Rm Rm) φ).1 (sm r k) = φ.1 (r * k) := by
  show φ.1 (fn intMul (sm r k)) = φ.1 (r * k)
  rw [fn_intMul_sm]

theorem functionRight_apply (φ : car (fnObj intAlg intAlg)) (r k : ℤ) :
    (fn (intComm.functionRight Rm Rm) φ).1 (sm r k) = r * (φ.1 k : ℤ) := by
  unfold LSmashStructure.SAlgebra.functionRight
  erw [fn_homEquiv]
  unfold LSmashStructure.shuffle
  erw [fn_comp, fn_comp, fn_comp, fn_comp, fn_assoc_inv_sm, fn_map_app_sm, fn_braid_sm,
    fn_assoc_sm, fn_obj_map_sm, fn_counit_sm]
  exact fn_intMul_sm r (φ.1 k)

theorem E_lin (q : car EZ) (r k : ℤ) :
    toInt ((fn ιZ q).1 (r * k)) = r * toInt ((fn ιZ q).1 k) := by
  have h := congrArg (fun g : EZ ⟶ fnObj ((pointedSmash.smash.obj intAlg).obj intAlg) intAlg =>
    (fn g q).1 (sm (A := intAlg) (B := intAlg) r k))
    (equalizer.condition (intComm.functionLeft Rm Rm) (intComm.functionRight Rm Rm))
  exact ((functionLeft_apply _ r k).symm.trans h).trans (functionRight_apply _ r k)

theorem E_ext {f f' : car FZ} (h : ∀ k : ℤ, fn εZ (sm f k) = fn εZ (sm f' k)) : f = f' := by
  obtain ⟨q, rfl⟩ := E_surj f
  obtain ⟨q', rfl⟩ := E_surj f'
  have : fn ιZ q = fn ιZ q' := Subtype.ext (funext fun k =>
    ((E_one q k).symm.trans (h k)).trans (E_one q' k))
  have hm : Mono ιZ := equalizer.ι_mono
  rw [fn_injective_of_mono ιZ this]

theorem FZ_hom_ext {X : Alg} {g₁ g₂ : X ⟶ FZ}
    (h : ∀ x (k : ℤ), fn εZ (sm (fn g₁ x) k) = fn εZ (sm (fn g₂ x) k)) : g₁ = g₂ :=
  hom_ext' fun x => E_ext (h x)

theorem E_lift {X : Alg} (φ : (pointedSmash.smash.obj X).obj intAlg ⟶ intAlg)
    (hφ : ∀ x (s k : ℤ), fn φ (sm x (s * k)) = s * fn φ (sm x k)) :
    ∃ g : X ⟶ FZ, ∀ x (k : ℤ), fn εZ (sm (fn g x) k) = fn φ (sm x k) := by
  let g₀ : X ⟶ fnObj intAlg intAlg := (pointedSmash.adj intAlg).homEquiv X intAlg φ
  have w : g₀ ≫ intComm.functionLeft Rm Rm = g₀ ≫ intComm.functionRight Rm Rm :=
    hom_ext' fun x => Subtype.ext (funext fun y => by
      obtain ⟨r, k, rfl⟩ := sm_surj (A := intAlg) (B := intAlg) y
      refine ((functionLeft_apply (fn g₀ x) r k).trans ?_).trans
        (functionRight_apply (fn g₀ x) r k).symm
      exact ((fn_homEquiv _ φ x _).trans (hφ x r k)).trans
        (congrArg (r * ·) (fn_homEquiv _ φ x k).symm))
  let toS : EZ ⟶ FZ := toMk _ (fun q => sm s₁ q) (sm_pt_right _)
  refine ⟨equalizer.lift g₀ w ≫ toS, fun x k => ?_⟩
  refine (E_one (fn (equalizer.lift g₀ w) x) k).trans ?_
  have h := congrArg (fun g : X ⟶ fnObj intAlg intAlg => (fn g x).1 k) (equalizer.lift_ι g₀ w)
  exact h.trans (fn_homEquiv _ φ x k)

@[simp] theorem fn_comp' {M N P : Alg} (f : M ⟶ N) (g : N ⟶ P) (x : car M) :
    fn (@CategoryStruct.comp _ (@Category.toCategoryStruct _ Monad.Algebra.eilenbergMoore) _ _ _
      f g) x = fn g (fn f x) := rfl

@[simp] theorem fn_id' (M : Alg) (x : car M) :
    fn (@CategoryStruct.id _ (@Category.toCategoryStruct _ Monad.Algebra.eilenbergMoore) M) x = x :=
  rfl

@[simp] theorem fn_modId (P : intComm.Mod) (x : car P.obj.carrier) :
    fn (𝟙 P : P ⟶ P).hom.hom x = x := rfl

theorem fn_congr {M N : Alg} {f g : M ⟶ N} (h : f = g) (x : car M) : fn f x = fn g x := by
  rw [h]

theorem fn_π_desc {X Y Z : Alg} {f g : X ⟶ Y} (h : Y ⟶ Z) (w : f ≫ h = g ≫ h) (y : car Y) :
    fn (coequalizer.desc h w) (fn (coequalizer.π f g) y) = fn h y :=
  fn_congr (coequalizer.π_desc h w) y

theorem E_lin' (f : car FZ) (s k : ℤ) :
    toInt (fn εZ (sm f (s * k))) = s * toInt (fn εZ (sm f k)) := by
  obtain ⟨q, rfl⟩ := E_surj f
  erw [E_one, E_one]
  exact E_lin q s k

/-- The `ε`-adjoint of the action on `F_ℤ(ℤ, ℤ)`: `(r ∧ f) ∧ k ↦ f(rk)`. -/
def actAdj : (pointedSmash.smash.obj
    ((pointedSmash.smash.obj intComm.carrier.obj).obj FZ)).obj Rm.obj.carrier ⟶ Rm.obj.carrier :=
  (pointedSmash.smash.map (pointedSmash.braid intComm.carrier.obj FZ).hom).app Rm.obj.carrier ≫
    (pointedSmash.assoc FZ intComm.carrier.obj Rm.obj.carrier).hom ≫
      (pointedSmash.smash.obj FZ).map Rm.obj.act ≫ εZ

theorem actAdj_apply (r : ℤ) (f : car FZ) (k : ℤ) :
    toInt (fn actAdj (sm (sm r f) k)) = r * toInt (fn εZ (sm f k)) := by
  unfold actAdj
  erw [fn_comp, fn_comp, fn_comp, fn_map_app_sm, fn_braid_sm, fn_assoc_sm, fn_obj_map_sm,
    fn_intMul_sm]
  exact E_lin' f r k

theorem actAdj_lin (x : car ((pointedSmash.smash.obj intComm.carrier.obj).obj FZ)) (s k : ℤ) :
    toInt (fn actAdj (sm x (s * k))) = s * toInt (fn actAdj (sm x k)) := by
  obtain ⟨r, f, rfl⟩ := sm_surj x
  rw [actAdj_apply, actAdj_apply, E_lin']
  ring

/-- The action `ℤ ∧ F_ℤ(ℤ, ℤ) → F_ℤ(ℤ, ℤ)`, `(r f)(k) = f(rk)`. -/
def actZ : (pointedSmash.smash.obj intComm.carrier.obj).obj FZ ⟶ FZ :=
  Classical.choose (E_lift actAdj actAdj_lin)

theorem actZ_spec (x : car ((pointedSmash.smash.obj intComm.carrier.obj).obj FZ)) (k : ℤ) :
    fn εZ (sm (fn actZ x) k) = fn actAdj (sm x k) :=
  Classical.choose_spec (E_lift actAdj actAdj_lin) x k

theorem actZ_apply (r : ℤ) (f : car FZ) (k : ℤ) :
    toInt (fn εZ (sm (fn actZ (sm r f)) k)) = r * toInt (fn εZ (sm f k)) :=
  (actZ_spec _ k).trans (actAdj_apply r f k)

/-- `F_ℤ(ℤ, ℤ)`, the `ℤ`-linear maps `ℤ → ℤ`, as a `ℤ`-module (`R = K = M = ℤ`).
Example: `F_R(R, R)` for `R = ℤ` (EKMM §III.7, eq. (7.6), p. 69). -/
def intFunctionMod : intComm.FunctionMod Rm Rm where
  act := actZ
  act_assoc := FZ_hom_ext fun x k => by
    obtain ⟨y, f, rfl⟩ := sm_surj x
    obtain ⟨r, s, rfl⟩ := sm_surj y
    have hL : fn ((pointedSmash.smash.map intComm.mul).app FZ) (sm (sm r s) f) =
        sm (r * s) f := by rw [fn_map_app_sm, mul_sm]
    have hR : fn ((pointedSmash.smash.obj intComm.carrier.obj).map actZ)
        (fn (pointedSmash.assoc intComm.carrier.obj intComm.carrier.obj FZ).hom (sm (sm r s) f)) =
        sm r (fn actZ (sm s f)) := by rw [fn_assoc_sm, fn_obj_map_sm]
    refine (congrArg (fun y => fn εZ (sm (fn actZ y) k)) hL).trans ?_
    refine Eq.trans ?_ (congrArg (fun y => fn εZ (sm (fn actZ y) k)) hR).symm
    refine (actZ_apply (r * s) f k).trans ?_
    refine Eq.trans ?_ (actZ_apply r _ k).symm
    rw [actZ_apply, _root_.mul_assoc]
  act_unit := FZ_hom_ext fun x k => by
    obtain ⟨u, f, rfl⟩ := sm_surj x
    rcases u with _ | ⟨⟩
    · exact congrArg (fun y => fn εZ (sm y k))
        (((congrArg _ (sm_pt_left f)).trans (fn_base _)).trans
          ((congrArg _ (sm_pt_left f)).trans (fn_base _)).symm)
    · have hL : fn ((pointedSmash.smash.map intComm.unit).app FZ) (sm s₁ f) = sm (1 : ℤ) f := by
        rw [fn_map_app_sm, unit_one]
      refine (congrArg (fun y => fn εZ (sm (fn actZ y) k)) hL).trans ?_
      refine (actZ_apply 1 f k).trans ((one_mul _).trans ?_)
      exact congrArg (fun y => fn εZ (sm y k)) (fn_unitMap_sm _ f).symm
  act_eval := hom_ext' fun y => by
    obtain ⟨x, k, rfl⟩ := sm_surj y
    erw [fn_comp, fn_map_app_sm]
    exact actZ_spec x k
  isSModule := isSModule _

theorem P_assoc (P : intComm.Mod) (r s : ℤ) (p : car P.obj.carrier) :
    fn P.obj.act (sm (A := intComm.carrier.obj) (r * s) p) =
      fn P.obj.act (sm (A := intComm.carrier.obj) r
        (fn P.obj.act (sm (A := intComm.carrier.obj) s p))) := by
  have h := fn_congr P.obj.act_assoc (sm (sm r s) p)
  have hL : fn ((pointedSmash.smash.map intComm.mul).app P.obj.carrier)
      (sm (sm (A := intComm.carrier.obj) (B := intComm.carrier.obj) r s) p) = sm (r * s) p := by
    rw [fn_map_app_sm, mul_sm]
  have hR : fn ((pointedSmash.smash.obj intComm.carrier.obj).map P.obj.act)
      (fn (pointedSmash.assoc intComm.carrier.obj intComm.carrier.obj P.obj.carrier).hom
        (sm (sm r s) p)) = sm r (fn P.obj.act (sm s p)) := by
    rw [fn_assoc_sm, fn_obj_map_sm]
  exact ((congrArg (fn P.obj.act) hL).symm.trans h).trans (congrArg (fn P.obj.act) hR)

theorem P_unit (P : intComm.Mod) (p : car P.obj.carrier) :
    fn P.obj.act (sm (A := intComm.carrier.obj) (1 : ℤ) p) = p := by
  have h := fn_congr P.obj.act_unit (sm s₁ p)
  have hL : fn ((pointedSmash.smash.map intComm.unit).app P.obj.carrier) (sm s₁ p) =
      sm (1 : ℤ) p := by
    rw [fn_map_app_sm, unit_one]
  exact ((congrArg (fn P.obj.act) hL).symm.trans h).trans (fn_unitMap_sm _ p)

theorem ract_apply (P : intComm.Mod) (p : car P.obj.carrier) (r : ℤ) :
    fn (intComm.rightMod hsymmZ P).ract (sm p r) =
      fn P.obj.act (sm (A := intComm.carrier.obj) r p) := by
  show fn P.obj.act (fn (pointedSmash.braid P.obj.carrier intComm.carrier.obj).hom (sm p r)) = _
  rw [fn_braid_sm]

theorem π_rel (M : intComm.RightMod) (N : intComm.Mod) (m : car M.carrier) (r : ℤ)
    (n : car N.obj.carrier) :
    fn (LSmashStructure.SAlgebra.relSmashπ M N) (sm (fn M.ract (sm m r)) n) =
      fn (LSmashStructure.SAlgebra.relSmashπ M N)
        (sm m (fn N.obj.act (sm (A := intComm.carrier.obj) r n))) := by
  have h := fn_congr (coequalizer.condition ((pointedSmash.smash.map M.ract).app N.obj.carrier)
    ((pointedSmash.assoc M.carrier intComm.carrier.obj N.obj.carrier).hom ≫
      (pointedSmash.smash.obj M.carrier).map N.obj.act)) (sm (sm m r) n)
  have hL : fn ((pointedSmash.smash.map M.ract).app N.obj.carrier) (sm (sm m r) n) =
      sm (fn M.ract (sm m r)) n := fn_map_app_sm _ _ _ _
  have hR : fn ((pointedSmash.smash.obj M.carrier).map N.obj.act)
      (fn (pointedSmash.assoc M.carrier intComm.carrier.obj N.obj.carrier).hom (sm (sm m r) n)) =
      sm m (fn N.obj.act (sm r n)) := by
    rw [fn_assoc_sm, fn_obj_map_sm]
  exact ((congrArg (fn (LSmashStructure.SAlgebra.relSmashπ M N)) hL).symm.trans h).trans
    (congrArg (fn (LSmashStructure.SAlgebra.relSmashπ M N)) hR)

theorem leftCond (P : intComm.Mod) :
    (pointedSmash.smash.map (intComm.rightMod hsymmZ Rm).ract).app P.obj.carrier ≫ P.obj.act =
      ((pointedSmash.assoc (intComm.rightMod hsymmZ Rm).carrier intComm.carrier.obj
        P.obj.carrier).hom ≫
        (pointedSmash.smash.obj (intComm.rightMod hsymmZ Rm).carrier).map P.obj.act) ≫
        P.obj.act :=
  hom_ext' fun x => by
    obtain ⟨y, p, rfl⟩ := sm_surj x
    obtain ⟨r, s, rfl⟩ := sm_surj y
    have hL : fn ((pointedSmash.smash.map (intComm.rightMod hsymmZ Rm).ract).app P.obj.carrier)
        (sm (sm r s) p) = sm (s * r) p := by
      rw [fn_map_app_sm, ract_apply, Rm_act]
    have hR : fn ((pointedSmash.smash.obj (intComm.rightMod hsymmZ Rm).carrier).map P.obj.act)
        (fn (pointedSmash.assoc (intComm.rightMod hsymmZ Rm).carrier intComm.carrier.obj
          P.obj.carrier).hom (sm (sm r s) p)) = sm r (fn P.obj.act (sm s p)) := by
      rw [fn_assoc_sm, fn_obj_map_sm]
    refine (congrArg (fn P.obj.act) hL).trans ?_
    refine Eq.trans ?_ (congrArg (fn P.obj.act) hR).symm
    rw [_root_.mul_comm]
    exact P_assoc P r s p

/-- `ℤ ∧_ℤ P ≅ P`, inverse to `λ : ℤ ∧_ℤ P → P`. -/
def leftUnitIso (P : intComm.Mod) :
    P.obj.carrier ≅ LSmashStructure.SAlgebra.relSmash (intComm.rightMod hsymmZ Rm) P where
  hom := (toMk P.obj.carrier (fun p => sm (A := intAlg) (1 : ℤ) p) (sm_pt_right _) :
      P.obj.carrier ⟶ (pointedSmash.smash.obj intAlg).obj P.obj.carrier) ≫
    LSmashStructure.SAlgebra.relSmashπ (intComm.rightMod hsymmZ Rm) P
  inv := coequalizer.desc P.obj.act (leftCond P)
  hom_inv_id := hom_ext' fun p =>
    (fn_congr (coequalizer.π_desc _ _) (sm (A := intAlg) (1 : ℤ) p)).trans (P_unit P p)
  inv_hom_id := coequalizer.hom_ext (hom_ext' fun y => by
    obtain ⟨r, p, rfl⟩ := sm_surj y
    have h1 := fn_congr (coequalizer.π_desc P.obj.act (leftCond P)) (sm r p)
    have h2 := π_rel (intComm.rightMod hsymmZ Rm) P (1 : ℤ) r p
    have h3 : fn (intComm.rightMod hsymmZ Rm).ract (sm (1 : ℤ) r) = r :=
      (ract_apply Rm 1 r).trans ((Rm_act r 1).trans (mul_one r))
    rw [h3] at h2
    exact (congrArg (fun q => fn (LSmashStructure.SAlgebra.relSmashπ
      (intComm.rightMod hsymmZ Rm) P) (sm (A := intAlg) (1 : ℤ) q)) h1).trans h2.symm)

/-- `ℤ ∧_ℤ P` as a `ℤ`-module: `P` itself. -/
def leftUnitSmash (P : intComm.Mod) : intComm.SmashMod hsymmZ Rm P where
  toMod := P
  iso := leftUnitIso P
  act_eq := hom_ext' fun x => by
    obtain ⟨r, y, rfl⟩ := sm_surj x
    obtain ⟨s, p, rfl⟩ := sm_surj y
    have h1 := fn_congr (coequalizer.π_desc P.obj.act (leftCond P)) (sm s p)
    have hL : fn ((pointedSmash.smash.obj intComm.carrier.obj).map
        (LSmashStructure.SAlgebra.relSmashπ (intComm.rightMod hsymmZ Rm) P ≫
          (leftUnitIso P).inv)) (sm r (sm s p)) = sm r (fn P.obj.act (sm s p)) := by
      rw [fn_obj_map_sm]
      exact congrArg (sm r) h1
    have hS : fn (pointedSmash.assoc Rm.obj.carrier intComm.carrier.obj P.obj.carrier).hom
        (fn ((pointedSmash.smash.map (pointedSmash.braid intComm.carrier.obj
          Rm.obj.carrier).hom).app P.obj.carrier)
          (fn (pointedSmash.assoc intComm.carrier.obj Rm.obj.carrier P.obj.carrier).inv
            (sm r (sm s p)))) = sm s (sm r p) := by
      rw [fn_assoc_inv_sm, fn_map_app_sm, fn_braid_sm, fn_assoc_sm]
    have hA : fn ((pointedSmash.smash.obj Rm.obj.carrier).map P.obj.act) (sm s (sm r p)) =
        sm s (fn P.obj.act (sm r p)) := fn_obj_map_sm _ _ _ _
    have h2 := fn_congr (coequalizer.π_desc P.obj.act (leftCond P))
      (sm s (fn P.obj.act (sm (A := intComm.carrier.obj) r p)))
    refine (congrArg (fn P.obj.act) hL).trans ?_
    refine Eq.trans ?_ ((congrArg (fun z => fn (leftUnitIso P).inv
      (fn (LSmashStructure.SAlgebra.relSmashπ (intComm.rightMod hsymmZ Rm) P)
        (fn ((pointedSmash.smash.obj Rm.obj.carrier).map P.obj.act) z))) hS).trans
      ((congrArg (fun z => fn (leftUnitIso P).inv
        (fn (LSmashStructure.SAlgebra.relSmashπ (intComm.rightMod hsymmZ Rm) P) z)) hA).trans
        h2)).symm
    rw [← P_assoc, ← P_assoc, _root_.mul_comm]

/-- `ℤ ∧_ℤ ℤ ≅ ℤ` as a `ℤ`-module.
Example: `R ∧_R R ≅ R` for `R = ℤ` (EKMM §III.7, eq. (7.6), p. 69). -/
def intSmashMod : intComm.SmashMod hsymmZ Rm Rm := leftUnitSmash Rm

theorem fn_shuffle_sm (X P Q : Alg) (x : car X) (p : car P) (q : car Q) :
    fn (pointedSmash.shuffle X P Q) (sm (B := (pointedSmash.smash.obj P).obj Q) x (sm p q)) =
      sm (B := (pointedSmash.smash.obj X).obj Q) p (sm x q) := by
  unfold LSmashStructure.shuffle
  erw [fn_comp, fn_comp, fn_assoc_inv_sm, fn_map_app_sm, fn_braid_sm, fn_assoc_sm]

theorem rightCond (P : intComm.Mod) :
    (pointedSmash.smash.map (intComm.rightMod hsymmZ P).ract).app Rm.obj.carrier ≫
        (intComm.rightMod hsymmZ P).ract =
      ((pointedSmash.assoc (intComm.rightMod hsymmZ P).carrier intComm.carrier.obj
        Rm.obj.carrier).hom ≫
        (pointedSmash.smash.obj (intComm.rightMod hsymmZ P).carrier).map Rm.obj.act) ≫
        (intComm.rightMod hsymmZ P).ract :=
  hom_ext' fun x => by
    obtain ⟨y, n, rfl⟩ := sm_surj x
    obtain ⟨p, r, rfl⟩ := sm_surj y
    have hL : fn ((pointedSmash.smash.map (intComm.rightMod hsymmZ P).ract).app Rm.obj.carrier)
        (sm (sm p r) n) = sm (fn P.obj.act (sm (A := intComm.carrier.obj) r p)) n := by
      rw [fn_map_app_sm, ract_apply]
    have hR : fn ((pointedSmash.smash.obj (intComm.rightMod hsymmZ P).carrier).map Rm.obj.act)
        (fn (pointedSmash.assoc (intComm.rightMod hsymmZ P).carrier intComm.carrier.obj
          Rm.obj.carrier).hom (sm (sm p r) n)) = sm p (r * n) := by
      rw [fn_assoc_sm, fn_obj_map_sm, Rm_act]
    refine (congrArg (fn (intComm.rightMod hsymmZ P).ract) hL).trans ?_
    refine Eq.trans ?_ (congrArg (fn (intComm.rightMod hsymmZ P).ract) hR).symm
    rw [ract_apply, ract_apply, ← P_assoc, _root_.mul_comm]

/-- `P ∧_ℤ ℤ ≅ P`, inverse to the right action `P ∧_ℤ ℤ → P`. -/
def rightUnitIso (P : intComm.Mod) :
    P.obj.carrier ≅ LSmashStructure.SAlgebra.relSmash (intComm.rightMod hsymmZ P) Rm where
  hom := (toMk P.obj.carrier (fun p => sm (B := intAlg) p (1 : ℤ)) (sm_pt_left _) :
      P.obj.carrier ⟶ (pointedSmash.smash.obj P.obj.carrier).obj intAlg) ≫
    LSmashStructure.SAlgebra.relSmashπ (intComm.rightMod hsymmZ P) Rm
  inv := coequalizer.desc (intComm.rightMod hsymmZ P).ract (rightCond P)
  hom_inv_id := hom_ext' fun p =>
    (fn_congr (coequalizer.π_desc _ _) (sm (B := intAlg) p (1 : ℤ))).trans
      ((ract_apply P p 1).trans (P_unit P p))
  inv_hom_id := coequalizer.hom_ext (hom_ext' fun y => by
    obtain ⟨p, r, rfl⟩ := sm_surj y
    have h1 := fn_congr (coequalizer.π_desc (intComm.rightMod hsymmZ P).ract (rightCond P))
      (sm p r)
    have h2 := π_rel (intComm.rightMod hsymmZ P) Rm p r (1 : ℤ)
    rw [Rm_act, mul_one] at h2
    exact (congrArg (fun q => fn (LSmashStructure.SAlgebra.relSmashπ
      (intComm.rightMod hsymmZ P) Rm) (sm (B := intAlg) q (1 : ℤ))) h1).trans h2)

theorem rightUnit_inv_apply (P : intComm.Mod) (p : car P.obj.carrier) (n : ℤ) :
    fn (rightUnitIso P).inv (fn (LSmashStructure.SAlgebra.relSmashπ
      (intComm.rightMod hsymmZ P) Rm) (sm (B := intAlg) p n)) =
      fn P.obj.act (sm (A := intComm.carrier.obj) n p) :=
  (fn_congr (coequalizer.π_desc _ (rightCond P)) (sm (B := intAlg) p n)).trans
    (ract_apply P p n)

theorem leftUnit_inv_apply (P : intComm.Mod) (r : ℤ) (p : car P.obj.carrier) :
    fn (leftUnitIso P).inv (fn (LSmashStructure.SAlgebra.relSmashπ
      (intComm.rightMod hsymmZ Rm) P) (sm (A := intAlg) r p)) =
      fn P.obj.act (sm (A := intComm.carrier.obj) r p) :=
  fn_congr (coequalizer.π_desc _ (leftCond P)) (sm (A := intAlg) r p)

/-- `P ∧_ℤ ℤ` as a `ℤ`-module: `P` itself. -/
def rightUnitSmash (P : intComm.Mod) : intComm.SmashMod hsymmZ P Rm where
  toMod := P
  iso := rightUnitIso P
  act_eq := hom_ext' fun x => by
    obtain ⟨r, y, rfl⟩ := sm_surj x
    obtain ⟨p, n, rfl⟩ := sm_surj y
    have hL : fn ((pointedSmash.smash.obj intComm.carrier.obj).map
        (LSmashStructure.SAlgebra.relSmashπ (intComm.rightMod hsymmZ P) Rm ≫
          (rightUnitIso P).inv)) (sm r (sm p n)) =
        sm r (fn P.obj.act (sm (A := intComm.carrier.obj) n p)) := by
      rw [fn_obj_map_sm]
      exact congrArg (sm r) (rightUnit_inv_apply P p n)
    have hS := fn_shuffle_sm intComm.carrier.obj P.obj.carrier Rm.obj.carrier r p n
    have hA : fn ((pointedSmash.smash.obj P.obj.carrier).map Rm.obj.act)
        (sm (B := (pointedSmash.smash.obj intComm.carrier.obj).obj Rm.obj.carrier) p (sm r n)) =
        sm (B := intAlg) p (r * n) := by
      rw [fn_obj_map_sm, Rm_act]
    refine (congrArg (fn P.obj.act) hL).trans ?_
    refine Eq.trans ?_ ((congrArg (fun z => fn (rightUnitIso P).inv
      (fn (LSmashStructure.SAlgebra.relSmashπ (intComm.rightMod hsymmZ P) Rm)
        (fn ((pointedSmash.smash.obj P.obj.carrier).map Rm.obj.act) z))) hS).trans
      ((congrArg (fun z => fn (rightUnitIso P).inv
        (fn (LSmashStructure.SAlgebra.relSmashπ (intComm.rightMod hsymmZ P) Rm) z)) hA).trans
        (rightUnit_inv_apply P p (r * n)))).symm
    rw [P_assoc]

/-- `F_ℤ(ℤ, ℤ) ∧_ℤ ℤ ≅ F_ℤ(ℤ, ℤ)` as a `ℤ`-module. -/
def intDualSmashMod : intComm.SmashMod hsymmZ intFunctionMod.toMod Rm :=
  rightUnitSmash intFunctionMod.toMod

theorem nu_eval (f : car FZ) (n k : ℤ) :
    toInt (fn εZ (sm (fn intFunctionMod.toMod.obj.act (sm (A := intComm.carrier.obj) n f)) k)) =
      toInt (fn εZ (sm f k)) * n := by
  rw [_root_.mul_comm]
  exact actZ_apply n f k

theorem rhs_chain (f : car FZ) (n k : ℤ) :
    fn ((pointedSmash.smash.map εZ).app Rm.obj.carrier)
      (fn (pointedSmash.assoc FZ Rm.obj.carrier Rm.obj.carrier).inv
        (fn ((pointedSmash.smash.obj FZ).map
            (pointedSmash.braid Rm.obj.carrier Rm.obj.carrier).hom)
          (fn (pointedSmash.assoc FZ Rm.obj.carrier Rm.obj.carrier).hom
            (sm (A := (pointedSmash.smash.obj FZ).obj Rm.obj.carrier) (B := Rm.obj.carrier)
              (sm (A := FZ) (B := Rm.obj.carrier) f n) k)))) =
      sm (A := Rm.obj.carrier) (B := Rm.obj.carrier) (fn εZ (sm f k)) n := by
  rw [fn_assoc_sm, fn_obj_map_sm, fn_braid_sm, fn_assoc_inv_sm, fn_map_app_sm]

/-- The natural map `ν : F_ℤ(ℤ, ℤ) ∧_ℤ ℤ → F_ℤ(ℤ, ℤ ∧_ℤ ℤ)` of EKMM (7.6) at `R = K = M = N = ℤ`:
under `F ∧_ℤ ℤ ≅ F` and `ℤ ∧_ℤ ℤ ≅ ℤ` it is the identity, `ν(f ∧ n)(k) = f(k) n = (n f)(k)`.
Example: EKMM §III.7, eq. (7.6) (p. 69), at `K = M = N = R`. -/
def intNuMap : intComm.NuMap hsymmZ intFunctionMod intDualSmashMod intSmashMod intFunctionMod where
  hom := 𝟙 _
  hom_eval := hom_ext' fun x => by
    obtain ⟨y, k, rfl⟩ := sm_surj x
    obtain ⟨f, n, rfl⟩ := sm_surj y
    show fn εZ (fn ((pointedSmash.smash.map
        (LSmashStructure.SAlgebra.relSmashπ (intComm.rightMod hsymmZ intFunctionMod.toMod) Rm ≫
          (rightUnitIso intFunctionMod.toMod).inv ≫ _)).app Rm.obj.carrier) (sm (sm f n) k)) =
      fn (leftUnitIso Rm).inv (fn (LSmashStructure.SAlgebra.relSmashπ (intComm.rightMod hsymmZ Rm)
        Rm) (fn ((pointedSmash.smash.map εZ).app Rm.obj.carrier)
          (fn (pointedSmash.assoc FZ Rm.obj.carrier Rm.obj.carrier).inv
            (fn ((pointedSmash.smash.obj FZ).map
                (pointedSmash.braid Rm.obj.carrier Rm.obj.carrier).hom)
              (fn (pointedSmash.assoc FZ Rm.obj.carrier Rm.obj.carrier).hom (sm (sm f n) k))))))
    rw [fn_map_app_sm, fn_assoc_sm, fn_obj_map_sm, fn_braid_sm, fn_assoc_inv_sm, fn_map_app_sm,
      leftUnit_inv_apply, Rm_act]
    exact (congrArg (fun z => fn εZ (sm z k)) (rightUnit_inv_apply intFunctionMod.toMod f n)).trans
      (nu_eval f n k)

/-- The specialisation `ν : D_ℤ ℤ ∧_ℤ ℤ → F_ℤ(ℤ, ℤ)` of EKMM (7.7) at `M = R = ℤ`: the identity
under `D_ℤ ℤ ∧_ℤ ℤ ≅ D_ℤ ℤ = F_ℤ(ℤ, ℤ)`, `ν(f ∧ x)(y) = f(y) x`.
Example: EKMM §III.7, eq. (7.7) (p. 69), at `M = R`. -/
def intDualNu : intComm.DualNu hsymmZ (M := Rm) intFunctionMod intDualSmashMod intFunctionMod where
  hom := 𝟙 _
  hom_eval := hom_ext' fun x => by
    obtain ⟨y, k, rfl⟩ := sm_surj (A := (pointedSmash.smash.obj FZ).obj Rm.obj.carrier)
      (B := Rm.obj.carrier) x
    obtain ⟨f, n, rfl⟩ := sm_surj (A := FZ) (B := Rm.obj.carrier) y
    refine Eq.trans (b := fn εZ (sm (fn intFunctionMod.toMod.obj.act
      (sm (A := intComm.carrier.obj) n f)) k)) ?_ (Eq.trans
        (b := fn Rm.obj.act (sm (A := intComm.carrier.obj) (B := Rm.obj.carrier)
          (fn εZ (sm f k)) n)) ?_ ?_)
    · exact congrArg (fn εZ) ((fn_map_app_sm _ Rm.obj.carrier (sm f n) k).trans
        (congrArg (fun z => sm z k) (rightUnit_inv_apply intFunctionMod.toMod f n)))
    · exact (nu_eval f n k).trans (Rm_act _ n).symm
    · exact congrArg (fn Rm.obj.act) (rhs_chain f n k).symm

theorem mul_lin (x : car intAlg) (s k : ℤ) :
    fn intMul (sm (A := intAlg) x (s * k)) = s * fn intMul (sm (A := intAlg) x k) := by
  rw [fn_intMul_sm, fn_intMul_sm]
  ring

/-- `η : ℤ → F_ℤ(ℤ, ℤ)`, `r ↦ (k ↦ r k)`, as a based map. -/
def etaFun : intAlg ⟶ FZ := Classical.choose (E_lift intMul mul_lin)

theorem etaFun_spec (r k : ℤ) :
    toInt (fn εZ (sm (fn etaFun r) k)) = r * k :=
  (Classical.choose_spec (E_lift intMul mul_lin) r k).trans (fn_intMul_sm r k)

/-- `η : ℤ → F_ℤ(ℤ, ℤ)` as a map of `ℤ`-modules. -/
def intEta : pointedSmash.selfRModule intComm.toSAlgebra ⟶ intFunctionMod.toMod :=
  ObjectProperty.homMk ⟨etaFun, FZ_hom_ext fun x k => by
    obtain ⟨r, s, rfl⟩ := sm_surj (A := intComm.carrier.obj) (B := intComm.carrier.obj) x
    show fn εZ (sm (fn actZ (fn ((pointedSmash.smash.obj intComm.carrier.obj).map etaFun)
        (sm r s))) k) = fn εZ (sm (fn etaFun (fn intComm.mul (sm r s))) k)
    rw [fn_obj_map_sm, mul_sm]
    refine (actZ_apply r (fn etaFun s) k).trans ?_
    refine Eq.trans ?_ (etaFun_spec (r * s) k).symm
    rw [etaFun_spec, _root_.mul_assoc]⟩

/-- The levels are indiscrete, so every map of `𝕃`-spectra is a weak equivalence. -/
theorem isWeakEquivalence {M N : Alg} (f : M ⟶ N) : Spectrum.IsWeakEquivalence f.f := by
  have hsub : ∀ (P : Alg) (V : univR0) (k : ℕ) (x : P.A.obj.space V),
      Subsingleton (HomotopyGroup (Fin k) (P.A.obj.space V) x) := fun P V k x =>
    ⟨fun a b => by
      induction a using Quotient.inductionOn' with
      | h p =>
        induction b using Quotient.inductionOn' with
        | h q =>
          exact Quotient.sound' ⟨{
            toFun := fun z => if z.1 = 1 then q z.2 else p z.2
            continuous_toFun := continuous_into P V _
            map_zero_left := fun y => if_neg zero_ne_one
            map_one_left := fun y => if_pos rfl
            prop' := fun t y hy => by
              change (if _ then _ else _) = _
              split_ifs with h
              · exact (q.2 y hy).trans (p.2 y hy).symm
              · rfl }⟩⟩
  intro V k x
  exact ⟨fun a b _ => (hsub M V k x).elim a b,
    fun b => ⟨Quotient.mk'' ⟨.const _ x, fun _ _ => rfl⟩, (hsub N V k _).elim _ b⟩⟩

/-- A based set with one point. -/
class IsPoint (A : Alg) : Prop where
  /-- There is at most one point. -/
  subsingleton : Subsingleton (car A)

instance (A : Alg) [h : IsPoint A] : Subsingleton (car A) := h.subsingleton

instance {A B : Alg} [IsPoint B] : Subsingleton (A ⟶ B) :=
  ⟨fun _ _ => hom_ext' fun _ => Subsingleton.elim _ _⟩

/-- Maps to a based set with one point agree. -/
theorem IsPoint.hom_eq {A B : Alg} (h : IsPoint B) (f g : A ⟶ B) : f = g := Subsingleton.elim f g

/-- The map to a based set with one point, or from it. -/
def constHom (A B : Alg) : A ⟶ B :=
  toMk A (fun _ => ()) rfl ≫ ofMk B (fun _ => pt B) rfl

/-- Based sets with one point are isomorphic. -/
def pointIso (A B : Alg) [IsPoint A] [IsPoint B] : A ≅ B :=
  ⟨constHom A B, constHom B A, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

instance (A B : Alg) [IsPoint B] : IsPoint ((pointedSmash.smash.obj A).obj B) :=
  ⟨⟨fun x y => by
    obtain ⟨a, b, rfl⟩ := sm_surj x
    obtain ⟨a', b', rfl⟩ := sm_surj y
    rw [Subsingleton.elim b (pt B), Subsingleton.elim b' (pt B), sm_pt_right, sm_pt_right]⟩⟩

theorem isPoint_smash_left (A B : Alg) [IsPoint A] :
    IsPoint ((pointedSmash.smash.obj A).obj B) :=
  ⟨⟨fun x y => by
    obtain ⟨a, b, rfl⟩ := sm_surj x
    obtain ⟨a', b', rfl⟩ := sm_surj y
    rw [Subsingleton.elim a (pt A), Subsingleton.elim a' (pt A), sm_pt_left, sm_pt_left]⟩⟩

/-- The zero `ℤ`-module. -/
def zeroMod : intComm.Mod :=
  ⟨⟨mkAlg PUnit PUnit.unit, toMk _ (fun _ => PUnit.unit) rfl,
      hom_ext' fun _ => rfl, hom_ext' fun _ => rfl⟩, isSModule _⟩

instance : IsPoint zeroMod.obj.carrier := ⟨inferInstanceAs (Subsingleton PUnit)⟩

instance (P : intComm.Mod) : IsPoint (intComm.functionSModule zeroMod P) := by
  have hf : IsPoint ((pointedSmash.function.obj (op zeroMod.obj.carrier)).obj P.obj.carrier) :=
    ⟨⟨fun φ ψ => Subtype.ext (funext fun n => by
      obtain rfl : n = pt zeroMod.obj.carrier := Subsingleton.elim _ _
      exact φ.2.trans ψ.2.symm)⟩⟩
  have hm : Mono (intComm.functionEqι zeroMod P) := equalizer.ι_mono
  have : IsPoint (intComm.functionEq zeroMod P) :=
    ⟨(fn_injective_of_mono (intComm.functionEqι zeroMod P)).subsingleton⟩
  exact inferInstanceAs (IsPoint ((pointedSmash.smash.obj pointedSmash.sphere).obj _))

/-- `F_ℤ(0, P)` as a `ℤ`-module. -/
def zeroFunctionMod (P : intComm.Mod) : intComm.FunctionMod zeroMod P where
  act := constHom _ _
  act_assoc := Subsingleton.elim _ _
  act_unit := Subsingleton.elim _ _
  act_eval := hom_ext' fun x => by
    obtain ⟨y, k, rfl⟩ := sm_surj x
    rw [Subsingleton.elim k (pt _), sm_pt_right]
    exact (fn_base _).trans (fn_base _).symm
  isSModule := isSModule _

/-- The zero module smashed with the zero module, as a module. -/
def zeroSmash (M N : intComm.Mod) [IsPoint M.obj.carrier] [IsPoint N.obj.carrier] :
    intComm.SmashMod hsymmZ M N :=
  have : IsPoint (LSmashStructure.SAlgebra.relSmash (intComm.rightMod hsymmZ M) N) := by
    have h : ∀ x : car (LSmashStructure.SAlgebra.relSmash (intComm.rightMod hsymmZ M) N),
        fn (constHom _ (LSmashStructure.SAlgebra.relSmash (intComm.rightMod hsymmZ M) N)) x = x :=
      fun x => fn_congr (coequalizer.hom_ext (f := _) (g := _) (hom_ext' fun y => by
        obtain ⟨a, b, rfl⟩ := sm_surj (A := M.obj.carrier) (B := N.obj.carrier) y
        rw [Subsingleton.elim b (pt _), sm_pt_right]
        exact (fn_base _).trans (fn_base _).symm) : constHom _ _ = 𝟙 _) x
    exact ⟨⟨fun x y => (h x).symm.trans (h y)⟩⟩
  { toMod := zeroMod
    iso := pointIso _ _
    act_eq := Subsingleton.elim _ _ }

/-- The map from the zero module. -/
def zeroModMap (M : intComm.Mod) : zeroMod ⟶ M :=
  ObjectProperty.homMk ⟨constHom _ _, hom_ext' fun x => by
    obtain ⟨r, z, rfl⟩ := sm_surj x
    rw [Subsingleton.elim z (pt _), sm_pt_right]
    exact (fn_base _).trans (fn_base _).symm⟩

/-- The cell approximation `0 → ℤ`: a weak equivalence, the levels being indiscrete. -/
def intCellApprox : LSmashStructure.SAlgebra.CellApprox intComm.toSAlgebra Rm where
  obj := zeroMod
  isCell := CellModuleSanity.isCellRModule_of_isInitial _
    (IsInitial.ofUniqueHom zeroModMap fun _ m => ObjectProperty.hom_ext _
      (LSmashStructure.ModuleSpectrum.Hom.ext (hom_ext' fun x => by
        rw [Subsingleton.elim x (pt _), fn_base, fn_base])))
  hom := zeroModMap Rm
  weq := isWeakEquivalence _

/-- The strong duality data of `ℤ` through the cell approximation `0 → ℤ`. -/
def intStronglyDualizable : intComm.StronglyDualizable hsymmZ Rm intCellApprox :=
  haveI : IsPoint intCellApprox.obj.obj.carrier := inferInstanceAs (IsPoint zeroMod.obj.carrier)
  { dualMod := zeroFunctionMod _
    endMod := zeroFunctionMod _
    left := zeroSmash zeroMod (zeroFunctionMod _).toMod
    right := zeroSmash (zeroFunctionMod _).toMod zeroMod
    twist := Iso.refl _
    twist_eq := Subsingleton.elim (α := _ ⟶ zeroMod.obj.carrier) _ _
    nu :=
      { hom := ObjectProperty.homMk ⟨constHom _ _, IsPoint.hom_eq
          (inferInstanceAs (IsPoint (intComm.functionSModule zeroMod zeroMod))) _ _⟩
        hom_eval := Subsingleton.elim _ _ }
    eta := ObjectProperty.homMk ⟨constHom _ _, IsPoint.hom_eq
      (inferInstanceAs (IsPoint (intComm.functionSModule zeroMod zeroMod))) _ _⟩
    eta_eval := Subsingleton.elim _ _
    coev := (LSmashStructure.SAlgebra.Mod.weakEquivalences intComm.toSAlgebra).Q.map
      (ObjectProperty.homMk ⟨constHom _ _, Subsingleton.elim (α := _ ⟶ zeroMod.obj.carrier) _ _⟩)
    comm := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext
        (IsPoint.hom_eq (inferInstanceAs (IsPoint (intComm.functionSModule zeroMod zeroMod)))
          _ _))) }

end HT.Witnesses.AlgebraicTopology.Spectrum.SModule.Duality
