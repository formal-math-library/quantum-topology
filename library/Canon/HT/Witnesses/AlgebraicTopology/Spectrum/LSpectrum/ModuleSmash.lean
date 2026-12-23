import Canon.AlgebraicTopology.Spectrum.LSpectrum.ModuleSmash
import Mathlib.Analysis.InnerProductSpace.PiL2

open CategoryTheory CoordinateFree Opposite

open scoped Classical

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.ModuleSmash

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

theorem smMap_eq_left_right {M M' N N' : Alg} (f : M ⟶ M') (g : N ⟶ N') :
    smMap f g = smMap f (𝟙 N) ≫ smMap (𝟙 M') g := by
  rw [← smMap_comp, Category.comp_id, Category.id_comp]

theorem smMap_eq_right_left {M M' N N' : Alg} (f : M ⟶ M') (g : N ⟶ N') :
    smMap f g = smMap (𝟙 M) g ≫ smMap f (𝟙 N') := by
  rw [← smMap_comp, Category.comp_id, Category.id_comp]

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

theorem powerSucc_nat (j : ℕ) {M N : Alg} (f : M ⟶ N) :
    (power (j + 2)).map f ≫ (powerSucc j N).hom =
      (powerSucc j M).hom ≫ smMap ((power (j + 1)).map f) f := hom_ext' fun x => by
  rcases x with _ | v
  · rfl
  · change succFun j N (allSome fun i => fo f (v i)) =
      pair (ofCar (M := pwObj (j + 1) N) (allSome fun i : Fin (j + 1) => fo f (v i.castSucc)))
        (fo f (v (Fin.last (j + 1))))
    rcases allSome_cases (fun i => fo f (v i)) with ⟨u, hu⟩ | ⟨i, hi⟩
    · have hu' : ∀ i, fo f (v i) = some (u i) := fun i => congrFun hu i
      rw [hu, hu' (Fin.last (j + 1)),
        show (fun i : Fin (j + 1) => fo f (v i.castSucc)) = fun i => some (u i.castSucc) from
          funext fun i => hu' _, allSome_some, allSome_some]
      have h := ofCar_mk_some (Z := Fin (j + 1) → Pt N) fun i => u i.castSucc
      exact (congrArg (fun a => pair a (some (u (Fin.last (j + 1))))) h).symm
    · rw [allSome_eq_none (fun i => fo f (v i)) i hi]
      induction i using Fin.lastCases with
      | last =>
        rw [show fo f (v (Fin.last (j + 1))) = none from hi]
        exact (pair_none_right _).symm
      | cast k =>
        rw [allSome_eq_none (fun i : Fin (j + 1) => fo f (v i.castSucc)) k hi]
        exact (congrArg (fun a => pair a (fo f (v (Fin.last (j + 1)))))
          (ofCar_pt (pwObj (j + 1) N))).symm

@[simp] theorem fo_mk_some {Z Z' : Type} (F : mkAlg (Option Z) none ⟶ mkAlg (Option Z') none)
    (p : Z) (h) : fo F ⟨some p, h⟩ =
      (fn F (some p)).map fun q => ⟨some q, Option.some_ne_none _⟩ := by
  rw [fo_eq]
  cases fn F (some p) <;> simp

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
    refine (powerSucc_nat _ _).trans (whisker_eq _ ?_)
    first
      | exact smMap_eq_left_right _ _
      | exact smMap_eq_right_left _ _
      | rfl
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

/-- `ℤ` as a left module over itself: `ν = φ`. -/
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

/-- `ℤ` as a right module over itself: `μ = φ : ℤ ∧ ℤ → ℤ`, `(a, b) ↦ ab` (EKMM XIII, Def. 2.1,
with `M = R = ℤ`). The unit law is `a · 1 = a`. -/
def intRightModule : pointedSmash.RightModuleSpectrum intUnit intMul where
  carrier := intAlg
  act := intMul
  act_assoc := by
    rw [show (pointedSmash.smash.map intMul).app intAlg ≫ intMul =
        (pointedSmash.assoc intAlg intAlg intAlg).hom ≫
          (pointedSmash.smash.obj intAlg).map intMul ≫ intMul from intModule.act_assoc,
      Iso.inv_hom_id_assoc]
  act_unit := hom_ext' fun x => by
    rcases x with _ | ⟨a, s⟩
    · rfl
    · change (pair (fo (𝟙 intAlg) a) (fo intUnit s)).elim 0 (fun p => p.1.1 * p.2.1) = a.1
      rw [fo_id, fo_eq]
      obtain ⟨_ | ⟨⟩, hs⟩ := s
      · exact (hs rfl).elim
      · change (pair (some a) (ofCar (M := intAlg) 1)).elim 0 (fun p => p.1.1 * p.2.1) = a.1
        rw [show ofCar (M := intAlg) 1 = some ⟨1, one_ne_zero⟩ from dif_neg one_ne_zero]
        exact mul_one _

/-- `ℤ` as a left module under itself: the left module `ℤ` with `η_ℤ = 1 : ℤ → ℤ` (EKMM XIII,
Def. 2.3, `R` under `R`). -/
def intUnder : pointedSmash.ModuleUnder intUnit intMul where
  toModuleSpectrum := intModule
  unit := 𝟙 intAlg
  unit_act := by
    change intMul ≫ 𝟙 intAlg = smMap (𝟙 intAlg) (𝟙 intAlg) ≫ intMul
    rw [smMap_id, Category.comp_id]
    exact (Category.id_comp intMul).symm

/-- `ℤ` as a right module under itself: the right module `ℤ` with `η_ℤ = 1 : ℤ → ℤ` (EKMM XIII,
Def. 2.3, `R` under `R`). -/
def intRightUnder : pointedSmash.RightModuleUnder intUnit intMul where
  toRightModuleSpectrum := intRightModule
  unit := 𝟙 intAlg
  unit_act := by
    change intMul ≫ 𝟙 intAlg = smMap (𝟙 intAlg) (𝟙 intAlg) ≫ intMul
    rw [smMap_id, Category.comp_id]
    exact (Category.id_comp intMul).symm

end HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.ModuleSmash
