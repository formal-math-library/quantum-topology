import Canon.AlgebraicTopology.Spectrum.SModule.ModelStructure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Localization.Predicate


noncomputable section

namespace NonCommELocalProbe

open CategoryTheory CategoryTheory.Limits CoordinateFree Opposite

open scoped Classical


abbrev R0 : Type := EuclideanSpace ℝ (Fin 0)

abbrev univR0 : IndexingSet R0 := IndexingSet.univ

instance : Subsingleton R0 := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

theorem submodule_R0_eq (A B : Submodule ℝ R0) : A = B := by
  rw [(Submodule.eq_bot_of_subsingleton : A = ⊥), (Submodule.eq_bot_of_subsingleton : B = ⊥)]

instance : Subsingleton univR0 := ⟨fun V W => Subtype.ext (submodule_R0_eq _ _)⟩

instance (V W : univR0) : DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

instance (V W : univR0) : Subsingleton ↥(W.1 ⊓ V.1ᗮ) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim (a : R0) b)⟩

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

def V0 : univR0 := ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ R0) from inferInstance⟩

theorem specHom_ext {X Y : Spectrum.{0, 0} univR0} {f g : X ⟶ Y}
    (h : ∀ V x, f.hom.map V x = g.hom.map V x) : f = g :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext (h V)))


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

def indSpec (X : Spectrum.{0, 0} univR0) : Spectrum.{0, 0} univR0 :=
  ⟨indPre X.obj, isSpectrum_R0 _⟩

def indMap {X Y : Spectrum.{0, 0} univR0} (f : X ⟶ Y) : indSpec X ⟶ indSpec Y :=
  ObjectProperty.homMk
    { map := fun V => ⟨f.hom.map V, continuous_top⟩
      map_base := f.hom.map_base
      map_structureMap := fun V W h p => f.hom.map_structureMap V W h p }

def indUnit (X : Spectrum.{0, 0} univR0) : X ⟶ indSpec X :=
  ObjectProperty.homMk
    { map := fun V => ⟨id, continuous_top⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }

def indJoin (X : Spectrum.{0, 0} univR0) : indSpec (indSpec X) ⟶ indSpec X :=
  ObjectProperty.homMk
    { map := fun V => ⟨id, continuous_top⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }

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

abbrev Alg : Type 1 := indMonad.Algebra

abbrev car (M : Alg) : Type := M.A.obj.space V0

abbrev pt (M : Alg) : car M := M.A.obj.base V0

def fn {M N : Alg} (f : M ⟶ N) : car M → car N := f.f.hom.map V0

@[simp] theorem fn_id (M : Alg) (x : car M) : fn (𝟙 M) x = x := rfl

@[simp] theorem fn_comp {M N P : Alg} (f : M ⟶ N) (g : N ⟶ P) (x : car M) :
    fn (f ≫ g) x = fn g (fn f x) := rfl

@[simp] theorem fn_base {M N : Alg} (f : M ⟶ N) : fn f (pt M) = pt N := f.f.hom.map_base V0

theorem a_apply (M : Alg) (V : univR0) (x : M.A.obj.space V) : M.a.hom.map V x = x :=
  congrArg (fun f : M.A ⟶ M.A => f.hom.map V x) M.unit

theorem continuous_into (M : Alg) (V : univR0) {Y : Type} {t : TopologicalSpace Y}
    (g : Y → M.A.obj.space V) : Continuous g := by
  have hg : @Continuous Y (M.A.obj.space V) _ ⊤ g := continuous_top
  have : Continuous fun y => M.a.hom.map V (g y) := (M.a.hom.map V).continuous.comp hg
  simpa only [a_apply] using this

theorem hom_ext' {M N : Alg} {f g : M ⟶ N} (h : ∀ x, fn f x = fn g x) : f = g := by
  refine Monad.Algebra.Hom.ext (specHom_ext fun V x => ?_)
  obtain rfl : V = V0 := Subsingleton.elim _ _
  exact h x

def tr (M : Alg) (V : univR0) (x : M.A.obj.space V) : car M :=
  cast (congrArg M.A.obj.space (Subsingleton.elim V V0)) x

def tr' (M : Alg) (V : univR0) (x : car M) : M.A.obj.space V :=
  cast (congrArg M.A.obj.space (Subsingleton.elim V0 V)) x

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

abbrev mkAlg (Z : Type) (z : Z) : Alg where
  A := ⟨cPre Z z, isSpectrum_R0 _⟩
  a := ObjectProperty.homMk
    { map := fun _ => @ContinuousMap.mk Z Z ⊤ ⊤ id continuous_top
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }
  unit := specHom_ext fun _ _ => rfl
  assoc := specHom_ext fun _ _ => rfl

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

def isoMk {Z Z' : Type} {z : Z} {z' : Z'} (e : Z ≃ Z') (he : e z = z') :
    mkAlg Z z ≅ mkAlg Z' z' where
  hom := toMk _ e he
  inv := toMk _ e.symm (by subst he; exact e.symm_apply_apply z)
  hom_inv_id := hom_ext' fun x => e.symm_apply_apply x
  inv_hom_id := hom_ext' fun x => e.apply_symm_apply x


abbrev Pt (M : Alg) : Type := {m : car M // m ≠ pt M}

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

def toCar {M : Alg} : Option (Pt M) → car M
  | none => pt M
  | some m => m.1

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

def pair {α β : Type} (a : Option α) (b : Option β) : Option (α × β) :=
  a.bind fun a => b.map fun b => (a, b)

@[simp] theorem pair_none_left {α β : Type} (b : Option β) : pair (none : Option α) b = none :=
  rfl
@[simp] theorem pair_none_right {α β : Type} (a : Option α) : pair a (none : Option β) = none := by
  cases a <;> rfl
@[simp] theorem pair_some {α β : Type} (a : α) (b : β) : pair (some a) (some b) = some (a, b) :=
  rfl


abbrev smObj (M N : Alg) : Alg := mkAlg (Option (Pt M × Pt N)) none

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


def assocFun (M N P : Alg) : Option (Pt (smObj M N) × Pt P) → Option (Pt M × Pt (smObj N P))
  | none => none
  | some (⟨none, h⟩, _) => (h rfl).elim
  | some (⟨some (a, b), _⟩, c) => some (a, ⟨some (b, c), Option.some_ne_none _⟩)

def assocInv (M N P : Alg) : Option (Pt M × Pt (smObj N P)) → Option (Pt (smObj M N) × Pt P)
  | none => none
  | some (_, ⟨none, h⟩) => (h rfl).elim
  | some (a, ⟨some (b, c), _⟩) => some (⟨some (a, b), Option.some_ne_none _⟩, c)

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

def assocIso (M N P : Alg) : smObj (smObj M N) P ≅ smObj M (smObj N P) :=
  isoMk (assocEquiv M N P) rfl

@[simp] theorem fn_assocIso (M N P : Alg) (x) : fn (assocIso M N P).hom x = assocFun M N P x :=
  rfl

def braidIso (M N : Alg) : smObj M N ≅ smObj N M :=
  isoMk (Equiv.optionCongr (Equiv.prodComm _ _)) rfl

@[simp] theorem fn_braidIso (M N : Alg) (x) :
    fn (braidIso M N).hom x = x.map Prod.swap := rfl

abbrev sphere : Alg := mkAlg (Option Unit) none

def unitMapApp (M : Alg) : smObj sphere M ⟶ M :=
  ofMk M (fun x => toCar (x.map Prod.snd)) rfl

@[simp] theorem fn_unitMapApp (M : Alg) (x) : fn (unitMapApp M) x = toCar (x.map Prod.snd) := rfl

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


abbrev fnObj (N P : Alg) : Alg :=
  mkAlg {φ : car N → car P // φ (pt N) = pt P} ⟨fun _ => pt P, rfl⟩

def fnMap {N N' P P' : Alg} (f : N' ⟶ N) (g : P ⟶ P') : fnObj N P ⟶ fnObj N' P' :=
  toMk _ (fun φ => ⟨fun n => fn g (φ.1 (fn f n)), by
      show fn g (φ.1 (fn f (pt N'))) = pt P'
      rw [fn_base, φ.2, fn_base]⟩)
    (Subtype.ext (funext fun _ => fn_base g))

@[simp] theorem fn_fnMap_apply {N N' P P' : Alg} (f : N' ⟶ N) (g : P ⟶ P') (φ) (n : car N') :
    (fn (fnMap f g) φ).1 n = fn g (φ.1 (fn f n)) := rfl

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

def adjUnitApp (N M : Alg) : M ⟶ fnObj N (smObj M N) :=
  toMk M (fun m => ⟨fun n => pair (ofCar m) (ofCar n), by
      show pair (ofCar m) (ofCar (pt N)) = none
      rw [ofCar_pt, pair_none_right]⟩)
    (Subtype.ext (funext fun n => by
      show pair (ofCar (pt M)) (ofCar n) = none
      rw [ofCar_pt, pair_none_left]))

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


abbrev pwObj (j : ℕ) (M : Alg) : Alg := mkAlg (Option (Fin j → Pt M)) none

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

def pwMap (j : ℕ) {M N : Alg} (f : M ⟶ N) : pwObj j M ⟶ pwObj j N :=
  toMk _ (fun x => x.bind fun v => allSome fun i => fo f (v i)) rfl

@[simp] theorem fn_pwMap (j : ℕ) {M N : Alg} (f : M ⟶ N) (x) :
    fn (pwMap j f) x = x.bind fun v => allSome fun i => fo f (v i) := rfl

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

def finZeroEquiv (α : Type) : (Fin 0 → α) ≃ Unit where
  toFun _ := ()
  invFun _ := fun i => i.elim0
  left_inv _ := funext fun i => i.elim0
  right_inv _ := rfl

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

def powerOneHom (M : Alg) : pwObj 1 M ⟶ M := ofMk M (fun x => toCar (x.map fun v => v 0)) rfl

def powerOneInv (M : Alg) : M ⟶ pwObj 1 M :=
  toMk M (fun m => (ofCar m).map fun a _ => a) (by rw [ofCar_pt]; rfl)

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

def succFun (j : ℕ) (M : Alg) : Option (Fin (j + 2) → Pt M) →
    Option (Pt (pwObj (j + 1) M) × Pt M) :=
  Option.map fun v => (⟨some (Fin.init v), Option.some_ne_none _⟩, v (Fin.last _))

def succInv (j : ℕ) (M : Alg) : Option (Pt (pwObj (j + 1) M) × Pt M) →
    Option (Fin (j + 2) → Pt M)
  | none => none
  | some (⟨none, h⟩, _) => (h rfl).elim
  | some (⟨some w, _⟩, m) => some (Fin.snoc (α := fun _ => Pt M) w m)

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

def unitMapInv (M : Alg) : M ⟶ smObj sphere M :=
  toMk M (fun m => (ofCar m).map fun a => (⟨some (), Option.some_ne_none _⟩, a))
    (by rw [ofCar_pt]; rfl)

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

theorem smMap_left_right {M M' N N' : Alg} (f : M ⟶ M') (g : N ⟶ N') :
    smMap f g = smMap f (𝟙 N) ≫ smMap (𝟙 M') g := by
  rw [← smMap_comp, Category.comp_id, Category.id_comp]

theorem smMap_right_left {M M' N N' : Alg} (f : M ⟶ M') (g : N ⟶ N') :
    smMap f g = smMap (𝟙 M) g ≫ smMap f (𝟙 N') := by
  rw [← smMap_comp, Category.comp_id, Category.id_comp]

theorem powerSucc_naturality' (j : ℕ) {M N : Alg} (f : M ⟶ N) :
    pwMap (j + 2) f ≫ (powerSucc j N).hom =
      (powerSucc j M).hom ≫ smMap (pwMap (j + 1) f) f :=
  hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · have key : ∀ x : Option (Fin (j + 1) → Pt N), ofCar (M := pwObj (j + 1) N) x =
          x.map (fun w => (⟨some w, Option.some_ne_none _⟩ : Pt (pwObj (j + 1) N))) := by
        rintro (_ | w)
        · exact ofCar_mk_none
        · exact ofCar_mk_some w
      change succFun j N (allSome fun i => fo f (v i)) =
        pair (ofCar (M := pwObj (j + 1) N) (allSome fun i : Fin (j + 1) => fo f (v i.castSucc)))
          (fo f (v (Fin.last (j + 1))))
      rw [key]
      rcases allSome_cases (fun i => fo f (v i)) with ⟨u, hu⟩ | ⟨i, hi⟩
      · have hu' : ∀ i, fo f (v i) = some (u i) := fun i => congrFun hu i
        simp only [hu', allSome_some, Option.map_some, pair_some]
        rfl
      · rw [allSome_eq_none (fun i => fo f (v i)) i hi]
        change (none : Option (Pt (pwObj (j + 1) N) × Pt N)) = _
        induction i using Fin.lastCases with
        | last => rw [show fo f (v (Fin.last (j + 1))) = none from hi, pair_none_right]
        | cast i =>
          rw [allSome_eq_none (fun i : Fin (j + 1) => fo f (v i.castSucc)) i hi,
            Option.map_none, pair_none_left]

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
    refine (powerSucc_naturality' j f).trans (whisker_eq _ ?_)
    first
      | exact smMap_left_right (pwMap (j + 1) f) f
      | exact smMap_right_left (pwMap (j + 1) f) f
  powerAct_castSucc := powerAct_castSucc'
  powerAct_swap_zero := powerAct_swap_zero'
  powerAct_swap_succ := powerAct_swap_succ'

theorem isSModule (M : Alg) : pointedSmash.IsSModule M := isIso_unitMapApp M


def coeqRel {X Y : Alg} (f g : X ⟶ Y) (y y' : car Y) : Prop := ∃ x, fn f x = y ∧ fn g x = y'

abbrev coeqObj {X Y : Alg} (f g : X ⟶ Y) : Alg := mkAlg (Quot (coeqRel f g)) (Quot.mk _ (pt Y))

def coeqCofork {X Y : Alg} (f g : X ⟶ Y) : Cofork f g :=
  Cofork.ofπ (toMk Y (Quot.mk (coeqRel f g)) rfl)
    (hom_ext' fun x => Quot.sound ⟨x, rfl, rfl⟩)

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

theorem fn_congr {M N : Alg} {f g : M ⟶ N} (h : f = g) (x : car M) : fn f x = fn g x := by
  rw [h]

theorem hom_ext_sm {A B C : Alg} {f g : (pointedSmash.smash.obj A).obj B ⟶ C}
    (h : ∀ a b, fn f (sm a b) = fn g (sm a b)) : f = g :=
  hom_ext' fun x => by
    obtain ⟨a, b, rfl⟩ := sm_surj x
    exact h a b

theorem sphere_cases (a : car pointedSmash.sphere) : a = pt pointedSmash.sphere ∨ a = some () := by
  rcases a with _ | ⟨⟩
  · exact Or.inl rfl
  · exact Or.inr rfl


theorem sphere_braid_unitMap :
    (pointedSmash.braid pointedSmash.sphere pointedSmash.sphere).hom ≫
      pointedSmash.unitMap.app pointedSmash.sphere = pointedSmash.unitMap.app pointedSmash.sphere :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, ⟨_ | ⟨⟩, h'⟩⟩
    · rfl
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd rfl h'
    · rfl

abbrev sphereComm : pointedSmash.CommSAlgebra where
  carrier := ⟨pointedSmash.sphere, isSModule _⟩
  unit := 𝟙 pointedSmash.sphere
  mul := pointedSmash.unitMap.app pointedSmash.sphere
  mul_assoc := by
    have hnat := pointedSmash.unitMap.naturality (pointedSmash.unitMap.app pointedSmash.sphere)
    simp only [Functor.id_map] at hnat
    rw [← pointedSmash.unitMap_assoc, Category.assoc]
    congr 1
    exact hnat.symm
  unit_mul := by
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  mul_unit := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact sphere_braid_unitMap.symm
  mul_comm := sphere_braid_unitMap


def wmul {α : Type} (x y : Option (List α)) : Option (List α) :=
  x.bind fun u => y.map (u ++ ·)

@[simp] theorem wmul_none_left {α : Type} (y : Option (List α)) : wmul none y = none := rfl
@[simp] theorem wmul_none_right {α : Type} (x : Option (List α)) : wmul x none = none := by
  cases x <;> rfl
@[simp] theorem wmul_some {α : Type} (u v : List α) : wmul (some u) (some v) = some (u ++ v) :=
  rfl

theorem wmul_assoc {α : Type} (x y z : Option (List α)) :
    wmul (wmul x y) z = wmul x (wmul y z) := by
  rcases x with _ | u <;> rcases y with _ | v <;> rcases z with _ | w <;> simp

theorem nil_wmul {α : Type} (x : Option (List α)) : wmul (some []) x = x := by
  cases x <;> simp

theorem wmul_nil {α : Type} (x : Option (List α)) : wmul x (some []) = x := by
  cases x <;> simp


abbrev tObj (M : Alg) : Alg := mkAlg (Option (List (Pt M))) none

def tUnit (M : Alg) : pointedSmash.sphere ⟶ tObj M :=
  toMk _ (fun s => s.map fun _ => ([] : List (Pt M))) rfl

def tMul (M : Alg) : (pointedSmash.smash.obj (tObj M)).obj (tObj M) ⟶ tObj M :=
  toMk _ (fun x => x.elim none fun p => wmul p.1.1 p.2.1) rfl

@[simp] theorem fn_tUnit_one (M : Alg) :
    fn (tUnit M) (some () : car pointedSmash.sphere) = (some [] : car (tObj M)) := rfl

@[simp] theorem fn_tMul_sm (M : Alg) (x y : car (tObj M)) :
    fn (tMul M) (sm (A := tObj M) (B := tObj M) x y) = wmul x y := by
  rcases x with _ | u
  · exact (congrArg _ (sm_pt_left (A := tObj M) (B := tObj M) y)).trans (fn_base _)
  rcases y with _ | v
  · exact (congrArg _ (sm_pt_right (A := tObj M) (B := tObj M) (some u))).trans (fn_base _)
  show fn (tMul M) (pair (ofCar (M := tObj M) (some u)) (ofCar (M := tObj M) (some v))) = _
  rw [ofCar_mk_some, ofCar_mk_some, pair_some]
  rfl

abbrev tAlg (M : Alg) : pointedSmash.SAlgebra where
  carrier := ⟨tObj M, isSModule _⟩
  unit := tUnit M
  mul := tMul M
  mul_assoc := hom_ext' fun x => by
    obtain ⟨ab, c, rfl⟩ := sm_surj x
    obtain ⟨a, b, rfl⟩ := sm_surj ab
    erw [fn_comp, fn_map_app_sm, fn_tMul_sm, fn_tMul_sm, fn_comp, fn_assoc_sm, fn_comp,
      fn_obj_map_sm, fn_tMul_sm, fn_tMul_sm, wmul_assoc]
  unit_mul := hom_ext_sm fun s x => by
    rcases sphere_cases s with rfl | rfl
    · erw [sm_pt_left, fn_base]; try erw [fn_base]
    erw [fn_comp, fn_map_app_sm, fn_tUnit_one, fn_tMul_sm, fn_unitMap_sm]
    exact nil_wmul x
  mul_unit := hom_ext_sm fun x s => by
    rcases sphere_cases s with rfl | rfl
    · erw [sm_pt_right, fn_base]; try erw [fn_base]
    erw [fn_comp, fn_obj_map_sm, fn_tUnit_one, fn_tMul_sm, fn_comp, fn_braid_sm, fn_unitMap_sm]
    exact wmul_nil x


section

variable (A : pointedSmash.SAlgebra)

def amul (a b : car A.carrier.obj) : car A.carrier.obj := fn A.mul (sm a b)

def aone : car A.carrier.obj := fn A.unit (some ())

theorem amul_assoc (a b c : car A.carrier.obj) :
    amul A (amul A a b) c = amul A a (amul A b c) := by
  have h := fn_congr A.mul_assoc (sm (sm a b) c)
  erw [fn_comp, fn_map_app_sm, fn_comp, fn_assoc_sm, fn_comp, fn_obj_map_sm] at h
  exact h

theorem one_amul (a : car A.carrier.obj) : amul A (aone A) a = a := by
  have h := fn_congr A.unit_mul (sm (A := pointedSmash.sphere) (some ()) a)
  erw [fn_comp, fn_map_app_sm, fn_unitMap_sm] at h
  exact h

theorem amul_one (a : car A.carrier.obj) : amul A a (aone A) = a := by
  have h := fn_congr A.mul_unit (sm (B := pointedSmash.sphere) a (some ()))
  erw [fn_comp, fn_obj_map_sm, fn_comp, fn_braid_sm, fn_unitMap_sm] at h
  exact h

theorem pt_amul (b : car A.carrier.obj) : amul A (pt _) b = pt _ :=
  (congrArg _ (sm_pt_left b)).trans (fn_base _)

theorem amul_pt (a : car A.carrier.obj) : amul A a (pt _) = pt _ :=
  (congrArg _ (sm_pt_right a)).trans (fn_base _)

end


def wordProd {M : Alg} (A : pointedSmash.SAlgebra) (f : M ⟶ A.carrier.obj) :
    Option (List (Pt M)) → car A.carrier.obj
  | none => pt _
  | some u => u.foldr (fun m p => amul A (fn f m.1) p) (aone A)

theorem wordProd_wmul {M : Alg} (A : pointedSmash.SAlgebra) (f : M ⟶ A.carrier.obj)
    (x y : Option (List (Pt M))) :
    wordProd A f (wmul x y) = amul A (wordProd A f x) (wordProd A f y) := by
  rcases x with _ | u
  · exact (pt_amul A _).symm
  rcases y with _ | v
  · exact (amul_pt A _).symm
  simp only [wmul_some, wordProd]
  induction u with
  | nil => exact (one_amul A _).symm
  | cons m u ih => rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, amul_assoc]

def tLift {M : Alg} (A : pointedSmash.SAlgebra) (f : M ⟶ A.carrier.obj) :
    tObj M ⟶ A.carrier.obj :=
  ofMk _ (wordProd A f) rfl

def tι (M : Alg) : M ⟶ tObj M :=
  toMk M (fun m => (ofCar m).map fun a => [a]) (by rw [ofCar_pt]; rfl)

theorem fn_tι_val (M : Alg) (m : Pt M) : fn (tι M) m.1 = (some [m] : car (tObj M)) := by
  show (ofCar m.1).map _ = _
  rw [ofCar_val]
  rfl

def freeSAlgebraOf (M : Alg) : pointedSmash.FreeSAlgebra (fun _ => True) M (isSModule M) where
  alg := tAlg M
  prop := trivial
  ι := tι M
  lift A _ f := tLift A f
  lift_isHom A _ f := ⟨hom_ext' fun s => by
      rcases sphere_cases s with rfl | rfl
      · erw [fn_base]; try erw [fn_base]
      · rfl,
    hom_ext_sm fun x y => by
      erw [fn_comp, fn_tMul_sm, fn_comp, fn_map_app_sm, fn_comp, fn_obj_map_sm]
      exact wordProd_wmul A f x y⟩
  ι_lift A _ f := hom_ext' fun m => by
    by_cases h : m = pt M
    · subst h
      erw [fn_base]; try erw [fn_base]
    · erw [fn_comp, fn_tι_val M ⟨m, h⟩]
      exact amul_one A _
  lift_unique A _ f g hg hι := hom_ext' fun x => by
    rcases x with _ | u
    · erw [fn_base]; try erw [fn_base]
    induction u with
    | nil => exact fn_congr hg.1 (some ())
    | cons m u ih =>
      have h2 := fn_congr hg.2 (sm (A := tObj M) (B := tObj M) (some [m]) (some u))
      erw [fn_comp, fn_tMul_sm, fn_comp, fn_map_app_sm, fn_comp, fn_obj_map_sm] at h2
      have h3 : fn g (some [m]) = fn f m.1 := by
        rw [← fn_tι_val M m]
        exact fn_congr hι m.1
      refine h2.trans ?_
      rw [h3, ih]
      rfl


abbrev twoLetters : Alg := mkAlg (Option Bool) none

def letterA : Pt twoLetters := ⟨some true, Option.some_ne_none _⟩

def letterB : Pt twoLetters := ⟨some false, Option.some_ne_none _⟩

def NonComm (A : pointedSmash.SAlgebra) : Prop :=
  (pointedSmash.braid A.carrier.obj A.carrier.obj).hom ≫ A.mul ≠ A.mul

theorem nonComm_tAlg : NonComm (tAlg twoLetters) := by
  intro h
  have h1 := fn_congr h (sm (A := tObj twoLetters) (B := tObj twoLetters) (some [letterA])
    (some [letterB]))
  erw [fn_comp, fn_braid_sm, fn_tMul_sm, fn_tMul_sm] at h1
  have h2 : letterB = letterA :=
    List.head_eq_of_cons_eq (Option.some.inj h1 : letterB :: [letterA] = letterA :: [letterB])
  exact Bool.noConfusion (Option.some.inj (congrArg Subtype.val h2))

theorem toSAlgebra_ne_tAlg (C : pointedSmash.CommSAlgebra) : C.toSAlgebra ≠ tAlg twoLetters := by
  intro h
  have hc := C.mul_comm
  have hn : NonComm C.toSAlgebra := h ▸ nonComm_tAlg
  exact hn hc

def selfRight : (tAlg twoLetters).RightMod where
  carrier := (tAlg twoLetters).carrier.obj
  ract := (tAlg twoLetters).mul
  ract_assoc := (tAlg twoLetters).mul_assoc
  ract_unit := (tAlg twoLetters).mul_unit
  isSModule := (tAlg twoLetters).carrier.property

theorem subsingleton_homotopyGroup (M : Alg) (V : univR0) (N : Type) (x : M.A.obj.space V) :
    Subsingleton (HomotopyGroup N (M.A.obj.space V) x) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | h p =>
  induction b using Quotient.inductionOn with
  | h q =>
  refine Quotient.sound ⟨{
    toFun := fun s => if s.1 = 0 then p s.2 else q s.2
    continuous_toFun := continuous_into M V _
    map_zero_left := fun y => if_pos rfl
    map_one_left := fun y => if_neg one_ne_zero
    prop' := fun t y hy => ?_ }⟩
  change (if t = 0 then p y else q y) = p y
  rw [GenLoop.boundary p y hy, GenLoop.boundary q y hy, ite_self]

theorem isWeakEquivalence_of_alg {M N : Alg} (f : M.A ⟶ N.A) : Spectrum.IsWeakEquivalence f := by
  intro V k x
  have := subsingleton_homotopyGroup M V (Fin k) x
  have := subsingleton_homotopyGroup N V (Fin k) (f.hom.map V x)
  exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨default, Subsingleton.elim _ _⟩⟩

theorem weakEquivalences_all {M N : (tAlg twoLetters).Mod} (f : M ⟶ N) :
    LSmashStructure.SAlgebra.Mod.weakEquivalences (tAlg twoLetters) f :=
  isWeakEquivalence_of_alg f.hom.hom.f

/-- The tensor algebra as a right module over itself; smashing with it keeps weak equivalences, as
every map of based sets is one. -/
def selfFlat : ComplementaryLemmas.FlatRightMod (tAlg twoLetters) where
  toRightMod := selfRight
  isWeakEquivalence_relSmashMap _ _ := isWeakEquivalence_of_alg _

abbrev selfMod : (tAlg twoLetters).Mod := pointedSmash.selfRModule (tAlg twoLetters)

theorem eLocal_at_nonComm :
    (∀ C : pointedSmash.CommSAlgebra, C.toSAlgebra ≠ tAlg twoLetters) ∧
      (∀ M : (tAlg twoLetters).Mod, ∃ Z : LSmashStructure.SAlgebra.ELocalSubcategory selfFlat,
        Z.obj = (LSmashStructure.SAlgebra.Mod.weakEquivalences _).Q.obj M) ∧
      Nonempty (LSmashStructure.SAlgebra.ELocalDerivedCategory selfFlat ≌
        LSmashStructure.SAlgebra.Mod.DerivedCategory (tAlg twoLetters)) := by
  refine ⟨toSAlgebra_ne_tAlg, fun M => ?_, ?_⟩
  · refine ⟨⟨_, fun X Y f hf => ?_⟩, rfl⟩
    obtain ⟨X', Y', g, _, ⟨e⟩⟩ := hf
    have hQ : MorphismProperty.isomorphisms _
        ((LSmashStructure.SAlgebra.Mod.weakEquivalences _).Q.map g) :=
      MorphismProperty.Q_inverts _ g (weakEquivalences_all g)
    have : IsIso f := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).1 hQ
    exact ⟨fun a b hab => (cancel_epi f).1 hab, fun b => ⟨inv f ≫ b, by simp⟩⟩
  · let W := (LSmashStructure.SAlgebra.eEquivalences selfFlat).map
      (LSmashStructure.SAlgebra.Mod.weakEquivalences (tAlg twoLetters)).Q
    have hW : W ≤ MorphismProperty.isomorphisms _ := by
      rintro X Y f ⟨X', Y', g, _, ⟨e⟩⟩
      exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).1
        (MorphismProperty.Q_inverts _ g (weakEquivalences_all g))
    have := Functor.IsLocalization.for_id _ hW
    let e := CategoryTheory.Localization.uniq W.Q (𝟭 _) W
    exact ⟨e⟩

theorem nonempty_at_nonComm :
    Nonempty (LSmashStructure.SAlgebra.ELocalSubcategory selfFlat) ∧
      Nonempty (LSmashStructure.SAlgebra.ELocalDerivedCategory selfFlat) :=
  ⟨⟨(eLocal_at_nonComm.2.1 selfMod).choose⟩,
    ⟨(MorphismProperty.Q _).obj
      ((LSmashStructure.SAlgebra.Mod.weakEquivalences (tAlg twoLetters)).Q.obj selfMod)⟩⟩

end NonCommELocalProbe
