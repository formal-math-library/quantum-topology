/-
Isomorphisms of field theories of dimension 1|1.
-/
import Canon.Lemmas.Supergeometry.IdentityMaps
import Canon.Lemmas.Supergeometry.Line.Untwisted

/-!
# Isomorphisms of field theories of dimension `1|1`

The structure of a field theory can be carried along isomorphisms of the families of all objects,
which are then the components of an isomorphism of field theories.  Every isomorphism arises so.
The field theories of the constant twist have the same isomorphisms as the untwisted field theories.

## Main definitions

* `Supermanifold.ModuleSheaf.Equivalence V W`: isomorphisms of families over one parameter space.
* `Supermanifold.LineFieldTheory.transport Φ e`: the transported field theory.
* `Supermanifold.UntwistedTheory.Iso Φ Ψ`: the isomorphisms of untwisted field theories.

## Main results

* `Supermanifold.LineFieldTheory.transport_component`: an isomorphic theory is a transported one.
* `Supermanifold.LineFieldTheory.isoUntwist`: the isomorphisms of field theories of the constant
  twist are those of the untwisted ones.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf LineBordism.Over

namespace ModuleSheaf

variable {S T : Supermanifold.{u}} {V V' W W' Z Z' : ModuleSheaf S}

/-- An isomorphism of families over one parameter space. -/
structure Equivalence (V W : ModuleSheaf S) where
  /-- The map. -/
  hom : Cohomomorphism (.id S) V W
  /-- Its inverse. -/
  inv : Cohomomorphism (.id S) W V
  inv_hom : ∀ U (x : V.sections U), inv.app U (hom.app U x) = x
  hom_inv : ∀ U (x : W.sections U), hom.app U (inv.app U x) = x

/-- The identity of a family. -/
def Equivalence.refl (V : ModuleSheaf S) : Equivalence V V :=
  ⟨.id V, .id V, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The inverse of an isomorphism. -/
def Equivalence.symm (e : Equivalence V W) : Equivalence W V :=
  ⟨e.inv, e.hom, e.hom_inv, e.inv_hom⟩

variable (V) in
/-- The multiplication of a family by a real number. -/
def Cohomomorphism.scale (r : ℝ) : Cohomomorphism (.id S) V V where
  app U := DistribSMul.toAddMonoidHom (V.sections U) r
  continuous _ := continuous_const_smul r
  natural h x := (map_smul (V.restrict h) r x).symm
  app_smul U a x := smul_comm r a (show V.sections U from x)
  app_parity U x := (map_smul (V.parity U) r x).symm

variable (V) in
/-- The multiplication of a family by a nonzero real number is an isomorphism. -/
def Equivalence.scale {r : ℝ} (hr : r ≠ 0) : Equivalence V V :=
  ⟨.scale V r, .scale V r⁻¹, fun _ => inv_smul_smul₀ hr, fun _ => smul_inv_smul₀ hr⟩

/-- A map of families over a morphism, carried along isomorphisms. -/
def Cohomomorphism.transport {f : Hom T S} {P P' : ModuleSheaf T} (φ : Cohomomorphism f V P)
    (e : Equivalence V V') (k : Equivalence P P') : Cohomomorphism f V' P' where
  app U := (k.hom.app _).comp ((φ.app U).comp (e.inv.app U))
  continuous U := (k.hom.continuous _).comp ((φ.continuous U).comp (e.inv.continuous U))
  natural h x := by
    refine (congrArg (fun y => k.hom.app _ (φ.app _ y)) (e.inv.natural h x)).trans ?_
    exact (congrArg (k.hom.app _) (φ.natural h _)).trans (k.hom.natural _ _)
  app_smul U a x := by
    refine (congrArg (fun y => k.hom.app _ (φ.app _ y)) (e.inv.app_smul U a x)).trans ?_
    exact (congrArg (k.hom.app _) (φ.app_smul U a _)).trans (k.hom.app_smul _ _ _)
  app_parity U x := by
    refine (congrArg (fun y => k.hom.app _ (φ.app _ y)) (e.inv.app_parity U x)).trans ?_
    exact (congrArg (k.hom.app _) (φ.app_parity U _)).trans (k.hom.app_parity _ _)

theorem Cohomomorphism.IsPullback.transport {f : Hom T S} {P P' : ModuleSheaf T}
    {φ : Cohomomorphism f V P} (hφ : φ.IsPullback) (e : Equivalence V V') (k : Equivalence P P') :
    (φ.transport e k).IsPullback := by
  intro Q ψ
  let ψ' : Cohomomorphism f V Q :=
    { app := fun U => (ψ.app U).comp (e.hom.app U)
      continuous := fun U => (ψ.continuous U).comp (e.hom.continuous U)
      natural := fun h x => (congrArg (ψ.app _) (e.hom.natural h x)).trans (ψ.natural h _)
      app_smul := fun U a x => (congrArg (ψ.app _) (e.hom.app_smul U a x)).trans (ψ.app_smul U a _)
      app_parity := fun U x =>
        (congrArg (ψ.app _) (e.hom.app_parity U x)).trans (ψ.app_parity U _) }
  obtain ⟨L, hL, hu⟩ := hφ Q ψ'
  refine ⟨L.comp k.inv.toOperator, fun U x => ?_, fun M hM => ?_⟩
  · exact (congrArg (L.app _) (k.inv_hom _ _)).trans ((hL U _).trans
      (congrArg (ψ.app U) (e.hom_inv U x)))
  · have h : M.comp k.hom.toOperator = L := hu _ fun U x => by
      refine Eq.trans ?_ (hM U (e.hom.app U x))
      exact congrArg (fun y => M.app _ (k.hom.app _ (φ.app U y))) (e.inv_hom U x).symm
    refine Operator.ext (funext fun U => LinearMap.ext fun x => ?_)
    rw [← h]
    exact congrArg (M.app U) (k.hom_inv U x).symm

/-- A bilinear map of families, carried along isomorphisms. -/
def Bilinear.transport (b : Bilinear V W Z) (e : Equivalence V V') (k : Equivalence W W')
    (l : Equivalence Z Z') : Bilinear V' W' Z' where
  app U := ((b.app U).compl₁₂ (e.inv.toOperator.app U) (k.inv.toOperator.app U)).compr₂
    (l.hom.toOperator.app U)
  continuous U := (l.hom.continuous U).comp ((b.continuous U).comp
    ((e.inv.continuous U).prodMap (k.inv.continuous U)))
  natural {U _} h x y := by
    refine (congrArg₂ (fun x y => l.hom.app U (b.app U x y)) (e.inv.natural h x)
      (k.inv.natural h y)).trans ?_
    exact (congrArg (l.hom.app U) (b.natural h _ _)).trans (l.hom.natural h _)
  app_smul_left U a x y := by
    refine (congrArg (fun x => l.hom.app U (b.app U x (k.inv.app U y)))
      (e.inv.app_smul U a x)).trans ?_
    exact (congrArg (l.hom.app U) (b.app_smul_left U a _ _)).trans (l.hom.app_smul U a _)
  app_smul_right U a x y := by
    refine (congrArg (fun y => l.hom.app U (b.app U (e.inv.app U x) y))
      (k.inv.app_smul U a y)).trans ?_
    refine (congrArg (l.hom.app U) (b.app_smul_right U a _ _)).trans ?_
    refine (map_add (l.hom.app U) _ _).trans (congrArg₂ (· + ·) (l.hom.app_smul U _ _) ?_)
    refine (l.hom.app_smul U _ _).trans ?_
    exact congrArg (fun x => oddComponent a • (show Z'.sections U from
      l.hom.app U (b.app U x (k.inv.app U y)))) (e.inv.app_parity U x).symm
  app_parity U x y := by
    refine (l.hom.app_parity U _).symm.trans
      ((congrArg (l.hom.app U) (b.app_parity U _ _)).trans ?_)
    exact congrArg₂ (fun x y => l.hom.app U (b.app U x y)) (e.inv.app_parity U x).symm
      (k.inv.app_parity U y).symm

theorem Bilinear.IsTensor.transport {b : Bilinear V W Z} (hb : b.IsTensor) (e : Equivalence V V')
    (k : Equivalence W W') (l : Equivalence Z Z') : (b.transport e k l).IsTensor := by
  intro Q c
  obtain ⟨L, hL, hu⟩ := hb Q (c.transport e.symm k.symm (.refl Q))
  refine ⟨L.comp l.inv.toOperator, fun U x y => ?_, fun M hM => ?_⟩
  · exact (congrArg (L.app U) (l.inv_hom U _)).trans ((hL U _ _).trans
      (congrArg₂ (fun x y => c.app U x y) (e.hom_inv U x) (k.hom_inv U y)))
  · have h : M.comp l.hom.toOperator = L := hu _ fun U x y => by
      refine Eq.trans ?_ (hM U (e.hom.app U x) (k.hom.app U y))
      exact congrArg₂ (fun x y => M.app U (l.hom.app U (b.app U x y))) (e.inv_hom U x).symm
        (k.inv_hom U y).symm
    refine Operator.ext (funext fun U => LinearMap.ext fun x => ?_)
    rw [← h]
    exact congrArg (M.app U) (l.hom_inv U x).symm

/-- The isomorphism on the sections. -/
def Equivalence.onSections (e : Equivalence V W) (U : Opens S.space) :
    V.sections U ≃L[S.functions U] W.sections U where
  toFun := e.hom.app U
  map_add' := map_add (e.hom.app U)
  map_smul' := e.hom.app_smul U
  invFun := e.inv.app U
  left_inv := e.inv_hom U
  right_inv := e.hom_inv U
  continuous_toFun := e.hom.continuous U
  continuous_invFun := e.inv.continuous U

/-- Isomorphisms of the sections that commute with the restrictions and the gradings are an
isomorphism of families. -/
def Equivalence.ofSections (e : ∀ U, V.sections U ≃L[S.functions U] W.sections U)
    (h : ∀ {U U' : Opens S.space} (h : U ≤ U') x, e U (V.restrict h x) = W.restrict h (e U' x))
    (h' : ∀ U x, e U (V.parity U x) = W.parity U (e U x)) : Equivalence V W where
  hom := ⟨fun U => (e U).toLinearEquiv.toAddEquiv.toAddMonoidHom, fun U => (e U).continuous, h,
    fun U => map_smul (e U), h'⟩
  inv := ⟨fun U => (e U).symm.toLinearEquiv.toAddEquiv.toAddMonoidHom,
    fun U => (e U).symm.continuous,
    fun {U U'} k x => (e U).symm_apply_eq.2
      ((congrArg (W.restrict k) ((e U').apply_symm_apply x).symm).trans (h k _).symm),
    fun U => map_smul (e U).symm,
    fun U x => (e U).symm_apply_eq.2
      ((congrArg (W.parity U) ((e U).apply_symm_apply x).symm).trans (h' U _).symm)⟩
  inv_hom U := (e U).symm_apply_apply
  hom_inv U := (e U).apply_symm_apply

theorem IsFreeOn.transport {v : V.sections ⊤} (hv : V.IsFreeOn v) (e : Equivalence V V') :
    V'.IsFreeOn (e.hom.app ⊤ v) := fun U => by
  let := S.functionsTopology U
  have h : (fun a : S.functions U => a • V'.restrict (le_top : U ≤ ⊤) (e.hom.app ⊤ v)) =
      e.onSections U ∘ fun a : S.functions U => a • V.restrict (le_top : U ≤ ⊤) v :=
    funext fun a => ((e.hom.app_smul U a _).trans (congrArg (fun x : V'.sections U => a • x)
      (e.hom.natural (le_top : U ≤ ⊤) v))).symm
  rw [h]
  exact (e.onSections U).toHomeomorph.isHomeomorph.comp (hv U)

end ModuleSheaf

namespace LineFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z] {T : LineTwist K Z} {g : C^∞⟮I, X; K, Z⟯}

/-- A field theory with its structure carried along isomorphisms of the families of all objects. -/
def transport (Φ : LineFieldTheory T I X g)
    {V : ∀ {S : Supermanifold.{u}}, LineObject.Over I X S → ModuleSheaf S}
    (e : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), Equivalence (Φ.obj A) (V A)) :
    LineFieldTheory T I X g where
  obj := V
  map φ := (Φ.map φ).transport (e _) (e _)
  isPullback_map φ := (Φ.isPullback_map φ).transport (e _) (e _)
  map_id {S A} φ h U x :=
    (congrArg ((e A).hom.app U) (Φ.map_id φ h U _)).trans ((e A).hom_inv U x)
  map_comp {S'' S' S f' f A'' A' A} φ ψ χ h U x := by
    refine (congrArg ((e A'').hom.app _) (Φ.map_comp φ ψ χ h U _)).trans ?_
    exact congrArg (fun y : (Φ.obj A').sections (Opens.comap f.toContinuousMap U) =>
      (e A'').hom.app _ ((Φ.map ψ).app _ y)) ((e A').inv_hom _ _).symm
  map_flip {S A} φ h U x := by
    refine (congrArg ((e A).hom.app U) (Φ.map_flip φ h U _)).trans ?_
    exact ((e A).hom.app_parity U _).trans (congrArg ((V A).parity U) ((e A).hom_inv U x))
  act {S A₀ A₁} B := (Φ.act B).transport (.refl _) (e A₀) (e A₁)
  one_act {S} A U x :=
    (congrArg ((e A).hom.app U) (Φ.one_act A U _)).trans ((e A).hom_inv U x)
  glue_act {S A₀ A₁ A₂ B₁ B₂ B} k U x₂ x₁ y := by
    refine (congrArg ((e A₂).hom.app U) (Φ.glue_act k U x₂ x₁ _)).trans ?_
    exact congrArg (fun y => (e A₂).hom.app U ((Φ.act B₂).app U x₂ y)) ((e A₁).inv_hom U _).symm
  map_act {S' S f A₀' A₁' A₀ A₁ B' B} φ φ₀ φ₁ h₀ h₁ U x y := by
    refine (congrArg (fun y => (e A₁').hom.app _ ((Φ.map φ₁).app U y))
      ((e A₁).inv_hom U _)).trans ?_
    refine (congrArg ((e A₁').hom.app _) (Φ.map_act φ φ₀ φ₁ h₀ h₁ U x _)).trans ?_
    exact congrArg (fun y => (e A₁').hom.app _
      ((Φ.act B').app _ (((T.pullback g).map φ).app U x) y)) ((e A₀').inv_hom _ _).symm
  union {S A C D} w := (Φ.union w).transport (e A) (e C) (e D)
  isTensor_union w := .of_real ((Φ.isTensor_union w).real.transport (e _) (e _) (e _))
  union_comm {S A C D} w w' h h' U x y p q hx hy := by
    have hx' : (Φ.obj A).HasDegree ((e A).inv.app U x) p :=
      ((e A).inv.app_parity U x).symm.trans ((congrArg ((e A).inv.app U) hx).trans
        (map_zsmul ((e A).inv.app U) _ x))
    have hy' : (Φ.obj C).HasDegree ((e C).inv.app U y) q :=
      ((e C).inv.app_parity U y).symm.trans ((congrArg ((e C).inv.app U) hy).trans
        (map_zsmul ((e C).inv.app U) _ y))
    exact (congrArg ((e D).hom.app U) (Φ.union_comm w w' h h' U _ _ p q hx' hy')).trans
      (map_zsmul ((e D).hom.app U) _ _)
  union_assoc {S A₁ A₂ A₃ A₁₂ A₂₃ A} w₁₂ w w₂₃ w' h₁ h₂ h₃ U x y z := by
    refine (congrArg (fun y => (e A).hom.app U ((Φ.union w).app U y ((e A₃).inv.app U z)))
      ((e A₁₂).inv_hom U _)).trans ?_
    refine (congrArg ((e A).hom.app U) (Φ.union_assoc w₁₂ w w₂₃ w' h₁ h₂ h₃ U _ _ _)).trans ?_
    exact congrArg (fun y => (e A).hom.app U ((Φ.union w').app U ((e A₁).inv.app U x) y))
      ((e A₂₃).inv_hom U _).symm
  map_union {S' S f A' C' D' A C D} w' w φ ψ χ h h' U x y := by
    refine (congrArg (fun y => (e D').hom.app _ ((Φ.map χ).app U y)) ((e D).inv_hom U _)).trans ?_
    refine (congrArg ((e D').hom.app _) (Φ.map_union w' w φ ψ χ h h' U _ _)).trans ?_
    exact congrArg₂ (fun x y => (e D').hom.app _ ((Φ.union w').app _ x y))
      ((e A').inv_hom _ _).symm ((e C').inv_hom _ _).symm
  act_union {S A₀ A₁ C₀ C₁ D₀ D₁ B C D} w w₀ w₁ h₁ h₂ h₃ h₄ U x y a b p q hy ha := by
    have ha' : (Φ.obj A₀).HasDegree ((e A₀).inv.app U a) q :=
      ((e A₀).inv.app_parity U a).symm.trans ((congrArg ((e A₀).inv.app U) ha).trans
        (map_zsmul ((e A₀).inv.app U) _ a))
    refine (congrArg (fun z => (e D₁).hom.app U ((Φ.act D).app U
      (((T.pullback g).union w).app U x y) z)) ((e D₀).inv_hom U _)).trans ?_
    refine (congrArg ((e D₁).hom.app U)
      (Φ.act_union w w₀ w₁ h₁ h₂ h₃ h₄ U x y _ _ p q hy ha')).trans ?_
    refine (map_zsmul ((e D₁).hom.app U) _ _).trans (congrArg (((-1 : ℤ) ^ (p * q)) • ·) ?_)
    exact congrArg₂ (fun x y => (e D₁).hom.app U ((Φ.union w₁).app U x y))
      ((e A₁).inv_hom U _).symm ((e C₁).inv_hom U _).symm
  unit A h := (e A).hom.app ⊤ (Φ.unit A h)
  isFreeOn_unit A h := .of_real ((Φ.isFreeOn_unit A h).real.transport (e A))
    (((e A).hom.app_parity ⊤ _).symm.trans (congrArg ((e A).hom.app ⊤) (Φ.isFreeOn_unit A h).1))
  map_unit {S' S f A' A} φ h' h := by
    refine (congrArg (fun y => (e A').hom.app _ ((Φ.map φ).app ⊤ y)) ((e A).inv_hom ⊤ _)).trans ?_
    exact congrArg ((e A').hom.app ⊤) (Φ.map_unit φ h' h)
  unit_union {S A C D} w h φ hφ U x := by
    have h₁ : (e A).inv.app U ((V A).restrict le_top ((e A).hom.app ⊤ (Φ.unit A h))) =
        (Φ.obj A).restrict (le_top : U ≤ ⊤) (Φ.unit A h) :=
      ((e A).inv.natural (le_top : U ≤ ⊤) _).trans
        (congrArg ((Φ.obj A).restrict (le_top : U ≤ ⊤)) ((e A).inv_hom ⊤ _))
    refine (congrArg (fun y => (e C).hom.app U ((Φ.map φ).app U y)) ((e D).inv_hom U _)).trans ?_
    refine (congrArg (fun y => (e C).hom.app U ((Φ.map φ).app U ((Φ.union w).app U y
      ((e C).inv.app U x)))) h₁).trans ?_
    exact (congrArg ((e C).hom.app U) (Φ.unit_union w h φ hφ U _)).trans ((e C).hom_inv U x)

/-- A field theory is isomorphic to its transport, by the given isomorphisms. -/
def transportIso (Φ : LineFieldTheory T I X g)
    {V : ∀ {S : Supermanifold.{u}}, LineObject.Over I X S → ModuleSheaf S}
    (e : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), Equivalence (Φ.obj A) (V A)) :
    Φ.Iso (Φ.transport e) where
  hom A := (e A).onSections
  hom_act {_ A₀ A₁} B U x y :=
    congrArg (fun y => (e A₁).hom.app U ((Φ.act B).app U x y)) ((e A₀).inv_hom U y).symm
  hom_map {_ _ _ A' A} φ U x :=
    congrArg (fun y => (e A').hom.app _ ((Φ.map φ).app U y)) ((e A).inv_hom U x).symm
  hom_union {_ A C D} w U x y :=
    congrArg₂ (fun x y => (e D).hom.app U ((Φ.union w).app U x y)) ((e A).inv_hom U x).symm
      ((e C).inv_hom U y).symm
  hom_unit _ _ := rfl
  hom_scalars A := FurtherNotions.Scalars.map_real (e A).hom _ _
  hom_restrict A _ _ := (e A).hom.natural
  hom_parity A := (e A).hom.app_parity

/-- The components of an isomorphism of field theories. -/
def Iso.component {Φ Ψ : LineFieldTheory T I X g} (i : Φ.Iso Ψ) {S : Supermanifold.{u}}
    (A : LineObject.Over I X S) : Equivalence (Φ.obj A) (Ψ.obj A) :=
  .ofSections (i.hom A) (i.hom_restrict A) (i.hom_parity A)

/-- Isomorphic field theories are transports of each other. -/
theorem transport_component {Φ Ψ : LineFieldTheory T I X g} (i : Φ.Iso Ψ) :
    Φ.transport i.component = Ψ := by
  have h₁ : @(Φ.transport i.component).map = @Ψ.map := by
    funext S' S f A' A φ
    refine Cohomomorphism.ext (funext fun U => AddMonoidHom.ext fun x => ?_)
    exact (i.hom_map φ U _).trans (congrArg ((Ψ.map φ).app U) ((i.component A).hom_inv U x))
  have h₂ : @(Φ.transport i.component).act = @Ψ.act := by
    funext S A₀ A₁ B
    refine Bilinear.ext (funext fun U => LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    exact (i.hom_act B U x _).trans (congrArg ((Ψ.act B).app U x) ((i.component A₀).hom_inv U y))
  have h₃ : @(Φ.transport i.component).union = @Ψ.union := by
    funext S A C D w
    refine Bilinear.ext (funext fun U => LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    exact (i.hom_union w U _ _).trans
      (congrArg₂ (fun x y => (Ψ.union w).app U x y) ((i.component A).hom_inv U x)
        ((i.component C).hom_inv U y))
  have h₄ : @(Φ.transport i.component).unit = @Ψ.unit := by
    funext S A h
    exact i.hom_unit A h
  obtain ⟨V, s⟩ := Ψ
  obtain rfl : @s = fun {S} (A : LineObject.Over I X S) => .real (V A) :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  exact (LineFieldTheory.mk.injEq ..).mpr
    ⟨rfl, .rfl, heq_of_eq h₁, heq_of_eq h₂, heq_of_eq h₃, heq_of_eq h₄⟩

end LineFieldTheory

section Untwisted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z] {g : C^∞⟮I, X; K, Z⟯}

/-- An isomorphism of untwisted field theories: a symmetric monoidal natural isomorphism. -/
@[ext]
structure UntwistedTheory.Iso (Φ Ψ : UntwistedTheory.{u} I X) where
  /-- The isomorphism at each object. -/
  hom : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) (U : Opens S.space),
    (Φ.obj A).sections U ≃L[S.functions U] (Ψ.obj A).sections U
  hom_hom : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    U x, hom A₁ U ((Φ.hom B).app U x) = (Ψ.hom B).app U (hom A₀ U x)
  hom_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : Map f (refl A') (refl A)) U x,
      hom A' _ ((Φ.map φ).app U x) = (Ψ.map φ).app U (hom A U x)
  hom_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) U x y, hom D U ((Φ.union w).app U x y) =
      (Ψ.union w).app U (hom A U x) (hom C U y)
  hom_unit : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) (h : IsEmpty A.1.core.space),
    hom A ⊤ (Φ.unit A h) = Ψ.unit A h
  hom_restrict : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) {U U' : Opens S.space}
    (h : U ≤ U') x, hom A U ((Φ.obj A).restrict h x) = (Ψ.obj A).restrict h (hom A U' x)
  hom_parity : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x,
    hom A U ((Φ.obj A).parity U x) = (Ψ.obj A).parity U (hom A U x)

namespace LineFieldTheory

/-- The isomorphisms of field theories of the constant twist are those of the untwisted ones. -/
def isoUntwist (Φ Ψ : LineFieldTheory (constantTwist K Z) I X g) :
    Φ.Iso Ψ ≃ Φ.untwist.Iso Ψ.untwist where
  toFun i :=
    { hom := i.hom
      hom_hom := fun {S A₀ A₁} B U x => (congrArg (i.hom A₁ U) (Φ.evolution_apply B x)).trans
        ((i.hom_act B U (1 : S.functions U) x).trans (Ψ.evolution_apply B _).symm)
      hom_map := i.hom_map
      hom_union := i.hom_union
      hom_unit := i.hom_unit
      hom_restrict := i.hom_restrict
      hom_parity := i.hom_parity }
  invFun i :=
    { hom := i.hom
      hom_act := fun {S A₀ A₁} B U a x => by
        refine (congrArg (i.hom A₁ U) (Φ.smul_evolution B a x)).symm.trans ?_
        refine (map_smul (i.hom A₁ U) (show S.functions U from a) _).trans
          (Eq.trans ?_ (Ψ.smul_evolution B a _))
        exact congrArg ((show S.functions U from a) • ·) (i.hom_hom B U x)
      hom_map := i.hom_map
      hom_union := i.hom_union
      hom_unit := i.hom_unit
      hom_scalars := fun A => FurtherNotions.Scalars.map_real
        (Equivalence.ofSections (i.hom A) (i.hom_restrict A) (i.hom_parity A)).hom _ _
      hom_restrict := i.hom_restrict
      hom_parity := i.hom_parity }
  left_inv _ := rfl
  right_inv _ := rfl

end LineFieldTheory

end Untwisted

end Supermanifold

end
