import Canon.AlgebraicTopology.Spectrum.LSpectrum.OperadicSmash

open CategoryTheory Limits CoordinateFree
noncomputable section

namespace CellLSpectrumWidening

open OnePoint

abbrev Z : Type := EuclideanSpace ℝ (Fin 0)

local notation "𝕌₀" => (IndexingSet.univ : IndexingSet Z)

instance subsingleton_Z : Subsingleton Z :=
  ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

instance subsingleton_univ : Subsingleton 𝕌₀ :=
  ⟨fun V W => Subtype.ext (Subsingleton.elim V.1 W.1)⟩

instance subsingleton_isometries : Subsingleton (LinearIsometrySpace Z Z) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun _ =>
    Subsingleton.elim _ _)⟩

instance subsingleton_diff (V W : 𝕌₀) : Subsingleton ↥(W.1 ⊓ V.1ᗮ) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

theorem le_univ (V W : 𝕌₀) : V.1 ≤ W.1 :=
  (congrArg Subtype.val (Subsingleton.elim V W)).le

theorem map_heq {X Y : Prespectrum.{0, 0} 𝕌₀} (f : Prespectrum.Hom X Y) {W W' : 𝕌₀} (h : W = W')
    {y : X.space W} {y' : X.space W'} (hy : y ≍ y') : f.map W y ≍ f.map W' y' := by
  subst h
  obtain rfl := eq_of_heq hy
  rfl

theorem isSpectrum (X : Prespectrum.{0, 0} 𝕌₀) : Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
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

def shift (X : Prespectrum.{0, 0} 𝕌₀) (V W : 𝕌₀) : C(X.space V, X.space W) :=
  (X.structureMap V W (le_univ V W)).comp
    ((ContinuousMap.id _).prodMk (.const _ (OnePoint.some 0)))

theorem shift_heq (X : Prespectrum.{0, 0} 𝕌₀) (V W : 𝕌₀) (x : X.space V) :
    shift X V W x ≍ x := by
  obtain rfl := Subsingleton.elim V W
  exact heq_of_eq (X.structureMap_self V x)

theorem structureMap_some (X : Prespectrum.{0, 0} 𝕌₀) (V W : 𝕌₀) (h) (x : X.space V)
    (a : ↥(W.1 ⊓ V.1ᗮ)) : X.structureMap V W h (x, OnePoint.some a) = shift X V W x := by
  rw [Subsingleton.elim a 0]
  rfl

theorem map_shift {X Y : Prespectrum.{0, 0} 𝕌₀} (f : X ⟶ Y) (V W : 𝕌₀) (x : X.space V) :
    f.map W (shift X V W x) = shift Y V W (f.map V x) :=
  f.map_structureMap _ _ _ _

def iotaHom (X : Prespectrum.{0, 0} 𝕌₀) (t : LinearIsometrySpace Z Z) :
    X ⟶ X.pullback t.toLinearIsometry where
  map V := shift X V _
  map_base V := X.structureMap_base _ _ _ _
  map_structureMap V W h p := by
    obtain ⟨x, a⟩ := p
    induction a using OnePoint.rec with
    | infty =>
      change shift X W _ (X.structureMap V W h (x, ∞)) =
        X.structureMap _ _ _ (shift X V _ x, ∞)
      rw [X.structureMap_infty, X.structureMap_infty]
      exact X.structureMap_base _ _ _ _
    | coe a =>
      change shift X W _ (X.structureMap V W h (x, OnePoint.some a)) =
        X.structureMap _ _ _ (shift X V _ x, OnePoint.some _)
      rw [structureMap_some, structureMap_some]
      exact eq_of_heq (((shift_heq _ _ _ _).trans (shift_heq _ _ _ _)).trans
        ((shift_heq _ _ _ _).trans (shift_heq _ _ _ _)).symm)

def one : LinearIsometrySpace Z Z := ⟨LinearIsometry.id⟩

instance discrete_thom {T : Type} [TopologicalSpace T] [Subsingleton T] (W : 𝕌₀)
    (p : T × W.1 → Prop) : DiscreteTopology (OnePoint {q : T × W.1 // p q}) := by
  have : Subsingleton {q : T × W.1 // p q} :=
    ⟨fun a b => Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  have : DiscreteTopology {q : T × W.1 // p q} := ⟨Subsingleton.elim _ _⟩
  have : Finite (OnePoint {q : T × W.1 // p q}) := inferInstanceAs (Finite (Option _))
  infer_instance

def iota (X : Prespectrum.{0, 0} 𝕌₀) :
    TwistedHom (ContinuousMap.id (LinearIsometrySpace Z Z)) X X where
  hom := iotaHom X
  continuous_thom K _ V W hK := by
    refine continuous_prod_of_discrete_left.2 fun a => ?_
    induction a using OnePoint.rec with
    | infty => exact continuous_const
    | coe p =>
      exact (X.structureMap _ W _).continuous.comp
        (((iotaHom X p.1.1).map V).continuous.prodMk continuous_const)

def desc {X Y : Prespectrum.{0, 0} 𝕌₀}
    (g : TwistedHom (ContinuousMap.id (LinearIsometrySpace Z Z)) X Y) : X ⟶ Y where
  map V := (shift Y _ V).comp ((g.hom one).map V)
  map_base V := by
    change shift Y _ V ((g.hom one).map V (X.base V)) = Y.base V
    rw [(g.hom one).map_base]
    exact Y.structureMap_base _ _ _ _
  map_structureMap V W h p := by
    obtain ⟨x, a⟩ := p
    change shift Y _ W ((g.hom one).map W (X.structureMap V W h (x, a))) =
      Y.structureMap V W h (shift Y _ V ((g.hom one).map V x), a)
    rw [(g.hom one).map_structureMap]
    induction a using OnePoint.rec with
    | infty =>
      change shift Y _ W (Y.structureMap _ _ _ (_, ∞)) = _
      rw [Y.structureMap_infty, Y.structureMap_infty]
      exact Y.structureMap_base _ _ _ _
    | coe a =>
      change shift Y _ W (Y.structureMap _ _ _ (_, OnePoint.some _)) = _
      rw [structureMap_some, structureMap_some]
      exact eq_of_heq (((shift_heq _ _ _ _).trans (shift_heq _ _ _ _)).trans
        ((shift_heq _ _ _ _).trans (shift_heq _ _ _ _)).symm)

def lMonad : LinearIsometriesMonad.{0, 0} Z where
  toMonad := Monad.id _
  ι X := iota X.obj
  universal X Y g := by
    refine ⟨ObjectProperty.homMk (desc g), fun t V => ?_, fun ψ hψ => ?_⟩
    · obtain rfl := Subsingleton.elim t one
      refine ContinuousMap.ext fun x => ?_
      change shift Y.obj _ _ ((g.hom one).map _ (shift X.obj V _ x)) = (g.hom one).map V x
      rw [map_shift]
      exact eq_of_heq (((shift_heq _ _ _ _).trans (shift_heq _ _ _ _)).trans
        (map_heq (g.hom one) rfl HEq.rfl))
    · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
        ContinuousMap.ext fun x => ?_))
      have key := congrArg (fun φ : C(_, _) => φ x) (hψ one V)
      change ψ.hom.map _ (shift X.obj V _ x) = (g.hom one).map V x at key
      change ψ.hom.map V x = shift Y.obj _ V ((g.hom one).map V x)
      refine eq_of_heq ((map_heq ψ.hom (Subsingleton.elim _ _)
        (shift_heq _ _ _ x).symm).trans ((heq_of_eq key).trans
        (shift_heq Y.obj _ V ((g.hom one).map V x)).symm))
  map_ι f g V x := map_shift f.hom V _ x
  η_eq X V x := (shift_heq _ _ _ _).symm
  μ_eq X g h V x := (shift_heq _ _ _ _).trans ((shift_heq _ _ _ _).trans (shift_heq _ _ _ _).symm)

def ptPre : Prespectrum.{0, 0} 𝕌₀ where
  space _ := PUnit
  base _ := PUnit.unit
  structureMap _ _ _ := ContinuousMap.const _ PUnit.unit
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

def ptSpectrum : Spectrum.{0, 0} 𝕌₀ := ⟨ptPre, isSpectrum ptPre⟩

theorem hom_ext_from_pt {Y : Spectrum.{0, 0} 𝕌₀} (φ ψ : ptSpectrum ⟶ Y) : φ = ψ :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun _ =>
    (φ.hom.map_base V).trans (ψ.hom.map_base V).symm))

def pt : LSpectrum lMonad where
  A := ptSpectrum
  a := 𝟙 _
  unit := hom_ext_from_pt _ _
  assoc := hom_ext_from_pt _ _

theorem algHom_ext_from_pt {Y : LSpectrum lMonad} (φ ψ : pt ⟶ Y) : φ = ψ :=
  Monad.Algebra.Hom.ext (hom_ext_from_pt _ _)

def ptIsInitial : IsInitial pt :=
  IsInitial.ofUniqueHom (fun _ => ⟨ObjectProperty.homMk (Prespectrum.constHom _ _),
    hom_ext_from_pt _ _⟩) fun _ _ => algHom_ext_from_pt _ _

def cellAttachment : LSpectrum.CellAttachment (𝟙 pt) where
  ι := PEmpty
  π := isEmptyElim
  cofan₁ := Cofan.mk pt isEmptyElim
  cofan₂ := Cofan.mk pt isEmptyElim
  isColimit₁ := Cofan.IsColimit.mk _ (fun s => ptIsInitial.to s.pt) (fun _ i => isEmptyElim i)
    fun _ _ _ => ptIsInitial.hom_ext _ _
  isColimit₂ := Cofan.IsColimit.mk _ (fun s => ptIsInitial.to s.pt) (fun _ i => isEmptyElim i)
    fun _ _ _ => ptIsInitial.hom_ext _ _
  m := 𝟙 pt
  hm i := isEmptyElim i
  g₁ := 𝟙 pt
  g₂ := 𝟙 pt
  isPushout := IsPushout.id_vert (𝟙 pt)

def cellLSpectrum : CellLSpectrum ptIsInitial pt where
  F := (Functor.const ℕ).obj pt
  isoBot := Iso.refl pt
  incl := 𝟙 _
  isColimit :=
    { desc := fun s => s.ι.app 0
      fac := fun _ _ => ptIsInitial.hom_ext _ _
      uniq := fun _ _ _ => ptIsInitial.hom_ext _ _ }
  fac := ptIsInitial.hom_ext _ _
  attachCells _ _ := cellAttachment

theorem cellLSpectrum_over_zero :
    Nonempty (LSpectrum.CellAttachment (𝟙 pt)) ∧ IsEmpty cellAttachment.ι ∧
      Nonempty (CellLSpectrum ptIsInitial pt) ∧ cellLSpectrum.IsCW :=
  ⟨⟨cellAttachment⟩, inferInstanceAs (IsEmpty PEmpty), ⟨cellLSpectrum⟩,
    fun γ => (γ.k : PEmpty).elim⟩

theorem not_isUniverse_zero : ¬ IsUniverse (EuclideanSpace ℝ (Fin 0)) := fun h =>
  Cardinal.aleph0_ne_zero (h.rank_eq_aleph0.symm.trans (rank_subsingleton' ℝ _))

end CellLSpectrumWidening
