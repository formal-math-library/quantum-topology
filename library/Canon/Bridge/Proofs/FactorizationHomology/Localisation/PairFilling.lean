/-
The filling by pairing with a fixed object.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Picks
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.FillCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport

/-!
# Fillings by pairing

Let two natural morphisms identify the value at `Ψ U` with the product of those at a fixed object
`A` and at `Φ U`. Pairing then fills the restriction along `Φ` by the value at `A` to the
restriction along `Ψ`.

* `DiskFunctor.PairedFunctor`: the natural morphisms.
* `DiskFunctor.PairedFunctor.filling`: the filling.
* `DiskFunctor.PairedFunctor.projFst`, `projSnd`, `ext`: the picks of a pair.
* `DiskFunctor.PairedFunctor.toPair`: an object with given picks is their pair, naturally.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe w vC uC vC' uC'

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {hC' : ContinuousComp C'} {P : C → Prop} {P' : C' → Prop}
  (W : DiskFunctor.{w, w + 1} hC P) (Φ : C' ⥤ C) (hP : ∀ U, P' U → P (Φ.obj U))
  (A : {D : C // P D})

/-- Natural morphisms to a fixed object and to the images of a functor which identify values with
products. -/
structure PairedFunctor where
  /-- The functor. -/
  functor : C' ⥤ C
  continuous_map : ∀ X Y : C', Continuous fun f : X ⟶ Y => functor.map f
  mem : ∀ U, P' U → P (functor.obj U)
  /-- The morphism to the fixed object. -/
  fst : functor ⟶ (Functor.const C').obj A.1
  /-- The morphism to the image. -/
  snd : functor ⟶ Φ
  isEquivalence : ∀ U : {U : C' // P' U},
    (Functor.prod' ((W.map (comapObj functor mem U) A).obj ⟨fst.app U.1⟩)
      ((W.map (comapObj functor mem U) (comapObj Φ hP U)).obj ⟨snd.app U.1⟩)).IsEquivalence

namespace PairedFunctor

variable {W Φ hP A} (Ψ : PairedFunctor W Φ hP A)

/-- The object over an object of `C'`. -/
abbrev over (U : {U : C' // P' U}) : {D : C // P D} :=
  comapObj Ψ.functor Ψ.mem U

/-- The two picks. -/
abbrev picks (U : {U : C' // P' U}) : W.obj (Ψ.over U) ⥤ W.obj A × W.obj (comapObj Φ hP U) :=
  Functor.prod' ((W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩)
    ((W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩)

instance (U : {U : C' // P' U}) : (Ψ.picks U).IsEquivalence :=
  Ψ.isEquivalence U

/-- The pair of two objects. -/
abbrev pair (U : {U : C' // P' U}) : W.obj A × W.obj (comapObj Φ hP U) ⥤ W.obj (Ψ.over U) :=
  (Ψ.picks U).inv

/-- The first pick of a pair. -/
def projFst (U : {U : C' // P' U}) :
    Ψ.pair U ⋙ (W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩ ≅ CategoryTheory.Prod.fst _ _ :=
  Functor.isoWhiskerRight (Ψ.picks U).asEquivalence.counitIso (CategoryTheory.Prod.fst _ _)

/-- The second pick of a pair. -/
def projSnd (U : {U : C' // P' U}) :
    Ψ.pair U ⋙ (W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩ ≅
      CategoryTheory.Prod.snd _ _ :=
  Functor.isoWhiskerRight (Ψ.picks U).asEquivalence.counitIso (CategoryTheory.Prod.snd _ _)

/-- Maps are determined by the two picks. -/
theorem ext {U : {U : C' // P' U}} {x y : W.obj (Ψ.over U)} {f g : x ⟶ y}
    (h₀ : ((W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩).map f =
      ((W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩).map g)
    (h₁ : ((W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩).map f =
      ((W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩).map g) : f = g :=
  (Ψ.picks U).map_injective (Prod.ext h₀ h₁)

theorem fst_map {U U' : {U : C' // P' U}} (a : U.1 ⟶ U'.1) :
    Ψ.functor.map a ≫ Ψ.fst.app U'.1 = Ψ.fst.app U.1 :=
  (Ψ.fst.naturality a).trans (Category.comp_id _)

/-- The first pick of a moved pair is that of the pair. -/
def movedFst {U U' : {U : C' // P' U}} (a : U.1 ⟶ U'.1)
    (z : W.obj A × W.obj (comapObj Φ hP U)) :
    ((W.map (Ψ.over U') A).obj ⟨Ψ.fst.app U'.1⟩).obj
        (((W.map (Ψ.over U) (Ψ.over U')).obj ⟨Ψ.functor.map a⟩).obj ((Ψ.pair U).obj z)) ≅ z.1 :=
  (W.mapComp (D := Ψ.over U) (D' := Ψ.over U') (D'' := A) (Ψ.functor.map a) (Ψ.fst.app U'.1)
      (Ψ.fst.app U.1) (Ψ.fst_map a)).symm.app _ ≪≫
    (Ψ.projFst U).app z

/-- The second pick of a moved pair is the moved second pick. -/
def movedSnd {U U' : {U : C' // P' U}} (a : U.1 ⟶ U'.1)
    (z : W.obj A × W.obj (comapObj Φ hP U)) :
    ((W.map (Ψ.over U') (comapObj Φ hP U')).obj ⟨Ψ.snd.app U'.1⟩).obj
        (((W.map (Ψ.over U) (Ψ.over U')).obj ⟨Ψ.functor.map a⟩).obj ((Ψ.pair U).obj z)) ≅
      ((W.map (comapObj Φ hP U) (comapObj Φ hP U')).obj ⟨Φ.map a⟩).obj z.2 :=
  (W.square (X := Ψ.over U) (Y := Ψ.over U') (X' := comapObj Φ hP U) (Y' := comapObj Φ hP U')
      (Ψ.functor.map a) (Ψ.snd.app U'.1) (Ψ.snd.app U.1) (Φ.map a) (Ψ.snd.naturality a)).app _ ≪≫
    ((W.map (comapObj Φ hP U) (comapObj Φ hP U')).obj ⟨Φ.map a⟩).mapIso ((Ψ.projSnd U).app z)

variable {U : {U : C' // P' U}}

/-- An object with given picks is their pair. -/
def toPair {o : W.obj (Ψ.over U)} {z : W.obj A × W.obj (comapObj Φ hP U)}
    (m₀ : ((W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩).obj o ≅ z.1)
    (m₁ : ((W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩).obj o ≅ z.2) :
    o ≅ (Ψ.pair U).obj z :=
  (Ψ.picks U).preimageIso
    (Iso.prod (m₀ ≪≫ ((Ψ.projFst U).app z).symm) (m₁ ≪≫ ((Ψ.projSnd U).app z).symm))

theorem map_fst_toPair {o : W.obj (Ψ.over U)} {z : W.obj A × W.obj (comapObj Φ hP U)}
    (m₀ : ((W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩).obj o ≅ z.1)
    (m₁ : ((W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩).obj o ≅ z.2) :
    ((W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩).map (Ψ.toPair m₀ m₁).hom =
      m₀.hom ≫ ((Ψ.projFst U).app z).inv :=
  congrArg Prod.fst ((Ψ.picks U).map_preimage _)

theorem map_snd_toPair {o : W.obj (Ψ.over U)} {z : W.obj A × W.obj (comapObj Φ hP U)}
    (m₀ : ((W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩).obj o ≅ z.1)
    (m₁ : ((W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩).obj o ≅ z.2) :
    ((W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩).map (Ψ.toPair m₀ m₁).hom =
      m₁.hom ≫ ((Ψ.projSnd U).app z).inv :=
  congrArg Prod.snd ((Ψ.picks U).map_preimage _)

/-- Pairs of picks are natural. -/
theorem toPair_natural {o o' : W.obj (Ψ.over U)} {z z' : W.obj A × W.obj (comapObj Φ hP U)}
    {f : o ⟶ o'} {g : z ⟶ z'}
    {m₀ : ((W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩).obj o ≅ z.1}
    {m₁ : ((W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩).obj o ≅ z.2}
    {m₀' : ((W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩).obj o' ≅ z'.1}
    {m₁' : ((W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩).obj o' ≅ z'.2}
    (h₀ : ((W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩).map f ≫ m₀'.hom = m₀.hom ≫ g.1)
    (h₁ : ((W.map (Ψ.over U) (comapObj Φ hP U)).obj ⟨Ψ.snd.app U.1⟩).map f ≫ m₁'.hom =
      m₁.hom ≫ g.2) :
    f ≫ (Ψ.toPair m₀' m₁').hom = (Ψ.toPair m₀ m₁).hom ≫ (Ψ.pair U).map g := by
  refine Ψ.ext ?_ ?_
  · rw [Functor.map_comp, Functor.map_comp, map_fst_toPair, map_fst_toPair, ← Category.assoc, h₀,
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((Ψ.projFst U).inv.naturality g)
  · rw [Functor.map_comp, Functor.map_comp, map_snd_toPair, map_snd_toPair, ← Category.assoc, h₁,
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((Ψ.projSnd U).inv.naturality g)

/-- A morphism carries pairs to pairs. -/
def pairIso {U U' : {U : C' // P' U}} (a : U.1 ⟶ U'.1) :
    Ψ.pair U ⋙ (W.map (Ψ.over U) (Ψ.over U')).obj ⟨Ψ.functor.map a⟩ ≅
      Functor.prod (𝟭 (W.obj A)) ((W.map (comapObj Φ hP U) (comapObj Φ hP U')).obj ⟨Φ.map a⟩) ⋙
        Ψ.pair U' :=
  NatIso.ofComponents (fun z => Ψ.toPair (Ψ.movedFst a z) (Ψ.movedSnd a z)) fun {z z'} g => by
    refine Ψ.toPair_natural ?_ ?_
    · have h₁ := (W.mapComp (D := Ψ.over U) (D' := Ψ.over U') (D'' := A) (Ψ.functor.map a)
        (Ψ.fst.app U'.1) (Ψ.fst.app U.1) (Ψ.fst_map a)).inv.naturality ((Ψ.pair U).map g)
      exact chain h₁ ((Ψ.projFst U).hom.naturality g)
    · have h₁ := (W.square (X := Ψ.over U) (Y := Ψ.over U') (X' := comapObj Φ hP U)
        (Y' := comapObj Φ hP U') (Ψ.functor.map a) (Ψ.snd.app U'.1) (Ψ.snd.app U.1) (Φ.map a)
        (Ψ.snd.naturality a)).hom.naturality ((Ψ.pair U).map g)
      have h₂ := congrArg ((W.map (comapObj Φ hP U) (comapObj Φ hP U')).obj ⟨Φ.map a⟩).map
        ((Ψ.projSnd U).hom.naturality g)
      rw [Functor.map_comp, Functor.map_comp] at h₂
      exact chain h₁ h₂
where
  chain {D : Type _} [Category D] {o₀ o₁ o₂ o₃ o₅ o₆ : D} {f₀ : o₀ ⟶ o₁} {s : o₁ ⟶ o₂}
      {π : o₂ ⟶ o₃} {s' : o₀ ⟶ o₅} {g₀ : o₅ ⟶ o₂} {π' : o₅ ⟶ o₆} {g₁ : o₆ ⟶ o₃}
      (h₁ : f₀ ≫ s = s' ≫ g₀) (h₂ : g₀ ≫ π = π' ≫ g₁) : f₀ ≫ s ≫ π = (s' ≫ π') ≫ g₁ := by
    rw [reassoc_of% h₁, h₂, Category.assoc]

theorem map_fst_pairIso {U U' : {U : C' // P' U}} (a : U.1 ⟶ U'.1)
    (z : W.obj A × W.obj (comapObj Φ hP U)) :
    ((W.map (Ψ.over U') A).obj ⟨Ψ.fst.app U'.1⟩).map ((Ψ.pairIso a).hom.app z) =
      (Ψ.movedFst a z).hom ≫ ((Ψ.projFst U').app (z.1, _)).inv :=
  Ψ.map_fst_toPair _ _

theorem map_snd_pairIso {U U' : {U : C' // P' U}} (a : U.1 ⟶ U'.1)
    (z : W.obj A × W.obj (comapObj Φ hP U)) :
    ((W.map (Ψ.over U') (comapObj Φ hP U')).obj ⟨Ψ.snd.app U'.1⟩).map
        ((Ψ.pairIso a).hom.app z) =
      (Ψ.movedSnd a z).hom ≫ ((Ψ.projSnd U').app (z.1, _)).inv :=
  Ψ.map_snd_toPair _ _

variable (hΦ : ∀ X Y : C', Continuous fun f : X ⟶ Y => Φ.map f)

/-- The filling by pairing. -/
def filling : Filling (W.comap (hC := hC') Φ hΦ hP)
    (W.comap (hC := hC') Ψ.functor Ψ.continuous_map Ψ.mem) (W.obj A) where
  fill U := Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ Ψ.pair U)
  square {U U'} a := NatIso.ofComponents
    (fun y => NatIso.ofComponents (fun x => (Ψ.pairIso a).app (x, y))
      fun {x x'} g => (Ψ.pairIso a).hom.naturality ((g, 𝟙 y) : (x, y) ⟶ (x', y)) |>.trans (by
        refine congrArg (_ ≫ ·) ((Ψ.pair U').congr_map (Prod.ext rfl ?_))
        exact CategoryTheory.Functor.map_id _ _))
    fun {y y'} g => NatTrans.ext (funext fun x =>
      (Ψ.pairIso a).hom.naturality ((𝟙 x, g) : (x, y) ⟶ (x, y')))
  square_comp {U U' U''} a b c hc y x := by
    refine Ψ.ext ?_ ?_
    · let R := (W.map (Ψ.over U'') A).obj ⟨Ψ.fst.app U''.1⟩
      let y' := ((W.map (comapObj Φ hP U) (comapObj Φ hP U')).obj ⟨Φ.map a⟩).obj y
      let μ := (W.mapComp (D := comapObj Φ hP U) (D' := comapObj Φ hP U')
        (D'' := comapObj Φ hP U'') (Φ.map a) (Φ.map b) (Φ.map c)
        ((Φ.map_comp a b).symm.trans (congrArg Φ.map hc))).hom.app y
      have hn := (W.mapComp (D := Ψ.over U') (D' := Ψ.over U'') (D'' := A) (Ψ.functor.map b)
        (Ψ.fst.app U''.1) (Ψ.fst.app U'.1) (Ψ.fst_map b)).inv.naturality
          ((Ψ.pairIso a).hom.app (x, y))
      have hass := W.mapComp_assoc (D₀ := Ψ.over U) (D₁ := Ψ.over U') (D₂ := Ψ.over U'')
        (D₃ := A) (Ψ.functor.map a) (Ψ.functor.map b) (Ψ.fst.app U''.1) (Ψ.functor.map c)
        (Ψ.fst.app U'.1) (Ψ.fst.app U.1) ((Ψ.functor.map_comp a b).symm.trans
          (congrArg Ψ.functor.map hc)) (Ψ.fst_map b) (Ψ.fst_map c) (Ψ.fst_map a)
        ((Ψ.pair U).obj (x, y))
      have hJ := ((Ψ.projFst U'').inv.naturality (X := (x, _)) (Y := (x, _)) (𝟙 x, μ))
      refine ((R.map_comp _ _).trans (congrArg (R.map _ ≫ ·) (R.map_comp _ _))).trans
        (Eq.trans ?_ (R.map_comp _ _).symm)
      exact fstChain (a := (W.mapComp (D := Ψ.over U) (D' := Ψ.over U') (D'' := A)
          (Ψ.functor.map a) (Ψ.fst.app U'.1) (Ψ.fst.app U.1) (Ψ.fst_map a)).app _)
        (b := (W.mapComp (D := Ψ.over U') (D' := Ψ.over U'') (D'' := A) (Ψ.functor.map b)
          (Ψ.fst.app U''.1) (Ψ.fst.app U'.1) (Ψ.fst_map b)).app _)
        (c := (W.mapComp (D := Ψ.over U) (D' := Ψ.over U'') (D'' := A) (Ψ.functor.map c)
          (Ψ.fst.app U''.1) (Ψ.fst.app U.1) (Ψ.fst_map c)).app _)
        hass hn (Ψ.map_fst_pairIso a (x, y)) (Ψ.map_fst_pairIso b (x, y'))
        (Ψ.map_fst_pairIso c (x, y)) ((Ψ.projFst U').app (x, y')).inv_hom_id hJ.symm
    · let R := (W.map (Ψ.over U'') (comapObj Φ hP U'')).obj ⟨Ψ.snd.app U''.1⟩
      let Hb := (W.map (comapObj Φ hP U') (comapObj Φ hP U'')).obj ⟨Φ.map b⟩
      let y' := ((W.map (comapObj Φ hP U) (comapObj Φ hP U')).obj ⟨Φ.map a⟩).obj y
      let μ := W.mapComp (D := comapObj Φ hP U) (D' := comapObj Φ hP U')
        (D'' := comapObj Φ hP U'') (Φ.map a) (Φ.map b) (Φ.map c)
        ((Φ.map_comp a b).symm.trans (congrArg Φ.map hc))
      have hpaste := W.square_paste (X := Ψ.over U) (Y := Ψ.over U') (Z := Ψ.over U'')
        (X' := comapObj Φ hP U) (Y' := comapObj Φ hP U') (Z' := comapObj Φ hP U'')
        (Ψ.functor.map a) (Ψ.functor.map b) (Ψ.functor.map c)
        ((Ψ.functor.map_comp a b).symm.trans (congrArg Ψ.functor.map hc))
        (Φ.map a) (Φ.map b) (Φ.map c) ((Φ.map_comp a b).symm.trans (congrArg Φ.map hc))
        (Ψ.snd.app U.1) (Ψ.snd.app U'.1) (Ψ.snd.app U''.1)
        (Ψ.snd.naturality a) (Ψ.snd.naturality b) (Ψ.snd.naturality c) ((Ψ.pair U).obj (x, y))
      have hn := (W.square (X := Ψ.over U') (Y := Ψ.over U'') (X' := comapObj Φ hP U')
        (Y' := comapObj Φ hP U'') (Ψ.functor.map b) (Ψ.snd.app U''.1) (Ψ.snd.app U'.1) (Φ.map b)
        (Ψ.snd.naturality b)).hom.naturality ((Ψ.pairIso a).hom.app (x, y))
      have hμ := μ.hom.naturality ((Ψ.projSnd U).hom.app (x, y))
      have hJ := ((Ψ.projSnd U'').inv.naturality (X := (x, _)) (Y := (x, _))
        (𝟙 x, μ.hom.app y))
      refine ((R.map_comp _ _).trans (congrArg (R.map _ ≫ ·) (R.map_comp _ _))).trans
        (Eq.trans ?_ (R.map_comp _ _).symm)
      exact sndChain Hb hpaste hn hμ (Ψ.map_snd_pairIso a (x, y))
        (Ψ.map_snd_pairIso b (x, y')) (Ψ.map_snd_pairIso c (x, y))
        ((Ψ.projSnd U').app (x, y')).inv_hom_id hJ
  square_path {U U' a a'} α y x := by
    let α' := α.map (Ψ.continuous_map U.1 U'.1)
    let β := ((W.map (comapObj Φ hP U) (comapObj Φ hP U')).map (X := ⟨Φ.map a⟩) (Y := ⟨Φ.map a'⟩)
      (Path.Homotopic.Quotient.mk (α.map (hΦ U.1 U'.1))))
    refine Ψ.ext ?_ ?_
    · let R := (W.map (Ψ.over U') A).obj ⟨Ψ.fst.app U'.1⟩
      have hl := W.mapComp_left (D := Ψ.over U) (D' := Ψ.over U') (D'' := A) α' (Ψ.fst.app U'.1)
        (Ψ.fst_map a) (Ψ.fst_map a') ((Ψ.pair U).obj (x, y))
      rw [show pathPostcomp hC α' (Ψ.fst.app U'.1) (Ψ.fst_map a) (Ψ.fst_map a') = Path.refl _ from
        Path.ext (funext fun t => Ψ.fst_map (α t))] at hl
      have hid : ((W.map (Ψ.over U) A).map (X := ⟨Ψ.fst.app U.1⟩) (Y := ⟨Ψ.fst.app U.1⟩)
          (Path.Homotopic.Quotient.mk (Path.refl (Ψ.fst.app U.1)))).app ((Ψ.pair U).obj (x, y)) =
            𝟙 _ :=
        congrArg (fun τ : (W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩ ⟶
            (W.map (Ψ.over U) A).obj ⟨Ψ.fst.app U.1⟩ => τ.app ((Ψ.pair U).obj (x, y)))
          ((W.map (Ψ.over U) A).map_id ⟨Ψ.fst.app U.1⟩)
      have hJ := ((Ψ.projFst U').inv.naturality (X := (x, _)) (Y := (x, _)) (𝟙 x, β.app y))
      refine (R.map_comp _ _).trans (Eq.trans ?_ (R.map_comp _ _).symm)
      exact fstPathChain
        (a := (W.mapComp (D := Ψ.over U) (D' := Ψ.over U') (D'' := A)
          (Ψ.functor.map a) (Ψ.fst.app U'.1) (Ψ.fst.app U.1) (Ψ.fst_map a)).app _)
        (a' := (W.mapComp (D := Ψ.over U) (D' := Ψ.over U') (D'' := A)
          (Ψ.functor.map a') (Ψ.fst.app U'.1) (Ψ.fst.app U.1) (Ψ.fst_map a')).app _)
        hid hl (Ψ.map_fst_pairIso a' (x, y)) (Ψ.map_fst_pairIso a (x, y)) hJ.symm
    · let R := (W.map (Ψ.over U') (comapObj Φ hP U')).obj ⟨Ψ.snd.app U'.1⟩
      have hp := W.square_path (X := Ψ.over U) (Y := Ψ.over U') (X' := comapObj Φ hP U)
        (Y' := comapObj Φ hP U') α' (α.map (hΦ U.1 U'.1)) (Ψ.snd.app U'.1) (Ψ.snd.app U.1)
        (Ψ.snd.naturality a) (Ψ.snd.naturality a') (fun t => Ψ.snd.naturality (α t))
        ((Ψ.pair U).obj (x, y))
      have hβ := β.naturality ((Ψ.projSnd U).hom.app (x, y))
      have hJ := ((Ψ.projSnd U').inv.naturality (X := (x, _)) (Y := (x, _)) (𝟙 x, β.app y))
      refine (R.map_comp _ _).trans (Eq.trans ?_ (R.map_comp _ _).symm)
      exact sndPathChain hp hβ (Ψ.map_snd_pairIso a' (x, y)) (Ψ.map_snd_pairIso a (x, y)) hJ
where
  fstChain {D : Type _} [Category D] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ : D}
      {a : o₆ ≅ o₄} {b : o₄ ≅ o₁} {c : o₆ ≅ o₀} {rμ : o₀ ⟶ o₁} {rgp : o₁ ⟶ o₂}
      {b' : o₂ ⟶ o₃} {rp : o₄ ⟶ o₃} {π : o₆ ⟶ o₇} {J : o₇ ⟶ o₃} {π' : o₃ ⟶ o₇}
      {Jb : o₇ ⟶ o₅} {rPb : o₂ ⟶ o₅} {rPc : o₀ ⟶ o₈} {Jc : o₇ ⟶ o₈} {m : o₈ ⟶ o₅}
      (hass : c.hom ≫ rμ = a.hom ≫ b.hom) (hn : rgp ≫ b' = b.inv ≫ rp)
      (ea : rp = (a.inv ≫ π) ≫ J) (eb : rPb = (b' ≫ π') ≫ Jb) (ec : rPc = (c.inv ≫ π) ≫ Jc)
      (hπ : J ≫ π' = 𝟙 o₇) (hJ : Jc ≫ m = 𝟙 o₇ ≫ Jb) :
      rμ ≫ rgp ≫ rPb = rPc ≫ m := by
    subst eb ec
    have h : rμ = c.inv ≫ a.hom ≫ b.hom := (Iso.eq_inv_comp c).2 hass
    simp only [Category.assoc]
    rw [reassoc_of% hn, ea, h, hJ]
    simp only [Category.assoc, Category.id_comp, Iso.hom_inv_id_assoc, reassoc_of% hπ]
  sndChain {D D' : Type _} [Category D] [Category D'] (H : D' ⥤ D) {o₀ o₁ o₂ o₅ o₈ o₉ o₁₀ : D}
      {u₀ u₁ u₂ u₃ : D'} {rμ : o₀ ⟶ o₁} {rgp : o₁ ⟶ o₂} {rp : u₀ ⟶ u₁}
      {sb : o₁ ⟶ H.obj u₀} {sb' : o₂ ⟶ H.obj u₁} {sa : u₀ ⟶ u₃} {hπa : u₃ ⟶ u₂} {J : u₂ ⟶ u₁}
      {π' : u₁ ⟶ u₂} {Jb : H.obj u₂ ⟶ o₅} {rPb : o₂ ⟶ o₅} {sc : o₀ ⟶ o₉}
      {μ₀ : o₉ ⟶ H.obj u₃} {hπc : o₉ ⟶ o₁₀} {μy : o₁₀ ⟶ H.obj u₂} {Jc : o₁₀ ⟶ o₈}
      {rPc : o₀ ⟶ o₈} {m : o₈ ⟶ o₅}
      (hpaste : rμ ≫ sb ≫ H.map sa = sc ≫ μ₀) (hn : rgp ≫ sb' = sb ≫ H.map rp)
      (hμ : hπc ≫ μy = μ₀ ≫ H.map hπa) (ea : rp = (sa ≫ hπa) ≫ J)
      (eb : rPb = (sb' ≫ H.map π') ≫ Jb) (ec : rPc = (sc ≫ hπc) ≫ Jc)
      (hπ : J ≫ π' = 𝟙 u₂) (hJ : μy ≫ Jb = Jc ≫ m) :
      rμ ≫ rgp ≫ rPb = rPc ≫ m := by
    subst eb ec
    have h : H.map J ≫ H.map π' = 𝟙 _ := by rw [← H.map_comp, hπ, H.map_id]
    simp only [Category.assoc]
    rw [reassoc_of% hn, ea]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% h, reassoc_of% hpaste, ← reassoc_of% hμ, hJ]
  fstPathChain {D : Type _} [Category D] {o₀ o₁ o₂ o₄ o₅ o₆ : D} {a : o₆ ≅ o₀} {a' : o₆ ≅ o₁}
      {p : o₆ ⟶ o₆} {rα : o₀ ⟶ o₁} {π : o₆ ⟶ o₄} {J' : o₄ ⟶ o₂} {J : o₄ ⟶ o₅} {m : o₅ ⟶ o₂}
      {rP' : o₁ ⟶ o₂} {rP : o₀ ⟶ o₅} (hp : p = 𝟙 o₆) (hl : p ≫ a'.hom = a.hom ≫ rα)
      (e' : rP' = (a'.inv ≫ π) ≫ J') (e : rP = (a.inv ≫ π) ≫ J) (hJ : J ≫ m = 𝟙 o₄ ≫ J') :
      rα ≫ rP' = rP ≫ m := by
    subst hp e' e
    rw [Category.id_comp] at hl
    have h : rα = a.inv ≫ a'.hom := (Iso.eq_inv_comp a).2 hl.symm
    simp only [h, Category.assoc, hJ, Category.id_comp, Iso.hom_inv_id_assoc]
  sndPathChain {D : Type _} [Category D] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ : D} {rα : o₀ ⟶ o₁}
      {s' : o₁ ⟶ o₃} {s : o₀ ⟶ o₄} {β₀ : o₄ ⟶ o₃} {hπ' : o₃ ⟶ o₆} {hπ : o₄ ⟶ o₇}
      {β₁ : o₇ ⟶ o₆} {J' : o₆ ⟶ o₂} {J : o₇ ⟶ o₅} {m : o₅ ⟶ o₂} {rP' : o₁ ⟶ o₂}
      {rP : o₀ ⟶ o₅} (hp : rα ≫ s' = s ≫ β₀) (hβ : hπ ≫ β₁ = β₀ ≫ hπ')
      (e' : rP' = (s' ≫ hπ') ≫ J') (e : rP = (s ≫ hπ) ≫ J) (hJ : β₁ ≫ J' = J ≫ m) :
      rα ≫ rP' = rP ≫ m := by
    subst e' e
    simp only [Category.assoc]
    rw [reassoc_of% hp, ← reassoc_of% hβ, hJ]

end PairedFunctor

end FactorizationHomology.Bridge.DiskFunctor

end
