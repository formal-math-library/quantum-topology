/-
Cocones with legs of several variables on finitely many diagrams, through products of bicolimits.
-/
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Universal
import Mathlib.CategoryTheory.Localization.Pi

/-!
# Cocones of several variables

Let finitely many diagrams of presentable linear categories have bicolimit cocones.  A functor of
several variables at every tuple of indices, with comparisons along the tuples of arrows, factors
through the product of the apexes, and compatible transformations of the restrictions of two
functors of several variables come from exactly one transformation.

* `FactorizationHomology.Bridge.MultiCocone`: the functors and comparisons.
-/

open CategoryTheory Limits Bicategory PrTensor
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon Canon.PresentableLinearCategory

variable {k : Type w} [CommRing k] {I : Type} [DecidableEq I] {J : I → Type w}
  [∀ i, SmallCategory (J i)]
  (F : ∀ i, LocallyDiscrete (J i) ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k)

/-- The product of the transports along a tuple of arrows. -/
abbrev pushPi {j l : ∀ i, J i} (f : ∀ i, j i ⟶ l i) :
    (∀ i, ((F i).obj ⟨j i⟩).carrier) ⥤ ∀ i, ((F i).obj ⟨l i⟩).carrier :=
  Functor.pi fun i => push (F i) (f i)

/-- Functors at all tuples of indices, compatible along tuples of arrows. -/
structure MultiCocone (E : Pr.{w, w, w + 1} k) where
  /-- The functor at a tuple. -/
  app : ∀ j : ∀ i, J i, (∀ i, ((F i).obj ⟨j i⟩).carrier) ⥤ E.carrier
  /-- The comparison along a tuple of arrows. -/
  iso : ∀ {j l : ∀ i, J i} (f : ∀ i, j i ⟶ l i), pushPi F f ⋙ app l ≅ app j
  iso_id : ∀ (j : ∀ i, J i) (x : ∀ i, ((F i).obj ⟨j i⟩).carrier),
    (iso (j := j) (l := j) fun i => 𝟙 (j i)).hom.app x =
    (app j).map fun i => (pushId (F i) (j i)).hom.app (x i)
  iso_comp : ∀ {j l m : ∀ i, J i} (f : ∀ i, j i ⟶ l i) (g : ∀ i, l i ⟶ m i)
    (x : ∀ i, ((F i).obj ⟨j i⟩).carrier),
    (iso (j := j) (l := m) fun i => f i ≫ g i).hom.app x =
      (app m).map (fun i => (pushComp (F i) (f i) (g i)).hom.app (x i)) ≫
        (iso g).hom.app ((pushPi (j := j) (l := l) F f).obj x) ≫ (iso f).hom.app x

variable {F}

/-- The inversion of all coordinates. -/
abbrev invertedTuples : MorphismProperty (∀ i, Fibres (F i)) :=
  MorphismProperty.pi fun i => invertedArrows (F i)

instance (i : I) : (invertedArrows (F i)).ContainsIdentities :=
  ⟨fun X => by
    change IsIso (𝟙 X : X ⟶ X).fiber
    rw [fibres_id_fiber]
    exact ((pushId (F i) X.base).app X.fiber).isIso_hom⟩

namespace MultiCocone

variable {E : Pr.{w, w, w + 1} k} (c : MultiCocone F E)

omit [DecidableEq I] in
theorem inv_iso_comp {j l m : ∀ i, J i} (f : ∀ i, j i ⟶ l i) (g : ∀ i, l i ⟶ m i)
    {x : ∀ i, ((F i).obj ⟨j i⟩).carrier} {y : ∀ i, ((F i).obj ⟨l i⟩).carrier}
    {z : ∀ i, ((F i).obj ⟨m i⟩).carrier} (u : (pushPi F f).obj x ⟶ y)
    (v : (pushPi F g).obj y ⟶ z) :
    (c.iso fun i => f i ≫ g i).inv.app x ≫ (c.app m).map (fun i =>
        (pushComp (F i) (f i) (g i)).hom.app (x i) ≫ (push (F i) (g i)).map (u i) ≫ v i) =
      ((c.iso f).inv.app x ≫ (c.app l).map u) ≫ (c.iso g).inv.app y ≫ (c.app m).map v := by
  exact compose (c.app m) ((c.iso fun i => f i ≫ g i).app x) ((c.iso f).app x)
    ((c.iso g).app ((pushPi F f).obj x)) ((c.iso g).app y) (c.iso_comp f g x)
    ((c.iso g).inv.naturality u)
where
  compose {A B : Type _} [Category A] [Category B] (G : A ⥤ B) {p q r t : A} {a b b' : B}
      {pc : p ⟶ q} {Gu : q ⟶ r} {v : r ⟶ t} {m : b ⟶ b'} (νfg : G.obj p ≅ a) (νf : b ≅ a)
      (νx : G.obj q ≅ b) (νy : G.obj r ≅ b') (h : νfg.hom = G.map pc ≫ νx.hom ≫ νf.hom)
      (hn : m ≫ νy.inv = νx.inv ≫ G.map Gu) :
      νfg.inv ≫ G.map (pc ≫ Gu ≫ v) = (νf.inv ≫ m) ≫ νy.inv ≫ G.map v := by
    rw [← cancel_epi νfg.hom, νfg.hom_inv_id_assoc, h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
    rw [reassoc_of% hn, Iso.hom_inv_id_assoc]

/-- The functor on the product of the Grothendieck constructions. -/
def descend : (∀ i, Fibres (F i)) ⥤ E.carrier where
  obj p := (c.app fun i => (p i).base).obj fun i => (p i).fiber
  map {p q} a := (c.iso fun i => (a i).base).inv.app (fun i => (p i).fiber) ≫
    (c.app fun i => (q i).base).map fun i => (a i).fiber
  map_id p := by
    have h : (fun i => ((𝟙 p : p ⟶ p) i).fiber) =
        fun i => (pushId (F i) (p i).base).hom.app (p i).fiber :=
      funext fun i => fibres_id_fiber (F i) (p i)
    exact (congrArg (fun u => (c.iso fun i => 𝟙 (p i).base).inv.app (fun i => (p i).fiber) ≫
      (c.app fun i => (p i).base).map u) h).trans
        ((congrArg (_ ≫ ·) (c.iso_id _ _).symm).trans
          ((c.iso fun i => 𝟙 (p i).base).inv_hom_id_app _))
  map_comp {p q r} a b :=
    (congrArg (fun u => (c.iso fun i => (a i).base ≫ (b i).base).inv.app (fun i => (p i).fiber) ≫
      (c.app fun i => (r i).base).map u)
        (funext fun i => fibres_comp_fiber (F i) (a i) (b i))).trans
      (c.inv_iso_comp _ _ (fun i => (a i).fiber) fun i => (b i).fiber)

omit [DecidableEq I] in
theorem isInvertedBy_descend : invertedTuples.IsInvertedBy c.descend := fun p q a ha => by
  change IsIso (_ ≫ _)
  exact IsIso.comp_isIso' ((c.iso _).app _).isIso_inv
    (@Functor.map_isIso _ _ _ _ _ _ _ _
      ((isIso_pi_iff (X := (pushPi F fun i => (a i).base).obj fun i => (p i).fiber)
        (Y := fun i => (q i).fiber) fun i => (a i).fiber).2 ha))

omit [DecidableEq I] in
/-- The tuple of vertical arrows. -/
theorem descend_map_vert (j : ∀ i, J i) {x y : ∀ i, ((F i).obj ⟨j i⟩).carrier} (u : x ⟶ y) :
    c.descend.map (X := fun i => point (j i) (x i)) (Y := fun i => point (j i) (y i))
      (fun i => vert (u i)) = (c.app j).map u := by
  change (c.iso fun i => 𝟙 (j i)).inv.app x ≫
    (c.app j).map (fun i => (pushId (F i) (j i)).hom.app (x i) ≫ u i) = _
  refine (congrArg (_ ≫ ·) ((c.app j).map_comp (Y := x)
    (fun i => (pushId (F i) (j i)).hom.app (x i)) u)).trans ?_
  exact finish ((c.iso fun i => 𝟙 (j i)).app x) (c.iso_id j x).symm
where
  finish {A : Type _} [Category A] {a b d : A} {h : a ⟶ b} {t : b ⟶ d} (ν : a ≅ b)
      (e : h = ν.hom) : ν.inv ≫ h ≫ t = t := by
    rw [e, ν.inv_hom_id_assoc]

omit [DecidableEq I] in
theorem descend_map_arrow {j l : ∀ i, J i} (f : ∀ i, j i ⟶ l i)
    (x : ∀ i, ((F i).obj ⟨j i⟩).carrier) :
    c.descend.map (X := fun i => point (j i) (x i))
      (Y := fun i => point (l i) ((push (F i) (f i)).obj (x i)))
      (fun i => arrow (f i) (𝟙 ((push (F i) (f i)).obj (x i)))) = (c.iso f).inv.app x :=
  (congrArg (_ ≫ ·) ((c.app l).map_id _)).trans (Category.comp_id _)

variable [Finite I]

/-- The functor on the product of the glued categories. -/
def descendGlued : (∀ i, Glued (F i)) ⥤ E.carrier :=
  Localization.lift c.descend c.isInvertedBy_descend
    (Functor.pi fun i => (invertedArrows (F i)).Q)

/-- It extends the functor on the product of the Grothendieck constructions. -/
def descendGluedIso :
    (Functor.pi fun i => (invertedArrows (F i)).Q) ⋙ c.descendGlued ≅ c.descend :=
  Localization.fac _ c.isInvertedBy_descend _

/-- Its restriction to a tuple of values. -/
def glueIso (j : ∀ i, J i) :
    (Functor.pi fun i => glue (F i) (j i)) ⋙ c.descendGlued ≅ c.app j :=
  NatIso.ofComponents (fun x => c.descendGluedIso.app fun i => point (j i) (x i))
    fun u => (c.descendGluedIso.hom.naturality fun i => vert (u i)).trans
      (congrArg (_ ≫ ·) (c.descend_map_vert j u))

omit [DecidableEq I] in
theorem glueIso_arrow {j l : ∀ i, J i} (f : ∀ i, j i ⟶ l i)
    (x : ∀ i, ((F i).obj ⟨j i⟩).carrier) :
    c.descendGlued.map (fun i => (glueArrow (f i) (x i)).hom) ≫
        (c.glueIso l).hom.app ((pushPi F f).obj x) ≫ (c.iso f).hom.app x =
      (c.glueIso j).hom.app x := by
  have h := c.descendGluedIso.hom.naturality (X := fun i => point (j i) (x i))
    (Y := fun i => point (l i) ((push (F i) (f i)).obj (x i)))
    fun i => arrow (f i) (𝟙 ((push (F i) (f i)).obj (x i)))
  rw [c.descend_map_arrow f x] at h
  exact finish ((c.iso f).app x) h
where
  finish {A : Type _} [Category A] {a b a' b' : A} {m : a ⟶ b} {p : b ⟶ b'} {q : a ⟶ a'}
      (e : b' ≅ a') (h : m ≫ p = q ≫ e.inv) : m ≫ p ≫ e.hom = q := by
    rw [← Category.assoc, h, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Cocontinuity and linearity in one variable at all tuples pass to the glued category. -/
theorem isCocontinuousLinear_descendGlued (i : I)
    (hi : ∀ (j : ∀ l, J l) (z : ∀ l, ((F l).obj ⟨j l⟩).carrier),
      Canon.IsCocontinuousLinear k (PrTensor.single z i ⋙ c.app j))
    (x : ∀ l, Glued (F l)) (j : J i) :
    Canon.IsCocontinuousLinear k (glue (F i) j ⋙ PrTensor.single x i ⋙ c.descendGlued) := by
  choose p hp using fun l =>
    (Localization.Construction.objEquiv (invertedArrows (F l))).surjective (x l)
  obtain rfl : (fun l => (invertedArrows (F l)).Q.obj (p l)) = x := funext hp
  obtain ⟨y⟩ : Nonempty (((F i).obj ⟨j⟩).carrier) :=
    nonempty_carrier (toPr ((F i).obj ⟨j⟩))
  have key : ∀ q : ∀ l, Fibres (F l), Canon.IsCocontinuousLinear k
      (glue (F i) (q i).base ⋙ PrTensor.single (fun l => (invertedArrows (F l)).Q.obj (q l)) i ⋙
        c.descendGlued) := fun q => by
    refine isCocontinuousLinear_of_iso ?_ (hi (fun l => (q l).base) fun l => (q l).fiber)
    exact Functor.isoWhiskerLeft _ (c.glueIso fun l => (q l).base).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (singleGlue (fun l => (q l).fiber) i) c.descendGlued
  let q : ∀ l, Fibres (F l) := Function.update p i (point j y)
  have hq : q i = point j y := Function.update_self ..
  have hs : PrTensor.single (fun l => (invertedArrows (F l)).Q.obj (q l)) i =
      PrTensor.single (fun l => (invertedArrows (F l)).Q.obj (p l)) i := by
    refine congrArg Functor.pi' (funext fun l => ?_)
    by_cases h : i = l
    · subst h
      simp only [singleComponent, dite_true]
    · simp only [singleComponent, dif_neg h, q, Function.update_of_ne (Ne.symm h)]
  have := key q
  rw [hs] at this
  exact transport (congrArg (fun z => z.base) hq) this
where
  singleGlue {b : ∀ l, J l} (z : ∀ l, ((F l).obj ⟨b l⟩).carrier) (i : I) :
      PrTensor.single z i ⋙ (Functor.pi fun l => glue (F l) (b l)) ≅
        glue (F i) (b i) ⋙ PrTensor.single (fun l => (glue (F l) (b l)).obj (z l)) i :=
    NatIso.pi' fun l => eqToIso (by
      change singleComponent z i l ⋙ glue (F l) (b l) =
        glue (F i) (b i) ⋙ singleComponent (fun l => (glue (F l) (b l)).obj (z l)) i l
      by_cases h : i = l
      · subst h
        simp only [singleComponent, dite_true]
        rfl
      · simp only [singleComponent, dif_neg h]
        exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
          ((glue (F l) (b l)).map_id _).trans (by simp))
  transport {i : I} {j j' : J i} (h : j = j') {T : Glued (F i) ⥤ E.carrier}
      (hT : Canon.IsCocontinuousLinear k (glue (F i) j ⋙ T)) :
      Canon.IsCocontinuousLinear k (glue (F i) j' ⋙ T) := by
    subst h
    exact hT

end MultiCocone

variable [Finite I] {D : I → PresentableLinearCategory.{w, w, w + 1} k}
  {σ : ∀ i, F i ⟶ constPseudofunctor _ (D i)} (hσ : ∀ i, Canon.IsBicolimit (σ i))
  {E : Pr.{w, w, w + 1} k}

/-- The product of the legs at a tuple of indices. -/
abbrev legPi (σ : ∀ i, F i ⟶ constPseudofunctor _ (D i)) (j : ∀ i, J i) :
    (∀ i, ((F i).obj ⟨j i⟩).carrier) ⥤ ∀ i, (D i).carrier :=
  Functor.pi fun i => ((σ i).app ⟨j i⟩).functor

/-- The product of the legs is that of the descents on the values. -/
def legPiIso (σ : ∀ i, F i ⟶ constPseudofunctor _ (D i)) (j : ∀ i, J i) :
    legPi σ j ≅ (Functor.pi fun i => glue (F i) (j i)) ⋙ Functor.pi fun i => glueDescend (σ i) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun u => funext fun i =>
    ((Category.comp_id _).trans (glueDescend_map_glue (σ i) (u i)).symm).trans
      (Category.id_comp _).symm

omit [DecidableEq I] in
/-- A functor on the apexes that extends the glued functor compares with every functor of the
cocone, compatibly. -/
theorem MultiCocone.exists_compatible (c : MultiCocone F E) (Φ : (∀ i, (D i).carrier) ⥤ E.carrier)
    (e₀ : (Functor.pi fun i => glueDescend (σ i)) ⋙ Φ ≅ c.descendGlued) :
    ∃ e : ∀ j, legPi σ j ⋙ Φ ≅ c.app j, ∀ {j l : ∀ i, J i} (f : ∀ i, j i ⟶ l i)
      (x : ∀ i, ((F i).obj ⟨j i⟩).carrier),
      (e l).hom.app ((pushPi (j := j) (l := l) F f).obj x) ≫ (c.iso f).hom.app x =
        Φ.map (fun i => (natIso (σ i) (f i)).hom.app (x i)) ≫ (e j).hom.app x := by
  refine ⟨fun j => Functor.isoWhiskerRight (legPiIso σ j) Φ ≪≫
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Functor.pi fun i => glue (F i) (j i)) e₀ ≪≫ c.glueIso j,
    fun {j l} f x => ?_⟩
  have h₁ := e₀.hom.naturality fun i => (glueArrow (f i) (x i)).hom
  have h₂ := c.glueIso_arrow f x
  have h₃ : (Functor.pi fun i => glueDescend (σ i)).map (fun i => (glueArrow (f i) (x i)).hom) =
      fun i => (natIso (σ i) (f i)).inv.app (x i) :=
    funext fun i => glueDescend_map_glueArrow (σ i) (f i) (x i)
  exact finish Φ ((NatIso.pi fun i => natIso (σ i) (f i)).app x) h₁ h₂ h₃
where
  finish {A B : Type _} [Category A] [Category B] (Φ : A ⥤ B) {p q : A} {g h cl cj : B}
      {dm : g ⟶ h} {ν' : p ⟶ q} {el : Φ.obj q ⟶ h} {ej : Φ.obj p ⟶ g} {gl : h ⟶ cl}
      {ci : cl ⟶ cj} {gj : g ⟶ cj} (ν : q ≅ p) (h₁ : Φ.map ν' ≫ el = ej ≫ dm)
      (h₂ : dm ≫ gl ≫ ci = gj) (h₃ : ν' = ν.inv) :
      (Φ.map (𝟙 q) ≫ 𝟙 _ ≫ el ≫ gl) ≫ ci = Φ.map ν.hom ≫ Φ.map (𝟙 p) ≫ 𝟙 _ ≫ ej ≫ gj := by
    subst h₃ h₂
    rw [← cancel_epi (Φ.map ν.inv), ← Functor.map_comp_assoc Φ ν.inv ν.hom, ν.inv_hom_id,
      Φ.map_id, Φ.map_id]
    simp only [Category.id_comp, Category.assoc]
    rw [reassoc_of% h₁]

omit [DecidableEq I] in
/-- Compatible transformations of the restrictions of two functors give exactly one
transformation on the product of the glued categories. -/
theorem existsUnique_natTrans_glued {Φ Ψ : (∀ i, (D i).carrier) ⥤ E.carrier}
    (θ : ∀ j, legPi σ j ⋙ Φ ⟶ legPi σ j ⋙ Ψ)
    (hθ : ∀ {j l : ∀ i, J i} (f : ∀ i, j i ⟶ l i) (x : ∀ i, ((F i).obj ⟨j i⟩).carrier),
      (θ l).app ((pushPi (j := j) (l := l) F f).obj x) ≫
          Ψ.map (fun i => (natIso (σ i) (f i)).hom.app (x i)) =
        Φ.map (fun i => (natIso (σ i) (f i)).hom.app (x i)) ≫ (θ j).app x) :
    ∃! τ : (Functor.pi fun i => glueDescend (σ i)) ⋙ Φ ⟶
        (Functor.pi fun i => glueDescend (σ i)) ⋙ Ψ,
      ∀ j x, τ.app ((Functor.pi fun i => glue (F i) (j i)).obj x) = (θ j).app x := by
  let L := Functor.pi fun i => (invertedArrows (F i)).Q
  let T := Functor.pi fun i => glueDescend (σ i)
  let τ : L ⋙ T ⋙ Φ ⟶ L ⋙ T ⋙ Ψ :=
    { app := fun p => (θ fun i => (p i).base).app fun i => (p i).fiber
      naturality := fun p q a => natural (θ := θ) (fun i => (a i).base) (fun i => (a i).fiber)
        (hθ (fun i => (a i).base) fun i => (p i).fiber)
        (funext fun i => (glueDescend_map_Q (σ i) (a i)).trans rfl) }
  let : Localization.Lifting L invertedTuples (L ⋙ T ⋙ Φ) (T ⋙ Φ) := ⟨Iso.refl _⟩
  let : Localization.Lifting L invertedTuples (L ⋙ T ⋙ Ψ) (T ⋙ Ψ) := ⟨Iso.refl _⟩
  let τ' : T ⋙ Φ ⟶ T ⋙ Ψ :=
    Localization.liftNatTrans L invertedTuples (L ⋙ T ⋙ Φ) (L ⋙ T ⋙ Ψ) (T ⋙ Φ) (T ⋙ Ψ) τ
  have hτ : ∀ p, τ'.app (L.obj p) = τ.app p := fun p =>
    (Localization.liftNatTrans_app L invertedTuples _ _ _ _ τ p).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨τ', fun j x => hτ fun i => point (j i) (x i), fun τ'' h =>
    Localization.natTrans_ext L invertedTuples fun p =>
      (h (fun i => (p i).base) fun i => (p i).fiber).trans (hτ p).symm⟩
where
  natural {Φ Ψ : (∀ i, (D i).carrier) ⥤ E.carrier} {θ : ∀ j, legPi σ j ⋙ Φ ⟶ legPi σ j ⋙ Ψ}
      {j l : ∀ i, J i} (f : ∀ i, j i ⟶ l i) {x : ∀ i, ((F i).obj ⟨j i⟩).carrier}
      {y : ∀ i, ((F i).obj ⟨l i⟩).carrier} (u : (pushPi F f).obj x ⟶ y)
      (h : (θ l).app ((pushPi (j := j) (l := l) F f).obj x) ≫
          Ψ.map (fun i => (natIso (σ i) (f i)).hom.app (x i)) =
        Φ.map (fun i => (natIso (σ i) (f i)).hom.app (x i)) ≫ (θ j).app x)
      {d : (legPi σ j).obj x ⟶ (legPi σ l).obj y}
      (hd : d = fun i => (natIso (σ i) (f i)).inv.app (x i) ≫
        ((σ i).app ⟨l i⟩).functor.map (u i)) :
      Φ.map d ≫ (θ l).app y = (θ j).app x ≫ Ψ.map d :=
    finish Φ Ψ ((NatIso.pi fun i => natIso (σ i) (f i)).app x) ((θ l).naturality u) h hd
  finish {A B : Type _} [Category A] [Category B] (Φ Ψ : A ⥤ B) {p q r : A} {d : p ⟶ r}
      {s : q ⟶ r} {θp : Φ.obj p ⟶ Ψ.obj p} {θq : Φ.obj q ⟶ Ψ.obj q} {θr : Φ.obj r ⟶ Ψ.obj r}
      (ν : q ≅ p) (hn : Φ.map s ≫ θr = θq ≫ Ψ.map s) (h : θq ≫ Ψ.map ν.hom = Φ.map ν.hom ≫ θp)
      (hd : d = ν.inv ≫ s) : Φ.map d ≫ θr = θp ≫ Ψ.map d := by
    subst hd
    rw [← cancel_epi (Φ.map ν.hom), reassoc_of% h.symm]
    simp [← Functor.map_comp, ← Functor.map_comp_assoc, hn]

end FactorizationHomology.Bridge

end
