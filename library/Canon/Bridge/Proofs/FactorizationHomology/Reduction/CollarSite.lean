/-
An action given by discs beside a surface, compared with a site of attachment.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachPentagon
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CompareImages
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachData

/-!
# A disc beside a surface compared with a site of attachment

Let a functor on families of surfaces be a restriction of one with a site where discs attach, and
let morphisms carry the surface, the disc and the surface beside the disc to those of the site,
compatibly with the three morphisms of an object beside a disc.  Then the action of that object is
attaching at the site.

* `FactorizationHomology.Bridge.SiteMorphisms`: the three morphisms.
* `SiteMorphisms.labels`, `SiteMorphisms.carry`: the functors to the disc and to the surface.
* `SiteMorphisms.pairHom`: a pair carried to a pair.
* `SiteMorphisms.actIso`, `actIso_natural`, `actNatIso`: the action is attaching.
-/

universe vA uA w vM uM vC' uC'

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) →
    Prop}
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC' : ContinuousComp C'} {P' : C' → Prop} {G : DiskFunctor.{w, w + 1} hC' P'}
  {Ψ : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) ⥤
    C'}
  {hΨ : ∀ X Y, Continuous fun f : X ⟶ Y => Ψ.map f} {hP : ∀ X, P X → P' (Ψ.obj X)}
  {A : Type uA} [Category.{vA} A] {K : PlaneCoordinates (G.comap (hC := hC) Ψ hΨ hP) A}
  {X₀ Xd : {D : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) // P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ (G.comap (hC := hC) Ψ hΨ hP).obj X₀} {Φ : A ⥤ M ⥤ M}
  (E : DiscElements K e Φ Xd) {D : G.DiscOperations} (S : AttachSite D)

/-- Morphisms carrying a surface beside a disc to a site of attachment. -/
structure SiteMorphisms where
  /-- The disc. -/
  disc : Ψ.obj (planes.{w + 1} 1) ⟶ D.disc.1
  /-- The surface. -/
  base : Ψ.obj X₀.1 ⟶ S.base.1
  /-- The surface beside the disc. -/
  withDisc : Ψ.obj Xd.1 ⟶ S.withDisc.1
  withDisc_fst : withDisc ≫ S.pair.fst = Ψ.map E.fstBase ≫ base
  withDisc_snd : withDisc ≫ S.pair.snd = Ψ.map E.sndBase ≫ disc
  withDisc_attach : withDisc ≫ S.attach = Ψ.map E.attachBase ≫ base

namespace SiteMorphisms

variable {E S} (T : SiteMorphisms E S)

/-- The labels at the disc of the site. -/
abbrev labels : A ⥤ G.obj D.disc :=
  K.one ⋙ G.app (X := comapObj Ψ hP (K.planesObj 1)) (Y := D.disc) T.disc

/-- The category of the surface carried to that of the site. -/
abbrev carry : M ⥤ G.obj S.base :=
  e.functor ⋙ G.app (X := comapObj Ψ hP X₀) (Y := S.base) T.base

/-- A label, carried. -/
def labelHom (a : A) : comapElement (K.val a) ⟶ ⟨D.disc, T.labels.obj a⟩ :=
  postHom (X := comapObj Ψ hP (K.planesObj 1)) (Y := D.disc) T.disc (K.one.obj a)

/-- An object, carried. -/
def carryHom (m : M) : comapElement (PlaneMultiplication.surfacePt e m) ⟶ ⟨S.base, T.carry.obj m⟩ :=
  postHom (X := comapObj Ψ hP X₀) (Y := S.base) T.base (e.functor.obj m)

instance isIso_labelHom (a : A) : IsIso (Hom.fibre (T.labelHom a)) :=
  isIso_postHom _ _

instance isIso_carryHom (m : M) : IsIso (Hom.fibre (T.carryHom m)) :=
  isIso_postHom _ _

/-- Carrying objects is natural. -/
@[reassoc]
theorem lift_carryHom {m m' : M} (f : m ⟶ m') :
    comapHom (Elements.lift (e.functor.map f)) ≫ T.carryHom m' =
      T.carryHom m ≫ Elements.lift (T.carry.map f) := by
  rw [comapHom_lift]
  exact lift_postHom (X := comapObj Ψ hP X₀) (Y := S.base) T.base (e.functor.map f)

/-- Carrying labels is natural. -/
@[reassoc]
theorem lift_labelHom {a a' : A} (g : a ⟶ a') :
    comapHom (Elements.lift (K.one.map g)) ≫ T.labelHom a' =
      T.labelHom a ≫ Elements.lift (T.labels.map g) := by
  rw [comapHom_lift]
  exact lift_postHom (X := comapObj Ψ hP (K.planesObj 1)) (Y := D.disc) T.disc (K.one.map g)

variable (m : M) (a : A)

/-- A pair carried to a pair of the site. -/
def pairHom : comapElement (E.pt m a) ⟶ S.pair.pt (T.carry.obj m) (T.labels.obj a) :=
  S.pair.toPair _ _ (comapHom (E.fst m a) ≫ T.carryHom m) (comapHom (E.snd m a) ≫ T.labelHom a)
    T.withDisc T.withDisc_fst T.withDisc_snd

@[reassoc]
theorem pairHom_proj₁ :
    T.pairHom m a ≫ S.pair.proj₁ _ _ = comapHom (E.fst m a) ≫ T.carryHom m :=
  S.pair.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc]
theorem pairHom_proj₂ :
    T.pairHom m a ≫ S.pair.proj₂ _ _ = comapHom (E.snd m a) ≫ T.labelHom a :=
  S.pair.toPair_proj₂ _ _ _ _ _ _ _

instance isIso_pairHom : IsIso (Hom.fibre (T.pairHom m a)) :=
  S.pair.isIso_toPair _ _ _ _ _ _ _

variable {m a} in
/-- Carrying pairs is natural. -/
@[reassoc]
theorem liftMap_pairHom {m' : M} {a' : A} (f : m ⟶ m') (g : a ⟶ a') :
    comapHom (E.liftMap f g) ≫ T.pairHom m' a' =
      T.pairHom m a ≫ S.pair.liftMap (T.carry.map f) (T.labels.map g) := by
  refine (S.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pairHom_proj₁, ← comapHom_comp_assoc,
      DiscElements.liftMap_fst, comapHom_comp_assoc, lift_carryHom, Pairing.liftMap_proj₁,
      pairHom_proj₁_assoc]
  · rw [Category.assoc, Category.assoc, pairHom_proj₂, ← comapHom_comp_assoc,
      DiscElements.liftMap_snd, comapHom_comp_assoc, lift_labelHom, Pairing.liftMap_proj₂,
      pairHom_proj₂_assoc]

/-- The action carried is attaching. -/
def actIso : T.carry.obj ((Φ.obj a).obj m) ≅ (S.act.obj (T.labels.obj a)).obj (T.carry.obj m) :=
  pathCompare (comapHom (E.attach m a) ≫ T.carryHom _) (T.pairHom m a ≫ S.toAct _ _)
    ((Path.refl (T.withDisc ≫ S.attach)).cast T.withDisc_attach.symm rfl)

/-- An attached pair, carried. -/
theorem attach_carry :
    (comapHom (E.attach m a) ≫ T.carryHom _) ≫ Elements.lift (T.actIso m a).hom =
      T.pairHom m a ≫ S.toAct _ _ := by
  refine Eq.trans ?_ (move_comp_lift_pathCompare (n := comapHom (E.attach m a) ≫ T.carryHom _)
    (n' := T.pairHom m a ≫ S.toAct _ _)
    ((Path.refl (T.withDisc ≫ S.attach)).cast T.withDisc_attach.symm rfl))
  exact congrArg (· ≫ _) (move_eq_self _ _ fun _ => T.withDisc_attach).symm

variable {m a} in
/-- The comparison is natural. -/
theorem actIso_natural {m' : M} {a' : A} (f : m ⟶ m') (g : a ⟶ a') :
    T.carry.map ((Φ.obj a).map f ≫ (Φ.map g).app m') ≫ (T.actIso m' a').hom =
      (T.actIso m a).hom ≫ (S.act.obj (T.labels.obj a)).map (T.carry.map f) ≫
        (S.act.map (T.labels.map g)).app (T.carry.obj m') := by
  let n := comapHom (E.attach m a) ≫ T.carryHom _
  refine lift_injective_comp n ?_
  rw [← lift_comp_lift, ← lift_comp_lift, ← Category.assoc, ← Category.assoc n, T.attach_carry]
  have hl : n ≫ Elements.lift (T.carry.map ((Φ.obj a).map f ≫ (Φ.map g).app m')) =
      comapHom (E.liftMap f g) ≫ comapHom (E.attach m' a') ≫ T.carryHom _ := by
    rw [← comapHom_comp_assoc, DiscElements.liftMap_attach, comapHom_comp_assoc, lift_carryHom]
    exact Category.assoc _ _ _
  rw [hl, Category.assoc, T.attach_carry, T.liftMap_pairHom_assoc, Category.assoc]
  refine congrArg (T.pairHom m a ≫ ·) ((S.pair.liftMap_toAlong S.attach _ _).trans ?_)
  exact congrArg (fun q => S.toAct _ _ ≫ Elements.lift q)
    (S.pair.map_value_eq S.attach (T.carry.map f) (T.labels.map g))

/-- The action carried is attaching, naturally in both. -/
def actNatIso : Φ ⋙ (Functor.whiskeringRight M M (G.obj S.base)).obj T.carry ≅
    T.labels ⋙ S.act ⋙ (Functor.whiskeringLeft M (G.obj S.base) (G.obj S.base)).obj T.carry :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun m => T.actIso m a) fun {m m'} f => by
      have h := T.actIso_natural f (𝟙 a)
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at h
      exact h)
    fun {a a'} g => by
      ext m
      have h := T.actIso_natural (𝟙 m) g
      simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
      exact h

end SiteMorphisms

end FactorizationHomology.Bridge

end
