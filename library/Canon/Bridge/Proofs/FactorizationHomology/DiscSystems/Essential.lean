/-
Every cocone on a round model is read from a cocone on disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.TameLegs
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.CoconeIso
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingFull
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Representatives
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceExtension
import Canon.Other.Proofs.Lemmas.FiniteGauge.PathClasses

/-!
# Reading is essentially surjective

When maps of planes straighten to round ones along tame paths, round families are mapped
faithfully and tamely, the discs inside one plane generate and there are enough shrinks, every
cocone on a round model is isomorphic to the one read from a cocone on disks with linear legs.

## Main definitions

* `RoundModel.Tameness`: what is asked of the tame paths.
* `PlaneProducts.Transfer.sliceCocone`: the cocone on disks.

## Main results

* `PlaneProducts.exists_iso_cocone`, `PlaneProducts.Transfer.exists_iso_cocone`: the latter
  from given comparisons, with no generating disc.
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w vC uC uY uJ v u vA uA vE uE

/-- An isomorphism of legs pushed along a comparison, as a rearrangement. -/
theorem push_rearrange {Y : Type*} [Category Y] {n₀ n₁ n₂ n₂' n₁' n₀' l₀ l₀' : Y} {c₀ : n₀ ⟶ n₁}
    {m : n₁ ⟶ n₁'} {c₁ : n₀' ≅ n₁'} {e : n₁ ⟶ n₂} {e' : n₁' ≅ n₂'} {eh : n₀ ⟶ l₀}
    {eh' : n₀' ≅ l₀'} {K : l₀ ⟶ n₂} {K' : l₀' ⟶ n₂'} {mb : n₂ ⟶ n₂'} {ξ : l₀ ⟶ l₀'}
    (h₀ : c₀ ≫ e = eh ≫ K) (h₁ : c₁.hom ≫ e'.hom = eh'.hom ≫ K') (hm : m ≫ e'.hom = e ≫ mb)
    (hK : ξ ≫ K' = K ≫ mb) : c₀ ≫ m ≫ c₁.inv = eh ≫ ξ ≫ eh'.inv := by
  rw [← cancel_mono c₁.hom, ← cancel_mono e'.hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hm, reassoc_of% h₀, h₁, Iso.inv_hom_id_assoc, hK]

/-- Comparisons at round maps, as a rearrangement. -/
theorem round_rearrange {Y : Type*} [Category Y] {n₀ n₁ n₂ n₃ l₀ l₁ : Y} {c : n₀ ⟶ n₁}
    {e : n₁ ⟶ n₂} {tt : n₂ ⟶ n₃} {eh : n₀ ⟶ l₀} {K : l₀ ⟶ n₂} {fp : n₃ ⟶ n₃} {Tc : n₃ ⟶ l₁}
    {z : l₁ ⟶ l₁} {t' : l₀ ⟶ l₁} (h : c ≫ e = eh ≫ K) (hp : fp = 𝟙 n₃) (hz : z = 𝟙 l₁)
    (A : K ≫ tt ≫ fp ≫ Tc ≫ z = t') : c ≫ (e ≫ tt) ≫ Tc = eh ≫ t' := by
  subst hp hz A
  simp [reassoc_of% h]

/-- The class at a round map conjugated, as a rearrangement. -/
theorem conj_rearrange {B B' : Type*} [Category B] [Category B'] (G : B ⥤ B') {b₀ b b' b₀' : B}
    {t : b₀ ⟶ b} {q : b ⟶ b'} {t' : b₀' ⟶ b'} [IsIso t'] {m : G.obj b ⟶ G.obj b₀}
    {m' : G.obj b' ⟶ G.obj b₀'} (h : m ≫ G.map t = 𝟙 _) (h' : m' ≫ G.map t' = 𝟙 _) :
    m ≫ G.map (t ≫ q ≫ inv t') = G.map q ≫ m' := by
  rw [G.map_comp, G.map_comp, reassoc_of% h, ← cancel_mono (G.map t'), Category.assoc,
    Category.assoc, h', ← G.map_comp, IsIso.inv_hom_id, G.map_id]

/-- A map of legs conjugated, as a rearrangement. -/
theorem conj_leg {B X Y : Type*} [Category B] [Category X] [Category Y] (Λ : B ⥤ X ⥤ Y)
    {L L' : X ⥤ Y} {b₀ b b' b₀' : B} (e : L ≅ Λ.obj b₀) (e' : L' ≅ Λ.obj b₀') (t : b₀ ⟶ b)
    (q : b ⟶ b') (t' : b₀' ⟶ b') [IsIso t] [IsIso t'] (x : X) :
    ((e ≪≫ Λ.mapIso (asIso t)).hom ≫ Λ.map q ≫ (e' ≪≫ Λ.mapIso (asIso t')).inv).app x ≫
        e'.hom.app x = e.hom.app x ≫ (Λ.map (t ≫ q ≫ inv t')).app x := by
  simp

/-- Two squares side by side. -/
theorem comp_squares₂ {Y : Type*} [Category Y] {a a' b b' c c' : Y} {f : a ⟶ b} {g : b ⟶ c}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'} {fg : a' ⟶ c'}
    (h₁ : f ≫ q = p ≫ f') (h₂ : g ≫ r = q ≫ g') (h : fg = f' ≫ g') :
    (f ≫ g) ≫ r = p ≫ fg := by
  rw [h, Category.assoc, h₂, reassoc_of% h₁]

/-- A natural value, as a rearrangement. -/
theorem value_rearrange {Y : Type*} [Category Y] {a a' b b' c c' : Y} {m : a ⟶ a'} {e : a ⟶ b}
    {e' : a' ⟶ b'} {l : b ⟶ b'} {o : b ⟶ c} {o' : b' ⟶ c'} {v : c ⟶ c'}
    (h₁ : m ≫ e' = e ≫ l) (h₂ : l ≫ o' = o ≫ v) : m ≫ e' ≫ o' = (e ≫ o) ≫ v := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

/-- An operation, as a rearrangement. -/
theorem ops_rearrange {Y : Type*} [Category Y] {n₀ n₁ n₂ l₁ l₂ p₀ z z' : Y} {c : n₀ ⟶ n₁}
    {gf : n₁ ⟶ n₂} {e : n₁ ⟶ l₁} {e' : n₂ ⟶ l₂} {lf : l₁ ⟶ l₂} {θ : l₂ ⟶ z} {cT : l₁ ⟶ p₀}
    {e₀ : n₀ ⟶ p₀} {θ₀ : p₀ ⟶ z'} {o : z' ⟶ z} (hn : gf ≫ e' = e ≫ lf)
    (ho : lf ≫ θ = cT ≫ θ₀ ≫ o) (hc : c ≫ e ≫ cT = e₀) :
    (c ≫ gf) ≫ e' ≫ θ = (e₀ ≫ θ₀) ≫ o := by
  subst hc
  simp [reassoc_of% hn, ho]

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop}

/-- The functor of an isomorphism is an equivalence. -/
theorem DiskFunctor.isEquivalence_map_iso (F : DiskFunctor.{v, u} hC P) {X Y : {D : C // P D}}
    (ι : X.1 ≅ Y.1) : ((F.map X Y).obj ⟨ι.hom⟩).IsEquivalence :=
  (CategoryTheory.Equivalence.mk ((F.map X Y).obj ⟨ι.hom⟩) ((F.map Y X).obj ⟨ι.inv⟩)
    ((F.mapId X).symm ≪≫ F.mapComp ι.hom ι.inv (𝟙 X.1) ι.hom_inv_id)
    ((F.mapComp ι.inv ι.hom (𝟙 Y.1) ι.inv_hom_id).symm ≪≫ F.mapId Y)).isEquivalence_functor

/-- A morphism after an isomorphism acts by an equivalence when it does. -/
theorem DiskFunctor.isEquivalence_map_comp (F : DiskFunctor.{v, u} hC P)
    {X Y Z : {D : C // P D}} (ι : X.1 ≅ Y.1) (a : Y.1 ⟶ Z.1)
    (h : ((F.map Y Z).obj ⟨a⟩).IsEquivalence) :
    ((F.map X Z).obj ⟨ι.hom ≫ a⟩).IsEquivalence :=
  haveI := F.isEquivalence_map_iso ι
  Functor.isEquivalence_of_iso (F.mapComp ι.hom a _ rfl).symm

namespace PlaneModel

variable (D : PlaneModel P) {M : C}

/-- The maps of planes represent all maps of objects. -/
def representatives (hcov : ∀ X : {D : C // P D}, ∃ n, Nonempty ((D.obj n).1 ≅ X.1))
    (hmono : ∀ (W : {D : C // P D}) (w : W.1 ⟶ M), Mono w) :
    DiskFunctor.Representatives P M (Σ n, ((D.obj n).1 ⟶ M)) where
  obj j := D.obj j.1
  incl j := j.2
  mono j := hmono _ j.2
  rep X f := ⟨PlaneProducts.planeCount hcov X, (PlaneProducts.planesOf hcov X).hom ≫ f⟩
  toRep X _ := (PlaneProducts.planesOf hcov X).inv
  toRep_incl X f := (PlaneProducts.planesOf hcov X).inv_hom_id_assoc f
  exists_repHom {X X'} _a f' f w :=
    DiskFunctor.Representatives.exists_hom_of_iso (PlaneProducts.planesOf hcov X).symm
      ((PlaneProducts.planesOf hcov X).inv_hom_id_assoc f)
      ((PlaneProducts.planesOf hcov X').inv_hom_id_assoc f') w

end PlaneModel

/-- What is asked of the tame paths beyond straightening: the configurations straighten, round
families are mapped faithfully and tamely, and paths which become tame after a map are tame. -/
structure RoundModel.Tameness {D : PlaneModel P} {M : C} (hC : ContinuousComp C)
    (R : RoundModel.{vC, uC, uY} D M) (tame : ∀ r (f g : (D.obj r).1 ⟶ M), Path f g → Prop)
    (tamePlanes : ∀ s r (a b : (D.obj s).1 ⟶ (D.obj r).1), Path a b → Prop) : Prop where
  straightening : R.Straightening hC tame tamePlanes
  self : ∀ n, (RoundModel.self D n).Straightening hC (fun s => tamePlanes s n) tamePlanes
  faithful : ∀ r, (FundamentalGroupoid.map (R.map r)).Faithful
  tame_map : ∀ {r} {y y' : R.system.Y r} (δ : Path y y'),
    tame r _ _ (δ.map (R.map r).continuous)
  tame_factor : ∀ {s r} {a b : (D.obj s).1 ⟶ (D.obj r).1} (α : Path a b)
    (f : (D.obj r).1 ⟶ M) {h h' : (D.obj s).1 ⟶ M} (w : a ≫ f = h) (w' : b ≫ f = h'),
    tame s h h' (pathPostcomp hC α f w w') → tamePlanes s r a b α

variable {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {D : PlaneModel P} {A : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier]

namespace PlaneProducts

variable {L : F.LinearStructure k} {Q : PlaneProducts F D A.carrier}
  {E : PresentableLinearCategory.{w, w, w + 1} k}
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {M : C} {R : RoundModel.{vC, uC, uY} D M}
  {σ : DiscSystem.Cocone R.system A.carrier E.carrier k} {hQ : Q.IsUniversal L}
  {tame : ∀ r (f g : (D.obj r).1 ⟶ M), Path f g → Prop}
  {tamePlanes : ∀ s r (a b : (D.obj s).1 ⟶ (D.obj r).1), Path a b → Prop}

namespace Transfer

variable (T : Transfer σ hQ) (H : R.Tameness hC tame tamePlanes)
  (hcov : ∀ X : {D : C // P D}, ∃ n, Nonempty ((D.obj n).1 ≅ X.1))
  (hmono : ∀ (W : {D : C // P D}) (w : W.1 ⟶ M), Mono w) {r s : ℕ}

/-- The legs at maps of planes, as a cocone on the representatives. -/
def planeCocone : (D.representatives hcov hmono).Cocone F E.carrier where
  app j := planeLeg (σ := σ) (hQ := hQ) H.straightening j.2
  iso a w := T.planeCell H.straightening H.self a w
  iso_comp a b c hc ha hb hc' x :=
    T.planeCell_comp H.straightening H.self H.faithful a b c hc hb ha hc' x

/-- The cocone on disks. -/
def sliceCocone : F.SliceCocone M E.carrier :=
  ((D.representatives hcov hmono).restriction F E.carrier).objPreimage
    (T.planeCocone H hcov hmono)

/-- At maps of planes the legs are the given ones. -/
def legIso (g : (D.obj r).1 ⟶ M) :
    (T.sliceCocone H hcov hmono).leg (D.obj r) g ≅
      planeLeg (σ := σ) (hQ := hQ) H.straightening g :=
  let e := ((D.representatives hcov hmono).restriction F E.carrier).objObjPreimageIso
    (T.planeCocone H hcov hmono)
  { hom := e.hom.app ⟨r, g⟩
    inv := e.inv.app ⟨r, g⟩
    hom_inv_id :=
      (DiskFunctor.Representatives.Cocone.comp_app e.hom e.inv ⟨r, g⟩).symm.trans
        (congrArg (fun m => m.app ⟨r, g⟩) e.hom_inv_id)
    inv_hom_id :=
      (DiskFunctor.Representatives.Cocone.comp_app e.inv e.hom ⟨r, g⟩).symm.trans
        (congrArg (fun m => m.app ⟨r, g⟩) e.inv_hom_id) }

theorem cell_legIso (a : (D.obj s).1 ⟶ (D.obj r).1) {g : (D.obj r).1 ⟶ M}
    {h : (D.obj s).1 ⟶ M} (w : a ≫ g = h) (x : F.obj (D.obj s)) :
    ((T.sliceCocone H hcov hmono).cell a g h w).hom.app x ≫
        (T.legIso H hcov hmono g).hom.app (((F.map (D.obj s) (D.obj r)).obj ⟨a⟩).obj x) =
      (T.legIso H hcov hmono h).hom.app x ≫
        (T.planeCell H.straightening H.self a w).hom.app x :=
  (congr_app ((((D.representatives hcov hmono).restriction F E.carrier).objObjPreimageIso
    (T.planeCocone H hcov hmono)).hom.comm (i := ⟨s, h⟩) (j := ⟨r, g⟩) a w) x).symm

theorem isLinearLeg_sliceCocone (X : {D : C // P D}) (f : X.1 ⟶ M) :
    L.IsLinearLeg ((T.sliceCocone H hcov hmono).leg X f) :=
  (((isLinearLeg_planeLeg (σ := σ) (hQ := hQ) H.straightening _).of_iso
      (T.legIso H hcov hmono _).symm).map_comp (planesOf hcov X).inv).of_iso
    ((T.sliceCocone H hcov hmono).cell (planesOf hcov X).inv ((planesOf hcov X).hom ≫ f) f
      ((planesOf hcov X).inv_hom_id_assoc f)).symm

include H in
/-- The chosen family at a round map is joined to the given one. -/
theorem exists_roundLift (y : R.system.Y r) :
    ∃ t : FundamentalGroupoid.mk (RoundModel.round H.straightening (R.map r y)) ⟶ ⟨y⟩,
      RoundModel.roundClass H.straightening (R.map r y) ≫
        (FundamentalGroupoid.map (R.map r)).map t = 𝟙 _ :=
  RoundModel.exists_lift_class H.straightening (RoundModel.isTameClass_roundClass _ _)
    (IsTameClass.refl H.straightening.refl _)

/-- The leg at a round map is the linear functor of its family. -/
def roundLegIso (y : R.system.Y r) :
    (T.sliceCocone H hcov hmono).leg (D.obj r) (R.map r y) ≅ (orbitLeg σ hQ r).obj ⟨y⟩ :=
  T.legIso H hcov hmono (R.map r y) ≪≫
    (orbitLeg σ hQ r).mapIso (asIso (exists_roundLift H y).choose)

theorem cell_roundLegIso (c : DiscConfiguration s r) (y : R.system.Y r) (x : F.obj (D.obj s)) :
    ((T.sliceCocone H hcov hmono).cell (D.hom c) (R.map r y) (R.map s (R.system.pre c y))
        (R.map_pre c y).symm).hom.app x ≫
        (T.roundLegIso H hcov hmono y).hom.app
          (((F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩).obj x) ≫ (T.cell c y).hom.app x =
      (T.roundLegIso H hcov hmono (R.system.pre c y)).hom.app x := by
  let t := (exists_roundLift H y).choose
  let t' := (exists_roundLift H (R.system.pre c y)).choose
  have hv : RoundModel.roundClass H.straightening (R.map s (R.system.pre c y)) ≫
      (FundamentalGroupoid.map (R.map s)).map t' =
        R.compose hC (𝟙 (FundamentalGroupoid.mk (D.hom c)))
          (RoundModel.roundClass H.straightening (R.map r y) ≫
            (FundamentalGroupoid.map (R.map r)).map t) (R.map_pre c y).symm rfl := by
    refine ((exists_roundLift H (R.system.pre c y)).choose_spec.trans ?_)
    refine Eq.trans ?_ (congrArg (fun u => R.compose hC (𝟙 (FundamentalGroupoid.mk (D.hom c))) u
      (R.map_pre c y).symm rfl) (exists_roundLift H y).choose_spec.symm)
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => R.map_pre c y) :
      Path.refl (R.map s (R.system.pre c y)) = compPath hC (Path.refl (D.hom c))
        (Path.refl (R.map r y)) (R.map_pre c y).symm (R.map_pre c y).symm)
  have A := T.planeCell_spec H.straightening H.self H.faithful (D.hom c) (R.map_pre c y).symm t
    (𝟙 _) (IsTameClass.refl (H.self r).refl _) rfl t' hv x
  exact round_rearrange (T.cell_legIso H hcov hmono (D.hom c) (R.map_pre c y).symm x)
    ((((orbitLeg σ hQ r).obj ⟨y⟩).congr_map (congr_app
      ((F.map (D.obj s) (D.obj r)).map_id ⟨D.hom c⟩) x)).trans
        (((orbitLeg σ hQ r).obj ⟨y⟩).map_id _))
    (congr_app ((orbitLeg σ hQ s).map_id _) x) A

variable (S : F.ShrinkSystem M)

/-- The cocone on disks with its action. -/
def pathCocone : F.PathCocone M E.carrier :=
  ⟨T.sliceCocone H hcov S.mono, S.pathAction (T.sliceCocone H hcov S.mono)⟩

/-- A path of families near an object over `M` acts as the linear functors. -/
theorem move_near {W : {D : C // P D}} (w : W.1 ⟶ M) (i : S.Idx (D.obj r)) {y y' : R.system.Y r}
    (δ : Path y y') (hδ : ∀ t, R.map r (δ t) ∈ (S.shrink (D.obj r) i).near W w) :
    (T.pathCocone H hcov S).action.move (D.obj r) (δ.map (R.map r).continuous) ≫
        (T.roundLegIso H hcov S.mono y').hom =
      (T.roundLegIso H hcov S.mono y).hom ≫
        (orbitLeg σ hQ r).map (Path.Homotopic.Quotient.mk δ : FundamentalGroupoid.mk y ⟶ ⟨y'⟩) := by
  let G := T.pathCocone H hcov S
  let sh := S.shrink (D.obj r) i
  let ι := planesOf hcov sh.src
  let κ := planesOf hcov W
  let b := ι.hom ≫ sh.incl
  have hb : ((F.map (D.obj _) (D.obj r)).obj ⟨b⟩).IsEquivalence :=
    F.isEquivalence_map_comp ι sh.incl sh.isEquivalence
  let γ := δ.map (R.map r).continuous
  let α := pathPrecomp hC ι.hom
    (pathPostcomp hC (sh.liftPath W w γ hδ) κ.inv rfl rfl) rfl rfl
  have hα : ∀ t, α t ≫ κ.hom ≫ w = b ≫ γ t := fun t => by
    change (ι.hom ≫ sh.lift W w ⟨γ t, hδ t⟩ ≫ κ.inv) ≫ κ.hom ≫ w = _
    simp only [Category.assoc, κ.inv_hom_id_assoc, sh.lift_comp, b]
  have w₀ : _ ≫ κ.hom ≫ w = b ≫ R.map r y :=
    (congrArg (· ≫ κ.hom ≫ w) α.source).symm.trans
      ((hα 0).trans (congrArg (b ≫ ·) γ.source))
  have w₁ : _ ≫ κ.hom ≫ w = b ≫ R.map r y' :=
    (congrArg (· ≫ κ.hom ≫ w) α.target).symm.trans
      ((hα 1).trans (congrArg (b ≫ ·) γ.target))
  have hpath : pathPrecomp hC b γ rfl rfl = pathPostcomp hC α (κ.hom ≫ w) w₀ w₁ :=
    Path.ext (funext fun t => (hα t).symm)
  have htame := H.straightening.precomp b rfl rfl (H.tame_map δ)
  have hαt := H.tame_factor α (κ.hom ≫ w) w₀ w₁ (hpath ▸ htame)
  obtain ⟨ξ, hξ⟩ := RoundModel.exists_lift_class H.straightening
    (RoundModel.isTameClass_roundClass H.straightening (b ≫ R.map r y))
    (IsTameClass.comp H.straightening.trans ⟨_, htame, rfl⟩
      (RoundModel.isTameClass_roundClass H.straightening (b ≫ R.map r y')))
  let q : FundamentalGroupoid.mk y ⟶ ⟨y'⟩ := Path.Homotopic.Quotient.mk δ
  let t := (exists_roundLift H y).choose
  let t' := (exists_roundLift H y').choose
  let u := t ≫ q ≫ inv t'
  have hu : RoundModel.roundClass H.straightening (R.map r y) ≫
      (FundamentalGroupoid.map (R.map r)).map u =
        Path.Homotopic.Quotient.mk γ ≫ RoundModel.roundClass H.straightening (R.map r y') :=
    conj_rearrange (FundamentalGroupoid.map (R.map r)) (t := t) (q := q) (t' := t')
      (exists_roundLift H y).choose_spec (exists_roundLift H y').choose_spec
  have N₁ := fun x => T.planeCell_natural H.straightening H.self H.faithful (rfl : b ≫ _ = _)
    (rfl : b ≫ _ = _) (𝟙 _) (IsTameClass.refl (H.self r).refl _) u _ hu ξ
    (hξ.trans (congrArg (· ≫ _) (compClass_id_left hC b γ rfl rfl).symm)) x
  let rw' := RoundModel.roundClass H.straightening (κ.hom ≫ w)
  have N₂ := fun x => T.planeCell_natural H.straightening H.self H.faithful w₀ w₁
    (Path.Homotopic.Quotient.mk α) ⟨_, hαt, rfl⟩ (𝟙 _) (𝟙 _)
    ((congrArg (rw' ≫ ·) ((FundamentalGroupoid.map _).map_id _)).trans
      ((Category.comp_id rw').trans (Category.id_comp rw').symm)) ξ
    (hξ.trans (congrArg (· ≫ _) ((congrArg Path.Homotopic.Quotient.mk hpath).trans
      (compClass_id_right hC α (κ.hom ≫ w) w₀ w₁).symm))) x
  let e := T.roundLegIso H hcov S.mono y
  let e' := T.roundLegIso H hcov S.mono y'
  suffices hφ : G.action.move (D.obj r) γ =
      e.hom ≫ (orbitLeg σ hQ r).map q ≫ e'.inv from
    (Iso.eq_comp_inv e').1 (hφ.trans (Category.assoc _ _ _).symm)
  apply G.cocone.push_injective b rfl rfl
  change G.cocone.push _ _ _ _ = G.cocone.push _ _ _ _
  rw [← G.action.move_precomp b γ rfl rfl, hpath, G.action.move_postcomp]
  ext x
  refine (G.cocone.act_app α (κ.hom ≫ w) w₀ w₁ x).trans ?_
  refine Eq.trans ?_ (G.cocone.push_app b _ rfl rfl x).symm
  refine (push_rearrange (c₁ := (G.cocone.cell _ _ _ w₁).app x)
    (e' := (T.legIso H hcov S.mono (κ.hom ≫ w)).app _)
    (eh' := (T.legIso H hcov S.mono (b ≫ R.map r y')).app x)
    (T.cell_legIso H hcov S.mono _ w₀ x) (T.cell_legIso H hcov S.mono _ w₁ x)
    ((T.legIso H hcov S.mono (κ.hom ≫ w)).hom.naturality
      (((F.map _ _).map (Path.Homotopic.Quotient.mk α)).app x))
    ((N₂ x).trans (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (congr_app
      ((orbitLeg σ hQ _).map_id _) _)).trans (Category.id_comp _))))).trans
    (push_rearrange (c₁ := (G.cocone.cell b _ _ rfl).app x)
      (e' := (T.legIso H hcov S.mono (R.map r y')).app _)
      (eh' := (T.legIso H hcov S.mono (b ≫ R.map r y')).app x)
      (T.cell_legIso H hcov S.mono b rfl x) (T.cell_legIso H hcov S.mono b rfl x)
      (conj_leg (orbitLeg σ hQ r) (T.legIso H hcov S.mono (R.map r y))
        (T.legIso H hcov S.mono (R.map r y')) t q t' _)
      ((N₁ x).trans (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (((orbitLeg σ hQ r).obj _).congr_map
        (congr_app ((F.map _ _).map_id _) x) |>.trans (((orbitLeg σ hQ r).obj _).map_id _))).trans
          (Category.comp_id _))))).symm

/-- The paths of families act as the linear functors. -/
theorem move_roundLegIso {y y' : R.system.Y r} (δ : Path y y') :
    (T.pathCocone H hcov S).action.move (D.obj r) (δ.map (R.map r).continuous) ≫
        (T.roundLegIso H hcov S.mono y').hom =
      (T.roundLegIso H hcov S.mono y).hom ≫
        (orbitLeg σ hQ r).map (Path.Homotopic.Quotient.mk δ : FundamentalGroupoid.mk y ⟶ ⟨y'⟩) := by
  let G := T.pathCocone H hcov S
  let i := S.base (D.obj r)
  suffices main : ∀ (y y' : R.system.Y r) (c : Path.Homotopic.Quotient y y') (δ : Path y y'),
      Path.Homotopic.Quotient.mk δ = c →
        G.action.move (D.obj r) (δ.map (R.map r).continuous) ≫
            (T.roundLegIso H hcov S.mono y').hom =
          (T.roundLegIso H hcov S.mono y).hom ≫ (orbitLeg σ hQ r).map
            (Path.Homotopic.Quotient.mk δ : FundamentalGroupoid.mk y ⟶ ⟨y'⟩) from
    main y y' _ δ rfl
  intro y y' c
  refine Canon.PathClass.induction_of_local
    (U := fun p : Σ W : {D : C // P D}, (W.1 ⟶ M) =>
      R.map r ⁻¹' ((S.shrink (D.obj r) i).near p.1 p.2 : Set ((D.obj r).1 ⟶ M)))
    (fun p => ((S.shrink (D.obj r) i).near p.1 p.2).isOpen.preimage (R.map r).continuous)
    (fun z => S.exists_near i (R.map r z))
    (R := fun y y' c => ∀ δ : Path y y', Path.Homotopic.Quotient.mk δ = c →
      G.action.move (D.obj r) (δ.map (R.map r).continuous) ≫
          (T.roundLegIso H hcov S.mono y').hom =
        (T.roundLegIso H hcov S.mono y).hom ≫ (orbitLeg σ hQ r).map
          (Path.Homotopic.Quotient.mk δ : FundamentalGroupoid.mk y ⟶ ⟨y'⟩)) ?_ ?_ c
  · intro x₁ x₂ x₃ c₁ c₂ h₁ h₂ δ hδ
    induction c₁ using Path.Homotopic.Quotient.ind with | mk q₁ =>
    induction c₂ using Path.Homotopic.Quotient.ind with | mk q₂ =>
    rw [← Path.Homotopic.Quotient.mk_trans] at hδ
    have hh := Path.Homotopic.Quotient.exact hδ
    rw [G.action.move_congr _ (hh.map (R.map r)), Path.map_trans, G.action.move_trans]
    refine comp_squares₂ (h₁ q₁ rfl) (h₂ q₂ rfl) ?_
    exact (congrArg _ (hδ.trans (Path.Homotopic.Quotient.mk_trans q₁ q₂))).trans
      ((orbitLeg σ hQ r).map_comp _ _)
  · intro p x₁ x₂ q hq δ hδ
    have hh := Path.Homotopic.Quotient.exact hδ
    rw [G.action.move_congr _ (hh.map (R.map r))]
    exact (T.move_near H hcov S p.2 i q fun t => hq ⟨t, rfl⟩).trans
      (congrArg (fun b => _ ≫ (orbitLeg σ hQ r).map b) hδ.symm)

/-- The values of the read cocone are the given ones. -/
def valueIso (hl : Q.Laws) (r : ℕ) :
    (cocone R hQ hl (T.pathCocone H hcov S)
        fun X f => T.isLinearLeg_sliceCocone H hcov S.mono X f).value r ≅ σ.value r :=
  NatIso.ofComponents (fun y => Functor.isoWhiskerLeft (Q.mult r)
    (T.roundLegIso H hcov S.mono y.as) ≪≫ (orbitLegIso σ hQ r).app y) <| by
    rintro y y' ⟨δ⟩
    refine NatTrans.ext (funext fun X => ?_)
    exact value_rearrange (congr_app (T.move_roundLegIso H hcov S δ) ((Q.mult r).obj X))
      (congr_app ((orbitLegIso σ hQ r).hom.naturality
        (X := y) (Y := y') (Path.Homotopic.Quotient.mk δ)) X)

/-- With a choice of comparisons, the given cocone is read from a cocone on disks with linear
legs. -/
theorem exists_iso_cocone (hl : Q.Laws) (T : Transfer σ hQ) (H : R.Tameness hC tame tamePlanes)
    (hcov : ∀ X : {D : C // P D}, ∃ n, Nonempty ((D.obj n).1 ≅ X.1)) (S : F.ShrinkSystem M) :
    ∃ (G : F.PathCocone M E.carrier) (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)),
      Nonempty (cocone R hQ hl G hG ≅ σ) := by
  refine ⟨T.pathCocone H hcov S, fun X f => T.isLinearLeg_sliceCocone H hcov S.mono X f,
    ⟨DiscSystem.Cocone.toIso
      { iso := T.valueIso H hcov S hl
        relabel_comm := fun {r} τ => NatTrans.ext (funext fun y => NatTrans.ext (funext fun X =>
          ops_rearrange ((T.roundLegIso H hcov S.mono y.as).hom.naturality
              ((Q.relabel τ).hom.app X))
            (T.cell_relabel τ y.as X).symm
            (T.cell_roundLegIso H hcov S.mono (DiscConfiguration.relabel τ) y.as
              ((Q.mult r).obj (X ∘ τ)))))
        fuse_comm := fun r => NatTrans.ext (funext fun y => NatTrans.ext (funext fun X =>
          ops_rearrange ((T.roundLegIso H hcov S.mono y.as).hom.naturality
              ((Q.fuse r).hom.app X))
            (T.cell_pair y.as X).symm
            (T.cell_roundLegIso H hcov S.mono (DiscConfiguration.pair r) y.as
              ((Q.mult (r + 2)).obj X))))
        unit_comm := fun r => NatTrans.ext (funext fun y => NatTrans.ext (funext fun X =>
          ops_rearrange ((T.roundLegIso H hcov S.mono y.as).hom.naturality
              ((Q.unit r).hom.app X))
            (T.cell_drop y.as X).symm
            (T.cell_roundLegIso H hcov S.mono (DiscConfiguration.drop r) y.as
              ((Q.mult r).obj X)))) }⟩⟩

end Transfer

variable (hQ) (hl : Q.Laws)

/-- Every cocone on a round model is read from a cocone on disks with linear legs. -/
theorem exists_iso_cocone (H : R.Tameness hC tame tamePlanes) (S : F.ShrinkSystem M)
    (hcov : ∀ X : {D : C // P D}, ∃ n, Nonempty ((D.obj n).1 ≅ X.1)) (e₁ : R.system.Y 1)
    (hgen : ∀ (r : ℕ) (y : R.system.Y r), ∃ c : DiscConfiguration r 1,
      Joined (R.system.pre c e₁) y)
    (σ : DiscSystem.Cocone R.system A.carrier E.carrier k) :
    ∃ (G : F.PathCocone M E.carrier) (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)),
      Nonempty (cocone R hQ hl G hG ≅ σ) :=
  let ⟨T⟩ := nonempty_transfer σ hQ hl e₁ hgen
  Transfer.exists_iso_cocone hl T H hcov S

end PlaneProducts

end FactorizationHomology.Bridge

end
