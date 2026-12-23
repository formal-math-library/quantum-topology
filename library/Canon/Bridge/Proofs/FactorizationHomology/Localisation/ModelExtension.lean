/-
A functor that fills glued models, at each model and at their overlaps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ImageLegs
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Choice
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.AnchorIso
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.GluingModels

/-!
# Fillers of glued models

Let a functor out of the value at `M` fill the glued cocone of models over `M`.  At each model its
composite with the map of the model then agrees with the functor of the model on the objects of
the class over the model, and at the images of these objects in an overlap the gluing of the
models is the comparison of the two composites.

* `DiskFunctor.GluingModels.memberCoconeIso`: the agreement at a model.
* `DiskFunctor.GluingModels.overlapHom`: the comparison of the composites at an overlap.
* `DiskFunctor.GluingModels.glue_app_eq`: it is the gluing, at the images of the class.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.GluingModels

universe wι vE uE w vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P} {P₀ : C → Prop}
  {h₀ : ∀ X, P₀ X → P X} {M : C} {E : Type uE} [Category.{vE} E] {ι : Type wι} [LinearOrder ι]
  (G : F.GluingModels P₀ M E ι) {hM : P M} {Φ : F.obj ⟨M, hM⟩ ⥤ E}
  {hId : ∀ X Y : C, Continuous fun f : X ⟶ Y => (𝟭 C).map f}

/-- The objects of the class over an object, as a cocone of its value. -/
abbrev classTaut (hId : ∀ X Y : C, Continuous fun f : X ⟶ Y => (𝟭 C).map f)
    (h₀ : ∀ X, P₀ X → P X) (X : {X : C // P X}) :=
  PathCocone.comapCocone (hC := hC) (P := P₀) (𝟭 C) hId h₀ (F.tautSliceCocone X)

variable {cover : ∀ D, DeformationCover (G.mem D)}
  (ε : PathCocone.postcompCocone (classTaut hId h₀ ⟨M, hM⟩) Φ ≅
    (G.localCocones (h₀ := h₀) hId cover).pathCocone.cocone)

/-- The composite with the map of a model. -/
abbrev inclLeg (Φ : F.obj ⟨M, hM⟩ ⥤ E) (i : ι) : F.obj (G.one i) ⥤ E :=
  (F.map (G.one i) ⟨M, hM⟩).obj ⟨G.incl i⟩ ⋙ Φ

/-- The composite agrees with the functor of the model at a factorisation through it. -/
def liftIso (i : ι) (D : {X : C // P₀ X}) (f : D.1 ⟶ M) (h : f ∈ G.mem D i) :
    (F.map ⟨D.1, h₀ D.1 D.2⟩ (G.one i)).obj ⟨G.lift ⟨f, h⟩⟩ ⋙ G.inclLeg Φ i ≅
      (G.sys h₀ D i).obj ⟨⟨f, h⟩⟩ :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩) (D'' := ⟨M, hM⟩)
      (G.lift ⟨f, h⟩) (G.incl i) f (G.lift_comp ⟨f, h⟩)).symm Φ ≪≫
      { hom := ε.hom.app D f
        inv := ε.inv.app D f
        hom_inv_id := (SliceCocone.comp_app ε.hom ε.inv D f).symm.trans
          (congrArg (fun m : _ ⟶ _ => SliceCocone.Hom.app m D f) ε.hom_inv_id)
        inv_hom_id := (SliceCocone.comp_app ε.inv ε.hom D f).symm.trans
          (congrArg (fun m : _ ⟶ _ => SliceCocone.Hom.app m D f) ε.inv_hom_id) } ≪≫
        (G.localCocones (h₀ := h₀) hId cover).legIso D i f h

theorem liftIso_hom_app (i : ι) (D : {X : C // P₀ X}) (f : D.1 ⟶ M) (h : f ∈ G.mem D i)
    (x : F.obj ⟨D.1, h₀ D.1 D.2⟩) :
    (G.liftIso ε i D f h).hom.app x =
      Φ.map ((F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩) (D'' := ⟨M, hM⟩)
        (G.lift ⟨f, h⟩) (G.incl i) f (G.lift_comp ⟨f, h⟩)).inv.app x) ≫
        (ε.hom.app D f).app x ≫
          ((G.localCocones (h₀ := h₀) hId cover).legIso D i f h).hom.app x :=
  Category.id_comp _

/-- The composite agrees with the functor of the model at an object over the model. -/
def memberIso (i : ι) (D : {X : C // P₀ X}) (a : D.1 ⟶ (G.one i).1) :
    (F.map ⟨D.1, h₀ D.1 D.2⟩ (G.one i)).obj ⟨a⟩ ⋙ G.inclLeg Φ i ≅
      (F.map ⟨D.1, h₀ D.1 D.2⟩ (G.one i)).obj ⟨a⟩ ⋙ G.leg i :=
  G.lift_eq ⟨a ≫ G.incl i, a, rfl⟩ rfl ▸ G.liftIso ε i D (a ≫ G.incl i) ⟨a, rfl⟩

theorem memberIso_eq (i : ι) (D : {X : C // P₀ X}) {f : D.1 ⟶ M} (h : f ∈ G.mem D i)
    (x : F.obj ⟨D.1, h₀ D.1 D.2⟩) :
    (G.memberIso ε i D (G.lift ⟨f, h⟩)).hom.app x = (G.liftIso ε i D f h).hom.app x := by
  have key : ∀ (a : D.1 ⟶ (G.one i).1) (g : D.1 ⟶ M) (hg : g ∈ G.mem D i)
      (hb : G.lift ⟨g, hg⟩ = a) (hfg : f = g),
      (hb ▸ G.liftIso ε i D g hg :
        (F.map ⟨D.1, h₀ D.1 D.2⟩ (G.one i)).obj ⟨a⟩ ⋙ G.inclLeg Φ i ≅
          (F.map ⟨D.1, h₀ D.1 D.2⟩ (G.one i)).obj ⟨a⟩ ⋙ G.leg i).hom.app x =
        (show (G.lift ⟨f, h⟩ = a) from by subst hfg; exact hb) ▸
          (G.liftIso ε i D f h).hom.app x := by
    intro a g hg hb hfg
    subst hfg hb
    rfl
  exact key _ _ _ _ (G.lift_comp ⟨f, h⟩).symm

/-- **The agreement at a model.** -/
def memberCoconeIso (i : ι) :
    PathCocone.postcompCocone (classTaut hId h₀ (G.one i)) (G.inclLeg Φ i) ≅
      PathCocone.postcompCocone (classTaut hId h₀ (G.one i)) (G.leg i) :=
  SliceCocone.isoMk (fun D a => G.memberIso ε i D a) fun {D D'} b a' a w => by
    obtain ⟨f', hf', rfl⟩ : ∃ (f' : D'.1 ⟶ M) (h : f' ∈ G.mem D' i), G.lift ⟨f', h⟩ = a' :=
      ⟨_, ⟨a', rfl⟩, G.lift_eq ⟨a' ≫ G.incl i, a', rfl⟩ rfl⟩
    obtain ⟨f, hf, rfl⟩ : ∃ (f : D.1 ⟶ M) (h : f ∈ G.mem D i), G.lift ⟨f, h⟩ = a :=
      ⟨_, ⟨a, rfl⟩, G.lift_eq ⟨a ≫ G.incl i, a, rfl⟩ rfl⟩
    have hw : b ≫ f' = f := (congrArg (b ≫ ·) (G.lift_comp ⟨f', hf'⟩)).symm.trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G.incl i) w).trans (G.lift_comp ⟨f, hf⟩)))
    refine NatTrans.ext (funext fun x => ?_)
    have hε := NatTrans.congr_app (ε.hom.comm b f' f hw) x
    have hL := NatTrans.congr_app
      ((G.localCocones (h₀ := h₀) hId cover).cell_legIso b i f' hf' f hf hw) x
    have hA := F.mapComp_assoc (D₀ := ⟨D.1, h₀ D.1 D.2⟩) (D₁ := ⟨D'.1, h₀ D'.1 D'.2⟩)
      (D₂ := G.one i) (D₃ := ⟨M, hM⟩) b (G.lift ⟨f', hf'⟩) (G.incl i) (G.lift ⟨f, hf⟩) f' f w
      (G.lift_comp ⟨f', hf'⟩) (G.lift_comp ⟨f, hf⟩) hw x
    exact chain Φ (G.leg i) ((F.map (G.one i) ⟨M, hM⟩).obj ⟨G.incl i⟩)
      ((F.mapComp _ _ _ _).app x) ((F.mapComp _ _ _ _).app _) hA hε hL
      ((G.memberIso_eq ε i D hf x).trans (G.liftIso_hom_app ε i D f hf x))
      ((G.memberIso_eq ε i D' hf' _).trans (G.liftIso_hom_app ε i D' f' hf' _))
where
  /-- The equation at a factorisation over a model. -/
  chain {U V : Type (w + 1)} [Category.{w} U] [Category.{w} V] (Φ : V ⥤ E) (L : U ⥤ E) (I : U ⥤ V)
      {y y' : U} {m m' : V} (i₁ : m ≅ I.obj y) (i₂ : m' ≅ I.obj y') {p : y ⟶ y'} {q : m ⟶ m'}
      {e e' : E} {ε₁ : Φ.obj m ⟶ e} {ε₂ : Φ.obj m' ⟶ e'} {c : e ⟶ e'} {l₁ : e ⟶ L.obj y}
      {l₂ : e' ⟶ L.obj y'} {u : Φ.obj (I.obj y) ⟶ L.obj y}
      {u' : Φ.obj (I.obj y') ⟶ L.obj y'}
      (hA : i₁.hom ≫ I.map p = q ≫ i₂.hom) (hε : ε₁ ≫ c = (Φ.map q ≫ 𝟙 _) ≫ ε₂)
      (hL : c ≫ l₂ = l₁ ≫ L.map p) (hu : u = Φ.map i₁.inv ≫ ε₁ ≫ l₁)
      (hu' : u' = Φ.map i₂.inv ≫ ε₂ ≫ l₂) :
      u ≫ L.map p ≫ 𝟙 _ = (Φ.map (I.map p) ≫ 𝟙 _) ≫ u' := by
    subst hu hu'
    simp only [Category.comp_id, Category.assoc] at hε ⊢
    have e : I.map p ≫ i₂.inv = i₁.inv ≫ q := by
      rw [Iso.eq_inv_comp, reassoc_of% hA, Iso.hom_inv_id, Category.comp_id]
    rw [← hL, reassoc_of% hε, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, e]

/-- The comparison of the two composites at an overlap, for given agreements at the models. -/
def overlapHom {i j : ι} (h : i < j) (ζi : G.inclLeg Φ i ≅ G.leg i)
    (ζj : G.inclLeg Φ j ≅ G.leg j) :
    (F.map (G.two i j h) (G.one i)).obj ⟨G.fst i j h⟩ ⋙ G.leg i ⟶
      (F.map (G.two i j h) (G.one j)).obj ⟨G.snd i j h⟩ ⋙ G.leg j where
  app y := ζi.inv.app _ ≫
    Φ.map ((F.mapComp (D'' := ⟨M, hM⟩) (G.fst i j h) (G.incl i) _ rfl).inv.app y ≫
      (F.mapComp (D'' := ⟨M, hM⟩) (G.snd i j h) (G.incl j) _ (G.square i j h).symm).hom.app y) ≫
      ζj.hom.app _
  naturality {y y'} g := by
    have h₁ := ζi.inv.naturality (((F.map (G.two i j h) (G.one i)).obj ⟨G.fst i j h⟩).map g)
    have h₂ := (F.mapComp (D'' := ⟨M, hM⟩) (G.fst i j h) (G.incl i) _ rfl).inv.naturality g
    have h₃ := (F.mapComp (D'' := ⟨M, hM⟩) (G.snd i j h) (G.incl j) _
      (G.square i j h).symm).hom.naturality g
    have h₄ := ζj.hom.naturality (((F.map (G.two i j h) (G.one j)).obj ⟨G.snd i j h⟩).map g)
    simp only [Functor.comp_map, Functor.comp_obj, Category.assoc] at h₁ h₂ h₃ h₄ ⊢
    rw [reassoc_of% h₁, ← Functor.map_comp_assoc, reassoc_of% h₂, h₃, ← Category.assoc
      ((F.mapComp _ _ _ _).inv.app y), Functor.map_comp_assoc, h₄]

/-- **At the images of the class the gluing is this comparison.** -/
theorem glue_app_eq {i j : ι} (h : i < j) (ζi : G.inclLeg Φ i ≅ G.leg i)
    (ζj : G.inclLeg Φ j ≅ G.leg j)
    (hi : ∀ D a x, ζi.hom.app (((classTaut hId h₀ (G.one i)).leg D a).obj x) =
      ((G.memberCoconeIso ε i).hom.app D a).app x)
    (hj : ∀ D a x, ζj.hom.app (((classTaut hId h₀ (G.one j)).leg D a).obj x) =
      ((G.memberCoconeIso ε j).hom.app D a).app x)
    (D : {X : C // P₀ X}) (d : D.1 ⟶ (G.two i j h).1) (x : F.obj ⟨D.1, h₀ D.1 D.2⟩) :
    (G.glue i j h).hom.app (((F.map ⟨D.1, h₀ D.1 D.2⟩ (G.two i j h)).obj ⟨d⟩).obj x) =
      (G.overlapHom h ζi ζj).app
        (((F.map ⟨D.1, h₀ D.1 D.2⟩ (G.two i j h)).obj ⟨d⟩).obj x) := by
  let f := d ≫ G.fst i j h ≫ G.incl i
  have mi : f ∈ G.mem D i := ⟨d ≫ G.fst i j h, Category.assoc _ _ _⟩
  have mj : f ∈ G.mem D j := ⟨d ≫ G.snd i j h, (Category.assoc _ _ _).trans
    (congrArg (d ≫ ·) (G.square i j h).symm)⟩
  have ei : d ≫ G.fst i j h = G.lift ⟨f, mi⟩ := (G.lift_eq _ (Category.assoc _ _ _)).symm
  have ej : d ≫ G.snd i j h = G.lift ⟨f, mj⟩ :=
    (G.lift_eq _ ((Category.assoc _ _ _).trans (congrArg (d ≫ ·) (G.square i j h).symm))).symm
  have hcmp := NatTrans.congr_app
    ((G.localCocones (h₀ := h₀) hId cover).legIso_compare D i j f mi mj) x
  have hc : ((G.localCocones (h₀ := h₀) hId cover).sys D).compare i j f mi mj =
      (glueAt (G.glue i j h) (D := ⟨D.1, h₀ D.1 D.2⟩) d _ _ ei ej).hom := by
    have e := G.common_eq h mi mj ei
    change (G.compareAll h₀ f ⟨i, mi⟩ ⟨j, mj⟩).hom = _
    rw [compareAll, orderIso_of_lt _ _ (i := (⟨i, mi⟩ : {l : ι // f ∈ G.mem D l}))
      (j := ⟨j, mj⟩) h, compareLt]
    congr 2
  rw [hc] at hcmp
  have hA := F.mapComp_assoc (D₀ := ⟨D.1, h₀ D.1 D.2⟩) (D₁ := G.two i j h) (D₂ := G.one i)
    (D₃ := ⟨M, hM⟩) d (G.fst i j h) (G.incl i) _ _ f ei rfl (G.lift_comp ⟨f, mi⟩) rfl x
  have hB := F.mapComp_assoc (D₀ := ⟨D.1, h₀ D.1 D.2⟩) (D₁ := G.two i j h) (D₂ := G.one j)
    (D₃ := ⟨M, hM⟩) d (G.snd i j h) (G.incl j) _ _ f ej (G.square i j h).symm
    (G.lift_comp ⟨f, mj⟩) rfl x
  exact chain Φ (G.leg i) (G.leg j) ((F.map (G.one i) ⟨M, hM⟩).obj ⟨G.incl i⟩)
    ((F.map (G.one j) ⟨M, hM⟩).obj ⟨G.incl j⟩) ζi ζj ((F.mapComp _ _ _ ei).app x)
    ((F.mapComp _ _ _ ej).app x) ((F.mapComp _ _ _ _).app x) ((F.mapComp _ _ _ _).app x)
    ((F.mapComp _ _ _ _).app _) ((F.mapComp _ _ _ _).app _) hA hB hcmp
    ((hi D _ x).trans ((G.memberIso_eq ε i D mi x).trans (G.liftIso_hom_app ε i D f mi x)))
    ((hj D _ x).trans ((G.memberIso_eq ε j D mj x).trans (G.liftIso_hom_app ε j D f mj x)))
where
  /-- The equation at an overlap. -/
  chain {U V W : Type (w + 1)} [Category.{w} U] [Category.{w} V] [Category.{w} W] (Φ : W ⥤ E)
      (L : U ⥤ E) (R : V ⥤ E) (I : U ⥤ W) (J : V ⥤ W) (ζ : I ⋙ Φ ≅ L) (ξ : J ⋙ Φ ≅ R)
      {a a' : U} {b b' : V} {m t : W} (ca : a ≅ a') (cb : b ≅ b') (mA : m ≅ I.obj a)
      (mB : m ≅ J.obj b) (mS : t ≅ I.obj a') (mT : t ≅ J.obj b') {r : m ⟶ t}
      {e : E} {εf : Φ.obj m ⟶ e} {li : e ⟶ L.obj a} {lj : e ⟶ R.obj b}
      {g : L.obj a' ⟶ R.obj b'}
      (hA : mA.hom ≫ I.map ca.hom = r ≫ mS.hom) (hB : mB.hom ≫ J.map cb.hom = r ≫ mT.hom)
      (hc : li ≫ L.map ca.hom ≫ g ≫ R.map cb.inv = lj)
      (hi : ζ.hom.app a = Φ.map mA.inv ≫ εf ≫ li) (hj : ξ.hom.app b = Φ.map mB.inv ≫ εf ≫ lj) :
      g = ζ.inv.app a' ≫ Φ.map (mS.inv ≫ mT.hom) ≫ ξ.hom.app b' := by
    subst hc
    have n₁ := ζ.hom.naturality ca.hom
    have n₂ := ξ.hom.naturality cb.hom
    simp only [Functor.comp_map] at n₁ n₂
    rw [← cancel_epi (ζ.hom.app a'), Iso.hom_inv_id_app_assoc,
      ← cancel_epi (Φ.map (I.map ca.hom)), reassoc_of% n₁, hi, Category.assoc, Category.assoc]
    have n₂' : Φ.map (J.map cb.hom) ≫ ξ.hom.app b' =
        Φ.map mB.inv ≫ εf ≫ li ≫ L.map ca.hom ≫ g := by
      rw [n₂, hj]
      simp
    have e : I.map ca.hom ≫ mS.inv ≫ mT.hom = mA.inv ≫ mB.hom ≫ J.map cb.hom := by
      rw [hB, ← cancel_epi mA.hom, reassoc_of% hA]
      simp
    rw [← Functor.map_comp_assoc, e, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, n₂', Iso.map_hom_inv_id_assoc]

end FactorizationHomology.Bridge.DiskFunctor.GluingModels

end
