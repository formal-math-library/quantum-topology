/-
Functors out of the value at the target of glued models, compared at the models.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.LayerExtension

/-!
# Functors compared at the models

Let the composites of two functors out of the value at `M` with the maps of models over `M` be
identified so that the identifications commute at every overlap.  Then the two functors have
isomorphic values on the objects of the class over `M`, when every compact family of their maps
deforms into a model.

* `DiskFunctor.GluingModels.nonempty_classIso`: the isomorphism.
* `DiskFunctor.LayerModels.nonempty_classIso`: at models glued in layers, for functors which
  present one identification.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.GluingModels

universe wι vE uE w vC uC

/-- Comparisons at isomorphic objects commute with maps that correspond. -/
theorem comparison_square {E : Type uE} [Category.{vE} E] {W : Type (w + 1)} [Category.{w} W]
    (Φ Ψ : W ⥤ E) {m m' n n' : W} (i₁ : m ≅ n) (i₂ : m' ≅ n') {p : n ⟶ n'} {q : m ⟶ m'}
    {u : Φ.obj n ⟶ Ψ.obj n} {u' : Φ.obj n' ⟶ Ψ.obj n'} (hA : i₁.hom ≫ p = q ≫ i₂.hom)
    (hn : Φ.map p ≫ u' = u ≫ Ψ.map p) :
    (Φ.map i₁.hom ≫ u ≫ Ψ.map i₁.inv) ≫ Ψ.map q =
      Φ.map q ≫ Φ.map i₂.hom ≫ u' ≫ Ψ.map i₂.inv := by
  have e : i₁.inv ≫ q = p ≫ i₂.inv := by
    rw [Iso.inv_comp_eq, reassoc_of% hA, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, e, Functor.map_comp,
    ← reassoc_of% hn, ← Functor.map_comp_assoc Φ q, ← hA, Functor.map_comp_assoc]

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P} {P₀ : C → Prop}
  {h₀ : ∀ X, P₀ X → P X} {M : C} {E : Type uE} [Category.{vE} E] {ι : Type wι} [LinearOrder ι]
  (G : F.GluingModels P₀ M E ι) {hM : P M} {Φ Ψ : F.obj ⟨M, hM⟩ ⥤ E}
  {hId : ∀ X Y : C, Continuous fun f : X ⟶ Y => (𝟭 C).map f}
  (χ : ∀ i, G.inclLeg Φ i ≅ G.inclLeg Ψ i)

/-- The comparison at a map through a model. -/
def classLegIso (i : ι) (D : {X : C // P₀ X}) (f : D.1 ⟶ M) (h : f ∈ G.mem D i) :
    (F.map ⟨D.1, h₀ D.1 D.2⟩ ⟨M, hM⟩).obj ⟨f⟩ ⋙ Φ ≅
      (F.map ⟨D.1, h₀ D.1 D.2⟩ ⟨M, hM⟩).obj ⟨f⟩ ⋙ Ψ :=
  NatIso.ofComponents (fun x =>
    Φ.mapIso ((F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩) (D'' := ⟨M, hM⟩)
        (G.lift ⟨f, h⟩) (G.incl i) f (G.lift_comp ⟨f, h⟩)).app x) ≪≫
      (χ i).app _ ≪≫
        Ψ.mapIso ((F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩) (D'' := ⟨M, hM⟩)
          (G.lift ⟨f, h⟩) (G.incl i) f (G.lift_comp ⟨f, h⟩)).app x).symm) fun {x y} g => by
    have h₁ := (F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩) (D'' := ⟨M, hM⟩)
      (G.lift ⟨f, h⟩) (G.incl i) f (G.lift_comp ⟨f, h⟩)).hom.naturality g
    have h₂ := (χ i).hom.naturality
      (((F.map ⟨D.1, h₀ D.1 D.2⟩ (G.one i)).obj ⟨G.lift ⟨f, h⟩⟩).map g)
    have h₃ := (F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩) (D'' := ⟨M, hM⟩)
      (G.lift ⟨f, h⟩) (G.incl i) f (G.lift_comp ⟨f, h⟩)).inv.naturality g
    simp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂ h₃
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
      Iso.app_inv, Category.assoc, Functor.comp_obj]
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, reassoc_of% h₂,
      ← Functor.map_comp, ← Functor.map_comp, h₃]

theorem classLegIso_hom_app (i : ι) (D : {X : C // P₀ X}) (f : D.1 ⟶ M) (h : f ∈ G.mem D i)
    (x : F.obj ⟨D.1, h₀ D.1 D.2⟩) :
    (G.classLegIso χ i D f h).hom.app x =
      Φ.map ((F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩) (D'' := ⟨M, hM⟩)
          (G.lift ⟨f, h⟩) (G.incl i) f (G.lift_comp ⟨f, h⟩)).hom.app x) ≫
        (χ i).hom.app _ ≫ Ψ.map ((F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩) (D'' := ⟨M, hM⟩)
          (G.lift ⟨f, h⟩) (G.incl i) f (G.lift_comp ⟨f, h⟩)).inv.app x) :=
  rfl

variable (hχ : ∀ i j h y,
  Φ.map ((F.mapComp (D'' := ⟨M, hM⟩) (G.fst i j h) (G.incl i) _ rfl).inv.app y ≫
      (F.mapComp (D'' := ⟨M, hM⟩) (G.snd i j h) (G.incl j) _ (G.square i j h).symm).hom.app y) ≫
    (χ j).hom.app _ =
  (χ i).hom.app _ ≫
    Ψ.map ((F.mapComp (D'' := ⟨M, hM⟩) (G.fst i j h) (G.incl i) _ rfl).inv.app y ≫
      (F.mapComp (D'' := ⟨M, hM⟩) (G.snd i j h) (G.incl j) _ (G.square i j h).symm).hom.app y))

include hχ in
/-- The comparisons agree on common maps. -/
theorem classLegIso_eq (D : {X : C // P₀ X}) (i j : ι) (f : D.1 ⟶ M) (hi : f ∈ G.mem D i)
    (hj : f ∈ G.mem D j) :
    G.classLegIso (h₀ := h₀) χ i D f hi = G.classLegIso χ j D f hj := by
  have key : ∀ (i j : ι) (h : i < j) (hi : f ∈ G.mem D i) (hj : f ∈ G.mem D j),
      G.classLegIso (h₀ := h₀) χ i D f hi = G.classLegIso χ j D f hj := fun i j h hi hj => by
    refine Iso.ext (NatTrans.ext (funext fun x => ?_))
    rw [classLegIso_hom_app, classLegIso_hom_app]
    let c := G.common h hi hj
    have hc : c ≫ G.fst i j h ≫ G.incl i = f := G.common_comp h hi hj
    have hA := F.mapComp_assoc (D₀ := ⟨D.1, h₀ D.1 D.2⟩) (D₁ := G.two i j h) (D₂ := G.one i)
      (D₃ := ⟨M, hM⟩) c (G.fst i j h) (G.incl i) _ _ f (G.common_fst h hi hj) rfl
      (G.lift_comp ⟨f, hi⟩) hc x
    have hB := F.mapComp_assoc (D₀ := ⟨D.1, h₀ D.1 D.2⟩) (D₁ := G.two i j h) (D₂ := G.one j)
      (D₃ := ⟨M, hM⟩) c (G.snd i j h) (G.incl j) _ _ f (G.common_snd h hi hj)
      (G.square i j h).symm (G.lift_comp ⟨f, hj⟩) hc x
    exact chain Φ Ψ ((F.map (G.one i) ⟨M, hM⟩).obj ⟨G.incl i⟩)
      ((F.map (G.one j) ⟨M, hM⟩).obj ⟨G.incl j⟩) ((F.mapComp _ _ _ _).app x)
      ((F.mapComp _ _ _ _).app x) ((F.mapComp _ _ _ _).app x) ((F.mapComp _ _ _ _).app x)
      ((F.mapComp _ _ _ _).app _) ((F.mapComp _ _ _ _).app _)
      ((F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩) (D'' := ⟨M, hM⟩) c _ f hc).app x) hA hB
      ((χ i).hom.naturality _) ((χ j).hom.naturality _) (hχ i j h _)
  rcases lt_trichotomy i j with h | rfl | h
  · exact key i j h hi hj
  · rfl
  · exact (key j i h hj hi).symm
where
  /-- The equation at a common map. -/
  chain {U V W : Type (w + 1)} [Category.{w} U] [Category.{w} V] [Category.{w} W]
      (Φ Ψ : W ⥤ E) (I : U ⥤ W) (J : V ⥤ W) {a a' : U} {b b' : V} {m t : W} (ca : a ≅ a')
      (cb : b ≅ b') (mA : m ≅ I.obj a) (mB : m ≅ J.obj b) (mS : t ≅ I.obj a')
      (mT : t ≅ J.obj b') (r : m ≅ t) {χa : Φ.obj (I.obj a) ⟶ Ψ.obj (I.obj a)}
      {χa' : Φ.obj (I.obj a') ⟶ Ψ.obj (I.obj a')} {χb : Φ.obj (J.obj b) ⟶ Ψ.obj (J.obj b)}
      {χb' : Φ.obj (J.obj b') ⟶ Ψ.obj (J.obj b')}
      (hA : mA.hom ≫ I.map ca.hom = r.hom ≫ mS.hom) (hB : mB.hom ≫ J.map cb.hom = r.hom ≫ mT.hom)
      (na : Φ.map (I.map ca.hom) ≫ χa' = χa ≫ Ψ.map (I.map ca.hom))
      (nb : Φ.map (J.map cb.hom) ≫ χb' = χb ≫ Ψ.map (J.map cb.hom))
      (h : Φ.map (mS.inv ≫ mT.hom) ≫ χb' = χa' ≫ Ψ.map (mS.inv ≫ mT.hom)) :
      Φ.map mA.hom ≫ χa ≫ Ψ.map mA.inv = Φ.map mB.hom ≫ χb ≫ Ψ.map mB.inv := by
    have na' : χa = Φ.map (I.map ca.hom) ≫ χa' ≫ Ψ.map (I.map ca.inv) := by
      rw [reassoc_of% na, ← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
    have nb' : χb = Φ.map (J.map cb.hom) ≫ χb' ≫ Ψ.map (J.map cb.inv) := by
      rw [reassoc_of% nb, ← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
    have eA : I.map ca.inv ≫ mA.inv = mS.inv ≫ r.inv := by
      rw [← cancel_mono (r.hom ≫ mS.hom), Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, ← hA, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id]
    have eB : J.map cb.inv ≫ mB.inv = mT.inv ≫ r.inv := by
      rw [← cancel_mono (r.hom ≫ mT.hom), Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, ← hB, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id]
    rw [na', nb']
    simp only [Category.assoc, ← Functor.map_comp]
    rw [eA, eB, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc Φ mB.hom, hA, hB,
      Functor.map_comp_assoc, Functor.map_comp_assoc]
    refine congrArg (Φ.map r.hom ≫ ·) ?_
    rw [Functor.map_comp, Functor.map_comp] at h ⊢
    simp only [Category.assoc] at h
    rw [← cancel_epi (Φ.map mS.inv), reassoc_of% h]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]

theorem classLegIso_cell {D D' : {X : C // P₀ X}} (a : D.1 ⟶ D'.1) (i : ι) (f' : D'.1 ⟶ M)
    (h' : f' ∈ G.mem D' i) (f : D.1 ⟶ M) (h : f ∈ G.mem D i) (w : a ≫ f' = f)
    (x : F.obj ⟨D.1, h₀ D.1 D.2⟩) :
    (G.classLegIso χ i D f h).hom.app x ≫ Ψ.map ((F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩)
        (D' := ⟨D'.1, h₀ D'.1 D'.2⟩) (D'' := ⟨M, hM⟩) a f' f w).hom.app x) =
      Φ.map ((F.mapComp (D := ⟨D.1, h₀ D.1 D.2⟩) (D' := ⟨D'.1, h₀ D'.1 D'.2⟩)
          (D'' := ⟨M, hM⟩) a f' f w).hom.app x) ≫
        (G.classLegIso χ i D' f' h').hom.app
          (((F.map ⟨D.1, h₀ D.1 D.2⟩ ⟨D'.1, h₀ D'.1 D'.2⟩).obj ⟨a⟩).obj x) := by
  rw [classLegIso_hom_app, classLegIso_hom_app]
  have hA := F.mapComp_assoc (D₀ := ⟨D.1, h₀ D.1 D.2⟩) (D₁ := ⟨D'.1, h₀ D'.1 D'.2⟩)
    (D₂ := G.one i) (D₃ := ⟨M, hM⟩) a (G.lift ⟨f', h'⟩) (G.incl i) (G.lift ⟨f, h⟩) f' f
    (G.lift_precomp a ⟨f', h'⟩ ⟨f, h⟩ w) (G.lift_comp ⟨f', h'⟩) (G.lift_comp ⟨f, h⟩) w x
  exact comparison_square Φ Ψ ((F.mapComp _ _ _ _).app x) ((F.mapComp _ _ _ _).app _) hA
    ((χ i).hom.naturality _)

theorem classLegIso_move (D : {X : C // P₀ X}) (i : ι) {f g : D.1 ⟶ M} (γ : Path f g)
    (hf : f ∈ G.mem D i) (hg : g ∈ G.mem D i) (hγ : ∀ t, γ t ∈ G.mem D i)
    (x : F.obj ⟨D.1, h₀ D.1 D.2⟩) :
    Φ.map (((F.map ⟨D.1, h₀ D.1 D.2⟩ ⟨M, hM⟩).map (X := ⟨f⟩) (Y := ⟨g⟩)
        (Path.Homotopic.Quotient.mk γ)).app x) ≫ (G.classLegIso χ i D g hg).hom.app x =
      (G.classLegIso χ i D f hf).hom.app x ≫
        Ψ.map (((F.map ⟨D.1, h₀ D.1 D.2⟩ ⟨M, hM⟩).map (X := ⟨f⟩) (Y := ⟨g⟩)
          (Path.Homotopic.Quotient.mk γ)).app x) := by
  rw [classLegIso_hom_app, classLegIso_hom_app]
  let γ' : Path (⟨f, hf⟩ : G.mem D i) ⟨g, hg⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let δ := γ'.map (G.continuous_lift D i)
  have hl := F.mapComp_left (D := ⟨D.1, h₀ D.1 D.2⟩) (D'' := ⟨M, hM⟩) δ (G.incl i)
    (G.lift_comp ⟨f, hf⟩) (G.lift_comp ⟨g, hg⟩) x
  have hp : pathPostcomp hC δ (G.incl i) (G.lift_comp ⟨f, hf⟩) (G.lift_comp ⟨g, hg⟩) = γ :=
    Path.ext (funext fun t => G.lift_comp ⟨γ t, hγ t⟩)
  rw [hp] at hl
  exact (comparison_square Φ Ψ ((F.mapComp _ _ _ _).app x) ((F.mapComp _ _ _ _).app x) hl.symm
    ((χ i).hom.naturality _)).symm

include hχ in
/-- **Functors identified at the models have isomorphic values on the class.** -/
theorem nonempty_classIso (cover : ∀ D, DeformationCover (G.mem D)) :
    Nonempty (PathCocone.postcompCocone (classTaut hId h₀ ⟨M, hM⟩) Φ ≅
      PathCocone.postcompCocone (classTaut hId h₀ ⟨M, hM⟩) Ψ) := by
  let T := PathCocone.comap (hC := hC) (P := P₀) (𝟭 C) hId h₀ (F.tautCocone ⟨M, hM⟩)
  obtain ⟨e, -⟩ := (G.sieve cover).exists_iso (G := T.postcomp Φ) (G' := T.postcomp Ψ)
    (fun D i f h => G.classLegIso (h₀ := h₀) χ i D f h)
    (fun D i j f hi hj => G.classLegIso_eq (h₀ := h₀) χ hχ D i j f hi hj)
    (fun {D D'} a i f' h' f h w => NatTrans.ext (funext fun x =>
      (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((G.classLegIso_cell (h₀ := h₀)
          χ a i f' h' f h w x).trans (congrArg (· ≫ _) (Category.comp_id _).symm))))
    (fun D i {f g} γ hf hg hγ => NatTrans.ext (funext fun x =>
      G.classLegIso_move (h₀ := h₀) χ D i (γ.map (hId D.1 M)) hf hg hγ x))
  exact ⟨⟨e.hom.hom, e.inv.hom, congrArg (·.hom) e.hom_inv_id, congrArg (·.hom) e.inv_hom_id⟩⟩

end FactorizationHomology.Bridge.DiskFunctor.GluingModels

namespace FactorizationHomology.Bridge.DiskFunctor.LayerModels

universe wι vE uE w vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P} {P₀ : C → Prop}
  {E : Type uE} [Category.{vE} E] {M Z T N : {X : C // P X}} {S : ThreeLayers Z T N} {ι : Type wι}
  [LinearOrder ι] (L : LayerModels hC P₀ M.1 S ι) {Φ : F.obj Z ⥤ E} {Ψ Ψ' : F.obj M ⥤ E}
  (θ : (F.map T Z).obj ⟨S.left⟩ ⋙ Φ ≅ (F.map T Z).obj ⟨S.right⟩ ⋙ Φ) (hθ : S.IsLayerCocycle Φ θ)
  {μ : Z.1 ⟶ M.1} (γ : ∀ i, Path.Homotopic.Quotient μ (L.incl i))
  {ρ : Path.Homotopic.Quotient (S.left ≫ μ) (S.right ≫ μ)}
  (hρ : ∀ i j h, ((classPrecomp hC S.left (γ i) rfl rfl).trans
      (classPostcomp hC (L.fstPath i j h).symm (L.incl i) rfl rfl)).trans
      (classPostcomp hC (L.sndPath i j h) (L.incl j) (L.square i j h).symm rfl) =
    ρ.trans (classPrecomp hC S.right (γ j) rfl rfl))

include hρ in
/-- **Functors which present one identification have isomorphic values on the class.** -/
theorem nonempty_classIso (hId : ∀ X Y : C, Continuous fun f : X ⟶ Y => (𝟭 C).map f)
    (h₀ : ∀ X, P₀ X → P X) (cover : ∀ D, DeformationCover ((L.gluingModels θ hθ).mem D))
    (ξ : (F.map Z M).obj ⟨μ⟩ ⋙ Ψ ≅ Φ) (hξ : ∀ y, θ.hom.app y = throughHom ξ ξ ρ y)
    (ξ' : (F.map Z M).obj ⟨μ⟩ ⋙ Ψ' ≅ Φ) (hξ' : ∀ y, θ.hom.app y = throughHom ξ' ξ' ρ y) :
    Nonempty (PathCocone.postcompCocone (GluingModels.classTaut hId h₀ M) Ψ ≅
      PathCocone.postcompCocone (GluingModels.classTaut hId h₀ M) Ψ') :=
  GluingModels.nonempty_classIso (L.gluingModels θ hθ) (hM := M.2) (h₀ := h₀) (hId := hId)
    (fun i => ((F.moveIso Ψ (γ i)).symm ≪≫ ξ) ≪≫ ((F.moveIso Ψ' (γ i)).symm ≪≫ ξ').symm)
    (fun i j h y => conjugate (((F.moveIso Ψ (γ i)).symm ≪≫ ξ).app _)
      (((F.moveIso Ψ' (γ i)).symm ≪≫ ξ').app _) (((F.moveIso Ψ (γ j)).symm ≪≫ ξ).app _)
      (((F.moveIso Ψ' (γ j)).symm ≪≫ ξ').app _)
      ((L.glue_app_of_eq_throughHom θ γ hρ ξ hξ h y).symm.trans
        (L.glue_app_of_eq_throughHom θ γ hρ ξ' hξ' h y)))
    cover
where
  /-- Equal conjugates, seen between the sources. -/
  conjugate {B : Type uE} [Category.{vE} B] {P P' Q Q' L R : B} (a : P ≅ L) (a' : P' ≅ L)
      (b : Q ≅ R) (b' : Q' ≅ R) {x : P ⟶ Q} {x' : P' ⟶ Q'}
      (hx : a.inv ≫ x ≫ b.hom = a'.inv ≫ x' ≫ b'.hom) :
      x ≫ b.hom ≫ b'.inv = (a.hom ≫ a'.inv) ≫ x' := by
    rw [Iso.inv_comp_eq] at hx
    rw [reassoc_of% hx]
    simp

end FactorizationHomology.Bridge.DiskFunctor.LayerModels

end
