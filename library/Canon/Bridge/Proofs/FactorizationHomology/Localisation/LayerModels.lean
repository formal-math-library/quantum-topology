/-
Gluing models from one standard identification and isotopies to the standard layers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.GluingModels

/-!
# Gluing models in layers

Let the models over `M` all have one source `Z`, and let the overlap of two of them be one object
`T` with two maps to `Z`, isotopic to two standard ones.  An identification at the standard maps
that satisfies the standard law on three layers is then carried by the isotopies to the overlaps of
all pairs of models, and satisfies the cocycle law there.

## Main definitions

* `DiskFunctor.moveIso`: the isomorphism of a class of paths, followed by a functor.
* `DiskFunctor.ThreeLayers`: two standard maps and the standard three layers;
  `ThreeLayers.IsLayerCocycle`: the standard law.
* `DiskFunctor.LayerModels`: models with isotopies to the standard layers;
  `LayerModels.gluingModels`: the glued models.
-/

open CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.Bridge

universe wι vE uE w vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (hC : ContinuousComp C)

/-- A class of paths of morphisms composed with a morphism on the right. -/
def classPostcomp {X Y Z : C} {a a' : X ⟶ Y} (p : Path.Homotopic.Quotient a a') (g : Y ⟶ Z)
    {h h' : X ⟶ Z} (w : a ≫ g = h) (w' : a' ≫ g = h') : Path.Homotopic.Quotient h h' :=
  (p.map ⟨fun x => x ≫ g, (hC X Y Z).comp (continuous_id.prodMk continuous_const)⟩).cast
    w.symm w'.symm

/-- A class of paths of morphisms composed with a morphism on the left. -/
def classPrecomp {X Y Z : C} (f : X ⟶ Y) {g g' : Y ⟶ Z} (p : Path.Homotopic.Quotient g g')
    {h h' : X ⟶ Z} (w : f ≫ g = h) (w' : f ≫ g' = h') : Path.Homotopic.Quotient h h' :=
  (p.map ⟨fun y => f ≫ y, (hC X Y Z).comp (continuous_const.prodMk continuous_id)⟩).cast
    w.symm w'.symm

namespace DiskFunctor

variable {hC} {P : C → Prop} (F : DiskFunctor.{w, w + 1} hC P) {E : Type uE} [Category.{vE} E]

/-- The isomorphism of a class of paths, followed by a functor. -/
def moveIso {D Z : {X : C // P X}} (Φ : F.obj Z ⥤ E) {a a' : D.1 ⟶ Z.1}
    (p : Path.Homotopic.Quotient a a') :
    (F.map D Z).obj ⟨a⟩ ⋙ Φ ≅ (F.map D Z).obj ⟨a'⟩ ⋙ Φ :=
  Functor.isoWhiskerRight ((F.map D Z).mapIso
    (asIso (show (⟨a⟩ : FundamentalGroupoid (D.1 ⟶ Z.1)) ⟶ ⟨a'⟩ from p))) Φ

variable {F}

theorem moveIso_app {D Z : {X : C // P X}} (Φ : F.obj Z ⥤ E) {a a' : D.1 ⟶ Z.1}
    (p : Path.Homotopic.Quotient a a') (x : F.obj D) :
    (F.moveIso Φ p).hom.app x =
      Φ.map (((F.map D Z).map (X := ⟨a⟩) (Y := ⟨a'⟩) p).app x) :=
  rfl

theorem moveIso_trans {D Z : {X : C // P X}} (Φ : F.obj Z ⥤ E) {a a' a'' : D.1 ⟶ Z.1}
    (p : Path.Homotopic.Quotient a a') (q : Path.Homotopic.Quotient a' a'') :
    F.moveIso Φ (p.trans q) = F.moveIso Φ p ≪≫ F.moveIso Φ q := by
  refine Iso.ext (NatTrans.ext (funext fun x => ?_))
  rw [moveIso_app, Iso.trans_hom, NatTrans.comp_app, moveIso_app, moveIso_app, ← Functor.map_comp,
    ← NatTrans.comp_app, ← Functor.map_comp]
  rfl

/-- An identification moved by paths and pulled back is moved by the paths pulled back. -/
theorem glueAt_moveIso {D N Z : {X : C // P X}} {Φ : F.obj Z ⥤ E} {s s' t t' : N.1 ⟶ Z.1}
    (θ : (F.map N Z).obj ⟨s'⟩ ⋙ Φ ≅ (F.map N Z).obj ⟨t'⟩ ⋙ Φ)
    (p : Path.Homotopic.Quotient s s') (q : Path.Homotopic.Quotient t t') (c : D.1 ⟶ N.1)
    {a a' b b' : D.1 ⟶ Z.1} (ha : c ≫ s = a) (hb : c ≫ t = b) (ha' : c ≫ s' = a')
    (hb' : c ≫ t' = b') :
    glueAt (F.moveIso Φ p ≪≫ θ ≪≫ (F.moveIso Φ q).symm) c a b ha hb =
      F.moveIso Φ (classPrecomp hC c p ha ha') ≪≫ glueAt θ c a' b' ha' hb' ≪≫
        (F.moveIso Φ (classPrecomp hC c q hb hb')).symm := by
  refine Iso.ext (NatTrans.ext (funext fun x => ?_))
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with | mk δ =>
  rw [← cancel_mono ((F.moveIso Φ
    (classPrecomp hC c (Path.Homotopic.Quotient.mk δ) hb hb')).hom.app x)]
  have h₁ := congrArg Φ.map (F.mapComp_right c γ ha ha' x)
  have h₂ := congrArg Φ.map (F.mapComp_right c δ hb hb' x)
  simp only [Functor.map_comp] at h₁ h₂
  simp only [glueAt, NatIso.ofComponents_hom_app, Iso.trans_hom, NatTrans.comp_app,
    Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc, Functor.comp_obj,
    Iso.inv_hom_id_app, Category.comp_id]
  change _ = Φ.map (((F.map D Z).map (X := ⟨a⟩) (Y := ⟨a'⟩)
      (Path.Homotopic.Quotient.mk (pathPrecomp hC c γ ha ha'))).app x) ≫ _
  rw [reassoc_of% h₁]
  rw [moveIso_app]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    (congrArg (_ ≫ ·) ?_))
  rw [← cancel_epi ((F.moveIso Φ (Path.Homotopic.Quotient.mk δ)).hom.app
    (((F.map D N).obj ⟨c⟩).obj x)), Iso.hom_inv_id_app_assoc, ← cancel_epi
    (Φ.map ((F.mapComp c t b hb).hom.app x)), ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, moveIso_app, moveIso_app, ← reassoc_of% h₂,
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

variable (F)

/-- Two standard maps of an overlap to a model, and three layers which glue to them. -/
structure ThreeLayers (Z T N : {X : C // P X}) where
  /-- The standard map with the middle layer in the first place. -/
  left : T.1 ⟶ Z.1
  /-- The standard map with the middle layer in the second place. -/
  right : T.1 ⟶ Z.1
  /-- The inner two of the three layers glued. -/
  first : N.1 ⟶ T.1
  /-- The outer two glued. -/
  second : N.1 ⟶ T.1
  /-- The middle two glued. -/
  middle : N.1 ⟶ T.1
  first_right : first ≫ right = second ≫ left
  /-- Gluing in turn on the one side is gluing two layers. -/
  leftPath : Path.Homotopic.Quotient (first ≫ left) (middle ≫ left)
  /-- Gluing in turn on the other side is gluing two layers. -/
  rightPath : Path.Homotopic.Quotient (second ≫ right) (middle ≫ right)

variable {F} {Z T N : {X : C // P X}}

/-- The law of an identification at the standard maps on three layers. -/
def ThreeLayers.IsLayerCocycle (S : ThreeLayers Z T N) (Φ : F.obj Z ⥤ E)
    (θ : (F.map T Z).obj ⟨S.left⟩ ⋙ Φ ≅ (F.map T Z).obj ⟨S.right⟩ ⋙ Φ) : Prop :=
  glueAt θ S.first (S.first ≫ S.left) (S.first ≫ S.right) rfl rfl ≪≫
      glueAt θ S.second (S.first ≫ S.right) (S.second ≫ S.right) S.first_right.symm rfl =
    F.moveIso Φ S.leftPath ≪≫
      glueAt θ S.middle (S.middle ≫ S.left) (S.middle ≫ S.right) rfl rfl ≪≫
        (F.moveIso Φ S.rightPath).symm

variable (hC) (P₀ : C → Prop) (M : C)

/-- Models over `M` with one source, whose overlaps are isotopic to standard layers. -/
structure LayerModels (S : ThreeLayers Z T N) (ι : Type wι) [LinearOrder ι] where
  /-- The maps of the models. -/
  incl : ι → (Z.1 ⟶ M)
  isEmbedding_incl : ∀ (D : {X : C // P₀ X}) i, IsEmbedding fun a : D.1 ⟶ Z.1 => a ≫ incl i
  /-- The map of an overlap to the first model. -/
  fst : ∀ i j : ι, i < j → (T.1 ⟶ Z.1)
  /-- The map of an overlap to the second model. -/
  snd : ∀ i j : ι, i < j → (T.1 ⟶ Z.1)
  square : ∀ (i j : ι) (h : i < j), fst i j h ≫ incl i = snd i j h ≫ incl j
  isEmbedding_two : ∀ (D : {X : C // P₀ X}) (i j : ι) (h : i < j),
    IsEmbedding fun a : D.1 ⟶ T.1 => a ≫ fst i j h ≫ incl i
  exists_two : ∀ (D : {X : C // P₀ X}) (i j : ι) (h : i < j) (a b : D.1 ⟶ Z.1),
    a ≫ incl i = b ≫ incl j → ∃ c, c ≫ fst i j h ≫ incl i = a ≫ incl i
  /-- The isotopy of the first map to the standard one. -/
  fstPath : ∀ (i j : ι) (h : i < j), Path.Homotopic.Quotient (fst i j h) S.left
  /-- The isotopy of the second map to the standard one. -/
  sndPath : ∀ (i j : ι) (h : i < j), Path.Homotopic.Quotient (snd i j h) S.right
  exists_three : ∀ (i j k : ι) (h : i < j) (h' : j < k),
    ∃ (u v z : N.1 ⟶ T.1) (ha : z ≫ fst i k (h.trans h') = u ≫ fst i j h)
      (hb : v ≫ fst j k h' = u ≫ snd i j h) (hc : z ≫ snd i k (h.trans h') = v ≫ snd j k h')
      (p : Path.Homotopic.Quotient u S.first) (q : Path.Homotopic.Quotient v S.second)
      (r : Path.Homotopic.Quotient z S.middle),
      (∀ (D : {X : C // P₀ X}) (f : D.1 ⟶ M), (∃ d, d ≫ incl i = f) → (∃ d, d ≫ incl j = f) →
        (∃ d, d ≫ incl k = f) → ∃ d : D.1 ⟶ N.1, d ≫ u ≫ fst i j h ≫ incl i = f) ∧
      ((classPrecomp hC u (fstPath i j h) rfl rfl).trans
          (classPostcomp hC p S.left rfl rfl)).trans S.leftPath =
        ((classPrecomp hC z (fstPath i k (h.trans h')) ha rfl).trans
          (classPostcomp hC r S.left rfl rfl)) ∧
      (classPrecomp hC u (sndPath i j h) rfl rfl).trans (classPostcomp hC p S.right rfl rfl) =
        (classPrecomp hC v (fstPath j k h') hb rfl).trans
          (classPostcomp hC q S.left rfl S.first_right.symm) ∧
      ((classPrecomp hC v (sndPath j k h') rfl rfl).trans
          (classPostcomp hC q S.right rfl rfl)).trans S.rightPath =
        ((classPrecomp hC z (sndPath i k (h.trans h')) hc rfl).trans
          (classPostcomp hC r S.right rfl rfl))

namespace LayerModels

variable {hC} {P₀ M} {ι : Type wι} [LinearOrder ι] {S : ThreeLayers Z T N}
  (L : LayerModels hC P₀ M S ι) {Φ : F.obj Z ⥤ E}
  (θ : (F.map T Z).obj ⟨S.left⟩ ⋙ Φ ≅ (F.map T Z).obj ⟨S.right⟩ ⋙ Φ)

/-- The identification on the overlap of two models. -/
def glue (i j : ι) (h : i < j) :
    (F.map T Z).obj ⟨L.fst i j h⟩ ⋙ Φ ≅ (F.map T Z).obj ⟨L.snd i j h⟩ ⋙ Φ :=
  F.moveIso Φ (L.fstPath i j h) ≪≫ θ ≪≫ (F.moveIso Φ (L.sndPath i j h)).symm

/-- An identification pulled back along homotopic maps. -/
theorem glueAt_class {u u' : N.1 ⟶ T.1} (p : Path.Homotopic.Quotient u u') {a a' b b' : N.1 ⟶ Z.1}
    (ha : u ≫ S.left = a) (hb : u ≫ S.right = b) (ha' : u' ≫ S.left = a')
    (hb' : u' ≫ S.right = b') :
    F.moveIso Φ (classPostcomp hC p S.left ha ha') ≪≫ glueAt θ u' a' b' ha' hb' =
      glueAt θ u a b ha hb ≪≫ F.moveIso Φ (classPostcomp hC p S.right hb hb') := by
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  exact Iso.ext (NatTrans.ext (funext fun x => glueAt_move θ γ ha hb ha' hb' x))

theorem glueAt_glue {i j : ι} (h : i < j) {u u' : N.1 ⟶ T.1} (p : Path.Homotopic.Quotient u u')
    {a a' b b' : N.1 ⟶ Z.1} (ha : u ≫ L.fst i j h = a) (hb : u ≫ L.snd i j h = b)
    (ha' : u' ≫ S.left = a') (hb' : u' ≫ S.right = b') :
    glueAt (L.glue θ i j h) u a b ha hb =
      F.moveIso Φ ((classPrecomp hC u (L.fstPath i j h) ha rfl).trans
          (classPostcomp hC p S.left rfl ha')) ≪≫ glueAt θ u' a' b' ha' hb' ≪≫
        (F.moveIso Φ ((classPrecomp hC u (L.sndPath i j h) hb rfl).trans
          (classPostcomp hC p S.right rfl hb'))).symm := by
  rw [glue, glueAt_moveIso θ _ _ u ha hb rfl rfl, moveIso_trans, moveIso_trans, Iso.trans_symm,
    Iso.trans_assoc, ← Iso.trans_assoc (F.moveIso Φ (classPostcomp hC p S.left rfl ha')),
    glueAt_class θ p rfl rfl ha' hb']
  simp [Iso.trans_assoc]

/-- **The glued models.** -/
def gluingModels (hθ : S.IsLayerCocycle Φ θ) : F.GluingModels P₀ M E ι where
  one _ := Z
  incl := L.incl
  isEmbedding_one := L.isEmbedding_incl
  leg _ := Φ
  two _ _ _ := T
  fst := L.fst
  snd := L.snd
  square := L.square
  isEmbedding_two := L.isEmbedding_two
  exists_two := L.exists_two
  glue := L.glue θ
  exists_glue_comp i j k h h' := by
    obtain ⟨u, v, z, ha, hb, hc, p, q, r, hlift, e₁, e₂, e₃⟩ := L.exists_three i j k h h'
    refine ⟨N, u, v, z, _, _, _, rfl, rfl, hb, rfl, ha, hc, fun D f hi hj hk => ?_, ?_⟩
    · obtain ⟨d, hd⟩ := hlift D f hi hj hk
      exact ⟨d, by rw [← hd, Category.assoc]⟩
    · rw [L.glueAt_glue θ h p rfl rfl rfl rfl, L.glueAt_glue θ h' q hb rfl S.first_right.symm rfl,
        L.glueAt_glue θ (h.trans h') r ha hc rfl rfl, ← e₁, ← e₃, e₂]
      simp only [moveIso_trans, Iso.trans_assoc, Iso.trans_symm, Iso.symm_self_id_assoc]
      rw [← Iso.trans_assoc (glueAt θ S.first _ _ rfl rfl), hθ]
      simp only [Iso.trans_assoc]

end LayerModels

end DiskFunctor

end FactorizationHomology.Bridge

end
