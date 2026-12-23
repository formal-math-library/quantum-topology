import Canon.ClassicalLanglands.MapOver

/-!
# Operations on maps of torsors over maps of their bases

A map of torsors over `f : Y' → Y` exhibits the source as the inverse image of the target. Maps
compose, factor through maps over a factor of the base map and restrict to squares of bases.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Y'' U U' : Over B}

namespace MapOver

variable {P P' : SchemeTorsor G Y} {Q Q' : SchemeTorsor G Y'} {R : SchemeTorsor G Y''}

/-- An inverse image maps to the torsor. -/
def ofPullback (P : SchemeTorsor G Y) (f : Y' ⟶ Y) : MapOver f (P.pullback f) P where
  hom := P.pullbackFst f
  isPullback := P.isPullback_pullbackFst f
  act_hom := P.act_pullbackFst f

/-- An isomorphism of torsors on one base as a map over the identity. -/
def ofIso (e : P ≅ P') : MapOver (𝟙 Y) P P' where
  hom := e.hom.hom
  isPullback := by
    have : IsIso e.hom.hom :=
      ⟨e.inv.hom, by rw [← comp_hom, e.hom_inv_id, id_hom],
        by rw [← comp_hom, e.inv_hom_id, id_hom]⟩
    exact IsPullback.of_horiz_isIso ⟨by rw [Hom.hom_proj, Category.comp_id]⟩
  act_hom := e.hom.act_hom

/-- Composition of maps of torsors. -/
def comp {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} (e : MapOver g R Q) (e' : MapOver f Q P) :
    MapOver (g ≫ f) R P where
  hom := e.hom ≫ e'.hom
  isPullback := e.isPullback.paste_horiz e'.isPullback
  act_hom := by
    rw [reassoc_of% e.act_hom, e'.act_hom, comp_lift_assoc]
    simp

/-- The identity of a torsor as a map over a map equal to the identity of its base. -/
def idMap (P : SchemeTorsor G Y) {f : Y ⟶ Y} (hf : f = 𝟙 Y) : MapOver f P P where
  hom := 𝟙 P.tot
  isPullback := hf ▸ IsPullback.of_horiz_isIso ⟨by simp⟩
  act_hom := by simp

@[simp]
theorem idMap_hom (P : SchemeTorsor G Y) {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    (idMap P hf).hom = 𝟙 P.tot :=
  rfl

/-- Composition, over any map equal to the composite of the maps of bases. -/
def compOver {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} (e : MapOver g R Q) (e' : MapOver f Q P)
    {f' : Y'' ⟶ Y} (w : g ≫ f = f') : MapOver f' R P where
  hom := e.hom ≫ e'.hom
  isPullback := w ▸ (e.comp e').isPullback
  act_hom := (e.comp e').act_hom

/-- The factorisation of a map of torsors over `g ≫ f` through one over `f`. -/
def lift {f : Y' ⟶ Y} {f' : Y'' ⟶ Y} (e : MapOver f Q P) (e' : MapOver f' R P) (g : Y'' ⟶ Y')
    (w : g ≫ f = f') : MapOver g R Q where
  hom := e.isPullback.lift e'.hom (R.proj ≫ g) (by rw [e'.isPullback.w, ← w, Category.assoc])
  isPullback := IsPullback.of_right
    (by rw [IsPullback.lift_fst, w]; exact e'.isPullback) (IsPullback.lift_snd _ _ _ _) e.isPullback
  act_hom := by
    apply e.isPullback.hom_ext
    · simp only [Category.assoc, IsPullback.lift_fst, e.act_hom, e'.act_hom, comp_lift_assoc,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd]
    · simp only [Category.assoc, IsPullback.lift_snd, Q.act_proj,
        CartesianMonoidalCategory.lift_fst_assoc, reassoc_of% R.act_proj]

@[reassoc]
theorem lift_hom_fst {f : Y' ⟶ Y} {f' : Y'' ⟶ Y} (e : MapOver f Q P) (e' : MapOver f' R P)
    (g : Y'' ⟶ Y') (w : g ≫ f = f') : (e.lift e' g w).hom ≫ e.hom = e'.hom :=
  e.isPullback.lift_fst _ _ _

/-- A map over `g` into the source of a map over `f` is determined by its composite with it. -/
theorem hom_ext_of_comp {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} (e : MapOver f Q P)
    {m m' : MapOver g R Q} (h : m.hom ≫ e.hom = m'.hom ≫ e.hom) : m = m' :=
  MapOver.ext (e.isPullback.hom_ext h (m.isPullback.w.trans m'.isPullback.w.symm))

/-- The restriction of a map of torsors over `f` to a square `j' ≫ f = fU ≫ j`. -/
def restrict {f : Y' ⟶ Y} (e : MapOver f Q P) {j : U ⟶ Y} {j' : U' ⟶ Y'} (fU : U' ⟶ U)
    (w : fU ≫ j = j' ≫ f) : MapOver fU (Q.pullback j') (P.pullback j) :=
  (ofPullback P j).lift ((ofPullback Q j').comp e) fU w

@[reassoc]
theorem restrict_hom_fst {f : Y' ⟶ Y} (e : MapOver f Q P) {j : U ⟶ Y} {j' : U' ⟶ Y'}
    (fU : U' ⟶ U) (w : fU ≫ j = j' ≫ f) :
    (e.restrict fU w).hom ≫ P.pullbackFst j = Q.pullbackFst j' ≫ e.hom :=
  lift_hom_fst _ _ _ _

@[reassoc]
theorem restrict_hom_proj {f : Y' ⟶ Y} (e : MapOver f Q P) {j : U ⟶ Y} {j' : U' ⟶ Y'}
    (fU : U' ⟶ U) (w : fU ≫ j = j' ≫ f) :
    (e.restrict fU w).hom ≫ (P.pullback j).proj = (Q.pullback j').proj ≫ fU :=
  (e.restrict fU w).isPullback.w

/-- Restriction to opens commutes with composition. -/
theorem restrict_compOver {U'' : Over B} {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} (e : MapOver g R Q)
    (e' : MapOver f Q P) {f' : Y'' ⟶ Y} (w : g ≫ f = f') {j : U ⟶ Y} {j' : U' ⟶ Y'}
    {j'' : U'' ⟶ Y''} (gU : U'' ⟶ U') (fU : U' ⟶ U) (fU' : U'' ⟶ U) (hU : gU ≫ fU = fU')
    (wg : gU ≫ j' = j'' ≫ g) (wf : fU ≫ j = j' ≫ f) (wf' : fU' ≫ j = j'' ≫ f') :
    ((e.compOver e' w).restrict fU' wf').hom =
      (e.restrict gU wg).hom ≫ (e'.restrict fU wf).hom := by
  apply (P.isPullback_pullbackFst j).hom_ext
  · rw [restrict_hom_fst, Category.assoc, restrict_hom_fst, restrict_hom_fst_assoc]
    rfl
  · rw [restrict_hom_proj, Category.assoc, restrict_hom_proj, restrict_hom_proj_assoc, hU]

/-- A map over an identity is an isomorphism of torsors. -/
def toIso {f : Y ⟶ Y} (e : MapOver f P P') (hf : f = 𝟙 Y) : P ≅ P' :=
  have : IsIso e.hom := IsPullback.isIso_fst_of_isIso e.isPullback (hf ▸ inferInstance)
  isoMk (asIso e.hom) (by rw [asIso_hom, e.isPullback.w, hf, Category.comp_id]) e.act_hom

@[simp]
theorem toIso_hom_hom {f : Y ⟶ Y} (e : MapOver f P P') (hf : f = 𝟙 Y) :
    (e.toIso hf).hom.hom = e.hom :=
  rfl

/-- An isomorphism of restrictions carried back along maps of torsors over `f`. -/
def pullIso {P₁ : SchemeTorsor G Y} {Q₁ : SchemeTorsor G Y'} {f : Y' ⟶ Y} (e : MapOver f Q P)
    (e₁ : MapOver f Q₁ P₁) {j : U ⟶ Y} {j' : U' ⟶ Y'} (fU : U' ⟶ U) (w : fU ≫ j = j' ≫ f)
    (α : P.pullback j ≅ P₁.pullback j) : Q.pullback j' ≅ Q₁.pullback j' :=
  ((e₁.restrict fU w).lift ((e.restrict fU w).comp (ofIso α)) (𝟙 U')
    (by rw [Category.id_comp, Category.comp_id])).toIso rfl

theorem pullIso_hom_fst {P₁ : SchemeTorsor G Y} {Q₁ : SchemeTorsor G Y'} {f : Y' ⟶ Y}
    (e : MapOver f Q P) (e₁ : MapOver f Q₁ P₁) {j : U ⟶ Y} {j' : U' ⟶ Y'} (fU : U' ⟶ U)
    (w : fU ≫ j = j' ≫ f) (α : P.pullback j ≅ P₁.pullback j) :
    (e.pullIso e₁ fU w α).hom.hom ≫ Q₁.pullbackFst j' ≫ e₁.hom =
      (e.restrict fU w).hom ≫ α.hom.hom ≫ P₁.pullbackFst j := by
  rw [pullIso, toIso_hom_hom, ← restrict_hom_fst e₁ fU w, lift_hom_fst_assoc]
  exact Category.assoc _ _ _

/-- Compatibility of isomorphisms with maps of torsors passes to smaller restrictions. -/
theorem pullIso_idMap_comm {S T : SchemeTorsor G Y} {S' T' : SchemeTorsor G Y'} {f : Y' ⟶ Y}
    (eS : MapOver f S' S) (eT : MapOver f T' T) {V V' : Over B} {j : U ⟶ Y} {j' : U' ⟶ Y'}
    {l : V ⟶ Y} {l' : V' ⟶ Y'} (fU : U' ⟶ U) (fV : V' ⟶ V) (a : V ⟶ U) (c : V' ⟶ U')
    (wU : fU ≫ j = j' ≫ f) (wV : fV ≫ l = l' ≫ f) (wa : a ≫ j = l ≫ 𝟙 Y)
    (wc : c ≫ j' = l' ≫ 𝟙 Y') (h : fV ≫ a = c ≫ fU)
    {α : S.pullback j ≅ T.pullback j} {α' : S'.pullback j' ≅ T'.pullback j'}
    (hα : α'.hom.hom ≫ T'.pullbackFst j' ≫ eT.hom =
      (eS.restrict fU wU).hom ≫ α.hom.hom ≫ T.pullbackFst j) :
    ((idMap S' rfl).pullIso (idMap T' rfl) c wc α').hom.hom ≫ T'.pullbackFst l' ≫ eT.hom =
      (eS.restrict fV wV).hom ≫
        ((idMap S rfl).pullIso (idMap T rfl) a wa α).hom.hom ≫ T.pullbackFst l := by
  have hA := pullIso_hom_fst (idMap S rfl) (idMap T rfl) a wa α
  have hC := pullIso_hom_fst (idMap S' rfl) (idMap T' rfl) c wc α'
  simp only [idMap_hom, Category.comp_id] at hA hC
  have key : ((idMap S' rfl).restrict c wc).hom ≫ (eS.restrict fU wU).hom =
      (eS.restrict fV wV).hom ≫ ((idMap S rfl).restrict a wa).hom := by
    apply (S.isPullback_pullbackFst j).hom_ext
    · simp only [Category.assoc, restrict_hom_fst, restrict_hom_fst_assoc, idMap_hom,
        Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, restrict_hom_proj, restrict_hom_proj_assoc, h]
  rw [reassoc_of% hC, hα, reassoc_of% key, hA]

end MapOver

end AlgebraicGeometry.SchemeTorsor
