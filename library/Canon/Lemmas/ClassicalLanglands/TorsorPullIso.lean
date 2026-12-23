import Canon.ClassicalLanglands.TorsorMap

/-!
# Isomorphisms of restrictions carried back along maps of torsors

An isomorphism of the restrictions of two torsors is carried back along maps of torsors over a map
of the bases.  The isomorphism obtained is determined by its compatibility with the maps, so
carrying back is functorial.

## Main results

* `AlgebraicGeometry.SchemeTorsor.MapOver.eq_pullIso_iff`
* `AlgebraicGeometry.SchemeTorsor.MapOver.pullIso_compOver`
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.SchemeTorsor.MapOver

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Y'' U U' U'' : Over B}
  {P P₁ : SchemeTorsor G Y} {Q Q₁ : SchemeTorsor G Y'} {R R₁ : SchemeTorsor G Y''}

/-- An isomorphism is carried back from another when it commutes with the maps of torsors. -/
theorem eq_pullIso_iff {f : Y' ⟶ Y} {e : MapOver f Q P} {e₁ : MapOver f Q₁ P₁} {j : U ⟶ Y}
    {j' : U' ⟶ Y'} {fU : U' ⟶ U} {w : fU ≫ j = j' ≫ f} {α : P.pullback j ≅ P₁.pullback j}
    {β : Q.pullback j' ≅ Q₁.pullback j'} :
    β = e.pullIso e₁ fU w α ↔ β.hom.hom ≫ Q₁.pullbackFst j' ≫ e₁.hom =
      (e.restrict fU w).hom ≫ α.hom.hom ≫ P₁.pullbackFst j := by
  refine ⟨fun h => h ▸ pullIso_hom_fst e e₁ fU w α, fun h => Iso.ext (SchemeTorsor.Hom.ext ?_)⟩
  refine ((Q₁.isPullback_pullbackFst j').paste_horiz e₁.isPullback).hom_ext ?_ ?_
  · exact h.trans (pullIso_hom_fst e e₁ fU w α).symm
  · rw [SchemeTorsor.Hom.hom_proj, SchemeTorsor.Hom.hom_proj]

/-- The restriction of the identity is the identity. -/
theorem restrict_idMap {f : Y ⟶ Y} (hf : f = 𝟙 Y) {j : U ⟶ Y} {fU : U ⟶ U} (hU : fU = 𝟙 U)
    (w : fU ≫ j = j ≫ f) : (idMap P hf).restrict fU w = idMap (P.pullback j) hU := by
  subst hf hU
  refine MapOver.ext ((P.isPullback_pullbackFst j).hom_ext ?_ ?_)
  · rw [restrict_hom_fst]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [restrict_hom_proj, idMap_hom, Category.comp_id, Category.id_comp]

/-- The restriction of a composite is the composite of the restrictions. -/
theorem restrict_compOver' {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} (d : MapOver g R Q) (e : MapOver f Q P)
    {h : Y'' ⟶ Y} (w : g ≫ f = h) {j : U ⟶ Y} {j' : U' ⟶ Y'} {j'' : U'' ⟶ Y''} (gU : U'' ⟶ U')
    (fU : U' ⟶ U) {hU : U'' ⟶ U} (wU : gU ≫ fU = hU) (wg : gU ≫ j' = j'' ≫ g)
    (wf : fU ≫ j = j' ≫ f) (wh : hU ≫ j = j'' ≫ h) :
    (d.compOver e w).restrict hU wh = (d.restrict gU wg).compOver (e.restrict fU wf) wU :=
  MapOver.ext (restrict_compOver d e w gU fU hU wU wg wf wh)

/-- Carrying back along identities. -/
theorem pullIso_idMap {f : Y ⟶ Y} (hf : f = 𝟙 Y) {j : U ⟶ Y} {fU : U ⟶ U} (hU : fU = 𝟙 U)
    (w : fU ≫ j = j ≫ f) (α : P.pullback j ≅ P₁.pullback j) :
    (idMap P hf).pullIso (idMap P₁ hf) fU w α = α := by
  refine (eq_pullIso_iff.2 ?_).symm
  rw [restrict_idMap hf hU, idMap_hom, idMap_hom, Category.id_comp, Category.comp_id]

/-- Carrying back along composites. -/
theorem pullIso_compOver {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} (d : MapOver g R Q) (d₁ : MapOver g R₁ Q₁)
    (e : MapOver f Q P) (e₁ : MapOver f Q₁ P₁) {h : Y'' ⟶ Y} (w : g ≫ f = h) {j : U ⟶ Y}
    {j' : U' ⟶ Y'} {j'' : U'' ⟶ Y''} (gU : U'' ⟶ U') (fU : U' ⟶ U) {hU : U'' ⟶ U}
    (wU : gU ≫ fU = hU) (wg : gU ≫ j' = j'' ≫ g) (wf : fU ≫ j = j' ≫ f) (wh : hU ≫ j = j'' ≫ h)
    (α : P.pullback j ≅ P₁.pullback j) :
    (d.compOver e w).pullIso (d₁.compOver e₁ w) hU wh α = d.pullIso d₁ gU wg (e.pullIso e₁ fU wf α) := by
  refine (eq_pullIso_iff.2 ?_).symm
  rw [restrict_compOver d e w gU fU hU wU wg wf wh, Category.assoc, ← pullIso_hom_fst e e₁ fU wf α]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e₁.hom) ((Category.assoc _ _ _).trans
    (pullIso_hom_fst d d₁ gU wg _))).trans (by simp only [Category.assoc]))

/-- Maps of torsors with equal composites have restrictions with equal composites. -/
theorem restrict_compOver_congr {Y₁ Z U₁ V : Over B} {Q₁ : SchemeTorsor G Y₁} {R : SchemeTorsor G Z}
    {f : Y' ⟶ Y} {f₁ : Y₁ ⟶ Y} {g : Z ⟶ Y'} {g₁ : Z ⟶ Y₁} {d : MapOver g R Q} {e : MapOver f Q P}
    {d₁ : MapOver g₁ R Q₁} {e₁ : MapOver f₁ Q₁ P} {w : g ≫ f = g₁ ≫ f₁}
    (h : d.compOver e w = d₁.compOver e₁ rfl) {j : U ⟶ Y} {j' : U' ⟶ Y'} {j₁ : U₁ ⟶ Y₁} {i : V ⟶ Z}
    {a : U' ⟶ U} {a₁ : U₁ ⟶ U} {b : V ⟶ U'} {b₁ : V ⟶ U₁} (hU : b ≫ a = b₁ ≫ a₁)
    (w₀ : b ≫ j' = i ≫ g) (w₁ : b₁ ≫ j₁ = i ≫ g₁) (v₀ : a ≫ j = j' ≫ f) (v₁ : a₁ ≫ j = j₁ ≫ f₁) :
    (d.restrict b w₀).compOver (e.restrict a v₀) hU =
      (d₁.restrict b₁ w₁).compOver (e₁.restrict a₁ v₁) rfl := by
  have hh : d.hom ≫ e.hom = d₁.hom ≫ e₁.hom := congrArg MapOver.hom h
  refine MapOver.ext ((P.isPullback_pullbackFst j).hom_ext ?_ ?_)
  · change ((d.restrict b w₀).hom ≫ (e.restrict a v₀).hom) ≫ P.pullbackFst j =
      ((d₁.restrict b₁ w₁).hom ≫ (e₁.restrict a₁ v₁).hom) ≫ P.pullbackFst j
    simp only [Category.assoc, restrict_hom_fst, restrict_hom_fst_assoc, hh]
  · change ((d.restrict b w₀).hom ≫ (e.restrict a v₀).hom) ≫ (P.pullback j).proj =
      ((d₁.restrict b₁ w₁).hom ≫ (e₁.restrict a₁ v₁).hom) ≫ (P.pullback j).proj
    simp only [Category.assoc, restrict_hom_proj, restrict_hom_proj_assoc, hU]

variable {S : SchemeTorsor G U} {S' : SchemeTorsor G U'}

/-- The source of a map of torsors is the inverse image of the target. -/
def isoPullback {j : U ⟶ Y} (e : MapOver j S P) : S ≅ P.pullback j :=
  SchemeTorsor.isoPullback e.hom e.isPullback e.act_hom

theorem isoPullback_hom_fst {j : U ⟶ Y} (e : MapOver j S P) :
    e.isoPullback.hom.hom ≫ P.pullbackFst j = e.hom :=
  SchemeTorsor.isoPullback_hom_fst _ _ _

/-- The inverse images of maps of torsors on a square of bases. -/
theorem isoPullback_hom_restrict {f : Y' ⟶ Y} {d : MapOver f Q P} {j : U ⟶ Y} {j' : U' ⟶ Y'}
    {fU : U' ⟶ U} (w : fU ≫ j = j' ≫ f) {e : MapOver j S P} {e' : MapOver j' S' Q}
    {t : MapOver fU S' S} (h : t.hom ≫ e.hom = e'.hom ≫ d.hom) :
    e'.isoPullback.hom.hom ≫ (d.restrict fU w).hom = t.hom ≫ e.isoPullback.hom.hom := by
  refine (P.isPullback_pullbackFst j).hom_ext ?_ ?_
  · rw [Category.assoc, restrict_hom_fst, ← Category.assoc, isoPullback_hom_fst, Category.assoc,
      isoPullback_hom_fst, h]
  · rw [Category.assoc, restrict_hom_proj, ← Category.assoc, SchemeTorsor.Hom.hom_proj,
      Category.assoc, SchemeTorsor.Hom.hom_proj, t.isPullback.w]

/-- Carrying back the isomorphism of the inverse images of two torsors to which one maps. -/
theorem pullIso_isoPullback {f : Y' ⟶ Y} {d : MapOver f Q P} {d₁ : MapOver f Q₁ P₁} {j : U ⟶ Y}
    {j' : U' ⟶ Y'} {fU : U' ⟶ U} (w : fU ≫ j = j' ≫ f) {e : MapOver j S P} {e₁ : MapOver j S P₁}
    {e' : MapOver j' S' Q} {e₁' : MapOver j' S' Q₁} (t : MapOver fU S' S)
    (h : t.compOver e w = e'.compOver d rfl) (h₁ : t.compOver e₁ w = e₁'.compOver d₁ rfl) :
    e'.isoPullback.symm ≪≫ e₁'.isoPullback =
      d.pullIso d₁ fU w (e.isoPullback.symm ≪≫ e₁.isoPullback) := by
  replace h : t.hom ≫ e.hom = e'.hom ≫ d.hom := congrArg MapOver.hom h
  replace h₁ : t.hom ≫ e₁.hom = e₁'.hom ≫ d₁.hom := congrArg MapOver.hom h₁
  refine eq_pullIso_iff.2 ?_
  have hi : e.isoPullback.hom.hom ≫ (e.isoPullback.symm ≪≫ e₁.isoPullback).hom.hom =
      e₁.isoPullback.hom.hom := by
    rw [← SchemeTorsor.comp_hom]
    exact congrArg SchemeTorsor.Hom.hom (by simp)
  have hi' : (e'.isoPullback.symm ≪≫ e₁'.isoPullback).hom.hom =
      e'.isoPullback.inv.hom ≫ e₁'.isoPullback.hom.hom := rfl
  have hid : e'.isoPullback.inv.hom ≫ e'.isoPullback.hom.hom = 𝟙 _ := by
    rw [← SchemeTorsor.comp_hom, e'.isoPullback.inv_hom_id, SchemeTorsor.id_hom]
  rw [hi', Category.assoc, ← Category.assoc e₁'.isoPullback.hom.hom, isoPullback_hom_fst, ← h₁,
    ← isoPullback_hom_fst e₁, ← hi, ← Category.assoc t.hom, ← Category.assoc t.hom,
    ← isoPullback_hom_restrict w h]
  simp only [Category.assoc]
  rw [← Category.assoc e'.isoPullback.inv.hom, hid, Category.id_comp]

end AlgebraicGeometry.SchemeTorsor.MapOver

end
