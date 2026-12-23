import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The part of a module over an open

For an open `W` of a scheme, `openPart W M` is `j_* j^* M` for the inclusion `j` of `W`: its
sections over `V` are the sections of `M` over `W ⊓ V`. These modules are contravariant in `W`,
with restriction as transition maps.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.openPart`: the functor;
* `AlgebraicGeometry.Scheme.Modules.openPartRes`, `toOpenPart`: the transition maps and the map
  from the identity;
* `isQuasicoherent_openPart`: quasi-coherence, for affine `W` in a quasi-separated scheme.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

/-- The part of a module over an open: restrict to it and push forward. -/
def openPart (W : X.Opens) : X.Modules ⥤ X.Modules :=
  restrictFunctor W.ι ⋙ pushforward W.ι

instance additive_restrictFunctor {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] :
    (restrictFunctor f).Additive :=
  ⟨fun {_ _ _ _} ↦ hom_ext _ _ fun _ ↦ rfl⟩

instance (W : X.Opens) : (openPart W).Additive := by
  unfold openPart
  infer_instance

/-- The open whose sections of a module are the sections of its part over `W` on `V`. -/
abbrev partOpen (W V : X.Opens) : X.Opens := W.ι ''ᵁ W.ι ⁻¹ᵁ V

lemma partOpen_eq (W V : X.Opens) : partOpen W V = W ⊓ V := by
  simp [partOpen, Scheme.Hom.image_preimage_eq_opensRange_inf]

lemma partOpen_mono {W W' : X.Opens} (h : W' ≤ W) (V : X.Opens) :
    partOpen W' V ≤ partOpen W V := by
  simpa [partOpen_eq] using inf_le_inf_right V h

lemma partOpen_le (W V : X.Opens) : partOpen W V ≤ V :=
  W.ι.image_preimage_le V

/-- Sections of the part of `M` over `W`, as sections of `M`. -/
abbrev partSection {W : X.Opens} {M : X.Modules} {V : X.Opens}
    (x : Γ((openPart W).obj M, V)) : Γ(M, partOpen W V) := x

lemma smul_openPart {W : X.Opens} {M : X.Modules} {V : X.Opens} (r : Γ(X, V))
    (x : Γ((openPart W).obj M, V)) :
    partSection (r • x) =
      X.presheaf.map (homOfLE (partOpen_le W V)).op r • partSection x := by
  change ((W.ι.appIso (W.ι ⁻¹ᵁ V)).inv (W.ι.app V r)) • partSection x = _
  rw [W.ι_appIso, W.ι_app]
  rfl

lemma openPart_map_app {W : X.Opens} {M N : X.Modules} (φ : M ⟶ N) (V : X.Opens)
    (x : Γ((openPart W).obj M, V)) :
    partSection (((openPart W).map φ).app V x) = φ.app (partOpen W V) (partSection x) := rfl

lemma openPart_map_eq_res {W : X.Opens} {M : X.Modules} {V V' : X.Opens} (h : V' ≤ V)
    (x : Γ((openPart W).obj M, V)) :
    partSection (((openPart W).obj M).res h x) =
      M.res (W.ι.image_mono (W.ι.preimage_mono h)) (partSection x) := rfl


/-- Restriction of the sections of a part to those of the part over a smaller open. -/
def partRes {W W' : X.Opens} (h : W' ≤ W) (M : X.Modules) (V : X.Opens) :
    Γ((openPart W).obj M, V) ⟶ Γ((openPart W').obj M, V) :=
  M.presheaf.map (homOfLE (partOpen_mono h V)).op

lemma openPart_presheaf_map (W : X.Opens) (M : X.Modules) {V V' : X.Opens} (i : V' ⟶ V) :
    ((openPart W).obj M).presheaf.map i.op =
      M.presheaf.map (homOfLE (W.ι.image_mono (W.ι.preimage_mono (leOfHom i)))).op := rfl

lemma partRes_naturality {W W' : X.Opens} (h : W' ≤ W) (M : X.Modules) {V V' : X.Opens}
    (i : V' ⟶ V) :
    ((openPart W).obj M).presheaf.map i.op ≫ partRes h M V' =
      partRes h M V ≫ ((openPart W').obj M).presheaf.map i.op := by
  rw [openPart_presheaf_map, openPart_presheaf_map]
  change M.presheaf.map _ ≫ M.presheaf.map _ = M.presheaf.map _ ≫ M.presheaf.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Restriction to the part over a smaller open, on presheaves of groups. -/
def partResPresheaf {W W' : X.Opens} (h : W' ≤ W) (M : X.Modules) :
    ((openPart W).obj M).presheaf ⟶ ((openPart W').obj M).presheaf where
  app V := partRes h M V.unop
  naturality _ _ i := partRes_naturality h M i.unop

lemma partRes_smul {W W' : X.Opens} (h : W' ≤ W) (M : X.Modules) (V : X.Opens) (r : Γ(X, V))
    (x : Γ((openPart W).obj M, V)) : partRes h M V (r • x) = r • partRes h M V x := by
  change M.res (partOpen_mono h V) (partSection (W := W) (M := M) (r • x)) = _
  rw [smul_openPart, res_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact (smul_openPart (W := W') (M := M) r _).symm

/-- Restriction to the part over a smaller open, for one module. -/
def openPartResApp {W W' : X.Opens} (h : W' ≤ W) (M : X.Modules) :
    (openPart W).obj M ⟶ (openPart W').obj M :=
  fullyFaithfulToPresheafOfModules.preimage
    (PresheafOfModules.homMk (partResPresheaf h M) fun V r x ↦ partRes_smul h M V.unop r x)

lemma openPartResApp_app {W W' : X.Opens} (h : W' ≤ W) (M : X.Modules) (V : X.Opens) :
    (openPartResApp h M).app V = partRes h M V := rfl


lemma partRes_naturality_module {W W' : X.Opens} (h : W' ≤ W) {M N : X.Modules} (φ : M ⟶ N)
    (V : X.Opens) :
    ((openPart W).map φ).app V ≫ partRes h N V = partRes h M V ≫ ((openPart W').map φ).app V :=
  AddCommGrpCat.ext fun x ↦ res_app φ (partOpen_mono h V) (partSection x)

/-- Restriction to the part over a smaller open, natural in the module. -/
def openPartRes {W W' : X.Opens} (h : W' ≤ W) : openPart W ⟶ openPart W' where
  app := openPartResApp h
  naturality M N φ := by
    refine hom_ext _ _ fun V ↦ ?_
    rw [Hom.comp_app, Hom.comp_app, openPartResApp_app, openPartResApp_app]
    exact partRes_naturality_module h φ V

@[simp]
lemma openPartRes_app_app {W W' : X.Opens} (h : W' ≤ W) (M : X.Modules) (V : X.Opens) :
    ((openPartRes h).app M).app V = partRes h M V :=
  openPartResApp_app h M V

lemma partRes_self (W : X.Opens) (M : X.Modules) (V : X.Opens) :
    partRes (le_refl W) M V = 𝟙 _ :=
  M.presheaf.map_id _

lemma partRes_comp {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W') (M : X.Modules)
    (V : X.Opens) : partRes h M V ≫ partRes h' M V = partRes (h'.trans h) M V :=
  (M.presheaf.map_comp _ _).symm

lemma openPartRes_id (W : X.Opens) : openPartRes (le_refl W) = 𝟙 _ := by
  refine NatTrans.ext (funext fun M ↦ hom_ext _ _ fun V ↦ ?_)
  rw [openPartRes_app_app, partRes_self, NatTrans.id_app, Hom.id_app]

@[reassoc]
lemma openPartRes_comp {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W') :
    openPartRes h ≫ openPartRes h' = openPartRes (h'.trans h) := by
  refine NatTrans.ext (funext fun M ↦ hom_ext _ _ fun V ↦ ?_)
  rw [NatTrans.comp_app, Hom.comp_app, openPartRes_app_app, openPartRes_app_app,
    openPartRes_app_app, partRes_comp]

/-- A module maps to its part over any open by restriction: the unit of the adjunction. -/
def toOpenPart (W : X.Opens) : 𝟭 X.Modules ⟶ openPart W :=
  (restrictAdjunction W.ι).unit

lemma toOpenPart_app_app (W : X.Opens) (M : X.Modules) (V : X.Opens) :
    ((toOpenPart W).app M).app V = M.presheaf.map (homOfLE (partOpen_le W V)).op :=
  restrictAdjunction_unit_app_app W.ι M V

lemma toOpenPart_comp_openPartRes {W W' : X.Opens} (h : W' ≤ W) :
    toOpenPart W ≫ openPartRes h = toOpenPart W' := by
  refine NatTrans.ext (funext fun M ↦ hom_ext _ _ fun V ↦ ?_)
  rw [NatTrans.comp_app, Hom.comp_app, toOpenPart_app_app, toOpenPart_app_app, openPartRes_app_app]
  exact (M.presheaf.map_comp _ _).symm

/-- The part over `⊤` is everything. -/
lemma isIso_toOpenPart_top_app (M : X.Modules) : IsIso ((toOpenPart (⊤ : X.Opens)).app M) := by
  refine Hom.isIso_iff_isIso_app.2 fun V ↦ ?_
  rw [toOpenPart_app_app]
  have : IsIso (homOfLE (partOpen_le ⊤ V)) := ⟨homOfLE (by simp [partOpen_eq]), rfl, rfl⟩
  exact Functor.map_isIso M.presheaf _

/-- The part of a quasi-coherent module over an affine open is quasi-coherent if the scheme is
quasi-separated. -/
theorem isQuasicoherent_openPart [QuasiSeparatedSpace X] {W : X.Opens} (hW : IsAffineOpen W)
    (M : X.Modules) [M.IsQuasicoherent] : ((openPart W).obj M).IsQuasicoherent := by
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.1 hW.isCompact
  have : IsAffine W.toScheme := hW
  have : (M.restrict W.ι).IsQuasicoherent := inferInstance
  exact isQuasicoherent_pushforward_obj W.ι

end AlgebraicGeometry.Scheme.Modules
