import Canon.Lemmas.CategoryTheory.ByValue
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The module of a module over the functions on an affine open

For an affine open `W` of a scheme, `moduleOn` sends a module `P` over the functions on `W` to the
direct image of `P^~`. A map from a quasi-coherent module `N` to it is the same as a semilinear
map from the sections of `N` over an affine open containing `W` to `P`. So these modules depend
functorially on a pair of an affine open and a module over its functions.

## Main definitions and results

* `AlgebraicGeometry.IsAffineOpen.moduleOn`: the functor, with quasi-coherent values;
* `AlgebraicGeometry.IsAffineOpen.toModuleOnSection`: the semilinear map of a map into it;
* `AlgebraicGeometry.IsAffineOpen.toModuleOn_ext`, `exists_toModuleOn`: it determines the map,
  and every semilinear map occurs.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.IsAffineOpen

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {W V : X.Opens} (hW : IsAffineOpen W)

/-- The direct image of `P^~` for a module `P` over the functions on an affine open. -/
def moduleOn : ModuleCat.{u} Γ(X, W) ⥤ X.Modules :=
  (tilde.functor Γ(X, W) ⋙ pushforward hW.fromSpec).byValue

/-- On a quasi-separated scheme, these modules are quasi-coherent. -/
theorem isQuasicoherent_moduleOn [QuasiSeparatedSpace X] (P : ModuleCat.{u} Γ(X, W)) :
    (hW.moduleOn.obj P).IsQuasicoherent := by
  have : IsAffine W.toScheme := hW
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.1 hW.isCompact
  have : QuasiCompact hW.fromSpec := inferInstanceAs (QuasiCompact (hW.isoSpec.inv ≫ W.ι))
  have : QuasiSeparated hW.fromSpec := inferInstanceAs (QuasiSeparated (hW.isoSpec.inv ≫ W.ι))
  have : ((tilde.functor Γ(X, W)).obj P).IsQuasicoherent :=
    inferInstanceAs (tilde P).IsQuasicoherent
  exact isQuasicoherent_pushforward_obj hW.fromSpec

/-- Global sections of `P^~` as elements of `P`. -/
def tildeValue (P : ModuleCat.{u} Γ(X, W)) :
    Γ(tilde P, (⊤ : (Spec Γ(X, W)).Opens)) ≃ₗ[Γ(X, W)] P :=
  (tilde.isoTop P).toLinearEquiv.symm

/-- The section of an element has that element as its value. -/
lemma tildeValue_toOpen (P : ModuleCat.{u} Γ(X, W)) (p : P) :
    tildeValue P (tilde.toOpen P ⊤ p) = p :=
  (tildeValue P).apply_symm_apply p

/-- The global sections of a map of tilde modules. -/
lemma tildeValue_map {P P' : ModuleCat.{u} Γ(X, W)} (u : P ⟶ P')
    (z : Γ(tilde P, (⊤ : (Spec Γ(X, W)).Opens))) :
    tildeValue P' ((tilde.map u).app ⊤ z) = u (tildeValue P z) := by
  obtain ⟨p, rfl⟩ := (tildeValue P).symm.surjective z
  rw [(tildeValue P).apply_symm_apply]
  exact (congrArg (tildeValue P') (congr($(tilde.toOpen_map_app u ⊤) p))).trans
    ((tildeValue P').apply_symm_apply (u p))

/-- The chart of `W` lies over every open containing `W`. -/
lemma top_le_fromSpec_preimage (h : W ≤ V) : ⊤ ≤ hW.fromSpec ⁻¹ᵁ V :=
  hW.fromSpec_preimage_self.ge.trans (hW.fromSpec.preimage_mono h)

/-- Functions on a larger open, in the chart of `W`. -/
lemma fromSpec_appLE_top (h : W ≤ V) (r : Γ(X, V)) :
    hW.fromSpec.appLE V ⊤ (hW.top_le_fromSpec_preimage h) r =
      (Spec Γ(X, W)).presheaf.map (⊤ : (Spec Γ(X, W)).Opens).leTop.op
        ((Scheme.ΓSpecIso Γ(X, W)).inv (X.presheaf.map (homOfLE h).op r)) := by
  have e : hW.fromSpec.appLE V ⊤ (hW.top_le_fromSpec_preimage h) =
      X.presheaf.map (homOfLE h).op ≫ (Scheme.ΓSpecIso Γ(X, W)).inv ≫
        (Spec Γ(X, W)).presheaf.map (⊤ : (Spec Γ(X, W)).Opens).leTop.op := by
    rw [← hW.fromSpec.map_appLE hW.fromSpec_preimage_self.ge (homOfLE h).op, Scheme.Hom.appLE,
      hW.fromSpec_app_self]
    simp only [Category.assoc, ← Functor.map_comp]
    rfl
  exact ConcreteCategory.congr_hom e r

variable {N : X.Modules} {P : ModuleCat.{u} Γ(X, W)}

/-- The map on sections over a larger open of a map into the module of `P`, with values in `P`. -/
def toModuleOnSection (h : W ≤ V) (f : N ⟶ hW.moduleOn.obj P) : Γ(N, V) →+ P :=
  AddMonoidHom.mk'
    (fun x ↦ tildeValue P ((tilde P).res (hW.top_le_fromSpec_preimage h) (f.app V x)))
    fun x y ↦ by simp only [Scheme.Modules.res, map_add]

/-- The map on sections is semilinear. -/
lemma toModuleOnSection_smul (h : W ≤ V) (f : N ⟶ hW.moduleOn.obj P) (r : Γ(X, V))
    (x : Γ(N, V)) :
    hW.toModuleOnSection h f (r • x) =
      X.presheaf.map (homOfLE h).op r • hW.toModuleOnSection h f x := by
  refine Eq.trans (congrArg (tildeValue P) ?_) ((tildeValue P).map_smul _ _)
  refine (congrArg ((tilde P).res _) (Hom.app_smul f r x)).trans ?_
  refine (res_smul (hW.top_le_fromSpec_preimage h) (hW.fromSpec.app V r) _).trans ?_
  rw [smul_Spec_def]
  exact congrArg (· • _) (hW.fromSpec_appLE_top h r)

/-- Composing with the map of a linear map composes the maps on sections. -/
lemma toModuleOnSection_comp_map (h : W ≤ V) (f : N ⟶ hW.moduleOn.obj P)
    {P' : ModuleCat.{u} Γ(X, W)} (u : P ⟶ P') (x : Γ(N, V)) :
    hW.toModuleOnSection h (f ≫ hW.moduleOn.map u) x = u (hW.toModuleOnSection h f x) :=
  (congrArg (tildeValue P') (res_app (tilde.map u) _ _)).trans (tildeValue_map u _)

/-- Precomposition composes the maps on sections. -/
lemma toModuleOnSection_comp (h : W ≤ V) {N' : X.Modules} (g : N' ⟶ N)
    (f : N ⟶ hW.moduleOn.obj P) (x : Γ(N', V)) :
    hW.toModuleOnSection h (g ≫ f) x = hW.toModuleOnSection h f (g.app V x) :=
  rfl

/-- The transpose of a map into the module of `P`, on sections from a larger open. -/
lemma transpose_pullbackSection (h : W ≤ V) (f : N ⟶ hW.moduleOn.obj P) (x : Γ(N, V)) :
    (((pullbackPushforwardAdjunction hW.fromSpec).homEquiv N (tilde P)).symm f).app ⊤
        (pullbackSectionHom hW.fromSpec N (hW.top_le_fromSpec_preimage h) x) =
      (tilde P).res (hW.top_le_fromSpec_preimage h) (f.app V x) := by
  let adj := pullbackPushforwardAdjunction hW.fromSpec
  obtain ⟨f', rfl⟩ := (adj.homEquiv N (tilde P)).surjective f
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_unit]
  exact (res_app f' (hW.top_le_fromSpec_preimage h) ((adj.unit.app N).app V x)).symm

variable [N.IsQuasicoherent] (hV : IsAffineOpen V)

/-- Maps out of an object that a natural map covers are determined by their values. -/
private lemma eq_of_map_eq {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
    (ε : G ⋙ F ⟶ 𝟭 D) {M M' : D} (hM : Epi (ε.app M)) {a b : M ⟶ M'} (h : G.map a = G.map b) :
    a = b :=
  hM.left_cancellation _ _ ((ε.naturality a).symm.trans
    ((congrArg (fun x ↦ F.map x ≫ ε.app M') h).trans (ε.naturality b)))

include hV in
/-- A map from a quasi-coherent module into the module of `P` is determined by its map on the
sections over an affine open containing `W`. -/
theorem toModuleOn_ext (h : W ≤ V) {f g : N ⟶ hW.moduleOn.obj P}
    (hfg : ∀ x, hW.toModuleOnSection h f x = hW.toModuleOnSection h g x) : f = g := by
  let G := (Scheme.Modules.pullback hW.fromSpec).obj N
  have : G.IsQuasicoherent := isQuasicoherent_pullback_obj hW.fromSpec N
  have : IsIso G.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent G
  let e := (pullbackPushforwardAdjunction hW.fromSpec).homEquiv N (tilde P)
  apply e.symm.injective
  have hbc := isBaseChangeMap_pullbackSection hW.fromSpec N hV
    (isAffineOpen_top _) (hW.top_le_fromSpec_preimage h)
  let lin (a : G ⟶ tilde P) : Γ(G, ⊤) →ₗ[Γ(Spec Γ(X, W), ⊤)] Γ(tilde P, ⊤) :=
    { toFun := a.app ⊤, map_add' := fun y z ↦ map_add _ _ _,
      map_smul' := fun r y ↦ Hom.app_smul a r y }
  have hlin : lin (e.symm f) = lin (e.symm g) := hbc.hom_ext fun x ↦ by
    refine (hW.transpose_pullbackSection h f x).trans (Eq.trans ?_
      (hW.transpose_pullbackSection h g x).symm)
    exact (tildeValue P).injective (hfg x)
  exact eq_of_map_eq fromTildeΓNatTrans (inferInstanceAs (Epi G.fromTildeΓ))
    (ModuleCat.hom_ext (LinearMap.ext fun y ↦ LinearMap.congr_fun hlin y))

/-- A linear map out of the global sections of a module which is the tilde of them comes from a map
of modules. -/
private lemma exists_app_eq_toOpen {R : CommRingCat.{u}} {G : (Spec R).Modules}
    (hG : IsIso G.fromTildeΓ) {Q : ModuleCat.{u} R}
    (w : (modulesSpecToSheaf.obj G).presheaf.obj (op ⊤) ⟶ Q) :
    ∃ f : G ⟶ tilde Q, ∀ y : Γ(G, ⊤), f.app ⊤ y = tilde.toOpen Q ⊤ (w y) := by
  obtain ⟨f, hf⟩ : ∃ f : G ⟶ tilde Q, G.fromTildeΓ ≫ f = tilde.map (R := R) w :=
    ⟨_, IsIso.hom_inv_id_assoc G.fromTildeΓ (tilde.map (R := R) w)⟩
  refine ⟨f, fun y ↦ ?_⟩
  have hy : G.fromTildeΓ.app ⊤
      (tilde.toOpen ((modulesSpecToSheaf.obj G).presheaf.obj (op ⊤)) ⊤ y) = y :=
    (congr($(G.toOpen_fromTildeΓ_app ⊤) y)).trans
      (ConcreteCategory.congr_hom ((modulesSpecToSheaf.obj G).obj.map_id (op ⊤)) y)
  refine (congrArg (f.app ⊤) hy.symm).trans ((congr(($hf).app ⊤ $(rfl))).trans ?_)
  exact congr($(tilde.toOpen_map_app w ⊤) y)

include hV in
/-- Every semilinear map from the sections over an affine open containing `W` to `P` comes from a
map into the module of `P`. -/
theorem exists_toModuleOn (h : W ≤ V) (v : Γ(N, V) →+ P)
    (hv : ∀ (r : Γ(X, V)) x, v (r • x) = X.presheaf.map (homOfLE h).op r • v x) :
    ∃ f : N ⟶ hW.moduleOn.obj P, ∀ x, hW.toModuleOnSection h f x = v x := by
  let G := (Scheme.Modules.pullback hW.fromSpec).obj N
  have : G.IsQuasicoherent := isQuasicoherent_pullback_obj hW.fromSpec N
  have : IsIso G.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent G
  have hbc := isBaseChangeMap_pullbackSection hW.fromSpec N hV
    (isAffineOpen_top _) (hW.top_le_fromSpec_preimage h)
  obtain ⟨w, hw, -⟩ := hbc.existsUnique Γ(tilde P, ⊤)
    ((tildeValue P).symm.toAddMonoidHom.comp v) fun r x ↦ by
      refine (congrArg (tildeValue P).symm (hv r x)).trans
        (((tildeValue P).symm.map_smul _ _).trans ?_)
      rw [smul_Spec_def]
      exact congrArg (· • _) (hW.fromSpec_appLE_top h r).symm
  let L : Γ(G, ⊤) →ₗ[Γ(X, W)] P :=
    { toFun := fun y ↦ tildeValue P (w y)
      map_add' := fun y z ↦ by rw [map_add, map_add]
      map_smul' := fun r y ↦ (congrArg (tildeValue P)
        (w.map_smul ((Spec Γ(X, W)).presheaf.map (⊤ : (Spec Γ(X, W)).Opens).leTop.op
          ((Scheme.ΓSpecIso Γ(X, W)).inv r)) y)).trans ((tildeValue P).map_smul r (w y)) }
  obtain ⟨f', hf'⟩ := exists_app_eq_toOpen ‹_› (ModuleCat.ofHom (X := Γ(G, ⊤)) L)
  let e := (pullbackPushforwardAdjunction hW.fromSpec).homEquiv N (tilde P)
  refine ⟨e f', fun x ↦ ?_⟩
  have ht := hW.transpose_pullbackSection h (e f') x
  rw [e.symm_apply_apply] at ht
  refine (congrArg (tildeValue P) (ht.symm.trans (hf' _))).trans
    ((tildeValue_toOpen P _).trans ((congrArg (tildeValue P) (hw x)).trans ?_))
  exact (tildeValue P).apply_symm_apply (v x)

end AlgebraicGeometry.IsAffineOpen
