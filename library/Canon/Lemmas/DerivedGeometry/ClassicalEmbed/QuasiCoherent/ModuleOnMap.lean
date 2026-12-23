import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnKFlat

/-!
# Semilinear maps and the modules of modules on affine opens

A semilinear map from a module over the functions on an affine open `W` to one over the functions
on an affine open `W' ≤ W` gives a map of their modules on the scheme, functorially. A
quasi-coherent module maps to the module of its sections over `W`, bijectively on the sections
over affine opens in `W`.

## Main definitions and results

* `AlgebraicGeometry.IsAffineOpen.moduleOnMap`, with `toModuleOnSection_comp_moduleOnMap`;
* `AlgebraicGeometry.IsAffineOpen.toModuleOn`: the unit, with `bijective_toModuleOn_app`;
* `AlgebraicGeometry.Scheme.Modules.bijective_app_of_le`: bijectivity passes to smaller affines.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

variable {X : Scheme.{u}} {W W' W'' V V' : X.Opens}

/-- A map of quasi-coherent modules bijective on sections over an affine open is bijective on the
sections over the affine opens inside it. -/
theorem Scheme.Modules.bijective_app_of_le {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) (hW : IsAffineOpen W) (hV : IsAffineOpen V) (h : V ≤ W)
    (hf : Function.Bijective (f.app W)) : Function.Bijective (f.app V) := by
  let e : Γ(M, W) ≃+ Γ(N, W) := AddEquiv.ofBijective (f.app W).hom hf
  let lin : Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V) :=
    { toFun := f.app V, map_add' := fun x y ↦ map_add _ x y,
      map_smul' := fun r x ↦ Hom.app_smul f r x }
  refine (isBaseChangeMap_res M hW hV h).bijective_of_comp
    ((isBaseChangeMap_res N hW hV h).of_addEquiv (u' := (N.presheaf.map (homOfLE h).op).hom.comp
      e.toAddMonoidHom) (RingEquiv.refl _) (RingEquiv.refl _) (fun _ ↦ rfl) e.symm (AddEquiv.refl _)
      (fun r x ↦ e.injective ?_) (fun _ _ ↦ rfl) fun x ↦ ?_) lin fun x ↦ ?_
  · rw [e.apply_symm_apply]
    exact ((Hom.app_smul f r (e.symm x)).trans (congrArg (r • ·) (e.apply_symm_apply x))).symm
  · exact congrArg (N.presheaf.map (homOfLE h).op) (e.apply_symm_apply x)
  · exact (res_app f h x).symm

namespace IsAffineOpen

variable (hW : IsAffineOpen W) {N : X.Modules} {P : ModuleCat.{u} Γ(X, W)}

/-- The map on sections commutes with restriction. -/
lemma toModuleOnSection_res (h : W ≤ V') (h' : V' ≤ V) (f : N ⟶ hW.moduleOn.obj P) (x : Γ(N, V)) :
    hW.toModuleOnSection h f (N.res h' x) = hW.toModuleOnSection (h.trans h') f x := by
  refine congrArg (tildeValue P) ?_
  refine (congrArg ((tilde P).res (hW.top_le_fromSpec_preimage h)) (res_app f h' x).symm).trans ?_
  exact res_res (M := tilde P) _ _ _

/-- The sections of the module of `P` over any open are those over its part in `W`. -/
lemma bijective_res_moduleOn (h : V' ≤ V) (h' : W ⊓ V ≤ V') :
    Function.Bijective ((hW.moduleOn.obj P).res h) := by
  have e : hW.fromSpec ⁻¹ᵁ V ≤ hW.fromSpec ⁻¹ᵁ V' := by
    intro x hx
    exact h' ⟨hW.range_fromSpec.le ⟨x, rfl⟩, hx⟩
  change Function.Bijective ((tilde P).res (hW.fromSpec.preimage_mono h))
  exact ⟨res_injective_of_le _ e, fun y ↦ ⟨(tilde P).res e y, by rw [res_res, res_self]⟩⟩

/-- The sections over `W` of the module of `P` are the elements of `P`. -/
lemma bijective_toModuleOnSection_id :
    Function.Bijective (hW.toModuleOnSection le_rfl (𝟙 (hW.moduleOn.obj P))) := by
  refine (tildeValue P).bijective.comp ?_
  change Function.Bijective ((tilde P).res (hW.top_le_fromSpec_preimage le_rfl))
  exact ⟨res_injective_of_le _ le_top, fun y ↦ ⟨(tilde P).res le_top y, by rw [res_res, res_self]⟩⟩

variable [QuasiSeparatedSpace X] (hW' : IsAffineOpen W') {P' : ModuleCat.{u} Γ(X, W')}

/-- A semilinear map gives a map of modules on the scheme. -/
lemma exists_moduleOnMap (h : W' ≤ W) (g : P →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] P') :
    ∃ f : hW.moduleOn.obj P ⟶ hW'.moduleOn.obj P', ∀ x, hW'.toModuleOnSection h f x =
      g (hW.toModuleOnSection le_rfl (𝟙 (hW.moduleOn.obj P)) x) :=
  have := hW.isQuasicoherent_moduleOn P
  hW'.exists_toModuleOn hW h
    (g.toAddMonoidHom.comp (hW.toModuleOnSection le_rfl (𝟙 (hW.moduleOn.obj P))))
    fun r x ↦ by
      refine (congrArg g (hW.toModuleOnSection_smul le_rfl _ r x)).trans
        ((g.map_smulₛₗ _ _).trans (congrArg (fun s ↦ (X.presheaf.map (homOfLE h).op) s • _) ?_))
      exact ConcreteCategory.congr_hom (X.presheaf.map_id (op W)) r

/-- The map of modules on the scheme given by a semilinear map. -/
def moduleOnMap (h : W' ≤ W) (g : P →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] P') :
    hW.moduleOn.obj P ⟶ hW'.moduleOn.obj P' :=
  (hW.exists_moduleOnMap hW' h g).choose

variable {hW hW'}

/-- The value of a map followed by the map of a semilinear map. -/
lemma toModuleOnSection_comp_moduleOnMap (h : W' ≤ W) (h' : W ≤ V)
    (g : P →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] P') (f : N ⟶ hW.moduleOn.obj P) (x : Γ(N, V)) :
    hW'.toModuleOnSection (h.trans h') (f ≫ hW.moduleOnMap hW' h g) x =
      g (hW.toModuleOnSection h' f x) := by
  have := hW.isQuasicoherent_moduleOn P
  rw [toModuleOnSection_comp, ← hW'.toModuleOnSection_res h h', moduleOnMap]
  refine ((hW.exists_moduleOnMap hW' h g).choose_spec _).trans (congrArg g ?_)
  exact hW.toModuleOnSection_res le_rfl h' (𝟙 (hW.moduleOn.obj P)) (f.app V x)

/-- The identity gives the identity. -/
lemma moduleOnMap_id (g : P →ₛₗ[(X.presheaf.map (homOfLE (le_refl W)).op).hom] P)
    (hg : ∀ x, g x = x) : hW.moduleOnMap hW le_rfl g = 𝟙 _ := by
  have := hW.isQuasicoherent_moduleOn P
  refine hW.toModuleOn_ext hW le_rfl fun x ↦ ?_
  rw [← Category.id_comp (hW.moduleOnMap hW le_rfl g)]
  exact (toModuleOnSection_comp_moduleOnMap le_rfl le_rfl g _ x).trans (hg _)

/-- Composites of semilinear maps give composites. -/
lemma moduleOnMap_comp {hW'' : IsAffineOpen W''} {P'' : ModuleCat.{u} Γ(X, W'')} (h : W' ≤ W)
    (h' : W'' ≤ W') (g : P →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] P')
    (g' : P' →ₛₗ[(X.presheaf.map (homOfLE h').op).hom] P'')
    (g'' : P →ₛₗ[(X.presheaf.map (homOfLE (h'.trans h)).op).hom] P'')
    (hg : ∀ x, g'' x = g' (g x)) :
    hW.moduleOnMap hW' h g ≫ hW'.moduleOnMap hW'' h' g' =
      hW.moduleOnMap hW'' (h'.trans h) g'' := by
  have := hW.isQuasicoherent_moduleOn P
  refine hW''.toModuleOn_ext hW (h'.trans h) fun x ↦ ?_
  refine (toModuleOnSection_comp_moduleOnMap h' h g' _ x).trans ?_
  rw [← Category.id_comp (hW.moduleOnMap hW' h g), ← Category.id_comp (hW.moduleOnMap hW'' _ g'')]
  refine (congrArg g' (toModuleOnSection_comp_moduleOnMap h le_rfl g _ x)).trans ?_
  exact ((toModuleOnSection_comp_moduleOnMap (h'.trans h) le_rfl g'' _ x).trans (hg _)).symm

/-- The maps of semilinear maps commute with those of linear maps. -/
lemma moduleOnMap_naturality {Q : ModuleCat.{u} Γ(X, W)} {Q' : ModuleCat.{u} Γ(X, W')}
    (h : W' ≤ W) (g : P →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] P')
    (k : Q →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] Q') (a : P ⟶ Q) (b : P' ⟶ Q')
    (hg : ∀ x, k (a x) = b (g x)) :
    hW.moduleOnMap hW' h g ≫ hW'.moduleOn.map b = hW.moduleOn.map a ≫ hW.moduleOnMap hW' h k := by
  have := hW.isQuasicoherent_moduleOn P
  refine hW'.toModuleOn_ext hW h fun x ↦ ?_
  rw [← Category.id_comp (hW.moduleOnMap hW' h g), ← Category.id_comp (hW.moduleOn.map a)]
  refine (hW'.toModuleOnSection_comp_map h _ b x).trans ?_
  refine Eq.trans ?_ (toModuleOnSection_comp_moduleOnMap h le_rfl k _ x).symm
  rw [hW.toModuleOnSection_comp_map le_rfl (𝟙 _) a x, hg]
  exact congrArg b (toModuleOnSection_comp_moduleOnMap h le_rfl g _ x)

variable (hW)

omit [QuasiSeparatedSpace X] in
/-- A quasi-coherent module maps to the module of its sections over `W` by the identity there. -/
lemma exists_toModuleOnUnit (M : X.Modules) [M.IsQuasicoherent] :
    ∃ f : M ⟶ hW.moduleOn.obj ((openModuleSections W).obj M),
      ∀ x : Γ(M, W), hW.toModuleOnSection le_rfl f x = x :=
  hW.exists_toModuleOn (P := (openModuleSections W).obj M) hW le_rfl (AddMonoidHom.id Γ(M, W))
    fun r x ↦ congrArg (fun (s : Γ(X, W)) ↦ (s • x : Γ(M, W)))
      (ConcreteCategory.congr_hom (X.presheaf.map_id (op W)) r).symm

/-- A quasi-coherent module maps to the module of its sections over `W`. -/
def toModuleOn (M : X.Modules) [M.IsQuasicoherent] :
    M ⟶ hW.moduleOn.obj ((openModuleSections W).obj M) :=
  (hW.exists_toModuleOnUnit M).choose

omit [QuasiSeparatedSpace X] in
/-- The unit is the identity on sections over `W`. -/
lemma toModuleOnSection_toModuleOn (M : X.Modules) [M.IsQuasicoherent] (x : Γ(M, W)) :
    hW.toModuleOnSection le_rfl (hW.toModuleOn M) x = x :=
  (hW.exists_toModuleOnUnit M).choose_spec x

omit [QuasiSeparatedSpace X] in
/-- The unit is natural. -/
lemma toModuleOn_naturality {M M' : X.Modules} [M.IsQuasicoherent] [M'.IsQuasicoherent]
    (f : M ⟶ M') :
    f ≫ hW.toModuleOn M' = hW.toModuleOn M ≫ hW.moduleOn.map ((openModuleSections W).map f) := by
  refine hW.toModuleOn_ext hW le_rfl fun x ↦ ?_
  rw [toModuleOnSection_comp, toModuleOnSection_toModuleOn, toModuleOnSection_comp_map,
    toModuleOnSection_toModuleOn]
  rfl

/-- The unit is bijective on sections over `W`. -/
lemma bijective_toModuleOn_app (M : X.Modules) [M.IsQuasicoherent] (hV : IsAffineOpen V)
    (h : V ≤ W) : Function.Bijective ((hW.toModuleOn M).app V) := by
  have := hW.isQuasicoherent_moduleOn ((openModuleSections W).obj M)
  refine bijective_app_of_le (hW.toModuleOn M) hW hV h ?_
  have h₂ := hW.bijective_toModuleOnSection_id (P := (openModuleSections W).obj M)
  refine ⟨fun x y e ↦ ?_, fun z ↦ ⟨hW.toModuleOnSection le_rfl (𝟙 _) z, h₂.1 ?_⟩⟩
  · rw [← hW.toModuleOnSection_toModuleOn M x, ← hW.toModuleOnSection_toModuleOn M y]
    exact congrArg (hW.toModuleOnSection le_rfl (𝟙 _)) e
  · exact hW.toModuleOnSection_toModuleOn M _

/-- Restrictions of sections are compatible with the units. -/
lemma toModuleOn_comp_moduleOnMap (M : X.Modules) [M.IsQuasicoherent] (h : W' ≤ W)
    (g : (openModuleSections W).obj M →ₛₗ[(X.presheaf.map (homOfLE h).op).hom]
      (openModuleSections W').obj M) (hg : ∀ x, g x = M.res h x) :
    hW.toModuleOn M ≫ hW.moduleOnMap hW' h g = hW'.toModuleOn M := by
  refine hW'.toModuleOn_ext hW h fun x ↦ ?_
  refine ((toModuleOnSection_comp_moduleOnMap h le_rfl g _ x).trans
    ((congrArg g (hW.toModuleOnSection_toModuleOn M x)).trans (hg x))).trans ?_
  exact ((hW'.toModuleOnSection_res le_rfl h (hW'.toModuleOn M) x).symm.trans
    (hW'.toModuleOnSection_toModuleOn M _)).symm

end IsAffineOpen

end AlgebraicGeometry
