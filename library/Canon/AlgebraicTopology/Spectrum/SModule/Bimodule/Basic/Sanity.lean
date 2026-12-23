import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule.Basic
import Canon.Models.BasedSetSmash
import Canon.Lemmas.FoundationalLemmas.RelativeSmash.LSpectrumCoequalizers
import Canon.Lemmas.StableHomotopy.BasedSetActions
import Canon.Lemmas.StableHomotopy.BasedSetWords

/-!
# Tests for right modules, bimodules and the smash product over an S-algebra

* Right modules and bimodules: over `S` the right action is forced; every left module is an
  `(R, S)`-bimodule and `R` is an `(R, R)`-bimodule; over `(ℤ, 0)` in the model of based sets the
  laws hold on points, and two candidate actions that break them are not structures.
* A bimodule is a pair of commuting modules over `R` and `R'^op`; `ℚ` is a `(ℚ, ℤ)`-bimodule.
* Opposites: a left `R`-action `μ` is the same as a right `R^op`-action `μ ∘ τ`; over words in two
  letters, which do not commute, concatenation is a right action and its reverse is not.
* The quotient map `M ∧ N → M ∧_R N`: the universal property among S-modules, the values `M ∧_S N`
  and `R ∧_R M = M`, and `ℚ ∧_ℤ ℤ`, where `(1/2, 2)` and `(1, 1)` agree and `(2, 1)` differs.
* For the linear isometries monad, the case of the source, `𝕃`-spectra have coequalizers: the
  quotient map exists for all modules over all S-algebras and is their coequalizer of S-modules.
-/

namespace CoordinateFree

noncomputable section

universe u v

open CategoryTheory Limits

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

namespace LSmashStructure

variable (L) in
/-- The sphere `S` as an S-algebra, with unit `1 : S → S` and product `λ_S`. -/
def sphereSAlgebra (hS : L.IsSModule L.sphere)
    (hτ : (L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere = L.unitMap.app L.sphere) :
    L.SAlgebra where
  carrier := ⟨L.sphere, hS⟩
  unit := 𝟙 _
  mul := L.unitMap.app L.sphere
  mul_assoc := by
    have h := L.unitMap.naturality (L.unitMap.app L.sphere)
    simp only [Functor.id_map, Functor.id_obj] at h
    change (L.smash.map (L.unitMap.app L.sphere)).app L.sphere ≫ L.unitMap.app L.sphere =
      (L.assoc L.sphere L.sphere L.sphere).hom ≫
        (L.smash.obj L.sphere).map (L.unitMap.app L.sphere) ≫ L.unitMap.app L.sphere
    rw [← L.unitMap_assoc, Category.assoc, ← h]
  unit_mul := by
    change (L.smash.map (𝟙 L.sphere)).app L.sphere ≫ L.unitMap.app L.sphere = _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  mul_unit := by
    change (L.smash.obj L.sphere).map (𝟙 L.sphere) ≫ L.unitMap.app L.sphere = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, hτ]

namespace SAlgebra

/-- Over `R = S` the action of a right module is forced to be `λ ∘ τ`. -/
theorem RightMod.ract_eq_of_sphere (hS : L.IsSModule L.sphere)
    (hτ : (L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere = L.unitMap.app L.sphere)
    (M : (L.sphereSAlgebra hS hτ).RightMod) :
    M.ract = (L.braid M.carrier L.sphere).hom ≫ L.unitMap.app M.carrier := by
  have h := M.ract_unit
  change (L.smash.obj M.carrier).map (𝟙 L.sphere) ≫ M.ract = _ at h
  rw [CategoryTheory.Functor.map_id] at h
  exact (Category.id_comp M.ract).symm.trans h

/-- Every left `R`-module is an `(R, S)`-bimodule, given the triangle identity and the symmetry of
the smash product. -/
theorem Bimod.exists_of_sphere
    (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _) (hS : L.IsSModule L.sphere)
    (hτ : (L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere = L.unitMap.app L.sphere)
    (htri : ∀ X Y, (L.assoc X L.sphere Y).hom ≫ (L.smash.obj X).map (L.unitMap.app Y) =
      (L.smash.map ((L.braid X L.sphere).hom ≫ L.unitMap.app X)).app Y)
    {R : L.SAlgebra} (M : R.Mod) :
    ∃ B : R.Bimod (L.sphereSAlgebra hS hτ), B.toModuleSpectrum = M.obj := by
  have key : (L.assoc R.carrier.obj M.obj.carrier L.sphere).hom ≫
      (L.smash.obj R.carrier.obj).map (L.braid M.obj.carrier L.sphere).hom ≫
        (L.smash.obj R.carrier.obj).map (L.unitMap.app M.obj.carrier) =
      (L.braid _ L.sphere).hom ≫ L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier) := by
    have e : (L.braid ((L.smash.obj R.carrier.obj).obj M.obj.carrier) L.sphere).hom =
        (L.braid L.sphere _).inv := (Iso.hom_comp_eq_id _).1 (hsymm _ _)
    rw [e, Iso.eq_inv_comp, ← cancel_epi (L.assoc L.sphere R.carrier.obj M.obj.carrier).hom,
      reassoc_of% (L.hexagon L.sphere R.carrier.obj M.obj.carrier),
      ← Functor.map_comp_assoc (L.smash.obj R.carrier.obj), hsymm, CategoryTheory.Functor.map_id,
      Category.id_comp, htri R.carrier.obj M.obj.carrier, ← NatTrans.comp_app,
      ← CategoryTheory.Functor.map_comp, ← Category.assoc, hsymm, Category.id_comp,
      L.unitMap_assoc]
  have n := L.unitMap.naturality M.obj.act
  dsimp only [Functor.id_obj, Functor.id_map] at n
  exact ⟨{ toModuleSpectrum := M.obj
           ract := (L.braid M.obj.carrier L.sphere).hom ≫ L.unitMap.app M.obj.carrier
           ract_assoc := by
             change (L.smash.map ((L.braid M.obj.carrier L.sphere).hom ≫
                 L.unitMap.app M.obj.carrier)).app L.sphere ≫ (L.braid _ _).hom ≫
                   L.unitMap.app _ = (L.assoc M.obj.carrier L.sphere L.sphere).hom ≫
               (L.smash.obj M.obj.carrier).map (L.unitMap.app L.sphere) ≫
                 (L.braid _ _).hom ≫ L.unitMap.app _
             rw [reassoc_of% (htri M.obj.carrier L.sphere)]
             rfl
           ract_unit := by
             change (L.smash.obj M.obj.carrier).map (𝟙 L.sphere) ≫
               (L.braid M.obj.carrier L.sphere).hom ≫ L.unitMap.app M.obj.carrier =
                 (L.braid M.obj.carrier L.sphere).hom ≫ L.unitMap.app M.obj.carrier
             rw [CategoryTheory.Functor.map_id, Category.id_comp]
           isSModule := M.property
           comm := by
             change (L.assoc R.carrier.obj M.obj.carrier L.sphere).hom ≫
                 (L.smash.obj R.carrier.obj).map ((L.braid M.obj.carrier L.sphere).hom ≫
                   L.unitMap.app M.obj.carrier) ≫ M.obj.act =
               (L.smash.map M.obj.act).app L.sphere ≫ (L.braid M.obj.carrier L.sphere).hom ≫
                 L.unitMap.app M.obj.carrier
             rw [Functor.map_comp, Category.assoc, reassoc_of% key,
               reassoc_of% (L.braid_naturality_left M.obj.act L.sphere), n] }, rfl⟩

/-- An S-algebra is a right module over itself, acting by its product. -/
def selfRight (R : L.SAlgebra) : R.RightMod :=
  ⟨R.carrier.obj, R.mul, R.mul_assoc, R.mul_unit, R.carrier.property⟩

/-- `R` is an `(R, R)`-bimodule, both actions being its product. -/
theorem Bimod.exists_self (R : L.SAlgebra) :
    ∃ B : R.Bimod R, B.toModuleSpectrum = (L.selfRModule R).obj :=
  ⟨{ toModuleSpectrum := (L.selfRModule R).obj
     ract := R.mul
     ract_assoc := R.mul_assoc
     ract_unit := R.mul_unit
     isSModule := R.carrier.property
     comm := R.mul_assoc.symm }, rfl⟩

section Opposite

variable (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _)

include hsymm in
/-- A left action `μ` of `R` is associative exactly when the right action `μ ∘ τ` is associative for
the product `φ ∘ τ`. -/
theorem assoc_opposite_iff (R : L.SAlgebra) (C : 𝕃.Algebra)
    (μ : (L.smash.obj R.carrier.obj).obj C ⟶ C) :
    ((L.smash.map ((L.braid C R.carrier.obj).hom ≫ μ)).app R.carrier.obj ≫
        (L.braid C R.carrier.obj).hom ≫ μ =
      (L.assoc C R.carrier.obj R.carrier.obj).hom ≫
        (L.smash.obj C).map ((L.braid R.carrier.obj R.carrier.obj).hom ≫ R.mul) ≫
          (L.braid C R.carrier.obj).hom ≫ μ) ↔
    (L.smash.map R.mul).app C ≫ μ =
      (L.assoc R.carrier.obj R.carrier.obj C).hom ≫ (L.smash.obj R.carrier.obj).map μ ≫ μ := by
  let T := R.carrier.obj
  let J : (L.smash.obj ((L.smash.obj C).obj T)).obj T ≅
      (L.smash.obj T).obj ((L.smash.obj T).obj C) :=
    (L.smash.mapIso (L.braid C T)).app T ≪≫ L.braid _ T
  have e : (L.braid ((L.smash.obj T).obj C) T).hom = (L.braid T _).inv :=
    (Iso.hom_comp_eq_id _).1 (hsymm _ _)
  have hx : (L.assoc T C T).hom ≫ (L.smash.obj T).map (L.braid C T).hom ≫ (L.assoc T T C).inv ≫
      (L.smash.map (L.braid T T).hom).app C =
      (L.braid ((L.smash.obj T).obj C) T).hom ≫ (L.assoc T T C).inv := by
    have e' : (L.braid C T).hom = (L.braid T C).inv := (Iso.hom_comp_eq_id _).1 (hsymm _ _)
    have e'' : (L.braid T T).hom = (L.braid T T).inv := (Iso.hom_comp_eq_id _).1 (hsymm _ _)
    have hh := L.hexagon T T C
    rw [← Iso.eq_inv_comp] at hh
    rw [e, e', Iso.eq_inv_comp, reassoc_of% hh]
    simp only [Iso.map_hom_inv_id_assoc, Iso.hom_inv_id_assoc]
    rw [← NatTrans.comp_app, ← Functor.map_comp, hsymm, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.comp_id]
  have hl : (L.smash.map ((L.braid C T).hom ≫ μ)).app T ≫ (L.braid C T).hom ≫ μ =
      J.hom ≫ (L.smash.obj T).map μ ≫ μ := by
    simp only [J, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
      NatTrans.comp_app, Category.assoc, reassoc_of% (L.braid_naturality_left μ T)]
    rfl
  have hr : (L.assoc C T T).hom ≫ (L.smash.obj C).map ((L.braid T T).hom ≫ R.mul) ≫
      (L.braid C T).hom ≫ μ =
      J.hom ≫ (L.assoc T T C).inv ≫ (L.smash.map R.mul).app C ≫ μ := by
    simp only [J, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [← reassoc_of% hx, Functor.map_comp, Category.assoc,
      reassoc_of% (L.braid_naturality_right C R.mul),
      reassoc_of% (L.braid_naturality_right C (L.braid T T).hom)]
    rw [← reassoc_of% (L.hexagon C T T), Iso.hom_inv_id_assoc]
  change (_ = _) ↔ _
  rw [hl, hr, cancel_epi, Iso.eq_inv_comp]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- A left action `μ` of `R` is unital exactly when the right action `μ ∘ τ` is. -/
theorem unit_opposite_iff (R : L.SAlgebra) (C : 𝕃.Algebra)
    (μ : (L.smash.obj R.carrier.obj).obj C ⟶ C) :
    ((L.smash.obj C).map R.unit ≫ (L.braid C R.carrier.obj).hom ≫ μ =
      (L.braid C L.sphere).hom ≫ L.unitMap.app C) ↔
    (L.smash.map R.unit).app C ≫ μ = L.unitMap.app C := by
  rw [reassoc_of% (L.braid_naturality_right C R.unit), cancel_epi]

/-- The opposite S-algebra, with product `φ ∘ τ`. -/
def opposite (R : L.SAlgebra) : L.SAlgebra where
  carrier := R.carrier
  unit := R.unit
  mul := (L.braid R.carrier.obj R.carrier.obj).hom ≫ R.mul
  mul_assoc := (assoc_opposite_iff hsymm R _ R.mul).2 R.mul_assoc
  unit_mul := by
    rw [reassoc_of% (L.braid_naturality_left R.unit R.carrier.obj), R.mul_unit,
      ← Category.assoc, hsymm, Category.id_comp]
  mul_unit := (unit_opposite_iff R _ R.mul).2 R.unit_mul

/-- **Left modules are right modules over the opposite.** An S-module with a map `μ : R ∧ M → M`
is a left `R`-module exactly when it is a right module over `R^op` with action `μ ∘ τ`. -/
theorem exists_mod_iff_exists_rightMod_opposite (R : L.SAlgebra) (C : 𝕃.Algebra)
    (μ : (L.smash.obj R.carrier.obj).obj C ⟶ C) :
    (∃ M : R.Mod, M.obj.carrier = C ∧ HEq M.obj.act μ) ↔
      ∃ N : (opposite hsymm R).RightMod,
        N.carrier = C ∧ HEq N.ract ((L.braid C R.carrier.obj).hom ≫ μ) := by
  constructor
  · rintro ⟨⟨⟨C', μ', ha, hu⟩, hs⟩, e, hμ⟩
    subst e
    obtain rfl := eq_of_heq hμ
    exact ⟨⟨_, _, (assoc_opposite_iff hsymm R _ μ').2 ha, (unit_opposite_iff R _ μ').2 hu,
      hs⟩, rfl, HEq.rfl⟩
  · rintro ⟨⟨C', ρ, ha, hu, hs⟩, e, hρ⟩
    dsimp only at e hρ
    subst e
    cases hρ
    exact ⟨⟨⟨_, μ, (assoc_opposite_iff hsymm R _ μ).1 ha, (unit_opposite_iff R _ μ).1 hu⟩,
      hs⟩, rfl, HEq.rfl⟩

include hsymm in
/-- **A bimodule is a module over `R` and over `R'^op` with commuting actions.** For left actions
`μ` of `R` and `ν` of `R'` on `M`, the pair `(μ, ν ∘ τ)` is an `(R, R')`-bimodule exactly when `μ`
is a left `R`-module, `ν` is a left `R'^op`-module, and `r (s m) = s (r m)`. -/
theorem Bimod.exists_iff_commuting_modules (R R' : L.SAlgebra) (C : 𝕃.Algebra)
    (μ : (L.smash.obj R.carrier.obj).obj C ⟶ C) (ν : (L.smash.obj R'.carrier.obj).obj C ⟶ C) :
    (∃ B : R.Bimod R', B.carrier = C ∧ HEq B.act μ ∧
        HEq B.ract ((L.braid C R'.carrier.obj).hom ≫ ν)) ↔
      (∃ M : R.Mod, M.obj.carrier = C ∧ HEq M.obj.act μ) ∧
      (∃ N : (opposite hsymm R').Mod, N.obj.carrier = C ∧ HEq N.obj.act ν) ∧
      (L.smash.obj R.carrier.obj).map ν ≫ μ =
        L.shuffle R.carrier.obj R'.carrier.obj C ≫ (L.smash.obj R'.carrier.obj).map μ ≫ ν := by
  have hmul : (L.braid (opposite hsymm R').carrier.obj (opposite hsymm R').carrier.obj).hom ≫
      (opposite hsymm R').mul = R'.mul := by
    change _ ≫ (L.braid _ _).hom ≫ R'.mul = R'.mul
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ R'.mul) (hsymm _ _)).trans (Category.id_comp _))
  have ha' := assoc_opposite_iff hsymm (opposite hsymm R') C ν
  rw [hmul] at ha'
  have hu' := unit_opposite_iff (opposite hsymm R') C ν
  have hb : (L.assoc R.carrier.obj C R'.carrier.obj).hom ≫
      (L.smash.obj R.carrier.obj).map (L.braid C R'.carrier.obj).hom ≫
        L.shuffle R.carrier.obj R'.carrier.obj C =
      (L.braid ((L.smash.obj R.carrier.obj).obj C) R'.carrier.obj).hom := by
    have e : (L.braid ((L.smash.obj R.carrier.obj).obj C) R'.carrier.obj).hom =
        (L.braid R'.carrier.obj _).inv := (Iso.hom_comp_eq_id _).1 (hsymm _ _)
    have e' : (L.braid C R'.carrier.obj).hom = (L.braid R'.carrier.obj C).inv :=
      (Iso.hom_comp_eq_id _).1 (hsymm _ _)
    have e'' : (L.braid R.carrier.obj R'.carrier.obj).hom =
        (L.braid R'.carrier.obj R.carrier.obj).inv := (Iso.hom_comp_eq_id _).1 (hsymm _ _)
    have hh := L.hexagon R'.carrier.obj R.carrier.obj C
    rw [← Iso.eq_inv_comp] at hh
    rw [LSmashStructure.shuffle, e, e', e'']
    rw [← Iso.hom_comp_eq_id, reassoc_of% hh]
    simp only [Iso.map_hom_inv_id_assoc, Iso.hom_inv_id_assoc, Iso.map_hom_inv_id_app_assoc,
      Iso.inv_hom_id]
  have hc : (L.assoc R.carrier.obj C R'.carrier.obj).hom ≫ (L.smash.obj R.carrier.obj).map
        ((L.braid C R'.carrier.obj).hom ≫ ν) ≫ μ =
      (L.smash.map μ).app R'.carrier.obj ≫ (L.braid C R'.carrier.obj).hom ≫ ν ↔
      (L.smash.obj R.carrier.obj).map ν ≫ μ =
        L.shuffle R.carrier.obj R'.carrier.obj C ≫ (L.smash.obj R'.carrier.obj).map μ ≫ ν := by
    rw [reassoc_of% (L.braid_naturality_left μ R'.carrier.obj), ← hb, Functor.map_comp]
    simp only [Category.assoc, cancel_epi]
  constructor
  · rintro ⟨⟨⟨C', μ', hμa, hμu⟩, ρ, ha, hu, hs, hcomm⟩, e, hμ, hρ⟩
    dsimp only at e hμ hρ
    subst e
    cases hμ
    cases hρ
    exact ⟨⟨⟨⟨_, μ', hμa, hμu⟩, hs⟩, rfl, HEq.rfl⟩,
      ⟨⟨⟨_, ν, ha'.1 ha, hu'.1 hu⟩, hs⟩, rfl, HEq.rfl⟩, hc.1 hcomm⟩
  · rintro ⟨⟨⟨⟨C', μ', hμa, hμu⟩, hs⟩, e, hμ⟩, ⟨⟨⟨C'', ν', hνa, hνu⟩, hs'⟩, e', hν⟩, hcomm⟩
    dsimp only at e hμ e' hν
    subst e e'
    cases hμ
    cases hν
    exact ⟨⟨⟨_, μ', hμa, hμu⟩, _, ha'.2 hνa, hu'.2 hνu, hs, hc.2 hcomm⟩, rfl, HEq.rfl, HEq.rfl⟩

end Opposite

variable {R R' : L.SAlgebra}

section RelativeSmash

variable [HasCoequalizers 𝕃.Algebra]

/-- **The universal property among S-modules.** A map from `M ∧ N` to an S-module with equal
composites with the two actions factors through the quotient map in exactly one way, by a map of
S-modules. -/
theorem existsUnique_desc_sModule (M : R.RightMod) (N : R.Mod) (Z : L.SModule)
    (k : (L.smash.obj M.carrier).obj N.obj.carrier ⟶ Z.obj)
    (hk : (L.smash.map M.ract).app N.obj.carrier ≫ k =
      ((L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
        (L.smash.obj M.carrier).map N.obj.act) ≫ k) :
    ∃! h : (⟨relSmash M N, isSModule_relSmash M N⟩ : L.SModule) ⟶ Z,
      relSmashπ M N ≫ h.hom = k := by
  refine ⟨ObjectProperty.homMk (coequalizer.desc k hk), coequalizer.π_desc _ _, fun h hh => ?_⟩
  exact ObjectProperty.hom_ext _
    (relSmash_hom_ext (M := M) (N := N) (hh.trans (coequalizer.π_desc _ _).symm))

/-- Over `R = S`, `M ∧_S N` is `M ∧ N`: the quotient map is an isomorphism, given the triangle
identity. -/
theorem isIso_relSmashπ_sphere (hS : L.IsSModule L.sphere)
    (hτ : (L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere = L.unitMap.app L.sphere)
    (htri : ∀ X Y, (L.assoc X L.sphere Y).hom ≫ (L.smash.obj X).map (L.unitMap.app Y) =
      (L.smash.map ((L.braid X L.sphere).hom ≫ L.unitMap.app X)).app Y)
    (M : (L.sphereSAlgebra hS hτ).RightMod) (N : (L.sphereSAlgebra hS hτ).Mod) :
    IsIso (relSmashπ M N) := by
  have hN := N.obj.act_unit
  change (L.smash.map (𝟙 L.sphere)).app N.obj.carrier ≫ N.obj.act = _ at hN
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app] at hN
  replace hN := (Category.id_comp N.obj.act).symm.trans hN
  have h : (L.smash.map M.ract).app N.obj.carrier = (L.assoc M.carrier L.sphere N.obj.carrier).hom ≫
      (L.smash.obj M.carrier).map N.obj.act := by
    rw [RightMod.ract_eq_of_sphere hS hτ M, hN, htri]
    rfl
  exact coequalizer.π_of_eq h

/-- `R ∧_R M ≅ M`, induced by the action of `R` on `M`, for `R` acting on itself by
`ρ = φ`. -/
def relSmashSelfIso (R : L.SAlgebra) (M : R.Mod)
    (ρ : (L.smash.obj R.carrier.obj).obj R.carrier.obj ⟶ R.carrier.obj) (hρ : ρ = R.mul)
    (ha : (L.smash.map ρ).app R.carrier.obj ≫ ρ =
      (L.assoc R.carrier.obj R.carrier.obj R.carrier.obj).hom ≫
        (L.smash.obj R.carrier.obj).map R.mul ≫ ρ)
    (hu : (L.smash.obj R.carrier.obj).map R.unit ≫ ρ =
      (L.braid R.carrier.obj L.sphere).hom ≫ L.unitMap.app R.carrier.obj) :
    relSmash ⟨R.carrier.obj, ρ, ha, hu, R.carrier.property⟩ M ≅ M.obj.carrier :=
  have hM : IsIso (L.unitMap.app M.obj.carrier) := M.property
  have hR : IsIso (L.unitMap.app R.carrier.obj) := R.carrier.property
  have hRM : IsIso (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)) := by
    rw [(Iso.eq_inv_comp _).2 (L.unitMap_assoc R.carrier.obj M.obj.carrier)]; infer_instance
  let f₁ := (L.smash.map ρ).app M.obj.carrier
  let f₂ := (L.assoc R.carrier.obj R.carrier.obj M.obj.carrier).hom ≫
    (L.smash.obj R.carrier.obj).map M.obj.act
  have h1 : f₁ = (L.smash.map R.mul).app M.obj.carrier := by
    simp only [f₁, hρ]
  let s : M.obj.carrier ⟶ (L.smash.obj R.carrier.obj).obj M.obj.carrier :=
    inv (L.unitMap.app M.obj.carrier) ≫ (L.smash.map R.unit).app M.obj.carrier
  let t : (L.smash.obj R.carrier.obj).obj M.obj.carrier ⟶
      (L.smash.obj ((L.smash.obj R.carrier.obj).obj R.carrier.obj)).obj M.obj.carrier :=
    inv (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)) ≫
      (L.assoc L.sphere R.carrier.obj M.obj.carrier).inv ≫
        (L.smash.map ((L.smash.map R.unit).app R.carrier.obj)).app M.obj.carrier
  have hs : s ≫ M.obj.act = 𝟙 _ := by
    simp only [s, Category.assoc, M.obj.act_unit, IsIso.inv_hom_id]
  have ht1 : t ≫ f₁ = 𝟙 _ := by
    rw [h1]
    simp only [t, Category.assoc]
    rw [← NatTrans.comp_app, ← Functor.map_comp, R.unit_mul, ← L.unitMap_assoc,
      Iso.inv_hom_id_assoc, IsIso.inv_hom_id]
  have hl : inv (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)) ≫
      (L.smash.obj L.sphere).map M.obj.act = M.obj.act ≫ inv (L.unitMap.app M.obj.carrier) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact L.unitMap.naturality M.obj.act
  have ht2 : t ≫ f₂ = M.obj.act ≫ s := by
    simp only [t, s, f₂, Category.assoc]
    rw [reassoc_of% (L.assoc_naturality_left R.unit R.carrier.obj M.obj.carrier),
      Iso.inv_hom_id_assoc, ← (L.smash.map R.unit).naturality, reassoc_of% hl]
  have hc : f₁ ≫ coequalizer.π f₁ f₂ = f₂ ≫ coequalizer.π f₁ f₂ := coequalizer.condition f₁ f₂
  show coequalizer f₁ f₂ ≅ M.obj.carrier from
    { hom := coequalizer.desc M.obj.act (by rw [h1, M.obj.act_assoc, Category.assoc])
      inv := s ≫ coequalizer.π f₁ f₂
      hom_inv_id := coequalizer.hom_ext (by
        rw [coequalizer.π_desc_assoc, Category.comp_id, ← reassoc_of% ht2, ← hc,
          ← Category.assoc, ht1, Category.id_comp])
      inv_hom_id := by rw [Category.assoc, coequalizer.π_desc, hs] }

/-- `R ∧_R M = M`: the action `R ∧ M → M` is, up to an isomorphism, the quotient map. -/
theorem exists_iso_relSmashπ_self (R : L.SAlgebra) (M : R.Mod) :
    ∃ e : relSmash ⟨R.carrier.obj, R.mul, R.mul_assoc, R.mul_unit, R.carrier.property⟩ M ≅
        M.obj.carrier,
      relSmashπ ⟨R.carrier.obj, R.mul, R.mul_assoc, R.mul_unit, R.carrier.property⟩ M ≫ e.hom =
        M.obj.act :=
  ⟨relSmashSelfIso R M R.mul rfl R.mul_assoc R.mul_unit, coequalizer.π_desc _ _⟩

end RelativeSmash

section LinearIsometries

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝕀 : LinearIsometriesMonad.{u, u} V} {K : LSmashStructure 𝕀.toMonad} {Q : K.SAlgebra}

/-- **The case of the source.** Over the linear isometries monad, no coequalizer is assumed: the
spectra with an action of the monad have coequalizers, the object `M ∧_Q N` is an S-module, the
quotient map `M ∧ N → M ∧_Q N` has equal composites with the two actions of `Q`, and every map from
`M ∧ N` to an S-module with this property factors through it in exactly one way. -/
theorem existsUnique_desc_linearIsometries (M : Q.RightMod) (N : Q.Mod) :
    ∃ _ : HasCoequalizers 𝕀.toMonad.Algebra, K.IsSModule (relSmash M N) ∧
      (K.smash.map M.ract).app N.obj.carrier ≫ relSmashπ M N =
        ((K.assoc M.carrier Q.carrier.obj N.obj.carrier).hom ≫
          (K.smash.obj M.carrier).map N.obj.act) ≫ relSmashπ M N ∧
      ∀ (Z : K.SModule) (k : (K.smash.obj M.carrier).obj N.obj.carrier ⟶ Z.obj),
        (K.smash.map M.ract).app N.obj.carrier ≫ k =
          ((K.assoc M.carrier Q.carrier.obj N.obj.carrier).hom ≫
            (K.smash.obj M.carrier).map N.obj.act) ≫ k →
        ∃! h : relSmash M N ⟶ Z.obj, relSmashπ M N ≫ h = k := by
  have := FoundationalLemmas.RelativeSmash.hasCoequalizers_lSpectrum 𝕀
  refine ⟨this, isSModule_relSmash M N, relSmashπ_condition M N, fun Z k hk => ?_⟩
  obtain ⟨h, hh, hu⟩ := existsUnique_desc_sModule M N Z k hk
  exact ⟨h.hom, hh, fun g hg => congrArg (fun φ => φ.hom) (hu (ObjectProperty.homMk g) hg)⟩

end LinearIsometries

end SAlgebra

end LSmashStructure

end

end CoordinateFree

namespace CoordinateFree.LSmashStructure.SAlgebra

noncomputable section

open CategoryTheory Limits

section BasedSets

open BasedSetModel

attribute [local instance] hasCoequalizers

/-- The integers as a module over themselves. -/
abbrev intSelfMod : intSAlgebra.Mod := pointedSmash.selfRModule intSAlgebra

/-- In a right module over the integers `1` acts as the identity. -/
theorem fn_rightMod_ract_one (M : intSAlgebra.RightMod) (m : Pt M.carrier) :
    fn M.ract (some (m, intOne)) = m.1 := by
  have h := congrArg (fun k => fn k (some (m, ⟨some (), Option.some_ne_none _⟩))) M.ract_unit
  change fn M.ract (pair (fo (𝟙 M.carrier) m) (ofCar (M := intAlg) 1)) = m.1 at h
  erw [fo_id, ofCar_int 1 one_ne_zero, pair_some] at h
  exact h

/-- In a right module over the integers `(m r) s = m (r s)`. -/
theorem fn_rightMod_ract_mul (M : intSAlgebra.RightMod) (m : Pt M.carrier) (r s : Pt intAlg) :
    fn M.ract (pair (ofCar (fn M.ract (some (m, r)))) (some s)) =
      fn M.ract (some (m, ⟨r.1 * s.1, mul_ne_zero r.2 s.2⟩)) := by
  have h := congrArg (fun k => fn k (some (⟨some (m, r), Option.some_ne_none _⟩, s))) M.ract_assoc
  change fn M.ract (pair (ofCar (fn M.ract (some (m, r)))) (fo (𝟙 intAlg) s)) =
    fn M.ract (pair (fo (𝟙 M.carrier) m) (ofCar (M := intAlg) (r.1 * s.1))) at h
  erw [fo_id, fo_id, ofCar_int _ (mul_ne_zero r.2 s.2), pair_some] at h
  exact h

/-- In a bimodule over the integers `s (m r) = (s m) r`. -/
theorem fn_bimod_act_ract (B : intSAlgebra.Bimod intSAlgebra) (s r : Pt intAlg)
    (m : Pt B.carrier) :
    fn B.act (pair (some s) (ofCar (fn B.ract (some (m, r))))) =
      fn B.ract (pair (ofCar (fn B.act (some (s, m)))) (some r)) := by
  have h := congrArg (fun k => fn k (some (⟨some (s, m), Option.some_ne_none _⟩, r))) B.comm
  change fn B.act (pair (fo (𝟙 intAlg) s) (ofCar (fn B.ract (some (m, r))))) =
    fn B.ract (pair (ofCar (fn B.act (some (s, m)))) (fo (𝟙 intAlg) r)) at h
  erw [fo_id, fo_id] at h
  exact h

/-- No right module has the unital, non-associative action `m · r = m (2r - 1)`. -/
theorem not_exists_rightMod_shiftAct :
    ¬ ∃ M : intSAlgebra.RightMod, M.carrier = intAlg ∧ HEq M.ract shiftAct := by
  rintro ⟨⟨C, ρ, ha, hu, hs⟩, e, hρ⟩
  subst e
  obtain rfl := eq_of_heq hρ
  have h := fn_rightMod_ract_mul ⟨_, shiftAct, ha, hu, hs⟩ intOne intTwo intTwo
  change fn shiftAct (pair (ofCar (M := intAlg) (1 * (2 * 2 - 1) : ℤ)) (some intTwo)) =
    (1 : ℤ) * (2 * (2 * 2) - 1) at h
  rw [ofCar_int _ (by norm_num), pair_some, fn_shiftAct] at h
  exact absurd h (by norm_num [intTwo])

/-- The right action `collapseAct` and the product of `ℤ` do not make a bimodule: they do not
commute. -/
theorem not_exists_bimod_collapseAct :
    ¬ ∃ B : intSAlgebra.Bimod intSAlgebra,
      B.carrier = intAlg ∧ HEq B.act intMul ∧ HEq B.ract collapseAct := by
  rintro ⟨⟨⟨C, μ, hμa, hμu⟩, ρ, ha, hu, hs, hc⟩, e, hμ, hρ⟩
  subst e
  obtain rfl := eq_of_heq hμ
  obtain rfl := eq_of_heq hρ
  have h := fn_bimod_act_ract ⟨⟨_, intMul, hμa, hμu⟩, collapseAct, ha, hu, hs, hc⟩
    intTwo intTwo intOne
  change fn intMul (pair (some intTwo)
      (ofCar (M := intAlg) (fn collapseAct (some (intOne, intTwo))))) =
    fn collapseAct (pair (ofCar (M := intAlg) (2 * 1 : ℤ)) (some intTwo)) at h
  rw [ofCar_int (2 * 1) (by norm_num), ofCar_int _ (fn_collapseAct_ne_zero _ _), pair_some,
    pair_some,
    fn_intMul_some] at h
  simp [intOne, intTwo] at h
  have h2 : IsUnit (2 : ℤ) := h
  norm_num [Int.isUnit_iff] at h2

/-- In the words with zero as a right module over themselves `a · b` is the concatenation `a b`,
and this differs from `b · a` at the two letters. -/
theorem fn_selfRight_word (a b : Pt wordAlg) :
    fn (selfRight wordSAlgebra).ract (some (a, b)) = a.1 * b.1 :=
  rfl

/-- The two letters act in different ways. -/
theorem fn_selfRight_word_ne :
    fn (selfRight wordSAlgebra).ract (some (letter true, letter false)) ≠
      fn (selfRight wordSAlgebra).ract (some (letter false, letter true)) :=
  letter_mul_ne

/-- In a right module over the words `(m a) b = m (a b)`, with `a` acting first. -/
theorem fn_rightMod_word_mul (M : wordSAlgebra.RightMod) (m : Pt M.carrier) (a b : Pt wordAlg) :
    fn M.ract (pair (ofCar (fn M.ract (some (m, a)))) (some b)) =
      fn M.ract (some (m, (⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : Pt wordAlg))) := by
  have h := congrArg (fun k => fn k (some (⟨some (m, a), Option.some_ne_none _⟩, b))) M.ract_assoc
  change fn M.ract (pair (ofCar (fn M.ract (some (m, a)))) (fo (𝟙 wordAlg) b)) =
    fn M.ract (pair (fo (𝟙 M.carrier) m) (ofCar (M := wordAlg) (a.1 * b.1))) at h
  erw [fo_id, fo_id, ofCar_word _ (mul_ne_zero a.2 b.2), pair_some] at h
  exact h

/-- Multiplication on the left, `m · a = a m`, is not a right module over the words. -/
theorem not_exists_rightMod_wordSwap :
    ¬ ∃ M : wordSAlgebra.RightMod, M.carrier = wordAlg ∧ HEq M.ract wordSwap := by
  rintro ⟨⟨C, ρ, ha, hu, hs⟩, e, hρ⟩
  subst e
  obtain rfl := eq_of_heq hρ
  have h1 : (1 : WithZero (FreeMonoid Bool)) ≠ 0 := one_ne_zero
  have h := fn_rightMod_word_mul ⟨_, wordSwap, ha, hu, hs⟩ ⟨1, h1⟩ (letter true) (letter false)
  change fn wordSwap (pair (ofCar (M := wordAlg) ((letter true).1 * 1)) (some (letter false))) =
    (letter true).1 * (letter false).1 * 1 at h
  rw [mul_one, ofCar_val, pair_some, fn_wordSwap_some, mul_one] at h
  exact letter_mul_ne h.symm

/-- Multiplication on the left, `m · a = a m`, is a right module over the opposite of the words. -/
theorem exists_rightMod_opposite_wordSwap :
    ∃ M : (opposite (L := pointedSmash) (fun X Y => hom_ext' fun x => by
        rcases x with _ | ⟨a, b⟩ <;> rfl) wordSAlgebra).RightMod,
      M.carrier = wordAlg ∧ HEq M.ract wordSwap := by
  obtain ⟨M, e, h⟩ := (exists_mod_iff_exists_rightMod_opposite _ wordSAlgebra wordAlg wordMul).1
    ⟨pointedSmash.selfRModule wordSAlgebra, rfl, HEq.rfl⟩
  refine ⟨M, e, h.trans (heq_of_eq (hom_ext' fun x => ?_))⟩
  rcases x with _ | ⟨a, b⟩ <;> rfl

/-- The words are a bimodule over themselves, both actions being concatenation. -/
theorem exists_bimod_word :
    ∃ B : wordSAlgebra.Bimod wordSAlgebra, B.carrier = wordAlg ∧ HEq B.act wordMul ∧
      HEq B.ract wordMul := by
  exact ⟨⟨(pointedSmash.selfRModule wordSAlgebra).obj, wordSAlgebra.mul, wordSAlgebra.mul_assoc,
    wordSAlgebra.mul_unit, wordSAlgebra.carrier.property, wordSAlgebra.mul_assoc.symm⟩, rfl,
    HEq.rfl, HEq.rfl⟩

/-- Concatenation on the left and, as a right action of the opposite, again on the left do not
commute: they do not make a bimodule over the words and their opposite. -/
theorem not_exists_bimod_word_opposite :
    ¬ ∃ B : wordSAlgebra.Bimod (opposite (L := pointedSmash) (fun X Y => hom_ext' fun x => by
        rcases x with _ | ⟨a, b⟩ <;> rfl) wordSAlgebra),
      B.carrier = wordAlg ∧ HEq B.act wordMul ∧ HEq B.ract wordSwap := by
  rintro ⟨⟨⟨C, μ, hμa, hμu⟩, ρ, ha, hu, hs, hc⟩, e, hμ, hρ⟩
  dsimp only at e hμ hρ
  subst e
  cases hμ
  cases hρ
  have h1 : (1 : WithZero (FreeMonoid Bool)) ≠ 0 := one_ne_zero
  have h := congrArg (fun k => fn k (some (⟨some (letter true, ⟨1, h1⟩), Option.some_ne_none _⟩,
    letter false))) hc
  change fn wordMul (pair (fo (𝟙 wordAlg) (letter true))
      (ofCar (M := wordAlg) ((letter false).1 * 1))) =
    fn wordSwap (pair (ofCar (M := wordAlg) ((letter true).1 * 1))
      (fo (𝟙 wordAlg) (letter false))) at h
  rw [mul_one, mul_one, fo_id, fo_id, ofCar_val, ofCar_val, pair_some,
    fn_wordMul_some, fn_wordSwap_some] at h
  exact letter_mul_ne h

/-- In `ℤ ∧_ℤ ℤ` the classes of `(2, 1)` and `(1, 2)` agree. -/
theorem relSmashπ_two_one :
    fn (relSmashπ (⟨intSAlgebra.carrier.obj, intSAlgebra.mul, intSAlgebra.mul_assoc, intSAlgebra.mul_unit,
        intSAlgebra.carrier.property⟩ : intSAlgebra.RightMod)
        intSelfMod) (some (intTwo, intOne)) =
      fn (relSmashπ (⟨intSAlgebra.carrier.obj, intSAlgebra.mul, intSAlgebra.mul_assoc, intSAlgebra.mul_unit,
        intSAlgebra.carrier.property⟩ : intSAlgebra.RightMod)
        intSelfMod) (some (intOne, intTwo)) := by
  let M : intSAlgebra.RightMod := selfRight intSAlgebra
  let k : smObj intAlg intAlg ⟶ relSmash M intSelfMod := relSmashπ M intSelfMod
  have hc : (pointedSmash.smash.map intMul).app intAlg ≫ k =
      ((pointedSmash.assoc intAlg intAlg intAlg).hom ≫ (pointedSmash.smash.obj intAlg).map intMul) ≫
        k :=
    relSmashπ_condition M intSelfMod
  have h := congrArg
    (fun φ => fn φ (some (⟨some (intOne, intTwo), Option.some_ne_none _⟩, intOne))) hc
  change fn k (pair (ofCar (M := intAlg) (1 * 2 : ℤ)) (fo (𝟙 intAlg) intOne)) =
    fn k (pair (fo (𝟙 intAlg) intOne) (ofCar (M := intAlg) (2 * 1 : ℤ))) at h
  rw [ofCar_int (1 * 2) (by norm_num), ofCar_int (2 * 1) (by norm_num), fo_id, pair_some,
    pair_some] at h
  exact h

end BasedSets

section Rationals

open Canon.Models.BasedSetSmash

/-- The integers as a module over themselves, beside the rationals. -/
abbrev intModule : intSAlgebra.Mod := pointedSmash.selfRModule intSAlgebra

/-- Along a map `f : R → R'` of S-algebras `R'` is a right `R`-module. -/
def rightAlong {R R' : pointedSmash.SAlgebra} (f : R.carrier.obj ⟶ R'.carrier.obj)
    (hfη : R.unit ≫ f = R'.unit)
    (hfφ : R.mul ≫ f = (pointedSmash.smash.map f).app R.carrier.obj ≫
      (pointedSmash.smash.obj R'.carrier.obj).map f ≫ R'.mul) : R.RightMod where
  carrier := R'.carrier.obj
  ract := (pointedSmash.smash.obj R'.carrier.obj).map f ≫ R'.mul
  ract_assoc := by
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc,
      ← (pointedSmash.smash.map R'.mul).naturality_assoc, R'.mul_assoc,
      reassoc_of% (pointedSmash.assoc_naturality_right R'.carrier.obj R'.carrier.obj f),
      reassoc_of% (pointedSmash.assoc_naturality_middle R'.carrier.obj f R.carrier.obj),
      ← Functor.map_comp_assoc (pointedSmash.smash.obj R'.carrier.obj) R.mul f, hfφ]
    simp only [Functor.map_comp, Category.assoc]
  ract_unit := by rw [← Functor.map_comp_assoc, hfη, R'.mul_unit]
  isSModule := R'.carrier.property

/-- `ℚ` as a right `ℤ`-module along `ℤ → ℚ`. -/
def ratRightMod : intSAlgebra.RightMod :=
  rightAlong (R' := ratSAlgebra) intCast intCast_unit intCast_mul

/-- The action of `ratRightMod` is `(q, n) ↦ q n`. -/
theorem ratRightMod_ract (q : Pt ratAlg) (n : Pt intAlg) :
    fn ratRightMod.ract (some (q, n)) = q.1 * (n.1 : ℚ) :=
  fn_ratRightAct q n

/-- `ℚ` is a `(ℚ, ℤ)`-bimodule: the field acts by its product on the left and the integers act
through `ℤ → ℚ` on the right, `q · n = q n`. -/
theorem exists_bimod_rat_int :
    ∃ B : ratSAlgebra.Bimod intSAlgebra, B.carrier = ratAlg ∧ HEq B.act ratMul ∧
      HEq B.ract ratRightMod.ract :=
  ⟨⟨(pointedSmash.selfRModule ratSAlgebra).obj, ratRightMod.ract, ratRightMod.ract_assoc,
    ratRightMod.ract_unit, ratSAlgebra.carrier.property, hom_ext' fun x => by
      rcases x with _ | ⟨⟨_ | ⟨a, q⟩, h⟩, n⟩
      · rfl
      · exact absurd rfl h
      · change Pt ratAlg at a q
        change Pt intAlg at n
        have hn : ((n.1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 n.2
        change fn ratMul (pair (fo (𝟙 ratAlg) a) (ofCar (M := ratAlg)
            (fn ratRightMod.ract (some (q, n))))) =
          fn ratRightMod.ract (pair (ofCar (M := ratAlg) (a.1 * q.1)) (fo (𝟙 intAlg) n))
        erw [ratRightMod_ract q n]
        rw [ofCar_rat _ (mul_ne_zero q.2 hn), ofCar_rat _ (mul_ne_zero a.2 q.2),
          fo_id]
        erw [fo_id, pair_some, pair_some, fn_ratMul_some, ratRightMod_ract]
        exact (_root_.mul_assoc _ _ _).symm⟩, rfl, HEq.rfl, HEq.rfl⟩

/-- In `ℚ ∧_ℤ ℤ` the classes of `(1/2, 2)` and `(1, 1)` agree. -/
theorem relSmashπ_half_two :
    fn (relSmashπ ratRightMod intModule) (some (ratHalf, intTwo)) =
      fn (relSmashπ ratRightMod intModule) (some (ratOne, intOne)) :=
  coeq_half_two _ (relSmashπ_condition ratRightMod intModule)

/-- In `ℚ ∧_ℤ ℤ` the classes of `(1, 2)` and `(1, 1)` differ: multiplication separates them. -/
theorem relSmashπ_two_ne_one :
    fn (relSmashπ ratRightMod intModule) (some (ratOne, intTwo)) ≠
      fn (relSmashπ ratRightMod intModule) (some (ratOne, intOne)) := by
  intro h
  let k : smObj ratAlg intAlg ⟶ ratAlg := smMap (𝟙 ratAlg) intCast ≫ ratMul
  have hk' : (pointedSmash.smash.map ratRightMod.ract).app intAlg ≫ k =
      ((pointedSmash.assoc ratRightMod.carrier intAlg intAlg).hom ≫
        (pointedSmash.smash.obj ratRightMod.carrier).map intMul) ≫ k := by
    exact ratRightMod.ract_assoc.trans (Category.assoc _ _ _).symm
  have e := congrArg (fn (coequalizer.desc k hk' : relSmash ratRightMod intModule ⟶ ratAlg)) h
  change fn (relSmashπ ratRightMod intModule ≫ coequalizer.desc k hk') _ =
    fn (relSmashπ ratRightMod intModule ≫ coequalizer.desc k hk') _ at e
  rw [show relSmashπ ratRightMod intModule ≫ coequalizer.desc k hk' = k from
    coequalizer.π_desc _ _] at e
  change fn ratRightMod.ract _ = fn ratRightMod.ract _ at e
  have e' : (1 : ℚ) * ((2 : ℤ) : ℚ) = 1 * ((1 : ℤ) : ℚ) :=
    ((ratRightMod_ract ratOne intTwo).symm.trans e).trans (ratRightMod_ract ratOne intOne)
  norm_num at e'

end Rationals

end

end CoordinateFree.LSmashStructure.SAlgebra
