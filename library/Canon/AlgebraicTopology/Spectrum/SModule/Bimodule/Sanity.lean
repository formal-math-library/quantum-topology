import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule
import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule.Basic.Sanity
import Canon.Lemmas.StableHomotopy.BasedSetModel
import Canon.Lemmas.StableHomotopy.BasedSetActions
import Canon.Lemmas.StableHomotopy.BasedSetSquare

/-!
# Tests for bimodules as functors and change of S-algebras

* Restriction of scalars: the identity, composites, weak equivalences, the descent to the derived
  categories and its uniqueness, and the integers along the squaring map.
* `R'` along a map as a bimodule: the actions on points for the squaring map of the integers.
* Extension of scalars: it is left adjoint to restriction of scalars, the identity along `1`, and
  along any map `φ : R → R'` it carries `R` to `R'`.
-/

namespace CoordinateFree

noncomputable section

universe u v

open CategoryTheory Limits

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

namespace LSmashStructure

namespace SAlgebra

/-- `1_R` is a map of S-algebras. -/
theorem mul_hom_id (R : L.SAlgebra) : R.mul ≫ 𝟙 R.carrier.obj =
    (L.smash.map (𝟙 R.carrier.obj)).app _ ≫ (L.smash.obj R.carrier.obj).map (𝟙 _) ≫ R.mul := by
  simp only [Category.comp_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

variable {R R' : L.SAlgebra}

section RelativeSmash

variable [HasCoequalizers 𝕃.Algebra]

/-- `R ∧_R M ≅ M`, induced by the action of `R` on `M`. -/
def relSmashIdIso (R : L.SAlgebra) (M : R.Mod) :
    relSmash (rightModOfHom (𝟙 R.carrier.obj) (Category.comp_id _) (mul_hom_id R)) M ≅
      M.obj.carrier :=
  relSmashSelfIso R M ((L.smash.obj R.carrier.obj).map (𝟙 R.carrier.obj) ≫ R.mul)
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
    (rightModOfHom (𝟙 R.carrier.obj) (Category.comp_id _) (mul_hom_id R)).ract_assoc
    (rightModOfHom (𝟙 R.carrier.obj) (Category.comp_id _) (mul_hom_id R)).ract_unit

/-- The object of `extendScalars` at `M` is `ExtendScalars` at `M`, with carrier `R' ∧_R M`. -/
theorem extendScalars_obj (f : R.carrier.obj ⟶ R'.carrier.obj) (hfη : R.unit ≫ f = R'.unit)
    (hfφ : R.mul ≫ f = (L.smash.map f).app _ ≫ (L.smash.obj R'.carrier.obj).map f ≫ R'.mul)
    (M : R.Mod) :
    (extendScalars f hfη hfφ).obj M = ExtendScalars f hfη hfφ M ∧
      (ExtendScalars f hfη hfφ M).obj.carrier = relSmash (rightModOfHom f hfη hfφ) M :=
  ⟨rfl, rfl⟩

section ChangeOfScalars

variable (f : R.carrier.obj ⟶ R'.carrier.obj) (hfη : R.unit ≫ f = R'.unit)
  (hfφ : R.mul ≫ f = (L.smash.map f).app _ ≫ (L.smash.obj R'.carrier.obj).map f ≫ R'.mul)

/-- The quotient map `R' ∧ M → R' ∧_R M`, typed through `R'`. -/
private abbrev eπ (M : R.Mod) : (L.smash.obj R'.carrier.obj).obj M.obj.carrier ⟶
    relSmash (rightModOfHom f hfη hfφ) M :=
  relSmashπ (rightModOfHom f hfη hfφ) M

/-- The action on `R' ∧_R M`, typed through `R'`. -/
private abbrev eAct (M : R.Mod) :
    (L.smash.obj R'.carrier.obj).obj (relSmash (rightModOfHom f hfη hfφ) M) ⟶
      relSmash (rightModOfHom f hfη hfφ) M :=
  ((extendScalars f hfη hfφ).obj M).obj.act

/-- `μ ∘ (1 ∧ π) = π ∘ (φ' ∧ 1) ∘ α⁻¹`. -/
private theorem eπ_eAct (M : R.Mod) :
    (L.smash.obj R'.carrier.obj).map (eπ f hfη hfφ M) ≫ eAct f hfη hfφ M =
      (L.assoc _ _ _).inv ≫ (L.smash.map R'.mul).app M.obj.carrier ≫ eπ f hfη hfφ M :=
  extendScalars_obj_act f hfη hfφ M

/-- The quotient map balances `φ' ∘ (1 ∧ f)` and the action on `M`. -/
private theorem eπ_balanced (M : R.Mod) :
    (L.smash.map ((L.smash.obj R'.carrier.obj).map f ≫ R'.mul)).app M.obj.carrier ≫
        eπ f hfη hfφ M =
      (L.assoc R'.carrier.obj R.carrier.obj M.obj.carrier).hom ≫
        (L.smash.obj R'.carrier.obj).map M.obj.act ≫ eπ f hfη hfφ M :=
  (relSmashπ_condition (rightModOfHom f hfη hfφ) M).trans (Category.assoc _ _ _)

/-- The map `M → R' ∧_R M`, `m ↦ 1 ∧ m`. -/
private def eUnit (M : R.Mod) : M.obj.carrier ⟶ relSmash (rightModOfHom f hfη hfφ) M :=
  have : IsIso (L.unitMap.app M.obj.carrier) := M.property
  inv (L.unitMap.app M.obj.carrier) ≫ (L.smash.map R'.unit).app M.obj.carrier ≫ eπ f hfη hfφ M

/-- `1 ∧ r m = f r ∧ m`. -/
private theorem act_eUnit (M : R.Mod) :
    M.obj.act ≫ eUnit f hfη hfφ M = (L.smash.map f).app M.obj.carrier ≫ eπ f hfη hfφ M := by
  have : IsIso (L.unitMap.app M.obj.carrier) := M.property
  have hRM : IsIso (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)) :=
    L.isSModule_smash R.carrier.property _
  have hl : M.obj.act ≫ inv (L.unitMap.app M.obj.carrier) =
      inv (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)) ≫
        (L.smash.obj L.sphere).map M.obj.act := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact (L.unitMap.naturality M.obj.act).symm
  have hc : (L.smash.map R'.unit).app R.carrier.obj ≫
      (L.smash.obj R'.carrier.obj).map f ≫ R'.mul = L.unitMap.app R.carrier.obj ≫ f := by
    rw [← (L.smash.map R'.unit).naturality_assoc, R'.unit_mul]
    exact L.unitMap.naturality f
  have hn : (L.smash.map R'.unit).app ((L.smash.obj R.carrier.obj).obj M.obj.carrier) ≫
      (L.assoc R'.carrier.obj R.carrier.obj M.obj.carrier).inv =
        (L.assoc L.sphere R.carrier.obj M.obj.carrier).inv ≫
          (L.smash.map ((L.smash.map R'.unit).app R.carrier.obj)).app M.obj.carrier := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_left, Iso.inv_hom_id_assoc]
  rw [eUnit, reassoc_of% hl, (L.smash.map R'.unit).naturality_assoc,
    ← (Iso.inv_comp_eq _).2 (eπ_balanced f hfη hfφ M), reassoc_of% hn,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, hc, Functor.map_comp, NatTrans.comp_app,
    Category.assoc, ← L.unitMap_assoc, Category.assoc, Iso.inv_hom_id_assoc,
    IsIso.inv_hom_id_assoc]

variable (htri : ∀ X Y, (L.assoc X L.sphere Y).hom ≫ (L.smash.obj X).map (L.unitMap.app Y) =
  (L.smash.map ((L.braid X L.sphere).hom ≫ L.unitMap.app X)).app Y)

include htri in
/-- `r' (1 ∧ m) = r' ∧ m`. -/
private theorem map_eUnit_eAct (M : R.Mod) :
    (L.smash.obj R'.carrier.obj).map (eUnit f hfη hfφ M) ≫ eAct f hfη hfφ M =
      eπ f hfη hfφ M := by
  have : IsIso (L.unitMap.app M.obj.carrier) := M.property
  have hn : (L.smash.obj R'.carrier.obj).map ((L.smash.map R'.unit).app M.obj.carrier) ≫
      (L.assoc R'.carrier.obj R'.carrier.obj M.obj.carrier).inv =
        (L.assoc R'.carrier.obj L.sphere M.obj.carrier).inv ≫
          (L.smash.map ((L.smash.obj R'.carrier.obj).map R'.unit)).app M.obj.carrier := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_middle, Iso.inv_hom_id_assoc]
  simp only [eUnit, Functor.map_comp, Category.assoc]
  rw [eπ_eAct, reassoc_of% hn, ← NatTrans.comp_app_assoc, ← Functor.map_comp, R'.mul_unit,
    ← htri, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp_assoc]
  erw [IsIso.inv_hom_id]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

omit [HasCoequalizers 𝕃.Algebra] in
/-- For a linear `g : M → f^* N` the map `μ ∘ (1 ∧ g)` is balanced. -/
private theorem balanced_of_hom {M : R.Mod} {N : R'.Mod}
    (g : M ⟶ (restrictScalars f hfη hfφ).obj N) :
    (L.smash.map ((L.smash.obj R'.carrier.obj).map f ≫ R'.mul)).app M.obj.carrier ≫
        (L.smash.obj R'.carrier.obj).map g.hom.hom ≫ N.obj.act =
      ((L.assoc R'.carrier.obj R.carrier.obj M.obj.carrier).hom ≫
        (L.smash.obj R'.carrier.obj).map M.obj.act) ≫
          (L.smash.obj R'.carrier.obj).map g.hom.hom ≫ N.obj.act := by
  let k : M.obj.carrier ⟶ N.obj.carrier := g.hom.hom
  have hg : (L.smash.obj R.carrier.obj).map k ≫
      (L.smash.map f).app N.obj.carrier ≫ N.obj.act = M.obj.act ≫ k := g.hom.comm
  change (L.smash.map ((L.smash.obj R'.carrier.obj).map f ≫ R'.mul)).app M.obj.carrier ≫
      (L.smash.obj R'.carrier.obj).map k ≫ N.obj.act =
    ((L.assoc R'.carrier.obj R.carrier.obj M.obj.carrier).hom ≫
      (L.smash.obj R'.carrier.obj).map M.obj.act) ≫ (L.smash.obj R'.carrier.obj).map k ≫ N.obj.act
  rw [← (L.smash.map _).naturality_assoc, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    N.obj.act_assoc, reassoc_of% (L.assoc_naturality_middle R'.carrier.obj f N.obj.carrier),
    reassoc_of% (L.assoc_naturality_right R'.carrier.obj R.carrier.obj k)]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
    ← Functor.map_comp_assoc, ← hg]

/-- The map `R' ∧_R M → N` of a map `g : M → f^* N`. -/
private def eDesc {M : R.Mod} {N : R'.Mod} (g : M ⟶ (restrictScalars f hfη hfφ).obj N) :
    relSmash (rightModOfHom f hfη hfφ) M ⟶ N.obj.carrier :=
  coequalizer.desc ((L.smash.obj R'.carrier.obj).map g.hom.hom ≫ N.obj.act)
    (balanced_of_hom f hfη hfφ g)

/-- The value of `eDesc` on the quotient map. -/
@[reassoc]
private theorem eπ_eDesc {M : R.Mod} {N : R'.Mod}
    (g : M ⟶ (restrictScalars f hfη hfφ).obj N) :
    eπ f hfη hfφ M ≫ eDesc f hfη hfφ g =
      (L.smash.obj R'.carrier.obj).map g.hom.hom ≫ N.obj.act :=
  coequalizer.π_desc _ _

/-- `eDesc g` is linear over `R'`. -/
private theorem eDesc_linear {M : R.Mod} {N : R'.Mod}
    (g : M ⟶ (restrictScalars f hfη hfφ).obj N) :
    (L.smash.obj R'.carrier.obj).map (eDesc f hfη hfφ g) ≫ N.obj.act =
      eAct f hfη hfφ M ≫ eDesc f hfη hfφ g := by
  let k : M.obj.carrier ⟶ N.obj.carrier := g.hom.hom
  have hd : eπ f hfη hfφ M ≫ eDesc f hfη hfφ g =
      (L.smash.obj R'.carrier.obj).map k ≫ N.obj.act := eπ_eDesc f hfη hfφ g
  have : Epi ((L.smash.obj R'.carrier.obj).map (eπ f hfη hfφ M)) :=
    epi_smash_relSmashπ R'.carrier.obj (rightModOfHom f hfη hfφ) M
  have hr : (L.smash.obj R'.carrier.obj).map ((L.smash.obj R'.carrier.obj).map k) ≫
      (L.assoc R'.carrier.obj R'.carrier.obj N.obj.carrier).inv =
        (L.assoc R'.carrier.obj R'.carrier.obj M.obj.carrier).inv ≫ (L.smash.obj _).map k := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_right, Iso.inv_hom_id_assoc]
  rw [← cancel_epi ((L.smash.obj R'.carrier.obj).map (eπ f hfη hfφ M)),
    ← Functor.map_comp_assoc, hd, reassoc_of% (eπ_eAct f hfη hfφ M), hd, Functor.map_comp,
    Category.assoc, ← (Iso.inv_comp_eq _).2 N.obj.act_assoc, reassoc_of% hr,
    (L.smash.map R'.mul).naturality_assoc]

include htri in
/-- **Extension of scalars is left adjoint to restriction of scalars**, given the triangle
identity: a map `g : M → f^* N` corresponds to the map `R' ∧_R M → N` induced by `μ ∘ (1 ∧ g)`. -/
theorem nonempty_adjunction_restrictScalars :
    Nonempty (extendScalars f hfη hfφ ⊣ restrictScalars f hfη hfφ) := by
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        { toFun := fun h => ObjectProperty.homMk ⟨eUnit f hfη hfφ M ≫ h.hom.hom, ?_⟩
          invFun := fun g => ObjectProperty.homMk ⟨eDesc f hfη hfφ g, eDesc_linear f hfη hfφ g⟩
          left_inv := fun h => ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext
            (relSmash_hom_ext (M := rightModOfHom f hfη hfφ) (N := M) ?_))
          right_inv := fun g => ObjectProperty.hom_ext _
            (LSmashStructure.ModuleSpectrum.Hom.ext ?_) }
      homEquiv_naturality_left_symm := fun {M M' N} a b => ObjectProperty.hom_ext _
        (LSmashStructure.ModuleSpectrum.Hom.ext
          (relSmash_hom_ext (M := rightModOfHom f hfη hfφ) (N := M) ?_))
      homEquiv_naturality_right := fun {M N N'} h k => ObjectProperty.hom_ext _
        (LSmashStructure.ModuleSpectrum.Hom.ext (Category.assoc _ _ _).symm) }⟩
  · let k : relSmash (rightModOfHom f hfη hfφ) M ⟶ N.obj.carrier := h.hom.hom
    have hh : (L.smash.obj R'.carrier.obj).map k ≫ N.obj.act = eAct f hfη hfφ M ≫ k := h.hom.comm
    change (L.smash.obj R.carrier.obj).map (eUnit f hfη hfφ M ≫ k) ≫
      (L.smash.map f).app N.obj.carrier ≫ N.obj.act = M.obj.act ≫ eUnit f hfη hfφ M ≫ k
    rw [(L.smash.map f).naturality_assoc, Functor.map_comp_assoc, hh,
      reassoc_of% (map_eUnit_eAct f hfη hfφ htri M), reassoc_of% (act_eUnit f hfη hfφ M)]
  · let k : relSmash (rightModOfHom f hfη hfφ) M ⟶ N.obj.carrier := h.hom.hom
    have hh : (L.smash.obj R'.carrier.obj).map k ≫ N.obj.act = eAct f hfη hfφ M ≫ k := h.hom.comm
    refine (coequalizer.π_desc _ _).trans ?_
    change (L.smash.obj R'.carrier.obj).map (eUnit f hfη hfφ M ≫ k) ≫ N.obj.act =
      eπ f hfη hfφ M ≫ k
    rw [Functor.map_comp_assoc, hh, reassoc_of% (map_eUnit_eAct f hfη hfφ htri M)]
  · let k : M.obj.carrier ⟶ N.obj.carrier := g.hom.hom
    have : IsIso (L.unitMap.app M.obj.carrier) := M.property
    have hd : eπ f hfη hfφ M ≫ eDesc f hfη hfφ g =
        (L.smash.obj R'.carrier.obj).map k ≫ N.obj.act := eπ_eDesc f hfη hfφ g
    change eUnit f hfη hfφ M ≫ eDesc f hfη hfφ g = k
    simp only [eUnit, Category.assoc]
    rw [hd, ← (L.smash.map R'.unit).naturality_assoc, N.obj.act_unit]
    exact (IsIso.inv_comp_eq _).2 (L.unitMap.naturality k)
  · let ka : M.obj.carrier ⟶ M'.obj.carrier := a.hom.hom
    let kb : M'.obj.carrier ⟶ N.obj.carrier := b.hom.hom
    have hd : eπ f hfη hfφ M' ≫ eDesc f hfη hfφ b =
        (L.smash.obj R'.carrier.obj).map kb ≫ N.obj.act := eπ_eDesc f hfη hfφ b
    have hm : eπ f hfη hfφ M ≫ relSmashMap (rightModOfHom f hfη hfφ) a =
        (L.smash.obj R'.carrier.obj).map ka ≫ eπ f hfη hfφ M' := relSmashπ_relSmashMap _ a
    refine (coequalizer.π_desc _ _).trans ?_
    change (L.smash.obj R'.carrier.obj).map (ka ≫ kb) ≫ N.obj.act =
      eπ f hfη hfφ M ≫ relSmashMap (rightModOfHom f hfη hfφ) a ≫ eDesc f hfη hfφ b
    rw [reassoc_of% hm, hd, Functor.map_comp, Category.assoc]

include htri in
/-- **`φ_! R ≅ R'`.** Extension of scalars along any map `φ : R → R'` of S-algebras carries `R`,
as a module over itself, to `R'` as a module over itself, given the triangle identity and the
symmetry of the smash product. -/
theorem nonempty_extendScalars_self
    (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _) :
    Nonempty (ExtendScalars f hfη hfφ (L.selfRModule R) ≅ L.selfRModule R') := by
  have key : (L.assoc R'.carrier.obj R'.carrier.obj L.sphere).hom ≫
      (L.smash.obj R'.carrier.obj).map
        ((L.braid R'.carrier.obj L.sphere).hom ≫ L.unitMap.app R'.carrier.obj) =
      (L.braid _ L.sphere).hom ≫
        L.unitMap.app ((L.smash.obj R'.carrier.obj).obj R'.carrier.obj) := by
    have e : (L.braid ((L.smash.obj R'.carrier.obj).obj R'.carrier.obj) L.sphere).hom =
        (L.braid L.sphere _).inv := (Iso.hom_comp_eq_id _).1 (hsymm _ _)
    rw [Functor.map_comp, e, Iso.eq_inv_comp,
      ← cancel_epi (L.assoc L.sphere R'.carrier.obj R'.carrier.obj).hom,
      reassoc_of% (L.hexagon L.sphere R'.carrier.obj R'.carrier.obj),
      ← Functor.map_comp_assoc (L.smash.obj R'.carrier.obj), hsymm, CategoryTheory.Functor.map_id,
      Category.id_comp, htri R'.carrier.obj R'.carrier.obj, ← NatTrans.comp_app,
      ← CategoryTheory.Functor.map_comp, ← Category.assoc, hsymm, Category.id_comp,
      L.unitMap_assoc]
  have hR' : IsIso (L.unitMap.app R'.carrier.obj) := R'.carrier.property
  have hR : IsIso (L.unitMap.app R.carrier.obj) := R.carrier.property
  have hρ : ∀ {X Y : 𝕃.Algebra} (g : X ⟶ Y), (L.smash.map g).app L.sphere ≫
      (L.braid Y L.sphere).hom ≫ L.unitMap.app Y =
        ((L.braid X L.sphere).hom ≫ L.unitMap.app X) ≫ g := by
    intro X Y g
    rw [reassoc_of% (L.braid_naturality_left g L.sphere), Category.assoc]
    exact congrArg ((L.braid X L.sphere).hom ≫ ·) (L.unitMap.naturality g)
  let M : R.Mod := L.selfRModule R
  let N : R'.Mod := L.selfRModule R'
  let g : M ⟶ (restrictScalars f hfη hfφ).obj N := ObjectProperty.homMk ⟨f, by
    change (L.smash.obj R.carrier.obj).map f ≫ (L.smash.map f).app R'.carrier.obj ≫ R'.mul =
      R.mul ≫ f
    rw [(L.smash.map f).naturality_assoc, hfφ]⟩
  let p : (L.smash.obj R'.carrier.obj).obj R.carrier.obj ⟶
      relSmash (rightModOfHom f hfη hfφ) M := eπ f hfη hfφ M
  let fwd : relSmash (rightModOfHom f hfη hfφ) M ⟶ R'.carrier.obj := eDesc f hfη hfφ g
  let back : R'.carrier.obj ⟶ relSmash (rightModOfHom f hfη hfφ) M :=
    inv (L.unitMap.app R'.carrier.obj) ≫ (L.braid R'.carrier.obj L.sphere).inv ≫
      (L.smash.obj R'.carrier.obj).map R.unit ≫ p
  have hfwd : p ≫ fwd = (L.smash.obj R'.carrier.obj).map f ≫ R'.mul := eπ_eDesc f hfη hfφ g
  have hb : ((L.braid R'.carrier.obj L.sphere).hom ≫ L.unitMap.app R'.carrier.obj) ≫ back =
      (L.smash.obj R'.carrier.obj).map R.unit ≫ p := by
    simp only [back, Category.assoc, IsIso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  -- `r' ↦ r' ∧ 1` undoes `r' ∧ r ↦ r' f(r)`
  have h1 : back ≫ fwd = 𝟙 _ := by
    simp only [back, Category.assoc]
    rw [hfwd, ← Functor.map_comp_assoc, hfη, R'.mul_unit, Iso.inv_hom_id_assoc,
      IsIso.inv_hom_id]
  -- `f r ∧ 1 = 1 ∧ r`
  have h2 : f ≫ back = eUnit f hfη hfφ M := by
    let ρ : (L.smash.obj R.carrier.obj).obj L.sphere ⟶ R.carrier.obj :=
      (L.braid R.carrier.obj L.sphere).hom ≫ L.unitMap.app R.carrier.obj
    have : Epi ρ := inferInstanceAs
      (Epi ((L.braid R.carrier.obj L.sphere).hom ≫ L.unitMap.app R.carrier.obj))
    have hu : (L.smash.obj R.carrier.obj).map R.unit ≫ R.mul = ρ := R.mul_unit
    have hf : ρ ≫ f = (L.smash.map f).app L.sphere ≫
        (L.braid R'.carrier.obj L.sphere).hom ≫ L.unitMap.app R'.carrier.obj := (hρ f).symm
    refine (cancel_epi ρ).1 ?_
    rw [reassoc_of% hf, ← Category.assoc (L.braid R'.carrier.obj L.sphere).hom, hb]
    have h := act_eUnit f hfη hfφ M
    change R.mul ≫ eUnit f hfη hfφ M = (L.smash.map f).app R.carrier.obj ≫ p at h
    rw [← hu]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((L.smash.obj R.carrier.obj).map R.unit ≫ ·) h.symm)
    exact ((L.smash.map f).naturality_assoc R.unit p).symm
  -- `r' ↦ r' ∧ 1` is linear over `R'`
  have hlin : (L.smash.obj R'.carrier.obj).map back ≫ eAct f hfη hfφ M = R'.mul ≫ back := by
    have : Epi ((L.smash.obj R'.carrier.obj).map
        ((L.braid R'.carrier.obj L.sphere).hom ≫ L.unitMap.app R'.carrier.obj)) :=
      inferInstance
    have hπ : (L.smash.obj R'.carrier.obj).map p ≫ eAct f hfη hfφ M =
        (L.assoc R'.carrier.obj R'.carrier.obj R.carrier.obj).inv ≫
          (L.smash.map R'.mul).app R.carrier.obj ≫ p := eπ_eAct f hfη hfφ M
    have hn : (L.smash.obj R'.carrier.obj).map ((L.smash.obj R'.carrier.obj).map R.unit) ≫
        (L.assoc R'.carrier.obj R'.carrier.obj R.carrier.obj).inv =
          (L.assoc R'.carrier.obj R'.carrier.obj L.sphere).inv ≫
            (L.smash.obj _).map R.unit := by
      rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_right, Iso.inv_hom_id_assoc]
    rw [← cancel_epi ((L.smash.obj R'.carrier.obj).map
        ((L.braid R'.carrier.obj L.sphere).hom ≫ L.unitMap.app R'.carrier.obj)),
      ← Functor.map_comp_assoc, hb, Functor.map_comp, Category.assoc, hπ, reassoc_of% hn,
      (L.smash.map R'.mul).naturality_assoc, ← hb, Category.assoc, reassoc_of% (hρ R'.mul),
      ← cancel_epi (L.assoc R'.carrier.obj R'.carrier.obj L.sphere).hom,
      Iso.hom_inv_id_assoc, reassoc_of% key]
  have h3 : (L.smash.obj R'.carrier.obj).map fwd ≫ R'.mul = eAct f hfη hfφ M ≫ fwd :=
    eDesc_linear f hfη hfφ g
  have h4 : fwd ≫ back = 𝟙 _ := by
    refine relSmash_hom_ext (M := rightModOfHom f hfη hfφ) (N := M) ?_
    change p ≫ fwd ≫ back = p ≫ 𝟙 _
    rw [Category.comp_id, reassoc_of% hfwd, ← hlin, ← Functor.map_comp_assoc, h2]
    exact map_eUnit_eAct f hfη hfφ htri M
  exact ⟨{
    hom := ObjectProperty.homMk ⟨fwd, h3⟩
    inv := ObjectProperty.homMk ⟨back, hlin⟩
    hom_inv_id := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext h4)
    inv_hom_id := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext h1) }⟩

end ChangeOfScalars

/-- Extension of scalars along `1_R` is the identity functor. -/
theorem extendScalars_id_iso (R : L.SAlgebra) :
    Nonempty (extendScalars (𝟙 R.carrier.obj) (Category.comp_id _) (mul_hom_id R) ≅ 𝟭 R.Mod) := by
  let h1 : R.unit ≫ 𝟙 R.carrier.obj = R.unit := Category.comp_id _
  let h2 := mul_hom_id R
  have hπ : ∀ M : R.Mod, eπ (𝟙 R.carrier.obj) h1 h2 M ≫ (relSmashIdIso R M).hom = M.obj.act :=
    fun _ => coequalizer.π_desc _ _
  have lin : ∀ M : R.Mod, (L.smash.obj R.carrier.obj).map (relSmashIdIso R M).hom ≫ M.obj.act =
      eAct (𝟙 R.carrier.obj) h1 h2 M ≫ (relSmashIdIso R M).hom := by
    intro M
    have : Epi ((L.smash.obj R.carrier.obj).map (eπ (𝟙 R.carrier.obj) h1 h2 M)) :=
      epi_smash_relSmashπ R.carrier.obj (rightModOfHom (𝟙 R.carrier.obj) h1 h2) M
    rw [← cancel_epi ((L.smash.obj R.carrier.obj).map (eπ (𝟙 R.carrier.obj) h1 h2 M)),
      ← Functor.map_comp_assoc, hπ, reassoc_of% (eπ_eAct (𝟙 R.carrier.obj) h1 h2 M), hπ]
    exact ((Iso.inv_comp_eq _).2 M.obj.act_assoc).symm
  let e : ∀ M : R.Mod, (extendScalars (𝟙 R.carrier.obj) h1 h2).obj M ⟶ M := fun M =>
    ObjectProperty.homMk ⟨(relSmashIdIso R M).hom, lin M⟩
  have he : ∀ M : R.Mod, IsIso (e M) := fun M =>
    have : IsIso (e M).hom.hom := (relSmashIdIso R M).isIso_hom
    Mod.isIso_of_isIso_hom (e M)
  refine ⟨NatIso.ofComponents (fun M => @asIso _ _ _ _ (e M) (he M)) fun {M N} g =>
    ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext
      (relSmash_hom_ext (M := rightModOfHom (𝟙 R.carrier.obj) h1 h2) (N := M) ?_))⟩
  have hm : eπ (𝟙 R.carrier.obj) h1 h2 M ≫
      relSmashMap (rightModOfHom (𝟙 R.carrier.obj) h1 h2) g =
        (L.smash.obj R.carrier.obj).map g.hom.hom ≫ eπ (𝟙 R.carrier.obj) h1 h2 N :=
    relSmashπ_relSmashMap _ g
  change eπ (𝟙 R.carrier.obj) h1 h2 M ≫ relSmashMap (rightModOfHom (𝟙 R.carrier.obj) h1 h2) g ≫
      (relSmashIdIso R N).hom =
    eπ (𝟙 R.carrier.obj) h1 h2 M ≫ (relSmashIdIso R M).hom ≫ g.hom.hom
  rw [reassoc_of% hm, hπ, reassoc_of% (hπ M)]
  exact g.hom.comm

end RelativeSmash

section RestrictScalars

variable (f : R.carrier.obj ⟶ R'.carrier.obj) (hfη : R.unit ≫ f = R'.unit)
  (hfφ : R.mul ≫ f = (L.smash.map f).app _ ≫ (L.smash.obj R'.carrier.obj).map f ≫ R'.mul)

/-- A map of S-algebras is a map of `R`-modules `R → f^* R'`. -/
theorem restrictScalars_hom_self :
    ∃ g : L.selfRModule R ⟶ (restrictScalars f hfη hfφ).obj (L.selfRModule R'), g.hom.hom = f :=
  ⟨ObjectProperty.homMk ⟨f, by
    change (L.smash.obj R.carrier.obj).map f ≫ (L.smash.map f).app R'.carrier.obj ≫ R'.mul =
      R.mul ≫ f
    rw [hfφ, (L.smash.map f).naturality_assoc]⟩, rfl⟩

/-- Restriction of scalars lies over the S-modules. -/
theorem restrictScalars_comp_forget :
    restrictScalars f hfη hfφ ⋙ Mod.forget R = Mod.forget R' := rfl

/-- A map of `R'`-modules is a weak equivalence exactly when its restriction is one. -/
theorem weakEquivalences_restrictScalars_map_iff {M N : R'.Mod} (g : M ⟶ N) :
    Mod.weakEquivalences R ((restrictScalars f hfη hfφ).map g) ↔ Mod.weakEquivalences R' g :=
  Iff.rfl

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restrictScalars_comp_obj_act {R'' : L.SAlgebra} (g : R'.carrier.obj ⟶ R''.carrier.obj)
    (hgη : R'.unit ≫ g = R''.unit)
    (hgφ : R'.mul ≫ g = (L.smash.map g).app _ ≫ (L.smash.obj R''.carrier.obj).map g ≫ R''.mul)
    (hη : R.unit ≫ f ≫ g = R''.unit)
    (hφ : R.mul ≫ f ≫ g =
      (L.smash.map (f ≫ g)).app _ ≫ (L.smash.obj R''.carrier.obj).map (f ≫ g) ≫ R''.mul)
    (M : R''.Mod) :
    ((restrictScalars (f ≫ g) hη hφ).obj M).obj.act =
      ((restrictScalars f hfη hfφ).obj ((restrictScalars g hgη hgφ).obj M)).obj.act := by
  change (L.smash.map (f ≫ g)).app M.obj.carrier ≫ M.obj.act =
    (L.smash.map f).app M.obj.carrier ≫ (L.smash.map g).app M.obj.carrier ≫ M.obj.act
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- The derived restriction extends restriction of scalars. -/
theorem derivedRestrictScalars_fac :
    (Mod.weakEquivalences R').Q ⋙ derivedRestrictScalars f hfη hfφ =
      restrictScalars f hfη hfφ ⋙ (Mod.weakEquivalences R).Q :=
  Localization.Construction.fac _ _

/-- The derived restriction is the only functor that extends restriction of scalars. -/
theorem derivedRestrictScalars_unique (G : Mod.DerivedCategory R' ⥤ Mod.DerivedCategory R)
    (hG : (Mod.weakEquivalences R').Q ⋙ G =
      restrictScalars f hfη hfφ ⋙ (Mod.weakEquivalences R).Q) :
    G = derivedRestrictScalars f hfη hfφ :=
  Localization.Construction.uniq _ _ (hG.trans (Localization.Construction.fac _ _).symm)

/-- Derived restriction keeps the underlying S-module of every class. -/
theorem derivedRestrictScalars_obj_carrier (X : Mod.DerivedCategory R') :
    ((derivedRestrictScalars f hfη hfφ).obj X).as.obj.obj.carrier = X.as.obj.obj.carrier :=
  rfl

end RestrictScalars

/-- Restriction along `1_R` is the identity of `𝓜_R`, by identity maps. -/
def restrictScalarsIdIso (R : L.SAlgebra) :
    restrictScalars (𝟙 R.carrier.obj) (Category.comp_id _) (mul_hom_id R) ≅ 𝟭 R.Mod :=
  NatIso.ofComponents
    (fun M =>
      { hom := ObjectProperty.homMk ⟨𝟙 M.obj.carrier, by
          change (L.smash.obj R.carrier.obj).map (𝟙 M.obj.carrier) ≫ M.obj.act =
            ((L.smash.map (𝟙 R.carrier.obj)).app M.obj.carrier ≫ M.obj.act) ≫ 𝟙 M.obj.carrier
          simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
            Category.comp_id]⟩
        inv := ObjectProperty.homMk ⟨𝟙 M.obj.carrier, by
          change (L.smash.obj R.carrier.obj).map (𝟙 M.obj.carrier) ≫
              (L.smash.map (𝟙 R.carrier.obj)).app M.obj.carrier ≫ M.obj.act =
            M.obj.act ≫ 𝟙 M.obj.carrier
          simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
            Category.comp_id]⟩
        hom_inv_id := ObjectProperty.hom_ext _
          (LSmashStructure.ModuleSpectrum.Hom.ext (Category.id_comp _))
        inv_hom_id := ObjectProperty.hom_ext _
          (LSmashStructure.ModuleSpectrum.Hom.ext (Category.id_comp _)) })
    (fun g => ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The derived restriction along `1_R` is the identity of `𝒟_R`. -/
theorem derivedRestrictScalars_id (R : L.SAlgebra) :
    Nonempty (derivedRestrictScalars (𝟙 R.carrier.obj) (Category.comp_id _) (mul_hom_id R) ≅
      𝟭 (Mod.DerivedCategory R)) := by
  let e : (Mod.weakEquivalences R).Q ⋙
      derivedRestrictScalars (𝟙 R.carrier.obj) (Category.comp_id _) (mul_hom_id R) ≅
        (Mod.weakEquivalences R).Q ⋙ 𝟭 _ :=
    eqToIso (derivedRestrictScalars_fac _ _ _) ≪≫
      Functor.isoWhiskerRight (restrictScalarsIdIso R) _ ≪≫
      Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm
  exact ⟨{ hom := Localization.Construction.natTransExtension e.hom
           inv := Localization.Construction.natTransExtension e.inv
           hom_inv_id := Localization.Construction.natTrans_hcomp_injective (by
             simp only [Functor.id_hcomp, Functor.whiskerLeft_comp, Iso.hom_inv_id,
               Localization.Construction.whiskerLeft_natTransExtension, Functor.hcomp_id,
               Functor.whiskerRight_id'])
           inv_hom_id := Localization.Construction.natTrans_hcomp_injective (by
             simp only [Functor.id_hcomp, Functor.whiskerLeft_comp, Iso.inv_hom_id,
               Localization.Construction.whiskerLeft_natTransExtension, Functor.hcomp_id,
               Functor.whiskerRight_id']) }⟩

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

/-- An isomorphism of `ℤ`-modules is injective on points. -/
theorem exists_injective_of_iso {M N : intSAlgebra.Mod} (e : M ≅ N) :
    ∃ g : M ⟶ N, Function.Injective (fn g.hom.hom) :=
  ⟨e.hom, Function.LeftInverse.injective (g := fn e.inv.hom.hom) fun x =>
    congrArg (fun k : M ⟶ M => fn k.hom.hom x) e.hom_inv_id⟩

/-- Restriction along `1` keeps `ℤ` a module that embeds in `ℤ`. -/
theorem exists_injective_restrictScalars_id :
    ∃ g : (restrictScalars (𝟙 intSAlgebra.carrier.obj) (Category.comp_id _) intMul_id).obj
        intSelfMod ⟶ intSelfMod, Function.Injective (fn g.hom.hom) :=
  exists_injective_of_iso ((restrictScalarsIdIso intSAlgebra).app intSelfMod)

/-- `ℤ ∧_ℤ ℤ`, as the value of extension of scalars, embeds in `ℤ`. -/
theorem exists_injective_extendScalars_id :
    ∃ g : (extendScalars (𝟙 intSAlgebra.carrier.obj) (Category.comp_id _) intMul_id).obj
        intSelfMod ⟶ intSelfMod, Function.Injective (fn g.hom.hom) :=
  exists_injective_of_iso ((extendScalars_id_iso intSAlgebra).some.app intSelfMod)

/-- The module `ℤ ∧_ℤ ℤ` embeds in `ℤ`. -/
theorem exists_injective_ExtendScalars_id :
    ∃ g : ExtendScalars (𝟙 intSAlgebra.carrier.obj) (Category.comp_id _) intMul_id intSelfMod ⟶
        intSelfMod, Function.Injective (fn g.hom.hom) :=
  exists_injective_extendScalars_id

end BasedSets

section AlongSquaring

open BasedSetModel

/-- Restricting `ℤ` along the squaring map gives the action `r · a = r² a`. -/
theorem fn_restrictScalars_act_intSq (r a : Pt intAlg) :
    fn ((restrictScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul).obj
      (pointedSmash.selfRModule intSAlgebra)).obj.act (some (r, a)) = r.1 ^ 2 * a.1 :=
  fn_intSq_smMap_left r a

/-- The restriction of `ℤ` along the squaring map is not the module `ℤ`. -/
theorem not_exists_isIso_selfRModule_restrictScalars_intSq :
    ¬ ∃ g : pointedSmash.selfRModule intSAlgebra ⟶
        (restrictScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul).obj
          (pointedSmash.selfRModule intSAlgebra),
      IsIso g := by
  rintro ⟨g, hg⟩
  exact not_isIso_of_comm_sq g.hom.hom g.hom.comm (Mod.isIso_hom_of_isIso g)

/-- Restricting twice along the squaring map gives the action `(r²)² a`. -/
theorem fn_restrictScalars_restrictScalars_act_intSq (r a : Pt intAlg) :
    fn ((restrictScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul).obj
      ((restrictScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul).obj
        (pointedSmash.selfRModule intSAlgebra))).obj.act (some (r, a)) = (r.1 ^ 2) ^ 2 * a.1 :=
  fn_intSq_smMap_left_twice r a

/-- The derived restriction takes the class of `ℤ` with the action `r² a` to the class of `ℤ`
with the action `(r²)² a`. -/
theorem derivedRestrictScalars_obj_restrictScalars_intSq :
    (derivedRestrictScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul).obj
        ((Mod.weakEquivalences intSAlgebra).Q.obj
          ((restrictScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit
            intSq_mul).obj (pointedSmash.selfRModule intSAlgebra))) =
      (Mod.weakEquivalences intSAlgebra).Q.obj
        ((restrictScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul).obj
          ((restrictScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit
            intSq_mul).obj (pointedSmash.selfRModule intSAlgebra))) := rfl

/-- The right module `ℤ` along the squaring map has the action `a · r = a r²`. -/
theorem fn_rightModOfHom_ract_intSq (a r : Pt intAlg) :
    fn (rightModOfHom (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul).ract
      (some (a, r)) = a.1 * r.1 ^ 2 :=
  fn_intSq_smMap_right a r

/-- The bimodule `ℤ` along the squaring map has the right action `a · r = a r²`. -/
theorem fn_bimodOfHom_ract_intSq (a r : Pt intAlg) :
    fn (bimodOfHom (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul).ract
      (some (a, r)) = a.1 * r.1 ^ 2 :=
  fn_intSq_smMap_right a r

/-- The bimodule `ℤ` along the squaring map has the product as its left action. -/
theorem fn_bimodOfHom_act_intSq (s a : Pt intAlg) :
    fn (bimodOfHom (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul).act
      (some (s, a)) = s.1 * a.1 :=
  fn_intMul_some s a

/-- Along the identity of `ℤ` the derived restriction keeps the based set of every class. -/
theorem derivedRestrictScalars_id_obj_carrier :
    ∀ X : Mod.DerivedCategory intSAlgebra,
      ((derivedRestrictScalars (R := intSAlgebra) (R' := intSAlgebra)
        (𝟙 intSAlgebra.carrier.obj) (Category.comp_id _) intMul_id).obj X).as.obj.obj.carrier =
          X.as.obj.obj.carrier :=
  derivedRestrictScalars_obj_carrier _ _ _

/-- Based sets satisfy the triangle identity for the unit of the smash product. -/
theorem pointedSmash_triangle (X Y : Alg) :
    (pointedSmash.assoc X pointedSmash.sphere Y).hom ≫
        (pointedSmash.smash.obj X).map (pointedSmash.unitMap.app Y) =
      (pointedSmash.smash.map ((pointedSmash.braid X pointedSmash.sphere).hom ≫
        pointedSmash.unitMap.app X)).app Y :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨m, ⟨_ | ⟨⟩, h'⟩⟩, h⟩, n⟩
    · rfl
    · exact absurd rfl h
    · exact absurd rfl h'
    · change fn (smMap (𝟙 X) (unitMapApp Y)) (some (m, ⟨some (⟨some (), h'⟩, n), _⟩)) =
        fn (smMap ((braidIso X BasedSetModel.sphere).hom ≫ unitMapApp X) (𝟙 Y)) (some (⟨some (m, ⟨some (), h'⟩), h⟩, n))
      simp [fo_val, unitMapApp, braidIso]
      change BasedSetModel.pair (some m) (ofCar n.1) = BasedSetModel.pair (ofCar m.1) (some n)
      rw [ofCar_val, ofCar_val]

/-- The symmetry of based sets squares to the identity. -/
theorem pointedSmash_symm (X Y : Alg) :
    (pointedSmash.braid X Y).hom ≫ (pointedSmash.braid Y X).hom = 𝟙 _ :=
  hom_ext' fun x => by rcases x with _ | ⟨m, n⟩ <;> rfl

/-- In based sets extension along the squaring map is left adjoint to restriction along it. -/
theorem nonempty_adjunction_intSq :
    letI := hasCoequalizers
    Nonempty (extendScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul ⊣
      restrictScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul) :=
  letI := hasCoequalizers
  nonempty_adjunction_restrictScalars _ _ _ pointedSmash_triangle

/-- Extension along the squaring map takes `ℤ` to a module that embeds in `ℤ`. -/
theorem exists_injective_ExtendScalars_intSq :
    letI := hasCoequalizers
    ∃ g : ExtendScalars (R := intSAlgebra) (R' := intSAlgebra) intSq intSq_unit intSq_mul
        (pointedSmash.selfRModule intSAlgebra) ⟶ pointedSmash.selfRModule intSAlgebra,
      Function.Injective (fn g.hom.hom) :=
  letI := hasCoequalizers
  exists_injective_of_iso (nonempty_extendScalars_self (R := intSAlgebra) (R' := intSAlgebra)
    intSq intSq_unit intSq_mul pointedSmash_triangle pointedSmash_symm).some

end AlongSquaring

end

end CoordinateFree.LSmashStructure.SAlgebra
