import Canon.AlgebraicTopology.Spectrum.CW.Basic
import Canon.AlgebraicTopology.Spectrum.SModule.Algebra
import Canon.AlgebraicTopology.Spectrum.SpaceAction

/-!
# Free and cofree modules over an S-algebra

For an `S`-algebra `R` the free `R`-module on a spectrum `X` is `R ∧ (S ∧ 𝕃X)`, and the cofree
`R`-module of an `𝕃`-spectrum `N` is made from the function spectrum `F(R, N)`. The free modules on
spheres are the sphere `R`-modules; that on the sphere spectrum maps to `R`.

## Main definitions

* `CoordinateFree.LSmashStructure.freeRModule`, `CoordinateFree.LSmashStructure.CofreeRModule`
* `CoordinateFree.LSmashStructure.sphereRModule`, `CoordinateFree.LSmashStructure.zeta`: the
  sphere `R`-module with its map to `R`.
* `CoordinateFree.LSmashStructure.IsCompactRModule`: a class of free `R`-modules.
* `CategoryTheory.ObjectProperty.HomotopicalClosure`: the closure of a class of objects under
  smash products, wedges and cell attachments.
-/

universe u v

open CategoryTheory Limits Opposite

noncomputable section

/-- The closure of the class `P` of objects under the operation `sm`, the smash product, under
wedges, pushouts along the maps in `cof`, the cofibrations, colimits of sequences of such maps, and
under the equivalences `he`. -/
inductive CategoryTheory.ObjectProperty.HomotopicalClosure {C : Type*} [Category C]
    (P : ObjectProperty C) (sm : C → C → C) (cof he : MorphismProperty C) : C → Prop
  /-- The objects of `P`. -/
  | of {M : C} : P M → HomotopicalClosure P sm cof he M
  /-- Smash products. -/
  | smash {M N : C} : HomotopicalClosure P sm cof he M → HomotopicalClosure P sm cof he N →
      HomotopicalClosure P sm cof he (sm M N)
  /-- Wedges. -/
  | wedge {ι : Type v} {M : ι → C} (c : Cofan M) : IsColimit c →
      (∀ i, HomotopicalClosure P sm cof he (M i)) → HomotopicalClosure P sm cof he c.pt
  /-- Pushouts along a cofibration. -/
  | pushout {A B B' D : C} {f : A ⟶ B} {g : A ⟶ B'} {i : B ⟶ D} {i' : B' ⟶ D} :
      IsPushout f g i i' → cof f → HomotopicalClosure P sm cof he A →
      HomotopicalClosure P sm cof he B → HomotopicalClosure P sm cof he B' →
      HomotopicalClosure P sm cof he D
  /-- Colimits of sequences of cofibrations. -/
  | seq (F : ℕ ⥤ C) (c : Cocone F) : IsColimit c → (∀ n, cof (F.map (homOfLE (Nat.le_succ n)))) →
      (∀ n, HomotopicalClosure P sm cof he (F.obj n)) → HomotopicalClosure P sm cof he c.pt
  /-- Targets of equivalences. -/
  | of_he {M N : C} (f : M ⟶ N) : he f → HomotopicalClosure P sm cof he M →
      HomotopicalClosure P sm cof he N
  /-- Sources of equivalences. -/
  | of_he' {M N : C} (f : M ⟶ N) : he f → HomotopicalClosure P sm cof he N →
      HomotopicalClosure P sm cof he M

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- The shift desuspensions of compact Hausdorff based spaces. -/
def Spectrum.IsCompactDesuspension (E : Spectrum.{u, v} 𝕌) : Prop :=
  ∃ (V : 𝕌) (X : Type v) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧
    ∃ (x₀ : X) (D : ShiftDesuspension.{u, v, v} V x₀), Nonempty (E ≅ D.spectrum)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} (L : LSmashStructure 𝕃) (R : L.SAlgebra)

/-- The action of `R` on the function spectrum `F(R, N)` by the product of `R`. -/
def LSmashStructure.cofreeAct (N : 𝕃.Algebra) :
    (L.smash.obj R.carrier.obj).obj ((L.function.obj (op R.carrier.obj)).obj N) ⟶
      (L.function.obj (op R.carrier.obj)).obj N :=
  (L.adj _).homEquiv _ _ ((L.smash.map (L.braid R.carrier.obj _).hom).app _ ≫
    (L.assoc _ _ _).hom ≫ (L.smash.obj _).map ((L.braid _ _).hom ≫ R.mul) ≫
      (L.adj _).counit.app N)

/-- A cofree `R`-module of the `𝕃`-spectrum `N`: the spectrum `S ∧ F(R, N)` with the action of `R`
on `F(R, N)`. -/
structure LSmashStructure.CofreeRModule (N : 𝕃.Algebra) where
  /-- The `R`-module. -/
  toRModule : R.Mod
  /-- Its spectrum is `S ∧ F(R, N)`. -/
  iso : toRModule.obj.carrier ≅
    (L.smash.obj L.sphere).obj ((L.function.obj (op R.carrier.obj)).obj N)
  /-- Its action comes from the one on `F(R, N)`. -/
  act_eq : L.unitMap.app ((L.smash.obj R.carrier.obj).obj toRModule.obj.carrier) ≫
      toRModule.obj.act ≫ iso.hom = (L.smash.obj L.sphere).map ((L.smash.obj R.carrier.obj).map
        (iso.hom ≫ L.unitMap.app ((L.function.obj (op R.carrier.obj)).obj N)) ≫ L.cofreeAct R N)

/-- The cofree `S`-module `S ∧ G X` of a spectrum `X`, where `G` is right adjoint to the forgetful
functor from `𝕃`-spectra to spectra. -/
def LSmashStructure.cofreeSModule {G : Spectrum.{u, v} 𝕌 ⥤ 𝕃.Algebra} (_adj : 𝕃.forget ⊣ G)
    (X : Spectrum.{u, v} 𝕌) : 𝕃.Algebra :=
  (L.smash.obj L.sphere).obj (G.obj X)

/-- The `R`-module `R ∧ M`, on whose first factor `R` acts. -/
def LSmashStructure.smashRModule (M : 𝕃.Algebra) : R.Mod where
  obj :=
    { carrier := (L.smash.obj R.carrier.obj).obj M
      act := (L.assoc _ _ M).inv ≫ (L.smash.map R.mul).app M
      act_assoc := by
        have h2 : (L.smash.map R.mul).app ((L.smash.obj R.carrier.obj).obj M) ≫
            (L.assoc R.carrier.obj R.carrier.obj M).inv =
              (L.assoc ((L.smash.obj R.carrier.obj).obj R.carrier.obj) R.carrier.obj M).inv ≫
                (L.smash.map ((L.smash.map R.mul).app R.carrier.obj)).app M := by
          rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_left, Iso.inv_hom_id_assoc]
        have h3 : (L.smash.obj R.carrier.obj).map ((L.smash.map R.mul).app M) ≫
            (L.assoc R.carrier.obj R.carrier.obj M).inv =
              (L.assoc R.carrier.obj ((L.smash.obj R.carrier.obj).obj R.carrier.obj) M).inv ≫
                (L.smash.map ((L.smash.obj R.carrier.obj).map R.mul)).app M := by
          rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_middle, Iso.inv_hom_id_assoc]
        have h4 : (L.assoc R.carrier.obj R.carrier.obj ((L.smash.obj R.carrier.obj).obj M)).hom ≫
            (L.smash.obj R.carrier.obj).map (L.assoc R.carrier.obj R.carrier.obj M).inv ≫
              (L.assoc R.carrier.obj ((L.smash.obj R.carrier.obj).obj R.carrier.obj) M).inv =
              (L.assoc ((L.smash.obj R.carrier.obj).obj R.carrier.obj) R.carrier.obj M).inv ≫
                (L.smash.map (L.assoc R.carrier.obj R.carrier.obj R.carrier.obj).hom).app M := by
          rw [Iso.eq_inv_comp, ← Category.assoc, ← L.pentagon]
          simp only [Category.assoc, Iso.map_hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
        rw [reassoc_of% h2, CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% h3,
          reassoc_of% h4, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, R.mul_assoc,
          CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app,
          NatTrans.comp_app]
      act_unit := by
        have h1 : (L.smash.map R.unit).app ((L.smash.obj R.carrier.obj).obj M) ≫
            (L.assoc R.carrier.obj R.carrier.obj M).inv =
              (L.assoc L.sphere R.carrier.obj M).inv ≫
                (L.smash.map ((L.smash.map R.unit).app R.carrier.obj)).app M := by
          rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_left, Iso.inv_hom_id_assoc]
        rw [reassoc_of% h1, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, R.unit_mul,
          ← L.unitMap_assoc, Iso.inv_hom_id_assoc] }
  property := by
    have : IsIso (L.unitMap.app R.carrier.obj) := R.carrier.property
    change IsIso (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M))
    rw [(Iso.eq_inv_comp _).2 (L.unitMap_assoc R.carrier.obj M)]
    infer_instance

/-- The map `R ∧ g` of `R`-modules. -/
def LSmashStructure.smashRModuleMap {M M' : 𝕃.Algebra} (g : M ⟶ M') :
    L.smashRModule R M ⟶ L.smashRModule R M' :=
  ObjectProperty.homMk ⟨(L.smash.obj R.carrier.obj).map g, by
    change (L.smash.obj R.carrier.obj).map ((L.smash.obj R.carrier.obj).map g) ≫
      (L.assoc _ _ M').inv ≫ (L.smash.map R.mul).app M' =
        ((L.assoc _ _ M).inv ≫ (L.smash.map R.mul).app M) ≫ _
    have h : (L.smash.obj R.carrier.obj).map ((L.smash.obj R.carrier.obj).map g) ≫
        (L.assoc R.carrier.obj R.carrier.obj M').inv =
          (L.assoc R.carrier.obj R.carrier.obj M).inv ≫
            (L.smash.obj ((L.smash.obj R.carrier.obj).obj R.carrier.obj)).map g := by
      rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_right, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h, (L.smash.map R.mul).naturality, Category.assoc]⟩

/-- The functor `R ∧ -` from `S`-modules to `R`-modules. -/
def LSmashStructure.freeRModuleFunctor : L.SModule ⥤ R.Mod where
  obj M := L.smashRModule R M.obj
  map f := L.smashRModuleMap R f.hom
  map_id M := ObjectProperty.hom_ext _
    (LSmashStructure.ModuleSpectrum.Hom.ext ((L.smash.obj R.carrier.obj).map_id M.obj))
  map_comp f g := ObjectProperty.hom_ext _
    (LSmashStructure.ModuleSpectrum.Hom.ext ((L.smash.obj R.carrier.obj).map_comp f.hom g.hom))

/-- The free `R`-module `R ∧ (S ∧ 𝕃X)` on a spectrum `X`. -/
def LSmashStructure.freeRModule (X : Spectrum.{u, v} 𝕌) : R.Mod :=
  L.smashRModule R (L.freeSModule X)

/-- The free `R`-modules on shift desuspensions of compact Hausdorff based spaces. -/
def LSmashStructure.IsCompactRModule (M : R.Mod) : Prop :=
  ∃ K : Spectrum.{u, v} 𝕌, K.IsCompactDesuspension ∧ Nonempty (M ≅ L.freeRModule R K)

/-- The `S`-algebra `R` as a module over itself. -/
def LSmashStructure.selfRModule : R.Mod :=
  ⟨⟨R.carrier.obj, R.mul, R.mul_assoc, R.unit_mul⟩, R.carrier.property⟩

/-- The sphere `R`-module `S_R`, the free one on the sphere spectrum. -/
def LSmashStructure.sphereRModule : R.Mod :=
  L.freeRModule R L.sphere.A

/-- `R ∧ g` followed by the product of `R` is linear over `R`, for every map `g : M → R`. -/
theorem LSmashStructure.map_comp_mul_isLinear {M : 𝕃.Algebra} (g : M ⟶ R.carrier.obj) :
    (L.smash.obj R.carrier.obj).map ((L.smash.obj R.carrier.obj).map g ≫ R.mul) ≫ R.mul =
      ((L.assoc R.carrier.obj R.carrier.obj M).inv ≫ (L.smash.map R.mul).app M) ≫
        (L.smash.obj R.carrier.obj).map g ≫ R.mul := by
  have h : (L.smash.obj R.carrier.obj).map ((L.smash.obj R.carrier.obj).map g) ≫
      (L.assoc R.carrier.obj R.carrier.obj R.carrier.obj).inv =
        (L.assoc R.carrier.obj R.carrier.obj M).inv ≫
          (L.smash.obj ((L.smash.obj R.carrier.obj).obj R.carrier.obj)).map g := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_right, Iso.inv_hom_id_assoc]
  rw [Functor.map_comp, Category.assoc, ← (Iso.inv_comp_eq _).2 R.mul_assoc, reassoc_of% h,
    (L.smash.map R.mul).naturality_assoc, Category.assoc]

/-- The canonical map `ζ : S_R → R` of `R`-modules, from the sphere `R`-module
`S_R = R ∧ (S ∧ 𝕃S)`, the free `R`-module on the sphere spectrum, to `R` as a module over
itself: the augmentation `S ∧ 𝕃S → S` followed by the unit `S → R`, then the product of `R`.

That `ζ` is a weak equivalence is not part of this definition.

See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.104.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467
Convention: `R` may be any S-algebra, commutativity is not needed; the augmentation is the counit of the free 𝕃-spectrum followed by the unit map `λ` of `S`. -/
def LSmashStructure.zeta : L.sphereRModule R ⟶ L.selfRModule R :=
  ObjectProperty.homMk ⟨(L.smash.obj R.carrier.obj).map ((L.smash.obj L.sphere).map
      (𝕃.adj.counit.app L.sphere) ≫ L.unitMap.app L.sphere ≫ R.unit) ≫ R.mul,
    L.map_comp_mul_isLinear R _⟩

/-- The sphere `R`-module of dimension `q ≥ 0`, the free one on the suspension spectrum `E` of the
`q`-sphere. -/
def LSmashStructure.sphereRModuleOfNat (q : ℕ)
    (E : SuspensionSpectrum.{u, 0, v} 𝕌 (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin q)))) :
    R.Mod :=
  L.freeRModule R E.spectrum

/-- The sphere `R`-module of negative dimension `-dim V`, the free one on the spectrum `E` of the
sphere `S^{-V}`. -/
def LSmashStructure.negSphereRModule (V : 𝕌) (E : SphereSpectrum.{u, v} V) : R.Mod :=
  L.freeRModule R E.spectrum

end CoordinateFree
