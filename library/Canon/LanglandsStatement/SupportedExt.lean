import Canon.LanglandsStatement.ExtensionByZero
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.LinearAlgebra.Pi

/-!
# Duals of extension groups with supports

For a sheaf of modules `M`, an object `O` and a locally closed `Z`, the groups `Ext^i(M_Z, O)` are
the extensions of `M` by `O` with supports in `Z`. Their duals with values in `Ext^{2n}(O, O)`
are covariant in `M` and in `Z`, and composition maps `Ext^{n+e}(O, M)` to them. For `O` the
structure sheaf of a smooth proper connected variety of dimension `n` over a field, as a module
over differential operators, they are the compactly supported de Rham cohomology.

## Main definitions

* `LanglandsStatement.IntExt`: extension groups in integer degrees.
* `LanglandsStatement.SupportDual`: the dual of `Ext^{n-j}(M_Z, O)` with values in `Ext^{2n}(O, O)`.
* `LanglandsStatement.SupportDual.ofExt`: restriction to a closed subset by composition.
* `LanglandsStatement.SupportDual.equivariant`: the maps commuting with the endomorphisms of `O`,
  and `SupportDual.equivariantFunctor`, `SupportDual.equivariantMap`,
  `SupportDual.equivariantOfExt`, their functoriality.
-/

universe t w v u u₀

open CategoryTheory Abelian

noncomputable section

namespace LanglandsStatement

variable {k : Type t} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- The extension group in an integer degree: zero in negative degrees. -/
abbrev IntExt (X Y : C) (i : ℤ) : Type w := ∀ m : { m : ℕ // (m : ℤ) = i }, Ext.{w} X Y m.1

/-- Precomposition of extensions with a morphism. -/
def IntExt.precomp {X X' : C} (f : X' ⟶ X) (Y : C) (i : ℤ) :
    IntExt X Y i →ₗ[k] IntExt X' Y i where
  toFun φ m := (Ext.mk₀ f).comp (φ m) (zero_add m.1)
  map_add' φ ψ := by ext m; simp
  map_smul' r φ := by ext m; simp

theorem IntExt.precomp_id {X : C} (Y : C) (i : ℤ) (φ : IntExt X Y i) :
    IntExt.precomp (k := k) (𝟙 X) Y i φ = φ :=
  funext fun m => Ext.mk₀_id_comp (φ m)

theorem IntExt.precomp_comp {X X' X'' : C} (f : X ⟶ X') (g : X' ⟶ X'') (Y : C) (i : ℤ)
    (φ : IntExt X'' Y i) :
    IntExt.precomp (k := k) (f ≫ g) Y i φ =
      IntExt.precomp (k := k) f Y i (IntExt.precomp (k := k) g Y i φ) :=
  funext fun m => by
    simp [IntExt.precomp]

/-- Composition of extensions with a morphism on the right. -/
def IntExt.postcomp (X : C) {Y Y' : C} (f : Y ⟶ Y') (i : ℤ) :
    IntExt X Y i →ₗ[k] IntExt X Y' i where
  toFun φ m := (φ m).comp (Ext.mk₀ f) (add_zero m.1)
  map_add' φ ψ := by ext m; simp
  map_smul' r φ := by ext m; simp

theorem IntExt.postcomp_id (X : C) {Y : C} (i : ℤ) (φ : IntExt X Y i) :
    IntExt.postcomp (k := k) X (𝟙 Y) i φ = φ :=
  funext fun m => Ext.comp_mk₀_id (φ m)

theorem IntExt.postcomp_comp (X : C) {Y Y' Y'' : C} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (i : ℤ)
    (φ : IntExt X Y i) :
    IntExt.postcomp (k := k) X (f ≫ g) i φ =
      IntExt.postcomp (k := k) X g i (IntExt.postcomp (k := k) X f i φ) :=
  funext fun m => by
    simp [IntExt.postcomp]

theorem IntExt.precomp_postcomp {X X' Y Y' : C} (f : X' ⟶ X) (g : Y ⟶ Y') (i : ℤ)
    (φ : IntExt X Y i) :
    IntExt.precomp (k := k) f Y' i (IntExt.postcomp (k := k) X g i φ) =
      IntExt.postcomp (k := k) X' g i (IntExt.precomp (k := k) f Y i φ) :=
  funext fun m => (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ f) (φ m) (Ext.mk₀ g) (zero_add _)).symm

/-- Composition of extensions in integer degrees summing to a natural number. -/
def IntExt.comp (O M : C) (p q : ℤ) (r : ℕ) (h : p + q = r) :
    IntExt O M p →ₗ[k] IntExt M O q →ₗ[k] Ext.{w} O O r :=
  LinearMap.mk₂ k
    (fun a b => if h' : 0 ≤ p ∧ 0 ≤ q then
      (a ⟨p.toNat, Int.toNat_of_nonneg h'.1⟩).comp (b ⟨q.toNat, Int.toNat_of_nonneg h'.2⟩)
        (show p.toNat + q.toNat = r by omega)
      else 0)
    (fun a a' b => by split_ifs <;> simp)
    (fun c a b => by split_ifs <;> simp)
    (fun a b b' => by split_ifs <;> simp)
    (fun c a b => by split_ifs <;> simp)

/-- Composition commutes with composition with a morphism on the right. -/
theorem IntExt.comp_postcomp (O M : C) (p q : ℤ) (r : ℕ) (h : p + q = r) (f : O ⟶ O)
    (a : IntExt O M p) (b : IntExt M O q) :
    IntExt.comp (k := k) O M p q r h a (IntExt.postcomp (k := k) M f q b) =
      (IntExt.comp (k := k) O M p q r h a b).comp (Ext.mk₀ f) (add_zero r) := by
  simp only [IntExt.comp, LinearMap.mk₂_apply]
  split_ifs with hh
  · exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
  · simp

/-- Composition is balanced for a morphism in the middle. -/
theorem IntExt.comp_precomp (O : C) {M N : C} (f : M ⟶ N) (p q : ℤ) (r : ℕ) (h : p + q = r)
    (a : IntExt O M p) (b : IntExt N O q) :
    IntExt.comp (k := k) O N p q r h (IntExt.postcomp (k := k) O f p a) b =
      IntExt.comp (k := k) O M p q r h a (IntExt.precomp (k := k) f O q b) := by
  simp only [IntExt.comp, LinearMap.mk₂_apply]
  split_ifs with hh
  · exact Ext.comp_assoc_of_second_deg_zero _ _ _ _
  · rfl

variable (k) in
/-- The extension groups from a fixed object in an integer degree, as a functor. -/
def IntExt.functor (O : C) (i : ℤ) :
    C ⥤ ModuleCat.{w} k where
  obj M := ModuleCat.of k (IntExt O M i)
  map f := ModuleCat.ofHom (IntExt.postcomp O f i)
  map_id M := ModuleCat.hom_ext (LinearMap.ext (IntExt.postcomp_id O i))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext (IntExt.postcomp_comp O f g i))

variable {X : TopCat.{u₀}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₀}}
  [Linear k (SheafOfModules.{u₀} R)] [HasExt.{w} (SheafOfModules.{u₀} R)]

variable (k) in
/-- The maps from `Ext^{n-j}(M_Z, O)` to `Ext^{2n}(O, O)`. -/
abbrev SupportDual (O M : SheafOfModules.{u₀} R) {Z : Set X} (hZ : IsLocallyClosed Z) (n : ℕ)
    (j : ℤ) : Type w :=
  IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j) →ₗ[k] Ext.{w} O O (2 * n)

/-- The dual extension groups with supports are covariant in the subset. -/
def SupportDual.map (O M : SheafOfModules.{u₀} R) {Z Z' : Set X} (hZ : IsLocallyClosed Z)
    (hZ' : IsLocallyClosed Z') (hc : coborder Z ⊆ coborder Z') (he : closure Z' ⊆ closure Z)
    (n : ℕ) (j : ℤ) : SupportDual k O M hZ n j →ₗ[k] SupportDual k O M hZ' n j :=
  LinearMap.lcomp k _ (IntExt.precomp ((extendByZeroTrans hZ hZ' hc he).app M) O _)

/-- The dual extension groups with supports are covariant in the sheaf. -/
def SupportDual.mapObj (O : SheafOfModules.{u₀} R) {M M' : SheafOfModules.{u₀} R} (f : M ⟶ M')
    {Z : Set X} (hZ : IsLocallyClosed Z) (n : ℕ) (j : ℤ) :
    SupportDual k O M hZ n j →ₗ[k] SupportDual k O M' hZ n j :=
  LinearMap.lcomp k _ (IntExt.precomp ((extendByZero hZ).map f) O _)

/-- The map from `Ext^{n+e}(O, M)` to the dual extensions with supports in a closed subset:
restrict to the subset, then compose. -/
def SupportDual.ofExt (O M : SheafOfModules.{u₀} R) {Z : Set X} (hZ : IsClosed Z) (n : ℕ)
    (e : ℤ) : IntExt O M ((n : ℤ) + e) →ₗ[k] SupportDual k O M hZ.isLocallyClosed n e :=
  (LinearMap.lcomp k _ (IntExt.precomp (restrictToClosed M hZ) O _)).comp
    (IntExt.comp O M ((n : ℤ) + e) ((n : ℤ) - e) (2 * n) (by push_cast; ring))

/-- The maps from `Ext^{n-j}(M_Z, O)` to `Ext^{2n}(O, O)` that commute with the endomorphisms
of `O`. -/
def SupportDual.equivariant (O M : SheafOfModules.{u₀} R) {Z : Set X} (hZ : IsLocallyClosed Z)
    (n : ℕ) (j : ℤ) : Submodule k (SupportDual k O M hZ n j) where
  carrier := {φ | ∀ (f : O ⟶ O) (b : IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j)),
    φ (IntExt.postcomp (k := k) _ f _ b) = (φ b).comp (Ext.mk₀ f) (add_zero _)}
  add_mem' hφ hψ f b := by
    simp only [LinearMap.add_apply, hφ f b, hψ f b, Ext.add_comp]
  zero_mem' f b := by simp
  smul_mem' c φ hφ f b := by
    simp only [LinearMap.smul_apply, hφ f b, Ext.smul_comp]

/-- Maps of modules preserve the maps commuting with the endomorphisms of `O`. -/
theorem SupportDual.mapObj_mem_equivariant (O : SheafOfModules.{u₀} R)
    {M N : SheafOfModules.{u₀} R} (f : M ⟶ N) {Z : Set X} (hZ : IsLocallyClosed Z) (n : ℕ) (j : ℤ)
    (φ : SupportDual k O M hZ n j) (hφ : φ ∈ SupportDual.equivariant O M hZ n j) :
    SupportDual.mapObj O f hZ n j φ ∈ SupportDual.equivariant O N hZ n j := fun g b => by
  simp only [SupportDual.mapObj, LinearMap.lcomp_apply, IntExt.precomp_postcomp]
  exact hφ g _

/-- A natural map of extensions by zero preserves the maps commuting with the endomorphisms
of `O`. -/
theorem SupportDual.precomp_mem_equivariant (O M : SheafOfModules.{u₀} R) {Z Z' : Set X}
    {hZ : IsLocallyClosed Z} {hZ' : IsLocallyClosed Z'}
    (η : extendByZero (R := R) hZ ⟶ extendByZero hZ') (n : ℕ) (j : ℤ)
    (φ : SupportDual k O M hZ n j) (hφ : φ ∈ SupportDual.equivariant O M hZ n j) :
    LinearMap.lcomp k _ (IntExt.precomp (η.app M) O _) φ ∈
      SupportDual.equivariant O M hZ' n j := fun g b => by
  simp only [LinearMap.lcomp_apply, IntExt.precomp_postcomp]
  exact hφ g _

/-- Composition gives maps commuting with the endomorphisms of `O`. -/
theorem SupportDual.ofExt_mem_equivariant (O M : SheafOfModules.{u₀} R) {Z : Set X}
    (hZ : IsClosed Z) (n : ℕ) (e : ℤ) (a : IntExt O M ((n : ℤ) + e)) :
    SupportDual.ofExt (k := k) O M hZ n e a ∈
      SupportDual.equivariant O M hZ.isLocallyClosed n e := fun g b => by
  simp only [SupportDual.ofExt, LinearMap.comp_apply, LinearMap.lcomp_apply,
    IntExt.precomp_postcomp]
  exact IntExt.comp_postcomp _ _ _ _ _ _ g a _

variable (k) in
/-- The maps commuting with the endomorphisms of `O`, as a functor of the sheaf. -/
def SupportDual.equivariantFunctor (O : SheafOfModules.{u₀} R) {Z : Set X} (hZ : IsLocallyClosed Z)
    (n : ℕ) (j : ℤ) : SheafOfModules.{u₀} R ⥤ ModuleCat.{w} k where
  obj M := ModuleCat.of k (SupportDual.equivariant (k := k) O M hZ n j)
  map f := ModuleCat.ofHom ((SupportDual.mapObj O f hZ n j).restrict
    (SupportDual.mapObj_mem_equivariant O f hZ n j))
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun b => by
    refine congrArg (φ.1 : _ →ₗ[k] _) ?_
    rw [CategoryTheory.Functor.map_id, IntExt.precomp_id]))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun b => by
    refine congrArg (φ.1 : _ →ₗ[k] _) ?_
    rw [CategoryTheory.Functor.map_comp, IntExt.precomp_comp]))

/-- The maps commuting with the endomorphisms of `O` are covariant along natural maps of
extensions by zero. -/
def SupportDual.equivariantMap (O : SheafOfModules.{u₀} R) {Z Z' : Set X} {hZ : IsLocallyClosed Z}
    {hZ' : IsLocallyClosed Z'} (η : extendByZero (R := R) hZ ⟶ extendByZero hZ')
    (n : ℕ) (j : ℤ) :
    SupportDual.equivariantFunctor k O hZ n j ⟶ SupportDual.equivariantFunctor k O hZ' n j where
  app M := ModuleCat.ofHom ((LinearMap.lcomp k _ (IntExt.precomp (η.app M) O _)).restrict
    (SupportDual.precomp_mem_equivariant O M η n j))
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun b => by
    refine congrArg (φ.1 : _ →ₗ[k] _) ?_
    refine (IntExt.precomp_comp (k := k) _ _ _ _ b).symm.trans ?_
    refine Eq.trans ?_ (IntExt.precomp_comp (k := k) _ _ _ _ b)
    rw [η.naturality f]))

omit [HasExt.{w} (SheafOfModules.{u₀} R)] in
/-- Restriction to a closed subset commutes with maps of modules. -/
theorem restrictToClosed_naturality {M N : SheafOfModules.{u₀} R} (f : M ⟶ N) {Z : Set X}
    (hZ : IsClosed Z) :
    f ≫ restrictToClosed N hZ = restrictToClosed M hZ ≫ (extendByZero hZ.isLocallyClosed).map f := by
  dsimp only [restrictToClosed, extendByZero]
  rw [Category.assoc, Limits.cokernel.π_desc, ← Category.assoc, ← Category.assoc]
  rfl

/-- Restriction to a closed subset by composition, naturally in the sheaf. -/
def SupportDual.equivariantOfExt (O : SheafOfModules.{u₀} R) {Z : Set X} (hZ : IsClosed Z)
    (n : ℕ) (e : ℤ) :
    IntExt.functor k O ((n : ℤ) + e) ⟶
      SupportDual.equivariantFunctor k O hZ.isLocallyClosed n e where
  app M := ModuleCat.ofHom ((SupportDual.ofExt O M hZ n e).codRestrict
    (SupportDual.equivariant O M hZ.isLocallyClosed n e) (SupportDual.ofExt_mem_equivariant O M hZ n e))
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext (LinearMap.ext fun b => by
    refine (IntExt.comp_precomp (k := k) O f _ _ _ (by push_cast; ring) a _).trans ?_
    refine congrArg (IntExt.comp (k := k) O M _ _ (2 * n) _ a) ?_
    refine (IntExt.precomp_comp (k := k) _ _ _ _ b).symm.trans ?_
    refine Eq.trans ?_ (IntExt.precomp_comp (k := k) _ _ _ _ b)
    rw [restrictToClosed_naturality f hZ]))

end LanglandsStatement
