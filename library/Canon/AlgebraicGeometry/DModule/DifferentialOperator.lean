import Canon.Algebra.Lie.UniversalEnveloping.PBW
import Canon.AlgebraicGeometry.DModule.LambdaModule
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.HopfAlgebra.Basic

noncomputable section

open CategoryTheory Limits MonoidalCategory TensorProduct

universe u

namespace AlgebraicGeometry.IndAffine

variable (k : Type*) {R : Type*} [CommRing k] [CommRing R] [Algebra k R] {ι : Type*}
  (J : ι → Ideal R) (M : Type*) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- The global sections `Γ(X, M) = lim→ Γ(Y_i, M(Y_i))` of an `O^!`-module `M` on the ind-affine
ind-scheme `X = lim→ Spec(R/J_i)`, for a filtered (directed) presentation: the binder `_hJ` says
that any two `J_i` contain a common `J_k` (`Y_i, Y_j ⊆ Y_k`), the source's filtered limit, spelt
`Directed (· ≥ ·) J` (the spelling is not the source's). `M(Y_i)` is the submodule of `M` killed
by `J_i`; the direct limit along the inclusions `M(Y_i) ⊆ M(Y_j)` is their supremum, which for a
directed family with `ι` nonempty is their union, the `J`-torsion of `M` (`m ∈ Γ` iff `m` lies in
some `M(Y_i)`). For empty `ι` it is `⊥`. Without directedness the supremum is a sum, larger than
the union (`J = (2), (3)` on `ZMod 6` over `ℤ`: `1 = 3 + 4` lies in no `M(Y_i)`).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.4.
Catalogue: rt-def-global-sections-o-module. -/
def globalSections (_hJ : Directed (· ≥ ·) J) : Submodule R M :=
  ⨆ i, Submodule.torsionBySet R M (J i)

/-- `Der(O_{Y_i}, M(Y_i))` inside `Der_k(R, M)`: the derivations with values in `M(Y_i)` that kill
`J_i`, i.e. factor through `O_{Y_i} = R/J_i`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.7.
Catalogue: rt-con-sheaf-derivations. -/
def derivationsOn (i : ι) : Submodule R (Derivation k R M) where
  carrier := {D | (∀ a, D a ∈ Submodule.torsionBySet R M (J i)) ∧ ∀ a ∈ J i, D a = 0}
  add_mem' hD hE := ⟨fun a => add_mem (hD.1 a) (hE.1 a), fun a ha => by
    simp only [Derivation.add_apply, hD.2 a ha, hE.2 a ha, add_zero]⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun _ _ => rfl⟩
  smul_mem' c _ hD := ⟨fun a => Submodule.smul_mem _ c (hD.1 a), fun a ha => by
    simp only [Derivation.smul_apply, hD.2 a ha, smul_zero]⟩

/-- Membership in `derivationsOn`: values in `M(Y_i)`, and `J_i` is killed.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.7.
Catalogue: rt-con-sheaf-derivations. -/
@[simp] theorem mem_derivationsOn {i : ι} {D : Derivation k R M} : D ∈ derivationsOn k J M i ↔
    (∀ a, D a ∈ Submodule.torsionBySet R M (J i)) ∧ ∀ a ∈ J i, D a = 0 := Iff.rfl

/-- `Der(O_X, M) = lim→ Der(O_{Y_i}, M(Y_i)) = lim→ Hom(Ω_{Y_i}, M(Y_i))` for a filtered
(directed) presentation (the binder `_hJ`, spelt `Directed (· ≥ ·) J` as for `globalSections`):
the supremum of the `derivationsOn` along `Y_i ⊆ Y_j`, which for a directed family with `ι`
nonempty is their union (`D` is in it iff `D` lies in some `derivationsOn`); for empty `ι` it is
`⊥`. An `O^!`-module (the `R`-module of continuous derivations). Without directedness the
supremum is a sum, larger than the union (`J = (2), (3)` in `(ZMod 6)[X]`:
`3 d/dX + 4 d/dX = d/dX` lies in no `derivationsOn`).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.7.
Catalogue: rt-con-sheaf-derivations. -/
def derivations (_hJ : Directed (· ≥ ·) J) : Submodule R (Derivation k R M) :=
  ⨆ i, derivationsOn k J M i

end AlgebraicGeometry.IndAffine

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]

/-- `O_X = R` for `X = Spec R`, as a monoid object of `k`-modules (multiplication `R ⊗_k R → R`).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.9.
Catalogue: rt-def-monoidal-category-mdi-diff-bimodules. -/
def structureMon : Mon (ModuleCat.{u} k) :=
  { X := ModuleCat.of k R, mon := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k R) }

/-- `- ⊗ X` preserves colimits on `ModuleCat k` (isomorphic to `X ⊗ -` by the braiding).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.9.
Catalogue: rt-def-monoidal-category-mdi-diff-bimodules. -/
scoped instance instPreservesColimitsTensorRight (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

section Mdi

attribute [local instance] Bimod.monBicategory

/-- The Diff-bimodules among the `O_X`-bimodules (the objects of `EndMonoidal (structureMon k R)`,
which are `Bimod (structureMon k R) (structureMon k R)`): every `m` is killed by all `n`-fold
commutators `ad(a_n) ⋯ ad(a_1) m`, `ad(a)(x) = a·x - x·a`, for some `n` (support on the diagonal).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.9.
Catalogue: rt-def-monoidal-category-mdi-diff-bimodules. -/
def diffBimodule : ObjectProperty (EndMonoidal (structureMon k R)) :=
  fun M : Bimod (structureMon k R) (structureMon k R) =>
  ∀ m : M.X, ∃ n : ℕ, ∀ l : List R, l.length = n →
    l.foldl (fun x a => M.actLeft.hom (a ⊗ₜ[k] x) - M.actRight.hom (x ⊗ₜ[k] a)) m = 0

/-- The Diff-bimodules contain the unit `O_X = Bimod.regular` (`ad = 0` there, `R` being
commutative) and are closed under `⊗_{O_X} = Bimod.tensorBimod`, by
`ad(a)(d ⊗ d') = ad(a)d ⊗ d' + d ⊗ ad(a)d'`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.9.
Catalogue: rt-def-monoidal-category-mdi-diff-bimodules. -/
instance instIsMonoidalDiffBimodule : (diffBimodule k R).IsMonoidal where
  prop_unit m := ⟨1, fun l hl => by
    match l, hl with
    | [a], _ =>
      have e : ∀ x y : R, x * y - y * x = 0 := fun x y => by rw [mul_comm, sub_self]
      exact e a m⟩
  prop_tensor M N hM hN := by
    change diffBimodule k R (Bimod.tensorBimod (M : Bimod _ _) N)
    let Killed : ∀ {V : Type u} [AddCommGroup V] [Module k V], (R → V →ₗ[k] V) → ℕ → V → Prop :=
      fun f n v => ∀ l : List R, l.length = n → l.foldl (fun x a => f a x) v = 0
    have foldl_zero : ∀ {V : Type u} [AddCommGroup V] [Module k V] (f : R → V →ₗ[k] V)
        (l : List R), l.foldl (fun x a => f a x) 0 = 0 := by
      intro V _ _ f l
      induction l with
      | nil => rfl
      | cons a l ih => simpa only [List.foldl_cons, map_zero] using ih
    have foldl_add : ∀ {V : Type u} [AddCommGroup V] [Module k V] (f : R → V →ₗ[k] V)
        (l : List R) (x y : V), l.foldl (fun x a => f a x) (x + y) =
          l.foldl (fun x a => f a x) x + l.foldl (fun x a => f a x) y := by
      intro V _ _ f l
      induction l with
      | nil => intro x y; rfl
      | cons a l ih => intro x y; simp only [List.foldl_cons, map_add, ih]
    have mono : ∀ {V : Type u} [AddCommGroup V] [Module k V] (f : R → V →ₗ[k] V) {n m : ℕ}
        {v : V}, Killed f n v → n ≤ m → Killed f m v := by
      intro V _ _ f n m v hv hnm l hl
      rw [← List.take_append_drop n l, List.foldl_append,
        hv _ (by rw [List.length_take, hl, min_eq_left hnm]), foldl_zero]
    let ad : ∀ P : Bimod (structureMon k R) (structureMon k R), R → P.X →ₗ[k] P.X :=
      fun P a => P.actLeft.hom ∘ₗ TensorProduct.mk k R P.X a -
        P.actRight.hom ∘ₗ (TensorProduct.mk k P.X R).flip a
    let h : R → (M.X ⊗[k] N.X) →ₗ[k] M.X ⊗[k] N.X :=
      fun a => TensorProduct.map (ad M a) LinearMap.id + TensorProduct.map LinearMap.id (ad N a)
    have tmul_killed : ∀ (p q : ℕ) (m : M.X) (n : N.X), Killed (ad M) p m →
        Killed (ad N) q n → Killed h (p + q) (m ⊗ₜ n) := by
      intro p q m n hm hn l hl
      induction l generalizing p q m n with
      | nil =>
        obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simp only [List.length_nil] at hl; omega
        obtain rfl : m = 0 := hm [] rfl
        rw [TensorProduct.zero_tmul]
        rfl
      | cons a l ih =>
        rw [List.foldl_cons]
        change l.foldl _ (ad M a m ⊗ₜ n + m ⊗ₜ ad N a n) = 0
        rw [foldl_add]
        have h1 : l.foldl (fun x a => h a x) (ad M a m ⊗ₜ n) = 0 := by
          rcases p with _ | p
          · obtain rfl : m = 0 := hm [] rfl
            rw [map_zero, TensorProduct.zero_tmul, foldl_zero]
          · exact ih p q _ n (fun l' hl' => hm (a :: l') (by simp only [List.length_cons, hl'])) hn
              (by simp only [List.length_cons] at hl; omega)
        have h2 : l.foldl (fun x a => h a x) (m ⊗ₜ ad N a n) = 0 := by
          rcases q with _ | q
          · obtain rfl : n = 0 := hn [] rfl
            rw [map_zero, TensorProduct.tmul_zero, foldl_zero]
          · exact ih p q m _ hm (fun l' hl' => hn (a :: l') (by simp only [List.length_cons, hl']))
              (by simp only [List.length_cons] at hl; omega)
        rw [h1, h2, add_zero]
    have all_killed : ∀ z : M.X ⊗[k] N.X, ∃ n, Killed h n z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, fun l _ => foldl_zero h l⟩
      | tmul m n =>
        obtain ⟨p, hp⟩ := hM m
        obtain ⟨q, hq⟩ := hN n
        exact ⟨p + q, tmul_killed p q m n hp hq⟩
      | add x y hx hy =>
        obtain ⟨n, hn⟩ := hx
        obtain ⟨m, hm⟩ := hy
        refine ⟨max n m, fun l hl => ?_⟩
        rw [foldl_add, mono h hn (le_max_left n m) l hl, mono h hm (le_max_right n m) l hl,
          add_zero]
    let π := coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ (M.X ◁ N.actLeft))
    have hπ : ∀ a, π.hom ∘ₗ h a = ad (Bimod.tensorBimod M N) a ∘ₗ π.hom := by
      intro a
      refine TensorProduct.ext' fun m n => ?_
      have hl : (Bimod.tensorBimod M N).actLeft.hom (a ⊗ₜ π.hom (m ⊗ₜ n)) =
          π.hom (M.actLeft.hom (a ⊗ₜ m) ⊗ₜ n) :=
        congrArg (fun g => g.hom (a ⊗ₜ[k] (m ⊗ₜ[k] n)))
          (Bimod.TensorBimod.whiskerLeft_π_actLeft M N)
      have hr : (Bimod.tensorBimod M N).actRight.hom (π.hom (m ⊗ₜ n) ⊗ₜ a) =
          π.hom (m ⊗ₜ N.actRight.hom (n ⊗ₜ a)) :=
        congrArg (fun g => g.hom ((m ⊗ₜ[k] n) ⊗ₜ[k] a))
          (Bimod.TensorBimod.π_tensor_id_actRight M N)
      have hc : π.hom (M.actRight.hom (m ⊗ₜ a) ⊗ₜ n) = π.hom (m ⊗ₜ N.actLeft.hom (a ⊗ₜ n)) :=
        congrArg (fun g => g.hom ((m ⊗ₜ[k] a) ⊗ₜ[k] n))
          (coequalizer.condition (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ (M.X ◁ N.actLeft)))
      change π.hom ((M.actLeft.hom (a ⊗ₜ m) - M.actRight.hom (m ⊗ₜ a)) ⊗ₜ n +
          m ⊗ₜ (N.actLeft.hom (a ⊗ₜ n) - N.actRight.hom (n ⊗ₜ a))) =
        (Bimod.tensorBimod M N).actLeft.hom (a ⊗ₜ π.hom (m ⊗ₜ n)) -
          (Bimod.tensorBimod M N).actRight.hom (π.hom (m ⊗ₜ n) ⊗ₜ a)
      rw [hl, hr, TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_add, map_sub, map_sub, hc]
      abel
    have hsurj : Function.Surjective π.hom := (ModuleCat.epi_iff_surjective π).1 inferInstance
    intro x
    obtain ⟨z, rfl⟩ := hsurj x
    obtain ⟨n, hn⟩ := all_killed z
    refine ⟨n, fun l hl => ?_⟩
    have key : ∀ (l : List R) (z : M.X ⊗[k] N.X),
        l.foldl (fun x a => ad (Bimod.tensorBimod M N) a x) (π.hom z) =
          π.hom (l.foldl (fun x a => h a x) z) := by
      intro l
      induction l with
      | nil => intro z; rfl
      | cons a l ih =>
        intro z
        simp only [List.foldl_cons]
        exact (congrArg (fun v => l.foldl (fun x a => ad (Bimod.tensorBimod M N) a x) v)
          (LinearMap.congr_fun (hπ a) z).symm).trans (ih _)
    exact (key l z).trans ((congrArg π.hom (hn l hl)).trans (map_zero _))

/-- `Mdi(X, O)` for `X = Spec R`: the full subcategory of Diff-bimodules.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.9.
Catalogue: rt-def-monoidal-category-mdi-diff-bimodules. -/
abbrev DiffBimod := (diffBimodule k R).FullSubcategory

/-- `Mdi(X, O)` is monoidal, a monoidal full subcategory (Mathlib's `fullMonoidalSubcategory`) of
`(Bimod A A, ⊗_{O_X}, O_X)`, `A = structureMon k R`: tensor `Bimod.tensorBimod`, unit
`Bimod.regular`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.9.
Catalogue: rt-def-monoidal-category-mdi-diff-bimodules. -/
instance instMonoidalCategoryDiffBimod : MonoidalCategory (DiffBimod k R) :=
  ObjectProperty.fullMonoidalSubcategory _

end Mdi

end AlgebraicGeometry

namespace CategoryTheory.Bicategory

open scoped Bicategory

/-- In a bicategory, a monoidal full subcategory `P` of `End(b)` acts on the right on the
1-cells `a ⟶ b` by composition: `M ⊙ D = M ≫ D`, with associativity
`M ≫ (D ≫ D') ≅ (M ≫ D) ≫ D'` the inverse associator and unit constraint the right unitor.
For `Bimod.monBicategory` this is the action `M ⊗_{O_X} D` of Diff-bimodules on `O`-modules.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.9.
Catalogue: rt-def-m-right-mdi-module. -/
@[instance_reducible]
def fullSubcategoryEndRightAction {B : Type*} [Bicategory B] (a : B) {b : B}
    (P : ObjectProperty (EndMonoidal b)) [P.IsMonoidal] :
    MonoidalRightAction P.FullSubcategory (a ⟶ b) where
  actionObj M D := M ≫ D.obj
  actionHomLeft f D := f ▷ D.obj
  actionHomRight M _ _ g := M ◁ g.hom
  actionAssocIso M D D' := (α_ M D.obj D'.obj).symm
  actionUnitIso M := ρ_ M
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := whiskerLeft_id _ _
  id_actionHomLeft _ _ := id_whiskerRight _ _
  actionHom_comp _ _ _ _ := by
    simp only [comp_whiskerRight, ObjectProperty.FullSubcategory.comp_hom, whiskerLeft_comp,
      Category.assoc, whisker_exchange_assoc]
  actionAssocIso_hom_naturality _ _ _ := by
    simp only [ObjectProperty.tensorObj_obj, tensorObj_def, whiskerRight_comp,
      ObjectProperty.tensorHom_def, tensorHom_def, ObjectProperty.homMk_hom, whiskerLeft_comp,
      Category.assoc, Iso.symm_hom, comp_whiskerRight, whisker_assoc, comp_whiskerLeft,
      Iso.inv_hom_id_assoc]
  actionUnitIso_hom_naturality _ := by
    simp only [ObjectProperty.tensorUnit_obj, tensorUnit_def, whiskerRight_id, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  actionHomRight_whiskerRight _ _ _ := by
    simp only [ObjectProperty.tensorObj_obj, tensorObj_def, ObjectProperty.whiskerRight_def,
      whiskerRight_def, ObjectProperty.homMk_hom, Iso.symm_hom, whisker_assoc, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  whiskerRight_actionHomLeft _ _ _ := by
    simp only [ObjectProperty.tensorObj_obj, tensorObj_def, ObjectProperty.whiskerLeft_def,
      whiskerLeft_def, ObjectProperty.homMk_hom, Iso.symm_hom, comp_whiskerLeft, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, implies_true]
  actionHom_associator _ _ _ _ := by
    simp only [ObjectProperty.tensorObj_obj, tensorObj_def, ObjectProperty.associator_def,
      associator_def, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.symm_hom,
      pentagon_hom_inv_inv_inv_inv]
  actionHom_leftUnitor _ _ := by
    simp only [ObjectProperty.tensorObj_obj, ObjectProperty.tensorUnit_obj, tensorUnit_def,
      tensorObj_def, ObjectProperty.leftUnitor_def, leftUnitor_def, ObjectProperty.isoMk_hom,
      ObjectProperty.homMk_hom, Iso.symm_hom, triangle_assoc_comp_right]
  actionHom_rightUnitor _ _ := by
    simp only [ObjectProperty.tensorObj_obj, ObjectProperty.tensorUnit_obj, tensorUnit_def,
      tensorObj_def, ObjectProperty.rightUnitor_def, rightUnitor_def, ObjectProperty.isoMk_hom,
      ObjectProperty.homMk_hom, whiskerLeft_rightUnitor, Iso.symm_hom]

end CategoryTheory.Bicategory

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]

attribute [local instance] Bimod.monBicategory in
/-- `M(X, O)` is a right `Mdi(X, O)`-Module for `X = Spec R`: `Mdi(X, O) = DiffBimod k R` acts on
the `O`-modules `Bimod 1 O_X` (right `O_X`-modules) by `M ⊙ D = Bimod.tensorBimod M D`
(`M ⊗_{O_X} D`), with the associator `Bimod.associatorBimod` and the right unitor
`Bimod.rightUnitorBimod` of `Bimod.monBicategory` as the module-category constraints.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.9.
Catalogue: rt-def-m-right-mdi-module. -/
instance instRightActionDiffBimod :
    MonoidalRightAction (DiffBimod k R) (Bimod (𝟙_ (Mon (ModuleCat.{u} k))) (structureMon k R)) :=
  Bicategory.fullSubcategoryEndRightAction (𝟙_ (Mon (ModuleCat.{u} k))) (diffBimodule k R)

end AlgebraicGeometry

/-- A Diff-algebra on `X = Spec R`: a `k`-algebra `D` under `ι : O_X → D` (a unital associative
algebra in `O_X`-bimodules) that is a Diff-bimodule: each `d` is killed by all `n`-fold
commutators `ad(ι a)(x) = ι a * x - x * ι a`, for some `n`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.9.
Catalogue: rt-def-ring-differential-operators-2. -/
def Algebra.IsDiffAlgebra {k R D : Type*} [CommRing k] [CommRing R] [Algebra k R] [Ring D]
    [Algebra k D] (ι : R →ₐ[k] D) : Prop :=
  ∀ d : D, ∃ n : ℕ, ∀ l : List R, l.length = n → l.foldl (fun x a => ι a * x - x * ι a) d = 0

namespace Coalgebra

/-- `l(ξ)`: the left-invariant differential operator `f ↦ (id ⊗ ξ)Δf` on `G = Spec H` of a
distribution `ξ : H → k` at `1`. On a tangent vector at `1` (`ξ(fg) = ε(f)ξ(g) + ξ(f)ε(g)`), the
image of `x ∈ 𝔫`, it is the left-invariant vector field `l(x)`; `ξ ↦ l(ξ)` is a unital
homomorphism from the convolution algebra `H^*` (which contains `U(𝔫)`).
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 5–6, prose.
Catalogue: rt-con-left-right-invariant-vector-field-homomorphisms-l-r. -/
def leftInvariantVectorField {k H : Type*} [CommRing k] [AddCommGroup H] [Module k H]
    [CoalgebraStruct k H] (ξ : H →ₗ[k] k) : Module.End k H :=
  _root_.TensorProduct.rid k H ∘ₗ ξ.lTensor H ∘ₗ CoalgebraStruct.comul

/-- `r(ξ)`: the right-invariant differential operator `f ↦ ((ξ ∘ S) ⊗ id)Δf` on `G = Spec H`
(`S` the antipode) of a distribution `ξ` at `1`. On a tangent vector `ξ` at `1`, `ξ ∘ S = -ξ`, so
this is the right-invariant vector field `-(ξ ⊗ id)Δ`; `ξ ↦ r(ξ)` is a unital homomorphism from
`H^*` (while `ξ ↦ (ξ ⊗ id)Δ` reverses products).
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 5–6, prose.
Catalogue: rt-con-left-right-invariant-vector-field-homomorphisms-l-r. -/
def rightInvariantVectorField {k H : Type*} [CommRing k] [Semiring H] [HopfAlgebra k H]
    (ξ : H →ₗ[k] k) : Module.End k H :=
  _root_.TensorProduct.lid k H ∘ₗ (ξ ∘ₗ HopfAlgebraStruct.antipode k).rTensor H ∘ₗ
    CoalgebraStruct.comul

section Enveloping

variable {k H : Type*} [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H]

/-- The distributions `H^* = WithConv (H →ₗ[k] k)` (convolution product) as a Lie ring under the
commutator `⁅ξ, η⁆ = ξ * η - η * ξ`. -/
local instance instLieRingWithConv : LieRing (WithConv (H →ₗ[k] k)) := LieRing.ofAssociativeRing

/-- `H^*` as a Lie algebra over `k` under the commutator bracket. -/
local instance instLieAlgebraWithConv : LieAlgebra k (WithConv (H →ₗ[k] k)) :=
  LieAlgebra.ofAssociativeAlgebra

/-- `ξ ↦ l(ξ) = (id ⊗ ξ)Δ` as a homomorphism of `k`-algebras from the convolution algebra `H^*`
to `End_k(H)`: `l(ε) = id` and `l(ξ * η) = l(ξ) ∘ l(η)` (coassociativity only).
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 5–6, prose.
Catalogue: rt-con-left-right-invariant-vector-field-homomorphisms-l-r. -/
def leftInvariantAlgHom : WithConv (H →ₗ[k] k) →ₐ[k] Module.End k H :=
  AlgHom.ofLinearMap
    { toFun := fun ξ => leftInvariantVectorField ξ.ofConv
      map_add' := fun ξ η => by
        ext f
        simp only [leftInvariantVectorField, WithConv.ofConv_add, LinearMap.lTensor_add,
            LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.add_apply,
            map_add]
      map_smul' := fun c ξ => by
        ext f
        simp only [leftInvariantVectorField, WithConv.ofConv_smul, LinearMap.lTensor_smul,
            LinearMap.coe_comp, LinearEquiv.coe_coe, LinearMap.coe_smul, Function.comp_apply,
            Pi.smul_apply, map_smul, RingHom.id_apply, LinearMap.smul_apply] }
    (by
      ext f
      simp only [leftInvariantVectorField, LinearMap.convOne_def, Algebra.linearMap_self,
          LinearMap.id_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
          LinearEquiv.coe_coe, Function.comp_apply, lTensor_counit_comul, rid_tmul, one_smul,
          Module.End.one_apply])
    (fun ξ η => by
      change leftInvariantVectorField (ξ * η).ofConv =
        leftInvariantVectorField ξ.ofConv * leftInvariantVectorField η.ofConv
      set m := LinearMap.mul' k k ∘ₗ map ξ.ofConv η.ofConv
      have inner : ∀ (w : H ⊗[k] H) (c : H), η.ofConv c •
          _root_.TensorProduct.rid k H (ξ.ofConv.lTensor H w) =
          _root_.TensorProduct.rid k H
            (m.lTensor H (_root_.TensorProduct.assoc k H H H (w ⊗ₜ c))) := by
        intro w c
        induction w using TensorProduct.induction_on with
        | zero => simp only [map_zero, smul_zero, zero_tmul]
        | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, smul_add, hx, hy]
        | tmul a b => simp only [LinearMap.lTensor_tmul, rid_tmul, smul_smul, mul_comm, assoc_tmul,
            LinearMap.coe_comp, Function.comp_apply, map_tmul, LinearMap.mul'_apply, m]
      have key : ∀ y : H ⊗[k] H, leftInvariantVectorField ξ.ofConv
          (_root_.TensorProduct.rid k H (η.ofConv.lTensor H y)) =
          _root_.TensorProduct.rid k H (m.lTensor H
            (_root_.TensorProduct.assoc k H H H (CoalgebraStruct.comul.rTensor H y))) := by
        intro y
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a c =>
          rw [LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul, LinearMap.map_smul,
            LinearMap.rTensor_tmul]
          exact inner _ _
      ext f
      rw [Module.End.mul_apply]
      change _ = leftInvariantVectorField ξ.ofConv
        (_root_.TensorProduct.rid k H (η.ofConv.lTensor H (CoalgebraStruct.comul f)))
      rw [key]
      simp only [leftInvariantVectorField, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.convMul_def, WithConv.ofConv_toConv, LinearMap.lTensor_comp_apply,
        Coalgebra.coassoc_apply, m])

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `ξ ↦ -(ξ ⊗ id)Δ` as a Lie algebra map from `H^*` to `End_k(H)` (coassociativity only):
`ξ ↦ (ξ ⊗ id)Δ` reverses products, so its negative preserves commutators. On a tangent vector `ξ`
at `1` of a Hopf algebra, `ξ ∘ S = -ξ`, so this is `rightInvariantVectorField ξ`, the
right-invariant vector field.
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 5–6, prose.
Catalogue: rt-con-left-right-invariant-vector-field-homomorphisms-l-r. -/
def rightInvariantLieHom : WithConv (H →ₗ[k] k) →ₗ⁅k⁆ Module.End k H where
  toFun ξ := -((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ ξ.ofConv.rTensor H ∘ₗ
    CoalgebraStruct.comul)
  map_add' ξ η := by
    ext f
    simp only [WithConv.ofConv_add, LinearMap.rTensor_add, LinearMap.add_comp,
      LinearMap.comp_add, neg_add]
  map_smul' c ξ := by
    ext f
    simp only [WithConv.ofConv_smul, LinearMap.rTensor_smul, LinearMap.smul_comp,
      LinearMap.comp_smul, RingHom.id_apply, smul_neg]
  map_lie' {ξ η} := by
    have anti : ∀ ξ η : WithConv (H →ₗ[k] k),
        (_root_.TensorProduct.lid k H).toLinearMap ∘ₗ (ξ * η).ofConv.rTensor H ∘ₗ
          CoalgebraStruct.comul =
        ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ η.ofConv.rTensor H ∘ₗ
          CoalgebraStruct.comul) *
        ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ ξ.ofConv.rTensor H ∘ₗ
          CoalgebraStruct.comul) := by
      intro ξ η
      set m := LinearMap.mul' k k ∘ₗ map ξ.ofConv η.ofConv
      have inner : ∀ (c : H) (w : H ⊗[k] H), ξ.ofConv c •
          _root_.TensorProduct.lid k H (η.ofConv.rTensor H w) =
          _root_.TensorProduct.lid k H
            (m.rTensor H ((_root_.TensorProduct.assoc k H H H).symm (c ⊗ₜ w))) := by
        intro c w
        induction w using TensorProduct.induction_on with
        | zero => simp only [map_zero, smul_zero, tmul_zero]
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
        | tmul a b => simp only [LinearMap.rTensor_tmul, lid_tmul, smul_smul, assoc_symm_tmul,
            LinearMap.coe_comp, Function.comp_apply, map_tmul, LinearMap.mul'_apply, m]
      have key : ∀ y : H ⊗[k] H,
          ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ η.ofConv.rTensor H ∘ₗ
            CoalgebraStruct.comul) (_root_.TensorProduct.lid k H (ξ.ofConv.rTensor H y)) =
          _root_.TensorProduct.lid k H (m.rTensor H
            ((_root_.TensorProduct.assoc k H H H).symm (CoalgebraStruct.comul.lTensor H y))) := by
        intro y
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul c a =>
          rw [LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul, LinearMap.map_smul,
            LinearMap.lTensor_tmul]
          exact inner _ _
      ext f
      rw [Module.End.mul_apply]
      change _ = ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ η.ofConv.rTensor H ∘ₗ
        CoalgebraStruct.comul)
          (_root_.TensorProduct.lid k H (ξ.ofConv.rTensor H (CoalgebraStruct.comul f)))
      rw [key]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.convMul_def,
        WithConv.ofConv_toConv, LinearMap.rTensor_comp_apply, Coalgebra.coassoc_symm_apply, m]
    simp only [LieRing.of_associative_ring_bracket, WithConv.ofConv_sub, LinearMap.rTensor_sub,
      LinearMap.sub_comp, LinearMap.comp_sub, neg_mul_neg, anti]
    abel

variable {𝔫 : Type*} [LieRing 𝔫] [LieAlgebra k 𝔫]

/-- The source's `l : U(𝔫) → D(G)`, at `ℏ = 1`: for a Lie algebra map `φ : 𝔫 → H^*` (in the
source, `𝔫` onto tangent vectors at `1`, `G = Spec H`), the `k`-algebra map extending
`x ↦ l(φ x)` along `𝔫 → U(𝔫)` (`UniversalEnvelopingAlgebra.lift` of `leftInvariantAlgHom ∘ φ`).
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 5–6, prose.
Catalogue: rt-con-left-right-invariant-vector-field-homomorphisms-l-r. -/
def leftInvariantEnveloping (φ : 𝔫 →ₗ⁅k⁆ WithConv (H →ₗ[k] k)) :
    UniversalEnvelopingAlgebra k 𝔫 →ₐ[k] Module.End k H :=
  UniversalEnvelopingAlgebra.lift k (leftInvariantAlgHom.toLieHom.comp φ)

/-- The source's `r : U(𝔫) → D(G)`, at `ℏ = 1`: for a Lie algebra map `φ : 𝔫 → H^*`, the
`k`-algebra map extending the Lie map `x ↦ -(φ x ⊗ id)Δ` (`rightInvariantLieHom ∘ φ`) along
`𝔫 → U(𝔫)`. For `φ` into tangent vectors at `1` of a Hopf algebra `H`, `x ↦ -(φ x ⊗ id)Δ` is
the antipode form `x ↦ rightInvariantVectorField (φ x)`.
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 5–6, prose.
Catalogue: rt-con-left-right-invariant-vector-field-homomorphisms-l-r. -/
def rightInvariantEnveloping (φ : 𝔫 →ₗ⁅k⁆ WithConv (H →ₗ[k] k)) :
    UniversalEnvelopingAlgebra k 𝔫 →ₐ[k] Module.End k H :=
  UniversalEnvelopingAlgebra.lift k (rightInvariantLieHom.comp φ)

/-- The source's `l : Uℏ(𝔫) → Dℏ(G)`: on `Uℏ(𝔫) = UniversalEnvelopingAlgebra.reesAlgebra k 𝔫`
(the Rees algebra `⊕ₙ U_{≤ n} ℏⁿ ⊆ U(𝔫)[ℏ]`), `leftInvariantEnveloping φ` applied coefficientwise.
The codomain is `End_k(H)[ℏ]` in place of `Dℏ(G)`, which is not in the library; the generator
`x ℏ` goes to `l(φ x) ℏ`.
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 5–6, prose.
Catalogue: rt-con-left-right-invariant-vector-field-homomorphisms-l-r. -/
def leftInvariantHbar (φ : 𝔫 →ₗ⁅k⁆ WithConv (H →ₗ[k] k)) :
    UniversalEnvelopingAlgebra.reesAlgebra k 𝔫 →ₐ[k] Polynomial (Module.End k H) :=
  (Polynomial.mapAlgHom (leftInvariantEnveloping φ)).comp
    (UniversalEnvelopingAlgebra.reesAlgebra k 𝔫).val

/-- The source's `r : Uℏ(𝔫) → Dℏ(G)`: on `Uℏ(𝔫) = UniversalEnvelopingAlgebra.reesAlgebra k 𝔫`,
`rightInvariantEnveloping φ` applied coefficientwise. The codomain is `End_k(H)[ℏ]` in place of
`Dℏ(G)`, which is not in the library; the generator `x ℏ` goes to `-(φ x ⊗ id)Δ ℏ`.
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 5–6, prose.
Catalogue: rt-con-left-right-invariant-vector-field-homomorphisms-l-r. -/
def rightInvariantHbar (φ : 𝔫 →ₗ⁅k⁆ WithConv (H →ₗ[k] k)) :
    UniversalEnvelopingAlgebra.reesAlgebra k 𝔫 →ₐ[k] Polynomial (Module.End k H) :=
  (Polynomial.mapAlgHom (rightInvariantEnveloping φ)).comp
    (UniversalEnvelopingAlgebra.reesAlgebra k 𝔫).val

end Enveloping

end Coalgebra

namespace Algebra

variable (k R : Type*) [CommRing k] [CommRing R] [Algebra k R]

/-- A foliation `F` of `X = Spec R` (the affine local model of `Scheme.Foliation`): its tangent
sheaf `T(F) ⊆ T(X) = Der_k(R)`, an `R`-submodule closed under the bracket (integrable). It need not
be a subbundle of `T(X)`, as that of a smooth foliation is.
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 86, prose.
Catalogue: rt-def-sheaf-differential-operators-along-foliation-connections-alo. -/
structure Foliation where
  /-- The vector fields tangent to the leaves. -/
  tangent : Submodule R (Derivation k R R)
  /-- `[T(F), T(F)] ⊆ T(F)`. -/
  lie_mem {ξ η : Derivation k R R} : ξ ∈ tangent → η ∈ tangent → ⁅ξ, η⁆ ∈ tangent

variable {k R}

/-- `Λ_F`: the differential operators along the leaves, generated by `O_X` and `T(F)`, on an `X`
of characteristic zero (`R` a `ℚ`-algebra, which `[Algebra ℚ k]` implies; Simpson works over
`ℂ`). The hypothesis is on `R`, not on `k`, so that it applies to `Scheme.Foliation.restrictAffine`
over `ℤ`. In characteristic `p` the subalgebra of `End_k(R)` so generated is not `Λ_F` (on
`𝔽_2[X]`, `(d/dX)^2 = 0`).
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 86, prose.
Catalogue: rt-def-sheaf-differential-operators-along-foliation-connections-alo. -/
def Foliation.diffOp [Algebra ℚ R] (F : Foliation k R) : Subalgebra k (Module.End k R) :=
  Algebra.adjoin k (Set.range (Algebra.lmul k R) ∪
    (fun ξ : Derivation k R R => (ξ : Module.End k R)) '' F.tangent)

/-- An integrable connection along the leaves of `F` on `E` (a `Λ_F`-module): `∇_ξ` for `ξ ∈ T(F)`,
`O_X`-linear in `ξ`, Leibniz `∇_ξ(ae) = ξ(a)e + a∇_ξ e`, flat `∇_{[ξ,η]} = [∇_ξ, ∇_η]`.
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 86, prose.
Catalogue: rt-def-sheaf-differential-operators-along-foliation-connections-alo. -/
structure Foliation.Connection (F : Foliation k R) (E : Type*) [AddCommGroup E] [Module R E]
    [Module k E] [IsScalarTower k R E] where
  /-- `ξ ↦ ∇_ξ`. -/
  nabla : F.tangent → Module.End k E
  /-- `∇` is additive in `ξ`. -/
  nabla_add (ξ η : F.tangent) (e : E) : nabla (ξ + η) e = nabla ξ e + nabla η e
  /-- `∇_{aξ} = a∇_ξ`. -/
  nabla_smul (a : R) (ξ : F.tangent) (e : E) : nabla (a • ξ) e = a • nabla ξ e
  /-- The Leibniz rule. -/
  leibniz (ξ : F.tangent) (a : R) (e : E) :
    nabla ξ (a • e) = (ξ : Derivation k R R) a • e + a • nabla ξ e
  /-- Integrability: `∇_ζ = [∇_ξ, ∇_η]` for `ζ = [ξ, η]` (in `T(F)` by `F.lie_mem`). -/
  flat (ξ η ζ : F.tangent) (h : ζ.1 = ⁅ξ.1, η.1⁆) :
    nabla ζ = nabla ξ * nabla η - nabla η * nabla ξ

end Algebra

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {k : Type u} [CommRing k]

/-- A smooth foliation `F` of a `k`-scheme `X` (structure morphism `f : X ⟶ Spec k`): its tangent
sheaf `T(F) ⊂ T(X)`, a locally free subsheaf of `k`-linear vector fields (vertical over `Spec k`)
closed under the bracket, and a subbundle of `T(X)`, so that the leaves have constant dimension.
`Λ_F` is an `InvolutiveVerticalSubsheaf.Envelope` of `F`, the sheaf of rings generated by `O_X` and
`T(F)`.

A subbundle is a direct summand on every affine open. The retraction is asked for on all
derivations of `O_X(U)`; on a smooth `X` the `k`-linear ones are a direct summand of these, so this
is the same.
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 86, prose.
Catalogue: rt-def-sheaf-differential-operators-along-foliation-connections-alo. -/
structure Foliation (f : X ⟶ Spec (.of k)) extends InvolutiveVerticalSubsheaf f where
  /-- `T(F)(U)` is a direct summand of the vector fields on an affine open `U`. -/
  exists_retraction : ∀ U : X.affineOpens,
    ∃ r : Derivation ℤ Γ(X, U) Γ(X, U) →ₗ[Γ(X, U)] Γ(sheaf, U), ∀ v, r (anchor U v) = v

/-- A `Λ_F`-module for a foliation `F`: a sheaf of modules over the ring `Λ_F = P.ring` of an
envelope `P` of `F`.
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 86.
Catalogue: rt-def-sheaf-differential-operators-along-foliation-connections-alo. -/
abbrev Foliation.LambdaModule {f : X ⟶ Spec (.of k)} {F : Foliation f} (P : F.Envelope) :=
  SheafOfModules.{u} P.ring

/-- The affine local model of `F` on an affine open `U`: `T(F)(U) ⊆ Der(O_X(U))`, the range of the
anchor, as an `Algebra.Foliation` over `ℤ` (the anchor's derivations kill the image of `k`, by
`F.vertical`). On a `ℚ`-scheme its `diffOp` is `Λ_F(U)`.
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 86, prose.
Catalogue: rt-def-sheaf-differential-operators-along-foliation-connections-alo. -/
def Foliation.restrictAffine {f : X ⟶ Spec (.of k)} (F : Foliation f) (U : X.affineOpens) :
    Algebra.Foliation ℤ Γ(X, U) where
  tangent := LinearMap.range (F.anchor U)
  lie_mem := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact F.involutive U v w

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

/-- `H(M̂) = lim_α colim_μ H(M_{μ/α})` from the diagram `F` of cohomology groups of the affine
fibrations `M_{μ/α}` (pullbacks `j^*` contravariant in `α`, `H(M_{μ/α}) → H(M_{ν/α})` in `μ`).
See more: Ginzburg, *Perverse sheaves on a loop group and Langlands' duality*, n. 6.1.5.
Catalogue: rt-def-cohomology-m. -/
def proIndCohomology {A J C : Type*} [Category A] [Category J] [Category C]
    [HasColimitsOfShape J C] [HasLimitsOfShape Aᵒᵖ C] (F : Aᵒᵖ ⥤ J ⥤ C) : C :=
  limit (F ⋙ colim)

end AlgebraicGeometry
