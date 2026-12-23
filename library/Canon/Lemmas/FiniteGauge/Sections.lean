/-
Sections of a functor of lines on a groupoid; morphisms of principal bundles with marked points.
-/
import Canon.Lemmas.FiniteGauge.Classification
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Sections of a functor of lines on a groupoid, and pointed morphisms of bundles

A functor `F` from a groupoid to vector spaces, all of whose values are lines, is a line bundle
over the groupoid, and its sections are the families of vectors `s j ∈ F j` carried to one
another by all morphisms (`ModuleCat.sectionsSubmodule F`).  Read at non-zero vectors of the
lines over a family of objects that meets every isomorphism class, the sections are the
functions on the index set that the morphisms multiply by the scalars by which `F` acts on these
vectors.  For the groupoid of principal `Γ`-bundles over a path-connected, locally
path-connected space with base point `x`, the morphisms between two bundles with marked points
over `x` are described by the holonomies at the marked points.

## Main results

* `ModuleCat.exists_linearMap_sectionsSubmodule`: sections of a functor of lines on a groupoid,
  read at a family of objects meeting every isomorphism class.
* `FiniteGauge.PrincipalBundleB.exists_hom_apply_eq_smul_iff`,
  `FiniteGauge.PrincipalBundleB.hom_ext_of_apply_eq`: the morphisms between two bundles with
  marked points over the base point.
-/

open CategoryTheory MulOpposite

universe t u v w

namespace ModuleCat

variable {k : Type*} [Field k] {J : Type*} [Category J] (F : J ⥤ ModuleCat.{w} k)

/-- A family of elements of the values of a functor to modules is a section exactly when every
morphism carries its element at the source to its element at the target. -/
theorem mem_sectionsSubmodule_iff (s : ∀ j, F.obj j) :
    s ∈ sectionsSubmodule F ↔ ∀ {j j' : J} (f : j ⟶ j'), (F.map f).hom (s j) = s j' :=
  Iff.rfl

/-- **Sections of a functor of lines on a groupoid.** Let `F` be a functor from a groupoid to
vector spaces, and let `obj i` be a family of objects that meets every isomorphism class, with a
non-zero vector `l i` spanning `F (obj i)`.  Then the coordinates of a section at the vectors
`l i` define an injective linear map from the sections of `F` to the functions on the index
set, whose image consists of the functions `f` with `f j = a * f i` whenever a morphism
`obj i ⟶ obj j` sends `l i` to `a • l j`. -/
theorem exists_linearMap_sectionsSubmodule [IsGroupoid J] {I : Type*} (obj : I → J)
    (hobj : ∀ Q : J, ∃ i, Nonempty (obj i ⟶ Q))
    (l : ∀ i, F.obj (obj i)) (hl : ∀ i, l i ≠ 0)
    (hspan : ∀ i (v : F.obj (obj i)), ∃ a : k, a • l i = v) :
    ∃ Φ : sectionsSubmodule F →ₗ[k] (I → k),
      (∀ (s : sectionsSubmodule F) (i : I), (s : ∀ j, F.obj j) (obj i) = Φ s i • l i) ∧
      Function.Injective Φ ∧
      Set.range Φ = {f | ∀ (i j : I) (φ : obj i ⟶ obj j) (a : k),
        (F.map φ).hom (l i) = a • l j → f j = a * f i} := by
  classical
  have hinj : ∀ i, Function.Injective fun a : k => a • l i := fun i a b h =>
    smul_left_injective k (hl i) h
  -- the coordinate of a vector of `F (obj i)` at `l i`
  let E : ∀ i, k ≃ₗ[k] F.obj (obj i) := fun i =>
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (F.obj (obj i)) (l i))
      ⟨fun a b h => hinj i (by simpa using h), fun v => by
        obtain ⟨a, ha⟩ := hspan i v
        exact ⟨a, by simpa using ha⟩⟩
  have hE : ∀ i (a : k), E i a = a • l i := fun i a => rfl
  let coord : ∀ i, F.obj (obj i) ≃ₗ[k] k := fun i => (E i).symm
  have hcoord : ∀ i (v : F.obj (obj i)), coord i v • l i = v := fun i v =>
    (hE i _).symm.trans ((E i).apply_symm_apply v)
  have hcoord' : ∀ i (a : k), coord i (a • l i) = a := fun i a =>
    hinj i (hcoord i (a • l i))
  let Φ : sectionsSubmodule F →ₗ[k] (I → k) :=
    LinearMap.pi fun i =>
      (coord i).toLinearMap ∘ₗ LinearMap.proj (obj i) ∘ₗ (sectionsSubmodule F).subtype
  have hΦ : ∀ (s : sectionsSubmodule F) (i : I),
      Φ s i = coord i ((s : ∀ j, F.obj j) (obj i)) := fun s i => rfl
  refine ⟨Φ, fun s i => by rw [hΦ, hcoord], ?_, ?_⟩
  · refine (injective_iff_map_eq_zero Φ).mpr fun s hs => Subtype.ext (funext fun Q => ?_)
    obtain ⟨i, ⟨φ⟩⟩ := hobj Q
    have h1 : (s : ∀ j, F.obj j) (obj i) = 0 := by
      rw [← hcoord i ((s : ∀ j, F.obj j) (obj i)), ← hΦ, hs]
      exact zero_smul k (l i)
    have h2 := (mem_sectionsSubmodule_iff F s).mp s.2 φ
    rw [h1, map_zero] at h2
    exact h2.symm
  · ext f
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, rfl⟩ i j φ a ha
      have h2 := (mem_sectionsSubmodule_iff F s).mp s.2 φ
      rw [← hcoord i ((s : ∀ j, F.obj j) (obj i)), map_smul, ha, smul_smul] at h2
      rw [hΦ, hΦ, ← h2, hcoord', mul_comm]
    · intro hf
      choose ι hι using hobj
      let φ : ∀ Q, obj (ι Q) ⟶ Q := fun Q => (hι Q).some
      let s : ∀ Q, F.obj Q := fun Q => (F.map (φ Q)).hom (f (ι Q) • l (ι Q))
      have key : ∀ (i : I) (Q : J) (χ : obj i ⟶ Q), (F.map χ).hom (f i • l i) = s Q := by
        intro i Q χ
        obtain ⟨a, ha⟩ := hspan (ι Q) ((F.map (χ ≫ inv (φ Q))).hom (l i))
        have h3 := hf i (ι Q) (χ ≫ inv (φ Q)) a ha.symm
        have h4 : χ = (χ ≫ inv (φ Q)) ≫ φ Q := by simp
        rw [h4, F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, map_smul, ← ha, smul_smul,
          mul_comm, ← h3]
      have hs : s ∈ sectionsSubmodule F := (mem_sectionsSubmodule_iff F s).mpr fun {Q Q'} ψ => by
        have := key (ι Q) Q' (φ Q ≫ ψ)
        rw [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at this
        exact this
      refine ⟨⟨s, hs⟩, funext fun i => ?_⟩
      rw [hΦ]
      have := key i (obj i) (𝟙 _)
      rw [F.map_id, ModuleCat.hom_id, LinearMap.id_apply] at this
      change coord i (s (obj i)) = f i
      rw [← this, hcoord']

end ModuleCat

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

section Pointed

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X] {x : X}

/-- **Pointed morphisms of bundles.** Over a path-connected, locally path-connected base, let
`e` and `e'` be points of two principal bundles `P`, `Q` over the same point of the base, and
`g` an element of the group.  A morphism from `P` to `Q` that sends `e` to `e' · g` exists
exactly when the holonomy of `Q` at `e'` is the conjugate by `g` of the holonomy of `P` at
`e`. -/
theorem exists_hom_apply_eq_smul_iff (P Q : PrincipalBundleB Γ X) (e : P.proj ⁻¹' {x})
    (e' : Q.proj ⁻¹' {x}) (g : Γ) :
    (∃ φ : P ⟶ Q, φ.toFun e = op g • (e' : Q.TotalSpace)) ↔
      ∀ γ, Q.holonomy e' γ = g * P.holonomy e γ * g⁻¹ := by
  have hmem : op g • (e' : Q.TotalSpace) ∈ Q.proj ⁻¹' {x} :=
    (Q.isQuotientCoveringMap.map_smul (op g)).trans e'.2
  have key := P.isQuotientCoveringMap.exists_equivariant_map_iff Q.isQuotientCoveringMap e
    ⟨op g • (e' : Q.TotalSpace), hmem⟩
  have hhol : (∀ γ, Q.holonomy e' γ = g * P.holonomy e γ * g⁻¹) ↔
      P.isQuotientCoveringMap.fundamentalGroupToMulOpposite e =
        Q.isQuotientCoveringMap.fundamentalGroupToMulOpposite
          ⟨op g • (e' : Q.TotalSpace), hmem⟩ := by
    constructor
    · intro h
      ext γ
      rw [← op_op_holonomy, ← op_op_holonomy, holonomy_smul, h γ]
      congr 2
      group
    · intro h γ
      have h1 := congrArg (fun ψ => (ψ γ).unop.unop) h
      simp only [← op_op_holonomy, unop_op] at h1
      rw [holonomy_smul] at h1
      rw [h1]
      group
  rw [hhol, ← key]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.toFun, φ.continuous_toFun, φ.proj_toFun, φ.map_smul', hφ⟩
  · rintro ⟨φ, hφ, hφp, hφG, hφe⟩
    exact ⟨⟨φ, hφ, hφG, hφp⟩, hφe⟩

omit [LocallyPathConnectedSpace X] in
/-- Over a path-connected base, a morphism of principal bundles is determined by its value at
one point. -/
theorem hom_ext_of_apply_eq {P Q : PrincipalBundleB Γ X} (φ ψ : P ⟶ Q) (e : P.TotalSpace)
    (h : φ.toFun e = ψ.toFun e) : φ = ψ :=
  Hom.ext (P.isQuotientCoveringMap.eq_of_equivariant Q.isQuotientCoveringMap
    φ.continuous_toFun ψ.continuous_toFun φ.proj_toFun ψ.proj_toFun φ.map_smul' ψ.map_smul' h)

end Pointed

end PrincipalBundleB

end FiniteGauge
