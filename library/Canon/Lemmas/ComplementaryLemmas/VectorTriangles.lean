import Canon.AlgebraicTopology.Chromatic.HoSpectra
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Vector spaces as a triangulated category

Vector spaces over a field `K`, with the trivial shift `X⟦n⟧ = X` and the exact triangles
`X ⟶ Y ⟶ Z ⟶ X ⟶ Y`, form a triangulated category whose tensor product is exact. The instances are
local: a file that uses them declares `trivialShift`, `additive_trivialShift` and `exactTriangles`
as local instances again.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Pretriangulated ZeroObject

namespace ComplementaryLemmas.VectorTriangles

variable {K : Type} [Field K]

/-- The trivial shift of vector spaces. -/
local instance trivialShift : HasShift (ModuleCat.{0} K) ℤ :=
  hasShiftMk _ _
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _ }

local instance additive_trivialShift (n : ℤ) : (shiftFunctor (ModuleCat.{0} K) n).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

/-- Exactness of `X ⟶ Y ⟶ Z` at `Y`. -/
abbrev ExactPair {X Y Z : ModuleCat.{0} K} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  Function.Exact f.hom g.hom

theorem ExactPair.of_iso {A B C A' B' C' : ModuleCat.{0} K} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A' ⟶ B'} {g' : B' ⟶ C'} (eA : A ≅ A') (eB : B ≅ B') (eC : C ≅ C')
    (h₁ : f ≫ eB.hom = eA.hom ≫ f') (h₂ : g ≫ eC.hom = eB.hom ≫ g') (h : ExactPair f' g') :
    ExactPair f g :=
  (Function.Exact.iff_of_ladder_linearEquiv (e₁ := eA.toLinearEquiv) (e₂ := eB.toLinearEquiv)
    (e₃ := eC.toLinearEquiv) (ModuleCat.hom_ext_iff.1 h₁.symm)
    (ModuleCat.hom_ext_iff.1 h₂.symm)).1 h

/-- A triangle of vector spaces that is exact at its three vertices. -/
def IsExactTriple (T : Triangle (ModuleCat.{0} K)) : Prop :=
  ExactPair T.mor₁ T.mor₂ ∧ ExactPair T.mor₂ T.mor₃ ∧
    ExactPair T.mor₃ ((shiftFunctor _ (1 : ℤ)).map T.mor₁)

theorem exactPair_neg_left {X Y Z : ModuleCat.{0} K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ExactPair (-f) g ↔ ExactPair f g := by
  rw [ExactPair, ExactPair, ModuleCat.hom_neg, LinearMap.exact_iff, LinearMap.exact_iff,
    LinearMap.range_neg]

theorem exactPair_neg_right {X Y Z : ModuleCat.{0} K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ExactPair f (-g) ↔ ExactPair f g := by
  rw [ExactPair, ExactPair, ModuleCat.hom_neg, LinearMap.exact_iff, LinearMap.exact_iff,
    LinearMap.ker_neg]

theorem IsExactTriple.rotate_iff (T : Triangle (ModuleCat.{0} K)) :
    IsExactTriple T ↔ IsExactTriple T.rotate :=
  ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, (exactPair_neg_right _ _).2 h₃, (exactPair_neg_left _ _).2 h₁⟩,
    fun ⟨h₂, h₃, h₁⟩ => ⟨(exactPair_neg_left _ _).1 h₁, h₂, (exactPair_neg_right _ _).1 h₃⟩⟩

theorem IsExactTriple.of_iso {T T' : Triangle (ModuleCat.{0} K)} (e : T' ≅ T)
    (h : IsExactTriple T) : IsExactTriple T' :=
  ⟨h.1.of_iso (Triangle.π₁.mapIso e) (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e) e.hom.comm₁
      e.hom.comm₂,
    h.2.1.of_iso (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e)
      ((shiftFunctor _ (1 : ℤ)).mapIso (Triangle.π₁.mapIso e)) e.hom.comm₂ e.hom.comm₃,
    h.2.2.of_iso (Triangle.π₃.mapIso e) ((shiftFunctor _ (1 : ℤ)).mapIso (Triangle.π₁.mapIso e))
      ((shiftFunctor _ (1 : ℤ)).mapIso (Triangle.π₂.mapIso e)) e.hom.comm₃
      ((Functor.map_comp _ _ _).symm.trans
        ((congrArg (shiftFunctor _ (1 : ℤ)).map e.hom.comm₁).trans (Functor.map_comp _ _ _)))⟩

theorem isExactTriple_contractible (X : ModuleCat.{0} K) :
    IsExactTriple (contractibleTriangle X) := by
  have h₀ (z : (0 : ModuleCat.{0} K)) : z = 0 :=
    have := ModuleCat.isZero_iff_subsingleton.1 (isZero_zero (ModuleCat.{0} K))
    Subsingleton.elim _ _
  refine ⟨fun z => ⟨fun _ => ⟨z, rfl⟩, fun _ => h₀ _⟩, fun z => ⟨fun _ => ⟨0, (h₀ z).symm⟩,
    fun _ => rfl⟩, fun z => ⟨fun h => ⟨0, ?_⟩, fun ⟨y, h⟩ => ?_⟩⟩
  · exact Eq.symm h
  · exact h.symm

/-- The cone of `f : X ⟶ Y`: the cokernel and the kernel of `f`. -/
abbrev coneSpace {X Y : ModuleCat.{0} K} (f : X ⟶ Y) : ModuleCat.{0} K :=
  ModuleCat.of K ((Y ⧸ LinearMap.range f.hom) × LinearMap.ker f.hom)

theorem isExactTriple_cone {X Y : ModuleCat.{0} K} (f : X ⟶ Y) :
    IsExactTriple (Triangle.mk f
      (ModuleCat.ofHom ((LinearMap.range f.hom).mkQ.prod 0) : Y ⟶ coneSpace f)
      (ModuleCat.ofHom ((LinearMap.ker f.hom).subtype ∘ₗ LinearMap.snd K _ _) :
        coneSpace f ⟶ X)) := by
  refine ⟨fun y => ?_, fun z => ?_, fun x => ?_⟩
  · exact ⟨fun h => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst h),
      fun h => Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 h) rfl⟩
  · obtain ⟨q, k⟩ := z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨fun h => ⟨y, Prod.ext rfl (Subtype.ext (Eq.symm h))⟩,
      fun ⟨y', h⟩ => congrArg Subtype.val (congrArg Prod.snd h).symm⟩
  · exact ⟨fun h => ⟨(0, ⟨x, h⟩), rfl⟩, fun ⟨z, h⟩ => h ▸ z.2.2⟩

theorem IsExactTriple.exists_completion {T₁ T₂ : Triangle (ModuleCat.{0} K)}
    (h₁ : IsExactTriple T₁) (h₂ : IsExactTriple T₂) (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂)
    (comm : T₁.mor₁ ≫ b = a ≫ T₂.mor₁) :
    ∃ c, T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T₂.mor₃ := by
  obtain ⟨X₁, Y₁, Z₁, f₁, g₁, k₁⟩ := T₁
  obtain ⟨X₂, Y₂, Z₂, f₂, g₂, k₂⟩ := T₂
  obtain ⟨e₁, e₂, e₃⟩ := h₁
  obtain ⟨d₁, d₂, d₃⟩ := h₂
  have hc (x : X₁) : b.hom (f₁.hom x) = f₂.hom (a.hom x) := congrArg (fun φ => φ.hom x) comm
  have hker : LinearMap.ker g₁.hom ≤ LinearMap.ker (g₂.hom ∘ₗ b.hom) := fun y hy => by
    obtain ⟨x, rfl⟩ := (e₁ y).1 hy
    exact (congrArg g₂.hom (hc x)).trans ((d₁ _).2 ⟨_, rfl⟩)
  let c₁ : LinearMap.range g₁.hom →ₗ[K] Z₂ :=
    (LinearMap.ker g₁.hom).liftQ _ hker ∘ₗ g₁.hom.quotKerEquivRange.symm.toLinearMap
  have hmem (z : Z₁) : a.hom (k₁.hom z) ∈ LinearMap.range k₂.hom := by
    refine (d₃ (a.hom (k₁.hom z))).1 ?_
    exact (hc (k₁.hom z)).symm.trans
      ((congrArg b.hom ((e₃ (k₁.hom z)).2 ⟨z, rfl⟩)).trans (map_zero _))
  obtain ⟨q, hpq⟩ := Submodule.exists_isCompl (LinearMap.range g₁.hom)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective k₂.hom.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  let m : q →ₗ[K] LinearMap.range k₂.hom :=
    LinearMap.codRestrict _ (a.hom ∘ₗ k₁.hom ∘ₗ q.subtype) fun z => hmem z
  let c : Z₁ →ₗ[K] Z₂ := LinearMap.ofIsCompl hpq c₁ (s ∘ₗ m)
  have hc₁ (y : Y₁) : c (g₁.hom y) = g₂.hom (b.hom y) := by
    refine (LinearMap.ofIsCompl_apply_left hpq (φ := c₁) (ψ := s ∘ₗ m)
      ⟨g₁.hom y, LinearMap.mem_range_self _ y⟩).trans ?_
    simp only [c₁, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hc₂ (z : q) : k₂.hom (c z) = a.hom (k₁.hom z) := by
    rw [LinearMap.ofIsCompl_apply_right hpq (φ := c₁) (ψ := s ∘ₗ m) z]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (m z))
  refine ⟨ModuleCat.ofHom c, ModuleCat.hom_ext (LinearMap.ext hc₁),
    ModuleCat.hom_ext (LinearMap.ext fun z => ?_)⟩
  obtain ⟨_, ⟨y, rfl⟩, w, hw, rfl⟩ :=
    Submodule.mem_sup.1 (hpq.sup_eq_top ▸ Submodule.mem_top : z ∈ _)
  change a.hom (k₁.hom (g₁.hom y + w)) = k₂.hom (c (g₁.hom y + w))
  rw [map_add, map_add, map_add, map_add, hc₁, hc₂ ⟨w, hw⟩, (e₂ (g₁.hom y)).2 ⟨y, rfl⟩,
    (d₂ (g₂.hom (b.hom y))).2 ⟨_, rfl⟩, map_zero]

/-- Vector spaces as a triangulated category: the distinguished triangles are the exact ones. -/
local instance exactTriangles : Pretriangulated (ModuleCat.{0} K) where
  distinguishedTriangles := {T | IsExactTriple T}
  isomorphic_distinguished _ h _ e := IsExactTriple.of_iso e h
  contractible_distinguished := isExactTriple_contractible
  distinguished_cocone_triangle f := ⟨_, _, _, isExactTriple_cone f⟩
  rotate_distinguished_triangle := IsExactTriple.rotate_iff
  complete_distinguished_triangle_morphism _ _ h₁ h₂ := h₁.exists_completion h₂

/-- The tensor product of vector spaces is exact and preserves sums. -/
theorem isExactTensor : IsExactTensor (ModuleCat.{0} K) where
  whiskerRight {T} hT N := ⟨T.mor₃ ▷ N, Module.Flat.rTensor_exact N hT.1,
    Module.Flat.rTensor_exact N hT.2.1, Module.Flat.rTensor_exact N hT.2.2⟩
  whiskerLeft {T} hT N := ⟨N ◁ T.mor₃, Module.Flat.lTensor_exact N hT.1,
    Module.Flat.lTensor_exact N hT.2.1, Module.Flat.lTensor_exact N hT.2.2⟩
  tensorRight N := preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N)
  tensorLeft _ := inferInstance

end ComplementaryLemmas.VectorTriangles
