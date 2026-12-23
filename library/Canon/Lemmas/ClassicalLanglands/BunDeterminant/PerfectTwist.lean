import Canon.ClassicalLanglands.BunDeterminant
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Functorial

/-!
# Perfect twists

Vector bundles on a smooth projective curve over an algebraically closed field, and on a point, are
perfect twists. For a perfect twist `L` the module `P ↦ D(V_P ⊗ L)` on `Bun_G` has the expected
values and comparison maps.

## Main results

* `ClassicalLanglands.Bun.isPerfectTwist_curve`, `ClassicalLanglands.Bun.isPerfectTwist_point`.
* `ClassicalLanglands.Bun.IsPerfectTwist.exists_detCohomologyModule_eq`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.StackModule

/-- Modules on a stack with the same values and equal comparison maps are equal. -/
theorem mk_congr {B : Scheme.{u}} {Y : Type*} [Category Y] {π : Y ⥤ Over B}
    {o : ∀ y, (π.obj y).left.Modules}
    {m m' : ∀ {a b : Y} (g : a ⟶ b), (Scheme.Modules.pullback (π.map g).left).obj (o b) ⟶ o a}
    {h₁ h₂ h₃ h₁' h₂'} (h : ∀ {a b : Y} (g : a ⟶ b), m g = m' g) :
    (⟨o, m, h₁, h₂, h₃⟩ : StackModule π) = ⟨o, m', h₁', h₂', h₃⟩ := by
  obtain rfl : @m = @m' := funext₃ fun a b g => h g
  rfl

/-- A module on a stack with known values and comparison maps is made of them. -/
theorem exists_eq_mk {B : Scheme.{u}} {Y : Type*} [Category Y] {π : Y ⥤ Over B} (M : StackModule π)
    {o : ∀ y, (π.obj y).left.Modules}
    {m : ∀ {a b : Y} (g : a ⟶ b), (Scheme.Modules.pullback (π.map g).left).obj (o b) ⟶ o a}
    (ho : M.obj = o) (hm : @M.map ≍ @m) : ∃ h₁ h₂ h₃, M = ⟨o, m, h₁, h₂, h₃⟩ := by
  obtain ⟨o', m', h₁, h₂, h₃⟩ := M
  obtain rfl : o' = o := ho
  obtain rfl : @m' = @m := eq_of_heq hm
  exact ⟨h₁, h₂, h₃, rfl⟩

end AlgebraicGeometry.StackModule

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} {L : C.left.Modules}

/-- A perfect twist is not replaced. -/
theorem IsPerfectTwist.perfectTwist_eq (h : IsPerfectTwist L) : perfectTwist L = L :=
  if_pos h

/-- The zero module is replaced by a zero module at most. -/
theorem isZero_perfectTwist (h : IsZero L) : IsZero (perfectTwist L) := by
  rw [perfectTwist]
  split_ifs
  · exact h
  · exact isZero_zero _

/-- For a perfect twist `V_P ⊗ L` is a family of vector bundles on a curve or a point. -/
theorem IsPerfectTwist.isBundleFamily (h : IsPerfectTwist L) (V : FDComod.{u, u} k H)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    DetCohomology.IsBundleFamily (twistedBundle V L P) :=
  .inl ⟨(isVectorBundle_associatedBundle P V).tensorObj (h.1.pullback _), h.2⟩

/-- The determinant of cohomology `D(V_P ⊗ L)`. -/
@[reducible]
def twistedDet (V : FDComod.{u, u} k H) (L : C.left.Modules)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    ((Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver
      (Spec (CommRingCat.of k)))).obj P).left.Modules :=
  detCohomology C.hom P.base (twistedBundle V L P)

/-- The comparison maps of the determinants `D(V_P ⊗ L)` for a perfect twist: base change, followed
by the comparison of the bundles. -/
@[reducible]
def IsPerfectTwist.twistedDetMap (h : IsPerfectTwist L) (V : FDComod.{u, u} k H)
    {P Q : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : P ⟶ Q) :
    (Scheme.Modules.pullback (Bun.toBase.map φ).left).obj (twistedDet V L Q) ⟶ twistedDet V L P :=
  detBaseChange φ.base (h.isBundleFamily V _) ≫ detCohomologyHom (twistedBundleComparison V L φ)

/-- For a perfect twist the determinants of cohomology form the module with the values `D(V_P ⊗ L)`
and the comparison maps made of base change and of the comparison of the bundles. -/
theorem IsPerfectTwist.exists_detCohomologyModule_eq (h : IsPerfectTwist L)
    (V : FDComod.{u, u} k H) :
    ∃ h₁ h₂ h₃, detCohomologyModule V L =
      ⟨twistedDet V L, h.twistedDetMap V, h₁, h₂, h₃⟩ := by
  have key : ∀ (M : C.left.Modules) (_ : perfectTwist L = M) (h : IsPerfectTwist M),
      ∃ h₁ h₂ h₃, detCohomologyModule V L = ⟨twistedDet V M, h.twistedDetMap V, h₁, h₂, h₃⟩ := by
    rintro _ rfl _
    exact StackModule.exists_eq_mk _ rfl HEq.rfl
  exact key L h.perfectTwist_eq h

/-- The values of the determinants of cohomology for a perfect twist. -/
theorem IsPerfectTwist.detCohomologyModule_obj (h : IsPerfectTwist L) (V : FDComod.{u, u} k H)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (detCohomologyModule V L).obj P = detCohomology C.hom P.base (twistedBundle V L P) := by
  obtain ⟨_, _, _, e⟩ := h.exists_detCohomologyModule_eq V
  rw [e]

/-- For a perfect twist the dual of the fixed line `D(V ⊗ L)` is quasi-coherent. -/
theorem IsPerfectTwist.isQuasicoherent_dual_trivialDet (h : IsPerfectTwist L)
    (V : FDComod.{u, u} k H) : (Scheme.Modules.dual (trivialDet C V L)).IsQuasicoherent := by
  have := (isInvertible_trivialDet_perfectTwist V L).dual.isQuasicoherent
  rwa [h.perfectTwist_eq] at this

/-- For a perfect twist the normalised determinant is the module `P ↦ D(V_P ⊗ L)`, divided by the
fixed line `D(V ⊗ L)`. -/
theorem IsPerfectTwist.normalisedDet_eq (h : IsPerfectTwist L) (V : FDComod.{u, u} k H) :
    haveI := h.isQuasicoherent_dual_trivialDet V
    normalisedDet V L = (detCohomologyModule V L).tensor
      (StackModule.const _ (Scheme.Modules.dual (trivialDet C V L))) := by
  have key (M : C.left.Modules) (_ : perfectTwist L = M)
      (_ : (Scheme.Modules.dual (trivialDet C V M)).IsQuasicoherent) :
      normalisedDet V L = (detCohomologyModule V L).tensor
        (StackModule.const _ (Scheme.Modules.dual (trivialDet C V M))) := by
    subst M
    rfl
  exact key L h.perfectTwist_eq _

/-- A vector bundle on a smooth projective curve is a perfect twist. -/
theorem isPerfectTwist_curve [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom]
    (hL : L.IsVectorBundle) : IsPerfectTwist L :=
  ⟨hL, .inl ⟨‹_›, ‹_›⟩⟩

/-- A vector bundle on a point is a perfect twist. -/
theorem isPerfectTwist_point {L : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.Modules}
    (hL : L.IsVectorBundle) : IsPerfectTwist L :=
  ⟨hL, .inr (inferInstanceAs (IsIso (𝟙 _)))⟩

end ClassicalLanglands.Bun
