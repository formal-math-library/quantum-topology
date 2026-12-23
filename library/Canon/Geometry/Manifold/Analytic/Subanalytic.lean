import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.LocalPredicate


universe u

open scoped Manifold Topology ContDiff
open TopologicalSpace CategoryTheory Opposite Set

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

def IsProperAnalyticImageIn (W S : Set M) : Prop :=
  ∃ (F G N : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
    (_ : TopologicalSpace G) (J : ModelWithCorners ℝ F G) (_ : J.Boundaryless)
    (_ : TopologicalSpace N) (_ : T2Space N) (_ : ChartedSpace G N) (_ : IsManifold J ω N)
    (f : N → M) (hf : ∀ n, f n ∈ W),
      ContMDiff J I ω f ∧ IsProperMap (W.codRestrict f hf) ∧ range f = S

def IsSubanalyticAt (Z : Set M) (p : M) : Prop :=
  ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ (r : ℕ) (A B : Fin r → Set M),
    (∀ j, IsProperAnalyticImageIn I W (A j)) ∧ (∀ j, IsProperAnalyticImageIn I W (B j)) ∧
      Z ∩ W = ⋃ j, A j \ B j

def IsSubanalytic (Z : Set M) : Prop :=
  ∀ p : M, IsSubanalyticAt I Z p

variable [IsManifold I 1 M]

variable (M) in
def orientationSign (x y : M) : ℤ :=
  (SignType.sign (tangentCoordChange I y x y).det : ℤ)

variable (R : Type u) [Ring R]

def orientationLocalPredicate : TopCat.LocalPredicate (fun _ : TopCat.of M => R) where
  pred {U} s := ∀ x : U, ∀ᶠ y in 𝓝 (x : M), ∀ hy : y ∈ U,
    s ⟨y, hy⟩ = orientationSign I M x y • s x
  res {_ _} i s hs x := (hs ⟨x.1, leOfHom i x.2⟩).mono fun _ h hy => h (leOfHom i hy)
  locality {_} s hs x := by
    obtain ⟨V, hxV, i, hV⟩ := hs x
    filter_upwards [hV ⟨x, hxV⟩, V.isOpen.mem_nhds hxV] with y h hyV _
    exact h hyV

def orientationSections (U : Opens M) : Submodule R ((x : U) → R) where
  carrier := {s | (orientationLocalPredicate I R).pred s}
  add_mem' := by
    intro s t hs ht x
    filter_upwards [hs x, ht x] with y h₁ h₂ hy
    rw [Pi.add_apply, Pi.add_apply, h₁ hy, h₂ hy, smul_add]
  zero_mem' := by
    intro x
    exact Filter.Eventually.of_forall fun _ _ => by simp only [Pi.zero_apply, smul_zero]
  smul_mem' := by
    intro c s hs x
    filter_upwards [hs x] with y h hy
    rw [Pi.smul_apply, Pi.smul_apply, h hy, smul_comm]

def orientationPresheaf : (TopCat.of M).Presheaf (ModuleCat.{u} R) where
  obj U := ModuleCat.of R (orientationSections I R U.unop)
  map i := ModuleCat.ofHom
    { toFun := fun s => ⟨fun x => s.1 ⟨x.1, leOfHom i.unop x.2⟩,
        (orientationLocalPredicate I R).res i.unop s.1 s.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (M) in
def orientationSheaf : (TopCat.of M).Sheaf (ModuleCat.{u} R) where
  obj := orientationPresheaf I R
  property := by
    rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _
      (CategoryTheory.forget (ModuleCat.{u} R))]
    exact (TopCat.subsheafToTypes (orientationLocalPredicate (M := M) I R)).property

namespace TopCat.Sheaf

variable {k : Type u} [Field k]

def IsWeaklyRConstructible (F : (TopCat.of M).Sheaf (ModuleCat.{u} k)) : Prop :=
  ∃ (J : Type u) (S : J → Set M), LocallyFinite S ∧ (∀ j, IsSubanalytic I (S j)) ∧
    ⋃ j, S j = univ ∧ ∀ j, ((pullback (ModuleCat.{u} k)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (S j) ⟶ TopCat.of M)).obj
        F).IsLocallyConstant

def IsRConstructible (F : (TopCat.of M).Sheaf (ModuleCat.{u} k)) : Prop :=
  F.IsWeaklyRConstructible I ∧ ∀ x : M, FiniteDimensional k (F.presheaf.stalk x)

end TopCat.Sheaf
