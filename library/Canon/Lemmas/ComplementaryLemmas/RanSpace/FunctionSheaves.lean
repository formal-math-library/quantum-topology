import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.FintypeCat

/-!
# Functions on finite sets as a sheaf theory

For a commutative ring `k` and finite sets `S`, `Y` take `Shv(S × Y)` to be the `k`-valued functions
on `S × Y`. They push forward along maps `S → S'` by summation over the fibres, pull back along maps
of either factor by composition, and multiply pointwise; the projection formula holds.
-/

open CategoryTheory MonoidalCategory Limits Opposite

namespace ComplementaryLemmas.FunctionSheaves

variable (k : Type) [CommRing k]

/-- Pushforward of functions along `g : S → S'` in the first variable: the sum over the fibres,
`(g_* F)(s', y) = ∑_{g s = s'} F(s, y)`. -/
noncomputable def push {S S' : FintypeCat.{0}} (g : S ⟶ S') (Y : FintypeCat.{0}) :
    (S × Y → k) →ₗ[k] (S' × Y → k) where
  toFun F p := ∑ᶠ s ∈ g ⁻¹' {p.1}, F (s, p.2)
  map_add' _ _ := funext fun _ => finsum_mem_add_distrib (Set.toFinite _)
  map_smul' c _ := funext fun _ => (mul_finsum_mem' _ c (Set.toFinite _)).symm

/-- The defining formula of the pushforward. -/
lemma push_apply {S S' : FintypeCat.{0}} (g : S ⟶ S') {Y : FintypeCat.{0}} (F : S × Y → k)
    (p : S' × Y) : push k g Y F p = ∑ᶠ s ∈ g ⁻¹' {p.1}, F (s, p.2) :=
  rfl

/-- Pushing forward along the identity changes nothing. -/
lemma push_id (S Y : FintypeCat.{0}) : push k (𝟙 S) Y = LinearMap.id := by
  ext F : 1
  funext p
  exact finsum_mem_singleton

/-- Pushing forward along a composite is pushing forward twice. -/
lemma push_comp {S S' S'' : FintypeCat.{0}} (g : S ⟶ S') (h : S' ⟶ S'') (Y : FintypeCat.{0}) :
    push k (g ≫ h) Y = push k h Y ∘ₗ push k g Y := by
  ext F : 1
  funext p
  have hu : (g ≫ h) ⁻¹' {p.1} = ⋃ s' ∈ h ⁻¹' {p.1}, g ⁻¹' {s'} := by
    ext s
    simp
  rw [push_apply, hu, finsum_mem_biUnion _ (Set.toFinite _) fun _ _ => Set.toFinite _]
  · rfl
  · exact fun a _ b _ hab => Set.disjoint_left.2 fun s ha hb => hab (ha.symm.trans hb)

/-- Functions on products of two finite sets: covariant in the first set by summation over the
fibres, contravariant in the second by composition. -/
noncomputable def shv : FintypeCat.{0} ⥤ FintypeCat.{0}ᵒᵖ ⥤ ModuleCat.{0} k where
  obj S :=
    { obj Y := ModuleCat.of k (S × Y.unop → k)
      map h := ModuleCat.ofHom (LinearMap.funLeft k k (Prod.map id h.unop)) }
  map g := { app Y := ModuleCat.ofHom (push k g Y.unop) }
  map_id S := by
    ext Y : 2
    exact congrArg ModuleCat.ofHom (push_id k S Y.unop)
  map_comp g h := by
    ext Y : 2
    exact congrArg ModuleCat.ofHom (push_comp k g h Y.unop)

/-- Pullback `g^!` of functions along `g : S → S'` in the first variable, by composition. -/
def upperShriek {S S' : FintypeCat.{0}} (g : S ⟶ S') (Y : FintypeCat.{0}) :
    ((shv k).obj S').obj (op Y) ⟶ ((shv k).obj S).obj (op Y) :=
  ModuleCat.ofHom (LinearMap.funLeft k k (Prod.map g id))

/-- Pulling back along the identity changes nothing. -/
lemma upperShriek_id (S Y : FintypeCat.{0}) : upperShriek k (𝟙 S) Y = 𝟙 _ :=
  rfl

/-- Pulling back along a composite is pulling back twice. -/
lemma upperShriek_comp {S S' S'' : FintypeCat.{0}} (g : S ⟶ S') (h : S' ⟶ S'')
    (Y : FintypeCat.{0}) :
    upperShriek k (g ≫ h) Y = upperShriek k h Y ≫ upperShriek k g Y :=
  rfl

/-- Pullbacks in the two variables commute. -/
lemma upperShriek_natural {S S' : FintypeCat.{0}} (g : S ⟶ S') {Y Y' : FintypeCat.{0}}
    (h : Y ⟶ Y') :
    ((shv k).obj S').map h.op ≫ upperShriek k g Y =
      upperShriek k g Y' ≫ ((shv k).obj S).map h.op :=
  rfl

/-- The product `⊗^!`: pointwise multiplication of functions. -/
noncomputable def tensorShriek (S Y : FintypeCat.{0}) :
    ((shv k).obj S).obj (op Y) ⊗ ((shv k).obj S).obj (op Y) ⟶ ((shv k).obj S).obj (op Y) :=
  ModuleCat.ofHom (LinearMap.mul' k (S × Y → k))

/-- Multiplication commutes with pullback in the second variable. -/
lemma tensorShriek_natural (S : FintypeCat.{0}) {Y Y' : FintypeCat.{0}} (h : Y ⟶ Y') :
    (((shv k).obj S).map h.op ⊗ₘ ((shv k).obj S).map h.op) ≫ tensorShriek k S Y =
      tensorShriek k S Y' ≫ ((shv k).obj S).map h.op :=
  ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl

/-- Multiplication commutes with pullback in the first variable. -/
lemma tensorShriek_upperShriek {S S' : FintypeCat.{0}} (g : S ⟶ S') (Y : FintypeCat.{0}) :
    (upperShriek k g Y ⊗ₘ upperShriek k g Y) ≫ tensorShriek k S Y =
      tensorShriek k S' Y ≫ upperShriek k g Y :=
  ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl

/-- The projection formula `g_* (g^! F ⊗^! G) = F ⊗^! g_* G`. -/
lemma tensorShriek_proj {S S' : FintypeCat.{0}} (g : S ⟶ S') (Y : FintypeCat.{0}) :
    upperShriek k g Y ▷ _ ≫ tensorShriek k S Y ≫ ((shv k).map g).app (op Y) =
      _ ◁ ((shv k).map g).app (op Y) ≫ tensorShriek k S' Y := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun F G => funext fun p => ?_
  change ∑ᶠ s ∈ g ⁻¹' {p.1}, F (g s, p.2) * G (s, p.2) =
    F p * ∑ᶠ s ∈ g ⁻¹' {p.1}, G (s, p.2)
  rw [mul_finsum_mem' _ _ (Set.toFinite _)]
  exact finsum_mem_congr rfl fun s hs => by rw [show g s = p.1 from hs]

end ComplementaryLemmas.FunctionSheaves
