import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.DisjointUnion
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.UnitCounitStages

/-!
# Integrals along a finite disjoint union are sums

Let `q` be a Beck–Chevalley fibration with base-change data `D` and `f : x ⟶ y` an edge of the base
that is a finite disjoint union of copies of `y`: it has sections `i s`, the functors `i s^*` are
jointly faithful, and the pullback of two different sections has a trivial fibre. Then the integral
along `f` of a family `u : f^* c ⟶ f^* d` is the sum of its values `c ⟶ d` at the sections, for any
preadditive structure on the maps. In particular the integral of the identity is the number of
sections times the identity.

## Main results

* `ComplementaryLemmas.integral_eq_sum`, `ComplementaryLemmas.integral_mu_eq_sum`: the sum of the values.
* `ComplementaryLemmas.integral_mu_id`: the integral of the identity.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatSum (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] (D : BaseChangeData q) {x y : X _⦋0⦌}
  {f : Edge x y}

/-- For a section `i` of `f`, the isomorphism `i^* f^* ≅ id`. -/
noncomputable def sectionIso {i : Edge y x} (σ : Edge.CompStruct i f (.id y)) :
    (D.adj f).pull ≫ (D.adj i).pull ≅ 𝟙 _ :=
  (D.comp σ).symm ≪≫ D.pullId y

/-- The value `c ≅ i^* f^* c ⟶ i^* f^* d ≅ d` of a family `u : f^* c ⟶ f^* d` at a section `i` of
`f`. -/
noncomputable def valueAt {i : Edge y x} (σ : Edge.CompStruct i f (.id y)) {T : QCat.{u}}
    {c d : T ⟶ fiberQCat q y} (u : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) : c ⟶ d :=
  (ρ_ c).inv ≫ c ◁ (sectionIso D σ).inv ≫ (α_ _ _ _).inv ≫ u ▷ (D.adj i).pull ≫ (α_ _ _ _).hom ≫
    d ◁ (sectionIso D σ).hom ≫ (ρ_ d).hom

/-- The values of the identity are identities. -/
theorem valueAt_id {i : Edge y x} (σ : Edge.CompStruct i f (.id y)) {T : QCat.{u}}
    (c : T ⟶ fiberQCat q y) : valueAt D σ (𝟙 (c ≫ (D.adj f).pull)) = 𝟙 c :=
  value_id (sectionIso D σ) c

/-- If the pullback of `i` and `j` has a trivial fibre, then `j^* i_!` is zero. -/
theorem isZero_of_disjoint {T : QCat.{u}} [Preadditive (T ⟶ fiberQCat q y)] {i j : Edge y x}
    {o : X _⦋0⦌} {a b : Edge o y} {h : Edge o x} {τ₁ : Edge.CompStruct b j h}
    {τ₂ : Edge.CompStruct a i h} (hp : IsPullbackSquare τ₁ τ₂)
    (ho : ∀ e e' : T ⟶ fiberQCat q o, Subsingleton (e ⟶ e')) (e : T ⟶ fiberQCat q y) :
    Limits.IsZero (e ≫ (D.adj i).push ≫ (D.adj j).pull) := by
  let : @Preadditive (@Quiver.Hom QCat.{u} Bicategory.toCategoryStruct.toQuiver T (fiberQCat q y))
    (Bicategory.homCategory T (fiberQCat q y)) := ‹Preadditive (T ⟶ fiberQCat q y)›
  have := D.isIso_beckChevalley τ₁ τ₂ hp
  exact (isZero_comp_of_subsingleton (D.adj b).adj ho _).of_iso (whiskerLeftIso _ (asIso
    ((mateEquiv (D.adj i).adj (D.adj b).adj).symm ((D.comp τ₂).inv ≫ (D.comp τ₁).hom))).symm ≪≫
      (α_ _ _ _).symm)

/-- **The integral along a finite disjoint union is the sum of the values.** -/
theorem integral_eq_sum {ι : Type*} [Fintype ι] {i : ι → Edge y x}
    (σ : ∀ s, Edge.CompStruct (i s) f (.id y)) {T : QCat.{u}} [Preadditive (T ⟶ fiberQCat q y)]
    (hi : ∀ (e e' : T ⟶ fiberQCat q x) (α β : e ⟶ e'),
      (∀ s, α ▷ (D.adj (i s)).pull = β ▷ (D.adj (i s)).pull) → α = β)
    (h₀ : ∀ s t, s ≠ t → ∃ (o : X _⦋0⦌) (a b : Edge o y) (h : Edge o x)
      (τ₁ : Edge.CompStruct b (i t) h) (τ₂ : Edge.CompStruct a (i s) h), IsPullbackSquare τ₁ τ₂ ∧
        ∀ e e' : T ⟶ fiberQCat q o, Subsingleton (e ⟶ e'))
    {A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push}
    (hA : (D.adj f).adj.unit ≫ A.counit = 𝟙 _) {c d : T ⟶ fiberQCat q y}
    (u : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) :
    (D.adj f).integral A.unit u = ∑ s, valueAt D (σ s) u := by
  let : @Preadditive (@Quiver.Hom QCat.{u} Bicategory.toCategoryStruct.toQuiver T (fiberQCat q y))
    (Bicategory.homCategory T (fiberQCat q y)) := ‹Preadditive (T ⟶ fiberQCat q y)›
  refine integral_eq_sum_of_components (D.adj f).adj A (fun s => sectionIso D (σ s)) hA u
    (fun _ => hi _ _) fun s t hst => ?_
  obtain ⟨o, a, b, h, τ₁, τ₂, hp, ho⟩ := h₀ s t hst
  exact whiskerLeft_eq_zero_of_isZero (D.adj (i s)).adj (isZero_of_disjoint D hp ho _)

section Truncated

variable {D : BaseChange q} [Quasicategory X] {ι : Type*} [Fintype ι] {i : ι → Edge y x}
  (σ : ∀ s, Edge.CompStruct (i s) f (.id y)) {T : QCat.{u}} [Preadditive (T ⟶ fiberQCat q y)]
  (hi : ∀ (e e' : T ⟶ fiberQCat q x) (α β : e ⟶ e'),
    (∀ s, α ▷ (D.adj (i s)).pull = β ▷ (D.adj (i s)).pull) → α = β)
  (h₀ : ∀ s t, s ≠ t → ∃ (o : X _⦋0⦌) (a b : Edge o y) (h : Edge o x)
    (τ₁ : Edge.CompStruct b (i t) h) (τ₂ : Edge.CompStruct a (i s) h), IsPullbackSquare τ₁ τ₂ ∧
      ∀ e e' : T ⟶ fiberQCat q o, Subsingleton (e ⟶ e'))
  (hf : Nonempty (D.kernelPair (D.kernelPair f).diag).diag.InvStruct) (h : D.IsAmbidextrous f)
  {c d : T ⟶ fiberQCat q y}

include σ hi h₀ hf

/-- **The integral against `μ_f` along a finite disjoint union is the sum of the values.** -/
theorem integral_mu_eq_sum (u : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) :
    (D.adj f).integral (D.mu f h) u = ∑ s, valueAt D.toBaseChangeData (σ s) u := by
  obtain ⟨A, hA, hA'⟩ := exists_adjunction_retraction D.toBaseChangeData _ f hf
    (m := D.mu f h) (Option.some_get _).symm
  rw [← hA]
  exact integral_eq_sum D.toBaseChangeData σ hi h₀ hA' u

/-- **The integral of the identity along a finite disjoint union is the number of its parts.** -/
theorem integral_mu_id (c : T ⟶ fiberQCat q y) :
    (D.adj f).integral (D.mu f h) (𝟙 (c ≫ (D.adj f).pull)) = Fintype.card ι • 𝟙 c := by
  rw [integral_mu_eq_sum σ hi h₀ hf h, Finset.sum_congr rfl fun s _ => valueAt_id _ (σ s) c,
    Finset.sum_const, Finset.card_univ]

end Truncated

end ComplementaryLemmas
