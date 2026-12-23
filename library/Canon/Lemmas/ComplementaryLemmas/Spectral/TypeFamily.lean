import Canon.AlgebraicTopology.Quasicategory.Coalgebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Finite families of types

The opposite of the category of types is symmetric monoidal with the product of types, which is its
coproduct. Finite families of types present it over the finite pointed sets. A commutative monoid
gives a functor from the finite pointed sets to the families.

## Main definitions

* `ComplementaryLemmas.TypeFamily`
* `ComplementaryLemmas.TypeFamily.monoid`
-/

noncomputable section

open CategoryTheory Opposite

namespace ComplementaryLemmas

/-- A finite family of types. -/
structure TypeFamily where
  /-- The number of members. -/
  n : ℕ
  /-- The members. -/
  ty : Fin n → Type

namespace TypeFamily

/-- A map from the family `A` to the family `B` over a based map `base : ⟨B.n⟩ → ⟨A.n⟩`: for every
`i` a function on the product of the `B j` with `base j = i`, with values in `A i`. -/
structure Hom (A B : TypeFamily) where
  /-- The based map. -/
  base : (show FinBasedSet.Skel from B.n) ⟶ (show FinBasedSet.Skel from A.n)
  /-- The functions. -/
  fn (i : Fin A.n) (z : ∀ j : Fin B.n, base.hom.hom.toFun (some j) = some i → B.ty j) : A.ty i

theorem Hom.ext' {A B : TypeFamily} {f g : Hom A B} (h : f.base = g.base)
    (h' : ∀ i z, f.fn i z = g.fn i fun j hj => z j (h ▸ hj)) : f = g := by
  obtain ⟨b, f⟩ := f
  obtain ⟨b', g⟩ := g
  obtain rfl : b = b' := h
  exact congrArg (Hom.mk b) (funext fun i => funext fun z => h' i z)

theorem Hom.congr_fn {A B : TypeFamily} {f g : Hom A B} (h : f = g) (i : Fin A.n)
    (z : ∀ j : Fin B.n, f.base.hom.hom.toFun (some j) = some i → B.ty j) :
    f.fn i z = g.fn i fun j hj => z j (h ▸ hj) := by
  subst h
  rfl

instance : Category TypeFamily where
  Hom := Hom
  id A := ⟨𝟙 _, fun i z => z i rfl⟩
  comp f g := ⟨g.base ≫ f.base, fun i z => f.fn i fun j hj => g.fn j fun k hk =>
    z k ((congrArg f.base.hom.hom.toFun hk).trans hj)⟩

/-- The presentation of the opposite of the category of types, with its coproduct, over the finite
pointed sets. -/
def proj : TypeFamily ⥤ FinBasedSet.Skelᵒᵖ where
  obj A := op A.n
  map f := f.base.op

/-- The presentation, in the universe of large categories. -/
def overFin : AsSmall.{1} TypeFamily ⥤ (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ :=
  AsSmall.down ⋙ proj ⋙ AsSmall.up.op

section Monoid

variable (M : Type) [CommMonoid M]

/-- The product of the members of a family over a fibre of a based map. -/
def fibreProd {m n : ℕ} (β : Option (Fin m) → Option (Fin n)) (i : Fin n)
    (z : ∀ j : Fin m, β (some j) = some i → M) : M :=
  ∏ j : {j : Fin m // β (some j) = some i}, z j.1 j.2

theorem isSome_of_comp {l m n : ℕ} {γ : Option (Fin l) → Option (Fin m)}
    {β : Option (Fin m) → Option (Fin n)} (hβ : β none = none) {i : Fin n} {k : Fin l}
    (h : β (γ (some k)) = some i) : (γ (some k)).isSome := by
  rw [Option.isSome_iff_ne_none]
  intro h'
  rw [h', hβ] at h
  exact Option.some_ne_none i h.symm

/-- The fibre of a composite is the sum of the fibres. -/
def fibreEquiv {l m n : ℕ} (γ : Option (Fin l) → Option (Fin m))
    (β : Option (Fin m) → Option (Fin n)) (hβ : β none = none) (i : Fin n) :
    {k : Fin l // β (γ (some k)) = some i} ≃
      Σ j : {j : Fin m // β (some j) = some i}, {k : Fin l // γ (some k) = some j.1} where
  toFun k := ⟨⟨(γ (some k.1)).get (isSome_of_comp hβ k.2), by rw [Option.some_get]; exact k.2⟩,
    ⟨k.1, (Option.some_get _).symm⟩⟩
  invFun p := ⟨p.2.1, by rw [p.2.2, p.1.2]⟩
  left_inv _ := rfl
  right_inv p := Sigma.subtype_ext (Subtype.ext (Option.some_injective _
    ((Option.some_get _).trans p.2.2))) rfl

theorem fibreProd_comp {l m n : ℕ} (γ : Option (Fin l) → Option (Fin m))
    (β : Option (Fin m) → Option (Fin n)) (hβ : β none = none) (i : Fin n)
    (z : ∀ k : Fin l, β (γ (some k)) = some i → M) :
    fibreProd M (β ∘ γ) i z = fibreProd M β i fun j hj => fibreProd M γ j fun k hk =>
      z k ((congrArg β hk).trans hj) :=
  (Fintype.prod_equiv (fibreEquiv γ β hβ i) _ _ fun _ => rfl).trans
    (Fintype.prod_sigma' fun (j : {j : Fin m // β (some j) = some i})
      (k : {k : Fin l // γ (some k) = some j.1}) => z k.1 ((congrArg β k.2).trans j.2))

/-- The commutative monoid `M` as a functor on finite pointed sets: `⟨n⟩ ↦ (M, …, M)`, with the
products over the fibres. -/
def monoid : FinBasedSet.Skelᵒᵖ ⥤ TypeFamily where
  obj n := ⟨n.unop, fun _ => M⟩
  map f := ⟨f.unop, fun i z => fibreProd M f.unop.hom.hom.toFun i z⟩
  map_id n := Hom.ext' rfl fun i _ =>
    Fintype.prod_eq_single (⟨i, rfl⟩ : {j : Fin n.unop // some j = some i}) fun j hj =>
      (hj (Subtype.ext (Option.some_injective _ j.2))).elim
  map_comp f _ := Hom.ext' rfl fun i z => fibreProd_comp M _ _ f.unop.hom.hom.map_point i z

end Monoid

end TypeFamily

end ComplementaryLemmas

end
