import Canon.AlgebraicTopology.Spectrum.Tate.Diagonal

/-!
# A group acting on a pointed set, with the projection to a point

Let a group `G` act on `n` places, with a fixed place `i`.  The elements of `G`, joined by unique
isomorphisms, and a final object form a category over the finite pointed sets: an element lies over
`⟨n⟩`, the isomorphisms act on the places, and the map from the neutral element to the final object
is the projection to the place `i`.

## Main definitions

* `ComplementaryLemmas.InducedTuple.Vertices`: the category.
* `ComplementaryLemmas.InducedTuple.toGroup`, `ComplementaryLemmas.InducedTuple.toPointed`: its functors to the
  classifying category and to the finite pointed sets.
-/

universe u

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.InducedTuple

/-- The elements of `G`, all isomorphic in one way, and a final object. -/
def Vertices (G : Type u) : Type u := Option G

/-- An object is smaller than another one unless it is the final one and the other is not. -/
instance (G : Type u) : Preorder (Vertices G) where
  le a b := a = none → b = none
  le_refl _ h := h
  le_trans _ _ _ h h' h'' := h' (h h'')

variable {G : Type u} [Group G] {n : ℕ} (ρ : G →* Equiv.Perm (Fin n)) (i : Fin n)

/-- The element of the group at a vertex. -/
def elt (a : Vertices G) : G := Option.getD a 1

/-- The vertices over the classifying space. -/
def toGroup : Vertices G ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {a b} _ := (elt b * (elt a)⁻¹ : G)
  map_id a := mul_inv_cancel (elt a)
  map_comp {a b c} _ _ := by
    change elt c * (elt a)⁻¹ = elt c * (elt b)⁻¹ * (elt b * (elt a)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left]

/-- The number of points over a vertex. -/
def size (n : ℕ) : Vertices G → ℕ
  | some _ => n
  | none => 1

/-- An element of the group acting on `n` points. -/
abbrev act (g : G) : FinPointed.of n ⟶ FinPointed.of n :=
  (FinPointed.permFunctor ρ).map (X := SingleObj.star G) (Y := SingleObj.star G) g

/-- The map of pointed sets below an arrow of the vertices. -/
def pointedMap : ∀ a b : Vertices G, a ≤ b →
    (FinPointed.of (size n a) ⟶ FinPointed.of (size n b))
  | some g, some h, _ => act ρ (h * g⁻¹)
  | some g, none, _ => FinPointed.proj n (ρ g i)
  | none, none, _ => 𝟙 _
  | none, some _, h => nomatch h rfl

theorem act_comp_proj (g h : G) :
    act ρ (h * g⁻¹) ≫ FinPointed.proj n (ρ h i) = FinPointed.proj n (ρ g i) :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some j =>
      change (if ρ (h * g⁻¹) j = ρ h i then some (0 : Fin 1) else none) =
        if (j : Fin n) = ρ g i then some 0 else none
      refine if_congr ?_ rfl rfl
      rw [map_mul, Equiv.Perm.mul_apply, (ρ h).injective.eq_iff, map_inv,
        Equiv.Perm.inv_eq_iff_eq]))

/-- The vertices over pointed sets: the group acts on `n` points, and the arrow from `g` to the
final object keeps the image of the point `i` under `g`. -/
def toPointed : Vertices G ⥤ FinPointed where
  obj a := FinPointed.of (size n a)
  map {a b} f := pointedMap ρ i a b (leOfHom f)
  map_id a := by
    match a with
    | some g =>
      change act ρ (g * g⁻¹) = 𝟙 _
      rw [mul_inv_cancel]
      exact (FinPointed.permFunctor ρ).map_id (SingleObj.star G)
    | none => rfl
  map_comp {a b c} f f' := by
    match a, b, c, f, f' with
    | some g, some h, some k, _, _ =>
      have h' : k * g⁻¹ = k * h⁻¹ * (h * g⁻¹) := by rw [mul_assoc, inv_mul_cancel_left]
      exact (congrArg (act ρ) h').trans ((FinPointed.permFunctor ρ).map_comp
        (X := SingleObj.star G) (Y := SingleObj.star G) (Z := SingleObj.star G) _ _)
    | some g, some h, none, _, _ => exact (act_comp_proj ρ i g h).symm
    | some _, none, none, _, _ => exact (Category.comp_id _).symm
    | none, none, none, _, _ => exact (Category.comp_id _).symm
    | none, some _, _, f, _ => exact nomatch leOfHom f rfl
    | _, none, some _, _, f => exact nomatch leOfHom f rfl

end ComplementaryLemmas.InducedTuple
