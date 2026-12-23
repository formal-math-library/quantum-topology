/-
Transport of readings of edges and triangles to given morphisms of families of categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reading.DiskFunctor

/-!
# Transport of readings

When the reading of a triangle is a given one, the functors of its edges are the given ones along
the equalities of the families, and two given triangles paste to a given one.

## Main definitions

* `FactorizationHomology.Bridge.totalCast`: the products of equal families.
* `FactorizationHomology.Bridge.castIso`: the functors of equal morphisms.

## Main results

* `FactorizationHomology.Bridge.tri_readPath_readComp`: a composite reading from two triangles.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

section Cast

variable {k : Type w} [CommRing k] {X X₀ Y Y₀ Z Z₀ : PrOp.Fam.{w} k}

/-- The products of equal families of categories. -/
def totalCast (hX : X = X₀) : X.total ⥤ X₀.total := by
  subst hX
  exact 𝟭 _

/-- The cast between the products of equal families is an equivalence. -/
theorem isEquivalence_totalCast (hX : X = X₀) : (totalCast hX).IsEquivalence := by
  subst hX
  exact (CategoryTheory.Equivalence.refl).isEquivalence_functor

/-- The functors of equal morphisms of families, along the equalities of the families. -/
def castIso {f : X ⟶ Y} {f₀ : X₀ ⟶ Y₀} (h : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩) (hX : X = X₀)
    (hY : Y = Y₀) : Hom.functor f ⋙ totalCast hY ≅ totalCast hX ⋙ Hom.functor f₀ :=
  eqToIso (by
    subst hX hY
    obtain rfl : f = f₀ := by simpa using h
    rfl)

/-- Two triangles equal to given ones, the first over the long side of the second with an
identity beside, paste to a given triangle. -/
theorem tri_paste {f : X ⟶ Y} {g : Y ⟶ Z} {h e : X ⟶ Z} {i : Z ⟶ Z} (hi : i = 𝟙 Z)
    {a : h ⟶ f ≫ g} {p : e ⟶ h} {p' : e ⟶ h ≫ i} (hhi : h = h ≫ i) (hp : p' = p ≫ eqToHom hhi)
    {f₀ : X₀ ⟶ Y₀} {g₀ : Y₀ ⟶ Z₀} {h₀ e₀ : X₀ ⟶ Z₀} {a₀ : h₀ ⟶ f₀ ≫ g₀} {p₀ : e₀ ⟶ h₀}
    (hS : (⟨X, Y, Z, f, g, h, a⟩ : Tri k) = ⟨X₀, Y₀, Z₀, f₀, g₀, h₀, a₀⟩)
    (hT : (⟨X, Z, Z, h, i, e, p'⟩ : Tri k) =
      ⟨X₀, Z₀, Z₀, h₀, 𝟙 Z₀, e₀, p₀ ≫ eqToHom (Category.comp_id h₀).symm⟩) :
    (⟨X, Y, Z, f, g, e, p ≫ a⟩ : Tri k) = ⟨X₀, Y₀, Z₀, f₀, g₀, e₀, p₀ ≫ a₀⟩ := by
  obtain rfl : X = X₀ := congrArg Tri.pt₀ hS
  obtain rfl : Y = Y₀ := congrArg Tri.pt₁ hS
  obtain rfl : Z = Z₀ := congrArg Tri.pt₂ hS
  obtain ⟨rfl, rfl, rfl, ha⟩ : f = f₀ ∧ g = g₀ ∧ h = h₀ ∧ HEq a a₀ := by simpa using hS
  obtain ⟨-, rfl, hc⟩ : i = 𝟙 Z ∧ e = e₀ ∧
      HEq p' (p₀ ≫ eqToHom (Category.comp_id h).symm) := by simpa using hT
  subst hi
  obtain rfl := eq_of_heq ha
  obtain rfl : p = p₀ := (cancel_mono (eqToHom hhi)).1 (hp.symm.trans (eq_of_heq hc))
  rfl

end Cast

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'} {k : Type w} [CommRing k]
  (D : CellMap k (P.sub : SSet.{w + 2})) {X Y Z : {X : C' // P.mem X}}

/-- The reading of a path followed by a comparison, from the readings of the triangle of the
composite and of the triangle of the path over an identity. -/
theorem tri_readPath_readComp {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {h e : X.1 ⟶ Z.1} (w₁ : f ≫ g = h)
    (γ : Path e h) {i : Z.1 ⟶ Z.1} (hi : i = 𝟙 _) (γ' : Path e (h ≫ i))
    (hγ : ∀ t, γ' t = γ t) {X₀ Y₀ Z₀ : PrOp.Fam.{w} k} {f₀ : X₀ ⟶ Y₀} {g₀ : Y₀ ⟶ Z₀}
    {h₀ e₀ : X₀ ⟶ Z₀} {a₀ : h₀ ⟶ f₀ ≫ g₀} {p₀ : e₀ ⟶ h₀}
    (hS : D.tri (partTriangle f g ((Path.refl h).cast rfl w₁)) =
      ⟨X₀, Y₀, Z₀, f₀, g₀, h₀, a₀⟩)
    (hT : D.tri (partTriangle h i γ') =
      ⟨X₀, Z₀, Z₀, h₀, 𝟙 Z₀, e₀, p₀ ≫ eqToHom (Category.comp_id h₀).symm⟩) :
    (⟨readObj D X, readObj D Y, readObj D Z, readHom D f, readHom D g, readHom D e,
      readPath D γ ≫ readComp D f g h w₁⟩ : Tri k) = ⟨X₀, Y₀, Z₀, f₀, g₀, e₀, p₀ ≫ a₀⟩ := by
  subst hi
  have hh : readHom D h = readHom D h ≫ readHom D (𝟙 Z.1) := (readHom_comp_id D h).symm
  refine tri_paste (readHom_id D) (a := readComp D f g h w₁) (p' := readCell D h (𝟙 Z.1) γ') hh
    ?_ hS hT
  have h₂ := readCell_eq D (Category.comp_id h) γ' γ
    ((show γ' = γ.cast rfl (Category.comp_id h) from Path.ext (funext hγ)) ▸ Path.Homotopic.refl _)
  have h₃ : readComp D h (𝟙 Z.1) h (Category.comp_id h) = eqToHom hh :=
    readCell_id_right D h _ (fun _ => (Category.comp_id h).symm) hh
  rw [h₂, h₃]

end FactorizationHomology.Bridge

end
