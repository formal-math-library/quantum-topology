/-
Exact triangles in the derived category of a p-DG algebra.
-/
import Canon.Algebra.PDG.Suspension

/-!
# Exact triangles of p-DG modules

The standard triangle of `u : M → N` is `M → N → cone u → M[1]`, and an exact triangle is a
sextuple isomorphic to the image of a standard one.

## Main definitions

* `PDG.IsExactTriple f g h`: exactness of `X → Y → Z → X[1]`.
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}
  [Fact p.Prime] [CharP k p]

namespace Mod

variable {M N : Mod A}

/-- The inclusion of the target into a cone. -/
def coneIncl (u : M ⟶ N) : N ⟶ cone u where
  toLinearMap := LinearMap.inl A.carrier N.carrier (Fin (p - 1) → M.carrier)
  map_mem _ _ hn := Submodule.mem_prod.2 ⟨hn, zero_mem _⟩
  map_d n := by
    change (N.d n, (0 : Fin (p - 1) → M.carrier)) = coneDiag M N (n, 0) + coneStep u (n, 0)
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [coneDiag, coneStep]
    · simp [coneDiag, coneStep]

/-- The projection of a cone to the suspension of the source, forgetting the target. -/
def coneProj (u : M ⟶ N) : cone u ⟶ suspension M where
  toLinearMap := (0 : N.carrier →ₗ[A.carrier] (zero A).carrier).prodMap LinearMap.id
  map_mem _ _ hx := Submodule.mem_prod.2 ⟨zero_mem _, (Submodule.mem_prod.1 hx).2⟩
  map_d _ := Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl

end Mod

/-- The image in the derived category of a morphism of p-DG modules. -/
def toDerivedMap {M N : Mod A} (f : M ⟶ N) : toDerived M ⟶ toDerived N :=
  (derivedQ A).map ((toHomotopy A).map f)

/-- The suspension in the derived category of a p-DG module is the image of its suspension. -/
def DerivedCategory.suspensionIso (M : Mod A) :
    (DerivedCategory.suspension A).obj (toDerived M) ≅ toDerived (Mod.suspension M) :=
  Iso.refl _

/-- The sextuple `X → Y → Z → X[1]` of the derived category is an exact triangle: it is
isomorphic, by isomorphisms that commute with the three maps, to the image of a standard triangle
`M → N → cone u → M[1]`. A quasi-isomorphism of `A`-modules has an inverse only up to homotopy
of the underlying p-complexes, so it need not be invertible in the homotopy category.

See more: khovanov-qi-approach-categorification-some p.17
See more: khovanov-qi-approach-categorification-some p.15
Convention: standard triangles suffice, others having isomorphic images; `k` is any commutative ring of characteristic `p`, the source's being a field; quasi-isomorphisms are `IsQuasiIso`: module maps with a merely `k`-linear homotopy inverse on p-complexes, not those inverting cohomology (equal over a field). -/
def IsExactTriple {X Y Z : DerivedCategory A} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ (DerivedCategory.suspension A).obj X) : Prop :=
  ∃ (M N : Mod A) (u : M ⟶ N) (a : X ≅ toDerived M) (b : Y ≅ toDerived N)
    (c : Z ≅ toDerived (Mod.cone u)),
    f ≫ b.hom = a.hom ≫ toDerivedMap u ∧
      g ≫ c.hom = b.hom ≫ toDerivedMap (Mod.coneIncl u) ∧
        h ≫ (DerivedCategory.suspension A).map a.hom ≫ (DerivedCategory.suspensionIso M).hom =
          c.hom ≫ toDerivedMap (Mod.coneProj u)

end PDG
