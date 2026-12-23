import Canon.CategoryTheory.Localization.Enriched.HomotopyCategory
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory Opposite HomotopicalAlgebra

namespace CategoryTheory.MonoidalCategory.ClosedModule

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] {K : Type u₂} [Category.{v₂} K]
  [MonoidalLeftAction V K] [ModelCategory K] (C : ClosedModule V K) {Ho : Type u₃}
  [Category.{v₃} Ho] (L : V ⥤ Ho)

/-- Not the library's main version. `L` inverts the derived precomposition
`f* : RHom(b, k) → RHom(a, k)`: for every cofibrant
replacement `f' : a' ⟶ b'` of `f : a ⟶ b` (a commutative square `p ≫ f = f' ≫ q` with `p`, `q`
weak equivalences and `a'`, `b'` cofibrant) and every fibrant replacement `r : k ⟶ k'`, the map
`hom(f', k') : hom(b', k') ⟶ hom(a', k')` becomes an isomorphism under `L`. -/
def InvertsDerivedPrecompOld {a b : K} (f : a ⟶ b) (k : K) : Prop :=
  ∀ ⦃a' b' : K⦄ (f' : a' ⟶ b') (p : a' ⟶ a) (q : b' ⟶ b), p ≫ f = f' ≫ q →
    IsCofibrant a' → IsCofibrant b' → WeakEquivalence p → WeakEquivalence q →
    ∀ ⦃k' : K⦄ (r : k ⟶ k'), IsFibrant k' → WeakEquivalence r →
      IsIso (L.map ((C.enrichedHom.map f'.op).app k'))

/-- Not the library's main version. An object `k` is `S`-local if for every map `f : a ⟶ b` in `S` the
derived map `f* : HoK(b, k) → HoK(a, k)` is a homotopy equivalence (an isomorphism of `Ho`). -/
def IsLocalObjectOld (S : MorphismProperty K) (k : K) : Prop :=
  ∀ ⦃a b : K⦄ (f : a ⟶ b), S f → C.InvertsDerivedPrecompOld L f k

/-- Not the library's main version. A map `g : x ⟶ y` is an `S`-equivalence if for every `S`-local object
`k` the derived map `g* : HoK(y, k) → HoK(x, k)` is a homotopy equivalence. -/
def IsLocalEquivalenceOld (S : MorphismProperty K) {x y : K} (g : x ⟶ y) : Prop :=
  ∀ k : K, C.IsLocalObjectOld L S k → C.InvertsDerivedPrecompOld L g k

/-- As it stood:
Every object is local with respect to the empty class of maps. -/
theorem isLocalObject_bot_old (k : K) : C.IsLocalObjectOld L ⊥ k := fun _ _ _ h => by cases h

/-- As it stood:
A fibrant `S`-local object `k` satisfies the classical condition: for `f : a ⟶ b` in `S`
between cofibrant objects, `hom(f, k) : hom(b, k) ⟶ hom(a, k)` is inverted by `L`. -/
theorem IsLocalObject.isIso_map_precomp_old {S : MorphismProperty K} {k : K}
    (hk : C.IsLocalObjectOld L S k) [IsFibrant k] {a b : K} (f : a ⟶ b) (hf : S f)
    [IsCofibrant a] [IsCofibrant b] : IsIso (L.map ((C.enrichedHom.map f.op).app k)) :=
  hk f hf f (𝟙 a) (𝟙 b) (by simp only [Category.id_comp, Category.comp_id]) inferInstance
    inferInstance inferInstance inferInstance (𝟙 k) inferInstance inferInstance

/-- As it stood:
Every map of `S` is an `S`-equivalence. -/
theorem isLocalEquivalence_of_mem_old {S : MorphismProperty K} {a b : K} (f : a ⟶ b) (hf : S f) :
    C.IsLocalEquivalenceOld L S f :=
  fun _ hk => hk f hf

/-- As it stood:
Enlarging `S` enlarges the class of `S`-equivalences. -/
theorem IsLocalEquivalence.mono_old {S T : MorphismProperty K} (hST : S ≤ T) {a b : K}
    {g : a ⟶ b} (hg : C.IsLocalEquivalenceOld L S g) : C.IsLocalEquivalenceOld L T g :=
  fun k hk => hg k (fun _ _ f hf => hk f ((MorphismProperty.le_def _).1 hST f hf))

end CategoryTheory.MonoidalCategory.ClosedModule
