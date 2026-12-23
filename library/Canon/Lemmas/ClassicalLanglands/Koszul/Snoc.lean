import Canon.Lemmas.ClassicalLanglands.Koszul.Iterated

/-!
# The last endomorphism of an iterated cone

The iterated cone of `n + 1` commuting endomorphisms is the cone of the endomorphism that the
last one induces on the iterated cone of the first `n`. This is the recursion along which the
iterated cone is compared with explicit Koszul complexes.

## Main results

* `CochainComplex.iteratedConeSnocIso`: the recursion.
* `CochainComplex.iteratedConeMap_snocIso`: its naturality.
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- An iterated cone with one more endomorphism is the cone of the map induced by the last. -/
def iteratedConeSnocIso : ∀ (n : ℕ) {L : CochainComplex C ℤ} (f : Fin (n + 1) → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i),
    iteratedCone (n + 1) L f h ≅
      mappingCone (iteratedConeMap n (fun i => f i.castSucc) (fun i => f i.castSucc)
        (fun _ _ => h _ _) (fun _ _ => h _ _) (f (Fin.last n)) fun _ => h _ _)
  | 0, _, _, _ => Iso.refl _
  | n + 1, _, f, h => iteratedConeSnocIso n (fun i => coneEndo (f 0) (f i.succ) (h _ _))
      fun _ _ => coneEndo_comm _ _ _ _ _ (h _ _)

/-- The recursion is natural in the complex. -/
theorem iteratedConeMap_snocIso : ∀ (n : ℕ) {L L' : CochainComplex C ℤ}
    (f : Fin (n + 1) → (L ⟶ L)) (f' : Fin (n + 1) → (L' ⟶ L'))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) (a : L ⟶ L')
    (ha : ∀ i, f i ≫ a = a ≫ f' i),
    iteratedConeMap (n + 1) f f' h h' a ha ≫ (iteratedConeSnocIso n f' h').hom =
      (iteratedConeSnocIso n f h).hom ≫ mappingCone.map _ _
        (iteratedConeMap n _ _ (fun _ _ => h _ _) (fun _ _ => h' _ _) a fun _ => ha _)
        (iteratedConeMap n _ _ (fun _ _ => h _ _) (fun _ _ => h' _ _) a fun _ => ha _)
        (by rw [← iteratedConeMap_comp, ← iteratedConeMap_comp]; simp only [ha (Fin.last n)])
  | 0, _, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1, _, _, f, f', h, h', a, ha => iteratedConeMap_snocIso n
      (fun i => coneEndo (f 0) (f i.succ) (h _ _)) (fun i => coneEndo (f' 0) (f' i.succ) (h' _ _))
      (fun _ _ => coneEndo_comm _ _ _ _ _ (h _ _)) (fun _ _ => coneEndo_comm _ _ _ _ _ (h' _ _))
      (mappingCone.map (f 0) (f' 0) a a (ha 0)) fun i => by
        simp only [coneEndo, ← mappingCone.map_comp, ha]

end CochainComplex

end
