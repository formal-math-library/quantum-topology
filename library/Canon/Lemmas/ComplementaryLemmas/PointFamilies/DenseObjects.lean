import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Fully faithful functors that agree on a dense family of objects

Let the maps between the objects of a preadditive category be the additive maps between their groups
of maps from the members of a family of objects. Two fully faithful additive functors to this
category that take a common value, up to isomorphism, at each member of the family are isomorphic.

## Main results

* `ComplementaryLemmas.PointFamilies.nonempty_iso_of_dense`
-/

open CategoryTheory

namespace ComplementaryLemmas.PointFamilies

variable {I T G : Type*} [Category* T] [Category* G] [Preadditive T] [Preadditive G]

/-- **Fully faithful functors that agree on a dense family of objects are isomorphic.** -/
theorem nonempty_iso_of_dense (δ : I → G)
    (hinj : ∀ {V V' : G} {f g : V ⟶ V'}, (∀ i (a : δ i ⟶ V), a ≫ f = a ≫ g) → f = g)
    (hsurj : ∀ {V V' : G} (α : ∀ i, (δ i ⟶ V) →+ (δ i ⟶ V')), ∃ f, ∀ i a, α i a = a ≫ f)
    (P Q : T ⥤ G) [P.Additive] [Q.Additive] [P.Full] [P.Faithful] [Q.Full] [Q.Faithful]
    (h : ∀ i, ∃ W, Nonempty (P.obj W ≅ δ i) ∧ Nonempty (Q.obj W ≅ δ i)) : Nonempty (P ≅ Q) := by
  choose W hp hq using h
  have key (P Q : T ⥤ G) [P.Additive] [Q.Additive] [P.Full] [P.Faithful]
      (p : ∀ i, P.obj (W i) ≅ δ i) (q : ∀ i, Q.obj (W i) ≅ δ i) (Y : T) :
      ∃ f : P.obj Y ⟶ Q.obj Y, ∀ i (a : W i ⟶ Y), ((p i).inv ≫ P.map a) ≫ f =
        (q i).inv ≫ Q.map a := by
    obtain ⟨f, hf⟩ := hsurj (V := P.obj Y) (V' := Q.obj Y) fun i =>
      { toFun a := (q i).inv ≫ Q.map (P.preimage ((p i).hom ≫ a))
        map_zero' := by
          rw [show P.preimage ((p i).hom ≫ (0 : δ i ⟶ P.obj Y)) = 0 from
            P.map_injective (by simp)]
          simp
        map_add' a b := by
          rw [show P.preimage ((p i).hom ≫ (a + b)) = P.preimage ((p i).hom ≫ a) +
            P.preimage ((p i).hom ≫ b) from P.map_injective (by simp)]
          simp }
    refine ⟨f, fun i a => (hf i _).symm.trans ?_⟩
    change (q i).inv ≫ Q.map (P.preimage ((p i).hom ≫ (p i).inv ≫ P.map a)) = _
    rw [Iso.hom_inv_id_assoc, P.preimage_map]
  have hmap (P : T ⥤ G) [P.Full] (p : ∀ i, P.obj (W i) ≅ δ i) {Y : T} {V : G}
      {f g : P.obj Y ⟶ V} (h : ∀ i (a : W i ⟶ Y), ((p i).inv ≫ P.map a) ≫ f =
        ((p i).inv ≫ P.map a) ≫ g) : f = g :=
    hinj fun i a => by simpa using h i (P.preimage ((p i).hom ≫ a))
  let p i := (hp i).some
  let q i := (hq i).some
  choose f hf using key P Q p q
  choose g hg using key Q P q p
  refine ⟨NatIso.ofComponents (fun Y => ⟨f Y, g Y, hmap P p fun i a => ?_, hmap Q q fun i a => ?_⟩)
    fun {Y Z} t => hmap P p fun i a => ?_⟩
  · rw [← Category.assoc _ (f Y), hf, hg, Category.comp_id]
  · rw [← Category.assoc _ (g Y), hg, hf, Category.comp_id]
  · have h := hf Z i (a ≫ t)
    rw [P.map_comp, Q.map_comp, ← Category.assoc, ← Category.assoc] at h
    rw [← Category.assoc _ (P.map t), h, ← Category.assoc _ (f Y), hf]

end ComplementaryLemmas.PointFamilies
