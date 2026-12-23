/-
Cyclic permutations for a relation read from classes of higher arrows.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowTranspose

/-!
# A relation read from classes of higher arrows under cyclic permutation

Let a functor from the homotopy category of a complete 2-fold Segal space be full, and let a
relation of parallel morphisms of its target, kept by simultaneous conjugation, hold between the
images of two loops exactly when there are two different classes of higher arrows between them.
Then the relation to the identity is symmetric at an endomorphism as soon as these classes go both
ways there, and is kept by cyclic permutation of a composite of two morphisms as soon as these
classes are.

## Main results

* `FusionFieldTheory.Extension.relation_swap_id_iff`: the symmetry at an endomorphism.
* `FusionFieldTheory.Extension.relation_comp_id_iff_of_cyclic`: the cyclic permutation.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

namespace FusionFieldTheory.Extension

universe u v u'

variable {X : NUpleSimplicialSpace.{u} 2} (hX : IsCompleteNFoldSegal X)
  {H : Type u'} [Category.{v} H] (Ψ : hoCat X ⥤ H) [Ψ.Full]
  (rel : ∀ {f g : H}, (f ⟶ g) → (f ⟶ g) → Prop)
  (hiso : ∀ {f g f' g' : H} (i : f ≅ f') (j : g ≅ g') (p q : f ⟶ g),
    rel (i.inv ≫ p ≫ j.hom) (i.inv ≫ q ≫ j.hom) ↔ rel p q)
  {x y : X.Obj}
  (hrel : ∀ p q : (X.homSpace x x).Obj,
    rel (Ψ.map (hoCat.homMk p)) (Ψ.map (hoCat.homMk q)) ↔
      Nontrivial (hoCat.mk p ⟶ hoCat.mk q))
  (hrel' : ∀ p q : (X.homSpace y y).Obj,
    rel (Ψ.map (hoCat.homMk p)) (Ψ.map (hoCat.homMk q)) ↔
      Nontrivial (hoCat.mk p ⟶ hoCat.mk q))
  {F G : H} (i : Ψ.obj (hoCat.mk x) ≅ F) (j : Ψ.obj (hoCat.mk y) ≅ G)

include hX in
/-- A morphism between images is, after the comparisons, the image of the class of an arrow. -/
theorem exists_map_homMk_eq (u : F ⟶ G) :
    ∃ d : (X.homSpace x y).Obj, i.inv ≫ Ψ.map (hoCat.homMk d) ≫ j.hom = u := by
  obtain ⟨φ, hφ⟩ := Ψ.map_surjective (i.hom ≫ u ≫ j.inv)
  obtain ⟨d, rfl⟩ := exists_homMk_eq hX φ
  exact ⟨d, by simp [hφ]⟩

include hX hiso hrel i in
/-- **Symmetry at an endomorphism.** -/
theorem relation_swap_id_iff
    (hswap : ∀ c : (X.homSpace x x).Obj, Nontrivial (hoCat.mk c ⟶ hoCat.mk (X.idHom x)) ↔
      Nontrivial (hoCat.mk (X.idHom x) ⟶ hoCat.mk c)) (w : F ⟶ F) :
    rel (𝟙 F) w ↔ rel w (𝟙 F) := by
  obtain ⟨c, rfl⟩ := exists_map_homMk_eq hX Ψ i i w
  have h₁ : i.inv ≫ Ψ.map (hoCat.homMk (X.idHom x)) ≫ i.hom = 𝟙 F := by
    rw [hoCat.homMk_idHom, CategoryTheory.Functor.map_id, Category.id_comp, i.inv_hom_id]
  rw [← h₁, hiso, hiso, hrel, hrel]
  exact (hswap c).symm

include hX hiso hrel hrel' i j in
/-- **Cyclic permutation** from that of the classes of higher arrows. -/
theorem relation_comp_id_iff_of_cyclic
    (hcyc : ∀ (d : (X.homSpace x y).Obj) (q : (X.homSpace y x).Obj) (c : (X.homSpace x x).Obj)
      (c' : (X.homSpace y y).Obj), hoCat.homMk c = hoCat.homMk d ≫ hoCat.homMk q →
      hoCat.homMk c' = hoCat.homMk q ≫ hoCat.homMk d →
      (Nontrivial (hoCat.mk c ⟶ hoCat.mk (X.idHom x)) ↔
        Nontrivial (hoCat.mk c' ⟶ hoCat.mk (X.idHom y))))
    (u : F ⟶ G) (v : G ⟶ F) : rel (u ≫ v) (𝟙 F) ↔ rel (v ≫ u) (𝟙 G) := by
  obtain ⟨d, rfl⟩ := exists_map_homMk_eq hX Ψ i j u
  obtain ⟨q, rfl⟩ := exists_map_homMk_eq hX Ψ j i v
  obtain ⟨c, hc⟩ := exists_homMk_eq hX (hoCat.homMk d ≫ hoCat.homMk q)
  obtain ⟨c', hc'⟩ := exists_homMk_eq hX (hoCat.homMk q ≫ hoCat.homMk d)
  have key : ∀ {z : X.Obj} {K : H} (_ : ∀ p q : (X.homSpace z z).Obj,
        rel (Ψ.map (hoCat.homMk p)) (Ψ.map (hoCat.homMk q)) ↔
          Nontrivial (hoCat.mk p ⟶ hoCat.mk q))
      (k : Ψ.obj (hoCat.mk z) ≅ K) (a : (X.homSpace z z).Obj),
      rel (k.inv ≫ Ψ.map (hoCat.homMk a) ≫ k.hom) (𝟙 K) ↔
        Nontrivial (hoCat.mk a ⟶ hoCat.mk (X.idHom z)) := by
    intro z K hz k a
    rw [show 𝟙 K = k.inv ≫ Ψ.map (hoCat.homMk (X.idHom z)) ≫ k.hom by
      rw [hoCat.homMk_idHom, CategoryTheory.Functor.map_id, Category.id_comp, k.inv_hom_id],
      hiso, hz]
  rw [show (i.inv ≫ Ψ.map (hoCat.homMk d) ≫ j.hom) ≫ (j.inv ≫ Ψ.map (hoCat.homMk q) ≫ i.hom) =
      i.inv ≫ Ψ.map (hoCat.homMk c) ≫ i.hom by simp [hc],
    show (j.inv ≫ Ψ.map (hoCat.homMk q) ≫ i.hom) ≫ (i.inv ≫ Ψ.map (hoCat.homMk d) ≫ j.hom) =
      j.inv ≫ Ψ.map (hoCat.homMk c') ≫ j.hom by simp [hc'], key hrel, key hrel']
  exact hcyc d q c c' hc hc'

end FusionFieldTheory.Extension
