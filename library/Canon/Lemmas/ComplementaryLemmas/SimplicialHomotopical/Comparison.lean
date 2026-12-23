import Canon.Lemmas.ComplementaryLemmas.SimplicialHomotopical.Retract

/-!
# Comparing diagrams through their mapping spaces

Diagrams in a category enriched over simplicial sets are isomorphic when the diagrams of mapping
spaces into them are.

## Main results

* `ComplementaryLemmas.exists_iso_of_enrichedHom`: the isomorphism of diagrams.
-/

open CategoryTheory MonoidalCategory HomotopicalAlgebra Opposite

universe u v w u' v'

namespace ComplementaryLemmas

variable {M : Type u} [Category.{v} M] [MonoidalLeftAction SSet.{w} M] (C : ClosedModule SSet.{w} M)
  {J : Type u'} [Category.{v'} J] {A B : J ⥤ M}

/-- Natural maps between the mapping spaces into two objects come from one map of the objects. -/
theorem exists_homPoint_comp {x y : M}
    (θ : ∀ m : M, (C.enrichedHom.obj (op m)).obj x ⟶ (C.enrichedHom.obj (op m)).obj y)
    (natural : ∀ {m m' : M} (g : m ⟶ m'),
      (C.enrichedHom.map g.op).app x ≫ θ m = θ m' ≫ (C.enrichedHom.map g.op).app y) :
    ∃ e : x ⟶ y, ∀ {m : M} (g : m ⟶ x), homPoint C g ≫ θ m = homPoint C (g ≫ e) := by
  obtain ⟨e, he⟩ := (homPoint_bijective C).2 (homPoint C (𝟙 x) ≫ θ x)
  refine ⟨e, fun {m} g => ?_⟩
  rw [← homPoint_comp_map_op, he, Category.assoc, ← natural, ← Category.assoc,
    homPoint_comp_map_op, Category.comp_id]

/-- Diagrams with isomorphic diagrams of mapping spaces into them are isomorphic. -/
theorem exists_iso_of_enrichedHom
    (θ : ∀ m : M, A ⋙ C.enrichedHom.obj (op m) ≅ B ⋙ C.enrichedHom.obj (op m))
    (natural : ∀ {m m' : M} (g : m ⟶ m') (j : J), (C.enrichedHom.map g.op).app (A.obj j) ≫
      (θ m).hom.app j = (θ m').hom.app j ≫ (C.enrichedHom.map g.op).app (B.obj j)) :
    ∃ e : A ≅ B, ∀ {m : M} {j : J} (g : m ⟶ A.obj j),
      homPoint C g ≫ (θ m).hom.app j = homPoint C (g ≫ e.hom.app j) := by
  have h₁ (j : J) := exists_homPoint_comp C (fun m => (θ m).hom.app j) fun g => natural g j
  have h₂ (j : J) := exists_homPoint_comp C (fun m => (θ m).inv.app j) fun {m m'} g => by
    rw [← cancel_mono ((θ m).hom.app j), Category.assoc, Category.assoc, natural]
    simp
  choose e he using h₁
  choose e' he' using h₂
  refine ⟨NatIso.ofComponents (fun j => ⟨e j, e' j, ?_, ?_⟩) ?_, fun g => he _ g⟩
  · apply (homPoint_bijective C).1
    rw [← he', ← Category.id_comp (e j), ← he, Category.assoc]
    simp
  · apply (homPoint_bijective C).1
    rw [← he, ← Category.id_comp (e' j), ← he', Category.assoc]
    simp
  · intro i j f
    apply (homPoint_bijective C).1
    have h := (θ (A.obj i)).hom.naturality f
    change homPoint C (A.map f ≫ e j) = homPoint C (e i ≫ B.map f)
    rw [← he, ← Category.id_comp (A.map f), ← homPoint_comp_map, Category.assoc]
    refine (congrArg (homPoint C (𝟙 _) ≫ ·) h).trans ?_
    rw [← Category.assoc, he, Category.id_comp]
    exact homPoint_comp_map C _ _

end ComplementaryLemmas
