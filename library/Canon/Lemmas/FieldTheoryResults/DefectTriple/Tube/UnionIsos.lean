/-
Morphisms of formal unions that rename their objects up to isomorphism.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FormalUnion

/-!
# Formal unions exhibited as disjoint unions by isomorphisms

Morphisms of formal unions into one, sending the objects bijectively to the objects of the target
by isomorphisms, exhibit it as the disjoint union of the sources.

## Main results

* `FieldTheoryResults.DefectTriple.FormalUnion.isDisjointUnion_of_bijective`
-/

open CategoryTheory Topology InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A disjoint union is one of objects isomorphic to the parts. -/
theorem isDisjointUnion_of_iso {C : Type 1} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {U : C ⥤ Type} (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    {ι : Type} {M M' : ι → C} {S : C} {inc : ∀ i, M' i ⟶ S}
    (h : IsDisjointUnion U M' S inc) (e : ∀ i, M i ≅ M' i) :
    IsDisjointUnion U M S fun i => (e i).hom ≫ inc i := by
  obtain ⟨hi, hd, hc, hE, hl⟩ := h
  refine ⟨fun i => injective_map_comp (bijective_map_iso (e i)).1 (hi i), fun i j hij => ?_, ?_,
    fun Z => ?_, fun Z f hf hdf => ?_⟩
  · simpa only [range_map_iso_comp] using hd hij
  · simpa only [range_map_iso_comp] using hc
  · have he : ∀ i, IsEmbedding fun g : M' i ⟶ Z => (e i).hom ≫ g := fun i =>
      Function.LeftInverse.isEmbedding (f := fun g : M i ⟶ Z => (e i).inv ≫ g)
        (fun g => by simp) (continuous_precomp hC (e i).inv Z) (continuous_precomp hC (e i).hom Z)
    refine (congrArg IsEmbedding (funext fun g => funext fun i => ?_)).mpr
      ((IsEmbedding.piMap he).comp (hE Z))
    exact Category.assoc _ _ _
  · obtain ⟨k, hk⟩ := hl Z (fun i => (e i).inv ≫ f i)
      (fun i => injective_map_comp (bijective_map_iso (e i).symm).1 (hf i))
      fun i j hij => (congrArg₂ Disjoint (range_map_iso_comp (e i).symm (f i))
        (range_map_iso_comp (e j).symm (f j))).mpr (hdf hij)
    exact ⟨k, fun i => by rw [Category.assoc, hk, Iso.hom_inv_id_assoc]⟩

namespace FormalUnion

variable {A : Type 1} [Category.{0} A] [∀ X Y : A, TopologicalSpace (X ⟶ Y)] {UA : A ⥤ Type}

/-- Objects isomorphic one by one make isomorphic unions. -/
def isoOfAtoms {k : ℕ} {f g : Fin k → A} (e : ∀ c, f c ≅ g c) :
    (⟨k, f⟩ : FormalUnion UA) ≅ ⟨k, g⟩ where
  hom := ⟨fun c => ⟨c, (e c).hom⟩, fun p q h => by
    obtain ⟨c, x⟩ := p
    obtain ⟨c', x'⟩ := q
    obtain rfl : c = c' := congrArg Sigma.fst h
    exact congrArg (Sigma.mk c) ((bijective_map_iso (e c)).1 (eq_of_heq (Sigma.mk.inj h).2))⟩
  inv := ⟨fun c => ⟨c, (e c).inv⟩, fun p q h => by
    obtain ⟨c, x⟩ := p
    obtain ⟨c', x'⟩ := q
    obtain rfl : c = c' := congrArg Sigma.fst h
    exact congrArg (Sigma.mk c) ((bijective_map_iso (e c).symm).1 (eq_of_heq (Sigma.mk.inj h).2))⟩
  hom_inv_id := Subtype.ext (funext fun c => congrArg (Sigma.mk c) (e c).hom_inv_id)
  inv_hom_id := Subtype.ext (funext fun c => congrArg (Sigma.mk c) (e c).inv_hom_id)

/-- **Morphisms sending the objects bijectively by isomorphisms exhibit a disjoint union.** -/
theorem isDisjointUnion_of_bijective
    (hA : ∀ X Y Z : A, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) {ι : Type}
    {M : ι → FormalUnion UA} {S : FormalUnion UA} (inc : ∀ i, M i ⟶ S)
    (hb : Function.Bijective fun p : Σ i, Fin (M i).card => target (inc p.1) p.2)
    (hiso : ∀ i c, IsIso ((inc i).1 c).2) :
    IsDisjointUnion (points UA) M S inc := by
  let σ : ∀ i, Fin (M i).card → Fin S.card := fun i c => target (inc i) c
  let e : ∀ i, M i ≅ part S (σ i) := fun i =>
    isoOfAtoms fun c => @asIso _ _ _ _ ((inc i).1 c).2 (hiso i c)
  refine (congrArg (IsDisjointUnion (points UA) M S) (funext fun i => ?_)).mpr
    (isDisjointUnion_of_iso (continuous_comp hA) (isDisjointUnion_part hA σ hb) e)
  exact Subtype.ext (funext fun c => congrArg (Sigma.mk _) (Category.comp_id _).symm)

end FormalUnion

end FieldTheoryResults.DefectTriple

end
