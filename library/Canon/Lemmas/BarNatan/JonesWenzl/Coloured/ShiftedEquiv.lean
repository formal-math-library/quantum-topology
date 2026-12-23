/-
Moved complexes of homotopy equivalent complexes are homotopy equivalent.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.AboveShift

/-!
# Homotopy equivalences of moved complexes

## Main results

* `BarNatan.nonempty_homotopyEquiv_shiftedComplex`: moving in degree and along a functor keeps
  homotopy equivalences.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {A B : Type u} [Category.{v} A] [Preadditive A] [Category.{v} B] [Preadditive B]

/-- Moving homotopy equivalent complexes along a functor gives homotopy equivalent complexes. -/
theorem nonempty_homotopyEquiv_shiftedComplex {c : ComplexShape ℤ} (Φ : A ⥤ B) [Φ.Additive]
    (a : ℤ) (hc : StepsByOne c) {K L : HomologicalComplex (Mat_ A) c}
    (h : Nonempty (HomotopyEquiv K L)) :
    Nonempty (HomotopyEquiv (shiftedComplex Φ a hc K) (shiftedComplex Φ a hc L)) := by
  have := additive_mapMat Φ
  obtain ⟨e, -, he⟩ := hc.exists_rel_iff
  have hrel : ∀ p q, c.Rel (p - a) (q - a) ↔ c.Rel p q := fun p q => by
    rw [he, he]
    omega
  obtain ⟨f⟩ := h
  let mapHom : ∀ {K L : HomologicalComplex (Mat_ A) c}, (K ⟶ L) →
      (shiftedComplex Φ a hc K ⟶ shiftedComplex Φ a hc L) := fun g =>
    { f := fun p => Φ.mapMat_.map (g.f (p - a))
      comm' := fun p q _ => by
        change Φ.mapMat_.map _ ≫ Φ.mapMat_.map _ = Φ.mapMat_.map _ ≫ Φ.mapMat_.map _
        rw [← Functor.map_comp, ← Functor.map_comp, g.comm] }
  have mapHty : ∀ {K L : HomologicalComplex (Mat_ A) c} {g g' : K ⟶ L}, Homotopy g g' →
      Nonempty (Homotopy (mapHom g) (mapHom g')) := fun {K L g g'} t => by
    refine ⟨{ hom := fun p q => Φ.mapMat_.map (t.hom (p - a) (q - a))
              zero := fun p q h' => by
                rw [t.zero _ _ fun hr => h' ((hrel q p).1 hr)]
                exact Functor.map_zero _ _ _
              comm := fun p => ?_ }⟩
    have hnext : c.next p - a = c.next (p - a) := by
      by_cases h' : ∃ j, c.Rel p j
      · obtain ⟨j, hj⟩ := h'
        rw [c.next_eq' hj, c.next_eq' ((hrel p j).2 hj)]
      · exact absurd ⟨p + e, (he _ _).2 rfl⟩ h'
    have hprev : c.prev p - a = c.prev (p - a) := by
      by_cases h' : ∃ j, c.Rel j p
      · obtain ⟨j, hj⟩ := h'
        rw [c.prev_eq' hj, c.prev_eq' ((hrel j p).2 hj)]
      · exact absurd ⟨p - e, (he _ _).2 (by omega)⟩ h'
    change Φ.mapMat_.map (g.f (p - a)) = Φ.mapMat_.map (K.d (p - a) (c.next p - a)) ≫
      Φ.mapMat_.map (t.hom (c.next p - a) (p - a)) + Φ.mapMat_.map (t.hom (p - a) (c.prev p - a)) ≫
        Φ.mapMat_.map (L.d (c.prev p - a) (p - a)) + Φ.mapMat_.map (g'.f (p - a))
    rw [hnext, hprev, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      ← Functor.map_add]
    exact congrArg _ (t.comm (p - a))
  have hcomp : ∀ {K L M : HomologicalComplex (Mat_ A) c} (g : K ⟶ L) (g' : L ⟶ M),
      mapHom (g ≫ g') = mapHom g ≫ mapHom g' :=
    fun g g' => HomologicalComplex.hom_ext _ _ fun p => Φ.mapMat_.map_comp _ _
  have hid : ∀ K : HomologicalComplex (Mat_ A) c, mapHom (𝟙 K) = 𝟙 _ :=
    fun K => HomologicalComplex.hom_ext _ _ fun p => Φ.mapMat_.map_id _
  obtain ⟨t₁⟩ := mapHty f.homotopyHomInvId
  obtain ⟨t₂⟩ := mapHty f.homotopyInvHomId
  exact ⟨⟨mapHom f.hom, mapHom f.inv,
    (Homotopy.ofEq (hcomp _ _).symm).trans (t₁.trans (Homotopy.ofEq (hid _))),
    (Homotopy.ofEq (hcomp _ _).symm).trans (t₂.trans (Homotopy.ofEq (hid _)))⟩⟩

end BarNatan
