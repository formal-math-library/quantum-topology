import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Right adjoints on some objects

Let `B : X ⥤ E` and `B' = B ⋙ J` have right adjoints.  These agree on the objects of `E` whose
incoming maps are those after the functor `J : E ⥤ E'`.

## Main results

* `CategoryTheory.Adjunction.nonempty_iso_of_bijective`: the comparison.
-/

namespace CategoryTheory

variable {A X E E' : Type*} [Category* A] [Category* X] [Category* E] [Category* E'] {B : X ⥤ E}
  {L : E ⥤ X} (adj : B ⊣ L) {B' : X ⥤ E'} {R : E' ⥤ X} (adj' : B' ⊣ R) {J : E ⥤ E'}
  (e : B ⋙ J ≅ B') {ι : A ⥤ E}

include adj adj' e in
/-- **Right adjoints** agree on objects whose incoming maps are those after a functor. -/
theorem Adjunction.nonempty_iso_of_bijective
    (h : ∀ (a : A) (P : E), Function.Bijective (J.map : (P ⟶ ι.obj a) → _)) :
    Nonempty (ι ⋙ L ≅ ι ⋙ J ⋙ R) := by
  let τ (M : E) : L.obj M ⟶ R.obj (J.obj M) :=
    adj'.homEquiv _ _ (e.inv.app (L.obj M) ≫ J.map (adj.counit.app M))
  have key {x : X} {M : E} (f : x ⟶ L.obj M) :
      f ≫ τ M = adj'.homEquiv _ _ (e.inv.app x ≫ J.map ((adj.homEquiv _ _).symm f)) := by
    rw [← adj'.homEquiv_naturality_left, adj.homEquiv_counit, J.map_comp]
    congr 1
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (e.inv.naturality f)).trans
      (Category.assoc _ _ _))
  have hτ (a : A) : IsIso (τ (ι.obj a)) := by
    refine isIso_of_yoneda_map_bijective _ fun x => ?_
    have : (fun f : x ⟶ L.obj (ι.obj a) => f ≫ τ (ι.obj a)) = adj'.homEquiv _ _ ∘
        (e.inv.app x ≫ ·) ∘ J.map ∘ (adj.homEquiv _ _).symm := funext key
    rw [this]
    exact (adj'.homEquiv _ _).bijective.comp (((e.symm.app x).symm.homFromEquiv.bijective :).comp
      ((h a _).comp (adj.homEquiv _ _).symm.bijective))
  refine ⟨NatIso.ofComponents (fun a => @asIso _ _ _ _ _ (hτ a)) fun {a b} f => ?_⟩
  change L.map (ι.map f) ≫ τ _ = τ _ ≫ R.map (J.map (ι.map f))
  rw [key, ← adj'.homEquiv_naturality_right, Category.assoc, ← J.map_comp]
  simp [adj.homEquiv_counit]

end CategoryTheory
