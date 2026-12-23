import Canon.Lemmas.DerivedGeometry.SimplicialModules.LevelHom

/-!
# Preimages of positions at all levels

The preimages of a position under a map of tuples are the same at all levels.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.fibre_app_eq_image`, with the cases of no and two
  preimages.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {X Y : SimplicialModuleTuple k} (h : X ⟶ Y)
  (b : Fin (Y.obj.obj (op ⦋0⦌)).index.card) (n : SimplexCategoryᵒᵖ)

theorem positionAt_lt_iff {a a' : Fin (X.obj.obj (op ⦋0⦌)).index.card} :
    X.positionAt a n < X.positionAt a' n ↔ a < a' := Iff.rfl

/-- The preimages of a position at a level are those at level zero. -/
theorem fibre_app_eq_image :
    fibre (h.hom.app n).indexHom (Y.positionAt b n) =
      (fibre (h.hom.app (op ⦋0⦌)).indexHom b).image fun a => X.positionAt a n := by
  have key : ∀ {m m' l l' : FinPtd.{u}} (e : m = m') (e' : l = l') (g : m' ⟶ l') (i : Fin m.card)
      (j : Fin l.card), (eqToHom e ≫ g ≫ eqToHom e'.symm : m ⟶ l) i = some j ↔
        g (Fin.cast (congrArg FinPtd.card e) i) = some (Fin.cast (congrArg FinPtd.card e') j) := by
    rintro m _ l _ rfl rfl g i j
    simp
  ext c
  rw [mem_fibre, Finset.mem_image, X.indexHom_app h n, key _ (Y.index_eq n)]
  refine ⟨fun hc => ⟨_, mem_fibre.2 (hc.trans (congrArg some (Fin.ext rfl))), Fin.ext rfl⟩, ?_⟩
  rintro ⟨a, ha, rfl⟩
  exact (mem_fibre.1 ha).trans (congrArg some (Fin.ext rfl))

theorem fibre_app_eq_empty (hb : fibre (h.hom.app (op ⦋0⦌)).indexHom b = ∅) :
    fibre (h.hom.app n).indexHom (Y.positionAt b n) = ∅ := by
  rw [fibre_app_eq_image, hb, Finset.image_empty]

theorem fibre_app_eq_pair {a a' : Fin (X.obj.obj (op ⦋0⦌)).index.card}
    (hb : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a, a'}) :
    fibre (h.hom.app n).indexHom (Y.positionAt b n) = {X.positionAt a n, X.positionAt a' n} := by
  rw [fibre_app_eq_image, hb, Finset.image_insert, Finset.image_singleton]

end DerivedGeometry.SimplicialModuleTuple
