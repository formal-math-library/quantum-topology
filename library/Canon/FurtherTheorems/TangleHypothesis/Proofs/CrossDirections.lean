import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.Directions

/-!
# Varying two indices of a multi-simplicial space

The directions `i` and `t` of a multi-simplicial space can be let vary in either order.

## Main definitions

* `FurtherTheorems.TangleHypothesis.directions`: the directions depend functorially on the index.
* `FurtherTheorems.TangleHypothesis.crossIso`
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon Canon.MultiSimplicialSpace

variable {N : ℕ} (i : Fin N) {k k' : MultiSimplex N}

/-- A map of multi-indices gives one of the directions at them, the identity where the index
runs. -/
def directionHom (f : k ⟶ k') : directionFunctor i k ⟶ directionFunctor i k' :=
  NatTrans.pi' fun j => if h : j = i then eqToHom ((if_pos h).trans (if_pos h).symm)
    else eqToHom (if_neg h) ≫ (Functor.const SimplexCategory).map (f j) ≫ eqToHom (if_neg h).symm

variable {i}

/-- Where the index runs, this is the identity. -/
theorem directionHom_app_self (f : k ⟶ k') (a : SimplexCategory) : (directionHom i f).app a i =
    eqToHom ((directionFunctor_obj_self a).trans (directionFunctor_obj_self a).symm) :=
  (congrArg (fun φ => NatTrans.app φ a) (dif_pos rfl)).trans (eqToHom_app _ _)

/-- At the other indices, this is the given map. -/
theorem directionHom_app_of_ne (f : k ⟶ k') (a : SimplexCategory) {j : Fin N} (h : j ≠ i) :
    (directionHom i f).app a j = eqToHom (directionFunctor_obj_of_ne h a) ≫ f j ≫
      eqToHom (directionFunctor_obj_of_ne h a).symm := by
  have e {F G : SimplexCategory ⥤ SimplexCategory} (p : F = (Functor.const _).obj (k j))
      (q : (Functor.const _).obj (k' j) = G) :
      (eqToHom p ≫ (Functor.const _).map (f j) ≫ eqToHom q).app a =
        eqToHom (congrArg (·.obj a) p) ≫ f j ≫ eqToHom (congrArg (·.obj a) q) := by
    subst p q
    simp
  exact (congrArg (fun φ => NatTrans.app φ a) (dif_neg h)).trans (e _ _)

variable (i)

/-- The directions at all indices. -/
def directions : MultiSimplex N ⥤ SimplexCategory ⥤ MultiSimplex N where
  obj k := directionFunctor i k
  map f := directionHom i f
  map_id k := by
    refine NatTrans.ext (funext fun a => funext fun j => ?_)
    by_cases h : j = i
    · subst h
      exact directionHom_app_self _ _
    · rw [directionHom_app_of_ne _ _ h]
      change _ ≫ 𝟙 (k j) ≫ _ = 𝟙 _
      simp
  map_comp f g := by
    refine NatTrans.ext (funext fun a => funext fun j => ?_)
    change _ = (directionHom i f).app a j ≫ (directionHom i g).app a j
    by_cases h : j = i
    · subst h
      simp only [directionHom_app_self, eqToHom_trans]
    · simp only [directionHom_app_of_ne _ _ h]
      change _ ≫ (f j ≫ g j) ≫ _ = _
      simp

variable {i} {t : Fin N} (k)

/-- Two indices can be put in in either order. -/
theorem directionFunctor_obj_comm (h : t ≠ i) (a b : SimplexCategory) :
    (directionFunctor i ((directionFunctor t k).obj b)).obj a =
      (directionFunctor t ((directionFunctor i k).obj a)).obj b := by
  simp only [directionFunctor_obj, Function.update_comm h.symm]

/-- Two directions can be let vary in either order. -/
def crossIso (h : t ≠ i) (a : SimplexCategory) :
    (directionFunctor t k ⋙ directions i).flip.obj a ≅
      directionFunctor t ((directionFunctor i k).obj a) :=
  NatIso.ofComponents (fun b => eqToIso (directionFunctor_obj_comm k h a b)) fun {b b'} f => by
    refine funext fun l => ?_
    change (directionHom i ((directionFunctor t k).map f)).app a l ≫
        (eqToHom (directionFunctor_obj_comm k h a b') : _ ⟶ _) l =
      (eqToHom (directionFunctor_obj_comm k h a b) : _ ⟶ _) l ≫
        (directionFunctor t ((directionFunctor i k).obj a)).map f l
    rw [Functor.eqToHom_proj, Functor.eqToHom_proj]
    by_cases hi : l = i
    · subst hi
      rw [directionFunctor_map_of_ne h.symm, directionHom_app_self]
      simp
    · rw [directionHom_app_of_ne _ _ hi]
      by_cases ht : l = t
      · subst ht
        rw [directionFunctor_map_self, directionFunctor_map_self]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      · rw [directionFunctor_map_of_ne ht, directionFunctor_map_of_ne ht]
        simp only [eqToHom_trans]

end FurtherTheorems.TangleHypothesis
