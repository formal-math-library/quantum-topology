/-
The operation of a picture respects the local relations.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Picture
import Canon.Lemmas.BarNatan.DiskCob3l.Place
import Canon.Lemmas.BarNatan.MultiLift

/-!
# The operation of a picture respects the local relations

## Main results

* `BarNatan.ArcPicture.killsRel_act`: a combination of cobordisms that the local relations set to
  zero, placed into one hole of a picture with cobordisms in the other holes, is zero modulo the
  local relations.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open DiskCob3 (IsCobordism LocalRelation freeOf)

namespace ArcPicture

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}
  (hP : P.IsCollared)

/-- The cobordisms `c j` are placed into the holes `j` other than `i`, and a formal combination of
cobordisms into the hole `i`. -/
def placeFree {X Y : ∀ i, DiskCob3 (circlePoints (ks i))} (c : ∀ i, X i ⟶ Y i) (i : ι) :
    (freeOf (X i) ⟶ freeOf (Y i)) →+ (freeOf (place hP X) ⟶ freeOf (place hP Y)) :=
  Finsupp.liftAddHom fun a =>
    zmultiplesHom _ ((Free.embedding ℤ _).map (placeMap hP (Function.update c i a)))

/-- Local relations in one hole of a picture are local relations. -/
theorem localRelation_placeFree {X Y : ∀ i, DiskCob3 (circlePoints (ks i))} (c : ∀ i, X i ⟶ Y i)
    (i : ι) {x : freeOf (X i) ⟶ freeOf (Y i)} (hx : LocalRelation _ x) :
    LocalRelation _ (placeFree hP c i x) := by
  choose C hC hCf using fun j => DiskCob3.exists_eq_homMk (c j)
  refine hx.map (g := P.holeCylinder i) mem_openCylinder_of_holeCylinder
    (holeCylinder_notMem fun j => (hC j).subset_solidCylinder) _ fun D hD => ?_
  have h (j : ι) : IsCobordism (X j) (Y j) (Function.update C i D j) := by
    by_cases hj : j = i
    · subst hj
      rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact hC j
  have h1 : Function.update c i (DiskCob3.homMk D hD) =
      fun j => DiskCob3.homMk (Function.update C i D j) (h j) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj, hCf]
  have h2 := actSurface_eq_union (P := P) (Function.update C i D) i
  rw [Function.update_self, actRest_congr fun j hj => Function.update_of_ne hj _ _] at h2
  refine ⟨h2 ▸ isCobordism_actSurface hP h, (Finsupp.liftAddHom_apply_single _ _ _).trans ?_⟩
  exact (one_zsmul _).trans (congrArg (Free.embedding ℤ _).map ((congrArg (placeMap hP) h1).trans
    ((placeMap_homMk hP h).trans (homMk_congr h2 _ _))))

/-- The operation of a picture respects the local relations. -/
theorem killsRel_act :
    KillsRel (fun i => Preadditive.idealRel (LocalRelation (circlePoints (ks i))))
      (act hP ⋙ DiskCob3l.proj (circlePoints k)) := by
  refine killsRel_of_gen _ (fun i X Y => {x | LocalRelation (circlePoints (ks i)) x})
    (fun _ _ _ _ _ => Iff.rfl) _ fun i X Y c x hx => ?_
  let φ := (Quotient.functor (Preadditive.idealRel (LocalRelation (circlePoints k)))).mapAddHom.comp
    (placeFree hP c i)
  have key : φ x = slotSum (act hP ⋙ DiskCob3l.proj (circlePoints k)) i c x :=
    (map_finsuppSum (Quotient.functor (Preadditive.idealRel
      (LocalRelation (circlePoints k)))).mapAddHom x _).trans
      (Finsupp.sum_congr fun a _ => map_zsmul _ _ _)
  exact key.symm.trans (DiskCob3l.map_eq_zero (localRelation_placeFree hP c i hx))

end ArcPicture

end BarNatan
