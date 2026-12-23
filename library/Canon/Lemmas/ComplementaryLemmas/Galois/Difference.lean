import Canon.Lemmas.ComplementaryLemmas.Galois.SheetPermutation
import Canon.Lemmas.ComplementaryLemmas.Galois.SheetPoints

/-!
# The difference of two maps to a Galois covering

Let the shear of `p : X ⟶ Y` be an isomorphism: the automorphisms of `X` over `Y` identify a
disjoint union of copies of `X` with `X ×_Y X`. Then two maps from `T` to `X` with one composite to
`Y` differ by a locally constant function from `T` to the group of these automorphisms.

## Main definition

* `ComplementaryLemmas.Galois.difference`: this function.

## Main results

* `ComplementaryLemmas.Galois.eq_of_difference_eq`, `ComplementaryLemmas.Galois.exists_difference`: a map and a
  locally constant function are the first map and the difference of exactly one pair of maps.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace ComplementaryLemmas.Galois

variable {X Y T T' : Scheme.{u}} (p : X ⟶ Y)

/-- The first component of the shear. -/
@[reassoc]
theorem shear_fst : Sigma.desc (graphMap p) ≫ pullback.fst p p = fold (Aut (Over.mk p)) X :=
  Sigma.hom_ext _ _ fun φ => by rw [Sigma.ι_desc_assoc, pullback.lift_fst, ι_fold]

/-- The second component of the shear, on the copy of an automorphism. -/
@[reassoc]
theorem ι_shear (φ : Aut (Over.mk p)) : Sigma.ι (fun _ : Aut (Over.mk p) => X) φ ≫
    Sigma.desc (graphMap p) = graphMap p φ :=
  Sigma.ι_desc _ _

variable [IsIso (Sigma.desc (graphMap p))]

/-- For two maps from `T` to `X` with one composite to `Y`, the function on `T` with values in the
automorphisms of `X` over `Y` that carries the first map to the second. -/
def difference (x y : T ⟶ X) (h : x ≫ p = y ≫ p) : T → Aut (Over.mk p) :=
  sheetIndex (pullback.lift x y h ≫ inv (Sigma.desc (graphMap p)))

/-- The difference of two maps is locally constant. -/
theorem isLocallyConstant_difference (x y : T ⟶ X) (h : x ≫ p = y ≫ p) :
    IsLocallyConstant (difference p x y h) :=
  isLocallyConstant_sheetIndex _

/-- The difference commutes with restriction. -/
theorem difference_comp (f : T' ⟶ T) (x y : T ⟶ X) (h : x ≫ p = y ≫ p) :
    difference p (f ≫ x) (f ≫ y) (by simp [h]) = difference p x y h ∘ f := by
  have : pullback.lift (f ≫ x) (f ≫ y) (by simp [h]) = f ≫ pullback.lift x y h :=
    pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst])
      (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd])
  rw [difference, this, Category.assoc]
  rfl

/-- A map to `X` and a locally constant function are the first component and the difference of a map
to the fibre product exactly when they are the components of its preimage under the shear. -/
theorem difference_eq_iff (f : T ⟶ ∐ fun _ : Aut (Over.mk p) => X) (x y : T ⟶ X)
    (h : x ≫ p = y ≫ p) (hx : f ≫ fold _ X = x) :
    difference p x y h = sheetIndex f ↔ f ≫ Sigma.desc (graphMap p) ≫ pullback.snd p p = y := by
  have hfst : (pullback.lift x y h ≫ inv (Sigma.desc (graphMap p))) ≫ fold _ X = x := by
    rw [← shear_fst, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  constructor
  · intro hs
    rw [← hom_ext_sheetIndex (hfst.trans hx.symm) hs, Category.assoc, IsIso.inv_hom_id_assoc,
      pullback.lift_snd]
  · intro hy
    have : f ≫ Sigma.desc (graphMap p) = pullback.lift x y h := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, shear_fst, pullback.lift_fst, hx]
      · rw [Category.assoc, hy, pullback.lift_snd]
    rw [difference, ← this, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The difference of `x` and its composite with an automorphism is this automorphism. -/
theorem difference_aut (x : T ⟶ X) (φ : Aut (Over.mk p)) (h : x ≫ p = (x ≫ φ.hom.left) ≫ p) :
    difference p x (x ≫ φ.hom.left) h = fun _ => φ := by
  rw [(difference_eq_iff p (x ≫ Sigma.ι (fun _ : Aut (Over.mk p) => X) φ) x _ h (by simp)).2
    (by rw [Category.assoc, ι_shear_assoc, pullback.lift_snd])]
  exact funext fun t => (sheetIndex_eq_iff _ t φ).2 ⟨x t, by simp⟩

/-- The second map is determined by the first and the difference. -/
theorem eq_of_difference_eq {x y y' : T ⟶ X} {h : x ≫ p = y ≫ p} {h' : x ≫ p = y' ≫ p}
    (e : difference p x y h = difference p x y' h') : y = y' := by
  have hfst : (pullback.lift x y' h' ≫ inv (Sigma.desc (graphMap p))) ≫ fold _ X = x := by
    rw [← shear_fst, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  rw [← (difference_eq_iff p _ x y h hfst).1 e, Category.assoc, IsIso.inv_hom_id_assoc,
    pullback.lift_snd]

/-- Every locally constant function is the difference of `x` and some map. -/
theorem exists_difference (x : T ⟶ X) {c : T → Aut (Over.mk p)} (hc : IsLocallyConstant c) :
    ∃ (y : T ⟶ X) (h : x ≫ p = y ≫ p), difference p x y h = c := by
  obtain ⟨f, hx, rfl⟩ := exists_sheetIndex x hc
  have h : x ≫ p = (f ≫ Sigma.desc (graphMap p) ≫ pullback.snd p p) ≫ p := by
    rw [Category.assoc, Category.assoc, ← pullback.condition, shear_fst_assoc, ← hx,
      Category.assoc]
  exact ⟨_, h, (difference_eq_iff p f x _ h hx).2 rfl⟩

end ComplementaryLemmas.Galois
