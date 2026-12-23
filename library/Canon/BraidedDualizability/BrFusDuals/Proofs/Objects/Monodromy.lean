import Canon.Other.Proofs.Lemmas.Category.Center.MopEquivalence

/-!
# Trivial double braidings along isomorphisms and opposites

* `BraidedDualizability.Objects.monodromy_eq_of_iso`: trivial double braidings with a fixed object
  pass along isomorphisms.
* `BraidedDualizability.Objects.monodromy_eq_of_mop`: in the centre of the opposite they are those
  in the centre.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace BraidedDualizability.Objects

open Canon

variable {V : Type*} [Category V] [MonoidalCategory V]

/-- Trivial double braidings with a fixed object pass along isomorphisms. -/
theorem monodromy_eq_of_iso {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    {X Y : D} (e : X ≅ Y) (z : D) (h : (β_ X z).hom ≫ (β_ z X).hom = 𝟙 _) :
    (β_ Y z).hom ≫ (β_ z Y).hom = 𝟙 _ := by
  rw [← cancel_epi (e.hom ▷ z), BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right, reassoc_of% h, Category.comp_id]

/-- A trivial double braiding in the centre of the opposite is one in the centre. -/
theorem monodromy_eq_of_mop (W R : DrinfeldCenter V)
    (h : (β_ (DrinfeldCenter.mopFunctor.obj W) (DrinfeldCenter.mopFunctor.obj R)).hom ≫
      (β_ (DrinfeldCenter.mopFunctor.obj R) (DrinfeldCenter.mopFunctor.obj W)).hom = 𝟙 _) :
    (R.2.β W.1).hom ≫ (W.2.β R.1).hom = 𝟙 _ := by
  have h' : (W.2.β R.1).inv ≫ (R.2.β W.1).inv = 𝟙 _ := congrArg (fun f => f.f.unmop) h
  rw [← cancel_mono (W.2.β R.1).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.id_comp, ← Category.comp_id (W.2.β R.1).inv, ← Iso.inv_hom_id (R.2.β W.1),
    reassoc_of% h']

end BraidedDualizability.Objects
