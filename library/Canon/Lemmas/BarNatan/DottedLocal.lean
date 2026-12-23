/-
The functor from cobordisms modulo S, T, 4Tu to dotted cobordisms modulo their relations.
-/
import Canon.BarNatan.DottedKob
import Canon.Lemmas.BarNatan.DottedFourTu

/-!
# The functor from `Cob³/l` to the category of dotted cobordisms

The cobordisms without dots satisfy the relations `S`, `T` and `4Tu` in the category
`BarNatan.Cob3Dotl R k` of dotted cobordisms modulo the relations (a) to (d) of Section 11.2 of
Bar-Natan's *Khovanov's homology for tangles and cobordisms*.  Hence regarding a cobordism as a
dotted cobordism without dots gives a functor from `BarNatan.Cob3l k` to `BarNatan.Cob3Dotl R k`.

The functor `BarNatan.Cob3.toDotl R k` on cobordisms extends additively to the formal
combinations of cobordisms, as `Free.lift ℤ (Cob3.toDotl R k)`.

## Main results

* `BarNatan.Cob3.lift_toDotl_eq_of_localRel`: formal combinations of cobordisms related by the
  local relations have the same image among the dotted cobordisms.
* `BarNatan.Cob3l.toDotted R k : Cob3l k ⥤ Cob3Dotl R k`: the additive functor, the identity on
  smoothings, that regards a cobordism as a dotted cobordism without dots.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ} (R : Type) [CommRing R]

/-- The functor from formal combinations of cobordisms to `Cob3Dotl R k` sends a cobordism to the
class of the dotted cobordism without dots on the same surface. -/
theorem Cob3.lift_toDotl_freeMk {O O' : Smoothing k} (C : Cobordism O O') :
    (Free.lift ℤ (Cob3.toDotl R k)).map (Cob3.freeMk C) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) :=
  (Free.lift_map_single ℤ (Cob3.toDotl R k) (Cob3.homMk C) 1).trans (one_smul ℤ _)

/-- The functor from formal combinations of cobordisms to `Cob3Dotl R k` vanishes on the
combinations listed in `localGen`. -/
theorem Cob3.lift_toDotl_eq_zero_of_mem_localGen {O O' : Smoothing k}
    {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
    (Free.lift ℤ (Cob3.toDotl R k)).map x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · rw [Cob3.lift_toDotl_freeMk]
    exact Cob3Dotl.homMk_ofCobordism_eq_zero_of_sphere R C hC
  · rw [Functor.map_sub, Functor.map_add, Cob3.lift_toDotl_freeMk, Cob3.lift_toDotl_freeMk,
      Cob3Dotl.homMk_ofCobordism_addClosed_one]
    exact sub_self _
  · have h := Cob3Dotl.homMk_ofCobordism_fourTu R D
    simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Functor.map_add, Functor.map_zsmul, Cob3.lift_toDotl_freeMk] at h ⊢
    exact h

/-- Formal combinations of cobordisms that are related by the local relations `S`, `T` and
`4Tu` have the same image in `Cob3Dotl R k`. -/
theorem Cob3.lift_toDotl_eq_of_localRel {X Y : Free ℤ (Cob3 k)} (f g : X ⟶ Y)
    (h : localRel k f g) :
    (Free.lift ℤ (Cob3.toDotl R k)).map f = (Free.lift ℤ (Cob3.toDotl R k)).map g := by
  rw [← sub_eq_zero, ← Functor.map_sub]
  refine AddSubgroup.closure_induction
    (p := fun y _ => (Free.lift ℤ (Cob3.toDotl R k)).map y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    rw [Functor.map_comp, Functor.map_comp, Cob3.lift_toDotl_eq_zero_of_mem_localGen R hx,
      Limits.zero_comp, Limits.comp_zero]
  · exact Functor.map_zero _ _ _
  · intro y z _ _ hy hz
    rw [Functor.map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [Functor.map_neg, hy, neg_zero]

/-- **The functor from `Cob³/l` to the category of dotted cobordisms**: the identity on
smoothings, it regards a cobordism as a dotted cobordism without dots. -/
noncomputable def Cob3l.toDotted (k : ℕ) : Cob3l k ⥤ Cob3Dotl R k :=
  CategoryTheory.Quotient.lift (localRel k) (Free.lift ℤ (Cob3.toDotl R k))
    fun _ _ f g h => Cob3.lift_toDotl_eq_of_localRel R f g h

/-- The functor to dotted cobordisms regards a cobordism as a dotted cobordism without dots. -/
theorem Cob3l.toDotted_map_homMk {O O' : Smoothing k} (C : Cobordism O O') :
    (Cob3l.toDotted R k).map (Cob3l.homMk C) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) :=
  Cob3.lift_toDotl_freeMk R C

/-- The functor to dotted cobordisms is additive. -/
instance Cob3l.toDotted_additive (k : ℕ) : (Cob3l.toDotted R k).Additive :=
  have : (CategoryTheory.Quotient.functor (localRel k) ⋙ Cob3l.toDotted R k).Additive :=
    { map_add := fun {_ _ f g} => (Free.lift ℤ (Cob3.toDotl R k)).map_add (f := f) (g := g) }
  Functor.additive_of_full_essSurj_comp (CategoryTheory.Quotient.functor (localRel k))
    (Cob3l.toDotted R k)

end BarNatan
