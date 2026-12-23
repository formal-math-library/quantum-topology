/-
A morphism of families of categories from its composites with the projections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Selections

/-!
# Tuples of morphisms of families of categories

* `tupleCats`: morphisms to the members with the index maps of one partial map give a morphism.
-/

universe w

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k} (α : Fin X.1 → Option (Fin Y.1))
  (R : ∀ j, X ⟶ PrOp.Fam.single (Y.2 j))
  (hR : ∀ i j, PrOp.Fam.Hom.index (R j) i = if α i = some j then some 0 else none)

include hR in
theorem tupleCats_mem (j : Fin Y.1) :
    ∃ G : (∀ i : {i : Fin X.1 // (some i).bind α = some j}, X.cat i.1) ⥤ Y.cat j,
      IsCocontinuousMultilinear k G ∧
        (Functor.pi' fun j => Hom.multi (R j)) ⋙ Pi.eval _ j =
          Pi.comap (fun i => X.cat i) Subtype.val ⋙ G := by
  obtain ⟨G, hG, hGeq⟩ := (R j).2.2 (0 : Fin 1)
  have hi : ∀ i : Fin X.1, (R j).1.1 (some i) = some 0 → (some i).bind α = some j := fun i h => by
    by_contra hne
    exact absurd ((hR i j).symm.trans h) (by
      rw [if_neg (show ¬ α i = some j from hne)]
      exact fun e => nomatch e)
  have hi' : ∀ i : Fin X.1, (some i).bind α = some j → (R j).1.1 (some i) = some 0 := fun i h =>
    (hR i j).trans (if_pos h)
  refine ⟨Pi.comap (fun i : {i : Fin X.1 // (some i).bind α = some j} => X.cat i.1)
    (fun i : {i : Fin X.1 // (R j).1.1 (some i) = some 0} => ⟨i.1, hi i.1 i.2⟩) ⋙ G, ?_, hGeq⟩
  rintro ⟨i, h⟩ x
  let ι : {i : Fin X.1 // (R j).1.1 (some i) = some 0} →
      {i : Fin X.1 // (some i).bind α = some j} := fun i => ⟨i.1, hi i.1 i.2⟩
  have hι : Function.Injective ι := fun a b hab => Subtype.ext
    (show (ι a).1 = (ι b).1 from congrArg (fun u => u.1) hab)
  have e : PrTensor.single x (ι ⟨i, hi' i h⟩) ⋙
      Pi.comap (fun i : {i : Fin X.1 // (some i).bind α = some j} => X.cat i.1) ι = _ :=
    single_comp_comap x hι ⟨i, hi' i h⟩
  rw [← Functor.assoc, e]
  exact hG ⟨i, hi' i h⟩ _

/-- The morphism with the given composites with the projections. -/
def tupleCats : X ⟶ Y :=
  ⟨(fun o => o.bind α, Functor.pi' fun j => Hom.multi (R j)), rfl, tupleCats_mem α R hR⟩

theorem tupleCats_comp_proj (j : Fin Y.1) : tupleCats α R hR ≫ Hom.proj Y j = R j :=
  Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans (hR i j).symm)
    (Functor.pi_ext _ _ fun l => by
      obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl)

end FactorizationHomology.Bridge

end
