/-
Isomorphisms of disoriented smoothings of degree zero.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DegreePart

/-!
# The inverse of a degree zero isomorphism

In the disoriented category, which is graded by degree, an isomorphism one of whose two directions
has degree zero has degree zero in the other direction too.

## Main results

* `ClarkMorrisonWalker.DisCob.inv_mem_ofDegree_zero`: the inverse of one of degree zero.
-/

namespace ClarkMorrisonWalker.DisCob

open CategoryTheory

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}

/-- The inverse of an isomorphism of degree zero has degree zero. -/
theorem inv_mem_ofDegree_zero (e : (of S : DisCob R ω) ≅ of T)
    (h : e.hom ∈ ofDegree R ω 0 S T) : e.inv ∈ ofDegree R ω 0 T S := by
  have hmem : ∀ x, degreePart R ω T S 0 x ∈ ofDegree R ω 0 T S := fun x => by
    induction (iSup_ofDegree_eq_top (R := R) (ω := ω) T S).ge (Submodule.mem_top (x := x))
      using Submodule.iSup_induction' with
    | mem m x hx =>
      rw [degreePart_of_mem hx]
      split_ifs with hm
      exacts [hm ▸ hx, zero_mem _]
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  have hcomp : ∀ x, e.hom ≫ degreePart R ω T S 0 x = degreePart R ω S S 0 (e.hom ≫ x) := fun x => by
    induction (iSup_ofDegree_eq_top (R := R) (ω := ω) T S).ge (Submodule.mem_top (x := x))
      using Submodule.iSup_induction' with
    | mem m x hx =>
      rw [degreePart_of_mem hx, degreePart_of_mem (comp_mem_ofDegree (zero_add m) h hx)]
      split_ifs <;> simp
    | zero => rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
    | add a b _ _ ha hb => rw [Preadditive.comp_add, map_add, map_add, Preadditive.comp_add, ha, hb]
  have hid : degreePart R ω S S 0 (e.hom ≫ e.inv) = 𝟙 _ := by
    rw [e.hom_inv_id, degreePart_of_mem (m := 0), if_pos rfl]
    exact Submodule.subset_span ⟨DisorientedCobordism.mk (DisorientedSurface.product S),
      DisorientedSurface.degree_product S, ofSurface_product.symm⟩
  have hfix : degreePart R ω T S 0 e.inv = e.inv :=
    (cancel_epi e.hom).1 ((hcomp e.inv).trans (hid.trans e.hom_inv_id.symm))
  exact hfix ▸ hmem e.inv

end ClarkMorrisonWalker.DisCob
