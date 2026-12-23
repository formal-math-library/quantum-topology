/-
Surgeries along claspers in the factors of a composite are surgeries along claspers in it.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketSurgery

/-!
# Clasper surgery in the factors of a composite

The factors of a composite keep their orientations, so an interior piece of a factor is one of
the composite, and surgery along a clasper in a factor is surgery along it in the composite.

## Main results

* `FiniteTypeFoundations.Cobordism.IsYkSurgery.composite_upper`, `composite_lower`.
-/

open Set Topology TopManifold Clasper

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g h f k : ℕ} {M : Cobordism g h} {N : Cobordism h f} {P P' : Cobordism g f}

/-- **A `Y_k`-surgery on the upper factor is one on the composite.** -/
theorem IsYkSurgery.composite_upper {M' : Cobordism g h} (hY : M.IsYkSurgery k M')
    (hP : IsComposite M N P) (hP' : IsComposite M' N P') : P.IsYkSurgery k P' := by
  obtain ⟨i, j, hi, hj, hcov, hm, ht, hbo, hu, hd⟩ := hP
  obtain ⟨Q, G, hc, ha, hk, U, κ, hκ, hs⟩ := hY
  obtain ⟨hiO, hio⟩ := preservesOn_upper hi hcov hm ht
  refine ⟨Q.comp hiO hio, G, hc, ha, hk, U, κ, hκ, ?_⟩
  exact (isSurgeryRelBoundary_composite hi hj hcov hm ht hbo hu hd hP' hs
    (isSurgeryRelBoundary_self_of_isEmpty (Empty.elim : Empty → ℝ × ℂ → N.carrier) N.param)
    (fun _ _ _ => Q.map_notMem_range _) fun y => y.elim).reindex (Equiv.sumEmpty _ Empty).symm

/-- **A `Y_k`-surgery on the lower factor is one on the composite.** -/
theorem IsYkSurgery.composite_lower {N' : Cobordism h f} (hY : N.IsYkSurgery k N')
    (hP : IsComposite M N P) (hP' : IsComposite M N' P') : P.IsYkSurgery k P' := by
  obtain ⟨i, j, hi, hj, hcov, hm, ht, hbo, hu, hd⟩ := hP
  obtain ⟨Q, G, hc, ha, hk, U, κ, hκ, hs⟩ := hY
  obtain ⟨hjO, hjo⟩ := preservesOn_lower hj hcov hm hd
  refine ⟨Q.comp hjO hjo, G, hc, ha, hk, U, κ, hκ, ?_⟩
  exact (isSurgeryRelBoundary_composite hi hj hcov hm ht hbo hu hd hP'
    (isSurgeryRelBoundary_self_of_isEmpty (Empty.elim : Empty → ℝ × ℂ → M.carrier) M.param) hs
    (fun y => y.elim) fun _ _ _ => Q.map_notMem_range _).reindex (Equiv.emptySum Empty _).symm

end FiniteTypeFoundations.Cobordism

end
