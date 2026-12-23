import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Whether a stratum is empty, along paths of bordisms

Over a single interval in the first direction a family of bordisms lies over every parameter as
soon as it is not empty.  So the cells of the bordisms of a datum in one path component agree on
whether a stratum is empty.

## Main results

* `CobordismSingularities.StructuredShape.nonempty_strata_map_iff`: along maps of parameters.
* `CobordismSingularities.StructuredShape.nonempty_strata_iff_of_π₀_mk_eq`: along paths.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

namespace CobordismSingularities.StructuredShape

variable {n k : ℕ} (X : StructuredShape n k)

/-- A symmetric family has, with every point, one in the orthant over the same times and
parameters. -/
theorem exists_mem_orthant {r l c : ℕ} {M : Set (Total r n l)} (hM : IsWallSymmetric M c)
    {y : Total r n l} (hy : y ∈ M) :
    ∃ w ∈ M, w.2 = y.2 ∧ ∀ p : Fin r, (p : ℕ) < c → 0 ≤ w.1 p := by
  suffices h : ∀ s : Finset (Fin r),
      ∃ w ∈ M, w.2 = y.2 ∧ ∀ p ∈ s, (p : ℕ) < c → 0 ≤ w.1 p by
    obtain ⟨w, hw, hw2, hpos⟩ := h Finset.univ
    exact ⟨w, hw, hw2, fun p => hpos p (Finset.mem_univ p)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨y, hy, rfl, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | insert a s ha ih =>
    obtain ⟨w, hw, hw2, hpos⟩ := ih
    by_cases hneg : (a : ℕ) < c ∧ w.1 a < 0
    · refine ⟨_, hM w hw a hneg.1, hw2, fun p hp hpc => ?_⟩
      rcases eq_or_ne p a with rfl | hpa
      · simpa using hneg.2.le
      · show 0 ≤ Function.update w.1 a (-(w.1 a)) p
        rw [Function.update_of_ne hpa]
        exact hpos p ((Finset.mem_insert.1 hp).resolve_left hpa) hpc
    · refine ⟨w, hw, hw2, fun p hp hpc => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | h
      · exact not_lt.1 fun h' => hneg ⟨hpc, h'⟩
      · exact hpos p h hpc

/-- Over a single interval of the first direction a stratum is empty if it is empty after a map
of parameters. -/
theorem nonempty_strata_map_iff {m : ℕ} {K : (Fin n → SimplexCategory)ᵒᵖ} (h0 : 0 < n)
    (hK : (K.unop ⟨0, h0⟩).len = 0) (j : Fin (k + 1)) (β : Fin m) {L L' : SimplexCategoryᵒᵖ}
    (θ : L ⟶ L') (p : ((X.bord.obj (m : ℕ)).obj K).obj L) :
    ((((X.bord.obj (m : ℕ)).obj K).map θ p).1.2.1 j β).Nonempty ↔
      (p.1.2.1 j β).Nonempty := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨_, (hz : GraphInf.map θ.unop.toOrderHom z ∈ p.1.2.1 j β)⟩
  · rintro ⟨z, hz⟩
    obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
    obtain ⟨x, hx, -⟩ := (hσ β).2.2.exists_mem hz
    obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
    have hne : ((σ β).spatial θ.unop.toOrderHom).M.Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun he => Set.notMem_empty x
        (((σ β).spatial_M_eq_empty_iff h0 hK θ.unop.toOrderHom).1 he ▸ hx)
    obtain ⟨y, hy⟩ := hne
    obtain ⟨w, hw, hy2, hpos⟩ := exists_mem_orthant (hσ β).2.1 hy
    refine ⟨(((extendZero r w.1, y.2), (extendZero r 0, 0)),
      F ⟨(w, 0), ⟨⟨hw, Submodule.zero_mem _⟩, hpos⟩⟩), ?_⟩
    show GraphInf.map θ.unop.toOrderHom _ ∈ p.1.2.1 j β
    rw [hG]
    refine ⟨⟨(w, 0), ⟨⟨hw, Submodule.zero_mem _⟩, hpos⟩⟩, ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext rfl hy2) rfl) rfl

/-- Cells in one path component agree on whether a stratum is empty over a single interval of the
first direction. -/
theorem nonempty_strata_iff_of_π₀_mk_eq {m : ℕ} {K : (Fin n → SimplexCategory)ᵒᵖ} (h0 : 0 < n)
    (hK : (K.unop ⟨0, h0⟩).len = 0) (j : Fin (k + 1)) (β : Fin m)
    {p q : ((X.bord.obj (m : ℕ)).obj K) _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    (p.1.2.1 j β).Nonempty ↔ (q.1.2.1 j β).Nonempty := by
  let P : ((X.bord.obj (m : ℕ)).obj K) _⦋0⦌ → Prop := fun r => (r.1.2.1 j β).Nonempty
  have key : ∀ x z (e : SSet.Edge x z), P x = P z := fun x z e => propext
    ((iff_of_eq (congrArg P e.src_eq)).symm.trans
      ((X.nonempty_strata_map_iff h0 hK j β _ e.edge).trans
        ((X.nonempty_strata_map_iff h0 hK j β _ e.edge).symm.trans
          (iff_of_eq (congrArg P e.tgt_eq)))))
  have := congrArg (SSet.π₀.lift P key) h
  simpa [P] using this

end CobordismSingularities.StructuredShape
