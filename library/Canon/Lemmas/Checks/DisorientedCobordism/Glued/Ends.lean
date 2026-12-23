/-
The points of the two ends of a smooth disoriented surface.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Basic

/-!
# The points of the ends

## Main definitions

* `ClarkMorrisonWalker.EndPoint`: the points of a closed smoothing.
* `ClarkMorrisonWalker.SmoothCobordism.source`, `SmoothCobordism.target`: the two ends.

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.bijOn_ends`: the boundary consists of the two ends.
-/

open Set Function Topology Manifold Sum Filter
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

variable {S T U : DisorientedSmoothing}

variable (S) in
/-- The points of an end: its marks, the points of its circles and the inner points of its
intervals. -/
abbrev EndPoint : Type := S.Mark ⊕ S.Circle × Circle ⊕ (S.Source × Bool) × Ioo (0 : ℝ) 1

/-- The points of the two ends, sorted by kind. -/
def endPointEquiv : EndPoint S ⊕ EndPoint T ≃
    EndMark S T ⊕ (S.Circle ⊕ T.Circle) × Circle ⊕ EndInterval S T × Ioo (0 : ℝ) 1 where
  toFun := Sum.elim
    (Sum.map inl (Sum.map (Prod.map inl id) (Prod.map inl id)))
    (Sum.map inr (Sum.map (Prod.map inr id) (Prod.map inr id)))
  invFun := Sum.elim (Sum.map inl inl) (Sum.elim
    (fun p => Sum.map (fun c => inr (inl (c, p.2))) (fun c => inr (inl (c, p.2))) p.1)
    fun p => Sum.map (fun i => inr (inr (i, p.2))) (fun i => inr (inr (i, p.2))) p.1)
  left_inv := by rintro ((m | c | i) | (m | c | i)) <;> rfl
  right_inv := by rintro ((m | m) | (⟨c | c, z⟩ | ⟨i | i, t⟩)) <;> rfl

namespace SmoothCobordism

variable (M : SmoothCobordism S T) (M' : SmoothCobordism T U)

/-- The points of the source, in the surface. -/
def source : EndPoint S → M.carrier :=
  Sum.elim (fun m => M.mark (inl m)) (Sum.elim (fun p => M.circle (inl p.1) p.2)
    fun p => M.interval (inl p.1) p.2)

/-- The points of the target, in the surface. -/
def target : EndPoint T → M.carrier :=
  Sum.elim (fun m => M.mark (inr m)) (Sum.elim (fun p => M.circle (inr p.1) p.2)
    fun p => M.interval (inr p.1) p.2)

/-- Every boundary point is a point of the source or of the target, and this in one way. -/
theorem bijOn_ends : BijOn (Sum.elim M.source M.target) univ ((𝓡∂ 2).boundary M.carrier) := by
  have h := M.bijOn_boundary.comp (bijOn_univ.2 endPointEquiv.bijective)
  refine h.congr fun p _ => ?_
  rcases p with (m | c | i) | (m | c | i) <;> rfl

theorem isBoundaryPoint_source (p : EndPoint S) : (𝓡∂ 2).IsBoundaryPoint (M.source p) :=
  M.bijOn_ends.mapsTo (mem_univ (inl p))

theorem isBoundaryPoint_target (p : EndPoint T) : (𝓡∂ 2).IsBoundaryPoint (M.target p) :=
  M.bijOn_ends.mapsTo (mem_univ (inr p))

theorem injective_source : Injective M.source := fun p q h =>
  inl_injective (M.bijOn_ends.injOn (mem_univ (inl p)) (mem_univ (inl q)) h)

theorem injective_target : Injective M.target := fun p q h =>
  inr_injective (M.bijOn_ends.injOn (mem_univ (inr p)) (mem_univ (inr q)) h)

theorem source_ne_target (p : EndPoint S) (q : EndPoint T) : M.source p ≠ M.target q := fun h =>
  inl_ne_inr (M.bijOn_ends.injOn (mem_univ (inl p)) (mem_univ (inr q)) h)

theorem source_or_target {x : M.carrier} (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    (∃ p, M.source p = x) ∨ ∃ p, M.target p = x := by
  obtain ⟨p | p, -, h⟩ := M.bijOn_ends.surjOn hx
  exacts [.inl ⟨p, h⟩, .inr ⟨p, h⟩]

variable {M M'}

/-- The points which correspond to each other when two surfaces are glued: points of circles and
points of intervals with their end points. -/
theorem exists_endPoint_iff {x : M.carrier} {x' : M'.carrier} :
    (∃ p, x = M.target p ∧ x' = M'.source p) ↔
      (∃ c z, x = M.circle (inr c) z ∧ x' = M'.circle (inl c) z) ∨
        ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, x = M.interval (inr i) t ∧ x' = M'.interval (inl i) t := by
  constructor
  · rintro ⟨(s | s) | ⟨c, z⟩ | ⟨i, t⟩, rfl, rfl⟩
    · exact .inr ⟨(s, true), 0, left_mem_Icc.2 zero_le_one, (M.interval_zero (inr (s, true))).symm,
        (M'.interval_zero (inl (s, true))).symm⟩
    · refine .inr ⟨T.interval.symm (s, true), 1, right_mem_Icc.2 zero_le_one, ?_, ?_⟩
      · rw [M.interval_one]
        simp [EndInterval.finish, target]
      · rw [M'.interval_one]
        simp [EndInterval.finish, source]
    · exact .inl ⟨c, z, rfl, rfl⟩
    · exact .inr ⟨i, t, Ioo_subset_Icc_self t.2, rfl, rfl⟩
  · rintro (⟨c, z, rfl, rfl⟩ | ⟨i, t, ht, rfl, rfl⟩)
    · exact ⟨inr (inl (c, z)), rfl, rfl⟩
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
      · exact ⟨inl (inl i.1), M.interval_zero (inr i), M'.interval_zero (inl i)⟩
      · exact ⟨inl (inr (T.interval i).1), M.interval_one (inr i), M'.interval_one (inl i)⟩
      · exact ⟨inr (inr (i, ⟨t, ht⟩)), rfl, rfl⟩

end SmoothCobordism

end ClarkMorrisonWalker
