import Canon.CobordismSingularities.ConeModel
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StrShift
import Canon.Lemmas.CobordismSingularities.SliceBox

/-!
# The stratum of the vertex of a cone

The vertex of a cone of dimension `c` is, as a bordism cut in `n` directions, the point `0` of
`ℝ^∞` over the points of the box whose first `c` coordinates are `1/2`, framed by the remaining
coordinates.

## Main results

* `CobordismSingularities.isStratum_vertexGraph`: it is a framed stratum of codimension `c`.
-/

open Bundle HigherBord

namespace CobordismSingularities

variable {n c : ℕ} {L : Type}

/-- The vertex, over intervals that avoid `1/2` in the first `c` directions, is a stratum of
codimension `c` without corners. -/
theorem isStratum_vertexGraph {K : Fin n → ℕ} (hc : c ≤ n) (I : ∀ d, IntSimplex (K d) 0) (a : L)
    (havoid : ∀ d : Fin n, (d : ℕ) < c → ∀ j s, ¬((I d).a j s ≤ 1 / 2 ∧ 1 / 2 ≤ (I d).b j s)) :
    IsStratum 0 I fun _ : Fin 1 => vertexGraph hc I a := by
  have hfree : SliceFree c I := fun d hd j s => by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    exact havoid d hd j s hcon
  refine ⟨0, fun _ => sliceBox I hc hfree, Subsingleton.pairwise, fun _ => ⟨rfl,
    fun x _ p => p.elim0, fun q => ⟨WithTopology.toTopology ⊥ a, vertexFrame hc q.1.2.2⟩, ?_,
    fun x hx _ => ⟨WithTopology.toTopology ⊥ a, sliceCoords I hc hx, fun q hq => rfl⟩, ?_⟩⟩
  · exact (FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin (n - c)))
      (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - c)))) _).comp
        ((vertexFrame hc).continuous_of_finiteDimensional.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  · ext z
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      have hx : ((fun i => i.elim0, z.1.1.2) : Total 0 n 0) ∈ sliceSet c I := ⟨h2, h3⟩
      refine ⟨⟨(_, ((fun i => i.elim0 : Fin 0 → ℝ), z.1.2.2)),
        ⟨hx, (mem_verticalSpace_slice I hc hx _).2 h5⟩, fun i => i.elim0⟩, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) h6.symm
      · exact (funext fun i => by simp [extendZero, Total.toInf]).trans h1.symm
      · exact (funext fun i => by simp [extendZero]).trans h4.symm
    · rintro ⟨q, rfl⟩
      exact ⟨funext fun i => by simp [extendZero, Total.toInf], q.2.1.1.1, q.2.1.1.2,
        funext fun i => by simp [extendZero], (mem_verticalSpace_slice I hc q.2.1.1 _).1 q.2.1.2,
        rfl⟩

end CobordismSingularities
