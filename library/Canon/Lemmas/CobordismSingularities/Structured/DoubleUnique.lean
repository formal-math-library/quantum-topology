import Canon.Lemmas.CobordismSingularities.Structured.ProductStrata

/-!
# The double of a stratum is no further datum

The doubles in the definition of a stratum with structure only record that the stratum is smooth
up to its corners: a symmetric family whose part in the orthant carries a graph is the set of all
reflections of the points of the graph.  In particular the graph determines its double.

## Main results

* `IsBundleGraph.toInf_image_eq`: the double from the graph.
* `IsBundleGraph.double_unique`: two doubles of one graph are the same family.
-/

open Bundle HigherBord

namespace CobordismSingularities

variable {r r' n j c l : ℕ} {K : Fin n → ℕ} {B : Type} {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  {σ : PBordSimplex r (n - j) n K l}
  {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}

/-- The double of a stratum consists of the reflections of the points of its graph in the first
`c` hyperplanes: of the points whose absolute values in these coordinates give points of it. -/
theorem IsBundleGraph.toInf_image_eq (hsym : IsWallSymmetric σ.M c) (hG : IsBundleGraph σ c G) :
    Total.toInf '' σ.M = {x : TotalInf n l | ∃ z ∈ G,
      z.1.1 = ((fun p => if p < c then |x.1 p| else x.1 p), x.2)} := by
  obtain ⟨F, -, -, rfl⟩ := hG
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨_, ⟨⟨((fun p : Fin r => if (p : ℕ) < c then |y.1 p| else y.1 p, y.2), 0),
      ⟨(hsym.mem_abs_iff y).2 hy, Submodule.zero_mem _⟩, fun p hp => ?_⟩, rfl⟩, Prod.ext ?_ rfl⟩
    · simp [hp]
    · funext p
      simp only [Total.toInf, extendZero]
      split_ifs <;> simp_all
  · rintro ⟨_, ⟨q, rfl⟩, he⟩
    have h1 : ∀ p, extendZero r q.1.1.1 p = if p < c then |x.1 p| else x.1 p :=
      fun p => congrFun (congrArg Prod.fst he) p
    refine ⟨(fun p => x.1 p, x.2), (hsym.mem_abs_iff _).1 ?_, Prod.ext (funext fun p => ?_) rfl⟩
    · convert q.2.1.1 using 1
      refine Prod.ext (funext fun p => ?_) (congrArg Prod.snd he).symm
      have := h1 p
      simp only [extendZero, dif_pos p.isLt] at this
      simpa using this.symm
    · by_cases hp : p < r
      · simp [Total.toInf, extendZero, hp]
      · have := h1 p
        simp only [extendZero, dif_neg hp] at this
        simp only [Total.toInf, extendZero, dif_neg hp]
        split_ifs at this with hc
        · exact (abs_eq_zero.1 this.symm).symm
        · exact this

/-- Two symmetric doubles of one graph are the same family in `ℝ^∞`. -/
theorem IsBundleGraph.double_unique {σ' : PBordSimplex r' (n - j) n K l}
    (hsym : IsWallSymmetric σ.M c) (hG : IsBundleGraph σ c G)
    (hsym' : IsWallSymmetric σ'.M c) (hG' : IsBundleGraph σ' c G) :
    Total.toInf '' σ.M = Total.toInf '' σ'.M :=
  (hG.toInf_image_eq hsym).trans (hG'.toInf_image_eq hsym').symm

end CobordismSingularities
