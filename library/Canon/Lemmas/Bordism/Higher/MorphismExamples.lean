import Canon.Bordism.Higher.Structured
import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.Looping
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.FramedPoint

/-!
# An interval and a point as morphisms of bordisms cut along one direction

Between the intervals `[0, 1/4]` and `[3/4, 1]` the whole open segment `(0, 1)` is a framed
morphism of dimension one, the identity of a point, and the point at the level `1/2` is a framed
morphism of dimension zero without source or target.

## Main definitions and results

* `HigherBord.MorphismExamples.segment`, `HigherBord.MorphismExamples.mem_support_segment`.
* `HigherBord.MorphismExamples.exists_point`.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat

noncomputable section

namespace HigherBord.MorphismExamples

/-- The level of morphisms. -/
abbrev level : Fin (0 + 1) → SimplexCategory := NUpleSimplicialSpace.loopIndex 1 (zeroIndex 0)

/-- The intervals `[0, 1/4]` and `[3/4, 1]`. -/
def intervals : ∀ i : Fin (0 + 1), IntSimplex (level i).len 0
  | ⟨0, _⟩ => cupIntervals

/-- The right end of the first interval. -/
theorem intervals_b : (intervals 0).b 0 (ExtSimplex.vertex 0) = 1 / 4 := rfl

/-- The left end of the last interval. -/
theorem intervals_a :
    (intervals 0).a (Fin.last _) (ExtSimplex.vertex 0) = 3 / 4 := rfl

/-- The framing of the segment. -/
abbrev lineFrame : (Fin (0 + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (0 + 1)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (0 + 1) → ℝ)).symm

/-- The open segment `(0, 1)` as a framed morphism. -/
def segment : (((PBordStrGamma (EuclideanSpace ℝ (Fin (0 + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (0 + 1)))) (0 + 1) (0 + 1)).obj (1 : ℕ)).obj
      (op level)) _⦋0⦌ :=
  ⟨(intervals, fun _ => (StrSimplex.box (F := EuclideanSpace ℝ (Fin (0 + 1)))
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (0 + 1)))) intervals PUnit.unit
        lineFrame).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The points of the segment. -/
theorem mem_support_segment (y : TotalInf (0 + 1) 0) :
    y ∈ GraphInf.support _ _ (segment.1.2 0) ↔ y.1 = 0 ∧ 0 < y.2.1 0 ∧ y.2.1 0 < 1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, -, -⟩ := (StrSimplex.mem_graphInf_box _ _ _ z).1 hz
    exact ⟨h1, h2 0⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((y, (0, 0)), ⟨PUnit.unit, lineFrame 0⟩),
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨h1, ?_, rfl, rfl⟩, rfl⟩
    intro i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact h2

/-- The point at the level `1/2` as a framed morphism. -/
theorem exists_point : ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 (0 + 1)).obj (1 : ℕ)).obj
      (op level)) _⦋0⦌,
    p.1.1 0 = intervals 0 ∧
      GraphInf.support _ _ (p.1.2 0) = Total.toInf '' {x : Total 0 (0 + 1) 0 | x.2.1 0 = 1 / 2} := by
  suffices h : ∀ (k : Fin (0 + 1) → ℕ) (I : ∀ i, IntSimplex (k i) 0) (σ : PBordSimplex 0 0 (0 + 1) k 0),
      σ.I = I → ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0 (0 + 1) k 0,
        τ.I = I ∧ GraphInf.support _ _ τ.graphInf = Total.toInf '' σ.M by
    obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_gapPoint (1 / 2) (by norm_num) (by norm_num)
    have hk : (fun _ : Fin (0 + 1) => 1) = fun i => (level i).len :=
      funext fun i => by obtain rfl : i = 0 := Fin.fin_one_eq_zero i; rfl
    obtain ⟨σ', hI', hM'⟩ : ∃ σ' : PBordSimplex 0 0 (0 + 1) (fun i => (level i).len) 0,
        HEq σ'.I σ.I ∧ σ'.M = σ.M := by
      suffices h' : ∀ (k' : Fin (0 + 1) → ℕ), (fun _ : Fin (0 + 1) => 1) = k' →
          ∃ σ' : PBordSimplex 0 0 (0 + 1) k' 0, HEq σ'.I σ.I ∧ σ'.M = σ.M from h' _ hk
      rintro _ rfl
      exact ⟨σ, HEq.rfl, rfl⟩
    have hI'' : σ'.I 0 = intervals 0 := by
      have : σ'.I = intervals := eq_of_heq (hI'.trans (by
        rw [hI]
        refine Function.hfunext rfl fun i j h => ?_
        obtain rfl := eq_of_heq h
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        rfl))
      rw [this]
    obtain ⟨τ, hτI, hτ⟩ := h _ σ'.I σ' rfl
    exact ⟨⟨(σ'.I, fun _ => τ.graphInf), ⟨0, fun _ => ⟨τ, hτI, rfl⟩⟩, Subsingleton.pairwise⟩,
      hI'', hτ.trans (congrArg _ (hM'.trans hM))⟩
  intro k I σ hI
  exact ⟨StrSimplex.ofContinuous σ (fun _ => PUnit.unit) continuous_const
    (fun y =>
      haveI : Subsingleton (verticalSpace σ.M (y : Total 0 (0 + 1) 0)) :=
        Module.finrank_zero_iff.1 (σ.finrank_verticalSpace y.2)
      LinearEquiv.ofSubsingleton _ _)
    (continuous_of_const fun _ _ => congrArg _ (Subsingleton.elim _ _)), hI,
    StrSimplex.image_graphInf _⟩

/-- The point at the level `1/2`. -/
def gapPoint : (((PBordStrGamma (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 (0 + 1)).obj (1 : ℕ)).obj
      (op level)) _⦋0⦌ :=
  exists_point.choose

/-- The intervals of the point. -/
theorem intervals_gapPoint : gapPoint.1.1 0 = intervals 0 :=
  exists_point.choose_spec.1

/-- The manifold of the point. -/
theorem support_gapPoint : GraphInf.support _ _ (gapPoint.1.2 0) =
    Total.toInf '' {x : Total 0 (0 + 1) 0 | x.2.1 0 = 1 / 2} :=
  exists_point.choose_spec.2

end HigherBord.MorphismExamples
