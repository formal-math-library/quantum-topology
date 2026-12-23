import Canon.Lemmas.Bordism.Higher.FramedOneCount
import Canon.Lemmas.Bordism.Higher.FramedVertex
import Canon.Lemmas.Bordism.Higher.LinearAction

/-!
# Completions of the space of framed one-bordisms see the framings

The signed count of `Canon.Lemmas.Bordism.Higher.FramedOneCount` is `±1` at the unit interval
with either framing and `0` at the empty bordism. So in every `HigherBord.BordFr 1` the two
framed intervals, which have the same underlying bordism, are inequivalent objects, and neither is
equivalent to the empty object.

## Main results

* `HigherBord.BordFr.not_isEquivalentObj_signedVertex`: the points with the two framings are
  inequivalent.
* `HigherBord.PBordFr.forget_signedVertex`: they have the same underlying bordism.
-/

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace Bundle Set

noncomputable section

namespace HigherBord

namespace StableStrTuple

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n d l : ℕ} {k : Fin d → ℕ}

/-- Tuples of one family over the same bordism have entries over the same bordism. -/
theorem forget_entry_eq {p q : StableStrTuple F E n d 1 k l} (h : p.forget = q.forget) :
    p.entry.forget = q.entry.forget :=
  Subtype.ext (Prod.ext (congrArg (fun t => t.1.1) h :)
    (congrArg (fun t => t.1.2 0) h :))

end StableStrTuple

namespace PBordFr

/-- The unit interval framed in the direction of the sign `ε`, as an object of the space of framed
one-bordisms. -/
def signedVertex (ε : ℤˣ) : NUpleSimplicialSpace.Obj (PBordFr 1 1) :=
  StableStrTuple.entry (k := fun _ : Fin 1 => 0) (l := 0) (PBordFrGamma.signedPoint 1 ε)

/-- The count of a framed point is its sign. -/
theorem vertexCount_signedVertex (ε : ℤˣ) :
    vertexCount (op (zeroIndex 1)) (signedVertex ε) = ε := by
  refine (congrArg (PBordFrGamma.signedCount (k := fun _ => 0))
    (StableStrTuple.toTuple_entry (k := fun _ : Fin 1 => 0) (l := 0)
      (PBordFrGamma.signedPoint 1 ε))).trans ?_
  rw [PBordFrGamma.signedCount_eq_at (k := fun _ => 0)
    (PBordFrGamma.signedPoint 1 ε) (j := 0) (t := 1 / 2) (ExtSimplex.vertex 0)
    ⟨by show (0 : ℝ) < 1 / 2; norm_num, by show (1 : ℝ) / 2 < 1; norm_num⟩]
  have hmul : ∀ w : Fin 1 → ℝ,
      (firstSignMatrix 1 ε : Matrix (Fin 1) (Fin 1) ℝ).mulVec w 0 = ((ε : ℤ) : ℝ) * w 0 :=
    fun w => by simp [firstSignMatrix, Matrix.mulVec_diagonal]
  have hset : ∀ b : Bool, GraphInf.signedPoints ((PBordFrGamma.signedPoint 1 ε).1.2 0) (1 / 2)
      (ExtSimplex.vertex 0) b =
      {y | y = (0, fun _ => 1 / 2, ExtSimplex.vertex 0) ∧ HasSign b ((ε : ℤ) : ℝ)} := by
    intro b
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨ht, hs, z, hz, rfl, hsign⟩
      obtain ⟨h1, -, -, h4⟩ :=
        (PBordFrGamma.mem_reframe_point_graph 1 (firstSignMatrix 1 ε) z).1 hz
      refine ⟨Prod.ext h1 (Prod.ext (funext fun i => (congrArg _ (Fin.fin_one_eq_zero i)).trans ht)
        hs), ?_⟩
      have hp : LineGraph.product z = ((ε : ℤ) : ℝ) * z.1.2.2 0 ^ 2 := by
        rw [LineGraph.product, h4]
        show z.1.2.2 0 * (firstSignMatrix 1 ε : Matrix (Fin 1) (Fin 1) ℝ).mulVec z.1.2.2 0 = _
        rw [hmul]
        ring
      rw [hp] at hsign
      cases b
      · exact neg_of_mul_neg_left hsign (sq_nonneg _)
      · exact pos_of_mul_pos_left hsign (sq_nonneg _)
    · rintro ⟨rfl, hsign⟩
      refine ⟨rfl, rfl, (((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, fun _ => 1)),
        ⟨PUnit.unit, WithLp.toLp 2 fun _ => ((ε : ℤ) : ℝ)⟩),
        (PBordFrGamma.mem_reframe_point_graph 1 (firstSignMatrix 1 ε) _).2
          ⟨rfl, fun _ => by norm_num, rfl, ?_⟩, rfl, ?_⟩
      · refine congrArg (TotalSpace.mk PUnit.unit) (congrArg (WithLp.toLp 2) (funext fun i => ?_))
        rw [Fin.fin_one_eq_zero i, hmul, mul_one]
      · show HasSign b (1 * ((ε : ℤ) : ℝ))
        rwa [one_mul]
  rw [GraphInf.signedCount, hset, hset]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [HasSign, (zero_lt_one' ℝ).not_gt]

/-- The count of the empty bordism is zero. -/
theorem vertexCount_emptyVertex : vertexCount (op (zeroIndex 1)) (emptyVertex 1 1 _) = 0 := by
  have h : ∀ b t, GraphInf.signedPoints (l := 0) ∅ t (ExtSimplex.vertex 0) b = ∅ := fun b t =>
    Set.eq_empty_of_forall_notMem fun y hy => hy.2.2.choose_spec.1
  show GraphInf.signedCount ∅ _ _ = 0
  simp [GraphInf.signedCount, h]

/-- The two framed points have the same underlying bordism. -/
theorem forget_signedVertex (ε ε' : ℤˣ) :
    ((PBordFr.forget 1 1).app (op (zeroIndex 1))).app (op ⦋0⦌) (signedVertex ε) =
      ((PBordFr.forget 1 1).app (op (zeroIndex 1))).app (op ⦋0⦌) (signedVertex ε') := by
  exact StableStrTuple.forget_entry_eq (k := fun _ : Fin 1 => 0) (l := 0)
    ((StableStrTuple.forget_reframe (k := fun _ : Fin 1 => 0) (l := 0)
      (ContinuousMap.const (ExtSimplex 0) (firstSignMatrix 1 ε)) (PBordFrGamma.point 1)).trans
    (StableStrTuple.forget_reframe (k := fun _ : Fin 1 => 0) (l := 0)
      (ContinuousMap.const (ExtSimplex 0) (firstSignMatrix 1 ε')) (PBordFrGamma.point 1)).symm)

end PBordFr

namespace BordFr

/-- In a category of framed one-bordisms the points with the two framings are inequivalent
objects. -/
theorem not_isEquivalentObj_signedVertex (B : BordFr 1) :
    ¬ IsEquivalentObj B.obj (objMap B.incl (PBordFr.signedVertex 1))
      (objMap B.incl (PBordFr.signedVertex (-1))) := fun h => by
  have e := (PBordFr.vertexCount_signedVertex 1).symm.trans
    ((PBordFr.signedCount_eq_of_isEquivalentObj B _ _ h).trans
      (PBordFr.vertexCount_signedVertex (-1)))
  simp at e

/-- In a category of framed one-bordisms neither framed point is equivalent to the empty
object. -/
theorem not_isEquivalentObj_emptyVertex_signedVertex (B : BordFr 1) (ε : ℤˣ) :
    ¬ IsEquivalentObj B.obj (objMap B.incl (PBordFr.emptyVertex 1 1 _))
      (objMap B.incl (PBordFr.signedVertex ε)) := fun h => by
  exact ε.ne_zero ((PBordFr.vertexCount_emptyVertex.symm.trans
    ((PBordFr.signedCount_eq_of_isEquivalentObj B _ _ h).trans
      (PBordFr.vertexCount_signedVertex ε))).symm)

end BordFr

end HigherBord
