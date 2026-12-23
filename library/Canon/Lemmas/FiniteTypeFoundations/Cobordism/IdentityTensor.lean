/-
The product of two products.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumHomology
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumModel
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism
import Canon.Lemmas.FiniteTypeFoundations.ProductModel

/-!
# Products side by side

## Main results

* `FiniteTypeFoundations.Cobordism.isTensor_identity`: `Id_g ⊗ Id_h = Id_(g+h)`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

/-- The products side by side are the product over the sum: `Id_g ⊗ Id_h = Id_(g+h)`. -/
theorem Cobordism.isTensor_identity (g h : ℕ) :
    Cobordism.IsTensor (Cobordism.identity g) (Cobordism.identity h)
      (Cobordism.identity (g + h)) := by
  let i : C(standardSurface g × Icc (-1 : ℝ) 1, standardSurface (g + h) × Icc (-1 : ℝ) 1) :=
    ⟨fun a => (sumLeft g h a.1, a.2), by fun_prop⟩
  let j : C(standardSurface h × Icc (-1 : ℝ) 1, standardSurface (g + h) × Icc (-1 : ℝ) 1) :=
    ⟨fun b => (sumRight g h b.1, b.2), by fun_prop⟩
  have hi : Function.Injective i := fun a b e =>
    Prod.ext (sumLeft_injective g h (congrArg Prod.fst e)) (congrArg Prod.snd e : _)
  have hj : Function.Injective j := fun a b e =>
    Prod.ext (sumRight_injective g h (congrArg Prod.fst e)) (congrArg Prod.snd e : _)
  have hside : ∀ (n : ℕ) (q : sideFaces),
      (((Cobordism.identity n).side q).1 : Space) = (q : Space) - (q : Space) 2 • vertical ∧
      (((Cobordism.identity n).side q).2 : ℝ) = (q : Space) 2 := fun n q => by
    refine ⟨?_, productHeight_side q.2⟩
    show (q : Space) - productHeight q • vertical = _
    rw [productHeight_side q.2]
  refine ⟨i, j, (i.continuous.isClosedEmbedding hi).isEmbedding,
    (j.continuous.isClosedEmbedding hj).isEmbedding, eq_univ_of_forall fun p => ?_,
    fun a b => ⟨fun e => ?_, ?_⟩, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun p q h0 h1 h2 => ?_, fun p q h0 h1 h2 => ?_⟩
  · rcases (range_sumLeft_union_range_sumRight g h).symm.subset (mem_univ p.1) with
      ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl ⟨(x, p.2), Prod.ext hx rfl⟩
    · exact Or.inr ⟨(x, p.2), Prod.ext hx rfl⟩
  · obtain ⟨ha, hb, e1, e2⟩ := (sumLeft_eq_sumRight_iff a.1 b.1).1 (congrArg Prod.fst e)
    have hz : (a.1 : Space) 2 = 0 :=
      (standardSurface_cases_height a.1).resolve_right (by rw [ha]; simp)
    have et : (a.2 : ℝ) = b.2 := congrArg Subtype.val (congrArg Prod.snd e)
    refine ⟨⟨(a.1 : Space) 1, abs_le.1 a.1.2.2.1⟩, a.2, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · exact Subtype.ext ((hside g _).1.trans (space_ext (by simp [rightFace, vertical, ha])
        (by simp [rightFace, vertical]) (by simp [rightFace, vertical, hz]))).symm
    · exact Subtype.ext ((hside g _).2.trans (by simp [rightFace])).symm
    · exact Subtype.ext ((hside h _).1.trans (space_ext (by simp [leftFace, vertical, hb])
        (by simp [leftFace, vertical, e1]) (by simp [leftFace, vertical, ← e2, hz]))).symm
    · exact Subtype.ext ((hside h _).2.trans (by simp [leftFace, et])).symm
  · rintro ⟨y, z, rfl, rfl⟩
    refine Prod.ext ((sumLeft_eq_sumRight_iff _ _).2 ⟨?_, ?_, ?_, ?_⟩) (Subtype.ext ?_)
    · rw [(hside g _).1]; simp [rightFace, vertical]
    · rw [(hside h _).1]; simp [leftFace, vertical]
    · rw [(hside g _).1, (hside h _).1]; simp [rightFace, leftFace, vertical]
    · rw [(hside g _).1, (hside h _).1]; simp [rightFace, leftFace, vertical]
    · exact ((hside g (rightFace y z)).2.trans (by rfl)).trans (hside h (leftFace y z)).2.symm
  · exact (productParam_top _).trans (congrArg i (productParam_top x)).symm
  · exact (productParam_top _).trans (congrArg j (productParam_top x)).symm
  · exact (productParam_bottom _).trans (congrArg i (productParam_bottom x)).symm
  · exact (productParam_bottom _).trans (congrArg j (productParam_bottom x)).symm
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [(hside _ p).1]
      refine Eq.trans ?_ (congrArg (leftPoint g h) (hside g q).1).symm
      refine space_ext ?_ (by simp [leftPoint, vertical, h1]) (by simp [leftPoint, vertical, h2])
      simp [leftPoint, vertical, h0, sideLeftCoord]
      ring
    · exact ((hside _ p).2.trans h2).trans (hside g q).2.symm
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [(hside _ p).1]
      refine Eq.trans ?_ (congrArg (rightPoint g h) (hside h q).1).symm
      refine space_ext ?_ (by simp [rightPoint, vertical, h1]) (by simp [rightPoint, vertical, h2])
      simp [rightPoint, vertical, h0, sideRightCoord]
      ring
    · exact ((hside _ p).2.trans h2).trans (hside h q).2.symm

end FiniteTypeFoundations

end
