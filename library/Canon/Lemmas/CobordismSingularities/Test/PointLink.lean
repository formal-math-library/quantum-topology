import Canon.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismSingularities.Test.PointCone

/-!
# The point at the end of the half-interval as a link

The box of any intervals at the origin of `ℝ^∞` with the frame of the half-interval is a point
as a link.

## Main results

* `CobordismSingularities.Test.isPointLink_of_box`: a shape with such boxes as links has only
  the point as link.
-/

open CategoryTheory Bundle HigherBord CobordismProgram

noncomputable section

namespace CobordismSingularities.Test

variable {n : ℕ}

/-- The linear isomorphism of an orthonormal basis sends coordinates to the combination of the
basis with these coefficients. -/
theorem repr_symm_trans_apply (u : Fin (n + 1) → ℝ) :
    ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans
        (halfIntervalFrame n).repr.symm.toLinearEquiv) u =
      ∑ i, u i • halfIntervalFrame n i :=
  ((halfIntervalFrame n).sum_repr_symm (WithLp.toLp 2 u)).symm

/-- A shape all whose links are labelled boxes with the frame of the half-interval at the origin
has only the point as link. -/
theorem isPointLink_of_box {X : SingularityShape (n + 1) 1} (hL : ∀ i x, X.IsLink i x)
    {k : Fin (n + 1) → ℕ} (I : ∀ i, IntSimplex (k i) 0)
    (g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hg : ∀ u, g u = ∑ i, u i • halfIntervalFrame n i)
    (hX : ∀ x, ∃ a : WithDiscreteTopology (X.Label _), X.link 0 x 0 =
      (fun z => (z.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) a z.2.snd)) ''
        (StrSimplex.box (F := EuclideanSpace ℝ (Fin (n + 1)))
          (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) I PUnit.unit g).graphInf) :
    IsPointLink X where
  isLink := hL
  mem x z hz := by
    obtain ⟨a, ha⟩ := hX x
    rw [ha] at hz
    obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hz
    have h0 : ∀ v : Fin 0 → ℝ, extendZero 0 v = 0 := fun v =>
      funext fun i => dif_neg (Nat.not_lt_zero i)
    exact ⟨h0 p.1.1.1, h0 p.1.2.1, hg p.1.2.2⟩
  exists_mem x u := by
    obtain ⟨a, ha⟩ := hX x
    obtain ⟨y, hy⟩ : (boxFamily I).Nonempty :=
      ⟨(fun i => ((I i).a 0 (ExtSimplex.vertex 0) + (I i).b (Fin.last _) (ExtSimplex.vertex 0)) / 2,
        ExtSimplex.vertex 0), fun i => by
          have := (I i).lt 0 (ExtSimplex.vertex 0)
          have := (I i).b_mono 0 (Fin.last _) (Fin.zero_le _) (ExtSimplex.vertex 0)
          constructor <;> linarith⟩
    let q : verticalBundle (PBordSimplex.box I).M :=
      ⟨((0, y), (0, u)), hy, by
        have h := verticalSpace_box I ((0, y) : Total 0 (n + 1) 0) hy
        exact h ▸ Submodule.mem_top⟩
    have hq : ((q.1.1.toInf, (extendZero 0 q.1.2.1, q.1.2.2)), TotalSpace.mk'
        (EuclideanSpace ℝ (Fin (n + 1))) a (g q.1.2.2)) ∈ X.link 0 x 0 := by
      rw [ha]
      exact ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨_, hq, rfl⟩

end CobordismSingularities.Test
