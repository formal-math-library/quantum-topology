import Canon.DefectTQFT.Orbifold.Sum
import Canon.Lemmas.DefectTQFT.Orbifold.SumTriangulation

/-!
# Tests of triangulations of disjoint unions

In a triangulation of a disjoint union the vertices of the two parts are different and those of
each part keep their order.
-/

noncomputable section

namespace DefectTQFT.SumSanity

open CategoryTheory MonoidalCategory AbstractSimplicialComplex Manifold AlgebraicTopology
open scoped Manifold ContDiff
open SumModel

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y}

/-- The corner of a triangulation at a vertex. -/
def corner {Z : Type} [TopologicalSpace Z] (T : TriangulationB Z) (v : Fin T.numVertices) :
    T.complex.stdRealization :=
  ⟨Pi.single v 1, Set.mem_iUnion₂.2
    ⟨{v}, T.singleton_mem v, single_mem_stdSimplex ℝ v, fun _ hi =>
      Pi.single_eq_of_ne (fun h => hi (Finset.mem_singleton.2 h)) 1⟩⟩

/-- The triangulation that puts the vertices of the first part before those of the second is made
of the two. -/
theorem isSum_sum (S : OrderedTriangulation (X ⊗ Y))
    (hS : S.toTriangulation = τ₁.toTriangulation.sum τ₂.toTriangulation) :
    ∃ f₁ f₂, S.IsSum τ₁ τ₂ f₁ f₂ := by
  obtain ⟨T, hC, sg, hF⟩ := S
  subst hS
  refine ⟨Fin.castAdd _, Fin.natAdd _, ⟨Fin.strictMono_castAdd _, Fin.strictMono_natAdd _,
    fun y => ?_, fun y => ?_⟩⟩
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T := τ₁.toTriangulation) (T' := τ₁.toTriangulation.sum τ₂.toTriangulation)
      (Fin.castAdd_injective _ τ₂.toTriangulation.numVertices)
      (fun t ht => Or.inl ⟨t, ht, Finset.map_eq_image _ _⟩) y
    have h : ∀ v, w.1 (Fin.castAdd _ v) = y.1 v := fun v =>
      (congrFun hw _).trans ((Fin.castAdd_injective _ _).extend_apply _ _ v)
    exact ⟨w, h, TriangulationB.sum_toHomeomorph_of_castAdd _ _ y w h⟩
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T := τ₂.toTriangulation) (T' := τ₁.toTriangulation.sum τ₂.toTriangulation)
      (Fin.natAdd_injective _ τ₁.toTriangulation.numVertices)
      (fun t ht => Or.inr ⟨t, ht, Finset.map_eq_image _ _⟩) y
    have h : ∀ v, w.1 (Fin.natAdd _ v) = y.1 v := fun v =>
      (congrFun hw _).trans ((Fin.natAdd_injective _ _).extend_apply _ _ v)
    exact ⟨w, h, TriangulationB.sum_toHomeomorph_of_natAdd _ _ y w h⟩

variable {τ : OrderedTriangulation (X ⊗ Y)}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

/-- No vertex belongs to both parts. -/
theorem ne_of_isSum (h : τ.IsSum τ₁ τ₂ f₁ f₂) (a : Fin τ₁.toTriangulation.numVertices)
    (b : Fin τ₂.toTriangulation.numVertices) : f₁ a ≠ f₂ b := fun he => by
  obtain ⟨y, hy, hy'⟩ := h.exists_left (corner _ a)
  obtain ⟨z, hz, hz'⟩ := h.exists_right (corner _ b)
  have hc : ∀ {Z : Type} [TopologicalSpace Z] (T : TriangulationB Z) (v : Fin T.numVertices)
      (p : T.complex.stdRealization), p.1 v = 1 → p = corner T v := by
    intro Z _ T v p hp
    obtain ⟨s, -, hps⟩ := Set.mem_iUnion₂.1 p.2
    refine Subtype.ext (funext fun i => ?_)
    show p.1 i = (Pi.single v 1 : _ → ℝ) i
    by_cases hi : i = v
    · subst hi
      rw [hp, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]
      have h1 := Finset.add_le_sum (f := p.1) (fun j _ => hps.1.1 j) (Finset.mem_univ v)
        (Finset.mem_univ i) (Ne.symm hi)
      rw [hp, hps.1.2] at h1
      linarith [hps.1.1 i]
  have hy1 : y.1 (f₁ a) = 1 := (hy a).trans (Pi.single_eq_same a 1)
  have hz1 : z.1 (f₁ a) = 1 := by rw [he]; exact (hz b).trans (Pi.single_eq_same b 1)
  rw [hc _ _ _ hy1, ← hc _ _ _ hz1, hz'] at hy'
  exact Sum.inr_ne_inl hy'

/-- Each of the two vertex maps keeps the order. -/
theorem lt_of_isSum (h : τ.IsSum τ₁ τ₂ f₁ f₂) {a b : Fin τ₁.toTriangulation.numVertices}
    (hab : a < b) : f₁ a < f₁ b :=
  h.strictMono_left hab

/-- The union of two positive points is made of their triangulations, and not by maps that send
both parts to one vertex. -/
theorem isSum_twoPoints :
    (∃ f₁ f₂, (sum PointModel.point PointModel.point).IsSum
      PointModel.point PointModel.point f₁ f₂) ∧
    ∀ f, ¬ (sum PointModel.point PointModel.point).IsSum
      PointModel.point PointModel.point f f :=
  ⟨isSum_sum _ rfl, fun _ h => ne_of_isSum h ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ rfl⟩

/-- The union of the exchanged points with a third is not made of their triangulations by maps
that would reverse the order of the first part. -/
theorem not_isSum_swapped :
    ¬ (sum (sum PointModel.point PointModel.point)
        PointModel.point).IsSum swappedPoints PointModel.point
      (fun v => Fin.castAdd 1 (Equiv.swap (⟨0, Nat.two_pos⟩ : Fin 2) ⟨1, Nat.one_lt_two⟩ v))
      (Fin.natAdd 2) := fun h =>
  absurd (h.strictMono_left
    (show (⟨0, Nat.two_pos⟩ : Fin 2) < ⟨1, Nat.one_lt_two⟩ from Nat.one_pos))
    (by decide)

end DefectTQFT.SumSanity

end
