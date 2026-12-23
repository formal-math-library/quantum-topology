/-
Two sums of the same cobordisms are homeomorphic compatibly with the boundary parametrisations.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumModel
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces

/-!
# Sums along the side are unique

Two spaces glued from homeomorphic pieces are homeomorphic, compatibly with the pieces, and the
parametrisation of the boundary of a sum is determined by those of the pieces.

## Main results

* `FiniteTypeFoundations.Cobordism.IsTensor.exists_homeomorph`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

/-- A map out of a Hausdorff space covered by embedded copies of two compact spaces is given by
maps of the two spaces which agree on the common points. -/
theorem exists_map_of_two_pieces {A B P X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace P] [TopologicalSpace X] [CompactSpace A] [CompactSpace B] [T2Space P]
    {i : C(A, P)} {j : C(B, P)} (hi : Function.Injective i) (hj : Function.Injective j)
    (hcov : range i ∪ range j = univ) (u : C(A, X)) (v : C(B, X))
    (huv : ∀ a b, i a = j b → u a = v b) :
    ∃ F : C(P, X), (∀ a, F (i a) = u a) ∧ ∀ b, F (j b) = v b := by
  have hs : Function.Surjective (Sum.elim i j) := fun z => by
    rcases hcov.symm.subset (mem_univ z) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩
  have hc : Continuous (Sum.elim i j) := i.continuous.sumElim j.continuous
  have hq : IsQuotientMap (Sum.elim i j) := hc.isClosedMap.isQuotientMap hc hs
  let q : C(A ⊕ B, P) := ⟨Sum.elim i j, hc⟩
  let w : C(A ⊕ B, X) := ⟨Sum.elim u v, u.continuous.sumElim v.continuous⟩
  have hw : Function.FactorsThrough w q := by
    rintro (a | a) (b | b) e <;> simp only [w, q, ContinuousMap.coe_mk, Sum.elim_inl,
      Sum.elim_inr] at e ⊢
    · rw [hi e]
    · exact huv a b e
    · exact (huv b a e.symm).symm
    · rw [hj e]
  have hq' : IsQuotientMap q := hq
  exact ⟨hq'.lift w hw, fun a => DFunLike.congr_fun (hq'.lift_comp w hw) (Sum.inl a),
    fun b => DFunLike.congr_fun (hq'.lift_comp w hw) (Sum.inr b)⟩

namespace Cobordism.IsTensor

variable {g f h k : ℕ} {M M' : Cobordism g f} {N N' : Cobordism h k}
  {P P' : Cobordism (g + h) (f + k)}

/-- **Sums of homeomorphic pieces are homeomorphic**, compatibly with the boundary
parametrisations. -/
theorem exists_homeomorph (hP : IsTensor M N P) (hP' : IsTensor M' N' P')
    (a : M.carrier ≃ₜ M'.carrier) (ha : ∀ p, a (M.param p) = M'.param p)
    (b : N.carrier ≃ₜ N'.carrier) (hb : ∀ p, b (N.param p) = N'.param p) :
    ∃ F : P.carrier ≃ₜ P'.carrier, ∀ p, F (P.param p) = P'.param p := by
  obtain ⟨i, j, hi, hj, hc, hm, t1, t2, b1, b2, s1, s2⟩ := hP
  obtain ⟨i', j', hi', hj', hc', hm', u1, u2, c1, c2, r1, r2⟩ := hP'
  have := M.compactSpace
  have := N.compactSpace
  have := M'.compactSpace
  have := N'.compactSpace
  have := P.isTopologicalManifold.2.1
  have := P'.isTopologicalManifold.2.1
  obtain ⟨F, F1, F2⟩ := exists_map_of_two_pieces hi.injective hj.injective hc
    (i'.comp (a : C(M.carrier, M'.carrier))) (j'.comp (b : C(N.carrier, N'.carrier)))
    fun x y e => by
      obtain ⟨y', z, rfl, rfl⟩ := (hm x y).1 e
      exact (hm' _ _).2 ⟨y', z, ha _, hb _⟩
  obtain ⟨G, G1, G2⟩ := exists_map_of_two_pieces hi'.injective hj'.injective hc'
    (i.comp (a.symm : C(M'.carrier, M.carrier))) (j.comp (b.symm : C(N'.carrier, N.carrier)))
    fun x y e => by
      obtain ⟨y', z, rfl, rfl⟩ := (hm' x y).1 e
      exact (hm _ _).2 ⟨y', z, a.symm_apply_eq.2 (ha _).symm, b.symm_apply_eq.2 (hb _).symm⟩
  refine ⟨⟨⟨F, G, fun x => ?_, fun x => ?_⟩, F.continuous, G.continuous⟩, fun p => ?_⟩
  · rcases hc.symm.subset (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> simp [F1, F2, G1, G2]
  · rcases hc'.symm.subset (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> simp [F1, F2, G1, G2]
  show F (P.param p) = P'.param p
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · show F (P.top x) = P'.top x
    rcases (range_sumLeft_union_range_sumRight g h).symm.subset (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [t1, F1, u1]; exact congrArg i' (ha _)
    · rw [t2, F2, u2]; exact congrArg j' (hb _)
  · show F (P.side x) = P'.side x
    rcases exists_sideLeftCoord_or_sideRightCoord g f h k x with
      ⟨q, h0, h1, h2⟩ | ⟨q, h0, h1, h2⟩
    · rw [s1 x q h0 h1 h2, F1, r1 x q h0 h1 h2]; exact congrArg i' (ha _)
    · rw [s2 x q h0 h1 h2, F2, r2 x q h0 h1 h2]; exact congrArg j' (hb _)
  · show F (P.bottom x) = P'.bottom x
    rcases (range_sumLeft_union_range_sumRight f k).symm.subset (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [b1, F1, c1]; exact congrArg i' (ha _)
    · rw [b2, F2, c2]; exact congrArg j' (hb _)

end Cobordism.IsTensor

end FiniteTypeFoundations

end
