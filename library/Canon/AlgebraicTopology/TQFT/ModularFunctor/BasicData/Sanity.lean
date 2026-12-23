import Canon.AlgebraicTopology.TQFT.ModularFunctor.BasicData
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Model.Sanity

/-!
# Tests for the union of the seams of a standard surface

The union is compact, meets the boundary in exactly the `2 n` ends prescribed by the angle, and is
an interval on the disc and two disjoint arcs on the annulus.
-/

namespace ModularFunctor.StandardSurface.Seams

open Set Topology

variable {n : ℕ} {Q : StandardSurface n}

/-- Both ends on the circle numbered `j` belong to the seams: the one of angle `ε` and the one of
angle `-ε`. -/
theorem ends_mem_support (S : Q.Seams) (j : Fin n) :
    Q.param (Q.numbering j) (Q.circle.symm (Circle.exp S.angle)) ∈ S.support ∧
      Q.param (Q.numbering j) (Q.circle.symm (Circle.exp (-S.angle))) ∈ S.support := by
  refine ⟨?_, ?_⟩
  · rw [← S.seam_zero j]
    exact mem_iUnion.2 ⟨j, 0, rfl⟩
  · obtain ⟨k, rfl⟩ := (finRotate n).surjective j
    rw [← S.seam_one k]
    exact mem_iUnion.2 ⟨k, 1, rfl⟩

/-- A boundary point lies on the seams exactly if its angle on its circle is `ε` or `-ε`. -/
theorem param_mem_support_iff (S : Q.Seams) (j : Fin n) (w : Circle) :
    Q.param (Q.numbering j) (Q.circle.symm w) ∈ S.support ↔
      w = Circle.exp S.angle ∨ w = Circle.exp (-S.angle) := by
  have same : ∀ (k : Fin n) (v : Circle),
      Q.param (Q.numbering k) (Q.circle.symm v) = Q.param (Q.numbering j) (Q.circle.symm w) →
      v = w := by
    intro k v h
    have hk : k = j := by
      by_contra hne
      exact Set.disjoint_left.1 (Q.param_disjoint (Q.numbering.injective.ne hne)) ⟨_, h⟩ ⟨_, rfl⟩
    subst hk
    exact Q.circle.symm.injective (Q.param_injective _ h)
  constructor
  · intro h
    obtain ⟨k, t, ht⟩ := mem_iUnion.1 h
    rcases S.seam_interior k t _ _ ht with rfl | rfl
    · exact .inl (same k _ ((S.seam_zero k).symm.trans ht)).symm
    · exact .inr (same _ _ ((S.seam_one k).symm.trans ht)).symm
  · rintro (rfl | rfl)
    · exact (ends_mem_support S j).1
    · exact (ends_mem_support S j).2

/-- The union of the seams is compact. -/
theorem isCompact_support (S : Q.Seams) : IsCompact S.support :=
  isCompact_iUnion fun j => isCompact_range (S.seam j).continuous

/-- On the disc the seams form one arc: their union is homeomorphic to the interval. -/
theorem nonempty_homeomorph_support_disc {D : StandardSurface 1} (S : D.Seams) :
    Nonempty (S.support ≃ₜ unitInterval) := by
  have h : S.support = range (S.seam 0) := by
    ext x
    simp [support, Fin.exists_fin_one]
  exact ⟨(Homeomorph.setCongr h).trans (S.isEmbedding 0).toHomeomorph.symm⟩

/-- On the annulus the union is not connected: the two seams separate it. -/
theorem not_isConnected_support_annulus {A : StandardSurface 2} (S : A.Seams) :
    ¬ IsPreconnected S.support := by
  intro h
  have : T2Space A.carrier := A.chart.symm.t2Space
  have hc : ∀ j, IsClosed (range (S.seam j)) := fun j =>
    (isCompact_range (S.seam j).continuous).isClosed
  have hcov : S.support ⊆ range (S.seam 0) ∪ range (S.seam 1) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    fin_cases j
    · exact .inl hj
    · exact .inr hj
  obtain ⟨x, -, hx0, hx1⟩ := isPreconnected_closed_iff.1 h _ _ (hc 0) (hc 1) hcov
    ⟨_, mem_iUnion.2 ⟨0, 0, rfl⟩, ⟨0, rfl⟩⟩ ⟨_, mem_iUnion.2 ⟨1, 0, rfl⟩, ⟨0, rfl⟩⟩
  exact Set.disjoint_left.1 (S.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1)) hx0 hx1

/-- Some disc, annulus or other standard surface with at least one hole has seams whose union is
non-empty and misses the base point of every boundary circle. -/
theorem exists_support_proper (n : ℕ) : ∃ (Q : StandardSurface (n + 1)) (S : Q.Seams),
    S.support.Nonempty ∧
      ∀ j, Q.param (Q.numbering j) (Q.circle.symm 1) ∉ S.support := by
  obtain ⟨Q, ⟨S⟩⟩ := exists_seams n
  refine ⟨Q, S, ⟨_, (ends_mem_support S 0).1⟩, fun j h => ?_⟩
  have hs : 0 < Real.sin S.angle := Real.sin_pos_of_mem_Ioo S.angle_mem
  have e : Circle.exp S.angle = 1 := by
    rcases (param_mem_support_iff S j 1).1 h with e | e
    · exact e.symm
    · rw [Circle.exp_neg] at e
      exact inv_eq_one.1 e.symm
  have := congrArg (fun z : Circle => (z : ℂ).im) e
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at this
  linarith

end ModularFunctor.StandardSurface.Seams
