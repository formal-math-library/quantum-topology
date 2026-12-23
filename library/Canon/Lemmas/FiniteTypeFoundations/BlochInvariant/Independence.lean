/-
The class of admissible data does not depend on the data.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.LocalClass
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Value
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.ValueLocal

/-!
# Independence of the admissible data

The relative classes of the chains of two admissible data agree at a point in open tetrahedra of
both, so they agree modulo the ends, and so do the classes of the data in the pre-Bloch group.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_point`: a point in the open tetrahedra
  of both and outside the ends.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.blochClass_mem_blochGroup`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.blochClass_eq`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree Filter CuspChains
  SingularSubdivision
  Finsupp
open scoped MatrixGroups

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

namespace AdmissibleData

/-- The points in open tetrahedra form an open set. -/
theorem isOpen_openCells [T2Space (CuspCompactification S.Γ)] (D : AdmissibleData S.Γ) :
    IsOpen D.openCells := by
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  set B := ⋃ t, D.imageSimplex t '' {x | ∃ k, x k = 0}
  have hB : IsClosed B := isClosed_iUnion_of_finite fun t => IsCompact.isClosed
    (IsCompact.image (IsClosed.isCompact (by
      simp only [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun k => isClosed_eq
        ((continuous_apply k).comp continuous_subtype_val) continuous_const))
      (D.imageSimplex t).continuous)
  suffices D.openCells = Bᶜ by rw [this]; exact hB.isOpen_compl
  refine Subset.antisymm ?_ fun y hy => ?_
  · intro y hy hyB
    obtain ⟨t, u, hu, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨s, x, ⟨k, hk⟩, hx⟩ := mem_iUnion.1 hyB
    rw [(D.eq_of_imageSimplex_eq hu hx).2,
      simplexRetract_apply (fun j => (mem_openSimplex_iff.1 hu j).le)] at hk
    exact (mem_openSimplex_iff.1 hu k).ne' hk
  · obtain ⟨z, rfl⟩ := D.homeo.surjective y
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
    have hx : ∀ k, 0 < x k := fun k => lt_of_le_of_ne (x.2.1 k) fun h =>
      hy (mem_iUnion.2 ⟨t, x, ⟨k, h.symm⟩, rfl⟩)
    obtain ⟨u, hu, rfl⟩ := exists_mem_openSimplex hx
    exact mem_iUnion.2 ⟨t, u, hu, rfl⟩

/-- The points in open tetrahedra are dense. -/
theorem dense_openCells (D : AdmissibleData S.Γ) : Dense D.openCells := by
  intro y
  obtain ⟨z, rfl⟩ := D.homeo.surjective y
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  have hmaps : MapsTo (D.imageSimplex t) {x : Splx 3 | ∀ k, 0 < x k} D.openCells := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := exists_mem_openSimplex hx
    exact mem_iUnion.2 ⟨t, u, hu, rfl⟩
  rw [show D.homeo (Quot.mk _ (t, x)) = D.imageSimplex t x from rfl]
  exact map_mem_closure (D.imageSimplex t).continuous
    (CompleteStructure.isPreconnected_and_dense_interior_stdSimplex.2 x) hmaps

end AdmissibleData

namespace CompleteStructure.IsCuspCoordinates

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- An open set of the manifold outside the ends. -/
theorem exists_isOpen_disjoint_ends (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ Disjoint V ((h.ballSystem hΓ).ends (projMap S)) := by
  let _ := cuspAction hΓ
  rcases isEmpty_or_nonempty S.Cusp with hE | ⟨⟨p⟩⟩
  · refine ⟨univ, isOpen_univ, ⟨S.proj (UpperHalfSpace.mk 0 1 one_pos), trivial⟩,
      univ_disjoint.2 ?_⟩
    rw [BallSystem.ends, iUnion_of_empty, image_empty]
  · set A := h.coord hΓ p
    refine ⟨S.proj '' ((fun q : UpperHalfSpace => A • q) '' {q | 1 < q.t ∧ q.t < 2}),
      S.proj_isCoveringMap.isLocalHomeomorph.isOpenMap _
        ((moebius A).toHomeomorph.isOpenMap _ ?_), ?_, Set.disjoint_left.2 ?_⟩
    · exact (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
    · exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _
        (show UpperHalfSpace.mk 0 (3 / 2) (by norm_num) ∈ {q : UpperHalfSpace | 1 < q.t ∧ q.t < 2}
          by constructor <;> norm_num [UpperHalfSpace.mk_t]))⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨x, hx, hxe⟩
      obtain ⟨r, hr⟩ := mem_iUnion.1 hx
      obtain ⟨γ, hγ, e⟩ := S.proj_eq_iff_exists_apply_eq.1 hxe
      have h1 : (⟨γ, hγ⟩ : S.Γ) • (A • q) ∈ h.above hΓ 2 r := by
        rw [show (⟨γ, hγ⟩ : S.Γ) • (A • q) = γ (A • q) from rfl]
        rw [e]; exact hr
      have h2 : A • q ∈ h.above hΓ 2 ((⟨γ, hγ⟩ : S.Γ)⁻¹ • r) :=
        (h.smul_mem_above hΓ 2 ⟨γ, hγ⟩ _ _).1 (by rwa [smul_inv_smul])
      have hp : A • q ∈ h.above hΓ 1 p := ⟨q, hq.1, rfl⟩
      rw [h.eq_of_mem_above hΓ one_le_two le_rfl h2 hp] at h2
      obtain ⟨q', hq', e'⟩ := h2
      rw [← smul_left_cancel A e'] at hq
      exact lt_asymm (show 2 < q'.t from hq') hq.2

/-- **A point in the open tetrahedra of two data and outside the ends.** -/
theorem exists_point (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D D' : AdmissibleData S.Γ) :
    letI := cuspAction hΓ
    ∃ p : UpperHalfSpace, S.proj p ∉ (h.ballSystem hΓ).ends (projMap S) ∧
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint p) ∈ D.openCells ∩ D'.openCells := by
  let _ := cuspAction hΓ
  have := h.t2Space_cuspCompactification hΓ
  obtain ⟨V, hV, hVne, hVd⟩ := h.exists_isOpen_disjoint_ends hΓ
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := (D.dense_openCells.inter_of_isOpen_left D'.dense_openCells
    D.isOpen_openCells).inter_open_nonempty _
    ((S.isOpenEmbedding_toCompactification hΓ).isOpenMap V hV) (hVne.image _)
  obtain ⟨p, rfl⟩ := S.proj_surj x
  exact ⟨p, Set.disjoint_left.1 hVd hx, S.toCompactification_proj p ▸ hy⟩

/-- **The class of admissible data lies in the Bloch group.** -/
theorem blochClass_mem_blochGroup (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) : D.idealization.blochClass ∈ PreBloch.blochGroup := by
  let _ := cuspAction hΓ
  obtain ⟨W, -, -, hW⟩ := h.exists_value hΓ
  exact (hW D).2.1

/-- The chain of the lifts in the compactification. -/
theorem push_chain (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) :
    letI := cuspAction hΓ
    push (h.hatProj hΓ) 3 (h.chain hΓ D) = D.imageChain := by
  simp only [chain, map_sum, push_single]
  exact Finset.sum_congr rfl fun t _ => congrArg (single · (D.sign t))
    (ContinuousMap.ext (h.mk_closedLift hΓ D.homeo.continuous D.idealization t))

/-- **The class does not depend on the admissible data.** -/
theorem blochClass_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D D' : AdmissibleData S.Γ) : D.idealization.blochClass = D'.idealization.blochClass := by
  let _ := cuspAction hΓ
  have := h.t2Space_cuspCompactification hΓ
  have : T2Space X := S.t2Space_quotient
  obtain ⟨W, hWe, hWb, hW⟩ := h.exists_value hΓ
  obtain ⟨hv, -, hcyc⟩ := hW D
  obtain ⟨hv', -, hcyc'⟩ := hW D'
  obtain ⟨p, hpe, hpD, hpD'⟩ := h.exists_point hΓ D D'
  obtain ⟨c, -, hc⟩ := exists_simplexClass
  obtain ⟨ν, hν, -⟩ := AdmissibleData.exists_class hΓ p
  obtain ⟨hb, hcl⟩ := D.relativeClass_image hc hpD rfl hν
  obtain ⟨hb', hcl'⟩ := D'.relativeClass_image hc hpD' rfl hν
  rw [← h.push_chain hΓ D] at hb hcl
  rw [← h.push_chain hΓ D'] at hb' hcl'
  rw [hv, hv']
  exact h.value_eq_of_relativeClass_eq hΓ W hWe hWb _ _ hcyc hcyc' hpe hb hb' (hcl.trans hcl'.symm)

end CompleteStructure.IsCuspCoordinates

end Hyperbolic
