/-
Cutting an invariant surface along an invariant compressing disc.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.CutDisc
import Canon.Bridge.Proofs.SmithConjecture.Core.CutInjective

/-!
# The equivariant cut

A connected invariant surface which is injective off the axis, with an invariant compressing disc,
gives another such surface of larger Euler characteristic which meets the axis. Its Euler
characteristic is at most one unless it is two more than that of the old surface, and then it has
at least two more axis points.

## Main results

* `SmithConjecture.IsInvariantSurface.exists_cut`: the new surface.
-/

open Set Function Topology Geometry

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ} {P : E → ℝ} {S : Set E} {η r t : ℝ}

/-- **The equivariant cut.** Cutting a connected invariant surface injective off the axis along an
invariant compressing disc gives one with an axis point and larger Euler characteristic, at most
one unless two more, with at least two more axis points. -/
theorem IsInvariantSurface.exists_cut (hS : IsInvariantSurface K g p P S)
    (hSc : _root_.IsConnected S) (hinj : IsInjectiveOffAxis K.space g S) {χ : ℤ}
    (hχ : HasPLEulerChar S χ) (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) (hr : 0 < r) (hrη : r < η)
    (ht : t = r ∨ t = -r) {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    (hW : IsCellUnion L (outerPart K P η r S)) (hWm : IsPLManifoldSet 3 (outerPart K P η r S))
    (hWb : plBoundary 3 (outerPart K P η r S) =
      {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r} ∪
        plBoundary 3 K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r})
    {j : (Fin 2 → ℝ) → E} (hj : IsPLDiscIn (outerPart K P η r S) (bandRim K P η t S) j)
    (hess : IsEssential (bandRim K P η t S) (ContinuousMap.id _) (j '' plSphere 1))
    (hgD : g '' (j '' plBall 2) = j '' plBall 2) :
    ∃ (K' : SimplicialComplex ℝ E) (P' : E → ℝ) (S' : Set E) (χ' : ℤ),
      IsInvariantSurface K' g p P' S' ∧ IsSubdivision K' K ∧ _root_.IsConnected S' ∧
        IsInjectiveOffAxis K.space g S' ∧ HasPLEulerChar S' χ' ∧ χ < χ' ∧
        (S' ∩ axis K.space g).Nonempty ∧
        (χ' ≤ 1 ∨ χ' = χ + 2 ∧
          (S ∩ axis K.space g).ncard + 2 ≤ (S' ∩ axis K.space g).ncard) := by
  obtain ⟨K₂, L₂, h, j', q, η₂, r₂, hC⟩ :=
    hS.exists_isCutData hSc hinj hP hr hrη ht hL hW hWm hWb hj hess hgD
  obtain ⟨r₁, r₃, hr₁, hr₁η, hr₃, hr₃η, hI⟩ := hC.exists_widths_isInjectiveOffAxis hinj
  obtain ⟨K₄, L₄, h4, hsd, hLK, hLs, hLg, hB, hloc⟩ :=
    hC.exists_symmetric_collar hr₁ hr₁η hr₃ hr₃η
  obtain ⟨hbZ, hopen, hCg, χ', hχ', hlt, hcase⟩ := hC.exists_component hχ
  set Z := cutSurface K P S η t L₂ h j' η₂ r₂
  set b := levelFlow L₂ h q r₂
  set C := connectedComponentIn Z b
  obtain ⟨L', hL', hsub', -, hQ, hW'⟩ := hC.exists_cells
  have hCc : IsClosed C := (((hW'.inter ((hC.isCellUnion_rim.of_isSubdivision hsub').union hQ)
    ).connectedComponentIn b).isCompact hL').isClosed
  obtain ⟨hS', hS'c, hS'χ⟩ := hC.collarLevel_spec h4 hsd.space_eq hLK hLs hLg hB
    (connectedComponentIn_subset _ _) hCc hopen
    (isConnected_connectedComponentIn_iff.2 hbZ) hCg hχ'
  set S' := collarLevel L₄ Z C
  have hS'K : S' ⊆ K.space := fun y hy ↦ hC.space_subset (hLs.subset hy.1).1
  have hSK : S ⊆ K.space := fun y hy ↦ (hC.mem_level hy).1
  rw [← axis_eq_inter hSK]
  refine ⟨K₄, _, S', χ', hS', hsd, hS'c, hI K₄ L₄ h4 hsd.space_eq hLK hLs hB hloc b hbZ hopen,
    hS'χ, hlt, ?_, ?_⟩
  · obtain ⟨y, hy, -⟩ := IsCutData.exists_axis_over h4 hLK hLs hB (mem_connectedComponentIn hbZ) hbZ
      (hC.cap_mem_closure (.inl rfl))
    exact ⟨y, hy.1, hS'K hy.1, hy.2⟩
  · refine hcase.imp id fun ⟨he, hCZ⟩ ↦ ⟨he, ?_⟩
    rw [← axis_eq_inter hS'K]
    have hSZ : S' = collarLevel L₄ Z Z := congrArg (collarLevel L₄ Z) hCZ
    rw [hSZ]
    exact hC.ncard_add_two_le h4 hLK hLs hB (hSZ ▸ hS'.finite_axis)

end SmithConjecture
