import Canon.Lemmas.NormalSurface.Gluing.PieceTypes
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Lemmas.NormalSurfaces.Tube.Parallel
import Canon.Lemmas.TopManifold.Closed

/-!
# Normal surfaces are surfaces

A normal surface of a gluing of tetrahedra is defined as a subset that consists of triangles and
squares in each tetrahedron, an almost normal one in the octagon-only sense as a subset with one
octagon more.  For finitely many tetrahedra such a subset is a closed surface.
-/

open Set NormalSurface NormalSurfaces

namespace TetrahedralGluing.Checks

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {S : Set g.space}

/-- A subset that consists of finitely many disjoint normal discs and octagons in each tetrahedron
is a closed surface. -/
theorem isClosedManifold_of_pieces (h : ∀ t, ∃ F : Set (Set (stdSimplex ℝ (Fin 4))),
    F.Finite ∧ F.PairwiseDisjoint id ∧ (∀ D ∈ F, IsNormalDisc D ∨ IsOctagon D) ∧
      ⋃₀ F = g.tetrahedronPart t S) : TopManifold.IsClosedManifold 2 S := by
  classical
  choose F hfin hdisj hD hU using h
  have hty (D : Set (stdSimplex ℝ (Fin 4))) :
      ∃ k, IsNormalDisc D ∨ IsOctagon D → IsPieceOfType k D := by
    by_cases hD : IsNormalDisc D ∨ IsOctagon D
    · rcases hD with hD | hD
      · exact ⟨_, fun _ => hD.exists_isPieceOfType.choose_spec⟩
      · exact ⟨_, fun _ => hD.exists_isPieceOfType.choose_spec⟩
    · exact ⟨0, fun h => absurd h hD⟩
  choose ty hty using hty
  have hx := g.exists_hasPieceCoordinates_of_pieces (S := S) (fun t => (hfin t).toFinset)
    (fun _ => ty) (fun t D h => hty D (hD t D ((hfin t).mem_toFinset.1 h)))
    (fun t => by simpa using hdisj t) fun t => by rw [← hU t, sUnion_eq_biUnion]; simp
  have := g.t2Space_space
  have : CompactSpace S := by
    refine isCompact_iff_compactSpace.1 ?_
    have hS : S = ⋃ t, (fun x => Quot.mk g.Glued ⟨t, x⟩) '' g.tetrahedronPart t S := by
      ext p
      obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep p
      simp only [mem_iUnion]
      exact ⟨fun h => ⟨t, x, h, rfl⟩, fun ⟨t', x', h, e⟩ => e ▸ h⟩
    rw [hS]
    refine isCompact_iUnion fun t => IsCompact.image ?_ (continuous_quot_mk.comp continuous_sigmaMk)
    rw [← hU t, sUnion_eq_biUnion]
    exact ((hfin t).isClosed_biUnion fun D h => (hD t D h).elim
      IsNormalDisc.isClosed IsOctagon.isClosed).isCompact
  refine TopManifold.isClosedManifold_of_compactSpace fun z => ?_
  obtain ⟨e, he⟩ := exists_planeChart_of_hasPieceCoordinates hx z
  exact ⟨e.symm.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph, he⟩

/-- **A normal surface is a closed surface.** -/
theorem isClosedManifold_of_isNormalSurface (h : g.IsNormalSurface S) :
    TopManifold.IsClosedManifold 2 S :=
  isClosedManifold_of_pieces fun t => by
    obtain ⟨F, hfin, hdisj, hD, hU⟩ := h t
    exact ⟨F, hfin, hdisj, fun D h => Or.inl (hD D h), hU⟩

/-- **An almost normal surface with an octagon is a closed surface.** -/
theorem isClosedManifold_of_isOctagonalAlmostNormalSurface
    (h : g.IsOctagonalAlmostNormalSurface S) : TopManifold.IsClosedManifold 2 S := by
  obtain ⟨t₀, A, B, hA, ⟨F, hfin, hdisj, hD, rfl⟩, hAB, hU, hrest⟩ := h
  refine isClosedManifold_of_pieces fun t => ?_
  by_cases ht : t = t₀
  · subst ht
    refine ⟨insert A F, hfin.insert A, ?_, ?_, by rw [sUnion_insert, hU]⟩
    · refine hdisj.insert fun D hD _ => hAB.mono_right (subset_sUnion_of_mem hD)
    · rintro D (rfl | h)
      exacts [Or.inr hA, Or.inl (hD D h)]
  · obtain ⟨F, hfin, hdisj, hD, hU⟩ := hrest t ht
    exact ⟨F, hfin, hdisj, fun D h => Or.inl (hD D h), hU⟩

end TetrahedralGluing.Checks
