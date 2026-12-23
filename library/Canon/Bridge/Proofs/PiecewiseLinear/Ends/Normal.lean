import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Induction
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalBound
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalGluing
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalTetrahedron
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SphereBase

/-!
# Connected levels in normal form

Over a surface which is not a sphere a connected level in normal form around the vertex has at most
the Euler characteristic of the base, and with equality bounds a cone at the vertex; a normal
sphere level with the base on the side of the vertex bounds a ball.

* `Canon.Ends.normalCase`: these conclusions.
-/

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LinearOrder E] {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop}

/-- A normal sphere level with the base on the side of the vertex bounds a ball. -/
theorem IsSignedSubdivision.isPLCell_nonnegSet_of_isNormal (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P False) (hn : IsNormal K₀ K v P)
    (hconn : TriangleSurface.IsConnected (levelSurface K P h.finite))
    (hL : eulerChar (baseTriangles K₀ v hK₀.finite) ≠ 2)
    (hχ : eulerChar (levelSurface K P h.finite) = 2) :
    IsPLCell 2 (nonnegSet K P) (levelSet K P) := by
  obtain ⟨ψ, hψ⟩ := h.exists_bijOn_plSphere hK₀ hconn hχ
  refine isPLCell_nonnegSet_of_avoid hK₀ h hψ fun s hs w hw hpw e he hve hec hwe ↦ ?_
  have hcard : (e.erase v).card = 2 := by rw [Finset.card_erase_of_mem hve, hec]
  obtain ⟨t, ht, het⟩ := hK₀.exists_triangle (e.erase v)
    (K₀.down_closed he (Finset.erase_subset v e) (Finset.card_pos.1 (by omega)))
    (Finset.notMem_erase v e)
  refine hpw.not_gt (h.neg_of_isNormal hK₀ hn hconn hL hχ (mem_edges.2 ⟨hcard, t, ht, het⟩)
    (K.down_closed hs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)) ?_)
  rwa [Finset.insert_erase hve]

/-- **The case of a normal level.** -/
theorem normalCase (K₀ : SimplicialComplex ℝ E) (v : E) : NormalCase K₀ v := by
  intro hK₀ K P pos h hL hn hconn
  refine ⟨fun hp ↦ ?_, fun hp ↦
    (h.congr (iff_false_intro hp)).isPLCell_nonnegSet_of_isNormal hK₀ hn hconn hL⟩
  have h' : IsSignedSubdivision K₀ K v P True := h.congr (iff_true_intro hp)
  refine ⟨h'.eulerChar_le_of_isNormal hK₀ hn hconn hL, fun heq ↦ ?_⟩
  obtain ⟨N, hN, hD⟩ := h'.exists_height_one_of_isNormal hK₀ hn hconn hL heq
  exact h'.isConeLike_of_cells hK₀ hN trivial hD fun t ht ↦
    h'.isPLCell_innerTetrahedron hK₀ trivial ht (hD t ht)

end Canon.Ends
