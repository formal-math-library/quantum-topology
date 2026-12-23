/-
Collars of the boundary of a triangulated 3-manifold absorbed.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Collar
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Lemmas.Triangulation.Realization

/-!
# A collar of the boundary of a triangulated 3-manifold

The realisation of a triangulation of a 3-manifold with boundary, raised by a small constant over
the boundary, is carried piecewise affinely onto the realisation, the top going to the boundary
below it and the points outside a given neighbourhood of the boundary being fixed; so is the
realisation onto the raised set.

## Main definitions

* `FieldTheoryResults.Orbifold.boundaryCoords`: the coordinates of the points of a subset.
* `FieldTheoryResults.Orbifold.raisedSet`: the realisation raised over it.

## Main results

* `FieldTheoryResults.Orbifold.exists_collarPush`: the two bijections.
-/

open Set Function Topology AbstractSimplicialComplex
open Geometry (SimplicialComplex)
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary IsPiecewiseAffineBijOn plBoundary)
open Canon.Ends (raised IsHeight)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X) (B : Set X)

/-- The coordinates of the points of a subset. -/
def boundaryCoords : Set (Fin T.numVertices → ℝ) :=
  Subtype.val '' (T.toHomeomorph ⁻¹' B)

/-- The realisation raised by `ε` over the coordinates of a subset. -/
def raisedSet (ε : ℝ) : Set ((Fin T.numVertices → ℝ) × ℝ) :=
  raised T.complex.stdRealization ((boundaryCoords T B).indicator fun _ => ε)

variable {T B}

/-- Membership in the coordinates of a subset. -/
theorem coe_mem_boundaryCoords {y : T.complex.stdRealization} :
    (y : Fin T.numVertices → ℝ) ∈ boundaryCoords T B ↔ T.toHomeomorph y ∈ B :=
  ⟨fun ⟨_, hz, e⟩ => Subtype.ext e ▸ hz, fun h => mem_image_of_mem _ h⟩

/-- The raised set is the base and the walls. -/
theorem mem_raisedSet {ε : ℝ} (hε : 0 ≤ ε) {p : (Fin T.numVertices → ℝ) × ℝ} :
    p ∈ raisedSet T B ε ↔ p.1 ∈ T.complex.stdRealization ∧ 0 ≤ p.2 ∧
      (p.2 = 0 ∨ p.1 ∈ boundaryCoords T B ∧ p.2 ≤ ε) := by
  refine and_congr_right fun _ => and_congr_right fun h0 => ?_
  by_cases h : p.1 ∈ boundaryCoords T B
  · simp only [indicator_of_mem h, h, true_and]
    exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ hε) id⟩
  · simp only [indicator_of_notMem h, h, false_and, or_false]
    exact ⟨fun h' => le_antisymm h' h0, fun e => e.le⟩

open Classical in
/-- **A collar absorbed.**  Raised by any small enough constant the realisation is piecewise
affinely the same, the top going to the boundary below it, the points outside a neighbourhood of
the boundary not moving. -/
theorem exists_collarPush (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hB : B = manifoldBoundary 3 X) {O : Set X} (hO : IsOpen O) (hBO : B ⊆ O) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ (g : (Fin T.numVertices → ℝ) × ℝ → Fin T.numVertices → ℝ)
        (G : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) × ℝ),
      IsPiecewiseAffineBijOn g (raisedSet T B ε) T.complex.stdRealization ∧
        IsPiecewiseAffineBijOn G T.complex.stdRealization (raisedSet T B ε) ∧
        InvOn G g (raisedSet T B ε) T.complex.stdRealization ∧
        (∀ z ∈ boundaryCoords T B, g (z, ε) = z) ∧
        ∀ y : T.complex.stdRealization, T.toHomeomorph y ∉ O → g (y.1, 0) = y.1 := by
  set K : SimplicialComplex ℝ (Fin T.numVertices → ℝ) :=
    (⟨T.numVertices, T.complex, T.toHomeomorph⟩ : Canon.Triangulation X).geometricComplex
  have hK : K.faces.Finite := Canon.Triangulation.finite_faces_geometricComplex _
  have hsp : K.space = T.complex.stdRealization := Canon.Triangulation.space_geometricComplex _
  let h : X ≃ₜ K.space := T.toHomeomorph.symm.trans (Homeomorph.setCongr hsp.symm)
  have hKX : IsTopologicalManifoldWithBoundary 3 K.space := hX.of_homeomorph h
  have hKpl : Canon.IsPLManifoldSet 3 K.space :=
    Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hKX
  have hbd : plBoundary 3 K.space = boundaryCoords T B := by
    ext z
    have key : ∀ x : X, (h x).1 ∈ plBoundary 3 K.space ↔ x ∈ B := fun x => by
      rw [Canon.mem_plBoundary_iff_mem_manifoldBoundary hKpl, ← Canon.image_manifoldBoundary h,
        h.injective.mem_set_image, hB]
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := h.surjective ⟨z, hz.1⟩
      exact ⟨T.toHomeomorph.symm x,
        show T.toHomeomorph _ ∈ B by
          rw [T.toHomeomorph.apply_symm_apply]
          exact (key x).1 (by rw [hx]; exact hz),
        congrArg Subtype.val hx⟩
    · rintro ⟨y, hy, rfl⟩
      have := (key (T.toHomeomorph y)).2 hy
      rw [show (h (T.toHomeomorph y)).1 = y.1 from
        congrArg Subtype.val (T.toHomeomorph.symm_apply_apply y)] at this
      exact this
  have hfb : (K.boundary 3).faces.Finite := hK.subset fun s hs => hs.1
  have hBc : IsCompact (boundaryCoords T B) := by
    rw [← hbd, Canon.GluingSpines.plBoundary_eq_space_boundary hK hKpl]
    exact hfb.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨V, hV, hVO⟩ := isOpen_induced_iff.1 (hO.preimage T.toHomeomorph.continuous)
  have hBV : boundaryCoords T B ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact hVO.ge (hBO hy)
  obtain ⟨ε₀, hε₀, hpush⟩ := Canon.Ends.exists_collar_push (n := 2) hK hBc hbd.ge hV hBV
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  have hδ : IsHeight 2 K.space (boundaryCoords T B)
      ((boundaryCoords T B).indicator fun _ => ε) :=
    ⟨fun z => indicator_nonneg (fun _ _ => hε.le) z, fun z hz => indicator_of_notMem hz _,
      (Canon.Ends.isPiecewiseAffineOn_const ε _).congr fun z hz =>
        indicator_of_mem (hbd.le hz) _⟩
  obtain ⟨g, hg, htop, hfix⟩ :=
    hpush _ hδ fun z => (indicator_le_self' (fun _ _ => hε.le) z).trans hεle
  rw [hsp] at hg
  -- the raised set is made of finitely many convex pieces
  let C : K.faces ⊕ (K.boundary 3).faces → Set ((Fin T.numVertices → ℝ) × ℝ) := Sum.elim
    (fun s => convexHull ℝ (((s : Finset (Fin T.numVertices → ℝ))) : Set (Fin T.numVertices → ℝ)) ×ˢ
      {0})
    fun s => convexHull ℝ (((s : Finset (Fin T.numVertices → ℝ))) : Set (Fin T.numVertices → ℝ)) ×ˢ
      Icc 0 ε
  have := hK.to_subtype
  have := hfb.to_subtype
  have hrs : raisedSet T B ε = ⋃ i, C i := by
    have hb : boundaryCoords T B = (K.boundary 3).space :=
      hbd.symm.trans (Canon.GluingSpines.plBoundary_eq_space_boundary hK hKpl)
    ext p
    rw [mem_raisedSet hε.le, mem_iUnion (s := C), Sum.exists]
    constructor
    · rintro ⟨hp, h0, e | ⟨hpB, hle⟩⟩
      · obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 (hsp.ge hp)
        exact Or.inl ⟨⟨s, hs⟩, hps, e⟩
      · obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 (hb.le hpB)
        exact Or.inr ⟨⟨s, hs⟩, hps, h0, hle⟩
    · rintro (⟨s, hps, e : p.2 = 0⟩ | ⟨s, hps, h0, hle⟩)
      · exact ⟨hsp.le (K.convexHull_subset_space s.2 hps), e.ge, Or.inl e⟩
      · have hpB := hb.ge ((K.boundary 3).convexHull_subset_space s.2 hps)
        exact ⟨hsp.le (hbd.ge hpB).1, h0, Or.inr ⟨hpB, hle⟩⟩
  obtain ⟨G, hG, hinv⟩ := Canon.Ends.exists_symm (C := C)
    (fun i => Sum.casesOn i (fun s => (convex_convexHull ℝ _).prod (convex_singleton 0))
      fun s => (convex_convexHull ℝ _).prod (convex_Icc 0 ε))
    (fun i => Sum.casesOn i
      (fun s => (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).prod isCompact_singleton)
      fun s => (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).prod isCompact_Icc) hrs hg
  refine ⟨g, G, hg, hG, hinv, fun z hz => ?_, fun y hy => hfix y.1 ⟨hsp.ge y.2, ?_⟩⟩
  · simpa [indicator_of_mem hz] using htop z (hbd.ge hz)
  · exact fun hyV => hy (hVO.le hyV)

end FieldTheoryResults.Orbifold
