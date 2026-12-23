/-
The tetrahedra of a subdivision of an oriented complex.
-/
import Canon.Lemmas.ComparisonTheorems.OrientedPL.Subdivision
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Topology.PiecewiseLinear.PiecewiseLinearMap

/-!
# The tetrahedra of a subdivision

A finite subdivision of a three-dimensional oriented complex has a tetrahedron, which lies in one of
the complex.
-/

open Geometry.SimplicialComplex FurtherNotions.OrientedPL

namespace ComparisonTheorems.OrientedPL

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

/-- A finite subdivision of an oriented complex that has a tetrahedron has a tetrahedron too, and it
lies in the tetrahedron of a positive ordering. -/
theorem exists_card_eq_four (hP : K.IsOrientation P) (hne : P.Nonempty)
    {T : Geometry.SimplicialComplex ℝ (V →₀ ℝ)} (hT : T.space = K.realization.space)
    (hfin : T.faces.Finite) (hTK : T.IsSimplexwiseLinear K.realization (Equiv.setCongr hT)) :
    ∃ v ∈ P, ∃ s ∈ T.faces, s.card = 4 ∧ convexHull ℝ (s : Set (V →₀ ℝ)) ⊆
      convexHull ℝ (Set.range fun i => Finsupp.single (v i) 1) := by
  by_contra! h
  have hsub : ∀ s ∈ T.faces, ∃ t ∈ K.realization.faces,
      convexHull ℝ (s : Set (V →₀ ℝ)) ⊆ convexHull ℝ (t : Set (V →₀ ℝ)) := fun s hs => by
    obtain ⟨t, ht, a, ha⟩ := hTK s hs
    refine ⟨t, ht, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := ha ⟨x, convexHull_subset_space hs hx⟩ hx
    rw [show x = a x from h1]
    exact h2
  -- without a tetrahedron the identity would preserve any two orientations
  have hid : K.realization.IsPLMap fun x => (x : V →₀ ℝ) :=
    ⟨hP.2.2.2.1.image _, K.realization, hP.2.2.2.1.image _, rfl,
      fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩
  have key : ∀ {Q}, K.IsOrientation Q →
      IsOrientationPreserving
        (⟨Equiv.refl _, hid, hid⟩ : PLEquiv K.realization K.realization) P Q :=
    fun hQ => (isOrientationPreserving_iff hP hQ hfin hT hsub fun s hs =>
      let ⟨t, ht, hst⟩ := hsub s hs
      ⟨t, ht, AffineMap.id ℝ _, fun x hx => ⟨rfl, hst hx⟩⟩).2 fun v hv w hw q hq hqT hqv _ => by
        refine absurd (convexHull_min ?_ (convex_convexHull ℝ _)) (h v hv _ hqT ?_)
        · intro x hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
          have hv' : Set.range (fun i => Finsupp.single (v i) (1 : ℝ)) =
              (((Finset.univ.image v).image fun i => Finsupp.single i (1 : ℝ) : Finset _) :
                Set (V →₀ ℝ)) := by
            rw [Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ,
              ← Set.range_comp]
            rfl
          obtain ⟨-, -, h0, -, -⟩ := (mem_space_onFinsupp K _).1 (q i).2
          rw [hv', mem_convexHull_image_single]
          have h1 : ∀ y ∉ Finset.univ.image v, (q i : V →₀ ℝ) y = 0 := fun y hy =>
            hqv i y fun h => hy (by simpa using h)
          exact ⟨h0, (total_eq_sum h1).symm.trans (total_eq_one (q i).2), h1⟩
        · rw [Finset.card_image_of_injective _ fun i j hij => hq (Subtype.ext hij)]
          simp
  obtain ⟨v, hv⟩ := hne
  exact ((key hP).unique hP hP hP.opposite (key hP.opposite) ▸ hv :
    v ∈ {v | Function.Injective v ∧ Finset.univ.image v ∈ K.faces ∧ v ∉ P}).2.2 hv

end ComparisonTheorems.OrientedPL
