/-
A bounded piece has lifted pieces as fine as a given open covering.
-/
import Canon.Bridge.Proofs.AnnulusLemma.Star
import Canon.Bridge.Proofs.TorusTheorem.Homology.Polyhedron

/-!
# Fine lifted pieces

A bounded piece has, for each open covering, a triangulation such that the closed lifted simplices
that meet the carrier of a point lie over one set of the covering.

## Main results

* `AnnulusLemma.exists_isLiftedPiece_fine`
* `AnnulusLemma.exists_isLiftedPiece_near`: fine at two compact parts of the boundary.
-/

open Set Geometry
open scoped Manifold

noncomputable section

namespace AnnulusLemma

open TorusTheorem (IsBoundedPiece IsLiftedPiece carrier)
open Canon.SphereTheorem (liftedFaces)

attribute [local instance] TorusTheorem.pointOrder

/-- **Fine lifted pieces**: a bounded piece is a lifted piece in which the closed simplices with a
vertex in the carrier of a point lie over one set of a given open covering. -/
theorem exists_isLiftedPiece_fine {X : Type} [TopologicalSpace X] (hX : IsBoundedPiece X)
    {ι : Type*} (V : ι → Set X) (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : Canon.IsPLManifold (𝓡∂ 3) X) (T : Type)
      (_ : TopologicalSpace T) (p : T → X) (κ : Type) (_ : Fintype κ)
      (K : SimplicialComplex ℝ (κ → ℝ)) (ρ : (κ → ℝ) → X) (coord : X → κ → ℝ),
      IsLiftedPiece p K ρ coord ∧ ∀ z : T, ∃ i, p z ∈ V i ∧ ∀ a ∈ liftedFaces p K ρ,
        (∃ v ∈ a, v ∈ carrier p K ρ z) → ∀ x, carrier p K ρ x ⊆ a → p x ∈ V i := by
  classical
  obtain ⟨hc, hpl, T, hT, p, κ, hκ, K, ρ, coord, hP, hfine⟩ :=
    TorusTheorem.exists_isLiftedPiece hX V hVo hV
  refine ⟨hc, hpl, T, hT, p, κ, hκ, K, ρ, coord, hP, fun z => ?_⟩
  obtain ⟨r, hr, τ, hτ, y, hy, rfl⟩ :=
    hP.covered.exists_lift_through (z := z) (hP.image_space ▸ mem_univ (p z))
  have hy' := Canon.openFace_subset_convexHull r hy
  obtain ⟨i, hi⟩ := hfine y (K.convexHull_subset_space hr hy')
  obtain ⟨u₀, hu₀⟩ := K.nonempty_of_mem_faces hr
  refine ⟨i, hτ.2 y hy' ▸ hi r hr hy' r hr ⟨u₀, by simp [hu₀]⟩ (mem_image_of_mem ρ hy'), ?_⟩
  rintro _ ⟨s, hs, σ, hσ, rfl⟩ ⟨v, hva, hvz⟩ x hx
  rw [TorusTheorem.carrier_eq hP.covered hr hτ hy, Finset.mem_image] at hvz
  obtain ⟨u, hu, rfl⟩ := hvz
  obtain ⟨u', hu', he⟩ := Finset.mem_image.1 hva
  have hus : u ∈ s := by
    rwa [← hP.covered.coord_lift (hP.covered.subset hr) hτ (subset_convexHull ℝ _ hu), ← he,
      hP.covered.coord_lift (hP.covered.subset hs) hσ (subset_convexHull ℝ _ hu')]
  have hx' : x ∈ {x | carrier p K ρ x ⊆ s.image σ} := hx
  rw [TorusTheorem.setOf_carrier_subset_eq hP.covered hP.image_space hs hσ] at hx'
  obtain ⟨w, hw, rfl⟩ := hx'
  rw [hσ.2 w hw]
  exact hi r hr hy' s hs ⟨u, Finset.mem_inter.2 ⟨hu, hus⟩⟩ (mem_image_of_mem ρ hw)

/-- **A lifted piece fine at two parts of the boundary**: for compact `C₁`, `C₂` in disjoint open
parts `A₁`, `A₂` of the boundary, the boundary points of the closed simplices that meet the carrier
of a point over `C₁` lie over `A₁`, and likewise for `C₂`. -/
theorem exists_isLiftedPiece_near {X : Type} [TopologicalSpace X] (hX : IsBoundedPiece X)
    {C₁ C₂ A₁ A₂ : Set X} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂)
    (hA₁ : A₁ ⊆ Canon.manifoldBoundary 3 X) (hA₂ : A₂ ⊆ Canon.manifoldBoundary 3 X)
    (ho₁ : IsOpen (Subtype.val ⁻¹' A₁ : Set (Canon.manifoldBoundary 3 X)))
    (ho₂ : IsOpen (Subtype.val ⁻¹' A₂ : Set (Canon.manifoldBoundary 3 X)))
    (h₁ : C₁ ⊆ A₁) (h₂ : C₂ ⊆ A₂) (hd : Disjoint A₁ A₂) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : Canon.IsPLManifold (𝓡∂ 3) X) (T : Type)
      (_ : TopologicalSpace T) (p : T → X) (κ : Type) (_ : Fintype κ)
      (K : SimplicialComplex ℝ (κ → ℝ)) (ρ : (κ → ℝ) → X) (coord : X → κ → ℝ),
      IsLiftedPiece p K ρ coord ∧ ∀ z : T, ∀ a ∈ liftedFaces p K ρ,
        (∃ v ∈ a, v ∈ carrier p K ρ z) → ∀ x, carrier p K ρ x ⊆ a →
          p x ∈ Canon.manifoldBoundary 3 X →
            (p z ∈ C₁ → p x ∈ A₁) ∧ (p z ∈ C₂ → p x ∈ A₂) := by
  obtain ⟨O₁, hO₁, hOA₁⟩ := isOpen_induced_iff.1 ho₁
  obtain ⟨O₂, hO₂, hOA₂⟩ := isOpen_induced_iff.1 ho₂
  have := hX.isOrientableManifold.1.t2Space
  have hA : ∀ {A O : Set X}, (Subtype.val ⁻¹' O : Set (Canon.manifoldBoundary 3 X)) =
      Subtype.val ⁻¹' A → ∀ {x}, x ∈ Canon.manifoldBoundary 3 X → (x ∈ O ↔ x ∈ A) :=
    fun {A O} he {x} hx => Set.ext_iff.1 he ⟨x, hx⟩
  obtain ⟨hc, hpl, T, hT, p, κ, hκ, K, ρ, coord, hP, hfine⟩ := exists_isLiftedPiece_fine hX
    ![O₁, O₂, (C₁ ∪ C₂)ᶜ]
    (Fin.forall_fin_succ.2 ⟨hO₁, Fin.forall_fin_two.2
      ⟨hO₂, (hC₁.union hC₂).isClosed.isOpen_compl⟩⟩)
    (eq_univ_of_forall fun x => mem_iUnion.2 (by
      by_cases h : x ∈ C₁ ∪ C₂
      · rcases h with h | h
        · exact ⟨0, (hA hOA₁ (hA₁ (h₁ h))).2 (h₁ h)⟩
        · exact ⟨1, (hA hOA₂ (hA₂ (h₂ h))).2 (h₂ h)⟩
      · exact ⟨2, h⟩))
  refine ⟨hc, hpl, T, hT, p, κ, hκ, K, ρ, coord, hP, fun z a ha hv x hx hxB => ?_⟩
  obtain ⟨i, hzi, hi⟩ := hfine z
  have hxi := hi a ha hv x hx
  refine ⟨fun hz => ?_, fun hz => ?_⟩ <;> fin_cases i
  · exact (hA hOA₁ hxB).1 hxi
  · exact (hd.le_bot ⟨h₁ hz, (hA hOA₂ (hA₁ (h₁ hz))).1 hzi⟩).elim
  · exact (hzi (Or.inl hz)).elim
  · exact (hd.le_bot ⟨(hA hOA₁ (hA₂ (h₂ hz))).1 hzi, h₂ hz⟩).elim
  · exact (hA hOA₂ hxB).1 hxi
  · exact (hzi (Or.inr hz)).elim

end AnnulusLemma

end
