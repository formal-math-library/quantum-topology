import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs


noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Isotopy

variable {Y₁ Y₂ : ExtendedSurface}

lemma isClosed_range_param (h1 : SurfTop) (h3 : CircTop) (j : Y₂.boundaryIndex) :
    IsClosed (range (Y₂.param j)) := by
  have := h3.1
  have := (h1 Y₂).2.1
  exact (isCompact_range ((h1 Y₂).2.2.2.2 j)).isClosed

lemma isotopy_param (h1 : SurfTop) (h3 : CircTop) {f g : Homeo Y₁ Y₂}
    (H : ContinuousMap.Homotopy (⟨f.toHomeomorph, f.toHomeomorph.continuous⟩ : C(_, _))
      ⟨g.toHomeomorph, g.toHomeomorph.continuous⟩)
    (hH : ∀ t, ∃ k : Homeo Y₁ Y₂, ∀ x, H (t, x) = k.toHomeomorph x) (i : Y₁.boundaryIndex) :
    ∃ j, ∀ t s, H (t, Y₁.param i s) = Y₂.param j s := by
  have : Finite Y₂.boundaryIndex := (h1 Y₂).2.2.2.1
  have hj : ∀ t, ∃ j, ∀ s, H (t, Y₁.param i s) = Y₂.param j s := fun t => by
    obtain ⟨k, hk⟩ := hH t
    obtain ⟨j, hj⟩ := k.map_param i
    exact ⟨j, fun s => by rw [hk, hj]⟩
  choose J hJ using hj
  let x₀ := Y₁.param i (vtx 0)
  have hc : Continuous fun t => H (t, x₀) := by fun_prop
  let T : Y₂.boundaryIndex → Set unitInterval :=
    fun j => (fun t => H (t, x₀)) ⁻¹' range (Y₂.param j)
  have hT : ∀ j, IsClosed (T j) := fun j => (isClosed_range_param h1 h3 j).preimage hc
  have hmem : ∀ t j, t ∈ T j ↔ J t = j := fun t j => by
    constructor
    · intro ht
      by_contra hne
      exact Set.disjoint_left.1 (Y₂.param_disjoint hne) ⟨vtx 0, (hJ t (vtx 0)).symm⟩ ht
    · rintro rfl
      exact ⟨vtx 0, (hJ t (vtx 0)).symm⟩
  have hcompl : (T (J 0))ᶜ = ⋃ j ∈ {j | j ≠ J 0}, T j := by
    ext t
    simp only [mem_compl_iff, hmem, mem_iUnion, exists_prop, exists_eq_right']
    rfl
  have hclopen : IsClopen (T (J 0)) := by
    refine ⟨hT _, ?_⟩
    rw [← isClosed_compl_iff, hcompl]
    exact (Set.toFinite _).isClosed_biUnion fun j _ => hT j
  have huniv := hclopen.eq_univ ⟨0, (hmem 0 _).2 rfl⟩
  refine ⟨J 0, fun t s => ?_⟩
  have ht : t ∈ T (J 0) := huniv ▸ mem_univ t
  rw [hJ t s, (hmem t _).1 ht]

end Isotopy

namespace Isotopy
theorem isoInv (h1 : SurfTop) (h2 : HomotopyInv (ZMod n)) (h3 : CircTop) : IsoInv n := by
  intro Y₁ Y₂ f g ⟨H, hH⟩
  have hpar : ∀ i t, f.toHomeomorph (Y₁.param i t) = g.toHomeomorph (Y₁.param i t) := by
    intro i t
    obtain ⟨j, hj⟩ := isotopy_param h1 h3 H hH i
    have h0 := hj 0 t
    have h1' := hj 1 t
    rw [H.apply_zero] at h0
    rw [H.apply_one] at h1'
    exact h0.trans h1'.symm
  refine ⟨hpar, fun l φ hφ => ?_⟩
  funext ρ
  have e : pull (homC g.toHomeomorph) ρ =
      pull (homC f.toHomeomorph) ρ + cob (fun x => ev ρ (H.evalAt x)) := (h2 _ _ _ _ H ρ).symm
  rw [res_apply, res_apply, e]
  have hw : wt n ⟨Y₁, l⟩ (fun x => ev ρ (H.evalAt x)) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun i => ?_
    obtain ⟨j, hj⟩ := isotopy_param h1 h3 H hH i
    have hu : ev ρ (H.evalAt (bp Y₁ i)) = 0 := by
      refine ev_const ρ _ fun t => ?_
      show H (t, Y₁.param i (vtx 0)) = f.toHomeomorph (Y₁.param i (vtx 0))
      rw [hj, ← hj 0 (vtx 0), H.apply_zero]
      rfl
    show chi n (l i).2 (ev ρ (H.evalAt (bp Y₁ i))) = 1
    rw [hu, chi_zero]
  rw [((mem_Vsp n).1 hφ).equiv, hw, one_mul]

end Isotopy

end DijkgraafWitten
