import Canon.Lemmas.Bordism.Torus.StructuredRestrict
import Canon.Lemmas.HigherCat.TwoFold.Tuples

/-!
# A manifold in two open pieces

## Main results

* `HigherBord.StructuredSubset.invHor_cell_of_pieces`: a 1-morphism whose part over the box lies
  in two disjoint open pieces with invertible values has an invertible value.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff
open TensorCat

namespace HigherBord.StructuredSubset

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n a b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A piece of a partition into two open pieces fits. -/
theorem Fits.restrict_piece {N : StructuredSubset F E n V} {f : V → Fin (1 + 1) → ℝ}
    {I : Cuts a b} (h : N.Fits f I) {O O' : Set V} (hO : IsOpen O) (hO' : IsOpen O')
    (hdisj : Disjoint O O') (hcov : N.carrier ⊆ O ∪ O') : (N.restrict O hO).Fits f I := by
  obtain ⟨⟨K, hKM, hK, hK'⟩, ht⟩ := h
  refine ⟨⟨K ∩ O'ᶜ, fun v hv => ⟨hKM hv.1, (hcov (hKM hv.1)).resolve_right hv.2⟩,
    hK.inter_right hO'.isClosed_compl,
    fun v hv hv' => ⟨hK' v hv.1 hv', Set.disjoint_left.1 hdisj hv.2⟩⟩,
    fun i j v hv hv' ha hb w => ?_⟩
  obtain ⟨u, hu, hui⟩ := ht i j v hv.1 hv' ha hb w
  exact ⟨u, (tangentSpace_inter_of_isOpen hO hv.2).symm ▸ hu, hui⟩

variable [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **A 1-morphism in two pieces with invertible values has an invertible value.** -/
theorem invHor_cell_of_pieces (hC : IsSymmetricMonoidalComplete C) (N : StructuredSubset F E n V)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts 1 0} (h : N.Fits f I)
    (O : Fin 2 → Set V) (hO : ∀ β, IsOpen (O β)) (hdisj : Disjoint (O 0) (O 1))
    (hcov : ∀ v ∈ N.carrier, I.InBox (f v) → v ∈ O 0 ∪ O 1)
    (h' : ∀ β, (N.restrict (O β) (hO β)).Fits f I)
    (hinv : ∀ β, InvHor C Z ((N.restrict (O β) (hO β)).cell f hf I (h' β))) :
    InvHor C Z (N.cell f hf I h) := by
  have hd : Pairwise (Disjoint on fun β => (N.restrict (O β) (hO β)).carrier) := by
    intro β β' hne
    have : Disjoint (O β) (O β') := by
      fin_cases β <;> fin_cases β'
      exacts [absurd rfl hne, hdisj, hdisj.symm, absurd rfl hne]
    exact this.mono inter_subset_right inter_subset_right
  have hle : ∀ β (v : (N.restrict (O β) (hO β)).carrier)
      (u : tangentSpace (N.restrict (O β) (hO β)).carrier (v : V)),
      (u : V) ∈ tangentSpace N.carrier (v : V) := fun β v u =>
    (tangentSpace_inter_of_isOpen (hO β) v.2.2 :
      tangentSpace (N.carrier ∩ O β) (v : V) = _) ▸ u.2
  rw [← push_tupleCell (fun β => N.restrict (O β) (hO β)) hf h' hd foldMorphism N h
    (fun v hv hb => (hcov v hv hb).elim (fun h0 => ⟨0, rfl, hv, h0⟩) fun h1 => ⟨1, rfl, hv, h1⟩)
    (fun β _ v u => ⟨⟨v, v.2.1⟩, ⟨u, hle β v u⟩, rfl, rfl,
      (N.total_restrict (hO β) (u' := ⟨(u : V), hle β v u⟩) rfl).symm⟩)]
  refine invHor_push hC _ _ fun β => ?_
  rw [push_tupleCell (fun β => N.restrict (O β) (hO β)) hf h' hd _
    (N.restrict (O β) (hO β)) (h' β)
    (fun v hv _ => ⟨β, by fin_cases β <;> rfl, hv⟩)
    (fun β' hβ' v u => by
      obtain rfl : β' = β := by revert hβ'; fin_cases β <;> fin_cases β' <;> decide
      exact ⟨v, u, rfl, rfl, rfl⟩)]
  exact hinv β

end HigherBord.StructuredSubset
