/-
A cell that falls into two pieces.
-/
import Canon.Lemmas.Bordism.Torus.InvertibleClosed
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# A cell that falls into two pieces

When the part of a manifold over the box of a cell lies in two disjoint open sets, each cut down
to a closed subset, the cell is the union of the tuple of the two restrictions; so its value is an
invertible 2-morphism when those of the restrictions are.

## Main results

* `HigherBord.StructuredSubset.invVert_cell_of_two_pieces`: this union.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n a b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace StructuredSubset

/-- The restriction to an open set fits as soon as the part over the box of that restriction lies
in a closed subset of the open set. -/
theorem Fits.restrict_of_subset {N : StructuredSubset F E n V} {f : V → Fin (1 + 1) → ℝ}
    {I : Cuts a b} (h : N.Fits f I) {O : Set V} (hO : IsOpen O) {K : Set V} (hK : IsClosed K)
    (hKO : K ⊆ O) (hbox : ∀ v ∈ N.carrier ∩ O, I.InBox (f v) → v ∈ K) :
    (N.restrict O hO).Fits f I := by
  obtain ⟨⟨C, hCM, hC, hC'⟩, ht⟩ := h
  refine ⟨⟨C ∩ K, fun v hv => ⟨hCM hv.1, hKO hv.2⟩, hC.inter_right hK,
    fun v hv hv' => ⟨hC' v hv.1 hv', hbox v hv hv'⟩⟩, fun i j v hv hv' ha hb w => ?_⟩
  obtain ⟨u, hu, hui⟩ := ht i j v hv.1 hv' ha hb w
  exact ⟨u, (tangentSpace_inter_of_isOpen hO hv.2).symm ▸ hu, hui⟩

variable [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **Two pieces.**  A cell whose part over the box lies in two disjoint open sets has an
invertible value when its two restrictions have. -/
theorem invVert_cell_of_two_pieces (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts a 1}
    (h : N.Fits f I) {U₁ U₂ : Set V} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hU : Disjoint (N.carrier ∩ U₁) (N.carrier ∩ U₂))
    (hbox : ∀ v ∈ N.carrier, I.InBox (f v) → v ∈ U₁ ∪ U₂)
    (h₁ : (N.restrict U₁ hU₁).Fits f I) (h₂ : (N.restrict U₂ hU₂).Fits f I)
    (hi₁ : InvVert C Z ((N.restrict U₁ hU₁).cell f hf I h₁))
    (hi₂ : InvVert C Z ((N.restrict U₂ hU₂).cell f hf I h₂)) :
    InvVert C Z (N.cell f hf I h) := by
  obtain ⟨P, hP₀, hP₁⟩ : ∃ P : Fin 2 → StructuredSubset F E n V,
      P 0 = N.restrict U₁ hU₁ ∧ P 1 = N.restrict U₂ hU₂ :=
    ⟨![N.restrict U₁ hU₁, N.restrict U₂ hU₂], rfl, rfl⟩
  have hP : ∀ β, (P β).Fits f I := Fin.forall_fin_two.2 ⟨hP₀ ▸ h₁, hP₁ ▸ h₂⟩
  have hc₀ : (P 0).carrier = N.carrier ∩ U₁ := congrArg carrier hP₀
  have hc₁ : (P 1).carrier = N.carrier ∩ U₂ := congrArg carrier hP₁
  have hd : Disjoint (P 0).carrier (P 1).carrier := by
    rw [hc₀, hc₁]
    exact hU
  have hdisj : Pairwise (Disjoint on fun β => (P β).carrier) := by
    intro β β' hne
    fin_cases β <;> fin_cases β'
    exacts [absurd rfl hne, hd, hd.symm, absurd rfl hne]
  have hres : ∀ β, ∃ O hO, P β = N.restrict O hO :=
    Fin.forall_fin_two.2 ⟨⟨U₁, hU₁, hP₀⟩, ⟨U₂, hU₂, hP₁⟩⟩
  have hfold : (tupleCell P f hf I hP hdisj).push (SegalGamma.ofFun fun _ => 1) =
      N.cell f hf I h := by
    refine push_tupleCell P hf hP hdisj _ N h (fun v hv hv' => ?_) fun β _ => ?_
    · rcases hbox v hv hv' with hv₁ | hv₂
      · exact ⟨0, rfl, hc₀ ▸ ⟨hv, hv₁⟩⟩
      · exact ⟨1, rfl, hc₁ ▸ ⟨hv, hv₂⟩⟩
    · obtain ⟨O, hO, he⟩ := hres β
      rw [he]
      exact N.exists_total_restrict hO
  rw [← hfold]
  refine invVert_push hC _ _ fun β => ?_
  rw [push_segalMorphism_tupleCell]
  revert β
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · convert hi₁
  · convert hi₂

end StructuredSubset

end HigherBord
