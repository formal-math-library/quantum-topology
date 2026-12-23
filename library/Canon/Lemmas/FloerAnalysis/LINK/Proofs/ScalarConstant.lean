/-
The diagonal of the square at a good path is the same at all generators.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Dual
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TranslateSplitting
import Canon.Lemmas.FloerAnalysis.LINK.SquareExponents
import Canon.Lemmas.FloerAnalysis.LINK.SquareJoining

/-!
# The constancy of the diagonal of the square

On a valid diagram with at least two pairs the diagonal of the square at good paths does not
depend on the path or the data, also with exponents at further points.  Small translates of either
family split it, so with exponents at points in every region of both triples it takes one value at
all generators, and forgetting these points leaves the square of the minus differential one
multiple of the identity.

## Main results

* `FloerAnalysis.Link.LinkPointed.squareScalar_eq_of_isGood`: independence of path and data.
* `FloerAnalysis.Link.LinkPointed.IsGood.squareScalar_const`: one value.
* `FloerAnalysis.Link.LinkPointed.IsGood.exists_sq_eq`: the square is a multiple of the identity.
-/

open Set Function Manifold3 HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k}

/-- A valid diagram has a Maslov rule. -/
theorem IsValid.exists_isMaslovRule (hP : P.IsValid comp) :
    ∃ M, IsMaslovRule P.D M := by
  obtain ⟨M, L, hM⟩ := hP.gradings
  exact ⟨M, hM.maslovDifference_eq⟩

/-- The facts about squares at a good path of a valid diagram. -/
theorem IsGood.squareFacts {A : AnalyticData P.D} {J : P.Path} (hJ : IsGood P A J)
    (hP : P.IsValid comp) : SquareFacts P.D J := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨M, hM⟩ := hP.exists_isMaslovRule
  exact squareFacts_of_isMinusRegular A (p := 3) (by norm_num) (by norm_num) hP.isAdmissible
    (J := ⟨J, hJ.1⟩) hJ.2 hM

/-- **Independence of path and data** at exponents that include the basepoints. -/
theorem squareScalar_eq_of_isGood (hP : P.IsValid comp) {A A' : AnalyticData P.D} {J J' : P.Path}
    (hJ : IsGood P A J) (hJ' : IsGood P A' J') {l : ℕ} {W : Fin l → P.D.Surface}
    (hW : ∀ i, W i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hWw : ∀ m, ∃ i, W i = P.D.w m) (x : P.D.Generator) :
    squareScalar P.D J W x = squareScalar P.D J' W x := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hsame : ∀ (B : AnalyticData P.D) (K K' : P.Path), IsGood P B K → IsGood P B K' →
      squareScalar P.D K W x = squareScalar P.D K' W x := fun B K K' h h' => by
    obtain ⟨N, e, L, he, H⟩ := h.exists_isRegularJoining h' hP
    exact squareScalar_eq_of_joining H he hP.isAdmissible (h.squareFacts hP) (h'.squareFacts hP)
      hW hWw x
  refine A.rel_of_two_data A'
    (fun K => P.D.IsMinusRegular 3 K)
    (R := fun K K' => squareScalar P.D K W x = squareScalar P.D K' W x)
    (fun _ _ _ h h' => h.trans h') (fun K K' hK hK' hr hr' => hsame A K K' ⟨hK, hr⟩ ⟨hK', hr'⟩)
    (fun K K' hK hK' hr hr' => hsame A' K K' ⟨hK, hr⟩ ⟨hK', hr'⟩)
    (fun B _ => ?_) hJ.1 hJ.2 hJ'.1 hJ'.2
  obtain ⟨G, hG, hGd, hGP⟩ := P.holdsForGenericPath_isGood B
  exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩

/-- Points in every region of a triple may be moved off a further nowhere dense set. -/
private theorem exists_off_mem_component {S : Type*} [TopologicalSpace S] [LocallyConnectedSpace S]
    {U E : Set S} (hU : IsOpen U) (hE : Dense Eᶜ) {p : S} (hp : p ∈ U) :
    ∃ q ∈ connectedComponentIn U p, q ∉ E :=
  hE.inter_open_nonempty _ hU.connectedComponentIn ⟨p, mem_connectedComponentIn hp⟩

/-- **One value.**  On a valid diagram with at least two pairs the diagonal of the square at a good
path is the same at all generators. -/
theorem IsGood.squareScalar_const (hF : TriangleFredholmInputs) (hE : TriangleEndsInputs)
    (hk : 2 ≤ k) {A : AnalyticData P.D} {J : P.Path} (hJ : IsGood P A J) (hP : P.IsValid comp)
    (x y : P.D.Generator) :
    squareScalar P.D J P.w x = squareScalar P.D J P.w y := by
  classical
  have : LocallyConnectedSpace P.D.Surface := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
  obtain ⟨M, hM⟩ := hP.exists_isMaslovRule
  obtain ⟨M', hM'⟩ := hP.dual.exists_isMaslovRule
  obtain ⟨C, B, hC, hdC, hBC, hB, hwB, hBd, hBm, A₁, J₁, hJ₁, hr₁, hs₁⟩ :=
    exists_path_splitsAlong hF hE hP.isAdmissible hM
  obtain ⟨C', B', hC', hdC', hAC', hB', hwB', hBd', hBm', A₂, J₂, hJ₂, hr₂, hs₂⟩ :=
    exists_path_splitsAlong hF hE hP.dual.isAdmissible hM'
  set a := circleSet P.D.lower with ha
  set b := circleSet P.D.upper with hb
  change (a ∩ C').Finite at hAC'
  change Disjoint B' (b ∪ a ∪ C') at hBd'
  change ∀ p ∈ (b ∪ a ∪ C')ᶜ, ∃ q ∈ B', q ∈ connectedComponentIn (b ∪ a ∪ C')ᶜ p at hBm'
  change range P.D.w ⊆ B' at hwB'
  have hac : IsClosed a := isClosed_iUnion_of_finite P.D.isCurveFamily_lower.isClosed_range
  have hbc : IsClosed b := isClosed_iUnion_of_finite P.D.isCurveFamily_upper.isClosed_range
  have hO := ((hac.union hbc).union hC).isOpen_compl
  have hO' := ((hbc.union hac).union hC').isOpen_compl
  -- points in every region of both triples
  choose! q hq hqC using fun p (hp : p ∈ B) => exists_off_mem_component hO hdC'
    (p := p) (fun h => Set.disjoint_left.1 hBd hp h)
  choose! q' hq' hqC' using fun p (hp : p ∈ B') => exists_off_mem_component hO' hdC
    (p := p) (fun h => Set.disjoint_left.1 hBd' hp h)
  set T : Set P.D.Surface := range P.D.w ∪ q '' B ∪ q' '' B'
  have hT : T.Finite := ((finite_range _).union (hB.image _)).union (hB'.image _)
  have hToff : ∀ p ∈ T, p ∉ a ∪ b ∪ C ∧ p ∉ b ∪ a ∪ C' := by
    rintro p ((⟨m, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact ⟨fun h => Set.disjoint_left.1 hBd (hwB (mem_range_self m)) h,
        fun h => Set.disjoint_left.1 hBd' (hwB' (mem_range_self m)) h⟩
    · have h₁ : q s ∉ a ∪ b ∪ C := connectedComponentIn_subset _ _ (hq s hs)
      exact ⟨h₁, fun h => h.elim (fun h => h₁ (Or.inl h.symm)) (hqC s hs)⟩
    · have h₁ : q' s ∉ b ∪ a ∪ C' := connectedComponentIn_subset _ _ (hq' s hs)
      exact ⟨fun h => h.elim (fun h => h₁ (Or.inl h.symm)) (hqC' s hs), h₁⟩
  obtain ⟨l, W, hW⟩ : ∃ (l : ℕ) (W : Fin l → P.D.Surface), range W = T :=
    hT.fin_embedding.imp fun _ ⟨W, hW⟩ => ⟨W, hW⟩
  have hWT : ∀ i, W i ∈ T := fun i => hW ▸ mem_range_self i
  have hWoff : ∀ i, W i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) :=
    fun i h => (hToff _ (hWT i)).1 (Or.inl h)
  have hWw : ∀ m, ∃ i, W i = P.D.w m := fun m =>
    (show P.D.w m ∈ range W from hW ▸ Or.inl (Or.inl (mem_range_self m)))
  have hmeet : ∀ p ∈ (a ∪ b ∪ C)ᶜ, ∃ i, W i ∈ connectedComponentIn (a ∪ b ∪ C)ᶜ p := by
    intro p hp
    obtain ⟨s, hs, hsp⟩ := hBm p hp
    obtain ⟨i, hi⟩ : q s ∈ range W := hW ▸ Or.inl (Or.inr ⟨s, hs, rfl⟩)
    exact ⟨i, by rw [hi, connectedComponentIn_eq hsp]; exact hq s hs⟩
  have hmeet' : ∀ p ∈ (b ∪ a ∪ C')ᶜ, ∃ i, W i ∈ connectedComponentIn (b ∪ a ∪ C')ᶜ p := by
    intro p hp
    obtain ⟨s, hs, hsp⟩ := hBm' p hp
    obtain ⟨i, hi⟩ : q' s ∈ range W := hW ▸ Or.inr ⟨s, hs, rfl⟩
    exact ⟨i, by rw [hi, connectedComponentIn_eq hsp]; exact hq' s hs⟩
  -- the two splittings of one diagonal
  have hg₁ : IsGood P A₁ J₁ := ⟨hJ₁, hr₁⟩
  have hg₂ : IsGood P.dual A₂ J₂ := ⟨hJ₂, hr₂⟩
  have hg₂' : IsGood P (Duality.dualData A₂)
      (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J₂) := hg₂.dual
  have hu₁ : squareScalar P.D J W = squareScalar P.D J₁ W :=
    funext (squareScalar_eq_of_isGood hP hJ hg₁ hWoff hWw)
  have hs : SplitsAlong a C W (squareScalar P.D J W) :=
    hu₁ ▸ hs₁ l W (fun i => (hToff _ (hWT i)).1) hWw
  have hs' : SplitsAlong b C' W (squareScalar P.D J W) := by
    obtain ⟨c, v, hv, hvs⟩ := hs₂ l W (fun i => (hToff _ (hWT i)).2) hWw
    refine ⟨c, fun z => v ((Duality.dualGenerator P.D).symm z), fun z => ?_, fun z => hvs _⟩
    rw [squareScalar_eq_of_isGood hP hJ hg₂' hWoff hWw, ← hv]
    have h := squareScalar_dual (D := P.D) (W := W)
      (J := Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J₂) ((Duality.dualGenerator P.D).symm z)
    rw [Duality.reversePath_reversePath, Equiv.apply_symm_apply] at h
    exact h.symm
  have hSF := hJ.squareFacts hP
  have hWx : squareScalar P.D J W x = squareScalar P.D J W y :=
    eq_of_splitsAlong P.D (hk.trans P.k_eq.ge) hWoff
      (fun z e he => hSF.exists_class hWoff z he) hC hC' hdC hdC' hBC hAC' hs hs' hmeet hmeet' x y
  -- back to the numbered basepoints
  have hσ : ∀ j, ∃ i, W i = P.w j := fun j => by
    obtain ⟨m, hm⟩ : P.w j ∈ range P.D.w := P.range_w ▸ mem_range_self j
    exact hm ▸ hWw m
  choose σ hσ using hσ
  have hσi : Injective σ := fun i j h => P.w_injective (by rw [← hσ i, ← hσ j, h])
  rw [← show W ∘ σ = P.w from funext hσ, squareScalar_subfamily hSF hWoff hσi,
    squareScalar_subfamily hSF hWoff hσi, hWx]

/-- **The square is a multiple of the identity** at a good path of a valid diagram with at least
two pairs. -/
theorem IsGood.exists_sq_eq (hF : TriangleFredholmInputs) (hE : TriangleEndsInputs) (hk : 2 ≤ k)
    {A : AnalyticData P.D} {J : P.Path} (hJ : IsGood P A J) (hP : P.IsValid comp) :
    ∃ u : MvPolynomial (Fin k) (ZMod 2), ∀ x,
      P.differential J (P.differential J (Finsupp.single x 1)) = Finsupp.single x u := by
  rcases isEmpty_or_nonempty P.D.Generator with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => h.elim x⟩
  refine ⟨squareScalar P.D J P.w x₀, fun x => ?_⟩
  rw [hJ.squareScalar_const hF hE hk hP x₀ x]
  exact (hJ.squareFacts hP).sq_single P.w_mem_offCurves x

end FloerAnalysis.Link.LinkPointed

end
