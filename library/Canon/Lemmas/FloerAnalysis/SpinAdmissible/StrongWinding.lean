/-
Winding makes systems of circles strongly admissible for one Spin^c structure.
-/
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.WindingBound

/-!
# Strong admissibility by isotopy

On the surface of a Heegaard splitting the pairing of a class with a domain is at most a constant
`C` times the coefficients of the domain along one family of circles.  Winding that family more
than `C` times as often as it has circles makes it strongly admissible for the class with finitely
many given systems, on either side.

## Main results

* `FloerAnalysis.MOV.isStronglyAdmissible_of_isWindingWitness`: a witness proves it, both orders.
* `FloerAnalysis.MOV.exists_isSmoothCircleIsotopy_stronglyAdmissible`: the isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.MOV

open HeegaardFloer.CurveFamily SpinAdmissible

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {n : ℕ}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {ι : X → M} {H₁ H₂ : Set M} {o : Manifold.Orientation (𝓡 3) M}
  {s : Manifold.VectorFieldClass (𝓡 3) M}

omit [CompactSpace X] in
/-- A pair of crossing systems whose non-trivial lifts have, on a set off the circles, values
above half the pairing is strongly admissible. -/
theorem isStronglyAdmissible_of_lifts (hι : IsEmbedding ι) (hS : H₁ ∩ H₂ = range ι)
    {a b : Fin n → Circle → X} (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {F G : Isotopy.CutFamily X (Fin n)} (hF : ∀ i, F.curve i = range (a i))
    (hG : ∀ i, G.curve i = range (b i)) {w : X} (hw : w ∉ F.union ∪ G.union)
    {Q : Set X} (hQ : Q ⊆ (F.union ∪ G.union)ᶜ)
    (hbig : ∀ (φ : M → ℤ) (v u : Fin n → ℤ) (L : C(X, ℝ)),
      Isotopy.IsPeriodicLift F G {w} v u L →
      (∀ x ∉ F.union ∪ G.union, Isotopy.liftValue F G v u L x = φ (ι x)) →
      ¬(v = 0 ∧ u = 0) → ∀ k : ℕ,
        HeegaardFloer.HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) φ s
            (2 * k) →
          ∃ q ∈ Q, (k : ℝ) < Isotopy.liftValue F G v u L q) :
    HeegaardFloer.IsStronglyAdmissible o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι w) s := by
  have hlc : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hA : Manifold3.circleSet a = F.union := by
    simp only [Manifold3.circleSet, Isotopy.CutFamily.union, hF]
  have hB : Manifold3.circleSet b = G.union := by
    simp only [Manifold3.circleSet, Isotopy.CutFamily.union, hG]
  intro φ hφ hne k hk
  have hset : (H₁ ∩ H₂) \ (Manifold3.circleSet (fun i => ι ∘ a i) ∪
      Manifold3.circleSet fun i => ι ∘ b i) = ι '' (univ \ (F.union ∪ G.union)) := by
    rw [hS, ← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, hA, hB,
      Manifold3.image_sdiff_union hι.injective]
  rw [hset] at hne ⊢
  rw [hS, ← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, hA, hB,
    ← image_singleton] at hφ
  obtain ⟨v, u, L, hL, hval⟩ := Isotopy.exists_periodicLift_of_isPeriodicDomain
    (singleton_subset_iff.2 hw) (hφ.comp hι) fun p hp => by
      rw [← hA, ← hB] at hp ⊢
      exact exists_isCrossingChart_of_crosses ha hb hab hp
  have hnz : ¬(v = 0 ∧ u = 0) := by
    rintro ⟨rfl, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hφx⟩ := hne
    have h0 := hL.value_eq_zero (singleton_nonempty w) x
    rw [hval x hx.2] at h0
    exact hφx (Int.cast_eq_zero.1 h0)
  obtain ⟨q, hq, hlt⟩ := hbig φ v u L hL hval hnz k hk
  refine ⟨ι q, mem_image_of_mem ι ⟨mem_univ q, hQ hq⟩, ?_⟩
  rw [hval q (hQ hq)] at hlt
  show ((k : ℕ) : ℤ) < φ (ι q)
  simp only [comp_apply] at hlt
  exact_mod_cast hlt

omit [CompactSpace X] in
/-- **Winding enough gives strong admissibility**, in both orders: if the pairing is at most `C`
times the coefficients on the family `F₀`, a witness winding more than `C` times the number of
circles against a system whose combinations are those of `F₀` up to real functions. -/
theorem isStronglyAdmissible_of_isWindingWitness (hι : IsEmbedding ι) (hS : H₁ ∩ H₂ = range ι)
    {avoid : Set X} {a b : Fin n → Circle → X} (ha : IsSystem avoid a) (hb : IsSystem avoid b)
    {w : X} (hw : w ∈ avoid) (hab : Crosses a b) {F G F₀ : Isotopy.CutFamily X (Fin n)}
    (hG : ∀ i, G.curve i = range (a i)) (hF : ∀ i, F.curve i = range (b i))
    (hF₀ : ∀ v, ∃ g : C(X, ℝ), ∀ x, (F.combo v x : AddCircle (1 : ℝ)) =
      ((g x + F₀.combo v x : ℝ) : AddCircle (1 : ℝ)))
    {C : ℕ} (hC : ∀ {α β : Fin n → Circle → M} {φ : M → ℤ} {k : ℤ} {v : Fin n → ℤ},
      HeegaardFloer.HasChernPairing o H₁ H₂ α β φ s k →
        (∀ θ, Continuous θ → (∀ x, ‖θ x‖ = 1) →
          HeegaardFloer.HasChernPairing.IsDual H₁ H₂ α β φ θ → HasCoefficient ι F₀ θ v) →
        |(k : ℝ)| ≤ C * ∑ i, |(v i : ℝ)|)
    {Q : Set X} (hQ : Q ⊆ (F.union ∪ G.union)ᶜ) {N : ℕ} (hN : C * n < N)
    (h : Isotopy.IsWindingWitness F G {w} Q N) :
    HeegaardFloer.IsStronglyAdmissible o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι w) s ∧
      HeegaardFloer.IsStronglyAdmissible o H₁ H₂ (fun i => ι ∘ b i) (fun i => ι ∘ a i) (ι w)
        s := by
  have hfam : ∀ {c : Fin n → Circle → X}, IsSystem avoid c → IsCurveFamily c := fun h =>
    Diag.isCurveFamily_of_isSmoothEmbedding h.isSmoothEmbedding h.disjoint
  have hA : Manifold3.circleSet a = G.union := by
    simp only [Manifold3.circleSet, Isotopy.CutFamily.union, hG]
  have hB : Manifold3.circleSet b = F.union := by
    simp only [Manifold3.circleSet, Isotopy.CutFamily.union, hF]
  have hmem : ∀ {c : Fin n → Circle → X} {U : Set X}, Manifold3.circleSet c = U → ∀ x,
      ι x ∈ Manifold3.circleSet (fun i => ι ∘ c i) ↔ x ∈ U := fun hc x => by
    rw [Manifold3.circleSet_comp, hι.injective.mem_set_image, hc]
  have hsurf : ∀ x, ι x ∈ H₁ ∩ H₂ := fun x => hS ▸ mem_range_self x
  have hwo : w ∉ F.union ∪ G.union := by
    rw [← hA, ← hB]
    rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · exact disjoint_left.1 (hb.disjoint_avoid i) hi hw
    · exact disjoint_left.1 (ha.disjoint_avoid i) hi hw
  -- half the pairing is bounded by the coefficients on the moved family
  have hbound : ∀ {α β : Fin n → Circle → M} {φ : M → ℤ} {k : ℕ} (v : Fin n → ℤ),
      HeegaardFloer.HasChernPairing o H₁ H₂ α β φ s (2 * k) →
      (∀ θ, Continuous θ → (∀ x, ‖θ x‖ = 1) →
        HeegaardFloer.HasChernPairing.IsDual H₁ H₂ α β φ θ → HasCoefficient ι F θ v) →
      (k : ℝ) ≤ C * ∑ i, |(v i : ℝ)| := by
    intro α β φ k v hk hc
    obtain ⟨g, hg⟩ := hF₀ v
    have := hC hk fun θ h1 h2 h3 => (hc θ h1 h2 h3).of_coe_eq g hg
    push_cast at this
    rw [abs_of_nonneg (by positivity)] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcard : C * Fintype.card (Fin n) < N := by rwa [Fintype.card_fin]
  have hXc : ∀ {c d : Fin n → Circle → X} {U V : Set X}, IsCurveFamily c → IsCurveFamily d →
      Crosses c d → Manifold3.circleSet c = U → Manifold3.circleSet d = V → ∀ p ∈ U ∩ V,
        ∃ e, Manifold3.IsCrossingChart univ U V p e := by
    intro c d U V hc hd hcd hU hV p hp
    rw [← hU, ← hV] at hp ⊢
    exact exists_isCrossingChart_of_crosses hc hd hcd hp
  constructor
  · refine isStronglyAdmissible_of_lifts hι hS (hfam ha) (hfam hb) hab hG hF
      (by rwa [union_comm] at hwo) (Q := Q) (by rwa [union_comm] at hQ)
      fun φ v u L hL hval hne k hk => ?_
    obtain ⟨q, hq, hlt⟩ := h.exists_lt hL.swap (fun h' => hne ⟨h'.2, h'.1⟩) hcard
      (hbound u hk fun θ h1 h2 h3 => (hasCoefficient_of_isDual hι.continuous hsurf (hmem hA)
        (hmem hB) (hXc (hfam ha) (hfam hb) hab hA hB) h1 h2 h3 hL hval).2)
    exact ⟨q, hq, by rwa [Isotopy.liftValue_swap] at hlt⟩
  · refine isStronglyAdmissible_of_lifts hι hS (hfam hb) (hfam ha) (crosses_symm hab) hF hG hwo
      hQ fun φ v u L hL hval hne k hk => h.exists_lt hL hne hcard ?_
    have := hbound (-v) hk fun θ h1 h2 h3 => (hasCoefficient_of_isDual hι.continuous hsurf
      (hmem hB) (hmem hA) (hXc (hfam hb) (hfam ha) (crosses_symm hab) hB hA) h1 h2 h3 hL hval).1
    simpa using this

/-- **Strong admissibility by isotopy.**  A system off a finite set with `w` in it is isotopic off
that set to one which crosses finitely many given ones and, on a surface from which maps to the
circle lift, is admissible and strongly admissible for the given class with each of them, in both
orders. -/
theorem exists_isSmoothCircleIsotopy_stronglyAdmissible (hι : IsEmbedding ι)
    (hS : H₁ ∩ H₂ = range ι) (hl : LiftsFromSurface ι) (o : Manifold.Orientation (𝓡 3) M)
    (s : Manifold.VectorFieldClass (𝓡 3) M) {κ : Type*} [Finite κ] {avoid : Set X}
    (hfin : avoid.Finite) {w : X} (hw : w ∈ avoid) {α : κ → Fin n → Circle → X}
    {β : Fin n → Circle → X} (hα : ∀ k, IsSystem avoid (α k)) (hβ : IsSystem avoid β) :
    ∃ β', IsSystem avoid β' ∧ IsSmoothCircleIsotopy avoid β β' ∧ ∀ k,
      Crosses (α k) β' ∧ (Manifold3.IsAdmissibleDiagram univ (α k) β' {w} ∧
        Manifold3.IsAdmissibleDiagram univ β' (α k) {w}) ∧
      (HeegaardFloer.IsStronglyAdmissible o H₁ H₂ (fun i => ι ∘ α k i) (fun i => ι ∘ β' i)
          (ι w) s ∧
        HeegaardFloer.IsStronglyAdmissible o H₁ H₂ (fun i => ι ∘ β' i) (fun i => ι ∘ α k i)
          (ι w) s) := by
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles hβ.isSmoothEmbedding hβ.disjoint
  choose G hG using fun k =>
    Isotopy.exists_cutFamily_of_circles (hα k).isSmoothEmbedding (hα k).disjoint
  obtain ⟨C, hC⟩ := exists_forall_abs_chernPairing_le hl F o s
  obtain ⟨β', hsys, hiso, F', Q, hF', hcombo, h⟩ :=
    exists_isSmoothCircleIsotopy_winding hfin hw hα hβ hF hG (C * n + 1)
  refine ⟨β', hsys, hiso, fun k => ?_⟩
  obtain ⟨hx, hQ, hwit⟩ := h k
  exact ⟨hx,
    isAdmissibleDiagram_of_isWindingWitness (hα k) hsys hw hx (hG k) hF' hQ hwit (Nat.succ_pos _),
    isStronglyAdmissible_of_isWindingWitness hι hS (hα k) hsys hw hx (hG k) hF' hcombo hC hQ
      (Nat.lt_succ_self _) hwit⟩

end FloerAnalysis.MOV

end
