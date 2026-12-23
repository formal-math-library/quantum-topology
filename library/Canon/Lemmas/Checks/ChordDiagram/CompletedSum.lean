/-
Connected sums of series of chord diagrams.
-/
import Canon.Lemmas.Checks.ChordDiagram.Completions
import Canon.Lemmas.Checks.ChordDiagram.ConnectedSum
import Canon.Lemmas.ChordDiagram.Completion

/-!
# Connected sums of series

The connected sum of chord diagrams acts on the completed spaces of chord diagrams. Here it is
shown that this action is the only bilinear operation on series that is given by cutting and gluing
on single drawings and for which the terms of degree `n` of the result depend only on the terms of
degree at most `n`.

## Main results

* `Checks.Chords.eq_spaceCompleted_connectedSum_iff`: the operation on framed chord diagrams.
* `Checks.Chords.eq_completed_connectedSum_iff`: the operation on unframed chord diagrams.
-/

open ChordDiagram Finsupp

namespace Checks.Chords

variable {R : Type*} [CommRing R]

section Bilinear

variable {A M : Type*} [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
  {𝒜 : ℕ → Submodule R A} {ℳ : ℕ → Submodule R M}

/-- A bilinear operation on series is local: the term of degree `n` of the result depends only on
the terms of degree at most `n`. -/
def IsLocal (B : (∀ d, 𝒜 d) →ₗ[R] (∀ d, ℳ d) →ₗ[R] ∀ d, ℳ d) : Prop :=
  ∀ n a a' x x', (∀ d ≤ n, a d = a' d) → (∀ d ≤ n, x d = x' d) → B a x n = B a' x' n

/-- Up to the degree `n` a series is a sum of terms. -/
theorem sum_single_apply {n d : ℕ} (hd : d ≤ n) (a : ∀ d, 𝒜 d) :
    (∑ p ∈ Finset.range (n + 1), Pi.single p (a p) : ∀ d, 𝒜 d) d = a d := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem d (Finset.mem_range.2 (Nat.lt_succ_of_le hd))
    fun p _ hp => Pi.single_eq_of_ne hp.symm _, Pi.single_eq_same]

/-- Local operations are equal when they agree on series with one term. -/
theorem IsLocal.ext {B B' : (∀ d, 𝒜 d) →ₗ[R] (∀ d, ℳ d) →ₗ[R] ∀ d, ℳ d} (hB : IsLocal B)
    (hB' : IsLocal B') (h : ∀ p (a : 𝒜 p) q (x : ℳ q),
      B (Pi.single p a) (Pi.single q x) = B' (Pi.single p a) (Pi.single q x)) : B = B' := by
  refine LinearMap.ext₂ fun a x => funext fun n => ?_
  have ha : ∀ d ≤ n, a d = (∑ p ∈ Finset.range (n + 1), Pi.single p (a p) : ∀ d, 𝒜 d) d :=
    fun d hd => (sum_single_apply hd a).symm
  have hx : ∀ d ≤ n, x d = (∑ p ∈ Finset.range (n + 1), Pi.single p (x p) : ∀ d, ℳ d) d :=
    fun d hd => (sum_single_apply hd x).symm
  rw [hB n _ _ _ _ ha hx, hB' n _ _ _ _ ha hx]
  simp only [map_sum, LinearMap.sum_apply, h]

/-- The products of the terms of two series, collected by degree, are a local operation. -/
theorem isLocal_of_apply {B : (∀ d, 𝒜 d) →ₗ[R] (∀ d, ℳ d) →ₗ[R] ∀ d, ℳ d}
    {μ : A →ₗ[R] M →ₗ[R] M}
    (h : ∀ a x n, (B a x n : M) = ∑ p ∈ Finset.antidiagonal n, μ (a p.1) (x p.2)) : IsLocal B :=
  fun n a a' x x' ha hx => Subtype.ext <| by
    rw [h, h]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 := Finset.mem_antidiagonal.1 hp
    rw [ha p.1 (by omega), hx p.2 (by omega)]

/-- The operation on series with one term. -/
theorem apply_single_single {B : (∀ d, 𝒜 d) →ₗ[R] (∀ d, ℳ d) →ₗ[R] ∀ d, ℳ d}
    {μ : A →ₗ[R] M →ₗ[R] M}
    (h : ∀ a x n, (B a x n : M) = ∑ p ∈ Finset.antidiagonal n, μ (a p.1) (x p.2)) {p q : ℕ}
    {a : 𝒜 p} {x : ℳ q} {y : ℳ (p + q)} (hy : μ a x = y) :
    B (Pi.single p a) (Pi.single q x) = Pi.single (p + q) y := by
  funext n
  refine Subtype.ext ?_
  rw [h]
  have h0 : ∀ r ∈ Finset.antidiagonal n, r ≠ (p, q) →
      μ ((Pi.single p a : ∀ d, 𝒜 d) r.1) ((Pi.single q x : ∀ d, ℳ d) r.2) = 0 := fun r _ hr => by
    by_cases h1 : r.1 = p
    · have h2 : r.2 ≠ q := fun h2 => hr (Prod.ext h1 h2)
      rw [Pi.single_eq_of_ne h2, Submodule.coe_zero, map_zero]
    · rw [Pi.single_eq_of_ne h1, Submodule.coe_zero, LinearMap.map_zero₂]
  by_cases hn : n = p + q
  · subst hn
    rw [Finset.sum_eq_single_of_mem (p, q) (Finset.mem_antidiagonal.2 rfl) h0, Pi.single_eq_same,
      Pi.single_eq_same, Pi.single_eq_same, hy]
  · rw [Pi.single_eq_of_ne hn, Submodule.coe_zero]
    exact Finset.sum_eq_zero fun r hr => h0 r hr fun h1 =>
      hn (by rw [← Finset.mem_antidiagonal.1 hr, h1])

end Bilinear

variable {k : ℕ} (R)

/-- The series with a single term, the class of a drawing of framed chords. -/
noncomputable def spaceSeries {n : ℕ} (S : Drawing k n) : Space.Completed R k :=
  Pi.single n (spaceEquiv R k n (Submodule.Quotient.mk (single S 1)))

/-- The series with a single term, the class of a drawing of unframed chords. -/
noncomputable def reducedSeries {n : ℕ} (S : Drawing k n) : Completed R k :=
  Pi.single n (reducedEquiv R k n (Submodule.Quotient.mk (single S 1)))

variable {R}

/-- Linear maps on the part of degree `n` are equal when they agree on drawings. -/
theorem hom_ext_of_equiv {n : ℕ} {V : Submodule R (Drawing k n →₀ R)} {D N : Type*} [AddCommGroup D]
    [Module R D] [AddCommGroup N] [Module R N] (e : ((Drawing k n →₀ R) ⧸ V) ≃ₗ[R] D)
    {φ ψ : D →ₗ[R] N}
    (h : ∀ S : Drawing k n, φ (e (Submodule.Quotient.mk (single S 1))) =
      ψ (e (Submodule.Quotient.mk (single S 1)))) : φ = ψ := by
  have h1 : φ ∘ₗ e.toLinearMap = ψ ∘ₗ e.toLinearMap :=
    Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun S => LinearMap.ext_ring (h S))
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  exact LinearMap.congr_fun h1 x

/-- Local operations on series are equal when they agree on drawings. -/
theorem IsLocal.ext_drawing {A M : Type*} [AddCommGroup A] [Module R A] [AddCommGroup M]
    [Module R M] {𝒜 : ℕ → Submodule R A} {ℳ : ℕ → Submodule R M}
    {V : ∀ p, Submodule R (Drawing 1 p →₀ R)} {W : ∀ q, Submodule R (Drawing k q →₀ R)}
    (e : ∀ p, ((Drawing 1 p →₀ R) ⧸ V p) ≃ₗ[R] 𝒜 p)
    (f : ∀ q, ((Drawing k q →₀ R) ⧸ W q) ≃ₗ[R] ℳ q)
    {B B' : (∀ d, 𝒜 d) →ₗ[R] (∀ d, ℳ d) →ₗ[R] ∀ d, ℳ d} (hB : IsLocal B) (hB' : IsLocal B')
    (h : ∀ p q (S : Drawing 1 p) (T : Drawing k q),
      B (Pi.single p (e p (Submodule.Quotient.mk (single S 1))))
          (Pi.single q (f q (Submodule.Quotient.mk (single T 1)))) =
        B' (Pi.single p (e p (Submodule.Quotient.mk (single S 1))))
          (Pi.single q (f q (Submodule.Quotient.mk (single T 1))))) : B = B' := by
  refine hB.ext hB' fun p a q x => ?_
  have h1 : B.compl₁₂ (LinearMap.single R (fun d => 𝒜 d) p) (LinearMap.single R (fun d => ℳ d) q) =
      B'.compl₁₂ (LinearMap.single R (fun d => 𝒜 d) p) (LinearMap.single R (fun d => ℳ d) q) :=
    hom_ext_of_equiv (e p) fun S => hom_ext_of_equiv (f q) fun T => h p q S T
  exact LinearMap.congr_fun₂ h1 a x

/-- Two drawings can be glued somewhere. -/
theorem exists_sum {p q : ℕ} (i : Fin k) (S : Drawing 1 p) (T : Drawing k q) :
    ∃ (U : Drawing k (p + q)) (a b : ℝ), IsConnectedSum i a b S.1 T.1 U.1 := by
  have key : ∀ {j : ℕ} (S : Chords (Fin j × Circle)) (c : Fin j), ∃ a : ℝ, place (c, a) ∉ S.feet :=
    fun S c => by
      obtain ⟨x, hx, c', s, t, -, -, rfl, h1, -⟩ := exists_isNext_left S.finite_feet (place (c, 0))
      obtain rfl : c = c' := congrArg Prod.fst h1
      exact ⟨s, hx⟩
  obtain ⟨a, ha⟩ := key S.1 0
  obtain ⟨b, hb⟩ := key T.1 i
  obtain ⟨U, hU⟩ := exists_isConnectedSum ha hb
  exact ⟨⟨U, by rw [hU.ncard_eq, S.2, T.2]⟩, a, b, hU⟩

/-- **The connected sum of series of framed chord diagrams** is the only local bilinear operation
that is given by cutting and gluing on drawings. -/
theorem eq_spaceCompleted_connectedSum_iff {i : Fin k}
    {B : Space.Completed R 1 →ₗ[R] Space.Completed R k →ₗ[R] Space.Completed R k} :
    B = Space.Completed.connectedSum i ↔
      IsLocal (𝒜 := Space.degree R 1) (ℳ := Space.degree R k) B ∧
      ∀ {p q : ℕ} (S : Drawing 1 p) (T : Drawing k q) (U : Drawing k (p + q)) (a b : ℝ),
        IsConnectedSum i a b S.1 T.1 U.1 →
          B (spaceSeries R S) (spaceSeries R T) = spaceSeries R U := by
  have hloc : IsLocal (𝒜 := Space.degree R 1) (ℳ := Space.degree R k)
      (Space.Completed.connectedSum i) := isLocal_of_apply (Space.Completed.connectedSum_apply i)
  have hval : ∀ {p q : ℕ} (S : Drawing 1 p) (T : Drawing k q) (U : Drawing k (p + q)) (a b : ℝ),
      IsConnectedSum i a b S.1 T.1 U.1 →
        Space.Completed.connectedSum i (spaceSeries R S) (spaceSeries R T) = spaceSeries R U :=
    fun S T U a b h => apply_single_single (Space.Completed.connectedSum_apply i) (by
      rw [coe_spaceEquiv, coe_spaceEquiv, coe_spaceEquiv, space_connectedSum R h])
  refine ⟨?_, fun ⟨hB, h⟩ => ?_⟩
  · rintro rfl
    exact ⟨hloc, hval⟩
  · refine hB.ext_drawing (spaceEquiv R 1) (spaceEquiv R k) hloc fun p q S T => ?_
    obtain ⟨U, a, b, hU⟩ := exists_sum i S T
    exact (h S T U a b hU).trans (hval S T U a b hU).symm

/-- **The connected sum of series of unframed chord diagrams** is the only local bilinear operation
that is given by cutting and gluing on drawings. -/
theorem eq_completed_connectedSum_iff {i : Fin k}
    {B : Completed R 1 →ₗ[R] Completed R k →ₗ[R] Completed R k} :
    B = Completed.connectedSum i ↔
      IsLocal (𝒜 := ReducedSpace.degree R 1) (ℳ := ReducedSpace.degree R k) B ∧
      ∀ {p q : ℕ} (S : Drawing 1 p) (T : Drawing k q) (U : Drawing k (p + q)) (a b : ℝ),
        IsConnectedSum i a b S.1 T.1 U.1 →
          B (reducedSeries R S) (reducedSeries R T) = reducedSeries R U := by
  have hloc : IsLocal (𝒜 := ReducedSpace.degree R 1) (ℳ := ReducedSpace.degree R k)
      (Completed.connectedSum i) := isLocal_of_apply (Completed.connectedSum_apply i)
  have hval : ∀ {p q : ℕ} (S : Drawing 1 p) (T : Drawing k q) (U : Drawing k (p + q)) (a b : ℝ),
      IsConnectedSum i a b S.1 T.1 U.1 →
        Completed.connectedSum i (reducedSeries R S) (reducedSeries R T) = reducedSeries R U :=
    fun S T U a b h => apply_single_single (Completed.connectedSum_apply i) (by
      rw [coe_reducedEquiv, coe_reducedEquiv, coe_reducedEquiv, reduced_connectedSum R h])
  refine ⟨?_, fun ⟨hB, h⟩ => ?_⟩
  · rintro rfl
    exact ⟨hloc, hval⟩
  · refine hB.ext_drawing (reducedEquiv R 1) (reducedEquiv R k) hloc fun p q S T => ?_
    obtain ⟨U, a, b, hU⟩ := exists_sum i S T
    exact (h S T U a b hU).trans (hval S T U a b hU).symm

end Checks.Chords
