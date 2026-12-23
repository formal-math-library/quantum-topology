/-
Finitely many classes of triangles of one Spin^c structure without negative multiplicities.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.SpinClassDomains
import Canon.Lemmas.FloerAnalysis.TRI.CosetFiniteness

/-!
# Finitely many classes of one structure

The domains of two triangles of one `Spin^c` structure with the same corners and the same
multiplicity at the basepoint differ by a sum of doubly periodic domains. If no such sum is positive
somewhere and negative nowhere, only finitely many of these triangles have no negative multiplicity
(Ozsváth and Szabó, Lemma 8.9).

## Main results

* `FloerAnalysis.TriangleSpinClass.finite_nonneg`: the finiteness.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}

/-- **Finitely many classes**: in a weakly admissible triple finitely many classes of triangles with
given corners, structure and multiplicity at the basepoint have no negative multiplicity. -/
theorem finite_nonneg (hT : IsPointedTriple a b c z) (hd : 3 ≤ d)
    (hadm : ∀ P Q R : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P →
      IsPeriodicDomain univ (circleSet b) (circleSet c) {z} Q →
      IsPeriodicDomain univ (circleSet a) (circleSet c) {z} R →
      (∀ p ∈ offTriple a b c, 0 ≤ P p + Q p + R p) → ∀ p ∈ offTriple a b c, P p + Q p + R p = 0)
    {B : Set S} (hB : B.Finite) (hBoff : B ⊆ offTriple a b c)
    (hmeet : ∀ p ∈ offTriple a b c, (B ∩ connectedComponentIn (offTriple a b c) p).Nonempty)
    (s : TriangleSpinClass (range ∘ a) (range ∘ b) (range ∘ c)) (k : ℤ) :
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v |
      mk ψ = s ∧ IsTriangleMultiplicity z ψ k ∧
      ∀ p ∈ B, ∀ n, IsTriangleMultiplicity p ψ n → 0 ≤ n}.Finite := by
  obtain ⟨hType, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  have hz : z ∈ offTriple a b c := fun h => h.elim (fun h => h.elim ha.2.2.2 hb.2.2.2) hc.2.2.2
  have hoff : ∀ {p}, p ∈ offTriple a b c → (∀ k, p ∉ (range ∘ a) k) ∧ (∀ k, p ∉ (range ∘ b) k) ∧
      ∀ k, p ∉ (range ∘ c) k := fun hp =>
    ⟨fun k h => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  choose D hD hDu using fun (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
    (torus (range ∘ c)) x y v) (p : B) => existsUnique_isTriangleMultiplicity (hoff (hBoff p.2)).1
      (hoff (hBoff p.2)).2.1 (hoff (hBoff p.2)).2.2 ψ
  have := hB.to_subtype
  have key : ∀ ψ ψ', mk ψ = s → mk ψ' = s → IsTriangleMultiplicity z ψ k →
      IsTriangleMultiplicity z ψ' k → D ψ ≤ D ψ' → ψ = ψ' := by
    intro ψ ψ' h h' hk hk' hle
    obtain ⟨P, Q, R, m, hP, hQ, hR, hm⟩ :=
      (mk_eq_mk_iff_isPeriodicDomain hT (by omega) ψ ψ').1 (h.trans h'.symm)
    have uniq : ∀ {p : S}, p ∈ offTriple a b c →
        ∀ (φ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
          {n n' : ℤ}, IsTriangleMultiplicity p φ n → IsTriangleMultiplicity p φ n' → n = n' :=
      fun hp φ => (existsUnique_isTriangleMultiplicity (hoff hp).1 (hoff hp).2.1 (hoff hp).2.2
        φ).unique
    obtain rfl : m = 0 := by
      obtain ⟨n, hn, hn'⟩ := hm z hz
      rw [hP.2.1 z rfl, hQ.2.1 z rfl, hR.2.1 z rfl] at hn'
      have := uniq hz ψ hn hk
      have := uniq hz ψ' hn' hk'
      omega
    have hconst : ∀ p ∈ offTriple a b c, ∀ q ∈ connectedComponentIn (offTriple a b c) p,
        P q + Q q + R q = P p + Q p + R p := by
      have sub : ∀ {A A' : Set S}, A ∪ A' ⊆ circleSet a ∪ circleSet b ∪ circleSet c →
          offTriple a b c ⊆ univ \ (A ∪ A') := fun h p hp => ⟨trivial, fun h' => hp (h h')⟩
      intro p hp q hq
      have hab := sub (A := circleSet a) (A' := circleSet b) fun p h => Or.inl h
      have hbc := sub (A := circleSet b) (A' := circleSet c) fun p h =>
        h.elim (fun h => Or.inl (Or.inr h)) Or.inr
      have hac := sub (A := circleSet a) (A' := circleSet c) fun p h =>
        h.elim (fun h => Or.inl (Or.inl h)) Or.inr
      rw [hP.1 p (hab hp) q (connectedComponentIn_mono p hab hq),
        hQ.1 p (hbc hp) q (connectedComponentIn_mono p hbc hq),
        hR.1 p (hac hp) q (connectedComponentIn_mono p hac hq)]
    have hzero := hadm P Q R hP hQ hR fun p hp => by
      obtain ⟨q, hqB, hq⟩ := hmeet p hp
      obtain ⟨n, hn, hn'⟩ := hm q (hBoff hqB)
      have e := uniq (hBoff hqB) ψ hn (hD ψ ⟨q, hqB⟩)
      have e' := uniq (hBoff hqB) ψ' hn' (hD ψ' ⟨q, hqB⟩)
      have hle' : D ψ ⟨q, hqB⟩ ≤ D ψ' ⟨q, hqB⟩ := hle _
      rw [← hconst p hp q hq]
      linarith
    have cross : ∀ {g g' : Fin d → Circle → S},
        (∀ i j s t, g i s = g' j t → crossingSign (g i) (g' j) s t ≠ 0) → Crosses g g' :=
      fun h i j s t e h0 => h i j s t e (by simp [crossingSign, h0])
    refine FurtherTheory.eq_of_isTriangleMultiplicity hType (Or.inl hd)
      (Diag.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2.1)
      (Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1)
      (Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1)
      (cross hab) (cross hbc) (cross hac) fun p hpa hpb hpc => ?_
    have hp : p ∈ offTriple a b c := by
      rintro ((h | h) | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exacts [hpa i hi, hpb i hi, hpc i hi]
    obtain ⟨n, hn, hn'⟩ := hm p hp
    rw [hzero p hp, add_zero, add_zero] at hn'
    exact ⟨n, hn, hn'⟩
  refine Set.Finite.of_finite_image (f := D) (finite_of_bounded_below_of_le_imp_eq 0 ?_ ?_) ?_
  · rintro _ ⟨ψ, ⟨-, -, h⟩, rfl⟩ p
    exact h p p.2 _ (hD ψ p)
  · rintro _ ⟨ψ, ⟨h, hk, -⟩, rfl⟩ _ ⟨ψ', ⟨h', hk', -⟩, rfl⟩ hle
    rw [key ψ ψ' h h' hk hk' hle]
  · rintro ψ ⟨h, hk, -⟩ ψ' ⟨h', hk', -⟩ e
    exact key ψ ψ' h h' hk hk' e.le

end FloerAnalysis.TriangleSpinClass

end
