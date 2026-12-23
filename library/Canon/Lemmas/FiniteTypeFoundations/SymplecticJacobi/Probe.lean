import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Terms
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ContractStages
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Weight

/-!
# Gluing two tripods

The weighted sum of gluings of two tripods of which only the first legs, or only legs in the same
places, can be glued, and its values under weight systems.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi

/-- The colours of the example: `1⁻` stands for the first coordinate vector, `1⁺`, `2⁺`, `3⁺` for
the other three. -/
def minusVectors : Fin 3 → Fin 4 → ℚ := ![Pi.single 0 1, 0, 0]

/-- The vectors of the colours `i⁺` of the example. -/
def plusVectors : Fin 3 → Fin 4 → ℚ := ![Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]

/-- The legs `1⁻, 2⁺, 3⁺`. -/
def colsMinus : Fin 3 → Fin 3 ⊕ Fin 3 := ![Sum.inr 0, Sum.inl 1, Sum.inl 2]

/-- The legs `1⁺, 2⁺, 3⁺`. -/
def colsPlus : Fin 3 → Fin 3 ⊕ Fin 3 := ![Sum.inl 0, Sum.inl 1, Sum.inl 2]

/-- The legs of the glued graph. -/
def colsGlued : Fin 4 → Fin 3 ⊕ Fin 3 := ![Sum.inl 1, Sum.inl 2, Sum.inl 1, Sum.inl 2]

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H]

/-- When only the first legs of two tripods can be glued, the weighted sum of gluings of their
disjoint union is the union plus the weight of that pair times the graph `H` on the other legs. -/
theorem contraction_tripod_pair (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℚ)
    (c d : Fin 3 → H)
    (h : ∀ a b, (a, b) ≠ (Sum.inl 0, Sum.inr 0) →
      k a b * ω (Sum.elim c d a) (Sum.elim c d b) = 0) :
    contraction ω k (Sum.elim c d) ((tripod.sum tripod).cls ℚ) =
      ofSpace (Sum.elim c d) ((tripod.sum tripod).cls ℚ) +
        (k (Sum.inl 0) (Sum.inr 0) * ω (c 0) (d 0)) • ofFin hGraph ![c 1, c 2, d 1, d 2] := by
  classical
  rw [contraction_eq_sum_subset ω _ _ {(Sum.inl 0, Sum.inr 0)} (by
      intro a b hab
      rw [Finset.mem_singleton]
      by_contra hne
      exact hab (h a b hne))]
  rw [show (Finset.univ.filter fun P : PairSet (Fin 3 ⊕ Fin 3) =>
        P.pairs ⊆ {(Sum.inl 0, Sum.inr 0)}) =
      {PairSet.empty _, PairSet.single (Sum.inl 0) (Sum.inr 0) Sum.inl_ne_inr} by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Finset.subset_singleton_iff]
    exact or_congr ⟨fun h => PairSet.ext h, fun h => congrArg PairSet.pairs h⟩
      ⟨fun h => PairSet.ext h, fun h => congrArg PairSet.pairs h⟩,
    Finset.sum_pair (fun hh => by simpa [PairSet.empty, PairSet.single] using congrArg PairSet.pairs hh),
    pairWeight_empty, one_smul, pairWeight_single]
  congr 1
  · rw [glueTerm, LinearMap.comp_apply]
    have key : ∀ (m : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3) (hm : ∀ l, m (m l) = l), m = id →
        ofSpace (fun l : {l // m l = l} => Sum.elim c d l.1)
          (Jacobi.Space.contract ℚ 0 m hm ((tripod.sum tripod).cls ℚ)) =
          ofSpace (Sum.elim c d) ((tripod.sum tripod).cls ℚ) := by
      rintro m hm rfl
      rw [contract_id, ofSpace_relabelLegs]
      rfl
    exact key _ _ (funext PairSet.empty_partner)
  · congr 1
    rw [glueTerm_cls (Sum.elim c d) _ (Equiv.swap (Sum.inl 0) (Sum.inr 0))
      (fun l => Equiv.swap_apply_self _ _ l) (PairSet.single_partner _ _ _) (tripod.sum tripod)
      (by intro l; rcases l with l | l <;> fin_cases l <;> exact ⟨_, rfl⟩) finSumFinEquiv
      { toFun := fun l => match l.1 with
          | Sum.inl i => if i = 1 then 0 else 1
          | Sum.inr i => if i = 1 then 2 else 3
        invFun := fun i => ⟨![Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2] i, by
          fin_cases i <;> decide⟩
        left_inv := by decide
        right_inv := by decide } hGraph (by ext x; revert x; decide)]
    congr 1
    funext i
    fin_cases i <;> rfl

/-- The weight of the graph `H` with two pairs of the last two coordinate vectors is `1`. -/
theorem so3Weight_hGraph_lastTwo :
    so3Weight lastTwo (ofFin hGraph
      ![(Pi.single 2 1 : Fin 4 → ℚ), Pi.single 3 1, Pi.single 2 1, Pi.single 3 1]) = 1 := by
  classical
  rw [so3Weight_ofFin _ _ hGraph_legsOnVertices, Finset.sum_eq_single ![0, 1, 0, 1]]
  · rw [Diagram.stateSum_eq_sum_comp (K := Fin 5) _ _ _
      (Sum.elim (fun p => if p.2 = 0 then (4 : Fin 5) else ![![4, 0, 1], ![4, 2, 3]] p.1 p.2)
        fun l => ![0, 1, 2, 3] l)
      (fun k => by
        fin_cases k
        · exact ⟨Sum.inr 0, rfl⟩
        · exact ⟨Sum.inr 1, rfl⟩
        · exact ⟨Sum.inr 2, rfl⟩
        · exact ⟨Sum.inr 3, rfl⟩
        · exact ⟨Sum.inl (0, 0), rfl⟩)
      (by decide), Finset.sum_eq_single ![0, 1, 0, 1, 2]]
    · rw [if_pos (by intro l; fin_cases l <;> rfl)]
      simp [colourProduct, lastTwo, Fin.prod_univ_four, Diagram.vertexProd, Fin.prod_univ_two,
        epsilon]
      norm_cast
    · intro x _ hx
      split_ifs with hl
      · have h0 : x 0 = 0 := hl 0
        have h1 : x 1 = 1 := hl 1
        have h2 : x 2 = 0 := hl 2
        have h3 : x 3 = 1 := hl 3
        have h4 : x 4 = 0 ∨ x 4 = 1 := by
          by_contra hne
          refine hx ?_
          funext i
          fin_cases i <;> simp_all <;> omega
        simp only [Diagram.vertexProd, Fin.prod_univ_two, Function.comp_apply, Sum.elim_inl]
        rcases h4 with h4 | h4 <;>
          simp [epsilon, h0, h1, h4, show epsilonInt 0 0 1 = 0 by decide,
            show epsilonInt 1 0 1 = 0 by decide]
      · rfl
    · simp
  · intro a _ ha
    rw [mul_eq_zero]
    left
    obtain ⟨l, hl⟩ : ∃ l, a l ≠ ![0, 1, 0, 1] l := by
      by_contra hne
      push Not at hne
      exact ha (funext hne)
    rw [colourProduct, Finset.prod_eq_zero (Finset.mem_univ l)]
    fin_cases l <;> generalize a _ = b at hl ⊢ <;> fin_cases b <;> simp [lastTwo] at hl ⊢
  · simp

/-- The two probe tripods: only the weight of their one possible gluing is seen. -/
theorem so3Weight_contraction_probe (ω : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] ℚ)
    (k : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℚ) (i j : Fin 4) (hi : i = 0 ∨ i = 1)
    (h : ∀ a b, (a, b) ≠ (Sum.inl 0, Sum.inr 0) →
      k a b * ω (Sum.elim (probeColours i) (probeColours j) a)
        (Sum.elim (probeColours i) (probeColours j) b) = 0) :
    so3Weight lastTwo (contraction ω k (Sum.elim (probeColours i) (probeColours j))
      ((tripod.sum tripod).cls ℚ)) =
      k (Sum.inl 0) (Sum.inr 0) * ω (Pi.single i 1) (Pi.single j 1) := by
  rw [contraction_tripod_pair ω k _ _ h, map_add, map_smul, smul_eq_mul]
  have hunion : so3Weight lastTwo (ofSpace (Sum.elim (probeColours i) (probeColours j))
      ((tripod.sum tripod).cls ℚ)) = 0 := by
    rw [so3Weight_ofSpace, so3Value, LinearMap.comp_apply, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]
    left
    rw [colourProduct, Finset.prod_eq_zero (Finset.mem_univ (Sum.inl 0))]
    generalize a (Sum.inl 0) = b
    rcases hi with rfl | rfl <;> fin_cases b <;> simp [lastTwo, probeColours]
  rw [hunion, zero_add, show (![probeColours i 1, probeColours i 2, probeColours j 1,
      probeColours j 2] : Fin 4 → Fin 4 → ℚ) =
      ![Pi.single 2 1, Pi.single 3 1, Pi.single 2 1, Pi.single 3 1] from rfl,
    so3Weight_hGraph_lastTwo, mul_one]
  rfl

/-- The weight of the tripod on the last three coordinate vectors, read by those coordinates, is
`1`. -/
theorem so3Weight_tripod_plus :
    so3Weight (![LinearMap.proj 1, LinearMap.proj 2, LinearMap.proj 3] :
        Fin 3 → (Fin 4 → ℚ) →ₗ[ℚ] ℚ)
      (ofFin tripod ![(Pi.single 1 1 : Fin 4 → ℚ), Pi.single 2 1, Pi.single 3 1]) = 1 := by
  classical
  rw [so3Weight_ofFin _ _ tripod_legsOnVertices, Finset.sum_eq_single ![0, 1, 2]]
  · rw [Diagram.stateSum_eq_sum_comp (K := Fin 3) _ _ _
      (Sum.elim (fun p => p.2) id) (fun k => ⟨Sum.inr k, rfl⟩) (by decide),
      Finset.sum_eq_single ![0, 1, 2]]
    · simp [colourProduct, Fin.prod_univ_three, Diagram.vertexProd, epsilon,
        epsilonInt_zero_one_two]
    · intro x _ hx
      exact if_neg fun h => hx (funext h)
    · simp
  · intro a _ ha
    rw [mul_eq_zero]
    left
    obtain ⟨l, hl⟩ : ∃ l, a l ≠ ![0, 1, 2] l := by
      by_contra hne
      push Not at hne
      exact ha (funext hne)
    rw [colourProduct, Finset.prod_eq_zero (Finset.mem_univ l)]
    fin_cases l <;> generalize a _ = b at hl ⊢ <;> fin_cases b <;> simp at hl ⊢
  · simp

end Space

/-- The three pairs of legs in the same places of two tripods. -/
def matchingPairs : Finset ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :=
  Finset.univ.image fun i : Fin 3 => (Sum.inl i, Sum.inr i)

/-- The set of the three pairs as a set of disjoint pairs. -/
def fullPairs : PairSet (Fin 3 ⊕ Fin 3) := ⟨matchingPairs, by decide, by decide⟩

theorem fullPairs_partner : ∀ l, fullPairs.partner l = Sum.swap l := by
  rintro (i | i)
  · exact fullPairs.partner_fst (p := (Sum.inl i, Sum.inr i)) (by simp [fullPairs, matchingPairs])
  · exact fullPairs.partner_snd (p := (Sum.inl i, Sum.inr i)) (by simp [fullPairs, matchingPairs])

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H]

/-- The weight of the theta graph is `6`. -/
theorem so3Weight_theta :
    so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ) (ofFin theta (Fin.elim0 : Fin 0 → H)) = 6 := by
  classical
  rw [so3Weight_ofFin _ _ theta_legsOnVertices, Fintype.sum_unique,
    Diagram.stateSum_eq_sum_comp (K := Fin 3) _ _ _
      (Sum.elim (fun p => p.2) Fin.elim0) (fun k => ⟨Sum.inl (0, k), rfl⟩) (by decide)]
  simp only [colourProduct, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    Diagram.vertexProd, epsilon, Fin.prod_univ_two, IsEmpty.forall_iff, if_true,
    Function.comp_apply, Sum.elim_inl]
  rw [show (6 : ℚ) = ((∑ x : Fin 3 → Fin 3,
      epsilonInt (x 0) (x 1) (x 2) * epsilonInt (x 0) (x 1) (x 2) : ℤ) : ℚ) by
    rw [show (∑ x : Fin 3 → Fin 3,
      epsilonInt (x 0) (x 1) (x 2) * epsilonInt (x 0) (x 1) (x 2)) = 6 by decide]
    norm_num]
  push_cast
  rfl

/-- When only legs in the same places of two tripods can be glued, the part without legs of the
weighted sum of gluings is the product of the three weights times the theta graph. -/
theorem so3Weight_zero_contraction_tripod_full (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)
    (k : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℚ) (c d : Fin 3 → H)
    (h : ∀ a b, (a, b) ∉ matchingPairs → k a b * ω (Sum.elim c d a) (Sum.elim c d b) = 0) :
    so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ)
        (contraction ω k (Sum.elim c d) ((tripod.sum tripod).cls ℚ)) =
      (∏ i, k (Sum.inl i) (Sum.inr i) * ω (c i) (d i)) *
        so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ) (ofFin theta (Fin.elim0 : Fin 0 → H)) := by
  classical
  rw [contraction_eq_sum_subset ω _ _ matchingPairs (by
      intro a b hab
      by_contra hne
      exact hab (h a b hne)),
    map_sum, Finset.sum_eq_single fullPairs ?_ ?_]
  · rw [map_smul, smul_eq_mul]
    congr 1
    rw [glueTerm_cls (Sum.elim c d) _ Sum.swap Sum.swap_swap fullPairs_partner
      (tripod.sum tripod)
      (by intro l; rcases l with l | l <;> fin_cases l <;> exact ⟨_, rfl⟩) finSumFinEquiv
      { toFun := fun l => absurd l.2 (by rcases l.1 with i | i <;> simp)
        invFun := fun i => i.elim0
        left_inv := fun l => absurd l.2 (by rcases l.1 with i | i <;> simp)
        right_inv := fun i => i.elim0 } theta (by ext x; revert x; decide),
      Subsingleton.elim (Fin.elim0 : Fin 0 → H)]
  · intro P hP hne
    have hsub : P.pairs ⊆ matchingPairs := (Finset.mem_filter.mp hP).2
    obtain ⟨p, hp, hpP⟩ := Finset.not_subset.mp fun hh =>
      hne (PairSet.ext (Finset.Subset.antisymm hsub hh))
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    have hfix : P.partner (Sum.inl i) = Sum.inl i := P.partner_of_notMem fun q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hsub hq)
      refine ⟨fun e => hpP ?_, Sum.inr_ne_inl⟩
      obtain rfl := Sum.inl_injective e
      exact hq
    have : Nonempty {l // P.partner l = l} := ⟨⟨Sum.inl i, hfix⟩⟩
    rw [map_smul, glueTerm, LinearMap.comp_apply, so3Weight_zero_ofSpace, smul_zero]
  · intro hh
    refine absurd ?_ hh
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ fullPairs, Finset.Subset.refl matchingPairs⟩

end Space

end SymplecticJacobi

end FiniteTypeFoundations

end
