/-
The signature of a finite set of oriented points.
-/
import Canon.AlgebraicTopology.Manifold.Signature

/-!
# The signature of a finite set of oriented points

The signature of an oriented complex of dimension zero is the number of its points with the sign `1`
minus the number of those with the sign `-1` (`ComplementaryLemmas.complexSignature_zero`).
-/

open AlgebraicTopology Geometry Published2.SimplicialCohomology Published2.SimplicialCup

namespace ComplementaryLemmas

section Cochains

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}

/-- When a complex has no edges, every `0`-cochain is a cocycle. -/
theorem cocycles_zero_eq_top [IsEmpty (K.Simplex 1)] : cocycles K ℝ ℝ 0 = ⊤ := by
  refine eq_top_iff.2 fun f _ => LinearMap.mem_ker.2 ?_
  have : Subsingleton ((K.simplicialChainComplex ℝ).X (0 + 1)) :=
    inferInstanceAs (Subsingleton (K.Simplex 1 →₀ ℝ))
  exact LinearMap.ext fun c => by rw [Subsingleton.elim c 0, map_zero, map_zero]

/-- The `0`-cocycles of a complex without edges are the functions on its points. -/
noncomputable def cocyclesZeroEquiv [IsEmpty (K.Simplex 1)] :
    (K.Simplex 0 → ℝ) ≃ₗ[ℝ] cocycles K ℝ ℝ 0 :=
  (Finsupp.llift ℝ ℝ ℝ (K.Simplex 0)).trans
    ((LinearEquiv.ofEq _ _ cocycles_zero_eq_top).trans Submodule.topEquiv).symm

/-- The face of a `0`-simplex spanned by its vertex is the simplex itself. -/
theorem face_zero (j : Fin (0 + 1) ↪o Fin (0 + 1)) (s : K.Simplex 0) : face j s = s := by
  refine AbstractSimplicialComplex.Simplex.ext ?_
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [s.card_eq, (face j s).card_eq])
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
  exact s.vertex_mem (j i)

/-- The quadratic form of a `0`-chain on the cocycles of a complex without edges is the sum of the
squares of the values, weighted by the coefficients of the chain. -/
theorem cupForm_cocyclesZeroEquiv [IsEmpty (K.Simplex 1)] [Fintype (K.Simplex 0)]
    (μ : K.Simplex 0 →₀ ℝ) (a : K.Simplex 0 → ℝ) :
    cupForm (K := K) (R := ℝ) 0 μ (cocyclesZeroEquiv a) = ∑ s, μ s * (a s * a s) := by
  have ha : ∀ s : K.Simplex 0, (cocyclesZeroEquiv a).1 (Finsupp.single s 1) = a s := fun s => by
    change Finsupp.llift ℝ ℝ ℝ (K.Simplex 0) a (Finsupp.single s 1) = a s
    simp
  have h : cupForm (K := K) (R := ℝ) 0 μ (cocyclesZeroEquiv a) =
      μ.sum (fun s c => c • (
        (cocyclesZeroEquiv a).1 (Finsupp.single (face (Fin.castLEOrderEmb (Nat.succ_le_succ
          (Nat.le_add_right 0 0))) s) 1) *
        (cocyclesZeroEquiv a).1 (Finsupp.single (face (Fin.natAddOrderEmb 0) s) 1))) := rfl
  have h' : cupForm (K := K) (R := ℝ) 0 μ (cocyclesZeroEquiv a) =
      μ.sum (fun s c => c * (a s * a s)) := h.trans (Finsupp.sum_congr fun s _ => by
    rw [face_zero, face_zero, ha, smul_eq_mul])
  rw [h', Finsupp.sum_fintype μ (fun s c => c * (a s * a s)) fun s => zero_mul _]

/-- The quadratic form of a `0`-chain on the cocycles of a complex without edges has as many
positive squares as the chain has positive coefficients, and as many negative squares as it has
negative coefficients. -/
theorem sigPos_cupForm_zero [IsEmpty (K.Simplex 1)] [Finite (K.Simplex 0)]
    (μ : K.Simplex 0 →₀ ℝ) :
    sigPos (M := cocycles K ℝ ℝ 0) (cupForm (K := K) (R := ℝ) 0 μ) = {s | 0 < μ s}.ncard ∧
      sigNeg (M := cocycles K ℝ ℝ 0) (cupForm (K := K) (R := ℝ) 0 μ) = {s | μ s < 0}.ncard := by
  have := Fintype.ofFinite (K.Simplex 0)
  have h : QuadraticMap.Equivalent (cupForm (K := K) (R := ℝ) 0 μ)
      (QuadraticMap.weightedSumSquares ℝ μ) := by
    refine ⟨⟨cocyclesZeroEquiv.symm, fun z => ?_⟩⟩
    obtain ⟨a, rfl⟩ := cocyclesZeroEquiv.surjective z
    rw [cupForm_cocyclesZeroEquiv]
    simp
  exact ⟨QuadraticForm.sigPos_of_equiv_weightedSumSquares h,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares h⟩

end Cochains

section Signs

/-- The sum of finitely many signs is the number of those that are `1` minus the number of those
that are `-1`. -/
theorem sum_units_eq_ncard_sub_ncard {X : Type*} [Fintype X] (ε : X → ℤˣ) :
    ∑ s, (ε s : ℤ) =
      ({s | 0 < ((ε s : ℤ) : ℝ)}.ncard : ℤ) - ({s | ((ε s : ℤ) : ℝ) < 0}.ncard : ℤ) := by
  classical
  have hpos : {s | 0 < ((ε s : ℤ) : ℝ)} = (Finset.univ.filter fun s => ε s = 1 : Finset X) := by
    ext s
    rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
  have hneg : {s | ((ε s : ℤ) : ℝ) < 0} = (Finset.univ.filter fun s => ¬ ε s = 1 : Finset X) := by
    ext s
    rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
  have h1 : ∑ s with ε s = 1, (ε s : ℤ) = ((Finset.univ.filter fun s => ε s = 1).card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun s hs => by
      rw [(Finset.mem_filter.1 hs).2]; rfl]
    simp
  have h2 : ∑ s with ¬ ε s = 1, (ε s : ℤ) =
      -((Finset.univ.filter fun s => ¬ ε s = 1).card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) fun s hs => by
      rw [(Int.units_eq_one_or (ε s)).resolve_left (Finset.mem_filter.1 hs).2]; rfl]
    simp
  rw [hpos, hneg, Set.ncard_coe_finset, Set.ncard_coe_finset,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => ε s = 1), h1, h2, sub_eq_add_neg]

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L : SimplicialComplex ℝ E}

/-- The coefficient of a simplex in the signed sum of the simplices of a finite complex is its
sign. -/
theorem signedSum_apply {n : ℕ} [Finite (L.abstractComplex.Simplex n)]
    (ε : L.abstractComplex.Simplex n → ℤˣ) (t : L.abstractComplex.Simplex n) :
    L.signedSum n ε t = ε t := by
  classical
  have := Fintype.ofFinite (L.abstractComplex.Simplex n)
  rw [SimplicialComplex.signedSum, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single t (fun s _ hst => Finsupp.single_eq_of_ne hst.symm)
      (fun h => absurd (Finset.mem_univ t) h), Finsupp.single_eq_same]

variable [LinearOrder L.vertices]

/-- The signature of an oriented complex of dimension zero is the sum of the signs of its points. -/
theorem complexSignature_zero [IsEmpty (L.abstractComplex.Simplex 1)]
    [Fintype (L.abstractComplex.Simplex 0)] (o : L.CycleOrientation (0 + 0)) :
    complexSignature o = ∑ t : L.abstractComplex.Simplex 0, (o.sign t : ℤ) := by
  have h := sigPos_cupForm_zero (K := L.abstractComplex)
    ((L.signedSum 0 o.sign).mapRange ((↑) : ℤ → ℝ) Int.cast_zero)
  have hμ : ∀ t, (L.signedSum 0 o.sign).mapRange ((↑) : ℤ → ℝ) Int.cast_zero t =
      ((o.sign t : ℤ) : ℝ) := fun t => by rw [Finsupp.mapRange_apply, signedSum_apply]
  simp only [hμ] at h
  rw [sum_units_eq_ncard_sub_ncard]
  exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) h.1 h.2

end Signs

end ComplementaryLemmas
