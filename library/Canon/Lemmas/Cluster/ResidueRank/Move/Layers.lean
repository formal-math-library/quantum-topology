/-
The weights of a graph between two layers and the algebra of the first layer.
-/
import Canon.Lemmas.Cluster.ResidueRank.Move.Reduction

/-!
# Graphs between two layers

For a graph without edges inside `U` and inside `T` the link weight of block sizes supported on
`U ∪ T` is, after splitting and up to a sign, the product over the variables of `T` of polynomials
with coefficients symmetric in the variables of `U`. So the rank of the graph is the rank of a
matrix of minors over the algebra of `U`.

## Main results

* `Cluster.ResidueRank.graphRank_add_eq_formRank`: the rank of a graph between two layers.
* `Cluster.ResidueRank.layerHom`, `Cluster.ResidueRank.layerForm`: the algebra of a layer.
-/

noncomputable section

open MvPolynomial

namespace Cluster.ResidueRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {β : ι → ℕ}

/-- A polynomial with block-symmetric coefficients over the algebra of these. -/
def symPoly (p : Polynomial (MvPolynomial (Var β) K)) (h : ∀ i, p.coeff i ∈ blockSymmetric K β) :
    Polynomial (blockSymmetric K β) :=
  ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i ⟨p.coeff i, h i⟩

omit [Fintype ι] [DecidableEq ι] in
/-- It has the given image. -/
@[simp]
theorem map_symPoly (p : Polynomial (MvPolynomial (Var β) K))
    (h : ∀ i, p.coeff i ∈ blockSymmetric K β) :
    (symPoly p h).map (blockSymmetric K β).val.toRingHom = p := by
  rw [symPoly, Polynomial.map_sum]
  conv_rhs => rw [p.as_sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp

omit [Fintype ι] [DecidableEq ι] in
/-- It has the given degree. -/
theorem natDegree_symPoly (p : Polynomial (MvPolynomial (Var β) K))
    (h : ∀ i, p.coeff i ∈ blockSymmetric K β) : (symPoly p h).natDegree = p.natDegree := by
  conv_rhs => rw [← map_symPoly p h]
  exact (Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _).symm

/-- The product of the polynomials of the blocks with multiplicities `a k j`. -/
def linkPoly (K : Type*) [Field K] (a : ι → ι → ℕ) (μ : ι → ℕ) (j : ι) :
    Polynomial (blockSymmetric K μ) :=
  ∏ k, symPoly (blockPoly K μ k) (coeff_blockPoly_mem k) ^ a k j

omit [DecidableEq ι] in
/-- Its image. -/
theorem map_linkPoly (a : ι → ι → ℕ) (j : ι) :
    (linkPoly K a β j).map (blockSymmetric K β).val.toRingHom =
      ∏ k, blockPoly K β k ^ a k j := by
  simp only [linkPoly, Polynomial.map_prod, Polynomial.map_pow, map_symPoly]

omit [DecidableEq ι] in
/-- Its degree. -/
theorem natDegree_linkPoly (a : ι → ι → ℕ) (j : ι) :
    (linkPoly K a β j).natDegree = ∑ k, a k j * β k := by
  rw [← Polynomial.natDegree_map_eq_of_injective
      (f := (blockSymmetric K β).val.toRingHom) Subtype.val_injective, map_linkPoly,
    Polynomial.natDegree_prod_of_monic _ _ fun k _ => (monic_blockPoly k).pow _]
  simp [(monic_blockPoly _).natDegree_pow, natDegree_blockPoly]

omit [Fintype ι] [DecidableEq ι] in
/-- The link weight is block-symmetric. -/
theorem linkWeight_mem (E : Finset (ι × ι)) (β : ι → ℕ) :
    linkWeight K E β ∈ blockSymmetric K β := fun e => by
  simp only [linkWeight, map_prod, map_sub, rename_X]
  refine Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (e d.1) _ _ fun x => Fintype.prod_equiv (e d.2) _ _ fun y => ?_
  simp [Equiv.sigmaCongrRight]

variable {μ ν : ι → ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- The polynomial of a block of the first layer at a variable of the second, both ways round. -/
theorem prod_sub_splitVars {k j : ι} (hk : ν k = 0) (hj : μ j = 0) :
    (∏ x : Fin ((μ + ν) k), ∏ y : Fin ((μ + ν) j),
        (splitVars (sumSplit μ ν) K (X ⟨j, y⟩) - splitVars (sumSplit μ ν) K (X ⟨k, x⟩))) =
      ∏ r : Fin (ν j), Polynomial.aeval
        (X ⟨j, r⟩ : MvPolynomial (Var ν) (MvPolynomial (Var μ) K)) (blockPoly K μ k) := by
  have : IsEmpty (Fin (ν k)) := by rw [hk]; infer_instance
  have : IsEmpty (Fin (μ j)) := by rw [hj]; infer_instance
  rw [Finset.prod_comm, ← Fintype.prod_equiv (sumSplit μ ν j) _ _ fun v => rfl,
    Fintype.prod_sum_type, Fintype.prod_empty, one_mul]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [← Fintype.prod_equiv (sumSplit μ ν k) _ _ fun v => rfl, Fintype.prod_sum_type,
    Fintype.prod_empty (ι := Fin (ν k)), mul_one]
  simp [blockPoly, algebraMap_eq]

/-- The link weight between two layers after the splitting. -/
theorem exists_splitVars_linkWeight {U T : Finset ι} (hTU : Disjoint T U)
    (hμ : ∀ k ∉ U, μ k = 0) (hν : ∀ k ∉ T, ν k = 0) (E : Finset (ι × ι))
    (hE : ∀ e ∈ E, ¬(e.1 ∈ U ∧ e.2 ∈ U) ∧ ¬(e.1 ∈ T ∧ e.2 ∈ T)) :
    ∃ ε : K, ε ≠ 0 ∧ C (C ε) * splitVars (sumSplit μ ν) K (linkWeight K E (μ + ν)) =
      ∏ j, ∏ k, (∏ r : Fin (ν j), Polynomial.aeval
          (X ⟨j, r⟩ : MvPolynomial (Var ν) (MvPolynomial (Var μ) K)) (blockPoly K μ k)) ^
        (if k ∈ U ∧ j ∈ T then (if (k, j) ∈ E then 1 else 0) + (if (j, k) ∈ E then 1 else 0)
          else 0) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp [linkWeight]⟩
  | insert e E he ih =>
    obtain ⟨ε, hε, h⟩ := ih fun d hd => hE d (Finset.mem_insert_of_mem hd)
    obtain ⟨e1, e2⟩ := e
    obtain ⟨hU, hT⟩ := hE _ (Finset.mem_insert_self _ _)
    set G := fun j k => ∏ r : Fin (ν j), Polynomial.aeval
      (X ⟨j, r⟩ : MvPolynomial (Var ν) (MvPolynomial (Var μ) K)) (blockPoly K μ k)
    set g := splitVars (sumSplit μ ν) K (∏ x : Fin ((μ + ν) e1), ∏ y : Fin ((μ + ν) e2),
      (X ⟨e1, x⟩ - X ⟨e2, y⟩))
    have hUT : ∀ k, k ∈ U → k ∉ T := fun k hk hk' => Finset.disjoint_left.1 hTU hk' hk
    have single : ∀ k₀ j₀, ∏ j, ∏ k, G j k ^ (if k = k₀ ∧ j = j₀ then 1 else 0) = G j₀ k₀ := by
      intro k₀ j₀
      rw [Fintype.prod_eq_single j₀, Fintype.prod_eq_single k₀] <;> intros <;> simp [*]
    have key : ∃ s : K, s ≠ 0 ∧ C (C s) * g = ∏ j, ∏ k, G j k ^
        (if k ∈ U ∧ j ∈ T then (if (k, j) = (e1, e2) then 1 else 0) +
          (if (j, k) = (e1, e2) then 1 else 0) else 0) := by
      by_cases h1 : e1 ∈ U ∧ e2 ∈ T
      · refine ⟨(-1) ^ ((μ + ν) e1 * (μ + ν) e2), by simp, ?_⟩
        have hexp : ∀ j k, (if k ∈ U ∧ j ∈ T then (if (k, j) = (e1, e2) then 1 else 0) +
            (if (j, k) = (e1, e2) then 1 else 0) else 0) = if k = e1 ∧ j = e2 then 1 else 0 := by
          intro j k
          by_cases hkj : k = e1 ∧ j = e2
          · obtain ⟨rfl, rfl⟩ := hkj
            have : j ≠ k := fun hc => hUT k h1.1 (hc ▸ h1.2)
            simp [h1, this]
          · rw [if_neg hkj]
            split_ifs with hk ha hb hb <;> first | rfl | exfalso
            all_goals first
              | exact hkj (Prod.mk.injEq .. ▸ ha)
              | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb; exact hUT _ h1.1 hk.2)
        simp only [hexp, single, g, G, map_prod, map_sub, map_pow, map_neg, map_one]
        rw [← prod_sub_splitVars (hν e1 (hUT e1 h1.1))
          (hμ e2 fun hc => hUT e2 hc h1.2), pow_mul', ← Fin.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun y _ => by ring
      · by_cases h2 : e2 ∈ U ∧ e1 ∈ T
        · refine ⟨1, one_ne_zero, ?_⟩
          have hexp : ∀ j k, (if k ∈ U ∧ j ∈ T then (if (k, j) = (e1, e2) then 1 else 0) +
              (if (j, k) = (e1, e2) then 1 else 0) else 0) = if k = e2 ∧ j = e1 then 1 else 0 := by
            intro j k
            by_cases hkj : k = e2 ∧ j = e1
            · obtain ⟨rfl, rfl⟩ := hkj
              have : k ≠ j := fun hc => hUT k h2.1 (hc.symm ▸ h2.2)
              simp [h2, this]
            · rw [if_neg hkj]
              split_ifs with hk ha hb hb <;> first | rfl | exfalso
              all_goals first
                | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha; exact hUT _ hk.1 h2.2)
                | exact hkj (Prod.mk.inj hb).symm
          simp only [hexp, single, g, G, map_prod, map_sub, map_one, one_mul]
          rw [Finset.prod_comm]
          exact prod_sub_splitVars (hν e2 (hUT e2 h2.1)) (hμ e1 fun hc => hUT e1 hc h2.2)
        · refine ⟨1, one_ne_zero, ?_⟩
          have hg : g = 1 := by
            have hz : (μ + ν) e1 = 0 ∨ (μ + ν) e2 = 0 := by
              simp only [Pi.add_apply, Nat.add_eq_zero_iff]
              by_cases a1 : e1 ∈ U
              · have a2 : e2 ∉ U := fun hc => hU ⟨a1, hc⟩
                exact Or.inr ⟨hμ e2 a2, hν e2 fun hc => h1 ⟨a1, hc⟩⟩
              · by_cases a3 : e1 ∈ T
                · exact Or.inr ⟨hμ e2 fun hc => h2 ⟨hc, a3⟩, hν e2 fun hc => hT ⟨a3, hc⟩⟩
                · exact Or.inl ⟨hμ e1 a1, hν e1 a3⟩
            rcases hz with hz | hz
            · have : IsEmpty (Fin ((μ + ν) e1)) := by rw [hz]; infer_instance
              simp [g]
            · have : IsEmpty (Fin ((μ + ν) e2)) := by rw [hz]; infer_instance
              simp [g]
          rw [hg, map_one, map_one, one_mul]
          refine (Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun k _ => ?_).symm
          have e0 : (if k ∈ U ∧ j ∈ T then (if (k, j) = (e1, e2) then 1 else 0) +
              (if (j, k) = (e1, e2) then 1 else 0) else 0) = 0 := by
            split_ifs with hk ha hb hb <;> first | rfl | exfalso
            all_goals first
              | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha; exact h1 hk)
              | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb; exact h2 hk)
          rw [e0, pow_zero]
    obtain ⟨s, hs, hg⟩ := key
    refine ⟨s * ε, mul_ne_zero hs hε, ?_⟩
    rw [linkWeight, Finset.prod_insert he, map_mul]
    simp only [C_mul]
    calc _ = (C (C s) * g) * (C (C ε) * splitVars (sumSplit μ ν) K (linkWeight K E (μ + ν))) := by
          simp only [g, linkWeight, map_mul]
          ring
      _ = _ := by
          rw [hg, h, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← pow_add]
          congr 1
          have hins : ∀ d : ι × ι, (if d = (e1, e2) then 1 else 0) + (if d ∈ E then 1 else 0) =
              if d ∈ insert (e1, e2) E then 1 else 0 := fun d => by
            rcases eq_or_ne d (e1, e2) with rfl | hd
            · simp [he]
            · simp [hd]
          by_cases hkj : k ∈ U ∧ j ∈ T
          · rw [if_pos hkj, if_pos hkj, if_pos hkj, ← hins, ← hins]
            ring
          · rw [if_neg hkj, if_neg hkj, if_neg hkj]

variable [CharZero K] {A : Type*} [CommRing A] [Algebra K A]

/-- **The rank of a graph between two layers.** -/
theorem graphRank_add_eq_formRank {U T : Finset ι} (hTU : Disjoint T U) {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, ¬(e.1 ∈ U ∧ e.2 ∈ U) ∧ ¬(e.1 ∈ T ∧ e.2 ∈ T)) {a : ι → ι → ℕ}
    (ha : ∀ k j, a k j = if k ∈ U ∧ j ∈ T then
      (if (k, j) ∈ E then 1 else 0) + (if (j, k) ∈ E then 1 else 0) else 0)
    {γ : ι → ℤ} (hμ : ∀ k ∉ U, μ k = 0) (hν : ∀ k ∉ T, ν k = 0)
    (hμγ : ∀ k, μ k ≠ 0 → 0 < γ k) (hνγ : ∀ k, ν k ≠ 0 → 0 < γ k)
    (ψ : blockSymmetric K μ →ₐ[K] A) (hψ : Function.Surjective ψ) (l : A →ₗ[K] K) {c : K}
    (hc : c ≠ 0)
    (hl : ∀ s : blockSymmetric K μ, l (ψ s) = c * coeffResidue γ μ 1
      (blockVandermonde K μ * blockVandermonde K μ * (s : MvPolynomial (Var μ) K)))
    {sz : ι → ℕ} (hsz : ∀ j, ν j ≠ 0 → sz j = (γ j).toNat) :
    graphRank K E γ (μ + ν) = formRank l (tupleMinor
      (fun j => hankel (Polynomial.reflect (∑ k, a k j * μ k) ((linkPoly K a μ j).map ψ.toRingHom))
        (((∑ k, a k j * μ k : ℕ) : ℤ) - sz j + 1) (sz j) (sz j)) ν) := by
  obtain ⟨ε, hε, h⟩ := exists_splitVars_linkWeight (K := K) hTU hμ hν E hE
  have hw : linkWeight K E (μ + ν) * C ε ∈ blockSymmetric K (μ + ν) :=
    mul_mem (linkWeight_mem E _) ((blockSymmetric K (μ + ν)).algebraMap_mem ε)
  rw [graphRank, ← rank_mul_unit γ (linkWeight K E (μ + ν))
    ((blockSymmetric K (μ + ν)).algebraMap_mem ε) (by simpa using hε)]
  refine rank_eq_formRank_tupleMinor (fun k => ?_) hw hμγ hνγ ψ hψ l hc hl _ ?_
    (fun j => (natDegree_linkPoly a j).le) hsz
  · by_cases hk : k ∈ U
    · exact Or.inr (hν k fun hc => Finset.disjoint_left.1 hTU hc hk)
    · exact Or.inl (hμ k hk)
  · rw [map_mul, show splitVars (sumSplit μ ν) K (C ε) = C (C ε) by
        simp [splitVars, algebraMap_eq, IsScalarTower.algebraMap_apply K (MvPolynomial (Var μ) K)
          (MvPolynomial (Var ν) (MvPolynomial (Var μ) K))], mul_comm, h]
    simp only [map_linkPoly, map_prod, map_pow, ha, ← Finset.univ_sigma_univ, Finset.prod_sigma,
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_comm]

section Layer

variable {n κ : ι → ℕ} (f : ∀ k, Fin (μ k) ⊕ Fin (κ k) ≃ Fin (n k))

/-- Symmetric polynomials of a layer in its algebra. -/
def layerHom (K : Type*) [Field K] [CharZero K] : blockSymmetric K μ →ₐ[K] flagAlgebra f K :=
  ((partHom f K).comp (blockSymmetric K μ).val).codRestrict (flagAlgebra f K)
    fun s => partHom_mem f s.2

/-- The same for the complementary layer, into the same algebra. -/
def coLayerHom (K : Type*) [Field K] [CharZero K] : blockSymmetric K κ →ₐ[K] flagAlgebra f K :=
  ((partHom (swapParts f) K).comp (blockSymmetric K κ).val).codRestrict (flagAlgebra f K)
    fun s => flagAlgebra_swap (K := K) f ▸ partHom_mem (swapParts f) s.2

/-- The functional of a layer. -/
def layerForm (K : Type*) [Field K] [CharZero K] : flagAlgebra f K →ₗ[K] K :=
  flagForm f K ∘ₗ (flagAlgebra f K).val.toLinearMap

/-- The map of a layer is onto. -/
theorem layerHom_surjective : Function.Surjective (layerHom f K) := fun z => by
  obtain ⟨s, hs, h⟩ := exists_partHom_eq f z.2
  exact ⟨⟨s, hs⟩, Subtype.ext h⟩

/-- So is that of the complementary layer. -/
theorem coLayerHom_surjective : Function.Surjective (coLayerHom f K) := fun z => by
  obtain ⟨s, hs, h⟩ := exists_partHom_eq (swapParts f) (K := K)
    (z := (z : Coinvariant K n)) ((flagAlgebra_swap (K := K) f).symm ▸ z.2)
  exact ⟨⟨s, hs⟩, Subtype.ext h⟩

omit [DecidableEq ι] [CharZero K] in
/-- Exponents matter only at the vertices with variables. -/
theorem coeffResidue_congr {γ γ' : ι → ℤ} (h : ∀ k, β k ≠ 0 → γ k = γ' k)
    (w : MvPolynomial (Var β) K) : coeffResidue γ β w = coeffResidue γ' β w := by
  have h' : ∀ v : Var β, γ v.1 = γ' v.1 := fun v => h _ fun h0 => absurd v.2.isLt (by simp [h0])
  unfold coeffResidue
  simp only [h']

/-- The functional is the residue of the layer. -/
theorem exists_layerForm {γ : ι → ℤ} (hγ : ∀ k, μ k ≠ 0 → γ k = n k) :
    ∃ c : K, c ≠ 0 ∧ ∀ s : blockSymmetric K μ, layerForm f K (layerHom f K s) =
      c * coeffResidue γ μ 1
        (blockVandermonde K μ * blockVandermonde K μ * (s : MvPolynomial (Var μ) K)) := by
  obtain ⟨c, hc, h⟩ := exists_flagForm_partHom (K := K) f
  exact ⟨c, hc, fun s => by rw [coeffResidue_congr hγ]; exact h s⟩

/-- The functional is the residue of the complementary layer. -/
theorem exists_layerForm_coLayerHom {γ : ι → ℤ} (hγ : ∀ k, κ k ≠ 0 → γ k = n k) :
    ∃ c : K, c ≠ 0 ∧ ∀ s : blockSymmetric K κ, layerForm f K (coLayerHom f K s) =
      c * coeffResidue γ κ 1
        (blockVandermonde K κ * blockVandermonde K κ * (s : MvPolynomial (Var κ) K)) := by
  obtain ⟨c, hc, h⟩ := exists_flagForm_partHom (K := K) (swapParts f)
  refine ⟨c, hc, fun s => ?_⟩
  rw [coeffResidue_congr hγ, ← h s, flagForm_swap f]
  rfl

/-- The polynomials of the two layers multiply to a power. -/
theorem map_linkPoly_mul (a : ι → ι → ℕ) (j : ι) :
    (linkPoly K a μ j).map (layerHom f K).toRingHom *
        (linkPoly K a κ j).map (coLayerHom f K).toRingHom =
      Polynomial.X ^ ∑ k, a k j * n k := by
  refine Polynomial.map_injective (flagAlgebra f K).val.toRingHom Subtype.val_injective ?_
  rw [Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, Polynomial.map_pow,
    Polynomial.map_X]
  change (linkPoly K a μ j).map ((partHom f K).toRingHom.comp
      (blockSymmetric K μ).val.toRingHom) *
    (linkPoly K a κ j).map ((partHom (swapParts f) K).toRingHom.comp
      (blockSymmetric K κ).val.toRingHom) = _
  rw [← Polynomial.map_map, ← Polynomial.map_map, map_linkPoly, map_linkPoly]
  simp only [Polynomial.map_prod, Polynomial.map_pow, ← Finset.prod_mul_distrib]
  refine Eq.trans ?_ (Finset.prod_pow_eq_pow_sum Finset.univ (fun k => a k j * n k)
    (Polynomial.X : Polynomial (Coinvariant K n)))
  exact Finset.prod_congr rfl fun k _ => by
    rw [mul_comm (a k j), pow_mul, ← map_partHom_mul_swap f k]
    exact (mul_pow (M := Polynomial (Coinvariant K n)) _ _ _).symm

end Layer

end Cluster.ResidueRank

end
