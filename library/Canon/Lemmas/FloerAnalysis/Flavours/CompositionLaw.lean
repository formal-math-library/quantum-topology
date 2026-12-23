/-
The composition law of contracted maps, with any cycle of the class in the middle corner.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedComposition

/-!
# The composition law on homology

Contraction is linear in the cycle, and the contraction with a boundary is null homotopic by the
Leibniz rule.  So on homology the composite of the maps of two triples and the map of the third
add up to zero, when the third carries any cycle homologous to the image of the two cycles under
the count of the middle triple, as the top generator is (Ozsváth and Szabó, Theorem 8.16).

## Main results

* `FloerAnalysis.FlavourLevels.contract_levelDifferential`: the contraction with a boundary.
* `FloerAnalysis.FlavourLevels.levelMap_contract_sub_mem_range`: homologous cycles.
* `FloerAnalysis.FlavourLevels.levelMap_contract_comp_mem_range`: the composition law.
* `FloerAnalysis.FlavourLevels.exists_convolve_contract_comp`: its identity of coefficients.
-/

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {A B C P Q V : Type*}

/-- The contraction is additive in the chain. -/
theorem contract_add (N : A → B → C → ℤ → R) (θ θ' : B × ↥(Set.Iic (0 : ℤ)) →₀ R) :
    contract N (θ + θ') = contract N θ + contract N θ' := by
  refine funext₃ fun x v n => ?_
  simp only [contract, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

variable [Finite A] [Finite B] [Finite C]

/-- **Contraction with a boundary** is the commutator with the differentials. -/
theorem contract_levelDifferential {N : A → B → C → ℤ → R} {cA : A → A → ℤ → R}
    {cB : B → B → ℤ → R} {cC : C → C → ℤ → R} (hN : ∀ x y v n, n < 0 → N x y v n = 0)
    (hB : ∀ y y' n, n < 0 → cB y y' n = 0) (hsum : IsSummable cB (Set.Iic 0))
    (hident : ∀ x y v n, convolve (fun x v' => N x y v') cC x v n =
      convolve cA (fun x' v => N x' y v) x v n + convolve cB (fun y' v => N x y' v) y v n)
    (w : B × ↥(Set.Iic (0 : ℤ)) →₀ R) :
    contract N (levelDifferential cB (Set.Iic 0) w) + convolve cA (contract N w) =
      convolve (contract N w) cC := by
  refine funext₃ fun x v n => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, convolve_contract_left hN,
    convolve_contract_right hN,
    show contract N (levelDifferential cB (Set.Iic 0) w) x v n =
      w.sum fun q e => e * convolve cB (fun y' v => N x y' v) q.1 v (n + (q.2 : ℤ)) from
      (sum_mul_convolve (f := fun y' => N x y' v) hB (fun y n => hN x y v n) hsum w n).symm,
    ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun q _ => by rw [hident, mul_add, add_comm]

/-- **Homologous cycles give the same map on homology.** -/
theorem levelMap_contract_sub_mem_range (f : Flavour) {N : A → B → C → ℤ → R}
    {cA : A → A → ℤ → R} {cB : B → B → ℤ → R} {cC : C → C → ℤ → R}
    (hN : ∀ y, HasFiniteSupport fun x v => N x y v) (hA : HasFiniteSupport cA)
    (hB : HasFiniteSupport cB) (hC : HasFiniteSupport cC)
    (hident : ∀ x y v n, convolve (fun x v' => N x y v') cC x v n =
      convolve cA (fun x' v => N x' y v) x v n + convolve cB (fun y' v => N x y' v) y v n)
    {θ θ' : B × ↥(Set.Iic (0 : ℤ)) →₀ R}
    (hθ : θ - θ' ∈ LinearMap.range (levelDifferential cB (Set.Iic 0)))
    {v : A × f.levels →₀ R} (hv : levelDifferential cA f.levels v = 0) :
    levelMap (contract N θ) f.levels v - levelMap (contract N θ') f.levels v ∈
      LinearMap.range (levelDifferential cC f.levels) := by
  obtain ⟨w, hw⟩ := hθ
  have hG := HasFiniteSupport.contract hN w
  have hd := HasFiniteSupport.contract hN (levelDifferential cB (Set.Iic 0) w)
  refine ⟨levelMap (contract N w) f.levels v, ?_⟩
  have e := contract_levelDifferential (fun x y v n => (hN y).neg x v n) hB.neg (hB.isSummable _)
    hident w
  show levelMap cC f.levels _ = _
  rw [levelMap_levelMap hG hC, ← e, levelMap_add (hd.isSummable _) ((hA.convolve hG).isSummable _),
    LinearMap.add_apply, ← levelMap_levelMap hA hG,
    show levelMap cA f.levels v = 0 from hv, map_zero, add_zero, eq_sub_iff_add_eq, hw,
    ← LinearMap.add_apply, ← levelMap_add ((HasFiniteSupport.contract hN (θ - θ')).isSummable _)
      ((HasFiniteSupport.contract hN θ').isSummable _), ← contract_add, sub_add_cancel]

/-- **The composition law on homology**: for a cycle, the composite of the two contracted maps and
the map of any cycle homologous to the image of the two in the third triple add up to a
boundary. -/
theorem levelMap_contract_comp_mem_range [Finite P] [Finite Q] [Finite V] (f : Flavour)
    {N₁ : A → B → P → ℤ → R} {N₂ : P → C → V → ℤ → R} {N₃ : B → C → Q → ℤ → R}
    {N₄ : A → Q → V → ℤ → R} {H : A → B → C → V → ℤ → R}
    {cA : A → A → ℤ → R} {cB : B → B → ℤ → R} {cC : C → C → ℤ → R} {cQ : Q → Q → ℤ → R}
    {cV : V → V → ℤ → R} (h₁ : ∀ y, HasFiniteSupport fun x p => N₁ x y p)
    (h₂ : ∀ z, HasFiniteSupport fun p v => N₂ p z v)
    (h₃ : ∀ z, HasFiniteSupport fun y q => N₃ y z q)
    (h₄ : ∀ q, HasFiniteSupport fun x v => N₄ x q v)
    (hH : ∀ y z, HasFiniteSupport fun x v => H x y z v)
    (hA : HasFiniteSupport cA) (hB : HasFiniteSupport cB) (hC : HasFiniteSupport cC)
    (hQ : HasFiniteSupport cQ) (hV : HasFiniteSupport cV)
    (hident : ∀ x y z v n,
      convolve (fun x p => N₁ x y p) (fun p v => N₂ p z v) x v n +
          convolve (fun y q => N₃ y z q) (fun q v => N₄ x q v) y v n =
        convolve cA (fun x' v => H x' y z v) x v n + convolve cB (fun y' v => H x y' z v) y v n +
          convolve cC (fun z' v => H x y z' v) z v n +
            convolve (fun x v' => H x y z v') cV x v n)
    (hident₄ : ∀ x q v n, convolve (fun x v' => N₄ x q v') cV x v n =
      convolve cA (fun x' v => N₄ x' q v) x v n + convolve cQ (fun q' v => N₄ x q' v) q v n)
    {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential cB (Set.Iic 0) θ = 0)
    {θ' : C × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ' : levelDifferential cC (Set.Iic 0) θ' = 0)
    {θ'' : Q × ↥(Set.Iic (0 : ℤ)) →₀ R}
    (hθ'' : levelMap (contract N₃ θ') (Set.Iic 0) θ - θ'' ∈
      LinearMap.range (levelDifferential cQ (Set.Iic 0)))
    {v : A × f.levels →₀ R} (hv : levelDifferential cA f.levels v = 0) :
    levelMap (contract N₂ θ') f.levels (levelMap (contract N₁ θ) f.levels v) +
        levelMap (contract N₄ θ'') f.levels v ∈
      LinearMap.range (levelDifferential cV f.levels) := by
  obtain ⟨u, hu⟩ := levelMap_contract_sub_mem_range f h₄ hA hQ hV hident₄ hθ'' hv
  refine ⟨levelMap (contractTwice H θ θ') f.levels v - u, ?_⟩
  rw [map_sub, hu]
  have e := levelMap_contract_assoc f h₁ h₂ h₃ h₄ hH hA hB hC hV hident hθ hθ' v
  rw [show levelMap cA f.levels v = 0 from hv, map_zero, zero_add] at e
  rw [show levelDifferential cV f.levels _ = _ from e.symm]
  abel

/-- **The composition law as an identity of coefficients**, from which it passes to the
coefficients of each label when the counts take values in an algebra of labels. -/
theorem exists_convolve_contract_comp [Finite P] [Finite Q] [Finite V]
    {N₁ : A → B → P → ℤ → R} {N₂ : P → C → V → ℤ → R} {N₃ : B → C → Q → ℤ → R}
    {N₄ : A → Q → V → ℤ → R} {H : A → B → C → V → ℤ → R}
    {cA : A → A → ℤ → R} {cB : B → B → ℤ → R} {cC : C → C → ℤ → R} {cQ : Q → Q → ℤ → R}
    {cV : V → V → ℤ → R} (h₁ : ∀ y, HasFiniteSupport fun x p => N₁ x y p)
    (h₂ : ∀ z, HasFiniteSupport fun p v => N₂ p z v)
    (h₃ : ∀ z, HasFiniteSupport fun y q => N₃ y z q)
    (h₄ : ∀ q, HasFiniteSupport fun x v => N₄ x q v)
    (hH : ∀ y z, HasFiniteSupport fun x v => H x y z v)
    (hB : HasFiniteSupport cB) (hC : HasFiniteSupport cC) (hQ : HasFiniteSupport cQ)
    (hident : ∀ x y z v n,
      convolve (fun x p => N₁ x y p) (fun p v => N₂ p z v) x v n +
          convolve (fun y q => N₃ y z q) (fun q v => N₄ x q v) y v n =
        convolve cA (fun x' v => H x' y z v) x v n + convolve cB (fun y' v => H x y' z v) y v n +
          convolve cC (fun z' v => H x y z' v) z v n +
            convolve (fun x v' => H x y z v') cV x v n)
    (hident₄ : ∀ x q v n, convolve (fun x v' => N₄ x q v') cV x v n =
      convolve cA (fun x' v => N₄ x' q v) x v n + convolve cQ (fun q' v => N₄ x q' v) q v n)
    {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential cB (Set.Iic 0) θ = 0)
    {θ' : C × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ' : levelDifferential cC (Set.Iic 0) θ' = 0)
    {θ'' : Q × ↥(Set.Iic (0 : ℤ)) →₀ R}
    (hθ'' : levelMap (contract N₃ θ') (Set.Iic 0) θ - θ'' ∈
      LinearMap.range (levelDifferential cQ (Set.Iic 0))) :
    ∃ K W : A → V → ℤ → R, HasFiniteSupport K ∧ HasFiniteSupport W ∧
      convolve (contract N₁ θ) (contract N₂ θ') + contract N₄ θ'' + convolve W cV =
        convolve cA K + convolve K cV + convolve cA W := by
  obtain ⟨w, hw⟩ := hθ''
  have hK : HasFiniteSupport (contractTwice H θ θ') := HasFiniteSupport.contract
    (fun y => ⟨fun x v n hn => (HasFiniteSupport.contract
        (fun z => ⟨fun _ v n hn => (hH y z).neg x v n hn, fun _ v => (hH y z).finite x v⟩)
        θ').neg () v n hn,
      fun x v => (HasFiniteSupport.contract
        (fun z => ⟨fun _ v n hn => (hH y z).neg x v n hn, fun _ v => (hH y z).finite x v⟩)
        θ').finite () v⟩) θ
  refine ⟨contractTwice H θ θ', contract N₄ w, hK, HasFiniteSupport.contract h₄ w, ?_⟩
  rw [← contract_levelDifferential (fun x q v n => (h₄ q).neg x v n) hQ.neg (hQ.isSummable _)
      hident₄ w, hw, ← convolve_contract_assoc (fun x y p n => (h₁ y).neg x p n)
      (fun p z v n => (h₂ z).neg p v n) (fun y z q n => (h₃ z).neg y q n)
      (fun x q v n => (h₄ q).neg x v n) (fun x y z v n => (hH y z).neg x v n) hB.neg hC.neg hident
      hθ hθ' (hB.isSummable _) (hC.isSummable _)
      ((HasFiniteSupport.contract h₃ θ').isSummable _),
    show contract N₄ (levelMap (contract N₃ θ') (Set.Iic 0) θ) = contract N₄ θ'' +
      contract N₄ (levelMap (contract N₃ θ') (Set.Iic 0) θ - θ'') from by
        rw [← contract_add, add_sub_cancel]]
  abel

end FloerAnalysis.FlavourLevels

end
