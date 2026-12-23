/-
The composition law of the maps that contract two bilinear counts with cycles.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedContraction

/-!
# The composition law of contracted maps

In a quadruple let `N₁, N₂, N₃, N₄` count the triangles of its four triples and `H` the rectangles,
each with multiplicities, and let them satisfy the associativity identity for the counts of discs
of the four sides.  For cycles `θ` and `θ'` in the middle complexes the composite of the two maps
`N₁(· ⊗ θ)` and `N₂(· ⊗ θ')` and the map `N₄(· ⊗ N₃(θ ⊗ θ'))` then add up to a null-homotopic map
on the levels of every flavour (Ozsváth and Szabó, Theorem 8.16).  This is the composition law of
the maps of two-handles.

## Main results

* `FloerAnalysis.FlavourLevels.convolve_contract_assoc`: the identity of coefficients.
* `FloerAnalysis.FlavourLevels.levelDifferential_levelMap_contract`: `N₃(θ ⊗ θ')` is a cycle.
* `FloerAnalysis.FlavourLevels.levelMap_contract_assoc`: the homotopy on the levels of a flavour.
-/

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {A B C P Q V : Type*}

/-- A contraction of counts with finite support has finite support. -/
theorem HasFiniteSupport.contract {N : A → B → C → ℤ → R}
    (hN : ∀ y, HasFiniteSupport fun x v => N x y v) (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) :
    HasFiniteSupport (FlavourLevels.contract N θ) where
  neg := contract_eq_zero_of_neg (fun x y v n hn => (hN y).neg x v n hn) θ
  finite x v := by
    refine (θ.support.finite_toSet.biUnion fun q _ =>
      ((hN q.1).finite x v).image fun m => m - (q.2 : ℤ)).subset fun n hn => ?_
    obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    simp only [Set.mem_iUnion]
    exact ⟨q, hq, n + (q.2 : ℤ), right_ne_zero_of_mul hne, add_sub_cancel_right _ _⟩

/-- **The image of two cycles under the count of the middle triple is a cycle.** -/
theorem levelDifferential_levelMap_contract [Finite B] [Finite C] [Finite Q]
    {N : B → C → Q → ℤ → R} {cB : B → B → ℤ → R} {cC : C → C → ℤ → R} {cQ : Q → Q → ℤ → R}
    (hN : ∀ y z q n, n < 0 → N y z q n = 0) (hB : ∀ y y' n, n < 0 → cB y y' n = 0)
    (hC : ∀ z z' n, n < 0 → cC z z' n = 0) (hQ : ∀ q q' n, n < 0 → cQ q q' n = 0)
    (hident : ∀ y z q n, convolve (fun y q' => N y z q') cQ y q n =
      convolve cB (fun y' q => N y' z q) y q n + convolve cC (fun z' q => N y z' q) z q n)
    {θ' : C × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ' : levelDifferential cC (Set.Iic 0) θ' = 0)
    (hBs : IsSummable cB (Set.Iic 0)) (hCs : IsSummable cC (Set.Iic 0))
    (hQs : IsSummable cQ (Set.Iic 0)) (hGs : IsSummable (contract N θ') (Set.Iic 0))
    (hGQs : IsSummable (convolve (contract N θ') cQ) (Set.Iic 0))
    {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential cB (Set.Iic 0) θ = 0) :
    levelDifferential cQ (Set.Iic 0) (levelMap (contract N θ') (Set.Iic 0) θ) = 0 := by
  have hG := contract_eq_zero_of_neg hN θ'
  have e := convolve_contract hN hC hCs hident hθ'
  show levelMap cQ _ _ = 0
  rw [← LinearMap.comp_apply, levelMap_comp hG hQ hGs hQs hGQs, e,
    ← levelMap_comp hB hG hBs hGs (e ▸ hGQs), LinearMap.comp_apply,
    show levelMap cB (Set.Iic (0 : ℤ)) θ = 0 from hθ, map_zero]

variable {N₁ : A → B → P → ℤ → R} {N₂ : P → C → V → ℤ → R} {N₃ : B → C → Q → ℤ → R}
  {N₄ : A → Q → V → ℤ → R} {H : A → B → C → V → ℤ → R}
  {cA : A → A → ℤ → R} {cB : B → B → ℤ → R} {cC : C → C → ℤ → R} {cV : V → V → ℤ → R}

/-- The coefficients of the homotopy: rectangles with both cycles in their middle corners. -/
def contractTwice (H : A → B → C → V → ℤ → R) (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (θ' : C × ↥(Set.Iic (0 : ℤ)) →₀ R) : A → V → ℤ → R :=
  contract (fun x y v n => contract (fun (_ : Unit) z v => H x y z v) θ' () v n) θ

/-- **Associativity with two cycles**, as an identity of coefficients. -/
theorem convolve_contract_assoc [Finite A] [Finite B] [Finite C] [Finite P] [Finite Q] [Finite V]
    (h₁ : ∀ x y p n, n < 0 → N₁ x y p n = 0) (h₂ : ∀ p z v n, n < 0 → N₂ p z v n = 0)
    (h₃ : ∀ y z q n, n < 0 → N₃ y z q n = 0) (h₄ : ∀ x q v n, n < 0 → N₄ x q v n = 0)
    (hH : ∀ x y z v n, n < 0 → H x y z v n = 0)
    (hB : ∀ y y' n, n < 0 → cB y y' n = 0) (hC : ∀ z z' n, n < 0 → cC z z' n = 0)
    (hident : ∀ x y z v n,
      convolve (fun x p => N₁ x y p) (fun p v => N₂ p z v) x v n +
          convolve (fun y q => N₃ y z q) (fun q v => N₄ x q v) y v n =
        convolve cA (fun x' v => H x' y z v) x v n + convolve cB (fun y' v => H x y' z v) y v n +
          convolve cC (fun z' v => H x y z' v) z v n +
            convolve (fun x v' => H x y z v') cV x v n)
    {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential cB (Set.Iic 0) θ = 0)
    {θ' : C × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ' : levelDifferential cC (Set.Iic 0) θ' = 0)
    (hBs : IsSummable cB (Set.Iic 0)) (hCs : IsSummable cC (Set.Iic 0))
    (hGs : IsSummable (contract N₃ θ') (Set.Iic 0)) :
    convolve (contract N₁ θ) (contract N₂ θ') +
        contract N₄ (levelMap (contract N₃ θ') (Set.Iic 0) θ) =
      convolve cA (contractTwice H θ θ') + convolve (contractTwice H θ θ') cV := by
  set H₁ : A → B → V → ℤ → R := fun x y v n => contract (fun (_ : Unit) z v => H x y z v) θ' () v n
  have hH₁ : ∀ x y v n, n < 0 → H₁ x y v n = 0 := fun x y v n hn =>
    contract_eq_zero_of_neg (fun _ z v n hn => hH x y z v n hn) θ' () v n hn
  -- the identity with `θ'` in the third corner
  have key : ∀ x y v n, convolve (fun x p => N₁ x y p) (contract N₂ θ') x v n +
      convolve (contract N₃ θ') (fun q v => N₄ x q v) y v n =
      convolve cA (fun x' v => H₁ x' y v) x v n + convolve cB (fun y' v => H₁ x y' v) y v n +
        convolve (fun x v' => H₁ x y v') cV x v n := fun x y v n => by
    have h0 := sum_mul_convolve_eq_zero (f := fun z' => H x y z' v) hC
      (fun z n => hH x y z v n) hCs hθ' n
    rw [convolve_contract_right h₂, convolve_contract_left h₃,
      show (fun x' v => H₁ x' y v) = contract (fun x' z v => H x' y z v) θ' from rfl,
      show (fun y' v => H₁ x y' v) = contract (fun y' z v => H x y' z v) θ' from rfl,
      convolve_contract_right (fun x' z v n => hH x' y z v n),
      convolve_contract_right (fun y' z v n => hH x y' z v n),
      convolve_contract_left (fun x' z v n => hH x' y z v n), ← Finsupp.sum_add,
      ← add_zero (Finsupp.sum θ' _ + Finsupp.sum θ' _), ← h0]
    simp only [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun q _ => ?_
    simp only [← mul_add]
    rw [hident x y q.1 v (n + (q.2 : ℤ))]
    rfl
  refine funext₃ fun x v n => ?_
  have h0 := sum_mul_convolve_eq_zero (f := fun y' => H₁ x y' v) hB
    (fun y n => hH₁ x y v n) hBs hθ n
  simp only [Pi.add_apply]
  rw [show contractTwice H θ θ' = contract H₁ θ from rfl, convolve_contract_left h₁,
    convolve_contract_right hH₁, convolve_contract_left hH₁,
    show contract N₄ (levelMap (contract N₃ θ') (Set.Iic 0) θ) x v n =
      θ.sum fun q e => e * convolve (contract N₃ θ') (fun q v => N₄ x q v) q.1 v (n + (q.2 : ℤ))
      from (sum_mul_convolve (f := fun q => N₄ x q v) (contract_eq_zero_of_neg h₃ θ')
        (fun q n => h₄ x q v n) hGs θ n).symm,
    ← Finsupp.sum_add,
    ← add_zero (Finsupp.sum θ (fun q e => e * convolve cA _ x v (n + (q.2 : ℤ)))), ← h0]
  simp only [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun q _ => ?_
  simp only [← mul_add]
  rw [key x q.1 v (n + (q.2 : ℤ))]
  rfl

/-- **The composition law**: on the levels of a flavour the composite of the two contracted maps
and the map of the image of the cycles add up to `∂ H + H ∂`. -/
theorem levelMap_contract_assoc [Finite A] [Finite B] [Finite C] [Finite P] [Finite Q] [Finite V]
    (f : Flavour) (h₁ : ∀ y, HasFiniteSupport fun x p => N₁ x y p)
    (h₂ : ∀ z, HasFiniteSupport fun p v => N₂ p z v)
    (h₃ : ∀ z, HasFiniteSupport fun y q => N₃ y z q)
    (h₄ : ∀ q, HasFiniteSupport fun x v => N₄ x q v)
    (hH : ∀ y z, HasFiniteSupport fun x v => H x y z v)
    (hA : HasFiniteSupport cA) (hB : HasFiniteSupport cB) (hC : HasFiniteSupport cC)
    (hV : HasFiniteSupport cV)
    (hident : ∀ x y z v n,
      convolve (fun x p => N₁ x y p) (fun p v => N₂ p z v) x v n +
          convolve (fun y q => N₃ y z q) (fun q v => N₄ x q v) y v n =
        convolve cA (fun x' v => H x' y z v) x v n + convolve cB (fun y' v => H x y' z v) y v n +
          convolve cC (fun z' v => H x y z' v) z v n +
            convolve (fun x v' => H x y z v') cV x v n)
    {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential cB (Set.Iic 0) θ = 0)
    {θ' : C × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ' : levelDifferential cC (Set.Iic 0) θ' = 0)
    (v : A × f.levels →₀ R) :
    levelMap (contract N₂ θ') f.levels (levelMap (contract N₁ θ) f.levels v) +
        levelMap (contract N₄ (levelMap (contract N₃ θ') (Set.Iic 0) θ)) f.levels v =
      levelMap (contractTwice H θ θ') f.levels (levelMap cA f.levels v) +
        levelMap cV f.levels (levelMap (contractTwice H θ θ') f.levels v) := by
  have hG₁ := HasFiniteSupport.contract h₁ θ
  have hG₂ := HasFiniteSupport.contract h₂ θ'
  have hG₃ := HasFiniteSupport.contract h₃ θ'
  have hG₄ := HasFiniteSupport.contract h₄ (levelMap (contract N₃ θ') (Set.Iic 0) θ)
  have hK : HasFiniteSupport (contractTwice H θ θ') := HasFiniteSupport.contract
    (fun y => ⟨fun x v n hn => (HasFiniteSupport.contract
        (fun z => ⟨fun _ v n hn => (hH y z).neg x v n hn, fun _ v => (hH y z).finite x v⟩)
        θ').neg () v n hn,
      fun x v => (HasFiniteSupport.contract
        (fun z => ⟨fun _ v n hn => (hH y z).neg x v n hn, fun _ v => (hH y z).finite x v⟩)
        θ').finite () v⟩) θ
  rw [levelMap_levelMap hG₁ hG₂, levelMap_levelMap hA hK, levelMap_levelMap hK hV,
    ← LinearMap.add_apply, ← LinearMap.add_apply,
    ← levelMap_add ((hG₁.convolve hG₂).isSummable _) (hG₄.isSummable _),
    ← levelMap_add ((hA.convolve hK).isSummable _) ((hK.convolve hV).isSummable _),
    convolve_contract_assoc (fun x y p n => (h₁ y).neg x p n) (fun p z v n => (h₂ z).neg p v n)
      (fun y z q n => (h₃ z).neg y q n) (fun x q v n => (h₄ q).neg x v n)
      (fun x y z v n => (hH y z).neg x v n) hB.neg hC.neg hident hθ hθ' (hB.isSummable _)
      (hC.isSummable _) (hG₃.isSummable _)]

end FloerAnalysis.FlavourLevels

end
