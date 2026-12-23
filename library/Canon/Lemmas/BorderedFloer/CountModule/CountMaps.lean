/-
Maps between the modules of counts given by further counts.
-/
import Canon.Lemmas.BorderedFloer.CountModule.RelationA

/-!
# Morphisms and homotopies from counts

A function that gives a number to two generators, of one diagram and of another, and a sequence
of sets of chords gives a family of maps between the two modules of counts by weighting it with
the coefficients of the inputs.  Its boundary is the family of one function: the two-story terms
with the counts on either side, and the differentiated and multiplied levels.  So morphisms,
homotopies and homotopy equivalences follow from identities between numbers.

## Main results

* `BorderedFloer.boundary_countFamily`: the boundary of a family of counts.
* `BorderedFloer.composite_countFamily`: composites of families of counts.
* `BorderedFloer.isHomotopyEquivalent_of_counts`: homotopy equivalence from four identities.
-/

open Finset FurtherNotions

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram AInfinityModule

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A non-zero value at a sequence leads from the pairs of the first argument to those of the
second. -/
def RespectsPairs (Z : PointedMatchedCircle k) {G G' : Type*} (s : G → Finset (Fin (2 * k)))
    (t : G' → Finset (Fin (2 * k)))
    (F : G → G' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) : Prop :=
  ∀ x y ρs, F x y ρs ≠ 0 → occupiedAfter Z (s x) ρs = t y

/-- The family of maps of a function of two generators and a sequence of sets of chords. -/
noncomputable def countFamily {G G' : Type*} [Finite G'] (s : G → Finset (Fin (2 * k)))
    (F : G → G' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    List (MatchedAlgebra Z) → G → G' →₀ ZMod 2 :=
  fun as => matrixRows fun x y => weightedSum (s x) as (F x y)

variable {G G' : Type*} {s : G → Finset (Fin (2 * k))} {t : G' → Finset (Fin (2 * k))}
  {F : G → G' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}

/-- A family of counts is balanced. -/
theorem isBalanced_countFamily [Finite G'] (hF : RespectsPairs Z s t F) :
    IsBalanced (borderedDGA Z) s t (countFamily (Z := Z) s F) := by
  refine ⟨fun pre a b post => ?_, fun pre a i b post => ?_, fun i a post x y => ?_,
    fun pre a i x y => ?_, fun x y h => ?_⟩
  · ext x y
    simp only [countFamily, matrixRows_apply, Pi.add_apply, Finsupp.add_apply, weightedSum,
      inputProduct_add, mul_add, chordSum_add, List.length_append, List.length_cons]
  · ext x y
    simp only [countFamily, matrixRows_apply, weightedSum, borderedDGA, inputProduct_middle,
      List.length_append, List.length_cons]
  · simp only [countFamily, matrixRows_apply, weightedSum, borderedDGA, inputProduct_head,
      List.length_cons]
    by_cases h : s x = i <;> simp [h, chordSum_zero]
  · simp only [countFamily, matrixRows_apply, weightedSum, borderedDGA, inputProduct_tail,
      List.length_append, List.length_singleton]
    have hterm : ∀ ρs, F x y ρs *
        (if occupiedAfter Z (s x) ρs = i then inputProduct Z (s x) (pre ++ [a]) ρs else 0) =
        if t y = i then F x y ρs * inputProduct Z (s x) (pre ++ [a]) ρs else 0 := by
      intro ρs
      by_cases hc : F x y ρs = 0
      · simp [hc]
      · rw [hF x y ρs hc]
        split_ifs <;> simp
    simp only [hterm]
    by_cases h : t y = i <;> simp [h, chordSum_zero]
  · by_contra hne
    refine hne (hF x y [] fun hc => h ?_)
    simp [countFamily, weightedSum_nil, hc]

/-- A family of counts vanishes on the unit. -/
theorem vanishesOnOne_countFamily [Finite G'] : VanishesOnOne (countFamily (Z := Z) s F) := by
  intro as h
  ext x y
  refine Finset.sum_eq_zero fun ρ hρ => ?_
  beta_reduce
  rw [inputProduct_one_mem _ _ _ h, mul_zero]
  intro σ hσ
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' ..).1 hσ
  exact (Finset.mem_filter.1 hρ).2 i

/-- Only the values at chains of non-empty sets of chords matter. -/
theorem weightedSum_eq_of_chain {s₀ : Finset (Fin (2 * k))} {as : List (MatchedAlgebra Z)}
    {P Q : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (h : ∀ ρs, ρs.length = as.length → (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z s₀ ρs →
      P ρs = Q ρs) :
    weightedSum s₀ as P = weightedSum s₀ as Q := by
  classical
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  beta_reduce
  by_cases hp : inputProduct Z s₀ as (List.ofFn ρ) = 0
  · rw [hp, mul_zero, mul_zero]
  · rw [h _ List.length_ofFn (fun σ hσ => ?_) (isChordChain_of_inputProduct _ _ _ hp)]
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' ..).1 hσ
    exact (Finset.mem_filter.1 hρ).2 i

/-- The sum over the splittings of two functions of generators and sequences. -/
def chordConvolution {G'' : Type*} [Fintype G']
    (F : G → G' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (F' : G' → G'' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) (x : G) (z : G'')
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ZMod 2 :=
  ∑ y, ∑ j ∈ range (ρs.length + 1), F x y (ρs.take j) * F' y z (ρs.drop j)

/-- A convolution respects the pairs. -/
theorem respectsPairs_chordConvolution {G'' : Type*} [Fintype G']
    {u : G'' → Finset (Fin (2 * k))}
    {F' : G' → G'' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : RespectsPairs Z s t F) (hF' : RespectsPairs Z t u F') :
    RespectsPairs Z s u (chordConvolution F F') := by
  intro x z ρs hne
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have h := hF' y z _ (right_ne_zero_of_mul hj)
  rw [← hF x y _ (left_ne_zero_of_mul hj), occupiedAfter, occupiedAfter, ← List.foldl_append,
    List.take_append_drop] at h
  exact h

/-- A convolution of families of counts is the family of the convolution. -/
theorem splitSum_countFamily {G'' : Type*} [Fintype G'] [Finite G''] (hF : RespectsPairs Z s t F)
    (F' : G' → G'' → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (as : List (MatchedAlgebra Z)) :
    splitSum (countFamily (Z := Z) s F) (countFamily (Z := Z) t F') as =
      countFamily (Z := Z) s (chordConvolution F F') as := by
  ext x z
  simp only [splitSum_apply, countFamily, matrixRows_apply]
  rw [sum_weightedSum_weightedSum (s x) t (F x) (fun y => F' y z) (hF x)]
  exact weightedSum_eq_of_chain fun ρs hl _ _ => by rw [chordConvolution, hl]

section Boundary

variable {H H' : AnalyticBorderedDiagram Z} {J : H.StructureFamily} {J' : H'.StructureFamily}

/-- The function whose family is the boundary of a family of counts. -/
noncomputable def countBoundary [Fintype H.Generator] [Fintype H'.Generator]
    (J : H.StructureFamily) (J' : H'.StructureFamily)
    (F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (x : H.Generator) (z : H'.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    ZMod 2 :=
  chordConvolution F (H'.curveCount J') x z ρs + chordConvolution (H.curveCount J) F x z ρs +
    chordDiffTerms Z (H.occupied x) ρs (F x z) + chordMergeTerms Z (H.occupied x) ρs (F x z)

/-- The boundary of a family of counts, on the generators of the diagrams. -/
theorem boundary_weightedSum [Fintype H.Generator] [Fintype H'.Generator]
    (hend : EndsOccupied H J)
    {F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : RespectsPairs Z H.occupied H'.occupied F) (as : List (MatchedAlgebra Z)) :
    splitSum (countFamily (Z := Z) H.occupied F)
        (fun as => matrixRows fun x y => H'.typeAOperation J' x as y) as +
      splitSum (fun as => matrixRows fun x y => H.typeAOperation J x as y)
        (countFamily (Z := Z) H.occupied F) as +
      algebraTerms (borderedDGA Z) (countFamily (Z := Z) H.occupied F) as =
    countFamily (Z := Z) H.occupied (countBoundary J J' F) as := by
  classical
  have h₁ := splitSum_countFamily hF (H'.curveCount J') as
  have h₂ := splitSum_countFamily (t := H.occupied) (F := H.curveCount J) hend F as
  ext x z
  replace h₁ := DFunLike.congr_fun (congrFun h₁ x) z
  replace h₂ := DFunLike.congr_fun (congrFun h₂ x) z
  simp only [splitSum_apply, countFamily, algebraTerms, Pi.add_apply, Finset.sum_apply,
    Finsupp.add_apply, Finsupp.finsetSum_apply, matrixRows_apply] at h₁ h₂ ⊢
  simp only [typeAOperation_eq_weightedSum, mul_add, add_mul, Finset.sum_add_distrib, h₁, h₂,
    show countBoundary J J' F x z = fun ρs => chordConvolution F (H'.curveCount J') x z ρs +
      chordConvolution (H.curveCount J) F x z ρs +
        chordDiffTerms Z (H.occupied x) ρs (F x z) +
        chordMergeTerms Z (H.occupied x) ρs (F x z) from rfl, weightedSum_add]
  have hdiff := sum_weightedSum_differential as (H.occupied x) (F x z)
  rcases as with _ | ⟨a, as⟩
  · simp [idempotentPart, weightedSum_nil, chordDiffTerms, chordMergeTerms]
  · have hmul := sum_weightedSum_mul as a (H.occupied x) (F x z)
    rw [sum_unitPart_weightedSum x a as fun y => F y z,
      sum_weightedSum_unitPart (H.occupied x) (F x) (hF x)]
    simp only [borderedDGA]
    grind

variable {M M' : AInfinityModule (borderedDGA Z)}

/-- The family of counts between two modules of counts. -/
noncomputable def moduleFamily [Finite H'.Generator] (e : M.Gen ≃ H.Generator)
    (e' : M'.Gen ≃ H'.Generator)
    (F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    List (MatchedAlgebra Z) → M.Gen → M'.Gen →₀ ZMod 2 :=
  have := Finite.of_equiv _ e'.symm
  countFamily (fun a => H.occupied (e a)) fun a b => F (e a) (e' b)

/-- The entries of the family between two modules of counts. -/
theorem moduleFamily_apply [Finite H'.Generator] (e : M.Gen ≃ H.Generator)
    (e' : M'.Gen ≃ H'.Generator)
    (F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (as : List (MatchedAlgebra Z)) (a : M.Gen) (b : M'.Gen) :
    moduleFamily e e' F as a b = weightedSum (H.occupied (e a)) as (F (e a) (e' b)) :=
  rfl

/-- A family of counts between modules of counts is multilinear and unital. -/
theorem isBalanced_moduleFamily [Finite H'.Generator] (e : M.Gen ≃ H.Generator)
    (he : ∀ a, M.idem a = H.occupied (e a)) (e' : M'.Gen ≃ H'.Generator)
    (he' : ∀ a, M'.idem a = H'.occupied (e' a))
    {F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : RespectsPairs Z H.occupied H'.occupied F) :
    IsBalanced (borderedDGA Z) M.idem M'.idem (moduleFamily e e' F) ∧
      VanishesOnOne (moduleFamily e e' F) := by
  have := Finite.of_equiv _ e'.symm
  have h := isBalanced_countFamily (s := fun a => H.occupied (e a))
    (t := fun b => H'.occupied (e' b)) (F := fun a b => F (e a) (e' b))
    fun a b => hF (e a) (e' b)
  rw [show M.idem = fun a => H.occupied (e a) from funext he,
    show M'.idem = fun b => H'.occupied (e' b) from funext he']
  exact ⟨h, vanishesOnOne_countFamily⟩

/-- **The boundary of a family of counts.** -/
theorem boundary_countFamily [Fintype H.Generator] [Fintype H'.Generator]
    (hend : EndsOccupied H J) (e : M.Gen ≃ H.Generator)
    (ho : ∀ as a b, M.op as a b = H.typeAOperation J (e a) as (e b))
    (e' : M'.Gen ≃ H'.Generator)
    (ho' : ∀ as a b, M'.op as a b = H'.typeAOperation J' (e' a) as (e' b))
    {F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : RespectsPairs Z H.occupied H'.occupied F) (as : List (MatchedAlgebra Z)) :
    boundary M M' (moduleFamily e e' F) as = moduleFamily e e' (countBoundary J J' F) as := by
  have : Fintype M.Gen := Fintype.ofEquiv _ e.symm
  have : Fintype M'.Gen := Fintype.ofEquiv _ e'.symm
  ext a b
  have h := DFunLike.congr_fun (congrFun (boundary_weightedSum (J' := J') hend hF as) (e a)) (e' b)
  simp only [splitSum_apply, countFamily, algebraTerms, Pi.add_apply, Finset.sum_apply,
    Finsupp.add_apply, Finsupp.finsetSum_apply, matrixRows_apply] at h
  simp only [boundary, moduleFamily_apply, splitSum_apply, algebraTerms, Pi.add_apply,
    Finset.sum_apply, Finsupp.add_apply, Finsupp.finsetSum_apply, ho, ho']
  rw [← h]
  simp only [← e'.sum_comp, ← e.sum_comp]

/-- **A morphism from counts.** -/
theorem isMorphism_moduleFamily [Fintype H.Generator] [Fintype H'.Generator]
    (hend : EndsOccupied H J) (e : M.Gen ≃ H.Generator)
    (he : ∀ a, M.idem a = H.occupied (e a))
    (ho : ∀ as a b, M.op as a b = H.typeAOperation J (e a) as (e b))
    (e' : M'.Gen ≃ H'.Generator) (he' : ∀ a, M'.idem a = H'.occupied (e' a))
    (ho' : ∀ as a b, M'.op as a b = H'.typeAOperation J' (e' a) as (e' b))
    {F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : RespectsPairs Z H.occupied H'.occupied F)
    (h : ∀ x z ρs, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
      countBoundary J J' F x z ρs = 0) :
    IsMorphism M M' (moduleFamily e e' F) where
  balanced := (isBalanced_moduleFamily e he e' he' hF).1
  vanishesOnOne := (isBalanced_moduleFamily e he e' he' hF).2
  boundary_eq_zero as := by
    rw [boundary_countFamily hend e ho e' ho' hF]
    ext a b
    rw [moduleFamily_apply, weightedSum_eq_of_chain (Q := fun _ => 0)
      fun ρs _ hn hc => h _ _ ρs hn hc]
    simp [weightedSum, chordSum_zero]

/-- The composite of two families of counts. -/
theorem composite_countFamily {H'' : AnalyticBorderedDiagram Z} [Fintype H'.Generator]
    [Finite H''.Generator] {M'' : AInfinityModule (borderedDGA Z)} (e : M.Gen ≃ H.Generator)
    (e' : M'.Gen ≃ H'.Generator) (e'' : M''.Gen ≃ H''.Generator)
    {F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : RespectsPairs Z H.occupied H'.occupied F)
    (F' : H'.Generator → H''.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
    (as : List (MatchedAlgebra Z)) :
    composite (moduleFamily e e' F) (moduleFamily e' e'' F') as =
      moduleFamily e e'' (chordConvolution F F') as := by
  have : Fintype M'.Gen := Fintype.ofEquiv _ e'.symm
  ext a b
  have h := DFunLike.congr_fun (congrFun (splitSum_countFamily hF F' as) (e a)) (e'' b)
  simp only [splitSum_apply, countFamily, matrixRows_apply] at h
  simp only [composite, moduleFamily_apply, splitSum_apply]
  rw [← h]
  simp only [← e'.sum_comp]

open Classical in
/-- One at the empty sequence from a generator to itself. -/
noncomputable def constantCurves (x z : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ZMod 2 :=
  if x = z ∧ ρs = [] then 1 else 0

/-- The constant curves give the identity. -/
theorem moduleFamily_constantCurves [Finite H.Generator] (e : M.Gen ≃ H.Generator) (as : List (MatchedAlgebra Z)) :
    moduleFamily e e constantCurves as = AInfinityModule.identity M as := by
  classical
  ext a b
  cases as with
  | nil => by_cases hab : a = b <;>
      simp [moduleFamily_apply, weightedSum_nil, constantCurves, AInfinityModule.identity, hab]
  | cons c as =>
    refine Finset.sum_eq_zero fun ρ _ => ?_
    simp [constantCurves]

/-- The families of counts of functions that agree on chains are homotopic along a homotopy
given by counts. -/
theorem isHomotopic_moduleFamily [Fintype H.Generator] [Fintype H'.Generator]
    (hend : EndsOccupied H J) (e : M.Gen ≃ H.Generator)
    (he : ∀ a, M.idem a = H.occupied (e a))
    (ho : ∀ as a b, M.op as a b = H.typeAOperation J (e a) as (e b))
    (e' : M'.Gen ≃ H'.Generator) (he' : ∀ a, M'.idem a = H'.occupied (e' a))
    (ho' : ∀ as a b, M'.op as a b = H'.typeAOperation J' (e' a) as (e' b))
    {F₁ F₂ K : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hK : RespectsPairs Z H.occupied H'.occupied K)
    (h : ∀ x z ρs, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
      F₁ x z ρs + F₂ x z ρs = countBoundary J J' K x z ρs) :
    IsHomotopic M M' (moduleFamily e e' F₁) (moduleFamily e e' F₂) := by
  refine ⟨moduleFamily e e' K, (isBalanced_moduleFamily e he e' he' hK).1,
    (isBalanced_moduleFamily e he e' he' hK).2, fun as => ?_⟩
  rw [boundary_countFamily hend e ho e' ho' hK]
  ext a b
  simp only [moduleFamily_apply, Pi.sub_apply, Finsupp.sub_apply, CharTwo.sub_eq_add]
  rw [← weightedSum_add]
  exact weightedSum_eq_of_chain fun ρs _ hn hc => h _ _ ρs hn hc

/-- **Homotopy equivalence from counts.** -/
theorem isHomotopyEquivalent_of_counts [Fintype H.Generator] [Fintype H'.Generator]
    (hend : EndsOccupied H J) (hend' : EndsOccupied H' J') (hM : H.IsTypeAModule J M)
    (hM' : H'.IsTypeAModule J' M')
    {F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    {G : H'.Generator → H.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    {K : H.Generator → H.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    {K' : H'.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : RespectsPairs Z H.occupied H'.occupied F)
    (hG : RespectsPairs Z H'.occupied H.occupied G)
    (hK : RespectsPairs Z H.occupied H.occupied K)
    (hK' : RespectsPairs Z H'.occupied H'.occupied K')
    (h₁ : ∀ x z ρs, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
      countBoundary J J' F x z ρs = 0)
    (h₂ : ∀ x z ρs, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H'.occupied x) ρs →
      countBoundary J' J G x z ρs = 0)
    (h₃ : ∀ x z ρs, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
      chordConvolution F G x z ρs + constantCurves x z ρs = countBoundary J J K x z ρs)
    (h₄ : ∀ x z ρs, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H'.occupied x) ρs →
      chordConvolution G F x z ρs + constantCurves x z ρs = countBoundary J' J' K' x z ρs) :
    M.IsHomotopyEquivalent M' := by
  obtain ⟨-, e, he, ho⟩ := hM
  obtain ⟨-, e', he', ho'⟩ := hM'
  refine ⟨moduleFamily e e' F, moduleFamily e' e G,
    isMorphism_moduleFamily hend e he ho e' he' ho' hF h₁,
    isMorphism_moduleFamily hend' e' he' ho' e he ho hG h₂, ?_, ?_⟩
  · rw [show composite (moduleFamily e e' F) (moduleFamily e' e G) = _ from
        funext (composite_countFamily e e' e hF G),
      show AInfinityModule.identity M = _ from
        funext fun as => (moduleFamily_constantCurves e as).symm]
    exact isHomotopic_moduleFamily hend e he ho e he ho hK h₃
  · rw [show composite (moduleFamily e' e G) (moduleFamily e e' F) = _ from
        funext (composite_countFamily e' e e' hG F),
      show AInfinityModule.identity M' = _ from
        funext fun as => (moduleFamily_constantCurves e' as).symm]
    exact isHomotopic_moduleFamily hend' e' he' ho' e' he' ho' hK' h₄

end Boundary

end BorderedFloer
