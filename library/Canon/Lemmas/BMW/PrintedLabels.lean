import Canon.Lemmas.BMW.FusionAlcove
import Canon.Lemmas.BMW.MarkovModel.Assembly
import Canon.Lemmas.BMW.MarkovModel.Positive
import Canon.Lemmas.BMW.MarkovModel.RootOfUnity
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Hooks
import Canon.Subfactor.RadicalQuotient
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The orthogonal label sets and Bratteli diagrams

At `exp (π i / ℓ)` the levels of the fusion graph of `O(m)` have for no `M` as many diagrams as the
levels that the one-box rule gives inside the labels `TubaWenzl.orthogonalLabels m M`.  For
`M ≤ ℓ + 2 - m` the hook `[ℓ + 2 - m, 1 ^ (m - 2)]` is missing there, and for larger `M` the row
`[ℓ + 3 - m]` comes in addition.  So they carry no Bratteli diagram of Wenzl's tower.

## Main definitions

* `FurtherTheorems.PrintedLabels.walkEnds S n`: the diagrams in which the walks of `n` steps inside `S`
  end.

## Main results

* `FurtherTheorems.PrintedLabels.exists_ncard_ne`: the levels differ in number.
* `FurtherTheorems.PrintedLabels.not_isBratteliDiagram_walkEnds`: towers with isomorphic levels do not
  have one a Bratteli diagram on the fusion graph and one on the labels.
* `FurtherTheorems.PrintedLabels.not_isBratteliDiagram_range`: the quotients of the
  Birman–Wenzl–Murakami algebras by the radicals of the Markov trace have none on the labels.
-/

open YoungDiagram TubaWenzl BWMAlgebra Subfactor

namespace FurtherTheorems.PrintedLabels

/-- The diagrams in which the walks of `n` steps end that start at the empty diagram, add or remove
one box at a time and stay in `S`. -/
def walkEnds (S : Set YoungDiagram) : ℕ → Set YoungDiagram
  | 0 => {⊥}
  | n + 1 => {mu ∈ S | ∃ lam ∈ walkEnds S n, Adjacent lam mu}

/-- A walk of `n` steps ends in a diagram of at most `n` boxes. -/
theorem finite_walkEnds (S : Set YoungDiagram) (n : ℕ) : (walkEnds S n).Finite := by
  have h : ∀ n, ∀ mu ∈ walkEnds S n, mu.card ≤ n := fun n ↦ by
    induction n with
    | zero => rintro mu (rfl : mu = ⊥); exact card_bot.le
    | succ n ih =>
      rintro mu ⟨-, lam, hlam, hadj⟩
      have := ih lam hlam
      obtain ⟨-, h⟩ | ⟨-, h⟩ := hadj <;> omega
  exact ((Set.finite_Iic n).biUnion fun k _ ↦ finite_setOf_card k).subset fun mu hmu ↦
    Set.mem_biUnion (h n mu hmu) rfl

/-- A hook is reached through the hooks inside it. -/
theorem hookShape_mem_walkEnds {S : Set YoungDiagram} {a b : ℕ}
    (hS : ∀ i ≤ a, ∀ j ≤ b, hookShape i j ∈ S) : hookShape a b ∈ walkEnds S (a + b + 1) := by
  induction b with
  | zero =>
    induction a with
    | zero => exact ⟨hS 0 le_rfl 0 le_rfl, ⊥, rfl, Or.inl ⟨bot_le, by simp [card_hookShape]⟩⟩
    | succ a ih =>
      refine ⟨hS _ le_rfl 0 le_rfl, _, ih fun i hi ↦ hS i (by omega), Or.inl ⟨?_, ?_⟩⟩
      · exact fun ⟨i, j⟩ h ↦ mem_hookShape.2 (by have := mem_hookShape.1 h; omega)
      · rw [card_hookShape, card_hookShape]
  | succ b ih =>
    refine ⟨hS a le_rfl _ le_rfl, _, ih fun i hi j hj ↦ hS i hi j (by omega), Or.inl ⟨?_, ?_⟩⟩
    · exact fun ⟨i, j⟩ h ↦ mem_hookShape.2 (by have := mem_hookShape.1 h; omega)
    · rw [card_hookShape, card_hookShape]; omega

section Levels

variable {m ℓ M : ℕ}

/-- Within the two bounds of Tuba and Wenzl the edges are one box more or less. -/
theorem fusionAdj_iff_adjacent {lam mu : YoungDiagram} (hm : 3 ≤ m) (hℓ : m + 1 ≤ ℓ)
    (h1 : lam ∈ orthogonalLabels m (ℓ + 2 - m)) (h2 : mu ∈ orthogonalLabels m (ℓ + 2 - m)) :
    FusionAdj (.orthogonal m) ℓ lam mu ↔ Adjacent lam mu := by
  have hsub := orthogonalLabels_subset_completedLabels m (ℓ + 2 - m)
  rw [fusionAdj_orthogonal_iff hm hℓ, hookSwap_eq_self hm h1, hookSwap_eq_self hm h2]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hsub h1, hsub h2, h⟩⟩

/-- The levels inside small label sets are contained in those of the fusion graph. -/
theorem walkEnds_subset_fusionLevel (hm : 3 ≤ m) (hℓ : m + 1 ≤ ℓ) (hM : M + m ≤ ℓ + 2) (n : ℕ) :
    walkEnds (orthogonalLabels m M) n ⊆ fusionLevel (.orthogonal m) ℓ n := by
  have h0 : (⊥ : YoungDiagram) ∈ orthogonalLabels m M := by
    simp [orthogonalLabels, colLen_eq_zero (notMem_bot _), rowLen_eq_zero (notMem_bot _)]
  have hsub : ∀ nu ∈ orthogonalLabels m M, nu ∈ orthogonalLabels m (ℓ + 2 - m) := fun nu hnu ↦
    ⟨hnu.1, by have := hnu.2; omega⟩
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    rintro mu ⟨hmu, lam, hlam, h⟩
    refine ⟨lam, ih hlam, (fusionAdj_iff_adjacent hm hℓ (hsub _ ?_) (hsub _ hmu)).2 h⟩
    cases n with
    | zero => exact (show lam = ⊥ from hlam) ▸ h0
    | succ n => exact hlam.1

/-- Products with the determinant lengthen no row of more than one box. -/
theorem rowLen_le_of_isDetProduct {mu mu' : YoungDiagram}
    (h : Supplements.IsDetProduct m mu mu') (i : ℕ) :
    mu.rowLen i ≤ 1 ∨ mu.rowLen i ≤ mu'.rowLen i := by
  rcases le_or_gt (mu.rowLen i) 1 with hi | hi
  · exact Or.inl hi
  · obtain ⟨k, hk⟩ : ∃ k, mu.rowLen i = k + 2 := ⟨mu.rowLen i - 2, by omega⟩
    have hmem : (i, k + 1) ∈ mu := mem_iff_lt_rowLen.2 (by omega)
    rw [mem_iff_lt_colLen, h.2 k, ← mem_iff_lt_colLen, mem_iff_lt_rowLen] at hmem
    exact Or.inr (by omega)

/-- Products with the determinant keep the one-box rule. -/
theorem adjacent_of_isDetProduct {lam mu lam' mu' : YoungDiagram}
    (h1 : Supplements.IsDetProduct m lam lam') (h2 : Supplements.IsDetProduct m mu mu')
    (h : Adjacent lam' mu') : Adjacent lam mu := by
  -- `R nu` consists of the boxes outside the first column
  obtain ⟨R, hmem, hcard⟩ : ∃ R : YoungDiagram → Finset (ℕ × ℕ),
      (∀ (nu : YoungDiagram) (i j : ℕ), (i, j) ∈ R nu ↔ j ≠ 0 ∧ i < nu.colLen j) ∧
        ∀ nu : YoungDiagram, (R nu).card + nu.colLen 0 = nu.card := by
    refine ⟨fun nu ↦ nu.cells \ nu.col 0, fun nu i j ↦ ?_, fun nu ↦ ?_⟩
    · simp only [Finset.mem_sdiff, mem_cells, mem_col_iff, mem_iff_lt_colLen]
      omega
    · rw [colLen_eq_card]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hle : ∀ a b : YoungDiagram, a ≤ b ↔ a.colLen 0 ≤ b.colLen 0 ∧ R a ⊆ R b := by
    intro a b
    constructor
    · intro hab
      have hj : ∀ j, a.colLen j ≤ b.colLen j := fun j ↦ not_lt.1 fun hlt ↦
        lt_irrefl _ (mem_iff_lt_colLen.1 (show (b.colLen j, j) ∈ b from
          hab (show (b.colLen j, j) ∈ a from mem_iff_lt_colLen.2 hlt)))
      exact ⟨hj 0, fun ⟨i, j⟩ hc ↦ (hmem b i j).2
        (by have h3 := (hmem a i j).1 hc; have h4 := hj j; omega)⟩
    · rintro ⟨h0, hR⟩
      exact fun ⟨i, j⟩ hc ↦ show (i, j) ∈ b from mem_iff_lt_colLen.2 (by
        have hi := mem_iff_lt_colLen.1 (show (i, j) ∈ a from hc)
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · omega
        · exact ((hmem b i j).1 (hR ((hmem a i j).2 ⟨hj.ne', hi⟩))).2)
  have hR : ∀ a b : YoungDiagram, Supplements.IsDetProduct m a b → R a = R b := by
    intro a b hab
    ext ⟨i, j⟩
    rw [hmem, hmem]
    cases j with
    | zero => simp
    | succ j => rw [hab.2 j]
  have e1 := hR _ _ h1
  have e2 := hR _ _ h2
  have c1 := hcard lam
  have c2 := hcard mu
  have c3 := hcard lam'
  have c4 := hcard mu'
  rw [e1] at c1
  rw [e2] at c2
  have d1 := h1.1
  have d2 := h2.1
  rcases h with ⟨hl, hc⟩ | ⟨hl, hc⟩
  · obtain ⟨h0, hs⟩ := (hle _ _).1 hl
    have hs' := Finset.card_le_card hs
    rcases h0.eq_or_lt with h0 | h0
    · exact Or.inl ⟨(hle _ _).2 ⟨by omega, by rwa [e1, e2]⟩, by omega⟩
    · have he := Finset.eq_of_subset_of_card_le hs (by omega)
      exact Or.inr ⟨(hle _ _).2 ⟨by omega, by rw [e1, e2]; exact he.symm.subset⟩, by omega⟩
  · obtain ⟨h0, hs⟩ := (hle _ _).1 hl
    have hs' := Finset.card_le_card hs
    rcases h0.eq_or_lt with h0 | h0
    · exact Or.inr ⟨(hle _ _).2 ⟨by omega, by rwa [e1, e2]⟩, by omega⟩
    · have he := Finset.eq_of_subset_of_card_le hs (by omega)
      exact Or.inl ⟨(hle _ _).2 ⟨by omega, by rw [e1, e2]; exact he.symm.subset⟩, by omega⟩

/-- The levels inside large label sets contain those of the fusion graph. -/
theorem fusionLevel_subset_walkEnds (hm : 3 ≤ m) (hℓ : m + 1 ≤ ℓ) (hM : ℓ + 3 ≤ M + m) (n : ℕ) :
    fusionLevel (.orthogonal m) ℓ n ⊆ walkEnds (orthogonalLabels m M) n := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    rintro mu ⟨lam, hlam, h⟩
    rcases h with ⟨-, hmu, h⟩ | ⟨lam', mu', h1, h2, -, hmu', h⟩
    · exact ⟨⟨hmu.1, by have := hmu.2; omega⟩, lam, ih hlam, h⟩
    · refine ⟨?_, lam, ih hlam, adjacent_of_isDetProduct h1 h2 h⟩
      have hc : mu.colLen 1 = mu'.colLen 1 := h2.2 0
      have hc0 := h2.1
      have hc1 : mu'.colLen 1 ≤ mu'.colLen 0 := mu'.colLen_anti 0 1 (by omega)
      have hr0 := rowLen_le_of_isDetProduct h2 0
      have hr1 := rowLen_le_of_isDetProduct h2 1
      have hr := hmu'.2
      exact ⟨by omega, by omega⟩

/-- The hook missing from `TubaWenzl.orthogonalLabels m (ℓ + 2 - m)` lies on level `ℓ` of the
fusion graph. -/
theorem hookShape_mem_fusionLevel (hm : 3 ≤ m) (hℓ : m + 1 ≤ ℓ) :
    hookShape (ℓ + 1 - m) (m - 2) ∈
      fusionLevel (.orthogonal m) ℓ (ℓ - m + (m - 2) + 1 + 1) := by
  have h0 : ∀ a b, (hookShape a b).colLen 0 = b + 1 := fun a b ↦ by
    have h1 : (b, 0) ∈ hookShape a b := mem_hookShape.2 (by omega)
    have h2 : ¬ (b + 1, 0) ∈ hookShape a b := fun h ↦ by
      have := mem_hookShape.1 h
      omega
    rw [mem_iff_lt_colLen] at h1 h2
    omega
  have hdet : ∀ a, Supplements.IsDetProduct m (hookShape a (m - 2)) (hookShape a 0) := fun a ↦
    ⟨by rw [h0, h0]; omega, fun j ↦ eq_of_forall_lt_iff fun i ↦ by
      rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, mem_hookShape, mem_hookShape]
      omega⟩
  exact ⟨hookShape (ℓ - m) (m - 2),
    walkEnds_subset_fusionLevel (M := ℓ + 2 - m) hm hℓ (by omega) _ <|
      hookShape_mem_walkEnds fun i hi j hj ↦ hookShape_mem_orthogonalLabels.2 (by omega),
    Or.inr ⟨hookShape (ℓ - m) 0, hookShape (ℓ + 1 - m) 0, hdet _, hdet _,
      hookShape_mem_orthogonalLabels.2 (by omega), hookShape_mem_orthogonalLabels.2 (by omega),
      Or.inl ⟨fun ⟨i, j⟩ h ↦ mem_hookShape.2 (by have := mem_hookShape.1 h; omega),
        by rw [card_hookShape, card_hookShape]; omega⟩⟩⟩

/-- **No orthogonal label set gives the right numbers of diagrams.** -/
theorem exists_ncard_ne (hm : 3 ≤ m) (hℓ : m + 1 ≤ ℓ) (M : ℕ) :
    ∃ n, (walkEnds (orthogonalLabels m M) n).ncard ≠
      (fusionLevel (.orthogonal m) ℓ n).ncard := by
  rcases le_or_gt (M + m) (ℓ + 2) with hM | hM
  · have hfin := (finite_walkEnds _ _).subset
      (fusionLevel_subset_walkEnds (M := ℓ + 3) hm hℓ (by omega) (ℓ - m + (m - 2) + 1 + 1))
    refine ⟨_, (Set.ncard_lt_ncard ⟨walkEnds_subset_fusionLevel hm hℓ hM _,
      fun hsub ↦ ?_⟩ hfin).ne⟩
    obtain ⟨h, -⟩ := hsub (hookShape_mem_fusionLevel hm hℓ)
    have := hookShape_mem_orthogonalLabels.1 h
    omega
  · -- the row `[ℓ + 3 - m]`
    refine ⟨ℓ + 2 - m + 0 + 1, (Set.ncard_lt_ncard ⟨fusionLevel_subset_walkEnds hm hℓ hM _,
      fun hsub ↦ ?_⟩ (finite_walkEnds _ _)).ne'⟩
    obtain ⟨lam, -, h⟩ := hsub <| hookShape_mem_walkEnds (a := ℓ + 2 - m) (b := 0)
      fun i hi j hj ↦ hookShape_mem_orthogonalLabels.2 (by omega)
    rcases h with ⟨-, hmu, -⟩ | ⟨lam', mu', -, h2, -, hmu', -⟩
    · have := hookShape_mem_orthogonalLabels.1 hmu
      omega
    · have h0 : (0, ℓ + 2 - m) ∈ hookShape (ℓ + 2 - m) 0 := mem_hookShape.2 (by omega)
      have h1 := mem_iff_lt_rowLen.1 h0
      have h3 := rowLen_le_of_isDetProduct h2 0
      have h4 := hmu'.2
      omega

end Levels

section Towers

variable {B B' ι : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']

/-- A level of a Bratteli diagram has as many vertices as its algebra has simple summands. -/
theorem ncard_eq_of_isBratteliDiagram {A : ℕ → Subalgebra ℂ B} {V : ℕ → Set ι}
    {mult : ι → ι → ℕ} (h : IsBratteliDiagram A V mult) (n : ℕ) :
    (V n).ncard = {c | IsPrimitiveCentralIdempotent (A n) c}.ncard := by
  obtain ⟨-, -, p, hp, hinj, hall, -⟩ := h
  rw [← (hinj n).ncard_image]
  exact congrArg _ (Set.Subset.antisymm (Set.image_subset_iff.2 (hp n)) (hall n))

/-- The image under an injective map has as many simple summands. -/
theorem ncard_map {f : B →ₐ[ℂ] B'} (hf : Function.Injective f) (A : Subalgebra ℂ B) :
    {c | IsPrimitiveCentralIdempotent (A.map f) c}.ncard =
      {c | IsPrimitiveCentralIdempotent A c}.ncard := by
  rw [← hf.injOn.ncard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ <| Set.image_subset_iff.2 fun c hc ↦
    (isPrimitiveCentralIdempotent_map_iff hf).2 hc)
  intro c hc
  obtain ⟨a, -, rfl⟩ := hc.1
  exact ⟨a, (isPrimitiveCentralIdempotent_map_iff hf).1 hc, rfl⟩

/-- Isomorphic algebras have equally many simple summands. -/
theorem ncard_eq_of_algEquiv {A : Subalgebra ℂ B} {A' : Subalgebra ℂ B'} (e : A ≃ₐ[ℂ] A') :
    {c | IsPrimitiveCentralIdempotent A c}.ncard =
      {c | IsPrimitiveCentralIdempotent A' c}.ncard := by
  have h := ncard_map (f := A.val) Subtype.val_injective ⊤
  have h' := ncard_map (f := A'.val.comp (e : A →ₐ[ℂ] A'))
    (Subtype.val_injective.comp e.injective) ⊤
  rw [Algebra.map_top, A.range_val] at h
  rw [Algebra.map_top, AlgHom.range_comp, (AlgHom.range_eq_top _).2 e.surjective, Algebra.map_top,
    A'.range_val] at h'
  exact h.trans h'.symm

/-- **The orthogonal labels carry no Bratteli diagram.**  If the levels of two towers are isomorphic
and one tower has a Bratteli diagram on the fusion graph of `O(m)`, then the other has none on the
labels `orthogonalLabels m M` with the one-box rule, for any `M` and any numbers of edges. -/
theorem not_isBratteliDiagram_walkEnds {m ℓ M : ℕ} (hm : 3 ≤ m) (hℓ : m + 1 ≤ ℓ)
    {A : ℕ → Subalgebra ℂ B} {A' : ℕ → Subalgebra ℂ B'} (e : ∀ n, A n ≃ₐ[ℂ] A' n)
    {mult mult' : YoungDiagram → YoungDiagram → ℕ}
    (h : IsBratteliDiagram A (fusionLevel (.orthogonal m) ℓ) mult) :
    ¬ IsBratteliDiagram A' (walkEnds (orthogonalLabels m M)) mult' := fun h' ↦ by
  obtain ⟨n, hn⟩ := exists_ncard_ne hm hℓ M
  exact hn <| (ncard_eq_of_isBratteliDiagram h' n).trans <| (ncard_eq_of_algEquiv (e n)).symm.trans
    (ncard_eq_of_isBratteliDiagram h n).symm

end Towers

section RadicalQuotient

variable {B B' C : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B'] [Ring C] [Algebra ℂ C]

/-- Maps with the same kernel have isomorphic images. -/
theorem nonempty_range_equiv {f : C →ₐ[ℂ] B} {f' : C →ₐ[ℂ] B'} (h : ∀ a, f a = 0 ↔ f' a = 0) :
    Nonempty (f.range ≃ₐ[ℂ] f'.range) := by
  have hk : RingHom.ker f.rangeRestrict = RingHom.ker f'.rangeRestrict := Ideal.ext fun a ↦ by
    simpa [RingHom.mem_ker, Subtype.ext_iff] using h a
  exact ⟨(Ideal.quotientKerAlgEquivOfSurjective f.rangeRestrict_surjective).symm.trans <|
    (Ideal.quotientEquivAlgOfEq ℂ hk).trans <|
      Ideal.quotientKerAlgEquivOfSurjective f'.rangeRestrict_surjective⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {q r : ℂˣ}

/-- **Wenzl's tower has no Bratteli diagram on the orthogonal labels.**  For `O(m)` and
`q = exp (π i / ℓ)` let `π` represent the quotients of the algebras `C_n(r, q)` by the radicals of
the Markov trace.  Then the labels `orthogonalLabels m M` with the one-box rule give for no `M` and
no numbers of edges the Bratteli diagram of the images. -/
theorem not_isBratteliDiagram_range {m ℓ : ℕ} (hm : 3 ≤ m) (hℓ : 2 * m + 6 < ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ))
    (hr : r = (ClassicalGroup.orthogonal m).parameter q)
    {tr : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ}
    (htr : IsMarkovTrace r q tr)
    {st : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
      BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n}
    {π : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] (H →L[ℂ] H)}
    (hπ : ∀ n, IsRadicalCStarQuotient (tr n) (st n) (π n)) (M : ℕ)
    (mult : YoungDiagram → YoungDiagram → ℕ) :
    ¬ IsBratteliDiagram (fun n ↦ (π n).range) (walkEnds (orthogonalLabels m M)) mult := by
  have hq' := hq.trans (exp_pi_mul_I_div ℓ)
  obtain ⟨hrc, hx, hx1, Γ, φ, hΓ, hφ, hφ0, hadj⟩ :=
    exists_walkGraph (.orthogonal m) m hm (Or.inl rfl) hℓ (fun h ↦ Bool.noConfusion h) hq' hr
  have hqc := conj_of_eq_exp hq'
  have hη : BMW.eta q ≠ 0 := sub_inv_ne_zero (by omega) hq'
  obtain ⟨tr', -, -, huniq, -, -, -, H', _, _, _, π', -, -, -, -, -, -, -, hker, -, -, -, -, -,
      -, -, -, -, hbr⟩ :=
    exists_positive_markovTrace hrc hqc hη hx hx1 fun B _ _ _ _ M =>
      ⟨fun n a ha => (M.tr_star_mul_self_nonneg Γ hΓ hx hη hrc hqc ha).1,
        isBratteliDiagram_fusion M.toMarkovModel Γ hx hη φ hφ hφ0 hadj⟩
  obtain rfl := huniq tr htr
  exact not_isBratteliDiagram_walkEnds hm (by omega) (fun n ↦ (nonempty_range_equiv fun a ↦
    (hker n a).trans ((hπ n).ker_eq_radical a).symm).some) hbr

end RadicalQuotient

end FurtherTheorems.PrintedLabels

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
