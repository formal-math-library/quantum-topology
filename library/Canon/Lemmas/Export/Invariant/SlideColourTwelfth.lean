/-
The colours of `sl₂` that allow handle slides at a twelfth root of unity.
-/
import Canon.Lemmas.Export.Invariant.AlcoveColour
import Canon.Lemmas.Export.Invariant.SlideGaussSum
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.Level
import Canon.Lemmas.RootSystem.RootLengthRatio

/-!
# Slide colours of `sl₂` at twelfth roots of unity

Let `t ^ 12 = 1` and `t ^ 4 ≠ 1`.  The invariant at `t` of a coloured link is a Gauss sum of its
linking matrix with weights: the colour `Ω` of a component enters through the sums of
`Ω k * [k + 1]` over the even and over the odd `k`.  A handle slide over a component changes the
linking matrix by a congruence that shifts the residue of this component.  So a colour with equal
sums allows handle slides, and no other does as soon as some slide changes a framing by a number `d`
with `t ^ (3 d) ≠ 1`.  The root of the level `1` is one of these numbers `t`; there the colour of
this level allows handle slides, and the trivial colour does not.

## Main definition

* `Export.parityPart`: the sum of `Ω k * [k + 1]` over the `k` of one parity.

## Main statements

* `Export.colouredValue_eq_sum`: the coloured invariant as a Gauss sum.
* `Export.isSlideColour_of_parityPart_eq`, `Export.parityPart_eq_of_isSlideColour`: the colours that
  allow handle slides.
* `Export.isSlideColour_single_iff`: the single modules among them.
* `Export.isSlideColour_alcoveColour_typeA_one`: the colour of the level `1` at the root of this
  level.
-/

open scoped Manifold ContDiff
open Matrix QuantumGroup QuantumGroup.CartanDatum QuantumInvariant QuantumInvariant.IsLinkValue
open FurtherTheory.Sl2LevelThree WRT.Lie

noncomputable section

namespace Export

/-- The sum of `Ω k * [k + 1]` at `t` over the natural numbers `k` of the parity `p`: the part of
the parity `p` of the invariant of the unknot with framing zero and the colour `Ω`. -/
def parityPart (t : ℂˣ) (Ω : (Fin 1 → ℤ) → RatFunc ℂ) (p : ZMod 2) : ℂ :=
  ∑ᶠ k : ℕ, if (k : ZMod 2) = p then
    RatFunc.eval (RingHom.id ℂ) (t : ℂ) (Ω fun _ => (k : ℤ)) * qdim t k else 0

variable {t : ℂˣ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- In a sum of highest weight modules that contains the colour, the part of one parity is a sum
over the highest weights of the module. -/
theorem sum_image_eq_parityPart (hρ : IsHighestWeightSum (typeA 1) ratParam ρ col)
    {Ω : (Fin 1 → ℤ) → RatFunc ℂ} (hΩ : Function.support Ω ⊆ Set.range col) (p : ZMod 2) :
    (∑ μ ∈ Finset.univ.image col, if (((μ 0).toNat : ℕ) : ZMod 2) = p then
      RatFunc.eval (RingHom.id ℂ) (t : ℂ) (Ω μ) * qdim t (μ 0).toNat else 0) =
      parityPart t Ω p := by
  have hμ : ∀ μ ∈ Finset.univ.image col, μ = fun _ => (((μ 0).toNat : ℕ) : ℤ) := fun μ hμ =>
    exists_natCast_eq hρ (by simpa using hμ)
  rw [parityPart, finsum_eq_sum_of_support_subset (s := (Finset.univ.image col).image
    fun μ => (μ 0).toNat)]
  · refine Eq.trans (Finset.sum_congr rfl fun μ h => ?_)
      (Finset.sum_image fun μ h ν h' hμν => ?_).symm
    · rw [← hμ μ h]
    · rw [hμ μ h, hμ ν h']
      exact congrArg (fun k : ℕ => fun _ : Fin 1 => (k : ℤ)) hμν
  · intro k hk
    have hne : Ω (fun _ => (k : ℤ)) ≠ 0 := fun h0 => hk (by simp [h0])
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨fun _ => (k : ℤ), by simpa using hΩ hne, by simp⟩

/-- **The coloured invariant at a twelfth root of unity** is the sum, over the residues `x` modulo
`2` of the components, of `(t ^ 3) ^ (x B x)`, with the linking matrix `B` of the framed link, times
the parts of the colours of these parities. -/
theorem colouredValue_eq_sum (h12 : (t : ℂ) ^ 12 = 1) (h4 : (t : ℂ) ^ 4 ≠ 1)
    (hρ : IsHighestWeightSum (typeA 1) ratParam ρ col) (hw₀ : (typeA 1).IsLongestWord w₀)
    {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (hw : Braid.IsFramedClosure w L e)
    {κ : Fin m → (Fin 1 → ℤ) → RatFunc ℂ} (hκ : ∀ a μ, κ a μ ∈ laurentRing ℂ)
    (hκ' : ∀ a, Function.support (κ a) ⊆ Set.range col) :
    colouredValue (typeA 1) (t : ℂ) ρ col w₀ w e κ =
      ∑ x : Fin m → ZMod 2, ((t : ℂ) ^ 3) ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ
          (L.toLink.linkingMatrix L.framing).mulVec fun c => ((x c).val : ℤ)) *
        ∏ a, parityPart t (κ a) (x a) := by
  classical
  set E := Equiv.ofBijective e hw.bijective with hE
  have heg : ∀ k, e (E.symm k) = k := fun k => E.apply_symm_apply k
  have hge : ∀ a, E.symm (e a) = a := fun a => E.symm_apply_apply a
  have hv := hasValue_braidValue_sum h12 h4 hρ hw₀ w
    (fun k μ => ∑ a, if e a = k then κ a μ else 0)
    (fun k μ => RatFunc.eval (RingHom.id ℂ) (t : ℂ) (κ (E.symm k) μ)) fun k μ _ => by
      rw [Finset.sum_eq_single (E.symm k)
        (fun a _ ha => if_neg fun h' => ha (by rw [← h', hge]))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos (heg k)]
      exact ⟨hκ _ μ, rfl⟩
  refine hv.2.trans ?_
  refine (Fintype.sum_equiv (E.arrowCongr (Equiv.refl (ZMod 2))) _ _ fun x => ?_).symm
  congr 1
  · congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Fintype.sum_equiv E _ _ fun c => Fintype.sum_equiv E _ _ fun d => ?_
    rw [hw.linkingMatrix_apply c d]
    simp [Equiv.arrowCongr, hE]
  · refine Fintype.prod_equiv E _ _ fun a => ?_
    rw [← sum_image_eq_parityPart hρ (hκ' a)]
    simp [Equiv.arrowCongr]

section Slide

variable {m m' : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
  {f : Fin m ≃ Fin m'} {i j : Fin m}

/-- The linking matrix after a handle slide of the component `i` over the component `j`. -/
theorem exists_submatrix_linkingMatrix_eq_of_slide (hs : Kirby.IsHandleSlideAt f i j L L') :
    ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      (L'.toLink.linkingMatrix L'.framing).submatrix f f =
        transvection i j t * diagonal (Function.update 1 i s) *
          L.toLink.linkingMatrix L.framing *
            (transvection i j t * diagonal (Function.update 1 i s))ᵀ := by
  obtain ⟨hij, hkeep, ε, T, b, hfr, hbk, -, ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩,
    hc₁, hc₂, hfr'⟩ := hs
  obtain ⟨s, t, hs, ht, hii, hij', hik⟩ :=
    Kirby.exists_sign_slide f hij hkeep ε T hfr hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hfr'
  obtain ⟨h0, h1, h2⟩ := Kirby.submatrix_linkingMatrix_of_sign_slide f hij hkeep hii hij' hik
  exact ⟨s, t, hs, ht, eq_mul_mul_transpose_of_slide (Knot.Link.linkingMatrix_isSymm _ _)
    (IsSymm.submatrix (Knot.Link.linkingMatrix_isSymm _ _) f) hij
    (by rcases hs with rfl | rfl <;> norm_num) (by rcases ht with rfl | rfl <;> norm_num) h0 h1 h2⟩

/-- The coloured invariant of the second of two framed links whose components are matched by `f`,
as a sum over the residues of the components of the first. -/
theorem colouredValue_eq_sum_of_equiv (h12 : (t : ℂ) ^ 12 = 1) (h4 : (t : ℂ) ^ 4 ≠ 1)
    (hρ : IsHighestWeightSum (typeA 1) ratParam ρ col) (hw₀ : (typeA 1).IsLongestWord w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m' → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w L' e) (f : Fin m ≃ Fin m')
    {κ : Fin m → (Fin 1 → ℤ) → RatFunc ℂ} (hκ : ∀ a μ, κ a μ ∈ laurentRing ℂ)
    (hκ' : ∀ a, Function.support (κ a) ⊆ Set.range col) :
    colouredValue (typeA 1) (t : ℂ) ρ col w₀ w e (fun b => κ (f.symm b)) =
      ∑ x : Fin m → ZMod 2, ((t : ℂ) ^ 3) ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ
          ((L'.toLink.linkingMatrix L'.framing).submatrix f f).mulVec fun c => ((x c).val : ℤ)) *
        ∏ a, parityPart t (κ a) (x a) := by
  rw [colouredValue_eq_sum h12 h4 hρ hw₀ hw (fun b => hκ _) fun b => hκ' _]
  refine (Fintype.sum_equiv (f.arrowCongr (Equiv.refl (ZMod 2))) _ _ fun x => ?_).symm
  congr 1
  · congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Fintype.sum_equiv f _ _ fun c => Fintype.sum_equiv f _ _ fun d => ?_
    simp [Equiv.arrowCongr]
  · refine Fintype.prod_equiv f _ _ fun a => ?_
    simp [Equiv.arrowCongr]

/-- **Slide colours at a twelfth root of unity.**  Let `t ^ 12 = 1` and `t ^ 4 ≠ 1`.  A colour of
`sl₂` with Laurent polynomials as coefficients, whose sums of `Ω k * [k + 1]` over the even and over
the odd `k` are equal at `t`, allows handle slides at `t`. -/
theorem isSlideColour_of_parityPart_eq (h12 : (t : ℂ) ^ 12 = 1) (h4 : (t : ℂ) ^ 4 ≠ 1)
    {Ω : (Fin 1 → ℤ) → RatFunc ℂ} (hΩ : ∀ μ, Ω μ ∈ laurentRing ℂ)
    (h : parityPart t Ω 0 = parityPart t Ω 1) : IsSlideColour (typeA 1) (t : ℂ) Ω := by
  intro N ρ col w₀ hρ hw₀ hsupp n n' m m' w w' L L' e e' hw hw' f i j κ hs _ hκ
  have hκ₁ : ∀ (a : Fin m) μ, (if a = j then Ω else Pi.single (κ a) 1) μ ∈ laurentRing ℂ := by
    intro a μ
    split_ifs
    · exact hΩ μ
    · rw [Pi.single_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  have hκ₂ : ∀ a : Fin m, Function.support (if a = j then Ω else Pi.single (κ a) 1) ⊆
      Set.range col := by
    intro a
    split_ifs with ha
    · exact hsupp
    · exact Pi.support_single_subset.trans (Set.singleton_subset_iff.2 (hκ a ha))
  obtain ⟨s, r, hs', hr, hB⟩ := exists_submatrix_linkingMatrix_eq_of_slide hs
  have hJ : ((t : ℂ) ^ 3) ^ 4 = 1 := by rw [← pow_mul, h12]
  rw [colouredValue_eq_sum h12 h4 hρ hw₀ hw hκ₁ hκ₂,
    colouredValue_eq_sum_of_equiv h12 h4 hρ hw₀ hw' f hκ₁ hκ₂, hB,
    sum_zpow_mul_prod_slide hJ (Knot.Link.linkingMatrix_isSymm _ _) hs.1 hs' hr
      (fun a => parityPart t (if a = j then Ω else Pi.single (κ a) 1)) (by simpa using h)]

/-- The part of one parity of a single module. -/
theorem parityPart_single (t : ℂˣ) (k : ℕ) (p : ZMod 2) :
    parityPart t (Pi.single (fun _ => (k : ℤ)) 1) p = if (k : ZMod 2) = p then qdim t k else 0 := by
  rw [parityPart, finsum_eq_single _ k]
  · simp
  · intro l hl
    have hne : (fun _ : Fin 1 => (l : ℤ)) ≠ fun _ => (k : ℤ) := fun h =>
      hl (Int.ofNat_inj.1 (congrFun h 0))
    simp [Pi.single_eq_of_ne hne]

/-- **The condition is necessary.**  Let a finite combination of modules of `sl₂` with Laurent
polynomials as coefficients allow handle slides at `t`, and let the framing of the component that is
slid change by a number `d` with `t ^ (3 d) ≠ 1` in some handle slide.  Then the sums of
`Ω k * [k + 1]` over the even and over the odd `k` are equal at `t`. -/
theorem parityPart_eq_of_isSlideColour (h12 : (t : ℂ) ^ 12 = 1) (h4 : (t : ℂ) ^ 4 ≠ 1)
    {Ω : (Fin 1 → ℤ) → RatFunc ℂ} (hΩ : ∀ μ, Ω μ ∈ laurentRing ℂ)
    (hfin : (Function.support Ω).Finite) (hdom : ∀ μ ∈ Function.support Ω, 0 ≤ μ 0)
    (h : IsSlideColour (typeA 1) (t : ℂ) Ω) (hs : Kirby.IsHandleSlideAt f i j L L')
    (hcod : Kirby.Codirected (L'.toLink.component (f i)) (L.toLink.component i))
    (hJ : ((t : ℂ) ^ 3) ^ L'.framing (f i) ≠ ((t : ℂ) ^ 3) ^ L.framing i) :
    parityPart t Ω 0 = parityPart t Ω 1 := by
  classical
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum (typeA 1) ratParam
    (isFiniteType_typeA 1)
    (pow_index_pow_ne_one (typeA 1) ratParam (isFiniteType_typeA 1) not_isOfFinOrder_ratFuncX)
    (hfin.toFinset ∪ {fun _ => ((0 : ℕ) : ℤ), fun _ => ((1 : ℕ) : ℤ)}) (by
      intro μ hμ a
      rw [Subsingleton.elim a 0]
      rcases Finset.mem_union.1 hμ with hμ | hμ
      · exact hdom μ (hfin.mem_toFinset.1 hμ)
      · rcases Finset.mem_insert.1 hμ with rfl | hμ
        · exact Int.natCast_nonneg 0
        · rw [Finset.mem_singleton.1 hμ]
          exact Int.natCast_nonneg 1)
  have hsupp : Function.support Ω ⊆ Set.range col := fun μ hμ => (hcol μ).1
    (Finset.mem_union_left _ (hfin.mem_toFinset.2 hμ))
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  obtain ⟨n', w', e', hw'⟩ := L'.exists_isFramedClosure
  let g : Fin m → ℕ := fun a => if a = i then 1 else 0
  have hg : ∀ a, (fun _ : Fin 1 => (g a : ℤ)) ∈ Set.range col := fun a => (hcol _).1
    (Finset.mem_union_right _ (by
      by_cases ha : a = i
      · simp [g, ha]
      · simp [g, ha]))
  have hκ₁ : ∀ (a : Fin m) μ,
      (if a = j then Ω else Pi.single (fun _ => (g a : ℤ)) 1) μ ∈ laurentRing ℂ := by
    intro a μ
    split_ifs
    · exact hΩ μ
    · rw [Pi.single_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  have hκ₂ : ∀ a : Fin m, Function.support (if a = j then Ω else Pi.single (fun _ => (g a : ℤ)) 1) ⊆
      Set.range col := by
    intro a
    split_ifs
    · exact hsupp
    · exact Pi.support_single_subset.trans (Set.singleton_subset_iff.2 (hg a))
  have key := h N ρ col [0] hρ isLongestWord_typeA_one hsupp n n' m m' w w' L L' e e' hw hw' f i j
    (fun a _ => (g a : ℤ)) hs hcod fun a _ => hg a
  obtain ⟨s, r, hs', hr, hB⟩ := exists_submatrix_linkingMatrix_eq_of_slide hs
  have hJ4 : ((t : ℂ) ^ 3) ^ 4 = 1 := by rw [← pow_mul, h12]
  rw [colouredValue_eq_sum h12 h4 hρ isLongestWord_typeA_one hw hκ₁ hκ₂,
    colouredValue_eq_sum_of_equiv h12 h4 hρ isLongestWord_typeA_one hw' f hκ₁ hκ₂] at key
  -- only the component `i` has the colour `V_1`
  have hS : ∀ a, a ≠ j → ∀ p, p ≠ ((g a : ℕ) : ZMod 2) →
      parityPart t (if a = j then Ω else Pi.single (fun _ => (g a : ℤ)) 1) p = 0 := by
    intro a ha p hp
    rw [if_neg ha, parityPart_single, if_neg hp.symm]
  have hP : ∏ a ∈ Finset.univ.erase j, parityPart t
      (if a = j then Ω else Pi.single (fun _ => (g a : ℤ)) 1) ((g a : ℕ) : ZMod 2) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun a ha h0 => ?_
    rw [if_neg (Finset.ne_of_mem_erase ha), parityPart_single, if_pos rfl] at h0
    have h1 := qdim_mul_self h12 h4 (g a)
    rw [h0, zero_mul, if_neg (by by_cases ha : a = i <;> simp [g, ha])] at h1
    exact zero_ne_one h1
  let Q : (Fin m → ZMod 2) → ℂ := fun x => ((t : ℂ) ^ 3) ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ
    (L.toLink.linkingMatrix L.framing).mulVec fun c => ((x c).val : ℤ))
  let Q' : (Fin m → ZMod 2) → ℂ := fun x => ((t : ℂ) ^ 3) ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ
    ((L'.toLink.linkingMatrix L'.framing).submatrix f f).mulVec fun c => ((x c).val : ℤ))
  have hQ : ∀ x, Q' x = Q (x + Pi.single j (x i)) := fun x => by
    simp only [Q', hB]
    exact zpow_quadForm_slide hJ4 (Knot.Link.linkingMatrix_isSymm _ _) i j hs' hr x
  have hi : ∀ p, Function.update (fun a => ((g a : ℕ) : ZMod 2)) j p i = 1 := fun p => by
    rw [Function.update_of_ne hs.1]
    simp [g]
  have hadd : ∀ p, Function.update (fun a => ((g a : ℕ) : ZMod 2)) j p + Pi.single j 1 =
      Function.update (fun a => ((g a : ℕ) : ZMod 2)) j (p + 1) := fun p => funext fun a => by
    by_cases ha : a = j
    · subst ha
      simp
    · rw [Pi.add_apply, Function.update_of_ne ha, Function.update_of_ne ha, Pi.single_eq_of_ne ha,
        add_zero]
  have hval : ∀ B : Matrix (Fin m) (Fin m) ℤ,
      (fun c => ((Function.update (fun a => ((g a : ℕ) : ZMod 2)) j 0 c).val : ℤ)) ⬝ᵥ
        B.mulVec (fun c => ((Function.update (fun a => ((g a : ℕ) : ZMod 2)) j 0 c).val : ℤ)) =
        B i i := by
    intro B
    have hu : (fun c => ((Function.update (fun a => ((g a : ℕ) : ZMod 2)) j 0 c).val : ℤ)) =
        Pi.single i 1 := funext fun c => by
      by_cases hc : c = j
      · subst hc
        rw [Function.update_self, Pi.single_eq_of_ne hs.1.symm]
        rfl
      · rw [Function.update_of_ne hc, Pi.single_apply]
        by_cases hci : c = i <;> simp [g, hci, ZMod.val_one]
    rw [hu, mulVec_single_one, single_dotProduct, one_mul, col_apply]
  have h₀ : Q (Function.update (fun a => ((g a : ℕ) : ZMod 2)) j 0) =
      ((t : ℂ) ^ 3) ^ L.framing i := by
    simp only [Q, hval, Knot.Link.linkingMatrix_apply_self]
  have h₁ : Q (Function.update (fun a => ((g a : ℕ) : ZMod 2)) j 1) =
      ((t : ℂ) ^ 3) ^ L'.framing (f i) := by
    have h := hQ (Function.update (fun a => ((g a : ℕ) : ZMod 2)) j 0)
    rw [hi, hadd, zero_add] at h
    rw [← h]
    simp only [Q', hval, submatrix_apply, Knot.Link.linkingMatrix_apply_self]
  have h := (sum_mul_prod_eq_of_forall_ne Q j (fun a => ((g a : ℕ) : ZMod 2)) hS).symm.trans
    (key.trans (sum_mul_prod_eq_of_forall_ne Q' j (fun a => ((g a : ℕ) : ZMod 2)) hS))
  rw [hQ, hQ, hi, hi, hadd, hadd, zero_add, show (1 + 1 : ZMod 2) = 0 by decide, h₀, h₁] at h
  have h' := mul_left_cancel₀ hP h
  simp only [if_true] at h'
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hJ))
  linear_combination -h'

/-- **The single modules that allow handle slides** at `t` are those of the highest weights `k` with
`[k + 1] = 0`, that is, with remainder `2` modulo `3`, as soon as some handle slide changes the
framing of the component that is slid by a number `d` with `t ^ (3 d) ≠ 1`.  In particular the
trivial module `V_0` does not. -/
theorem isSlideColour_single_iff (h12 : (t : ℂ) ^ 12 = 1) (h4 : (t : ℂ) ^ 4 ≠ 1)
    (hs : Kirby.IsHandleSlideAt f i j L L')
    (hcod : Kirby.Codirected (L'.toLink.component (f i)) (L.toLink.component i))
    (hJ : ((t : ℂ) ^ 3) ^ L'.framing (f i) ≠ ((t : ℂ) ^ 3) ^ L.framing i) (k : ℕ) :
    IsSlideColour (typeA 1) (t : ℂ) (Pi.single (fun _ => (k : ℤ)) 1) ↔ k % 3 = 2 := by
  have hΩ : ∀ μ, (Pi.single (fun _ => (k : ℤ)) 1 : (Fin 1 → ℤ) → RatFunc ℂ) μ ∈ laurentRing ℂ := by
    intro μ
    rw [Pi.single_apply]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  have hiff : parityPart t (Pi.single (fun _ => (k : ℤ)) 1) 0 =
      parityPart t (Pi.single (fun _ => (k : ℤ)) 1) 1 ↔ qdim t k = 0 := by
    rw [parityPart_single, parityPart_single]
    have h2 : ∀ a : ZMod 2, a = 0 ∧ a ≠ 1 ∨ a ≠ 0 ∧ a = 1 := by decide
    rcases h2 k with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [if_pos h0, if_neg h1]
    · rw [if_neg h0, if_pos h1, eq_comm]
  have hq : qdim t k = 0 ↔ k % 3 = 2 := by
    have h := qdim_mul_self h12 h4 k
    by_cases hk : k % 3 = 2
    · rw [if_pos hk, mul_self_eq_zero] at h
      exact iff_of_true h hk
    · rw [if_neg hk] at h
      exact iff_of_false (fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h) hk
  rw [← hq, ← hiff]
  refine ⟨fun h => parityPart_eq_of_isSlideColour h12 h4 hΩ
    ((Set.finite_singleton _).subset Pi.support_single_subset) (fun μ hμ => ?_) h hs hcod hJ,
    isSlideColour_of_parityPart_eq h12 h4 hΩ⟩
  rw [Set.mem_singleton_iff.1 (Pi.support_single_subset hμ)]
  exact Int.natCast_nonneg k

end Slide

section Level

/-- The value at `t` of a coefficient of the colour of a level for `sl₂`. -/
theorem hasValue_alcoveColour (t : ℂˣ) {k n : ℕ} (hn : n ≤ k) :
    HasValue t (alcoveColour (typeA 1) k fun _ => (n : ℤ)) (qdim t n) := by
  rw [alcoveColour_typeA_one hn]
  exact HasValue.sum _ fun j _ => HasValue.zpow t _

/-- The coefficients of the colour of a level for `sl₂` are Laurent polynomials. -/
theorem alcoveColour_typeA_one_mem_laurentRing (k : ℕ) (μ : Fin 1 → ℤ) :
    alcoveColour (typeA 1) k μ ∈ laurentRing ℂ := by
  by_cases hμ : μ ∈ (typeA 1).levelWeights k
  · obtain ⟨h0, hk⟩ := typeA1_mem_levelWeights_iff.1 hμ
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    obtain rfl : μ = fun _ => (n : ℤ) := funext fun i => by rw [Subsingleton.elim i 0, hn]
    exact (hasValue_alcoveColour 1 (Int.ofNat_le.1 hk)).1
  · rw [alcoveColour, if_neg hμ]
    exact Subring.zero_mem _

/-- The parts of the colour of the level `k` for `sl₂`: the sums of the squares of the quantum
dimensions of one parity. -/
theorem parityPart_alcoveColour (t : ℂˣ) (k : ℕ) (p : ZMod 2) :
    parityPart t (alcoveColour (typeA 1) k) p =
      ∑ n ∈ Finset.range (k + 1), if (n : ZMod 2) = p then qdim t n * qdim t n else 0 := by
  rw [parityPart, finsum_eq_sum_of_support_subset (s := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [(hasValue_alcoveColour t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).2]
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hk
    have h0 : alcoveColour (typeA 1) k (fun _ => (n : ℤ)) = 0 := by
      rw [alcoveColour, if_neg]
      exact fun h => hk (Nat.lt_succ_iff.2 (Int.ofNat_le.1 (typeA1_mem_levelWeights_iff.1 h).2))
    exact hn (by simp [h0])

/-- **The colour of the level `1` of `sl₂` allows handle slides** at the twelfth roots of unity `t`
with `t ^ 4 ≠ 1`; the root `exp (π i / 6)` of the level is one. -/
theorem isSlideColour_alcoveColour_one (h12 : (t : ℂ) ^ 12 = 1) (h4 : (t : ℂ) ^ 4 ≠ 1) :
    IsSlideColour (typeA 1) (t : ℂ) (alcoveColour (typeA 1) 1) := by
  refine isSlideColour_of_parityPart_eq h12 h4 (alcoveColour_typeA_one_mem_laurentRing 1) ?_
  rw [parityPart_alcoveColour, parityPart_alcoveColour]
  simp [Finset.sum_range_succ, qdim_mul_self h12 h4]

/-- **The colour of the level `1` of `sl₂` allows handle slides at the root of this level**, the
number `exp (π i / 6)`. -/
theorem isSlideColour_alcoveColour_typeA_one :
    IsSlideColour (typeA 1) (Complex.exp (2 * Real.pi * Complex.I /
      (2 * (typeA 1).rootLengthRatio * (typeA 1).index *
        ((1 : ℕ) + (typeA 1).dualCoxeterNumber)))) (alcoveColour (typeA 1) 1) := by
  have hp := Complex.isPrimitiveRoot_exp 12 (by norm_num)
  have he : Complex.exp (2 * Real.pi * Complex.I / (2 * (typeA 1).rootLengthRatio *
      (typeA 1).index * ((1 : ℕ) + (typeA 1).dualCoxeterNumber))) =
      Complex.exp (2 * Real.pi * Complex.I / (12 : ℕ)) := by
    rw [typeA1_rootLengthRatio, typeA1_dualCoxeterNumber, QuantumInvariant.index_typeA_one]
    norm_num
  obtain ⟨t, ht⟩ : ∃ t : ℂˣ, (t : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (12 : ℕ)) :=
    ⟨Units.mk0 _ (Complex.exp_ne_zero _), rfl⟩
  rw [← ht] at hp
  rw [he, ← ht]
  exact isSlideColour_alcoveColour_one hp.pow_eq_one
    (hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))

end Level

end Export

end
