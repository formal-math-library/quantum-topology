import Canon.Lemmas.Checks.Soergel.SquareSheets
import Canon.Lemmas.Soergel.Singular.SquareComplex

/-!
# Maps of small degree between the terms of a crossing vanish

A map of bimodules from `M_i` to `M_j` is determined by its values at the points of `M_j` over the
roots of the left ring.  At a point where the two first alphabets have `c` roots in common, the
values on products of `c - i` values of the common polynomial decide.  They are divisible by
`c (c - j)` differences of roots if the map vanishes at the points with fewer common roots, so that
they vanish when the degree is small.

## Main definitions

* `Checks.CrossingTermMaps.IsTermMap`: the maps of a given degree.

## Main results

* `Checks.CrossingTermMaps.IsTermMap.eq_zero_of_degree`.
-/

open TensorProduct Polynomial Soergel.Singular Lagrange Checks.SquareSheets
open Checks.SeparatedCharacters

noncomputable section

namespace Checks.CrossingTermMaps

variable {k : Type} [CommRing k] {I : Type} [Fintype I] [DecidableEq I] {a b i j : ℕ}
  {A Z V : Finset I}

/-- A map between the bimodules `M_i` and `M_j` of a crossing that commutes with both rings and
raises degrees by `δ`. -/
structure IsTermMap (f : SquareRing k a b i →ₗ[k] SquareRing k a b j) (δ : ℤ) : Prop where
  left : ∀ x m, f (leftValue k a b i x * m) = leftValue k a b j x * f m
  right : ∀ x m, f (rightValue k a b i x * m) = rightValue k a b j x * f m
  mem : ∀ d, ∀ m ∈ squarePiece k a b i d, f m ∈ squarePiece k a b j (d + δ)

/-- The maps of a given degree form a module. -/
theorem IsTermMap.sub_smul {f g : SquareRing k a b i →ₗ[k] SquareRing k a b j} {δ : ℤ}
    (hf : IsTermMap f δ) (hg : IsTermMap g δ) (c : k) : IsTermMap (f - c • g) δ where
  left x m := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hf.left, hg.left, mul_sub,
      mul_smul_comm]
  right x m := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hf.right, hg.right, mul_sub,
      mul_smul_comm]
  mem d m hm := sub_mem (hf.mem d m hm) (Submodule.smul_mem _ c (hg.mem d m hm))

section Sheets

omit [Fintype I] in
/-- Two lists of roots that differ in one root have the same polynomial where the two roots
agree. -/
theorem map_nodal_insert {R S : Type*} [CommRing R] [CommRing S] {v : I → R} {π : R →+* S}
    {s t : I} {U : Finset I} (h : π (v s) = π (v t)) (hs : s ∉ U) (ht : t ∉ U) :
    (nodal (insert s U) v).map π = (nodal (insert t U) v).map π := by
  rw [nodal_insert_eq_nodal hs, nodal_insert_eq_nodal ht]
  simp [h]

/-- Exchanging a root of the right alphabet changes the values at a point by multiples of the
difference of the roots. -/
theorem X_sub_X_dvd_sub {f g : SquareRing k a b j →ₐ[k] MvPolynomial I k} {s t : I}
    (hf : IsSheet A Z V f) (hg : IsSheet A Z (insert t (V.erase s)) g) (hs : s ∈ V)
    (ht : t ∉ Z ∪ V) (m : SquareRing k a b j) :
    (MvPolynomial.X s - MvPolynomial.X t : MvPolynomial I k) ∣ f m - g m := by
  let π := Ideal.Quotient.mkₐ k
    (Ideal.span {(MvPolynomial.X s - MvPolynomial.X t : MvPolynomial I k)})
  have hst : π.toRingHom (MvPolynomial.X s) = π.toRingHom (MvPolynomial.X t) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.mem_span_singleton_self _)
  have ht' : t ∉ Z ∧ t ∉ V := by simpa using ht
  have hsZ : s ∉ Z := fun h => Finset.disjoint_left.mp hf.disjoint h hs
  have h : π.comp f = π.comp g := by
    refine FurtherTheory.SingularSoergel.squareHom_ext ?_ ?_ ?_ ?_ ?_ <;>
      change Polynomial.map (π.toRingHom.comp f.toRingHom) _ =
        Polynomial.map (π.toRingHom.comp g.toRingHom) _ <;>
      rw [← Polynomial.map_map, ← Polynomial.map_map]
    · rw [hf.common, hg.common]
    · rw [hf.leftFirst, hg.leftFirst]
    · rw [hf.leftSecond, hg.leftSecond]
    · rw [hf.rightFirst, hg.rightFirst]
      nth_rewrite 1 [← Finset.insert_erase hs]
      exact map_nodal_insert hst (Finset.notMem_erase s V) fun h =>
        ht'.2 (Finset.mem_of_mem_erase h)
    · rw [hf.rightSecond, hg.rightSecond]
      have h1 : (Z ∪ V)ᶜ = insert t (insert t (Z ∪ V))ᶜ := by
        ext x
        by_cases hx : x = t <;> simp [hx, ht'.1, ht'.2]
      have h2 : (Z ∪ insert t (V.erase s))ᶜ = insert s (insert t (Z ∪ V))ᶜ := by
        ext x
        by_cases hx : x = s
        · subst hx
          have : x ≠ t := fun h => ht'.2 (h ▸ hs)
          simp [hsZ, this]
        · simp [hx]
      rw [h1, h2]
      exact (map_nodal_insert hst (by simp [hs]) (by simp)).symm
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact DFunLike.congr_fun h m

/-- The polynomials in the roots, which have degree two. -/
abbrev rootPiece (k I : Type) [CommRing k] : ℤ → Submodule k (MvPolynomial I k) :=
  MvPolynomial.weightedHomogeneousSubmodule k fun _ => 2

omit [Fintype I] [DecidableEq I] in
/-- The degrees of the elementary symmetric functions of some roots. -/
theorem isHomogeneousPoly_nodal (s : Finset I) :
    IsHomogeneousPoly (rootPiece k I) (2 * s.card) (nodal s MvPolynomial.X) := by
  classical
  have : SetLike.GradedMonoid (rootPiece k I) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  induction s using Finset.induction_on with
  | empty => simpa using IsHomogeneousPoly.X_pow (𝒜 := rootPiece k I) 0
  | insert t s ht ih =>
    rw [nodal_insert_eq_nodal ht, Finset.card_insert_of_notMem ht]
    have := (IsHomogeneousPoly.X_sub_C (𝒜 := rootPiece k I)
      (MvPolynomial.isWeightedHomogeneous_X k _ t)).mul ih
    rwa [show (2 : ℤ) + 2 * s.card = 2 * (s.card + 1 : ℕ) by push_cast; ring] at this

/-- Points respect degrees. -/
theorem apply_mem_rootPiece (ha : A.card = a) (hb : Aᶜ.card = b) (hjb : j ≤ b)
    {g : SquareRing k a b j →ₐ[k] MvPolynomial I k} (hg : IsSheet A Z V g) {d : ℤ}
    {m : SquareRing k a b j} (hm : m ∈ squarePiece k a b j d) : g m ∈ rootPiece k I d := by
  have : SetLike.GradedMonoid (rootPiece k I) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  obtain ⟨u, hu, rfl⟩ := hm
  have key : ∀ {n : ℕ} {q : Fin n → SquareGen a b j} {s : Finset I},
      (squarePoly k a b j q).map g.toRingHom = nodal s MvPolynomial.X → s.card = n → ∀ r : Fin n,
        g (Ideal.Quotient.mk _ (MvPolynomial.X (q r))) ∈ rootPiece k I (2 * ((n : ℤ) - r)) :=
    fun {n q s} h hs r => by
      have := isHomogeneousPoly_nodal (k := k) s r
      rw [← h, coeff_map, coeff_squarePoly] at this
      exact mem_of_eq this (by rw [hs]; ring)
  have hcomp : g.comp (Ideal.Quotient.mkₐ k (squareIdeal k a b j)) =
      MvPolynomial.aeval fun x => g (Ideal.Quotient.mk _ (MvPolynomial.X x)) :=
    MvPolynomial.algHom_ext fun x => by rw [MvPolynomial.aeval_X]; rfl
  refine (DFunLike.congr_fun hcomp u).symm ▸ aeval_mem (w := squareWeight a b j) (fun x => ?_)
    ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mp hu)
  have h1 : (A \ Z).card = a - j := by
    rw [Finset.card_sdiff_of_subset hg.subset, ha, hg.card_common]
  have h2 : (Z ∪ V)ᶜ.card = a := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hg.disjoint, hg.card_common,
      hg.card_rightFirst, ← Finset.card_add_card_compl A, ha, hb]
    omega
  rcases x with r | r | r | r | r
  · exact key hg.common hg.card_common r
  · exact key hg.leftFirst h1 r
  · exact key hg.leftSecond hb r
  · exact key hg.rightFirst hg.card_rightFirst r
  · exact key hg.rightSecond h2 r

/-- A divisor of all values of a linear map divides its values at combinations. -/
theorem dvd_liftBaseChange {P M : Type*} [CommRing P] [CommRing M] [Algebra k P] [Algebra k M]
    {f : M →ₗ[k] P} {x : P} (h : ∀ m, x ∣ f m) (t : P ⊗[k] M) : x ∣ f.liftBaseChange P t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p m => exact (h m).mul_left p
  | add t u ht hu => exact map_add (f.liftBaseChange P) t u ▸ dvd_add ht hu

/-- The coefficients of the first right polynomial act through the right ring. -/
theorem IsTermMap.coeff_right_mul {f : SquareRing k a b i →ₗ[k] SquareRing k a b j} {δ : ℤ}
    (hf : IsTermMap f δ) (hib : i ≤ b) (hjb : j ≤ b) (r : ℕ) (m : SquareRing k a b i) :
    f ((squarePoly k a b i .common * squarePoly k a b i .rightFirst).coeff r * m) =
      (squarePoly k a b j .common * squarePoly k a b j .rightFirst).coeff r * f m := by
  have hi := (hasTop_squarePoly k (.common : Fin i → SquareGen a b i)).mul
    (hasTop_squarePoly k .rightFirst)
  have hj := (hasTop_squarePoly k (.common : Fin j → SquareGen a b j)).mul
    (hasTop_squarePoly k .rightFirst)
  rw [Nat.add_sub_cancel' hib] at hi
  rw [Nat.add_sub_cancel' hjb] at hj
  rcases lt_trichotomy r b with h | rfl | h
  · exact hf.right (.inl ⟨r, h⟩) m
  · rw [hi.2, hj.2, one_mul, one_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (hi.1.trans_lt h),
      coeff_eq_zero_of_natDegree_lt (hj.1.trans_lt h), zero_mul, zero_mul, map_zero]

variable (ha : A.card = a) (hb : Aᶜ.card = b)

include ha hb in
/-- An element that vanishes at the points with fewer common roots of the two first alphabets is
divisible at a point by a product of differences of roots. -/
theorem prod_X_sub_X_dvd_apply (hjb : j ≤ b) {m : SquareRing k a b j}
    {g : SquareRing k a b j →ₐ[k] MvPolynomial I k} (hg : IsSheet A Z V g)
    (hm : ∀ Z' V' g', IsSheet (k := k) A Z' V' g' →
      (A ∩ (Z' ∪ V')).card < (A ∩ (Z ∪ V)).card → g' m = 0) :
    ∏ q ∈ (A ∩ V) ×ˢ (A ∪ (Z ∪ V))ᶜ, (MvPolynomial.X q.1 - MvPolynomial.X q.2) ∣ g m := by
  refine VariableDifferences.prod_X_sub_X_dvd (fun q hq q' hq' h => ?_) fun q hq => ?_
  · have h1 := (Finset.mem_inter.mp (Finset.mem_product.mp hq).1).1
    have h2 := Finset.mem_compl.mp (Finset.mem_product.mp hq').2
    exact h2 (Finset.mem_union_left _ (h ▸ h1))
  · obtain ⟨s, t⟩ := q
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hq
    obtain ⟨hsA, hsV⟩ := Finset.mem_inter.mp hs
    have ht' := Finset.mem_compl.mp ht
    have htA : t ∉ A := fun h => ht' (Finset.mem_union_left _ h)
    have htC : t ∉ Z ∪ V := fun h => ht' (Finset.mem_union_right _ h)
    have hsZ : s ∉ Z := fun h => Finset.disjoint_left.mp hg.disjoint h hsV
    obtain ⟨g', hg'⟩ := exists_isSheet (k := k) (Y := Z) (W := insert t (V.erase s)) ha hb
      hg.subset
      (Finset.disjoint_insert_right.mpr ⟨fun h => htC (Finset.mem_union_left _ h),
        hg.disjoint.mono_right (Finset.erase_subset s V)⟩)
      hg.card_common
      (by
        rw [Finset.card_insert_of_notMem fun h =>
          htC (Finset.mem_union_right _ (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hsV, hg.card_rightFirst]) hjb
    have h1 := X_sub_X_dvd_sub hg hg' hsV htC m
    rwa [hm _ _ g' hg' ?_, sub_zero] at h1
    have hst : s ≠ t := fun h => htA (h ▸ hsA)
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun h => ?_⟩)
    · obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
      have hxt : x ≠ t := fun h => htA (h ▸ hx)
      simp only [Finset.mem_union, Finset.mem_insert, hxt, false_or, Finset.mem_erase] at hx'
      exact Finset.mem_inter.mpr ⟨hx, Finset.mem_union.mpr (hx'.imp_right And.right)⟩
    · have h1 := h ▸ Finset.mem_inter.mpr ⟨hsA, Finset.mem_union_right Z hsV⟩
      simp [hsZ, hst] at h1

include ha hb in
/-- The numbers of factors. -/
theorem card_of_isSheet (hjb : j ≤ b) {g : SquareRing k a b j →ₐ[k] MvPolynomial I k}
    (hg : IsSheet A Z V g) : j + (A ∩ V).card = (A ∩ (Z ∪ V)).card ∧
      (A ∪ (Z ∪ V))ᶜ.card = (A ∩ (Z ∪ V)).card := by
  have h0 : (Z ∪ V).card = b := by
    rw [Finset.card_union_of_disjoint hg.disjoint, hg.card_common, hg.card_rightFirst]
    omega
  have h1 := Finset.card_union_add_card_inter A (Z ∪ V)
  have h2 := Finset.card_add_card_compl (A ∪ (Z ∪ V))
  have h3 := Finset.card_add_card_compl A
  refine ⟨?_, by omega⟩
  rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hg.subset,
    Finset.card_union_of_disjoint (hg.disjoint.mono_right Finset.inter_subset_right),
    hg.card_common]

variable (hia : i ≤ a) (hib : i ≤ b) (hjb : j ≤ b)
  {f : SquareRing k a b i →ₗ[k] SquareRing k a b j} {δ : ℤ} (hf : IsTermMap f δ)

include ha hb hia hib hjb hf in
/-- Whether a map vanishes at a point is seen on products of values of the common polynomial. -/
theorem IsTermMap.apply_eq_zero {g : SquareRing k a b j →ₐ[k] MvPolynomial I k}
    (hg : IsSheet A Z V g) (h : ∀ T : Finset I, i + T.card = (A ∩ (Z ∪ V)).card →
      (g.toLinearMap ∘ₗ f).liftBaseChange (MvPolynomial I k) (rootValues k a b i T) = 0)
    (m : SquareRing k a b i) : g (f m) = 0 := by
  suffices h : g.toLinearMap ∘ₗ f = 0 from LinearMap.congr_fun h m
  refine eq_zero_of_separator ha hb hia hib (fun x m => ?_) fun Y W hY hYW hi hW => ?_
  · change g (f _) = _ * g (f m)
    rw [hf.left, map_mul, hg.apply_leftValue]
  rw [separator, liftBaseChange_prod_mul (q := nodal (Z ∪ V) MvPolynomial.X) fun r m => by
    rw [LinearMap.comp_apply, hf.coeff_right_mul hib hjb, ← hg.right, coeff_map]
    exact map_mul g _ _]
  by_cases hC : Z ∪ V ⊆ Y ∪ W
  · have hC' : Z ∪ V = Y ∪ W := Finset.eq_of_subset_of_card_le hC (by
      rw [Finset.card_union_of_disjoint hg.disjoint, hg.card_common, hg.card_rightFirst,
        Finset.card_union_of_disjoint hYW, hi, hW]
      omega)
    rw [h _ ?_, mul_zero]
    rw [hC', Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hY,
      Finset.card_union_of_disjoint (hYW.mono_right Finset.inter_subset_right), hi]
  · obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp hC
    rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hx') (eval_nodal_at_node hx), zero_mul]

include ha hb hjb hf in
/-- Such a value is homogeneous. -/
theorem IsTermMap.liftBaseChange_mem {g : SquareRing k a b j →ₐ[k] MvPolynomial I k}
    (hg : IsSheet A Z V g) (T : Finset I) : (g.toLinearMap ∘ₗ f).liftBaseChange (MvPolynomial I k)
      (rootValues k a b i T) ∈ rootPiece k I (2 * T.card * i + δ) := by
  have : SetLike.GradedMonoid (rootPiece k I) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  have h := liftBaseChange_prod_mem (𝒜 := squarePiece k a b i) (𝒬 := rootPiece k I)
    (f := g.toLinearMap ∘ₗ f) (δ := δ)
    (fun d m hm => apply_mem_rootPiece ha hb hjb hg (hf.mem d m hm))
    (isHomogeneousPoly_squarePoly k a b i (g := .common) fun _ => rfl)
    (x := MvPolynomial.X) (fun t => MvPolynomial.isWeightedHomogeneous_X k _ t) T
    (SetLike.GradedOne.one_mem (A := rootPiece k I))
    (SetLike.GradedOne.one_mem (A := squarePiece k a b i))
  rw [← Algebra.TensorProduct.one_def, mul_one] at h
  exact mem_of_eq h (by ring)

include ha hb hia hib hjb hf in
/-- A map vanishes at all points if its degree is small, or if it vanishes on the products of
values of the common polynomial where the degree is not small. -/
theorem IsTermMap.apply_eq_zero_of_degree (hδ : ∀ n : ℕ, i ≤ n → j ≤ n →
      2 * (n - i : ℤ) * i + δ < 2 * (n - j : ℤ) * n ∨
        ∀ Z V g, IsSheet (k := k) A Z V g → (A ∩ (Z ∪ V)).card = n → ∀ T : Finset I,
          i + T.card = n → (g.toLinearMap ∘ₗ f).liftBaseChange (MvPolynomial I k)
            (rootValues k a b i T) = 0) (n : ℕ) :
    ∀ Z V g, IsSheet (k := k) A Z V g → (A ∩ (Z ∪ V)).card = n → ∀ m, g (f m) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z V g hg hn
  obtain ⟨h1, h2⟩ := card_of_isSheet ha hb hjb hg
  refine hf.apply_eq_zero ha hb hia hib hjb hg fun T hT => ?_
  rcases hδ n (by omega) (by omega) with h | h
  · refine VariableDifferences.eq_zero_of_prod_X_sub_X_dvd (hf.liftBaseChange_mem ha hb hjb hg T) ?_
      (dvd_liftBaseChange (fun m => prod_X_sub_X_dvd_apply ha hb hjb hg
        fun Z' V' g' hg' hlt => ih _ (hn ▸ hlt) Z' V' g' hg' rfl m) _)
    have h3 : (T.card : ℤ) = n - i := by omega
    have h4 : ((A ∩ V).card : ℤ) = n - j := by omega
    rw [Finset.card_product, h2, hn, Nat.cast_mul, h3, h4]
    linarith
  · exact h Z V g hg hn T (hT.trans hn)

end Sheets

/-- The roots of the first left alphabet. -/
def firstRoots (a b : ℕ) : Finset (Fin a ⊕ Fin b) := Finset.univ.map .inl

theorem card_firstRoots (a b : ℕ) : (firstRoots a b).card = a := by simp [firstRoots]

theorem card_compl_firstRoots (a b : ℕ) : (firstRoots a b)ᶜ.card = b := by
  rw [Finset.card_compl, card_firstRoots]
  simp

/-- **Vanishing of maps of small degree**: a map from `M_i` to `M_j` vanishes if its degree is less
than `2 c (c - j) - 2 i (c - i)` for all `c` that are at least `i` and `j`, or if it vanishes on the
products of values of the common polynomial where this fails. -/
theorem IsTermMap.eq_zero_of_degree (hia : i ≤ a) (hib : i ≤ b) (hja : j ≤ a) (hjb : j ≤ b)
    {f : SquareRing k a b i →ₗ[k] SquareRing k a b j} {δ : ℤ} (hf : IsTermMap f δ)
    (hδ : ∀ n : ℕ, i ≤ n → j ≤ n → 2 * (n - i : ℤ) * i + δ < 2 * (n - j : ℤ) * n ∨
      ∀ Z V g, IsSheet (k := k) (firstRoots a b) Z V g → (firstRoots a b ∩ (Z ∪ V)).card = n →
        ∀ T : Finset (Fin a ⊕ Fin b), i + T.card = n →
          (g.toLinearMap ∘ₗ f).liftBaseChange (MvPolynomial (Fin a ⊕ Fin b) k)
            (rootValues k a b i T) = 0) : f = 0 :=
  LinearMap.ext fun m => eq_zero_of_isSheet (card_firstRoots a b) (card_compl_firstRoots a b) hja
    hjb fun Z V g hg => hf.apply_eq_zero_of_degree (card_firstRoots a b)
      (card_compl_firstRoots a b) hia hib hjb hδ _ Z V g hg rfl m

end Checks.CrossingTermMaps
