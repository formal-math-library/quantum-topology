import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.ProductLattice

/-!
# Matrix entries on Schubert pieces in terms of products

On a Schubert piece the matrix entries of an integrable lattice are integral combinations of
finitely many matrix entries of the tensor product of a highest weight lattice and a lowest weight
lattice.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice IntegralKacMoody

/-- The values of a bilinear form on free modules, as a sum over a set of pairs of basis vectors. -/
lemma bilinear_apply_eq_sum {B C : Type*} (Ψ : (B →₀ ℚ) →ₗ[ℚ] (C →₀ ℚ) →ₗ[ℚ] ℚ) {u : B →₀ ℚ}
    {v : C →₀ ℚ} {S : Finset (B × C)}
    (h : ∀ x y, u x ≠ 0 → v y ≠ 0 → Ψ (single x 1) (single y 1) ≠ 0 → (x, y) ∈ S) :
    Ψ u v = ∑ p ∈ S, Ψ (single p.1 1) (single p.2 1) * (u p.1 * v p.2) := by
  have h1 : Ψ u v = ∑ p ∈ u.support ×ˢ v.support,
      Ψ (single p.1 1) (single p.2 1) * (u p.1 * v p.2) := by
    conv_lhs => rw [← sum_single u, ← sum_single v, Finsupp.sum, Finsupp.sum]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← smul_single_one x, ← smul_single_one y, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [h1]
  refine Finset.sum_congr_of_eq_on_inter (fun p hp hp' ↦ ?_) (fun p hp hp' ↦ ?_) fun _ _ _ ↦ rfl
  · rw [Finset.mem_product, mem_support_iff, mem_support_iff] at hp
    rw [not_ne_iff.1 fun h' ↦ hp' (h p.1 p.2 hp.1 hp.2 h'), zero_mul]
  · rw [Finset.mem_product, mem_support_iff, mem_support_iff, not_and_or, not_not, not_not] at hp'
    rcases hp' with h' | h' <;> simp [h']

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X}

/-- An integrable lattice in which the matrix entries of products and inverses of elements of
Schubert pieces are finite sums of matrix entries. -/
structure IsTame (N : IntegrableLattice D) : Prop where
  finite_between (w w' : List I) (b b' : N.basis) :
    {c | (∃ g ∈ schubertPiece D w', MinimalKacMoody.rep ℚ N g (single b 1) c ≠ 0) ∧
      ∃ g ∈ schubertPiece D w, MinimalKacMoody.rep ℚ N g (single c 1) b' ≠ 0}.Finite
  exists_inv (b b' : N.basis) : ∃ (N' : IntegrableLattice D) (c c' : N'.basis), ∀ g,
    MinimalKacMoody.rep ℚ N g⁻¹ (single b 1) b' = MinimalKacMoody.rep ℚ N' g (single c 1) c'

/-- The tensor product of a highest weight lattice and of a lowest weight lattice is tame. -/
lemma isTame_productLattice {l l' : I → ℤ} (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, 0 ≤ l' i) {y z : X × ℤ}
    (hy : ∀ i, (extend D).coroot i y = l i) (hz : ∀ i, (extend D).coroot i z = (-l') i) {x : X}
    (h : y + z = (x, 0)) : IsTame (productLattice hl hl' hy hz h) where
  finite_between := finite_between hl hl' hy hz h
  exists_inv b b' := ⟨dualLattice _ (finite_row_productLattice hl hl' hy hz h)
    (exists_row_productLattice_eq_zero hl hl' hy hz h), b', b, fun g ↦ isTranspose_rep _ _ _ g b b'⟩

omit [DecidableEq I] in
/-- The Chevalley generators act on a basis vector of an integrable lattice with bounded powers. -/
lemma exists_bound (M : IntegrableLattice D) (b : M.basis) : ∃ κ : ℕ, ∀ i,
    0 ≤ D.coroot i (M.weight b) + κ ∧
      (∀ n ≥ κ, (chevalley (extend D) ℚ 1 i).op n (single ⟨extendLattice M, b⟩ 1) = 0) ∧
      ∀ n : ℕ, D.coroot i (M.weight b) + κ ≤ n →
        (chevalley (extend D) ℚ (-1) i).op n (single ⟨extendLattice M, b⟩ 1) = 0 := by
  choose N hN using fun i ↦ (chevalley (extend D) ℚ 1 i).finite (single ⟨extendLattice M, b⟩ 1)
  choose N' hN' using fun i ↦ (chevalley (extend D) ℚ (-1) i).finite (single ⟨extendLattice M, b⟩ 1)
  obtain ⟨κ, hκ⟩ := Finite.exists_le fun i ↦ N i + N' i + (D.coroot i (M.weight b)).natAbs
  refine ⟨κ, fun i ↦ ?_⟩
  have h := hκ i
  exact ⟨by omega, fun n hn ↦ hN i n (by omega), fun n hn ↦ hN' i n (by omega)⟩

/-- The degrees in the direct sum of all integrable lattices. -/
lemma snd_linearCombination_root (d : I →₀ ℤ) :
    (linearCombination ℤ (gradedRoots D).root d).2 = d := by
  induction d using Finsupp.induction_linear with
  | zero => rw [map_zero, Prod.snd_zero]
  | add d d' hd hd' => rw [map_add, Prod.snd_add, hd, hd']
  | single i c =>
    rw [linearCombination_single, Prod.smul_snd]
    exact smul_single_one i c

/-- Only finitely many pairs of basis vectors contribute to a matrix entry on a Schubert piece. -/
lemma finite_pairs {l l' : I → ℤ} (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, 0 ≤ l' i) {y z : X}
    (hy : ∀ i, D.coroot i y = l i) (hz : ∀ i, D.coroot i z = (-l') i) {p : Vectors D}
    {Ψ : ((highLattice hl hy).basis →₀ ℚ) →ₗ[ℚ] ((lowLattice hl' hz).basis →₀ ℚ) →ₗ[ℚ]
      Vectors D →₀ ℚ}
    (h : ∀ x x', Ψ (single x 1) (single x' 1) ∈
      integralPart p ((highLattice hl hy).degree x + (lowLattice hl' hz).degree x'))
    (w : List I) (x₀ : (highLattice hl hy).basis) (p' : Vectors D) :
    {q : (highLattice hl hy).basis × (lowLattice hl' hz).basis |
      (∃ g ∈ schubertPiece D w, MinimalKacMoody.rep ℚ (highLattice hl hy) g (single x₀ 1) q.1 ≠ 0) ∧
        Ψ (single q.1 1) (single q.2 1) p' ≠ 0}.Finite := by
  refine ((finite_row (highLattice hl hy) (finite_height_le l D.cartan_isGeneralizedCartan hl)
    (finite_side_le hl hy) w x₀).biUnion fun x _ ↦ (finite_height_le_lowLattice hl' hz
      (height ((weight p').2 - (weight p).2 - (highLattice hl hy).degree x))).image
        (Prod.mk x)).subset ?_
  rintro ⟨x, x'⟩ ⟨hx, hne⟩
  refine Set.mem_biUnion hx ⟨x', ?_, rfl⟩
  have h1 := congrArg Prod.snd ((h x x' p').2 hne)
  rw [Prod.snd_add, snd_linearCombination_root, ← sub_eq_iff_eq_add', ← sub_eq_iff_eq_add'] at h1
  rw [Set.mem_ofPred_eq, h1]

/-- On a Schubert piece the matrix entries of an integrable lattice are integral combinations of the
matrix entries of a tame lattice. -/
theorem exists_isTame (M : IntegrableLattice D) (b b' : M.basis) (w : List I) :
    ∃ N : IntegrableLattice D, IsTame N ∧ ∃ (c₀ : N.basis) (S : Finset N.basis) (m : N.basis → ℤ),
      ∀ g ∈ schubertPiece D w, MinimalKacMoody.rep ℚ M g (single b 1) b' =
        ∑ c ∈ S, m c * MinimalKacMoody.rep ℚ N g (single c₀ 1) c := by
  obtain ⟨κ, hκ⟩ := exists_bound M b
  have hl (i : I) := (hκ i).1
  have hl' (i : I) : (0 : ℤ) ≤ κ := Int.natCast_nonneg _
  have hy (i : I) : (extend D).coroot i (M.weight b, (κ : ℤ)) = D.coroot i (M.weight b) + κ := rfl
  have hz (i : I) : (extend D).coroot i (0, -(κ : ℤ)) = (-fun _ ↦ (κ : ℤ)) i :=
    (congrArg (· + _) (map_zero (D.coroot i))).trans (zero_add _)
  have h : (M.weight b, (κ : ℤ)) + (0, -(κ : ℤ)) = (M.weight b, 0) :=
    Prod.ext (add_zero _) (add_neg_cancel _)
  refine ⟨productLattice hl hl' hy hz h, isTame_productLattice hl hl' hy hz h, ?_⟩
  obtain ⟨Ψ, x₀, x₁, c, h1, h2, h3⟩ := exists_bilinear_lattice (D := extend D) hl hl' hy hz
    (p := ⟨extendLattice M, b⟩) h.symm
    (fun i n hn ↦ by
      rw [DividedFamily.op_one_pow, LinearMap.smul_apply, (hκ i).2.1 _ (by omega), smul_zero])
    fun i n hn ↦ by
      rw [DividedFamily.op_one_pow, LinearMap.smul_apply,
        (hκ i).2.2 _ (by rw [hn]; exact_mod_cast n.le_succ), smul_zero]
  have hfin := finite_pairs (D := extend D) hl hl' hy hz h3 w x₀ ⟨extendLattice M, b'⟩
  choose n hn using fun q : _ × _ ↦ (h3 q.1 q.2 ⟨extendLattice M, b'⟩).1
  set e := pairEquiv hl hl' hy hz h
  refine ⟨e (x₀, x₁), hfin.toFinset.map e.toEmbedding, fun q ↦ c * n (e.symm q), fun g hg ↦ ?_⟩
  obtain ⟨g', hg', hlift⟩ := exists_lifts_schubertPiece hg
  have h4 := DFunLike.congr_fun (h2 g' (single x₀ 1) (single x₁ 1)) ⟨extendLattice M, b'⟩
  rw [h1, map_zsmul, Finsupp.smul_apply] at h4
  have h5 := bilinear_apply_eq_sum (Ψ.compr₂ (lapply ⟨extendLattice M, b'⟩))
    (u := MinimalKacMoody.rep ℚ (highLattice (D := extend D) hl hy) g' (single x₀ 1))
    (v := MinimalKacMoody.rep ℚ (lowLattice (D := extend D) hl' hz) g' (single x₁ 1))
    (S := hfin.toFinset) fun x x' hx _ hne ↦ hfin.mem_toFinset.2 ⟨⟨g', hg', hx⟩, hne⟩
  have h6 : MinimalKacMoody.rep ℚ M g (single b 1) b' =
      (action (extend D) ℚ g' : Operators (extend D) ℚ) (single ⟨extendLattice M, b⟩ 1)
        ⟨extendLattice M, b'⟩ := by
    rw [← hlift M]
    exact rep_apply (extendLattice M) ℚ g' b b'
  have h7 := congrArg ((c : ℤ) • ·) h4
  simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h7
  rw [h6, h7, Finset.sum_map]
  refine (congrArg ((c : ℤ) • ·) h5).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h8 : Ψ (single q.1 1) (single q.2 1) ⟨extendLattice M, b'⟩ = n q := hn q
  change _ = ((c * n (e.symm (e q)) : ℤ) : ℚ) * _
  rw [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, rep_productLattice hl hl' hy hz h hlift,
    LinearMap.compr₂_apply, lapply_apply, h8, zsmul_eq_mul, Int.cast_mul, mul_assoc]

end ComplementaryLemmas.KacMoodyGroup
