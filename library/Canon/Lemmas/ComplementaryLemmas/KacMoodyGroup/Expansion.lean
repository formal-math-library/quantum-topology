import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Bilinear
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.HighestBasis
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Universal

/-!
# Vectors of integrable lattices as images of products

Every basis vector of an integrable lattice is the image of the product of a highest weight vector
and of a lowest weight vector, under a bilinear map that is integral on the lattices in the highest
weight module and in the lowest weight module.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X}

/-- The integral vectors whose weight differs from that of a basis vector by a sum of roots. -/
def integralPart (p : Vectors D) (e : I →₀ ℤ) : AddSubgroup (Vectors D →₀ ℚ) where
  carrier := {x | ∀ q, (∃ n : ℤ, x q = n) ∧
    (x q ≠ 0 → weight q = weight p + linearCombination ℤ (gradedRoots D).root e)}
  zero_mem' q := ⟨⟨0, Int.cast_zero.symm⟩, fun h ↦ absurd rfl h⟩
  add_mem' {x y} hx hy q := by
    obtain ⟨⟨m, hm⟩, h1⟩ := hx q
    obtain ⟨⟨n, hn⟩, h2⟩ := hy q
    refine ⟨⟨m + n, by rw [Finsupp.add_apply, hm, hn, Int.cast_add]⟩, fun h ↦ ?_⟩
    by_cases hxq : x q = 0
    · exact h2 fun h' ↦ h (by rw [Finsupp.add_apply, hxq, h', add_zero])
    · exact h1 hxq
  neg_mem' {x} hx q := by
    obtain ⟨⟨m, hm⟩, h1⟩ := hx q
    exact ⟨⟨-m, by rw [Finsupp.neg_apply, hm, Int.cast_neg]⟩, fun h ↦ h1 fun h' ↦ h
      (by rw [Finsupp.neg_apply, h', neg_zero])⟩

/-- The divided powers of the Chevalley generators on the integral vectors. -/
lemma op_mem_integralPart {p : Vectors D} {e : I →₀ ℤ} {x : Vectors D →₀ ℚ}
    (hx : x ∈ integralPart p e) (s : ℤˣ) (i : I) (n : ℕ) :
    (chevalley D ℚ s i).op n x ∈ integralPart p (e + single i (s * n : ℤ)) := fun q ↦ by
  refine ⟨?_, fun h ↦ ?_⟩
  · choose m hm using fun q ↦ (hx q).1
    refine ⟨∑ q' ∈ x.support, m q' * (chevalley D ℤ s i).op n (single q' 1) q, ?_⟩
    rw [apply_eq_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun q' _ ↦ by rw [Int.cast_mul, ← hm, ← chevalley_apply]
  · obtain ⟨q', hq', -, h1⟩ := (moves_chevalley s i n).exists_of_apply h
    rw [h1, (hx q').2 hq', add_assoc, map_add, linearCombination_single, mul_comm, mul_smul,
      natCast_zsmul]

section Bilinear

variable {l l' : I → ℤ} {p : Vectors D}
  {Ψ : highest D.cartan l →ₗ[ℚ] highest D.cartan l' →ₗ[ℚ] Vectors D →₀ ℚ}
  (h0 : Ψ (top D.cartan l) (top D.cartan l') = single p 1)
  (h : ∀ s i n v w, (chevalley D ℚ s i).op n (Ψ v w) = ∑ r ∈ Finset.antidiagonal n,
    Ψ (dividedPower (generator l D.cartan_isGeneralizedCartan s i) r.1 v)
      (dividedPower (generator l' D.cartan_isGeneralizedCartan (-s) i) r.2 w))

include h0 h

/-- The products of the highest weight vector and of integral vectors are integral. -/
lemma bilinear_top_mem {d : I →₀ ℤ} {w : highest D.cartan l'} (hw : w ∈ lattice D.cartan l')
    (hw' : w ∈ degreePart D.cartan l' d) : Ψ (top D.cartan l) w ∈ integralPart p (-d) := by
  have hA := D.cartan_isGeneralizedCartan
  have h1 (u : List (I × ℕ)) :
      Ψ (top D.cartan l) (dividedVector D.cartan l' u) ∈ integralPart p (-listDegree u) := by
    induction u with
    | nil =>
      refine (congrArg (· ∈ integralPart p (-listDegree [])) h0).mpr fun q ↦ ?_
      classical
      rw [single_apply]
      split_ifs with hq
      · exact ⟨⟨1, Int.cast_one.symm⟩, fun _ ↦ by simp [hq, listDegree]⟩
      · exact ⟨⟨0, Int.cast_zero.symm⟩, fun h ↦ absurd rfl h⟩
    | cons r u ih =>
      have h2 := op_mem_integralPart ih 1 r.1 r.2
      rw [h, Finset.sum_eq_single (0, r.2)] at h2
      · rw [dividedPower_zero] at h2
        rw [listDegree_cons, neg_sub, sub_eq_add_neg, add_comm]
        rw [Units.val_one, one_mul] at h2
        exact h2
      · rintro ⟨m, n⟩ hm hne
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun h0 ↦ hne (by
          rw [Finset.mem_antidiagonal] at hm
          rw [h0, ← hm, h0, zero_add])
        have h3 : dividedPower (generator l hA 1 r.1) (m + 1) (top D.cartan l) = 0 := by
          change ((m + 1).factorial : ℚ)⁻¹ • ((opE l hA r.1) ^ (m + 1)) (top D.cartan l) = 0
          rw [pow_succ, Module.End.mul_apply, opE_top, map_zero, smul_zero]
        exact (congrArg (fun x ↦ Ψ x _) h3).trans (by rw [map_zero, LinearMap.zero_apply])
      · exact fun h ↦ absurd (Finset.mem_antidiagonal.2 (zero_add _)) h
  exact map_mem_of_dividedVector l' hA (Ψ (top D.cartan l)).toAddMonoidHom
    (fun u hu ↦ hu ▸ h1 u) hw hw'

/-- The products of integral vectors are integral, and their degrees are the differences of the
degrees of the factors. -/
theorem bilinear_mem {d d' : I →₀ ℤ} {v : highest D.cartan l} (hv : v ∈ lattice D.cartan l)
    (hv' : v ∈ degreePart D.cartan l d) {w : highest D.cartan l'} (hw : w ∈ lattice D.cartan l')
    (hw' : w ∈ degreePart D.cartan l' d') : Ψ v w ∈ integralPart p (d - d') := by
  have hA := D.cartan_isGeneralizedCartan
  have h1 (u : List (I × ℕ)) {d' : I →₀ ℤ} {w : highest D.cartan l'} (hw : w ∈ lattice D.cartan l')
      (hw' : w ∈ degreePart D.cartan l' d') :
      Ψ (dividedVector D.cartan l u) w ∈ integralPart p (listDegree u - d') := by
    induction u generalizing d' w with
    | nil =>
      rw [show listDegree ([] : List (I × ℕ)) = 0 from neg_zero, zero_sub]
      exact bilinear_top_mem h0 h hw hw'
    | cons r u ih =>
      obtain ⟨i, n⟩ := r
      induction n using Nat.strong_induction_on generalizing d' w with
      | _ n ihn =>
        have h2 := op_mem_integralPart (ih hw hw') (-1) i n
        have h3 : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.2 (add_zero n)
        rw [h, ← Finset.add_sum_erase _ _ h3, dividedPower_zero] at h2
        have h4 : listDegree ((i, n) :: u) - d' =
            listDegree u - d' + single i (((-1 : ℤˣ) : ℤ) * n) := by
          rw [listDegree_cons, Units.val_neg, Units.val_one, neg_one_mul, single_neg]
          abel
        rw [h4]
        refine (add_mem_cancel_right (sum_mem fun r hr ↦ ?_)).1 h2
        obtain ⟨hr1, hr2⟩ := Finset.mem_erase.1 hr
        rw [Finset.mem_antidiagonal] at hr2
        have h5 : r.1 < n := lt_of_le_of_ne (by omega) fun h' ↦ hr1 (Prod.ext h' (by
          change r.2 = 0
          omega))
        have h6 := ihn r.1 h5 (dividedPower_opE_mem l' hA i r.2 hw)
          (dividedPower_generator_mem l' hA 1 i r.2 hw')
        have h7 : listDegree ((i, r.1) :: u) - (d' + single i (((1 : ℤˣ) : ℤ) * r.2)) =
            listDegree u - d' + single i (((-1 : ℤˣ) : ℤ) * n) := by
          rw [listDegree_cons, Units.val_neg, Units.val_one, neg_one_mul, one_mul, ← hr2,
            single_neg, Nat.cast_add, single_add]
          abel
        rw [← h7]
        exact h6
  exact map_mem_of_dividedVector l hA (Ψ.flip w).toAddMonoidHom (fun u hu ↦ hu ▸ h1 u hw hw') hv hv'

end Bilinear

/-- The vectors of a lattice in terms of a basis. -/
lemma linearCombination_ofInt {V B : Type*} [AddCommGroup V] [Module ℚ V] {L : Submodule ℤ V}
    (β : Module.Basis B ℤ L) (v : L) :
    linearCombination ℚ (fun x ↦ (β x).1) (ofInt ℚ (β.repr v)) = v.1 := by
  have h (w : B →₀ ℤ) : linearCombination ℚ (fun x ↦ (β x).1) (ofInt ℚ w) =
      (linearCombination ℤ β w).1 := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' => rw [map_add, map_add, hw, hw', map_add, Submodule.coe_add]
    | single x c =>
      have h1 : ofInt ℚ (single x c) = single x (c : ℚ) := by simp [ofInt]
      rw [h1, linearCombination_single, linearCombination_single, Submodule.coe_smul,
        Int.cast_smul_eq_zsmul]
  rw [h, β.linearCombination_repr]

section Lattice

variable {l l' : I → ℤ} (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, 0 ≤ l' i) {y z : X}
  (hy : ∀ i, D.coroot i y = l i) (hz : ∀ i, D.coroot i z = (-l') i)

/-- The lattice in a highest weight module, as an integrable lattice. -/
def highLattice : IntegrableLattice D :=
  (highestBasis l D.cartan_isGeneralizedCartan hl).toIntegrableLattice hy

/-- The lattice in a lowest weight module, as an integrable lattice. -/
def lowLattice : IntegrableLattice D :=
  (highestBasis l' D.cartan_isGeneralizedCartan hl').swap.toIntegrableLattice hz

/-- The vectors of the highest weight module in terms of the basis of its lattice. -/
def highMap : ((highLattice hl hy).basis →₀ ℚ) →ₗ[ℚ] highest D.cartan l :=
  linearCombination ℚ fun x ↦ ((highestBasis l D.cartan_isGeneralizedCartan hl).basis x).1

/-- The vectors of the lowest weight module in terms of the basis of its lattice. -/
def lowMap : ((lowLattice hl' hz).basis →₀ ℚ) →ₗ[ℚ] highest D.cartan l' :=
  linearCombination ℚ fun x ↦ ((highestBasis l' D.cartan_isGeneralizedCartan hl').basis x).1

/-- The basis vectors of the highest weight module. -/
lemma highMap_single (x) : highMap hl hy (single x 1) =
    ((highestBasis l D.cartan_isGeneralizedCartan hl).basis x).1 :=
  (linearCombination_single ℚ 1 x).trans (one_smul ℚ _)

/-- The basis vectors of the lowest weight module. -/
lemma lowMap_single (x) : lowMap hl' hz (single x 1) =
    ((highestBasis l' D.cartan_isGeneralizedCartan hl').basis x).1 :=
  (linearCombination_single ℚ 1 x).trans (one_smul ℚ _)

/-- The divided powers on the highest weight module. -/
lemma highMap_divPow (s : ℤˣ) (i : I) (n : ℕ) (x) :
    highMap hl hy (baseChange ℚ ((highLattice hl hy).divPow s i n) (single x 1)) =
      dividedPower (generator l D.cartan_isGeneralizedCartan s i) n
        (highMap hl hy (single x 1)) := by
  rw [baseChange_single, highMap_single]
  exact (congrArg (fun w ↦ highMap hl hy (ofInt ℚ w)) (GradedBasis.conj_single _ _ x)).trans
    (linearCombination_ofInt _ _)

/-- The divided powers on the lowest weight module. -/
lemma lowMap_divPow (s : ℤˣ) (i : I) (n : ℕ) (x) :
    lowMap hl' hz (baseChange ℚ ((lowLattice hl' hz).divPow s i n) (single x 1)) =
      dividedPower (generator l' D.cartan_isGeneralizedCartan (-s) i) n
        (lowMap hl' hz (single x 1)) := by
  rw [baseChange_single, lowMap_single]
  exact (congrArg (fun w ↦ lowMap hl' hz (ofInt ℚ w)) (GradedBasis.conj_single _ _ x)).trans
    (linearCombination_ofInt _ _)

/-- The highest weight vector is a basis vector, up to a sign. -/
lemma exists_highMap_eq_top : ∃ (x : (highLattice hl hy).basis) (c : ℤˣ),
    highMap hl hy (single x 1) = (c : ℤ) • top D.cartan l := by
  obtain ⟨x, -, c, hc⟩ := exists_highestBasis_eq_top l D.cartan_isGeneralizedCartan hl
  exact ⟨x, c, (highMap_single hl hy x).trans hc⟩

/-- The lowest weight vector is a basis vector, up to a sign. -/
lemma exists_lowMap_eq_top : ∃ (x : (lowLattice hl' hz).basis) (c : ℤˣ),
    lowMap hl' hz (single x 1) = (c : ℤ) • top D.cartan l' := by
  obtain ⟨x, -, c, hc⟩ := exists_highestBasis_eq_top l' D.cartan_isGeneralizedCartan hl'
  exact ⟨x, c, (lowMap_single hl' hz x).trans hc⟩

/-- Every basis vector of an integrable lattice is, up to a sign, the image of the product of a
highest weight vector and of a lowest weight vector. -/
theorem exists_bilinear_lattice {p : Vectors D} (hp : (weight p).1 = y + z)
    (he : ∀ i (n : ℕ), l' i = n → (((chevalley D ℚ 1 i).op 1) ^ (n + 1)) (single p 1) = 0)
    (hf : ∀ i (n : ℕ), l i = n → (((chevalley D ℚ (-1) i).op 1) ^ (n + 1)) (single p 1) = 0) :
    ∃ (Ψ : ((highLattice hl hy).basis →₀ ℚ) →ₗ[ℚ] ((lowLattice hl' hz).basis →₀ ℚ) →ₗ[ℚ]
        Vectors D →₀ ℚ) (x₀ : (highLattice hl hy).basis) (x₁ : (lowLattice hl' hz).basis)
        (c : ℤˣ), Ψ (single x₀ 1) (single x₁ 1) = (c : ℤ) • single p 1 ∧
      (∀ g u v, (action D ℚ g : Operators D ℚ) (Ψ u v) =
        Ψ (MinimalKacMoody.rep ℚ _ g u) (MinimalKacMoody.rep ℚ _ g v)) ∧
      ∀ x x', Ψ (single x 1) (single x' 1) ∈
        integralPart p ((highLattice hl hy).degree x + (lowLattice hl' hz).degree x') := by
  have hA := D.cartan_isGeneralizedCartan
  have M := isRepresentation D ℚ
  obtain ⟨Φ, h0, h1, h2⟩ := exists_bilinear hA M.relations M.serre_e M.serre_f he hf fun i ↦ by
    rw [diag_single, one_mul, ← smul_single_one, ← Int.cast_smul_eq_zsmul ℚ]
    refine congrArg (fun c : ℤ ↦ (c : ℚ) • single p (1 : ℚ)) ?_
    change D.coroot i (weight p).1 = _
    rw [hp, map_add, hy, hz, Pi.neg_apply, sub_eq_add_neg]
  have h3 (s : ℤˣ) (i : I) (n : ℕ) (v w) : (chevalley D ℚ s i).op n (Φ v w) =
      ∑ r ∈ Finset.antidiagonal n, Φ (dividedPower (generator l hA s i) r.1 v)
        (dividedPower (generator l' hA (-s) i) r.2 w) := by
    refine DividedFamily.op_bilinear (d₃ := chevalley D ℚ s i)
      (d₁ := .ofNilpotent (generator l hA s i) (generator_nilpotent l hA hl s i))
      (d₂ := .ofNilpotent (generator l' hA (-s) i) (generator_nilpotent l' hA hl' (-s) i))
      (fun v w ↦ ?_) n v w
    change _ = Φ (dividedPower (generator l hA s i) 1 v) w +
      Φ v (dividedPower (generator l' hA (-s) i) 1 w)
    rw [dividedPower_one, dividedPower_one]
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [h1 i v w, h2 i v w]
  have h4 (x x') : Φ.compl₁₂ (highMap hl hy) (lowMap hl' hz) (single x 1) (single x' 1) ∈
      integralPart p ((highLattice hl hy).degree x + (lowLattice hl' hz).degree x') := by
    rw [LinearMap.compl₁₂_apply, highMap_single, lowMap_single]
    have h4 := bilinear_mem h0 h3 (Subtype.prop _) (highestBasis_mem l hA hl x) (Subtype.prop _)
      (highestBasis_mem l' hA hl' x')
    rw [sub_eq_add_neg] at h4
    exact h4
  obtain ⟨x₀, c, hc⟩ := exists_highMap_eq_top hl hy
  obtain ⟨x₁, c', hc'⟩ := exists_lowMap_eq_top hl' hz
  refine ⟨Φ.compl₁₂ (highMap hl hy) (lowMap hl' hz), x₀, x₁, c * c', ?_,
    action_bilinear (fun s i n x x' ↦ ?_) (fun x x' q hq ↦ ?_), h4⟩
  · rw [LinearMap.compl₁₂_apply, hc, hc', map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, h0,
      Units.val_mul, mul_comm]
  · simp only [LinearMap.compl₁₂_apply, highMap_divPow, lowMap_divPow, h3]
  · have h5 := congrArg Prod.fst ((h4 x x' q).2 hq)
    change q.1.weight q.2 = (y + linearCombination ℤ D.root ((highLattice hl hy).degree x)) +
      (z + linearCombination ℤ D.root ((lowLattice hl' hz).degree x'))
    rw [add_add_add_comm, ← hp, ← map_add]
    refine h5.trans (congrArg ((weight p).1 + ·) ?_)
    exact apply_linearCombination ℤ (LinearMap.fst ℤ X (I →₀ ℤ)) _ _

end Lattice

end ComplementaryLemmas.KacMoodyGroup
