/-
The top class of a free complex over F₂[U] from its quotient by U.
-/
import Canon.Lemmas.FloerAnalysis.ALG.MinusEquivalence
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The top class of the minus complex

Let `δ` be an endomorphism of degree minus one of a graded free module over `F₂[U]` on finitely
many generators whose quotient by `U` has homology only in degrees at most zero, and with a class
in degree zero.  It is enough that `δ ∘ δ` is `U` times the projection onto some of the
generators, as it is for the count of holomorphic discs without any count of boundary
degenerations: the generators on which the projection is the identity then span a part with no
cycles, whose quotient by `U` is acyclic.  So the homology of `δ` has its top class in degree
zero.

## Main results

* `FloerAnalysis.Grid.exists_preimage_of_pos`: cycles of positive degree are boundaries.
* `FloerAnalysis.Grid.exists_top_class`: a cycle of degree zero that is not a boundary.
* `FloerAnalysis.Grid.exists_sq_eq_of_single`: the square from its values on the generators.
-/

noncomputable section

open HeegaardFloer MvPolynomial

namespace FloerAnalysis.Grid

variable {G : Type*}
  {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
  {dhat : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {M : G → ℤ} {p : G → Prop}

/-- Multiplication by `U` on the free module has no kernel. -/
theorem X_smul_inj {c c' : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    (h : (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c = (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c') :
    c = c' :=
  Finsupp.ext fun x =>
    mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 1)) (DFunLike.congr_fun h x)

/-- Membership in a Maslov piece with one variable, read on the coefficients. -/
theorem mem_maslovPiece_one_iff {e : ℤ} {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)} :
    c ∈ maslovPiece M e ↔ ∀ x, ∀ m ∈ (c x).support, M x - 2 * (m 0 : ℤ) = e := by
  simp [MinusLaws.mem_maslovPiece_iff]

/-- An element is a multiple of `U` when it vanishes at `U = 0`. -/
theorem exists_eq_X_smul {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)} (h : constantTerms c = 0) :
    ∃ c₁, c = (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c₁ := by
  refine ⟨c.mapRange (fun p => p.divMonomial (Finsupp.single 0 1))
    (MvPolynomial.zero_divMonomial _), Finsupp.ext fun x => MvPolynomial.ext _ _ fun m => ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, coeff_X_mul']
  split_ifs with hm
  · rw [coeff_divMonomial, add_tsub_cancel_of_le]
    rw [Finsupp.mem_support_iff] at hm
    exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hm)
  · have hm0 : m = 0 := Finsupp.ext fun i => by
      rw [Subsingleton.elim i 0]
      simpa using hm
    have := DFunLike.congr_fun h x
    rw [hm0]
    simpa [constantTerms, constantCoeff_eq] using this

/-- Multiplication by `U` lowers the degree by two. -/
theorem mem_maslovPiece_of_X_smul {e : ℤ} {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    (h : (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c ∈ maslovPiece M e) :
    c ∈ maslovPiece M (e + 2) := by
  rw [mem_maslovPiece_one_iff] at h ⊢
  intro x m hm
  have h1 : Finsupp.single (0 : Fin 1) 1 + m ∈ (((X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c)
      x).support := by
    rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul]
    exact Finset.mem_map_of_mem _ hm
  have h2 := h x _ h1
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one] at h2
  linarith

/-- Multiplication by `U` maps the degree `e` to the degree `e - 2`. -/
theorem X_smul_mem_maslovPiece {e : ℤ} {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    (h : c ∈ maslovPiece M e) :
    (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c ∈ maslovPiece M (e - 2) := by
  rw [mem_maslovPiece_one_iff] at h ⊢
  intro x m hm
  rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul, Finset.mem_map] at hm
  obtain ⟨m', hm', rfl⟩ := hm
  have h2 := h x m' hm'
  simp only [addLeftEmbedding_apply, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add,
    Nat.cast_one]
  linarith

/-- The lift of a chain of the quotient by `U` of degree `e`. -/
theorem mapRange_C_mem_maslovPiece {e : ℤ} {b : G →₀ ZMod 2}
    (hb : b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e}) :
    Finsupp.mapRange MvPolynomial.C (map_zero _) b ∈ maslovPiece (l := 1) M e := by
  rw [mem_maslovPiece_one_iff]
  intro x m hm
  rw [Finsupp.mapRange_apply, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  obtain rfl : m = 0 := by
    by_contra h0
    exact hm (if_neg (Ne.symm h0))
  have hx : M x = e := by
    by_contra hx
    exact hm (by rw [if_pos rfl, (Finsupp.mem_supported' _ _).1 hb x hx])
  simpa using hx

/-- Setting `U` to zero in degree `e` leaves generators of degree `e`. -/
theorem constantTerms_mem_supported {e : ℤ} {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    (hc : c ∈ maslovPiece M e) :
    constantTerms c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e} := by
  refine (Finsupp.mem_supported' _ _).2 fun x hx => ?_
  by_contra h0
  refine hx ?_
  have hm : (0 : Fin 1 →₀ ℕ) ∈ (c x).support := by
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq]
    simpa [constantTerms] using h0
  simpa using mem_maslovPiece_one_iff.1 hc x 0 hm

/-- Setting `U` to zero in the lift gives the chain back. -/
theorem constantTerms_mapRange_C (b : G →₀ ZMod 2) :
    constantTerms (Finsupp.mapRange MvPolynomial.C (map_zero _) b :
      G →₀ MvPolynomial (Fin 1) (ZMod 2)) = b := by
  ext x
  simp [constantTerms]

/-- Keeping some of the generators respects the degrees. -/
theorem filter_mem_maslovPiece (p : G → Prop) [DecidablePred p] {e : ℤ}
    {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)} (hc : c ∈ maslovPiece M e) :
    c.filter p ∈ maslovPiece M e := by
  rw [mem_maslovPiece_one_iff] at hc ⊢
  intro x m hm
  by_cases hp : p x
  · rw [Finsupp.filter_apply_pos p c hp] at hm
    exact hc x m hm
  · rw [Finsupp.filter_apply_neg p c hp] at hm
    simp at hm

/-- A map that lowers the degree of every generator by one lowers all degrees by one. -/
theorem map_mem_maslovPiece (hdeg : ∀ x, δ (Finsupp.single x 1) ∈ maslovPiece M (M x - 1)) {e : ℤ}
    {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)} (hc : c ∈ maslovPiece M e) :
    δ c ∈ maslovPiece M (e - 1) := by
  refine AddSubgroup.closure_induction (p := fun c _ => δ c ∈ maslovPiece M (e - 1)) ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨x, m, hxm, rfl⟩
    rw [← Finsupp.smul_single_one, map_smul, mem_maslovPiece_one_iff]
    intro y q hq
    rw [Finsupp.smul_apply, smul_eq_mul] at hq
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hq)
    obtain rfl := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm₁)
    have h2 := mem_maslovPiece_one_iff.1 (hdeg x) y m₂ hm₂
    rw [Fin.sum_univ_one] at hxm
    simp only [Finsupp.add_apply, Nat.cast_add]
    linarith
  · simp
  · intro a b _ _ ha hb
    simpa using add_mem ha hb
  · intro a _ ha
    simpa using neg_mem ha

/-- An endomorphism whose square is a multiple `0` or `U` of the identity on every generator
squares to `U` times a projection. -/
theorem exists_sq_eq_of_single
    (h : ∀ x, ∃ a : ZMod 2, δ (δ (Finsupp.single x 1)) =
      Finsupp.single x (C a * (X 0 : MvPolynomial (Fin 1) (ZMod 2)))) :
    ∃ (p : G → Prop) (_ : DecidablePred p), ∀ c, δ (δ c) =
      (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c.filter p := by
  classical
  choose a ha using h
  refine ⟨fun x => a x = 1, inferInstance, fun c => ?_⟩
  induction c using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', Finsupp.filter_add, smul_add]
  | single x q =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, ha, Finsupp.smul_single_one]
    by_cases hx : a x = 1
    · rw [Finsupp.filter_single_of_pos (fun x => a x = 1) hx, hx, map_one, one_mul,
        Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
    · have h0 : a x = 0 := by
        by_contra h0
        exact hx ((show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ h0)
      rw [Finsupp.filter_single_of_neg (fun x => a x = 1) hx, h0, map_zero, zero_mul,
        Finsupp.single_zero, smul_zero, smul_zero]

section

variable [DecidablePred p] (hsq : ∀ c, δ (δ c) = (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c.filter p)

include hsq

/-- The endomorphism commutes with the projection given by its square. -/
theorem map_filter (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    δ (c.filter p) = (δ c).filter p := by
  refine X_smul_inj ?_
  rw [← map_smul, ← hsq, hsq]

/-- The endomorphism commutes with the complementary projection. -/
theorem map_filter_not (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    δ (c.filter fun x => ¬ p x) = (δ c).filter fun x => ¬ p x := by
  have h := congrArg δ (Finsupp.filter_add_filter_not c p)
  rw [map_add, map_filter hsq] at h
  exact add_left_cancel (h.trans (Finsupp.filter_add_filter_not (δ c) p).symm)

/-- Cycles avoid the generators on which the square is `U`. -/
theorem filter_eq_zero_of_cycle {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)} (hc : δ c = 0) :
    c.filter p = 0 := by
  refine X_smul_inj ?_
  rw [← hsq, hc, map_zero, smul_zero]

/-- An element that `δ` sends to a multiple `U • r` is completed by a cycle `r` once it avoids
the generators on which the square is `U`. -/
theorem map_eq_zero_of_map_eq_X_smul {c r : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    (hp : c.filter p = 0) (h : δ c = (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • r) : δ r = 0 := by
  refine X_smul_inj ?_
  rw [← map_smul, ← h, hsq, hp]

variable [Finite G] (hdeg : ∀ x, δ (Finsupp.single x 1) ∈ maslovPiece M (M x - 1))
  (hD : ∀ c, constantTerms (δ c) = dhat (constantTerms c))
  (hpos : ∀ e : ℤ, 0 < e → ∀ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e}, dhat b = 0 →
    ∃ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e + 1}, dhat a = b)

include hdeg hD hpos

/-- **Cycles of positive degree are boundaries**, of chains one degree higher. -/
theorem exists_preimage_of_pos {e : ℤ} (he : 0 < e) {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    (hc : c ∈ maslovPiece M e) (hdc : δ c = 0) : ∃ a ∈ maslovPiece M (e + 1), δ a = c := by
  classical
  obtain ⟨N, hN⟩ := (Set.finite_range M).bddAbove
  suffices ∀ (k : ℕ) (e : ℤ), 0 < e → N < e + k → ∀ c ∈ maslovPiece (l := 1) M e, δ c = 0 →
      ∃ a ∈ maslovPiece M (e + 1), δ a = c from
    this ((N + 1 - e).toNat) e he (by omega) c hc hdc
  intro k
  induction k with
  | zero =>
    intro e _ heN c hc _
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    refine Finsupp.ext fun x => ?_
    by_contra hne
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2
      fun h => hne (MvPolynomial.support_eq_empty.1 h).symm
    have h1 := mem_maslovPiece_one_iff.1 hc x m hm
    have h2 : M x ≤ N := hN ⟨x, rfl⟩
    omega
  | succ k ih =>
    intro e he heN c hc hdc
    obtain ⟨a, ha, hab⟩ := hpos e he (constantTerms c) (constantTerms_mem_supported hc) (by
      rw [← hD, hdc]
      simp [constantTerms])
    set a' : G →₀ MvPolynomial (Fin 1) (ZMod 2) :=
      (Finsupp.mapRange MvPolynomial.C (map_zero _) a).filter fun x => ¬ p x with ha'_def
    have ha' : a' ∈ maslovPiece M (e + 1) :=
      filter_mem_maslovPiece _ (mapRange_C_mem_maslovPiece ha)
    have ha'p : a'.filter p = 0 := by
      rw [ha'_def, Finsupp.filter_eq_zero_iff]
      intro x hx
      exact Finsupp.filter_apply_neg _ _ (not_not.2 hx)
    have hcp : c = c.filter fun x => ¬ p x := by
      conv_lhs => rw [← Finsupp.filter_add_filter_not c p, filter_eq_zero_of_cycle hsq hdc,
        zero_add]
    obtain ⟨c₁, hc₁⟩ := exists_eq_X_smul (c := c - δ a') (by
      rw [map_sub, hcp, ha'_def, map_filter_not hsq]
      ext x
      by_cases hx : p x
      · simp [constantTerms, hx]
      · have h1 := DFunLike.congr_fun
          ((hD (Finsupp.mapRange MvPolynomial.C (map_zero _) a)).trans
            ((congrArg dhat (constantTerms_mapRange_C a)).trans hab)) x
        simp only [constantTerms, Finsupp.mapRange.addMonoidHom_apply,
          RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_coe, Finsupp.mapRange_apply] at h1
        simp [constantTerms, hx, h1])
    have hdc₁ : δ c₁ = 0 := by
      refine X_smul_inj ?_
      rw [← map_smul, ← hc₁, map_sub, hdc, hsq, ha'p, smul_zero, sub_zero]
    have hc₁mem : c₁ ∈ maslovPiece M (e + 2) := by
      refine mem_maslovPiece_of_X_smul ?_
      rw [← hc₁]
      refine sub_mem hc ?_
      simpa using map_mem_maslovPiece hdeg ha'
    obtain ⟨a₁, ha₁, hda₁⟩ := ih (e + 2) (by omega) (by push_cast at heN; omega) c₁ hc₁mem hdc₁
    refine ⟨a' + (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • a₁, add_mem ha' ?_, ?_⟩
    · convert X_smul_mem_maslovPiece ha₁ using 2
      ring
    · rw [map_add, map_smul, hda₁, ← hc₁, add_sub_cancel]

/-- **The top class**: a class of the quotient by `U` in degree zero gives a cycle of degree zero
that is not a boundary. -/
theorem exists_top_class {b : G →₀ ZMod 2}
    (hb : b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = 0}) (hdb : dhat b = 0)
    (hnb : b ∉ LinearMap.range dhat) :
    ∃ c ∈ maslovPiece (l := 1) M 0, δ c = 0 ∧ c ∉ LinearMap.range δ := by
  classical
  set bt : G →₀ MvPolynomial (Fin 1) (ZMod 2) :=
    Finsupp.mapRange MvPolynomial.C (map_zero _) b with hbt
  have hmem : bt ∈ maslovPiece M 0 := mapRange_C_mem_maslovPiece hb
  obtain ⟨s, hs⟩ := exists_eq_X_smul (c := δ bt) (by rw [hD, hbt, constantTerms_mapRange_C, hdb])
  set b₀ : G →₀ MvPolynomial (Fin 1) (ZMod 2) := bt.filter fun x => ¬ p x with hb₀
  have hb₀mem : b₀ ∈ maslovPiece M 0 := filter_mem_maslovPiece _ hmem
  have hb₀p : b₀.filter p = 0 := by
    rw [hb₀, Finsupp.filter_eq_zero_iff]
    intro x hx
    exact Finsupp.filter_apply_neg _ _ (not_not.2 hx)
  have hr : δ b₀ = (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • s.filter fun x => ¬ p x := by
    rw [hb₀, map_filter_not hsq, hs, Finsupp.filter_smul]
  set r := s.filter fun x => ¬ p x
  have hrmem : r ∈ maslovPiece M 1 := by
    have h := mem_maslovPiece_of_X_smul (M := M) (e := -1) (c := r) (by
      rw [← hr]
      simpa using map_mem_maslovPiece hdeg hb₀mem)
    simpa using h
  obtain ⟨a, ha, hda⟩ := exists_preimage_of_pos hsq hdeg hD hpos one_pos hrmem
    (map_eq_zero_of_map_eq_X_smul hsq hb₀p hr)
  refine ⟨b₀ - (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • a, sub_mem hb₀mem ?_, ?_, ?_⟩
  · simpa using X_smul_mem_maslovPiece ha
  · rw [map_sub, map_smul, hda, hr, sub_self]
  · rintro ⟨u, hu⟩
    refine hnb ⟨constantTerms u + constantTerms (s.filter p), ?_⟩
    have hsplit : δ (s.filter p) = bt.filter p := by
      refine X_smul_inj ?_
      rw [← map_smul, ← Finsupp.filter_smul, ← hs, map_filter hsq, hsq,
        Finsupp.filter_smul]
      congr 1
      exact Finsupp.ext fun x => by by_cases hx : p x <;> simp [hx]
    rw [← map_add, ← hD, map_add, hu, hsplit, map_add, map_sub, constantTerms_smul,
      MvPolynomial.constantCoeff_X, zero_smul, sub_zero, ← map_add, hb₀,
      add_comm, Finsupp.filter_add_filter_not, hbt, constantTerms_mapRange_C]

end

end FloerAnalysis.Grid
