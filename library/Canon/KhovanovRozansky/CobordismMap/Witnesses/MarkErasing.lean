import Canon.KhovanovRozansky.CobordismMap.Witnesses.Circles

/-!
# Erasing the mark of a circle

The erasing, its inverse up to homotopy and the homotopy, for the tests of the maps assigned to
movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

attribute [local instance] isEmpty_position uniquePosition isEmpty_markVar isEmpty_minimalVar
    isEmpty_dart_circles

variable (n : ℕ)

/-- The circle with one mark becoming one without, all of it inside the disc. -/
abbrev markErasing : DiscMatching (circles 1) (circles 1) :=
  ⟨oneMark, minimalMarking (circles 1), ⊥, ⊥⟩

/-- Maps out of the circle with one mark are told by the powers of the mark. -/
theorem lhom_ext_oneMark {M : Type} [AddCommGroup M] [Module ℚ M]
    {f g : oneMark.Chain n →ₗ[ℚ] M} (h : ∀ (b : Fin 2) (k : ℕ),
      f (Finsupp.single (arcGen n b) (X theMark ^ k)) =
        g (Finsupp.single (arcGen n b) (X theMark ^ k))) : f = g := by
  refine Finsupp.lhom_ext fun γ p => ?_
  rw [eq_arcGen n γ]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [Finsupp.single_add, map_add, hp, hq]
  | monomial d a =>
    rw [show monomial d a = a • X theMark ^ d theMark by
      rw [← monomial_oneMark, smul_monomial, smul_eq_mul, mul_one],
      ← Finsupp.smul_single, map_smul, map_smul, h]

/-- Putting the powers of `X` back on the mark. -/
def markBack : (minimalMarking (circles 1)).Chain n →ₗ[ℚ] oneMark.Chain n :=
  Finsupp.lsum ℚ fun γ => LinearMap.smulRight (MvPolynomial.lcoeff ℚ 0)
    (Finsupp.single (arcGen n 1)
      (X theMark ^ ((show Fin n from γ (.inr (.inr ⟨0, by decide +kernel⟩))) : ℕ)))

/-- Its values. -/
theorem markBack_single (k : Fin n) :
    markBack n (Finsupp.single (circleGen n k) 1) =
      Finsupp.single (arcGen n 1) (X theMark ^ (k : ℕ)) := by
  rw [markBack, Finsupp.lsum_single]
  simp [circleGen]

/-- The homotopy: division of the odd generator by `-(n + 1) xⁿ`. -/
def markHomotopy : oneMark.Chain n →ₗ[ℚ] oneMark.Chain n :=
  Finsupp.lsum ℚ fun γ => if (show Fin 2 from γ (.inr (.inl theArc))) = 1 then
    (MvPolynomial.basisMonomials oneMark.MarkVar ℚ).constr ℚ fun d =>
      if n ≤ d theMark then
        (-((n + 1 : ℕ) : ℚ)⁻¹) • Finsupp.single (arcGen n 0) (X theMark ^ (d theMark - n))
      else 0
  else 0

/-- Its values. -/
theorem markHomotopy_single (b : Fin 2) (k : ℕ) :
    markHomotopy n (Finsupp.single (arcGen n b) (X theMark ^ k)) =
      if b = 1 ∧ n ≤ k then
        (-((n + 1 : ℕ) : ℚ)⁻¹) • Finsupp.single (arcGen n 0) (X theMark ^ (k - n))
      else 0 := by
  classical
  rw [markHomotopy, Finsupp.lsum_single]
  show (ite (b = 1) _ _ : _ →ₗ[ℚ] _) _ = _
  by_cases hb : b = 1
  · rw [if_pos hb, MvPolynomial.X_pow_eq_monomial,
      ← congrFun (MvPolynomial.coe_basisMonomials (σ := oneMark.MarkVar) (R := ℚ))
        (Finsupp.single theMark k), Module.Basis.constr_basis, Finsupp.single_eq_same]
    simp only [hb, true_and]
  · simp [hb]

/-- The differential on the circle with one mark. -/
theorem factorDifferential_arcGen (b : Fin 2) (k : ℕ) :
    oneMark.factorDifferential n (Finsupp.single (arcGen n b) (X theMark ^ k)) =
      if b = 0 then ((n + 1 : ℕ) : ℚ) • Finsupp.single (arcGen n 1)
        (X theMark ^ (k + n)) else 0 := by
  classical
  by_cases hb : b = 0
  · subst hb
    rw [if_pos rfl, ← mul_one (X theMark ^ k), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      LinkMarking.factorDifferential_single, Fintype.sum_unique]
    have hget : oneMark.linkArcs.get theArc = (theMark, theMark) :=
      Prod.ext (mark_eq _) (mark_eq _)
    have hu : ∀ h : Fin 2, Function.update (arcGen n 0) (.inr (.inl theArc)) h = arcGen n h :=
      fun h => funext fun r => by obtain rfl := position_eq r; exact Function.update_self _ _ _
    have hd₁ : oneMark.dEntry n (.inr (.inl theArc)) (1 : Fin 2) (0 : Fin 2) =
        ((n + 1 : ℕ) : MvPolynomial oneMark.MarkVar ℚ) * X theMark ^ n := by
      show arcPoly n (X (oneMark.linkArcs.get theArc).2) (X (oneMark.linkArcs.get theArc).1) = _
      rw [hget, arcPoly_diagonal]
    have hd₀ : oneMark.dEntry n (.inr (.inl theArc)) (0 : Fin 2) (0 : Fin 2) = 0 := rfl
    show X theMark ^ k • paritySign _ • ∑ h : Fin 2,
      Finsupp.single (Function.update (arcGen n 0) (.inr (.inl theArc)) h)
        (oneMark.dEntry n (.inr (.inl theArc)) h (0 : Fin 2)) = _
    rw [Fin.sum_univ_two, hu, hu, hd₀, hd₁, Finsupp.single_zero,
      zero_add (Finsupp.single (arcGen n 1) _ : oneMark.Chain n), Fintype.sum_unique,
      if_neg (lt_irrefl _),
      show paritySign (0 : ZMod 2) = 1 from rfl, one_smul, Finsupp.smul_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_C_mul, map_natCast, pow_add]
    exact congrArg _ (by ring)
  · obtain rfl : b = 1 := by fin_cases b <;> simp_all
    rw [if_neg hb, (differentials_arcGen n _).1]

/-- The homotopy lowers the internal degree by `n + 1` and changes the parity. -/
theorem hasTridegree_markHomotopy (γ : oneMark.Index n) (d : oneMark.MarkVar →₀ ℕ) (ε : ZMod 2)
    (i j : ℤ) (hv : oneMark.HasTridegree n ε i j (Finsupp.single γ (monomial d 1))) :
    oneMark.HasTridegree n (ε + (0 + 1)) (i + 0) (j + -(n + 1 : ℤ))
      (markHomotopy n (Finsupp.single γ (monomial d 1))) := by
  classical
  rw [monomial_oneMark, eq_arcGen n γ] at hv ⊢
  generalize (show Fin 2 from γ (.inr (.inl theArc))) = b at hv ⊢
  generalize d theMark = k at hv ⊢
  rw [markHomotopy_single]
  split_ifs with h
  · obtain ⟨rfl, hk⟩ := h
    have hmem : Finsupp.single theMark k ∈
        ((Finsupp.single (arcGen n 1) (X theMark ^ k) : oneMark.Chain n) (arcGen n 1)).support := by
      rw [Finsupp.single_eq_same, X_pow_eq_monomial, support_monomial, if_neg one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨a₁, a₂, a₃⟩ := hv _ _ hmem
    obtain ⟨b₁, b₂, b₃⟩ := hasTridegree_arcGen n k _ _ hmem
    obtain rfl := a₁.symm.trans b₁
    obtain rfl := a₂.symm.trans b₂
    obtain rfl := a₃.symm.trans b₃
    refine hasTridegree_rat_smul n (fun γ₁ a₁ ha => ?_) _
    rw [Finsupp.single_apply] at ha
    split_ifs at ha with e
    · subst e
      rw [X_pow_eq_monomial, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨h1, h2, h3⟩ := oneMark.degrees_indexEquiv n (arcGen n 0)
      rw [Fintype.sum_unique] at h1 h2 h3
      refine ⟨h1.trans (by show (0 : ZMod 2) = 1 + (0 + 1); decide), h2.trans (by simp; rfl), ?_⟩
      refine (congrArg (· + _) h3).trans ?_
      rw [Finsupp.degree_single]
      show (0 : ℤ) + 2 * (((k - n : ℕ)) : ℤ) = _
      push_cast [hk]; ring
    · simp at ha
  · intro γ₁ a₁ ha; simp at ha

/-- Up to the homotopy, putting back undoes the erasing. -/
theorem markBack_forget_sub (v : oneMark.Chain n) :
    markBack n (oneMark.forget n v) - v =
      oneMark.factorDifferential n (markHomotopy n v) +
        markHomotopy n (oneMark.factorDifferential n v) := by
  refine DFunLike.congr_fun (lhom_ext_oneMark n
    (f := markBack n ∘ₗ oneMark.forget n - LinearMap.id)
    (g := (oneMark.factorDifferential n).restrictScalars ℚ ∘ₗ markHomotopy n +
      markHomotopy n ∘ₗ (oneMark.factorDifferential n).restrictScalars ℚ) fun b k => ?_) v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.restrictScalars_apply]
  rw [forget_arcGen, markHomotopy_single, factorDifferential_arcGen]
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  by_cases hb : b = 0
  · subst hb
    rw [dif_neg (by simp), map_zero, zero_sub, if_neg (by simp), map_zero, zero_add, if_pos rfl,
      map_smul, markHomotopy_single, if_pos ⟨rfl, Nat.le_add_left _ _⟩, smul_smul, mul_neg,
      mul_inv_cancel₀ hn, neg_one_smul, Nat.add_sub_cancel]
  · obtain rfl : b = 1 := by fin_cases b <;> simp_all
    rw [if_neg hb, map_zero, add_zero]
    by_cases hk : k < n
    · rw [dif_pos ⟨rfl, hk⟩, markBack_single, if_neg fun h => not_le.2 hk h.2, map_zero, sub_self]
    · rw [dif_neg fun h => hk h.2, map_zero, zero_sub, if_pos ⟨rfl, not_lt.1 hk⟩,
        LinearMap.map_smul_of_tower, factorDifferential_arcGen, if_pos rfl, smul_smul,
        neg_mul, inv_mul_cancel₀ hn, neg_one_smul, Nat.sub_add_cancel (not_lt.1 hk)]

/-- Putting a mark on a circle gives cycles of the factorizations. -/
theorem factorDifferential_markBack (v : (minimalMarking (circles 1)).Chain n) :
    oneMark.factorDifferential n (markBack n v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
  | single γ c =>
    rw [minimal_single_eq n γ c, map_smul, LinearMap.map_smul_of_tower, eq_circleGen n γ,
      markBack_single, factorDifferential_arcGen, if_neg (by decide), smul_zero]

/-- Putting a mark on a circle and erasing it changes nothing. -/
theorem forget_markBack : oneMark.forget n ∘ₗ markBack n = LinearMap.id :=
  LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, map_add, hv, hw]
    | single γ c =>
      rw [minimal_single_eq n γ c, map_smul, map_smul, eq_circleGen n γ, markBack_single,
        forget_arcGen, dif_pos ⟨rfl, Fin.isLt _⟩]

/-- Erasing the mark of a circle and putting it back is the identity up to homotopy. -/
theorem isNullHomotopic_markBack :
    oneMark.IsNullHomotopic n (markBack n ∘ₗ oneMark.forget n - LinearMap.id) := by
  have h := isHomogeneous_of_monomials n (identityMatching oneMark) (hasTridegree_markHomotopy n)
  exact ⟨0, markHomotopy n, fun _ _ _ _ _ γ a ha => by simp at ha, fun v => by simp,
    fun ε i j v hv => by simpa [sub_eq_add_neg] using h ε i j v hv,
    fun v => (markBack_forget_sub n v).trans (by simp)⟩

/-- Erasing the mark of a circle and putting it back are morphisms of complexes. -/
theorem isChainMap_markErasing :
    oneMark.IsChainMap n (minimalMarking (circles 1)) 0 0 0 (oneMark.forget n) ∧
      (minimalMarking (circles 1)).IsChainMap n oneMark 0 0 0 (markBack n) := by
  have hm : ∀ l, 0 < oneMark.loopMarks l := fun _ => by norm_num [circleMarking]
  have hmin := differentials_minimal n (k := 1) le_rfl
  have hedge' : ∀ v, oneMark.edgeDifferential n v = 0 := fun v =>
    edgeDifferential_crossingless n oneMark v
  have tb : ∀ γ d ε i j, (minimalMarking (circles 1)).HasTridegree n ε i j
      (Finsupp.single γ (monomial d 1)) →
      oneMark.HasTridegree n (ε + 0) (i + 0) (j + 0)
        (markBack n (Finsupp.single γ (monomial d 1))) := by
    intro γ d ε i j hv
    obtain ⟨k, r, rfl, rfl, rfl, he⟩ := eq_smul_circleGen n hv (by simp)
    rw [he, map_smul, markBack_single, add_zero, add_zero, add_zero]
    exact hasTridegree_rat_smul n (hasTridegree_arcGen n k) r
  have tb' : ∀ ε i j v, (minimalMarking (circles 1)).HasTridegree n ε i j v →
      oneMark.HasTridegree n (ε + 0) (i + 0) (j + 0) (markBack n v) :=
    isHomogeneous_of_monomials n markErasing.symm tb
  exact ⟨LinkMarking.isChainMap_zero_iff.2
      ⟨fun ε i j v hv => by simpa using LinkMarking.HasTridegree.forget hm hv,
        fun v => by rw [LinkMarking.forget_factorDifferential hm, (hmin _).1, smul_zero], 0,
        fun ε i j v _ γ a ha => by simp at ha,
        fun v => by rw [(hmin _).2, hedge', map_zero]; simp⟩,
    LinkMarking.isChainMap_zero_iff.2
      ⟨fun ε i j v hv => by simpa using tb' ε i j v hv,
        fun v => by rw [factorDifferential_markBack, (hmin _).1, map_zero, smul_zero], 0,
        fun ε i j v _ γ a ha => by simp at ha,
        fun v => by rw [(hmin _).2, hedge', map_zero]; simp⟩⟩

end KhovanovRozansky.Test

end
